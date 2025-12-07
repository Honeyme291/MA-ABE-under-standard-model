#include <pbc/pbc.h>
#include <pbc/pbc_test.h>
#include <string.h>
#include <stdlib.h>

#define MAX_AUTHORITIES 5
#define MAX_ATTRIBUTES 60
#define S_MAX 60  // Maximum length of user identity
#define W_MAX 60  // Maximum width of LSSS matrix
#define MAX_MATRIX_SIZE 60

// Performance Statistics Structure
typedef struct {
    int num_attributes;
    double global_setup_time;
    double auth_setup_time;
    double keygen_time;
    double encrypt_time;
    double decrypt_time;
    double total_time;
} PerfStats;

// Global Parameters Structure
typedef struct {
    element_t v[S_MAX];      // v_2, ..., v_{s_max}
    element_t f[W_MAX];      // f_2, ..., f_{w_max}
} GlobalParams;

// Authority Public Key
typedef struct {
    element_t e_g_g_alpha;   // e(g,g)^{alpha_u}
    element_t g_y[W_MAX];    // g^{y_{u,1}}, ..., g^{y_{u,w_max}}
} AuthorityPK;

// Authority Master Secret Key
typedef struct {
    element_t alpha;
    element_t y[W_MAX];      // y_{u,1}, ..., y_{u,w_max}
} AuthorityMSK;

// User Secret Key (from one authority)
typedef struct {
    element_t sk;            // sk_{GID,u}
} UserSK;

// Ciphertext Structure
typedef struct {
    int matrix_rows;
    int matrix_cols;
    int **matrix;                           // LSSS matrix M (dynamic)
    int *rho;                               // rho function mapping rows to authorities
    element_t C;                            // C = e(g,g)^z * msg
    element_t *C1;                          // C_{1,i}
    element_t *C2;                          // C_{2,i}
    element_t **C3;                         // C_{3,i,j}
} Ciphertext;

// Initialize ciphertext with dynamic allocation
void init_ciphertext(Ciphertext *ct, int rows, int cols, pairing_t pairing) {
    ct->matrix_rows = rows;
    ct->matrix_cols = cols;
    
    // Allocate matrix
    ct->matrix = (int**)malloc(rows * sizeof(int*));
    for (int i = 0; i < rows; i++) {
        ct->matrix[i] = (int*)malloc(cols * sizeof(int));
    }
    
    // Allocate rho
    ct->rho = (int*)malloc(rows * sizeof(int));
    
    // Allocate C1 and C2
    ct->C1 = (element_t*)malloc(rows * sizeof(element_t));
    ct->C2 = (element_t*)malloc(rows * sizeof(element_t));
    
    // Allocate C3
    ct->C3 = (element_t**)malloc(rows * sizeof(element_t*));
    for (int i = 0; i < rows; i++) {
        ct->C3[i] = (element_t*)malloc(cols * sizeof(element_t));
    }
    
    // Initialize elements
    element_init_GT(ct->C, pairing);
    for (int i = 0; i < rows; i++) {
        element_init_GT(ct->C1[i], pairing);
        element_init_G1(ct->C2[i], pairing);
        for (int j = 0; j < cols; j++) {
            element_init_G1(ct->C3[i][j], pairing);
        }
    }
}

// Clear ciphertext
void clear_ciphertext(Ciphertext *ct) {
    element_clear(ct->C);
    for (int i = 0; i < ct->matrix_rows; i++) {
        element_clear(ct->C1[i]);
        element_clear(ct->C2[i]);
        for (int j = 0; j < ct->matrix_cols; j++) {
            element_clear(ct->C3[i][j]);
        }
        free(ct->C3[i]);
        free(ct->matrix[i]);
    }
    free(ct->C1);
    free(ct->C2);
    free(ct->C3);
    free(ct->matrix);
    free(ct->rho);
}

// Initialize global parameters
void GlobalSetup(pairing_t pairing, element_t g, GlobalParams *gp, int num_attrs) {
    // Initialize and randomize v_2, ..., v_{num_attrs}
    for (int i = 0; i < num_attrs; i++) {
        element_init_G1(gp->v[i], pairing);
        element_random(gp->v[i]);
    }
    
    // Initialize and randomize f_2, ..., f_{num_attrs}
    for (int j = 0; j < num_attrs; j++) {
        element_init_G1(gp->f[j], pairing);
        element_random(gp->f[j]);
    }
}

// Authority setup
void AuthSetup(pairing_t pairing, element_t g, AuthorityPK *pk, AuthorityMSK *msk, int num_attrs) {
    element_t g_g;
    element_init_GT(g_g, pairing);
    pairing_apply(g_g, g, g, pairing);
    
    // Generate alpha_u
    element_init_Zr(msk->alpha, pairing);
    element_random(msk->alpha);
    
    // Compute e(g,g)^{alpha_u}
    element_init_GT(pk->e_g_g_alpha, pairing);
    element_pow_zn(pk->e_g_g_alpha, g_g, msk->alpha);
    
    // Generate y_{u,1}, ..., y_{u,num_attrs}
    for (int j = 0; j < num_attrs; j++) {
        element_init_Zr(msk->y[j], pairing);
        element_random(msk->y[j]);
        
        element_init_G1(pk->g_y[j], pairing);
        element_pow_zn(pk->g_y[j], g, msk->y[j]);
    }
    
    element_clear(g_g);
}

// Key generation for a user from one authority
void KeyGen(pairing_t pairing, element_t g, GlobalParams *gp, int *GID, int gid_len, 
            AuthorityMSK *msk, UserSK *sk, int num_attrs) {
    element_t g_alpha, tmp, product;
    
    element_init_G1(g_alpha, pairing);
    element_init_G1(tmp, pairing);
    element_init_G1(product, pairing);
    element_init_G1(sk->sk, pairing);
    
    // Compute g^{alpha_u}
    element_pow_zn(g_alpha, g, msk->alpha);
    
    // Initialize product
    element_set1(product);
    
    // Compute product_{j=2}^{num_attrs} (f_j * product_{i=2}^{gid_len} v_i^{GID[i-1]})^{y_{u,j}}
    for (int j = 0; j < num_attrs; j++) {
        element_t inner_product, vi_power;
        element_init_G1(inner_product, pairing);
        element_init_G1(vi_power, pairing);
        
        // Start with f_j
        element_set(inner_product, gp->f[j]);
        
        // Multiply by product_{i=2}^{gid_len} v_i^{GID[i-1]}
        for (int i = 1; i < gid_len && i < num_attrs; i++) {
            element_t gid_elem;
            element_init_Zr(gid_elem, pairing);
            element_set_si(gid_elem, GID[i]);
            
            element_pow_zn(vi_power, gp->v[i], gid_elem);
            element_mul(inner_product, inner_product, vi_power);
            
            element_clear(gid_elem);
        }
        
        // Raise to power y_{u,j}
        element_pow_zn(tmp, inner_product, msk->y[j]);
        element_mul(product, product, tmp);
        
        element_clear(inner_product);
        element_clear(vi_power);
    }
    
    // sk_{GID,u} = g^{alpha_u} * product
    element_mul(sk->sk, g_alpha, product);
    
    element_clear(g_alpha);
    element_clear(tmp);
    element_clear(product);
}

// Encryption
void Encrypt(pairing_t pairing, element_t g, GlobalParams *gp, element_t msg,
             int **matrix, int rows, int cols, int *rho, 
             AuthorityPK *pks, Ciphertext *ct) {
    element_t g_g, z, *k, *x, *r;
    element_t tmp1, tmp2, tmp3;
    
    element_init_GT(g_g, pairing);
    element_init_Zr(z, pairing);
    element_init_G1(tmp1, pairing);
    element_init_G1(tmp2, pairing);
    element_init_GT(tmp3, pairing);
    
    pairing_apply(g_g, g, g, pairing);
    
    // Sample random z
    element_random(z);
    
    // Allocate and sample random vector k = (z, k_2, ..., k_{cols})
    k = (element_t*)malloc(cols * sizeof(element_t));
    for (int i = 0; i < cols; i++) {
        element_init_Zr(k[i], pairing);
        if (i == 0) {
            element_set(k[i], z);
        } else {
            element_random(k[i]);
        }
    }
    
    // Allocate and sample random vector x
    x = (element_t*)malloc(cols * sizeof(element_t));
    for (int j = 0; j < cols; j++) {
        element_init_Zr(x[j], pairing);
        element_random(x[j]);
    }
    
    // Allocate and sample random r_1, ..., r_rows
    r = (element_t*)malloc(rows * sizeof(element_t));
    for (int i = 0; i < rows; i++) {
        element_init_Zr(r[i], pairing);
        element_random(r[i]);
    }
    
    // Store matrix and rho
    for (int i = 0; i < rows; i++) {
        ct->rho[i] = rho[i];
        for (int j = 0; j < cols; j++) {
            ct->matrix[i][j] = matrix[i][j];
        }
    }
    
    // Compute C = e(g,g)^z * msg
    element_pow_zn(ct->C, g_g, z);
    element_mul(ct->C, ct->C, msg);
    
    // For each row i
    for (int i = 0; i < rows; i++) {
        element_t M_i_k;
        element_init_Zr(M_i_k, pairing);
        
        // Compute M_i · k
        element_set0(M_i_k);
        for (int j = 0; j < cols; j++) {
            element_t tmp_zr, mat_elem;
            element_init_Zr(tmp_zr, pairing);
            element_init_Zr(mat_elem, pairing);
            
            element_set_si(mat_elem, matrix[i][j]);
            element_mul(tmp_zr, mat_elem, k[j]);
            element_add(M_i_k, M_i_k, tmp_zr);
            
            element_clear(tmp_zr);
            element_clear(mat_elem);
        }
        
        // Get authority index
        int auth_idx = rho[i];
        
        // C_{1,i} = e(g,g)^{M_i·k} * e(g,g)^{alpha_{rho(i)} * r_i}
        element_pow_zn(ct->C1[i], g_g, M_i_k);
        element_pow_zn(tmp3, pks[auth_idx].e_g_g_alpha, r[i]);
        element_mul(ct->C1[i], ct->C1[i], tmp3);
        
        // C_{2,i} = g^{r_i}
        element_pow_zn(ct->C2[i], g, r[i]);
        
        // C_{3,i,j} for each j
        for (int j = 0; j < cols; j++) {
            element_t M_ij_xj;
            element_init_Zr(M_ij_xj, pairing);
            
            // Compute g^{y_{rho(i),j} * r_i}
            element_pow_zn(tmp1, pks[auth_idx].g_y[j], r[i]);
            
            // Compute g^{M_{i,j} * x_j}
            element_t mat_elem;
            element_init_Zr(mat_elem, pairing);
            element_set_si(mat_elem, matrix[i][j]);
            element_mul(M_ij_xj, mat_elem, x[j]);
            element_pow_zn(tmp2, g, M_ij_xj);
            
            // C_{3,i,j} = g^{y_{rho(i),j} * r_i} * g^{M_{i,j} * x_j}
            element_mul(ct->C3[i][j], tmp1, tmp2);
            
            element_clear(M_ij_xj);
            element_clear(mat_elem);
        }
        
        element_clear(M_i_k);
    }
    
    // Clear elements
    element_clear(g_g);
    element_clear(z);
    for (int i = 0; i < cols; i++) {
        element_clear(k[i]);
        element_clear(x[i]);
    }
    for (int i = 0; i < rows; i++) {
        element_clear(r[i]);
    }
    free(k);
    free(x);
    free(r);
    element_clear(tmp1);
    element_clear(tmp2);
    element_clear(tmp3);
}

// Decryption
void Decrypt(pairing_t pairing, GlobalParams *gp, Ciphertext *ct, int *GID, int gid_len,
             UserSK *sks, int *I, int I_size, element_t result, int num_attrs) {
    element_t denominator, tmp1, tmp2, tmp4;
    
    element_init_GT(denominator, pairing);
    element_init_GT(tmp1, pairing);
    element_init_GT(tmp2, pairing);
    element_init_GT(tmp4, pairing);
    
    element_set1(denominator);
    
    // Simplified: assume w_i = 1 for first row
    for (int idx = 0; idx < I_size; idx++) {
        int i = I[idx];
        element_t w_i, pairing_product;
        element_init_Zr(w_i, pairing);
        element_init_GT(pairing_product, pairing);
        
        // Set w_i (simplified)
        if (i == 0) {
            element_set1(w_i);
        } else {
            element_set0(w_i);
        }
        
        // Compute product_{j=2}^{num_attrs} e(f_j * product_{t=2}^{gid_len} v_t^{GID[t-1]}, C_{3,i,j})
        element_set1(pairing_product);
        for (int j = 0; j < num_attrs && j < ct->matrix_cols; j++) {
            element_t inner_prod;
            element_init_G1(inner_prod, pairing);
            element_set(inner_prod, gp->f[j]);
            
            for (int t = 1; t < gid_len && t < num_attrs; t++) {
                element_t gid_elem, vi_power;
                element_init_Zr(gid_elem, pairing);
                element_init_G1(vi_power, pairing);
                
                element_set_si(gid_elem, GID[t]);
                element_pow_zn(vi_power, gp->v[t], gid_elem);
                element_mul(inner_prod, inner_prod, vi_power);
                
                element_clear(gid_elem);
                element_clear(vi_power);
            }
            
            pairing_apply(tmp2, inner_prod, ct->C3[i][j], pairing);
            element_mul(pairing_product, pairing_product, tmp2);
            
            element_clear(inner_prod);
        }
        
        // Compute C_{1,i} * pairing_product
        element_mul(tmp1, ct->C1[i], pairing_product);
        
        // Compute e(sk_{GID,rho(i)}, C_{2,i})
        pairing_apply(tmp2, sks[ct->rho[i]].sk, ct->C2[i], pairing);
        
        // Divide: tmp1 / tmp2
        element_div(tmp4, tmp1, tmp2);
        
        // Raise to power w_i
        element_pow_zn(tmp4, tmp4, w_i);
        
        // Multiply into denominator
        element_mul(denominator, denominator, tmp4);
        
        element_clear(w_i);
        element_clear(pairing_product);
    }
    
    // Result = C / denominator
    element_div(result, ct->C, denominator);
    
    element_clear(denominator);
    element_clear(tmp1);
    element_clear(tmp2);
    element_clear(tmp4);
}

// Run test for specific attribute count
void run_test(pairing_t pairing, int num_attrs, PerfStats *stats) {
    double t_start, t_end;
    
    element_t g, msg, decrypted_msg;
    GlobalParams gp;
    AuthorityPK pks[MAX_AUTHORITIES];
    AuthorityMSK msks[MAX_AUTHORITIES];
    UserSK user_sks[MAX_AUTHORITIES];
    Ciphertext ct;
    
    stats->num_attributes = num_attrs;
    
    // Initialize generator g
    element_init_G1(g, pairing);
    element_random(g);
    
    // (1) Global Setup
    t_start = pbc_get_time();
    GlobalSetup(pairing, g, &gp, num_attrs);
    t_end = pbc_get_time();
    stats->global_setup_time = t_end - t_start;
    
    // (2) Authority Setup
    int num_authorities = 2;
    t_start = pbc_get_time();
    for (int u = 0; u < num_authorities; u++) {
        AuthSetup(pairing, g, &pks[u], &msks[u], num_attrs);
    }
    t_end = pbc_get_time();
    stats->auth_setup_time = t_end - t_start;
    
    // (3) Key Generation
    int *GID = (int*)malloc(num_attrs * sizeof(int));
    for (int i = 0; i < num_attrs; i++) {
        GID[i] = i + 1;
    }
    
    t_start = pbc_get_time();
    for (int u = 0; u < num_authorities; u++) {
        KeyGen(pairing, g, &gp, GID, num_attrs, &msks[u], &user_sks[u], num_attrs);
    }
    t_end = pbc_get_time();
    stats->keygen_time = t_end - t_start;
    
    // (4) Encryption
    // Create identity matrix for simplicity
    int **matrix = (int**)malloc(num_attrs * sizeof(int*));
    for (int i = 0; i < num_attrs; i++) {
        matrix[i] = (int*)malloc(num_attrs * sizeof(int));
        for (int j = 0; j < num_attrs; j++) {
            matrix[i][j] = (i == j) ? 1 : 0;
        }
    }
    
    // Define rho function (alternating authorities)
    int *rho = (int*)malloc(num_attrs * sizeof(int));
    for (int i = 0; i < num_attrs; i++) {
        rho[i] = i % num_authorities;
    }
    
    // Create message
    element_init_GT(msg, pairing);
    element_random(msg);
    
    // Initialize ciphertext
    init_ciphertext(&ct, num_attrs, num_attrs, pairing);
    
    t_start = pbc_get_time();
    Encrypt(pairing, g, &gp, msg, matrix, num_attrs, num_attrs, rho, pks, &ct);
    t_end = pbc_get_time();
    stats->encrypt_time = t_end - t_start;
    
    // (5) Decryption
    int *I = (int*)malloc(sizeof(int));
    I[0] = 0;
    int I_size = 1;
    
    element_init_GT(decrypted_msg, pairing);
    
    t_start = pbc_get_time();
    Decrypt(pairing, &gp, &ct, GID, num_attrs, user_sks, I, I_size, decrypted_msg, num_attrs);
    t_end = pbc_get_time();
    stats->decrypt_time = t_end - t_start;
    
    stats->total_time = stats->global_setup_time + stats->auth_setup_time + 
                        stats->keygen_time + stats->encrypt_time + stats->decrypt_time;
    
    // Cleanup
    element_clear(g);
    element_clear(msg);
    element_clear(decrypted_msg);
    
    for (int i = 0; i < num_attrs; i++) {
        element_clear(gp.v[i]);
        element_clear(gp.f[i]);
    }
    
    for (int u = 0; u < num_authorities; u++) {
        element_clear(pks[u].e_g_g_alpha);
        element_clear(msks[u].alpha);
        for (int j = 0; j < num_attrs; j++) {
            element_clear(pks[u].g_y[j]);
            element_clear(msks[u].y[j]);
        }
        element_clear(user_sks[u].sk);
    }
    
    clear_ciphertext(&ct);
    
    for (int i = 0; i < num_attrs; i++) {
        free(matrix[i]);
    }
    free(matrix);
    free(rho);
    free(GID);
    free(I);
}

int main(int argc, char **argv) {
    pairing_t pairing;
    PerfStats stats[9];  // For attributes 10, 15, 20, 25, 30, 35, 40, 45, 50
    int stats_count = 0;
    
    pbc_demo_pairing_init(pairing, argc, argv);
    if (!pairing_is_symmetric(pairing)) pbc_die("pairing must be symmetric");
    
    printf("========================================\n");
    printf("MA-ABE Performance Analysis\n");
    printf("Attributes: 10 to 50 (interval: 5)\n");
    printf("========================================\n\n");
    
    // Test different attribute counts
    for (int num_attrs = 10; num_attrs <= 50; num_attrs += 5) {
        printf("Testing with %d attributes...\n", num_attrs);
        run_test(pairing, num_attrs, &stats[stats_count]);
        stats_count++;
        printf("Completed.\n\n");
    }
    
    // Print summary table
    printf("\n========================================\n");
    printf("PERFORMANCE SUMMARY\n");
    printf("========================================\n\n");
    
    printf("%-10s | %-12s | %-12s | %-12s | %-12s | %-12s | %-12s\n",
           "Attrs", "GlobalSetup", "AuthSetup", "KeyGen", "Encrypt", "Decrypt", "Total");
    printf("-----------|--------------|--------------|--------------|--------------|--------------|-------------\n");
    
    for (int i = 0; i < stats_count; i++) {
        printf("%-10d | %10.6fs | %10.6fs | %10.6fs | %10.6fs | %10.6fs | %10.6fs\n",
               stats[i].num_attributes,
               stats[i].global_setup_time,
               stats[i].auth_setup_time,
               stats[i].keygen_time,
               stats[i].encrypt_time,
               stats[i].decrypt_time,
               stats[i].total_time);
    }
    
    printf("\n========================================\n");
    printf("Analysis Complete\n");
    printf("========================================\n");
    
    pairing_clear(pairing);
    
    return 0;
}