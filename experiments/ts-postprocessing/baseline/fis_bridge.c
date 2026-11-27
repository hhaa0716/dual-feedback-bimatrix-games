/* Inputs supplied by Python are already normalized to [0,1].  This wrapper
   calls the unmodified C descent and applies the same five-candidate
   selection as the upstream run_ts. Explicit starts support exact replay. */
#include "fis-original/src/ts/ts.h"
#include <string.h>

ts_sol_t solve_ts(matrix_t *, matrix_t *, matrix_t *, matrix_t *, matrix_t *, double, long *);

static matrix_t *load_matrix(int rows, int cols, const double *entries) {
    matrix_t *matrix = matrix_alloc(rows, cols);
    for (int row = 0; row < rows; row++)
        memcpy(matrix->data[row], entries + row * cols, cols * sizeof(double));
    return matrix;
}

__declspec(dllexport) long fis_ts(int m, int n, const double *r, const double *c,
                         const double *row_start, const double *col_start,
                         double delta, double *out_x, double *out_y) {
    matrix_t *R = load_matrix(m, n, r), *C = load_matrix(m, n, c);
    matrix_t *Ct = matrix_trans(C);
    matrix_t *x0 = load_matrix(m, 1, row_start), *y0 = load_matrix(n, 1, col_start);
    long lp_rows = 0;
    ts_sol_t result = solve_ts(R, C, Ct, x0, y0, delta, &lp_rows);
    sol_t choices[] = {result.x_y, result.xp_yp, result.xh_yh,
        {result.xp_yp.x, result.x_y.y}, {result.x_y.x, result.xp_yp.y}};
    int best = -1;
    double best_regret = INFINITY;
    for (int i = 0; i < 5; i++) {
        /* The original dual normalization may give NaN if one dual block has
           zero mass. A vector with NaNs cannot certify a mixed strategy. */
        if (!isfinite(matrix_sum(choices[i].x)) || !isfinite(matrix_sum(choices[i].y))) continue;
        double regret = compute_epsilon(R, C, choices[i].x, choices[i].y, NULL, NULL);
        if (regret < best_regret) { best_regret = regret; best = i; }
    }
    if (best >= 0) {
        for (int i = 0; i < m; i++) out_x[i] = choices[best].x->data[i][0];
        for (int j = 0; j < n; j++) out_y[j] = choices[best].y->data[j][0];
    }
    matrix_free(result.x_y.x); matrix_free(result.x_y.y);
    matrix_free(result.xp_yp.x); matrix_free(result.xp_yp.y);
    matrix_free(result.xh_yh.x); matrix_free(result.xh_yh.y);
    matrix_free(x0); matrix_free(y0); matrix_free(Ct); matrix_free(R); matrix_free(C);
    return best >= 0 ? result.iterations : -1;
}
