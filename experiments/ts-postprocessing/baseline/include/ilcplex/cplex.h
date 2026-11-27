/* Minimal declarations for the CPLEX callable-library API used by the
   upstream BSD-licensed TS code. 64-bit Windows uses a single calling ABI. */
#ifndef BENCH_CPLEX_H
#define BENCH_CPLEX_H
typedef struct cpxenv *CPXENVptr;
typedef struct cpxlp *CPXLPptr;
#define CPX_MIN 1
#define CPX_MAX (-1)
#define CPX_INFBOUND 1.0e20
#define CPXMESSAGEBUFSIZE 1024
CPXENVptr CPXopenCPLEX(int *);
int CPXcloseCPLEX(CPXENVptr *);
CPXLPptr CPXcreateprob(CPXENVptr, int *, const char *);
int CPXfreeprob(CPXENVptr, CPXLPptr *);
char *CPXgeterrorstring(CPXENVptr, int, char *);
int CPXcopylp(CPXENVptr, CPXLPptr, int, int, int, const double *,
              const double *, const char *, const int *, const int *,
              const int *, const double *, const double *, const double *,
              const double *);
int CPXlpopt(CPXENVptr, CPXLPptr);
int CPXgetobjval(CPXENVptr, CPXLPptr, double *);
int CPXsolution(CPXENVptr, CPXLPptr, int *, double *, double *, double *,
                double *, double *);
#endif
