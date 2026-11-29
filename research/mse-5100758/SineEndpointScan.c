// Verify endpoint digits by integer intervals from Machin's identity.
// Build with cc -O3 SineEndpointScan.c -lgmp -o scan ; run ./scan 16384
#include <gmp.h>
#include <stdio.h>
#include <stdlib.h>

static void scaled_atan(mpz_t low, mpz_t high, const mpz_t scale, unsigned base) {
    mpz_t power, term;
    mpz_inits(power, term, NULL);
    mpz_fdiv_q_ui(power, scale, base);
    mpz_set_ui(low, 0);
    unsigned long i = 0;
    // Act on pairs. Each rounded term changes the sum by less than one unit.
    while (mpz_sgn(power)) {
        mpz_fdiv_q_ui(term, power, 2*i + 1);
        if (i % 2) mpz_sub(low, low, term); else mpz_add(low, low, term);
        mpz_fdiv_q_ui(power, power, base * base);
        ++i;
    }
    // The remainder is at most the first omitted term, less than one unit.
    mpz_add_ui(high, low, i + 1);
    mpz_sub_ui(low, low, i + 1);
    mpz_clears(power, term, NULL);
}

int main(int argc, char **argv) {
    if (argc != 2) return 2;
    char *end;
    unsigned long stop = strtoul(argv[1], &end, 10);
    if (*end || stop < 2 || stop > 1000000) return 2;
    unsigned long width = 0;
    for (unsigned long m = stop; m; m /= 2) ++width;
    unsigned long bits = (stop + 1) * width + 64;
    mpz_t S, l, u, v, w, P, den, al, ah, lo, hi, z;
    mpz_inits(S,l,u,v,w,P,den,al,ah,lo,hi,z,NULL);
    mpz_setbit(S,bits);
    scaled_atan(l,u,S,5);
    scaled_atan(v,w,S,239);
    mpz_mul_ui(l,l,16); mpz_submul_ui(l,w,4);
    mpz_mul_ui(u,u,16); mpz_submul_ui(u,v,4);
    if (mpz_sgn(l) <= 0 || mpz_cmp(l,u) >= 0) return 3;
    mpz_mul(P,S,S);
    mpz_mul_ui(den,u,2); mpz_fdiv_q(al,P,den);
    mpz_mul_ui(den,l,2); mpz_cdiv_q(ah,P,den);
    unsigned long count = 0;
    for (unsigned long n = 2; n <= stop; n++) {
        mpz_ui_pow_ui(P,n,n+1);
        unsigned long len = mpz_sizeinbase(P,2) + 32;
        mpz_fdiv_q_2exp(lo,al,bits-len);
        mpz_cdiv_q_2exp(hi,ah,bits-len);
        mpz_mul(z,lo,P); mpz_fdiv_q_2exp(lo,z,len);
        mpz_mul(z,hi,P); mpz_fdiv_q_2exp(hi,z,len);
        if (mpz_cmp(lo,hi) != 0) {
            // Use the full interval when the faster truncation straddles an integer.
            mpz_mul(z,al,P); mpz_fdiv_q_2exp(lo,z,bits);
            mpz_mul(z,ah,P); mpz_fdiv_q_2exp(hi,z,bits);
            if (mpz_cmp(lo,hi) != 0) {
                fprintf(stderr,"undecided at %lu\n",n); return 1;
            }
        }
        unsigned long d = mpz_fdiv_ui(lo,n);
        if (!d || d == n-1) {
            ++count;
            printf("%lu %lu\n",n,d);
            fflush(stdout);
        }
    }
    fprintf(stderr,"resolved all n=2..%lu; endpoints=%lu\n",stop,count);
    mpz_clears(S,l,u,v,w,P,den,al,ah,lo,hi,z,NULL);
    return 0;
}
