"""Verify the low-mode combinatorics and the entropy margin for tuple error."""
from fractions import Fraction as Q
from math import comb, prod

from HelfgottMiddleHookBoundaryAudit import decimal_log, entropy


def check_rates():
    beta = 1 / Q("2.043380001")
    ln_two_lo, ln_two_hi = decimal_log(Q(2))
    h_hi = entropy(decimal_log, beta/2, 1-beta/2)[1]
    assert h_hi < Q(".805")*ln_two_lo
    loss = (Q(".805")-Q(".79"))*ln_two_hi
    assert loss < Q(".0104") < Q(".015")
    print("Upper Gram loss in the mixed exponent:", float(loss))


def check_low_shapes():
    count = 0
    for m in range(2, 81):
        for j in range(1, m//2+1):
            a = m-j
            assert comb(2*m, 2*j) <= (m+1)*comb(m, j)**2
            for b in range(1, min(a,j)+1):
                c = j-b
                omega = Q(prod(range(1, 2*b-2, 2))*prod(range(1, c+2)),
                          2**j*prod(range(a,m)))
                assert omega*comb(m-1,j) <= 1
                count += 1
    print("Checked shallow content and projection factors on", count, "shapes.")


if __name__ == "__main__":
    check_rates()
    check_low_shapes()
