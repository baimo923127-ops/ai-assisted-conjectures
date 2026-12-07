"""Continuous box/sinc purity certificate. Python 3 and SymPy; no quadrature."""
from fractions import Fraction as F
from functools import lru_cache
from math import comb, factorial
from time import perf_counter

from sympy import Poly, QQ, symbols
from certificate_fock import display, root_bounds


def atan_bounds(q):
    # atan(1/q) lies between the partial sums ending at terms 19 and 20.
    lower = sum(F((-1)**k, (2*k+1)*q**(2*k+1)) for k in range(20))
    return lower, lower + F(1, 41*q**41)


def pi_bounds():
    a, b = atan_bounds(5), atan_bounds(239)
    return 16*a[0]-4*b[1], 16*a[1]-4*b[0]


@lru_cache(None)
def moment(i, j):
    """Integral of K(p,q) p^i q^j over the diamond."""
    if i % 2 or j % 2:
        return F(0)
    return F(4*2**(i+j+3)*factorial(i)*factorial(j), factorial(i+j+3))


@lru_cache(None)
def radial_moment(i, j, k):
    return sum(comb(k, h)*moment(i+2*h, j+2*(k-h)) for h in range(k+1))


def normal_moment(k, variance):
    if k % 2:
        return F(0)
    m = k//2
    return F(factorial(2*m), 2**m*factorial(m))*variance**m


def integer_polynomial(coeff):
    from math import lcm
    den = lcm(*(c.denominator for c in coeff))
    return [int(c*den) for c in coeff], den


def evaluate(poly, x):
    # Horner with one common denominator, to avoid intermediate rational gcds.
    coeff, den = poly
    a, b = x.numerator, x.denominator
    acc, power = coeff[-1], 1
    for c in reversed(coeff[:-1]):
        power *= b
        acc = acc*a + c*power
    return F(acc, den*power)


def gaussian_certificate(pi_lo, pi_hi):
    # Taylor polynomials of even/odd degree bound exp(-x) for every x>=0.
    terms = [(-1)**k*radial_moment(0, 0, k)/factorial(k) for k in range(81)]
    upper, lower = integer_polynomial(terms), integer_polynomial(terms[:-1])
    ceiling = F("0.80226")
    left, right = F(1, 4), F(5)
    assert F(64, 9)*left/pi_lo < ceiling**2 and pi_hi/right < ceiling**2
    stack, leaves = [(left, right)], 0
    while stack:
        lo, hi = stack.pop()
        u = evaluate(upper, lo)
        assert u > 0
        if hi*u*u < 4*pi_lo*ceiling**2:
            leaves += 1
        else:
            mid = (lo+hi)/2
            assert hi-lo > F(1, 10**9), "unresolved interval"
            stack.extend([(lo, mid), (mid, hi)])
    a = F("1.02335")
    val = evaluate(lower, a)
    assert val > 0
    floor = root_bounds(a/pi_hi)[0]*val/2
    return (floor, ceiling), leaves


def trial_certificate(pi_lo, pi_hi):
    y, p, q = symbols("y p q")
    def shape(x):
        return 1 + QQ(11, 100)*x**2 - QQ(9, 100)*x**4
    factors = [Poly(shape(y+(i*p+j*q)/2), y, p, q, domain=QQ)
               for i, j in ((1, 1), (-1, -1), (1, -1), (-1, 1))]
    poly = factors[0]*factors[1]*factors[2]*factors[3]
    averaged = {}
    for (k, i, j), c in poly.terms():
        weight = F(c)*normal_moment(k, F(1, 8))
        averaged[i, j] = averaged.get((i, j), F(0)) + weight
    norm = sum(F(c)*normal_moment(k, F(1, 4))
               for (k,), c in Poly(shape(y)**2, y).terms())
    lo = hi = F(0)
    for (i, j), c in averaged.items():
        if i % 2 or j % 2 or not c:
            continue
        low = sum((-1)**k*radial_moment(i, j, k)/factorial(k) for k in range(32))
        high = low + radial_moment(i, j, 32)/factorial(32)
        lo += min(c*low, c*high)
        hi += max(c*low, c*high)
    assert lo > 0
    return (lo*root_bounds(1/pi_hi)[0]/(2*norm**2),
            hi*root_bounds(1/pi_lo)[1]/(2*norm**2))


if __name__ == "__main__":
    start = perf_counter()
    pi_lo, pi_hi = pi_bounds()
    pg, leaves = gaussian_certificate(pi_lo, pi_hi)
    pt = trial_certificate(pi_lo, pi_hi)
    gain = pt[0]-pg[1], pt[1]-pg[0]
    assert gain[0] > F("0.0009093")
    print("Gaussian supremum in", display(pg), f"({leaves} certified subintervals)")
    print("Continuous polynomial-Gaussian trial =", display(pt))
    print("Trial minus Gaussian supremum in", display(gain))
    print(f"PASS ({perf_counter()-start:.3f} s)")
