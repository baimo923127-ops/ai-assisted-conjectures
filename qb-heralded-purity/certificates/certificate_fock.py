"""Exact rational enclosures for the balanced two-level counterexample (Python 3)."""
from fractions import Fraction as F
from math import comb, factorial, isqrt
from time import perf_counter


def root_bounds(x, digits=30):
    scale = 10**digits
    k = isqrt(x.numerator * scale**2 // x.denominator)
    return F(k, scale), F(k + 1, scale)


def scale_interval(a, x):
    ends = (a * x[0], a * x[1])
    return min(ends), max(ends)


def product(x, y):
    ends = [a * b for a in x for b in y]
    return min(ends), max(ends)


def add(x, y):
    return x[0] + y[0], x[1] + y[1]


def square(x):
    lo, hi = x
    return (0 if lo <= 0 <= hi else min(lo**2, hi**2)), max(lo**2, hi**2)


def display(x, digits=13):
    scale = 10**digits
    lo = x[0] * scale
    hi = x[1] * scale
    ends = [lo.numerator // lo.denominator, -(-hi.numerator // hi.denominator)]
    return "[" + ", ".join(f"{k // scale}.{k % scale:0{digits}d}" for k in ends) + "]"


def gaussian():
    lo, hi = F(0), F(1)
    for _ in range(80):
        mid = (lo + hi) / 2
        if 4 - 12 * mid - 8 * mid**2 - 3 * mid**3 > 0:
            lo = mid
        else:
            hi = mid
    rad = root_bounds(1 - hi**2)[0], root_bounds(1 - lo**2)[1]
    factor = lambda x: (14 + 4*x + x*x) / 16
    return product(rad, (factor(lo), factor(hi)))


def trial():
    # Unnormalized amplitudes of |0>, |2>, |4>, |6>, |8>.
    coeff = list(map(F, ["1", "-0.20254", "0.03546", "-0.00519", "0.00064"]))
    norm_sq = 2 * sum(x*x for x in coeff)  # includes phi=(1,1)
    dim = 10  # maximum total input number is 9
    zero = (F(0), F(0))
    psi = [[zero for _ in range(dim)] for _ in range(dim)]
    for m in (0, 1):
        for j, g in enumerate(coeff):
            n = 2*j
            for k in range(m+n+1):
                l = m+n-k
                signed = sum(comb(m, i)*comb(n, k-i)*(-1)**(k-i)
                             for i in range(max(0, k-n), min(m, k)+1))
                rad = F(factorial(k)*factorial(l), factorial(m)*factorial(n)*2**(m+n))
                psi[k][l] = add(psi[k][l], scale_interval(g*signed, root_bounds(rad)))
    trace, numerator = zero, zero
    for k in range(dim):
        for j in range(dim):
            rho = zero
            for l in range(dim):
                rho = add(rho, product(psi[k][l], psi[j][l]))
            if k == j:
                trace = add(trace, rho)
            numerator = add(numerator, square(rho))
    assert trace[0] <= norm_sq <= trace[1]
    return scale_interval(1/norm_sq**2, numerator)


if __name__ == "__main__":
    start = perf_counter()
    pg, pt = gaussian(), trial()
    gain = pt[0]-pg[1], pt[1]-pg[0]
    assert gain[0] > F("0.00032714")
    print("Gaussian supremum =", display(pg))
    print("Finite trial      =", display(pt))
    print("Trial minus Gauss =", display(gain))
    print(f"PASS ({perf_counter()-start:.3f} s)")
