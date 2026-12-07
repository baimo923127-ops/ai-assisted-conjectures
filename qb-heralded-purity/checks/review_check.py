"""Independent checks for qb_paper.tex. Run: python -B review_check.py

Normalized Hermite functions use the oscillator coordinate. The Fourier
kernel is exp(-2 pi i xi x). Each lag has zero extension at both ends.
The Fock calculation uses neither the spatial grid nor the ambiguity function.
"""
from math import comb, cos, factorial, pi, sin, sqrt

import numpy as np


def unit(coefficients):
    values = np.array(coefficients, dtype=complex)
    return values / np.linalg.norm(values)


def wave(coeff, x):
    prev = np.zeros_like(x)
    curr = np.exp(-x**2 / 2) / pi**0.25
    psi = np.zeros_like(x, dtype=complex)
    for n, value in enumerate(coeff):
        psi += value * curr
        prev, curr = curr, (sqrt(2) * x * curr - sqrt(n) * prev) / sqrt(n + 1)
    return psi


def fock_purity(f, g, theta):
    dim = len(f) + len(g) - 1
    z = np.zeros((dim, dim), complex)
    t, r = cos(theta), sin(theta)
    for m, fm in enumerate(f):
        for n, gn in enumerate(g):
            for i in range(m + 1):
                for j in range(n + 1):
                    k, ell = i + j, m + n - i - j
                    scale = sqrt(factorial(k) * factorial(ell) / (factorial(m) * factorial(n)))
                    z[k, ell] += (fm * gn * scale * comb(m, i) * comb(n, j)
                                  * t**i * r**(m-i) * (-r)**j * t**(n-j))
    assert abs(np.linalg.norm(z) - 1) < 1e-13
    return np.linalg.norm(z @ z.conj().T)**2


def ambiguity(f, g, x):
    n = x.size
    dx = x[1] - x[0]
    lags = np.arange(1-n, n)
    freq = np.fft.fftfreq(n, dx)
    phase = np.exp(-2j*pi*freq*x[0])
    cross = np.empty((len(lags), n), complex)
    for j, lag in enumerate(lags):
        lo, hi = max(0, -lag), min(n, n-lag)
        product = np.zeros(n, complex)
        product[lo:hi] = f[lo+lag:hi+lag] * g[lo:hi].conj()
        cross[j] = dx * phase * np.fft.fft(product)
    return cross, lags*dx, freq


def grid_test(f, g, n):
    x = np.linspace(-12, 12, n, endpoint=False)
    u, v = wave(f, x), wave(g, x)
    ff, _, _ = ambiguity(u, u, x)
    gg, _, _ = ambiguity(v, v, x)
    fg, h, freq = ambiguity(u, v, x)
    measure = (h[1]-h[0]) * (freq[1]-freq[0])
    cross_sq = abs(fg)**2
    auto_value = 2 * measure * np.sum(abs(ff * gg)**2)
    cross_value = 2 * measure * np.sum(cross_sq**2)
    # Exact phase and signs matter here, unlike in either norm.
    lag = n // 16
    row, col = n-1+lag, 3
    kernel = np.exp(-2j*pi*(h[:, None]*freq[col] - freq[None, :]*h[row]))
    transform = measure * np.sum(kernel*cross_sq)
    identity_error = abs(transform - ff[row, col]*gg[row, col].conj())
    reference = fock_purity(f, g, pi/4)
    errors = [abs(auto_value-reference), abs(cross_value-reference), identity_error]
    assert max(errors) < 1e-11
    return reference, auto_value, cross_value, max(errors)


def main():
    cases = [
        ("vac/vac", [1], [1]),
        ("01/vac", [1, 1], [1]),
        ("01/01", [1, 1], [1, 1]),
        ("01/02", [1, 1], [1, 0, -0.2]),
        ("1/2", [0, 1], [0, 0, 1]),
        ("04/04", [1, 0, 0, 0, sqrt(1.5)], [1, 0, 0, 0, sqrt(1.5)]),
        ("complex", [1, 0.3j, -0.4+0.2j], [0.2j, 1, 0.3-0.6j, -0.5j]),
    ]
    for n in (192, 384):
        print(f"N={n}   case    Fock      2*auto-product   2*cross-fourth    max error")
        for label, a, b in cases:
            f, g = unit(a), unit(b)
            p, q, s, error = grid_test(f, g, n)
            print(f"{label:9} {p:.12f} {q:.12f} {s:.12f} {error:.2g}")
            pa = fock_purity(f, g, pi/10)
            for pb in (fock_purity(g, f, pi/10), fock_purity(f, g, -pi/10)):
                assert abs(pa-pb) < 1e-13
    y = sin(pi/5)**2/4
    bound = (y/(2-y))**2
    print("pi/10: y, perturbative bound, observed ratio", y, bound, 0.0208346/bound)
    def relative(witness, gaussian):
        return (witness-gaussian)/(1-gaussian)
    print("trial R (%), two-level", 100*relative(0.9122364778271, 0.9119093369798))
    print("trial R (%), sinc endpoints", 100*relative(0.8031693168652, 0.80226),
          100*relative(0.8031693168653, 0.8022516561934))
    print("balanced input spectral upper estimate (%)",
          100*relative(0.4744253505559284, 0.26345027128745596))
    print("D_h/C", 1/(56*(70*25**3+16*24**2)))


if __name__ == "__main__":
    main()
