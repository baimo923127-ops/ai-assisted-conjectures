"""Check: 50:50 BS reduced purity P(phi,gamma) vs ambiguity-function formula
P = (1/pi) * Int |chi_phi(u)|^2 |chi_gamma(u)|^2 d^2u,  chi(q,p) = Int psi*(x-q/2) psi(x+q/2) e^{ipx} dx.
For phi=gamma this is Hahn-Takagi Eq.(8) and equals 2*||f||_{U3}^8 (U3 recursion: ||f||_U3^8 = Int_h ||Delta_h f||_U2^4).
"""
import numpy as np
from numpy.polynomial.hermite import hermval
from math import factorial, pi, sqrt

L, n = 9.0, 288
x = np.linspace(-L, L, n, endpoint=False); dx = x[1] - x[0]

def fock(k, x):
    c = np.zeros(k + 1); c[k] = 1
    return hermval(x, c) * np.exp(-x**2 / 2) / sqrt(2**k * factorial(k) * sqrt(pi))

def state(coefs, x):
    v = sum(c * fock(k, x) for k, c in enumerate(coefs))
    return v / np.sqrt(np.sum(abs(v)**2) * dx)

def purity_svd(f, g):
    # |Psi(x,y)> = f((x+y)/sqrt2) g((y-x)/sqrt2), evaluated by interpolation on the grid
    X, Y = np.meshgrid(x, x, indexing="ij")
    u, v = (X + Y) / sqrt(2), (Y - X) / sqrt(2)
    fi = np.interp(u.ravel(), x, f.real, left=0, right=0) + 1j * np.interp(u.ravel(), x, f.imag, left=0, right=0)
    gi = np.interp(v.ravel(), x, g.real, left=0, right=0) + 1j * np.interp(v.ravel(), x, g.imag, left=0, right=0)
    Psi = (fi * gi).reshape(n, n) * dx
    s = np.linalg.svd(Psi, compute_uv=False)
    p = s**2; p /= p.sum()
    return np.sum(p**2)

def chi_abs2(f):
    # |chi(q,p)|^2 on grid q = shifts by integer steps (q = 2*m*dx so x +- q/2 is on grid), p via FFT
    m_max = n // 4
    rows = []
    for m in range(-m_max, m_max):
        a = np.roll(f, -m)          # f(x + m dx)
        b = np.roll(f, m)           # f(x - m dx)
        prod = np.conj(b) * a
        rows.append(np.abs(np.fft.fft(prod) * dx)**2)
    dq = 2 * dx; dp = 2 * pi / (n * dx)
    return np.array(rows), dq, dp

def purity_chi(f, g):
    A, dq, dp = chi_abs2(f); B, _, _ = chi_abs2(g)
    return np.sum(A * B) * dq * dp / pi

def u3_8(f):
    # ||f||_U3^8 = Int_h Int_xi |FT(f(.+h) conj f(.))(xi)|^4 dxi dh, FT with e^{-2 pi i x xi}
    tot = 0.0
    for h in range(-n // 4, n // 4):
        prod = np.roll(f, -h) * np.conj(f)
        F = np.fft.fft(prod) * dx      # samples at xi = k/(n dx)
        tot += np.sum(np.abs(F)**4) * (1 / (n * dx)) * dx
    return tot

cases = {
    "vac,vac": ([1], [1]),
    "(0+1)/r2, same": ([1, 1], [1, 1]),
    "(0+1)/r2, vac": ([1, 1], [1]),
    "|1>,|1>": ([0, 1], [0, 1]),
    "(0+r1.5*4), same": ([1, 0, 0, 0, sqrt(1.5)], [1, 0, 0, 0, sqrt(1.5)]),
    "(0+1)/r2, (0-0.2*2)": ([1, 1], [1, 0, -0.2]),
}
for name, (a, b) in cases.items():
    f, g = state(a, x), state(b, x)
    line = f"{name:22s} SVD={purity_svd(f, g):.6f}  chi-formula={purity_chi(f, g):.6f}"
    if a == b:
        line += f"  2*U3^8={2 * u3_8(f):.6f}"
    print(line)
