"""Robustness check for the sinc-PMF pump optimization.
(1) Re-evaluate the saved grid optimum on finer / larger grids (linear interpolation of gamma).
(2) Optimize a SMOOTH pump gamma(u) = sum_{k<Kb} c_k h_k(u / w) (Hermite functions, complex c, scale w)
    on a fine grid, then re-evaluate the optimum on a much finer and larger grid.
"""
import numpy as np
from numpy.polynomial.hermite import hermvander
from math import factorial, pi
from scipy.optimize import minimize
import sys


class Grid:
    def __init__(self, n, L):
        self.x = np.linspace(-L, L, n)
        self.dx = self.x[1] - self.x[0]
        I, J = np.meshgrid(np.arange(n), np.arange(n), indexing='ij')
        self.K = I + J
        self.u = -2 * L + np.arange(2 * n - 1) * self.dx
        self.PHI = np.sinc((self.x[I] - self.x[J]) / np.pi)
        self.n = n

    def purity(self, gam):
        Psi = self.PHI * gam[self.K]
        rho = Psi @ Psi.conj().T
        T1 = np.real(np.trace(rho)); T2 = np.real(np.vdot(rho, rho))
        return T2 / T1**2, Psi, rho, T1, T2

    def grad_gamma(self, gam):
        P, Psi, rho, T1, T2 = self.purity(gam)
        G = (2 * (rho @ Psi) / T1**2 - 2 * T2 * Psi / T1**3) * self.PHI
        m = 2 * self.n - 1
        gk = np.bincount(self.K.ravel(), weights=G.real.ravel(), minlength=m) + 1j * np.bincount(self.K.ravel(), weights=G.imag.ravel(), minlength=m)
        return P, gk   # gk = dP/dconj(gamma)


def hermite_basis(u, w, Kb):
    s = u / w
    H = hermvander(s, Kb - 1)
    norm = np.array([1 / np.sqrt(2**k * factorial(k) * np.sqrt(pi)) for k in range(Kb)])
    return H * norm[None, :] * np.exp(-s**2 / 2)[:, None]


def gauss(u, a, b):
    return np.exp(-(a + 1j * b) * u**2)


if __name__ == '__main__':
    Kb = int(sys.argv[1]) if len(sys.argv) > 1 else 24
    # (1) re-evaluate saved grid optimum
    try:
        p = np.load('qb_sinc_gamma_n240.npy')
        m = (p.size) // 2
        g240 = p[:m] + 1j * p[m:]
        u240 = -48 + np.arange(m) * (48 / 239)
        for n, L in ((240, 24), (480, 24), (480, 36), (720, 36)):
            G = Grid(n, L)
            gi = np.interp(G.u, u240, g240.real, left=0, right=0) + 1j * np.interp(G.u, u240, g240.imag, left=0, right=0)
            print(f'saved grid optimum re-evaluated on n={n}, L={L}: purity {G.purity(gi)[0]:.6f}', flush=True)
    except FileNotFoundError:
        print('no saved grid optimum')
    # (2) smooth optimization on n=360, L=30
    G = Grid(360, 30.0)
    bestG = max(((G.purity(gauss(G.u, a, 0))[0], a) for a in np.geomspace(0.02, 2, 200)))
    print(f'Gaussian pump on n=360,L=30: purity {bestG[0]:.6f} at a={bestG[1]:.5f}', flush=True)
    w0 = 1 / np.sqrt(2 * bestG[1])   # Gaussian exp(-a u^2) = h_0(u/w0) up to norm
    best = (0, None)
    for w in (w0, 1.3 * w0, 1.7 * w0):
        B = hermite_basis(G.u, w, Kb)
        def obj(q):
            c = q[:Kb] + 1j * q[Kb:]
            P, gk = G.grad_gamma(B @ c)
            gc = B.T @ gk      # dP/dconj(c) (B real)
            return -P, -2 * np.concatenate([gc.real, gc.imag])
        c0 = np.linalg.lstsq(B, gauss(G.u, bestG[1], 0), rcond=None)[0]
        for s in range(3):
            q0 = np.concatenate([c0.real, c0.imag]) + (0 if s == 0 else 0.1) * np.random.default_rng(s).normal(size=2 * Kb)
            r = minimize(obj, q0, jac=True, method='L-BFGS-B', options={'maxiter': 8000, 'ftol': 1e-15, 'gtol': 1e-12})
            print(f'  smooth basis Kb={Kb} w={w:.4f} start {s}: purity {-r.fun:.6f}', flush=True)
            if -r.fun > best[0]:
                best = (-r.fun, (w, r.x))
    w, q = best[1]
    c = q[:Kb] + 1j * q[Kb:]
    np.save(f'qb_sinc_smooth_K{Kb}.npy', np.concatenate([[w], q]))
    for n, L in ((360, 30), (600, 30), (600, 45), (900, 45)):
        H = Grid(n, L)
        PG = max(H.purity(gauss(H.u, a, 0))[0] for a in np.geomspace(0.02, 2, 120))
        PS = H.purity(hermite_basis(H.u, w, Kb) @ c)[0]
        print(f'check n={n} L={L}: best Gaussian {PG:.6f}   smooth optimum {PS:.6f}   gain {PS - PG:+.4e}', flush=True)
