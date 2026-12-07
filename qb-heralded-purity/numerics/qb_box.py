"""Ideal sinc PMF without tail truncation: work in the Fourier-conjugate picture.
Psi(x,y) = phi(x-y) gamma(x+y)  --(F x F, a local unitary)-->  phi^(k1-k2)/2) gamma^((k1+k2)/2),
and phi = sinc  <->  phi^ = box. So: Psi(x,y) = B(x - y) * g(x + y), B = indicator(|v| <= 1) (cell-averaged),
g = arbitrary pump (in the conjugate picture). Gaussian pumps stay Gaussian (complex width = chirp).
Smooth pump g(u) = sum_{k<Kb} c_k h_k(u / w). Compare best Gaussian vs best smooth non-Gaussian, check convergence in n.
"""
import numpy as np
from numpy.polynomial.hermite import hermvander
from math import factorial, pi
from scipy.optimize import minimize
import sys


class Grid:
    def __init__(self, n, L, sub=8):
        self.x = np.linspace(-L, L, n)
        dx = self.x[1] - self.x[0]
        I, J = np.meshgrid(np.arange(n), np.arange(n), indexing='ij')
        self.K = I + J
        self.u = -2 * L + np.arange(2 * n - 1) * dx
        # cell-averaged box: average indicator(|x - y| <= 1) over a sub x sub subgrid of each cell
        off = (np.arange(sub) + 0.5) / sub - 0.5
        V = (self.x[I] - self.x[J])
        acc = np.zeros_like(V)
        for a in off:
            for b in off:
                acc += (np.abs(V + (a - b) * dx) <= 1.0)
        self.B = acc / sub**2
        self.n = n

    def purity(self, gam):
        Psi = self.B * gam[self.K]
        rho = Psi @ Psi.conj().T
        T1 = np.real(np.trace(rho)); T2 = np.real(np.vdot(rho, rho))
        return T2 / T1**2, Psi, rho, T1, T2

    def grad(self, gam):
        P, Psi, rho, T1, T2 = self.purity(gam)
        G = (2 * (rho @ Psi) / T1**2 - 2 * T2 * Psi / T1**3) * self.B
        m = 2 * self.n - 1
        gk = np.bincount(self.K.ravel(), weights=G.real.ravel(), minlength=m) + 1j * np.bincount(self.K.ravel(), weights=G.imag.ravel(), minlength=m)
        return P, gk


def hb(u, w, Kb):
    s = u / w
    norm = np.array([1 / np.sqrt(2**k * factorial(k) * np.sqrt(pi)) for k in range(Kb)])
    return hermvander(s, Kb - 1) * norm[None, :] * np.exp(-s**2 / 2)[:, None]


def gauss(u, a, b=0.0):
    return np.exp(-(a + 1j * b) * u**2)


def best_gaussian(G):
    cand = max((G.purity(gauss(G.u, a))[0], a) for a in np.geomspace(0.01, 10, 300))
    r = minimize(lambda q: -G.purity(gauss(G.u, np.exp(q[0]), q[1]))[0], [np.log(cand[1]), 0.0], method='Nelder-Mead',
                 options={'xatol': 1e-11, 'fatol': 1e-15, 'maxiter': 3000})
    return -r.fun, np.exp(r.x[0]), r.x[1]


if __name__ == '__main__':
    Kb = int(sys.argv[1]) if len(sys.argv) > 1 else 20
    n_opt = int(sys.argv[2]) if len(sys.argv) > 2 else 500
    L = float(sys.argv[3]) if len(sys.argv) > 3 else 5.0
    G = Grid(n_opt, L)
    PG, aG, bG = best_gaussian(G)
    print(f'[opt grid n={n_opt}, L={L}] best Gaussian pump: purity {PG:.8f}  a={aG:.6f} chirp b={bG:.2e}', flush=True)
    best = (0, None)
    for wf in (1.0, 1.4, 2.0):
        w = wf / np.sqrt(2 * aG)
        Bm = hb(G.u, w, Kb)
        def obj(q):
            c = q[:Kb] + 1j * q[Kb:]
            P, gk = G.grad(Bm @ c)
            gc = Bm.T @ gk
            return -P, -2 * np.concatenate([gc.real, gc.imag])
        c0 = np.linalg.lstsq(Bm, gauss(G.u, aG, bG), rcond=None)[0]
        for s in range(3):
            q0 = np.concatenate([c0.real, c0.imag]) + (0 if s == 0 else 0.15) * np.random.default_rng(10 + s).normal(size=2 * Kb)
            r = minimize(obj, q0, jac=True, method='L-BFGS-B', options={'maxiter': 10000, 'ftol': 1e-15, 'gtol': 1e-12})
            print(f'  Kb={Kb} w={w:.4f} start {s}: smooth pump purity {-r.fun:.8f}  gain {-r.fun - PG:+.4e}', flush=True)
            if -r.fun > best[0]:
                best = (-r.fun, w, r.x)
    P, w, q = best
    c = q[:Kb] + 1j * q[Kb:]
    np.save(f'qb_box_K{Kb}.npy', np.concatenate([[w], q]))
    for n, LL in ((500, 5.0), (800, 5.0), (800, 7.0), (1200, 7.0)):
        H = Grid(n, LL)
        PGh = best_gaussian(H)[0]
        PS = H.purity(hb(H.u, w, Kb) @ c)[0]
        print(f'check n={n} L={LL}: best Gaussian {PGh:.8f}  smooth optimum {PS:.8f}  gain {PS - PGh:+.4e}', flush=True)
    gs = hb(G.u, w, Kb) @ c
    gs /= np.max(np.abs(gs))
    idx = np.argsort(np.abs(G.u))[:1]
    print('pump |g(u)| samples (u, |g|, arg g):', [(round(float(G.u[i]), 2), round(float(abs(gs[i])), 4), round(float(np.angle(gs[i])), 3)) for i in range(0, 2 * n_opt - 1, (2 * n_opt - 1) // 24)], flush=True)
