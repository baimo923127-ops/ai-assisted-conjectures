"""JSA purity: Psi(x,y) = phi(x - y) * gamma(x + y) (symmetric group-velocity matching, 50:50 BS picture).
phi = sinc phase-matching function (fixed). Maximize heralded purity over arbitrary pump gamma (sampled on
the grid of u = x + y) and compare with the best Gaussian pump exp(-(a + i b) u^2).
Analytic gradient: dT2/dconj(Psi) = 2 rho Psi, then sum along anti-diagonals (u index = i + j).
"""
import numpy as np
from scipy.optimize import minimize
import sys

n = int(sys.argv[1]) if len(sys.argv) > 1 else 240
L = float(sys.argv[2]) if len(sys.argv) > 2 else 24.0
x = np.linspace(-L, L, n)
dx = x[1] - x[0]
I, J = np.meshgrid(np.arange(n), np.arange(n), indexing='ij')
V = x[I] - x[J]            # x - y
K = I + J                  # index of u = x + y on grid u_k = 2*(-L) + k*dx, k = 0..2n-2
u = -2 * L + np.arange(2 * n - 1) * dx
PHI = np.sinc(V / np.pi)   # sin(v)/v


def purity(gam):
    Psi = PHI * gam[K]
    rho = Psi @ Psi.conj().T
    T1 = np.real(np.trace(rho)); T2 = np.real(np.vdot(rho, rho))
    return T2 / T1**2, Psi, rho, T1, T2


def obj(p):
    gam = p[:2 * n - 1] + 1j * p[2 * n - 1:]
    P, Psi, rho, T1, T2 = purity(gam)
    G = 2 * (rho @ Psi) / T1**2 - 2 * T2 * Psi / T1**3   # dP/dconj(Psi) (times 1, Wirtinger)
    G = G * PHI                                           # chain to gamma[K]
    gk = np.bincount(K.ravel(), weights=G.real.ravel(), minlength=2 * n - 1) + 1j * np.bincount(K.ravel(), weights=G.imag.ravel(), minlength=2 * n - 1)
    return -P, -2 * np.concatenate([gk.real, gk.imag])


def gauss(a, b):
    return np.exp(-(a + 1j * b) * u**2)


if __name__ == '__main__':
    best = (0, None)
    for a in np.geomspace(1e-3, 1.0, 40):
        for b in np.linspace(-0.2, 0.2, 21):
            P = purity(gauss(a, b))[0]
            if P > best[0]:
                best = (P, (a, b))
    res = minimize(lambda q: -purity(gauss(np.exp(q[0]), q[1]))[0], [np.log(best[1][0]), best[1][1]], method='Nelder-Mead', options={'xatol': 1e-10, 'fatol': 1e-14})
    PG = -res.fun; aG, bG = np.exp(res.x[0]), res.x[1]
    print(f'grid n={n} L={L}: best Gaussian pump purity {PG:.8f} at a={aG:.6f}, b={bG:.2e}', flush=True)
    g0 = gauss(aG, bG)
    p0 = np.concatenate([g0.real, g0.imag])
    rng = np.random.default_rng(0)
    bestP = PG
    for s in range(4):
        start = p0 + (0 if s == 0 else 0.05) * rng.normal(size=p0.size) * np.concatenate([np.abs(g0), np.abs(g0)])
        r = minimize(obj, start, jac=True, method='L-BFGS-B', options={'maxiter': 6000, 'ftol': 1e-15, 'gtol': 1e-12})
        print(f'  start {s}: general pump purity {-r.fun:.8f}  gain over Gaussian {-r.fun - PG:+.3e}', flush=True)
        if -r.fun > bestP:
            bestP = -r.fun
            np.save(f'qb_sinc_gamma_n{n}.npy', r.x)
