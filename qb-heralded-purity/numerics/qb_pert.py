"""Check a leading-order perturbation formula for the non-Gaussian advantage.
phi = (|0> + eps|N>)/norm, N>=3. Predicted (r=sin th, t=cos th):
  1 - P_gauss ~ 2 eps^2 c_N,  c_N = 1 - t^(2N) - r^(2N)
  gain = P_opt - P_gauss ~ 2 eps^2 d_N,  d_N = 4 (rt)^(2N)/c_N for even N, 0 for odd N.
"""
import numpy as np
from scipy.optimize import minimize
from qb_fast import transfer, purity_and_grad, best_gauss

def best_gen(f, th, N=30, starts=8, seed=3):
    A = transfer(f, N, th)
    rng = np.random.default_rng(seed)
    def obj(p):
        P, dP = purity_and_grad(p[:N] + 1j * p[N:], A)
        return -P, -2 * np.concatenate([dP.real, dP.imag])
    inits = [np.r_[1.0, np.zeros(2 * N - 1)]] + [rng.normal(size=2 * N) * np.tile(np.exp(-0.3 * np.arange(N)), 2) for _ in range(starts)]
    best = 0
    for p0 in inits:
        res = minimize(obj, p0, jac=True, method='L-BFGS-B', options={'maxiter': 20000, 'ftol': 1e-16, 'gtol': 1e-12})
        best = max(best, -res.fun)
    return best

for th, Ns in ((np.pi / 4, (3, 4, 5, 6)), (np.pi / 6, (3, 4))):
    t, r = np.cos(th), np.sin(th)
    for Nn in Ns:
        c = 1 - t**(2 * Nn) - r**(2 * Nn)
        d = 4 * (r * t)**(2 * Nn) / c if Nn % 2 == 0 else 0.0
        for eps in (0.05, 0.1, 0.2):
            f = np.zeros(Nn + 1); f[0] = 1; f[Nn] = eps; f /= np.linalg.norm(f)
            pg, _ = best_gauss(f, th, N=60)
            pa = best_gen(f, th)
            print(f'th={th:.4f} N={Nn} eps={eps:.2f}  (1-Pg)/(2eps^2)={(1-pg)/(2*eps**2):.5f} [c={c:.5f}]  gain/(2eps^2)={(pa-pg)/(2*eps**2):+.6f} [d={d:.6f}]', flush=True)
