"""Vectorized probe of the Quesada-Branczyk conjecture (arXiv:1805.06868, PRA 98, 043813):
fixed |phi> on port a, maximize output purity over |gamma> on port b; compare with best squeezed vacuum.
Psi(g) = sum_n g_n A_n is linear in g; analytic gradient of P = Tr(rho^2)/Tr(rho)^2.
"""
import numpy as np
from math import lgamma
from scipy.optimize import minimize

LF = np.array([lgamma(i + 1) for i in range(600)])


def transfer(f, N, th):
    """A[n,k,l]: output amplitude <k,l| U_BS |phi>|n> (U_BS: a^+ -> t a^+ + r b^+, b^+ -> -r a^+ + t b^+)."""
    t, r = np.cos(th), np.sin(th)
    M = len(f)
    K = M + N - 1
    A = np.zeros((N, K, K))
    for m in range(M):
        if f[m] == 0:
            continue
        i = np.arange(m + 1)
        ci = np.exp(LF[m] - LF[i] - LF[m - i]) * t**i * r**(m - i)
        for n in range(N):
            j = np.arange(n + 1)
            cj = np.exp(LF[n] - LF[j] - LF[n - j]) * (-r)**j * t**(n - j)
            k = i[:, None] + j[None, :]
            l = (m - i)[:, None] + (n - j)[None, :]
            val = np.exp(-0.5 * (LF[m] + LF[n]) + 0.5 * (LF[k] + LF[l])) * ci[:, None] * cj[None, :]
            np.add.at(A[n], (k, l), float(f[m]) * val)
    return A


def purity_and_grad(g, A):
    Psi = np.tensordot(g, A, axes=(0, 0))
    rho = Psi @ Psi.conj().T
    T1 = np.real(np.trace(rho))
    T2 = np.real(np.vdot(rho, rho))
    P = T2 / T1**2
    dT2 = 2 * np.einsum('nkl,kl->n', A, (rho @ Psi).conj()).conj()  # dT2/d conj(g_n)
    dT1 = np.einsum('nkl,kl->n', A, Psi.conj()).conj()
    dP = dT2 / T1**2 - 2 * T2 * dT1 / T1**3
    return P, dP


def sq_vac(r, chi, N):
    c = np.zeros(N, complex)
    k = np.arange((N + 1) // 2)
    k = k[2 * k < N]
    c[2 * k] = (-np.exp(1j * chi) * np.tanh(r))**k * np.exp(0.5 * LF[2 * k] - k * np.log(2) - LF[k])
    return c / np.sqrt(np.cosh(r))


def best_gauss(f, th, N=90):
    A = transfer(f, N, th)
    obj = lambda p: -purity_and_grad(sq_vac(p[0], p[1], N), A)[0]
    best = (0, None)
    for r0 in np.linspace(-1.6, 1.6, 17):
        for chi0 in (0, np.pi / 2, np.pi, 3 * np.pi / 2):
            res = minimize(obj, [r0, chi0], method='Nelder-Mead', options={'xatol': 1e-9, 'fatol': 1e-13, 'maxiter': 2000})
            if -res.fun > best[0]:
                best = (-res.fun, res.x)
    # polish
    res = minimize(obj, best[1], method='Nelder-Mead', options={'xatol': 1e-12, 'fatol': 1e-15, 'maxiter': 4000})
    return max(best[0], -res.fun), res.x


def best_general(f, th, N=40, starts=30, seed=1):
    A = transfer(f, N, th)
    rng = np.random.default_rng(seed)
    def obj(p):
        g = p[:N] + 1j * p[N:]
        P, dP = purity_and_grad(g, A)
        return -P, -2 * np.concatenate([dP.real, dP.imag])
    best = (0, None)
    for s in range(starts):
        p0 = rng.normal(size=2 * N) * np.tile(np.exp(-0.25 * np.arange(N)), 2)
        res = minimize(obj, p0, jac=True, method='L-BFGS-B', options={'maxiter': 20000, 'ftol': 1e-15, 'gtol': 1e-11})
        if -res.fun > best[0]:
            g = res.x[:N] + 1j * res.x[N:]
            best = (-res.fun, g / np.linalg.norm(g))
    return best


if __name__ == '__main__':
    import sys
    a = np.pi / 4
    cases = [('(|0>+|1>)/sqrt2', np.array([1.0, 1.0]) / np.sqrt(2)),
             ('cos.3|0>+sin.3|1>', np.array([np.cos(.3), np.sin(.3)])),
             ('cos.6|0>+sin.6|1>', np.array([np.cos(.6), np.sin(.6)])),
             ('(|0>+|2>)/sqrt2', np.array([1.0, 0, 1.0]) / np.sqrt(2)),
             ('(|0>-|2>)/sqrt2', np.array([1.0, 0, -1.0]) / np.sqrt(2)),
             ('|1>', np.array([0.0, 1.0]))]
    for th in (np.pi / 4, np.pi / 6, np.pi / 10):
        for name, f in cases:
            pg, xg = best_gauss(f, th)
            pa, ga = best_general(f, th)
            print(f'th={th:.4f} phi={name:18s} Gauss={pg:.10f} (r,chi)=({xg[0]:+.5f},{xg[1] % (2*np.pi):.5f})  general={pa:.10f}  diff={pa - pg:+.3e}  |g|^2[:6]={np.round(np.abs(ga[:6])**2, 4)}', flush=True)
