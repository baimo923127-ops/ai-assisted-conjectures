"""Independent checks of Codex task B with Claude's own complex Fock code (not Codex's model.py)."""
import numpy as np
from math import lgamma
from scipy.optimize import minimize
LF = np.array([lgamma(i+1) for i in range(800)])
def transfer(f, N, th):
    t, r = np.cos(th), np.sin(th); M = len(f); K = M+N-1
    A = np.zeros((N, K, K), complex)
    for m in range(M):
        if f[m] == 0: continue
        i = np.arange(m+1); ci = np.exp(LF[m]-LF[i]-LF[m-i])*t**i*r**(m-i)
        for n in range(N):
            j = np.arange(n+1); cj = np.exp(LF[n]-LF[j]-LF[n-j])*(-r)**j*t**(n-j)
            k = i[:, None]+j[None, :]; l = (m-i)[:, None]+(n-j)[None, :]
            val = np.exp(-0.5*(LF[m]+LF[n])+0.5*(LF[k]+LF[l]))*ci[:, None]*cj[None, :]
            np.add.at(A[n], (k, l), f[m]*val)
    return A
def purity(g, A):
    Psi = np.tensordot(g, A, axes=(0, 0)); rho = Psi@Psi.conj().T
    return np.real(np.vdot(rho, rho))/np.real(np.trace(rho))**2
def sq_vac(r, chi, N):
    c = np.zeros(N, complex); k = np.arange(0, (N+1)//2); k = k[2*k < N]
    c[2*k] = (-np.exp(1j*chi)*np.tanh(r))**k*np.exp(0.5*LF[2*k]-k*np.log(2)-LF[k]); return c/np.sqrt(np.cosh(r))
def PG(f, th, N=220, rmax=3.5):
    A = transfer(f, N, th)
    best = (0, 0, 0)
    for r in np.linspace(0, rmax, 71):
        for chi in np.linspace(0, 2*np.pi, 72, endpoint=False):
            p = purity(sq_vac(r, chi, N), A)
            if p > best[0]: best = (p, r, chi)
    res = minimize(lambda x: -purity(sq_vac(x[0], x[1], N), A), best[1:], method='Nelder-Mead', options={'xatol': 1e-10, 'fatol': 1e-14})
    return max(best[0], -res.fun), res.x
th = np.pi/4
# certificate state
f = np.zeros(5, complex); f[0] = 1; f[4] = np.sqrt(1.5); f /= np.linalg.norm(f)
pself = purity(f, transfer(f, 5, th)); pg, x = PG(f, th)
print(f'cert state: P(f,f)={pself:.12f} (exact 2203883/5120000={2203883/5120000:.12f}); P_G={pg:.9f} at r={x[0]:.4f}; R>={(pself-pg)/(1-pg):.5f}')
# best-R candidate at pi/4
d = np.loadtxt('../balanced/angle4/R.txt', comments='#')
phi = d[:, 1]+1j*d[:, 2]; gam = d[:, 3]+1j*d[:, 4]
phi /= np.linalg.norm(phi); gam /= np.linalg.norm(gam)
pw = purity(gam, transfer(phi, len(gam), th)); pg, x = PG(phi, th)
print(f'R candidate: witness purity={pw:.10f} (Codex 0.47150539); P_G={pg:.9f} at r={x[0]:.4f} (Codex 0.26345027); R>={(pw-pg)/(1-pg):.5f}')
