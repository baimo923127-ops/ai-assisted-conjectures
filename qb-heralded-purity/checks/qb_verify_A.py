"""Independent checks of Codex task A (do not reuse its code).
1) Fock: closed form P(phi, S(s,chi)|0>) vs qb_fast transfer tensor at random (s,chi).
2) sinc: Gaussian-pump purity via (i) 2D quadrature of formula (11) and (ii) edge-aligned grid SVD of the box kernel
   Psi(x,y)=1[|x-y|<=1] g(x+y) with trapezoid endpoint weights + Richardson; and the trial pump e^{-u^2}(1+.11u^2-.09u^4).
"""
import numpy as np
from scipy import integrate, optimize
from qb_fast import transfer, purity_and_grad, sq_vac
th = np.pi/4
f = np.array([1.0, 1.0])/np.sqrt(2)
A = transfer(f, 120, th)
rng = np.random.default_rng(0)
err = 0
for _ in range(8):
    s, chi = rng.uniform(0, 1.5), rng.uniform(0, 2*np.pi)
    P = purity_and_grad(sq_vac(s, chi, 120), A)[0]
    x = np.tanh(s)
    for sign in (+1, -1):
        Pf = np.sqrt(1-x*x)/16*(14+4*x*sign*np.cos(chi)+x*x)
        if sign == 1: e1 = abs(P-Pf)
        else: e2 = abs(P-Pf)
    err = max(err, min(e1, e2))
print('Fock closed form max |diff| over 8 random (s,chi):', err)

# (11) by quadrature
def G(a):
    val = integrate.dblquad(lambda q, p: max(2-abs(p)-abs(q), 0)*np.exp(-a*(p*p+q*q)), -2, 2, lambda p: -(2-abs(p)), lambda p: 2-abs(p), epsabs=1e-13, epsrel=1e-13)[0]
    return 0.5*np.sqrt(a/np.pi)*val
res = optimize.minimize_scalar(lambda a: -G(a), bounds=(0.3, 3), method='bounded', options={'xatol': 1e-10})
print(f'quadrature: Gaussian max purity {-res.fun:.12f} at a={res.x:.6f}')

def grid_purity(gfun, nbox):
    h = 1.0/nbox                     # |x-y|<=1 edges fall on grid points
    T = 6.0
    x = np.arange(-T, T+h/2, h)
    X, Y = np.meshgrid(x, x, indexing='ij')
    D = np.abs(np.rint((X-Y)/h)).astype(int)
    w = np.where(D < nbox, 1.0, np.where(D == nbox, 0.5, 0.0))
    M = w*gfun(X+Y)*h
    s = np.linalg.svd(M, compute_uv=False)**2
    return (s**2).sum()/s.sum()**2
a0 = res.x
gauss = lambda u: np.exp(-a0*u*u)
trial = lambda u: np.exp(-u*u)*(1+0.11*u*u-0.09*u**4)
for name, gf in (('Gaussian a*', gauss), ('Codex trial', trial)):
    vals = [grid_purity(gf, n) for n in (40, 80, 160)]
    rich = vals[2] + (vals[2]-vals[1])/3
    print(name, ['%.9f' % v for v in vals], 'Richardson(h^2):', '%.9f' % rich)
