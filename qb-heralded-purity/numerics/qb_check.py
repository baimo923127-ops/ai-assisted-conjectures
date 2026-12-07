"""Independent check of the candidate counterexample (theta=pi/4, phi=(|0>+|1>)/sqrt2).
Different method: two-mode wavefunction on a position grid instead of Fock-space transfer tensors.
Psi(x1,x2) = phi(t x1 - r x2) * gamma(r x1 + t x2)  (passive rotation of coordinates);
purity of reduced state = sum of squared singular values^2 of the discretized kernel.
"""
import numpy as np
from numpy.polynomial.hermite import hermval
from math import factorial, pi
import sys
sys.path.insert(0, '.')
from qb_fast import transfer, purity_and_grad, sq_vac, best_general


def hermite_fn(n, x):
    c = np.zeros(n + 1); c[n] = 1
    return hermval(x, c) * np.exp(-x**2 / 2) / np.sqrt(2**n * factorial(n) * np.sqrt(pi))


def wavefn(coeffs, x):
    return sum(c * hermite_fn(n, x) for n, c in enumerate(coeffs) if abs(c) > 0)


def grid_purity(fc, gc, th, L=9.0, n=900):
    x = np.linspace(-L, L, n)
    dx = x[1] - x[0]
    X1, X2 = np.meshgrid(x, x, indexing='ij')
    t, r = np.cos(th), np.sin(th)
    # mode a carries phi, mode b carries gamma; BS mixes coordinates
    Psi = wavefn(fc, t * X1 - r * X2) * wavefn(gc, r * X1 + t * X2)
    s = np.linalg.svd(Psi * dx, compute_uv=False)
    p = s**2 / np.sum(s**2)
    return np.sum(p**2), -np.sum(p[p > 1e-300] * np.log(p[p > 1e-300]))


if __name__ == '__main__':
    th = np.pi / 4
    f = np.array([1.0, 1.0]) / np.sqrt(2)
    Pa, ga = best_general(f, th, N=40, starts=12, seed=7)
    N = len(ga)
    A = transfer(f, N, th)
    print('Fock-space optimum purity', Pa)
    for sign in (+1, -1):
        Pg, Sg = grid_purity(f, ga, sign * th)
        print(f'grid check (BS sign {sign:+d}): purity {Pg:.10f}  entropy {Sg:.8f}')
    # Gaussian scan on fine grid, both methods
    AG = transfer(f, 100, th)
    grid = [(purity_and_grad(sq_vac(r, chi, 100), AG)[0], r, chi) for r in np.linspace(-1.5, 1.5, 301) for chi in np.linspace(0, 2 * np.pi, 145)[:-1]]
    grid.sort(reverse=True)
    print('best squeezed vacuum on 301x144 grid (Fock N=100):', grid[0])
    r0, chi0 = grid[0][1], grid[0][2]
    from qb_fast import best_gauss
    pg, xg = best_gauss(f, th, N=100)
    print('polished Gaussian optimum:', pg, xg)
    print('grid-method purity at Gaussian optimum:', grid_purity(f, sq_vac(xg[0], xg[1], 100), th))
    print('large |r| check:', [round(purity_and_grad(sq_vac(r, c, 100), AG)[0], 4) for r in (1.5, -1.5) for c in (0, np.pi / 2, np.pi, 3 * np.pi / 2)])
    np.save('qb_counterexample_gamma.npy', ga)
