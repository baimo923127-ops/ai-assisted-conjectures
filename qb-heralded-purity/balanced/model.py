"""Finite-input beam splitters and an untruncated Gaussian-partner kernel."""
import os
for key in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[key] = "1"
import numpy as np
from math import factorial
from scipy.linalg import expm
from scipy.sparse import coo_matrix
from scipy.optimize import minimize


def unit(v):
    return v / np.linalg.norm(v)


def pack(v):
    return np.r_[v.real, v.imag]


def unpack(x):
    a,b = np.split(x,2)
    return a + 1j*b


class Splitter:
    def __init__(self, m, n, angle):
        self.m, self.n, self.k = m,n,m+n-1
        rows,cols,vals = [],[],[]
        for total in range(self.k):
            j = np.arange(total)
            off = np.sqrt((j+1)*(total-j))
            block = expm(angle*(np.diag(off,1)-np.diag(off,-1)))
            for a in range(max(0,total-n+1),min(m,total+1)):
                b = total-a
                dest = np.arange(total+1)
                rows.extend(dest*self.k+total-dest)
                cols.extend([a*n+b]*(total+1))
                vals.extend(block[:,a])
        self.u = coo_matrix((vals,(rows,cols)),shape=(self.k**2,m*n)).tocsr()

    def output(self,f,g):
        return (self.u @ np.outer(f,g).ravel()).reshape(self.k,self.k)

    def back(self,z):
        return (self.u.T @ z.ravel()).reshape(self.m,self.n)

    def purity(self,f,g):
        z = self.output(f,g)
        rho = z @ z.conj().T
        p = np.vdot(rho,rho).real
        h = 4*self.back(rho @ z)
        return p,h@g.conj(),h.T@f.conj()


def tangent(v,d):
    return d - np.vdot(v,d).real*v


def optimize_partner(split,f,seeds):
    best = (-1,None)
    for seed in seeds:
        def obj(x):
            v = unpack(x)
            g = unit(v)
            p,_,d = split.purity(f,g)
            return -p,-pack(tangent(g,d))/np.linalg.norm(v)
        res = minimize(obj,pack(unit(seed)),jac=True,method="L-BFGS-B",
                       options=dict(ftol=1e-13,gtol=2e-8,maxiter=180))
        if -res.fun>best[0]:
            best = -res.fun,unit(unpack(res.x))
    return best


class Gaussian:
    def __init__(self,m,theta,fine=False):
        self.m = m
        self.mix = Splitter(m,m,np.pi/4)
        self.q = abs(np.cos(2*theta)) if abs(np.cos(2*theta))>1e-14 else 0.
        i,j = np.indices((m,m))
        self.power = np.maximum(0,i-j)
        self.j = np.arange(m)
        self.coeff = np.array([[np.sqrt(float(factorial(2*a)/factorial(2*b)))/
                               (2**(a-b)*factorial(a-b)) if a>=b else 0.
                                for b in range(m)] for a in range(m)])
        radii = np.r_[0,np.linspace(.05,2.8,32 if fine else 13),3.3,4,5,7,10,16]
        phases = np.arange(96 if fine else 32)*2*np.pi/(96 if fine else 32)
        self.grid = [(r,a) for r in radii for a in (phases if r else [0.])]
        self.bank = np.array([self.kernel(r,a).ravel() for r,a in self.grid])

    def kernel(self,r,chi):
        u = np.tanh(r)
        v = 1/np.cosh(np.clip(r,-350,350))**2
        den = 1-self.q**2*u*u
        A = (1-self.q**2)*u*np.exp(1j*chi)/den
        B = self.q*v/den
        V = self.coeff*(A**self.power)*(B**self.j)
        return np.sqrt(v/den)*(V@V.conj().T)

    def relative(self,f):
        return self.mix.output(f,f)[::2,:]

    def gradient(self,f,Z,H):
        d = np.zeros((self.mix.k,self.mix.k),complex)
        d[::2,:] = H@Z
        b = self.mix.back(d)
        return 2*(b+b.T)@f.conj()

    def best(self,Z,extra=4):
        rho = Z@Z.conj().T
        values = (self.bank@rho.conj().ravel()).real
        order = np.argsort(-values)
        seeds = []
        for idx in order:
            r,a = self.grid[idx]
            w = np.tanh(r)*np.exp(1j*a)
            if all(abs(w-v)>.22 for v in seeds):
                seeds.append(w)
                if len(seeds)>=extra: break
        def obj(x):
            return -np.vdot(rho,self.kernel(*x)).real
        best = (values[order[0]],self.grid[order[0]])
        for w in seeds:
            x0 = [np.arctanh(abs(w)),np.angle(w)]
            res = minimize(obj,x0,method="Nelder-Mead",options=dict(
                initial_simplex=np.array([x0,np.add(x0,[.07,0]),np.add(x0,[0,.18])]),
                xatol=2e-7,fatol=1e-13,maxiter=150))
            if -res.fun>best[0]: best = -res.fun,res.x
        return best
