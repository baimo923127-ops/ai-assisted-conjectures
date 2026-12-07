"""Seeded unrestricted complex search; save a witness pair for each candidate."""
from model import *
import sys, json, time
from pathlib import Path
from functools import lru_cache


def trial_seeds(f,n,rng,count):
    v = np.zeros(n,complex)
    v[:min(n,len(f))] = f[:n]
    vac = np.eye(1,n).ravel()
    return [vac,v]+[(rng.normal(size=n)+1j*rng.normal(size=n))*
                    np.exp(-np.arange(n)*(.04+.12*rng.random())) for _ in range(count)]


def save(folder,label,f,g,p,pg,x):
    R = (p-pg)/(1-pg)
    np.savez(folder/(label+".npz"),f=f,g=g,p=p,pg=pg,x=x)
    print(json.dumps(dict(label=label,R=round(R,10),delta=round(p-pg,10),
                          p=p,pg=pg)),flush=True)
    return R,p-pg,label


def polish(f0,g0,split,G,ratio):
    # Exchange method. Each fixed Gaussian gives a smooth upper constraint on
    # the objective of this maximization. Recompute the true numerical envelope.
    cuts = [(0.,0.),*[(.8,j*np.pi/2) for j in range(4)]]
    f,g = f0,g0
    best = (-np.inf,None)
    def evaluate(f,g):
        p = split.purity(f,g)[0]
        pg,x = G.best(G.relative(f),extra=3)
        return (p-pg)/((1-pg) if ratio else 1), (f,g,p,pg,x)
    start = evaluate(f,g)
    best = start
    cuts.append(start[1][-1])
    w = np.r_[pack(f),pack(g),start[0]]
    for it in range(12):
        kernels = [G.kernel(*x) for x in cuts]
        @lru_cache(maxsize=1)
        def cons(xbytes):
            x = np.frombuffer(xbytes)
            a,b = unpack(x[:2*len(f)]),unpack(x[2*len(f):-1])
            f1,g1 = unit(a),unit(b)
            p,df,dg = split.purity(f1,g1)
            Z = G.relative(f1)
            rho = Z@Z.conj().T
            dg = pack(tangent(g1,dg))/np.linalg.norm(b)
            vals,jac = [],[]
            for H in kernels:
                pg = np.vdot(rho,H).real
                h = G.gradient(f1,Z,H)
                den = (1-pg) if ratio else 1.
                weight = (1-x[-1]) if ratio else 1.
                vals.append(p-pg-x[-1]*den)
                grad = pack(tangent(f1,df-weight*h))/np.linalg.norm(a)
                jac.append(np.r_[grad,dg,-den])
            return np.array(vals),np.array(jac)
        grad = np.zeros_like(w)
        grad[-1] = -1
        res = minimize(lambda x:-x[-1],w,jac=lambda x:grad,method="SLSQP",
                       constraints=[dict(type="ineq",fun=lambda x:cons(x.tobytes())[0],
                                         jac=lambda x:cons(x.tobytes())[1])],
                       bounds=[(None,None)]*(len(w)-1)+[(-1,.99)],
                       options=dict(maxiter=90,ftol=2e-10))
        w = res.x.copy()
        f,g = unit(unpack(w[:2*len(f)])),unit(unpack(w[2*len(f):-1]))
        result = evaluate(f,g)
        if result[0]>best[0]: best = result
        if w[-1]-result[0]<8e-7: break
        cuts.append(result[1][-1])
        w[-1] = result[0]
    return best[1]


def main(div):
    rng = np.random.default_rng(1973+div)
    m=n=13
    theta = np.pi/div
    folder = Path(f"angle{div}")
    folder.mkdir(exist_ok=True)
    G,split = Gaussian(m,theta),Splitter(m,n,theta)
    candidates = []
    for k in range(32):
        f = rng.normal(size=m)+1j*rng.normal(size=m)
        if k<10:
            f *= np.exp(-np.arange(m)*rng.uniform(0,.18))
        elif k<22:
            period = [2,3,4,6][k%4]
            f[np.arange(m)%period!=0] = 0
            f[0] += 1.5
            f += .006*(rng.normal(size=m)+1j*rng.normal(size=m))
        elif k<28:
            f *= .02
            f[0],f[4] = 1,[.2,.6,1,1.6,2.5,4][k-22]
        else:
            per = [3,4,5,6][k-28]
            f *= .002
            f[0],f[per] = .7,1.
        f=unit(f)
        p,g = optimize_partner(split,f,trial_seeds(f,n,rng,3))
        pg,x = G.best(G.relative(f))
        candidates.append(save(folder,f"seed{k:02}",f,g,p,pg,x))
    for ratio in (True,False):
        ranking = sorted(candidates,key=lambda rec:rec[0 if ratio else 1],reverse=True)
        labels = list(dict.fromkeys([c[2] for c in ranking[:4]]+
                                    [max(candidates[:10],key=lambda v:v[0 if ratio else 1])[2]]))
        for label in labels:
            z = np.load(folder/(label+".npz"))
            result = polish(z["f"],z["g"],split,G,ratio)
            save(folder,("R" if ratio else "D")+label,*result)

if __name__=="__main__":
    main(int(sys.argv[1]))
