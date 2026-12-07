"""Local joint ascent with an independently re-evaluated Gaussian envelope."""
from search import *


def refine(f,g,split,G,ratio,rounds=11):
    # Small trust boxes prevent the alternative Gaussian maximizer from
    # moving far during an individual exchange step.
    cuts = [(0.,0.)]
    pg,xg = G.best(G.relative(f),extra=5)
    p = split.purity(f,g)[0]
    best = (f,g,p,pg,xg)
    score = lambda p,pg:(p-pg)/(1-pg if ratio else 1)
    radius = .075
    prior = []
    for i in range(rounds):
        f,g,p,pg,xg = best
        Z = G.relative(f)
        rho = Z @ Z.conj().T
        order = np.argsort(-(G.bank@rho.conj().ravel()).real)
        picks = []
        for idx in order:
            r,a = G.grid[idx]
            v = np.tanh(r)*np.exp(1j*a)
            if all(abs(q-v)>.19 for q in picks):
                picks.append(v)
                cuts.append((r,a))
                if len(picks)>=6: break
        cuts = cuts[-6:] + prior[-6:] + [xg]
        hs = np.array([G.kernel(*pair) for pair in cuts])
        w = np.r_[pack(f),pack(g),score(p,pg)]
        @lru_cache(maxsize=1)
        def constraint(xbytes):
            x = np.frombuffer(xbytes)
            a,b = unpack(x[:2*len(f)]),unpack(x[2*len(f):-1])
            f1,g1 = unit(a),unit(b)
            val,df,dg = split.purity(f1,g1)
            rel = G.relative(f1)
            denorms = (hs.reshape(len(hs),-1) @ (rel@rel.conj().T).conj().ravel()).real
            den = 1-denorms if ratio else np.ones_like(denorms)
            df_weight = 1-x[-1] if ratio else 1
            gg = pack(tangent(g1,dg))/np.linalg.norm(b)
            jac = [np.r_[pack(tangent(f1,df-df_weight*G.gradient(f1,rel,h)))/
                          np.linalg.norm(a),gg,-d] for h,d in zip(hs,den)]
            return val-denorms-x[-1]*den,np.array(jac)
        grad = np.zeros_like(w)
        grad[-1] = -1
        opts = dict(maxiter=40,ftol=2e-10)
        res = minimize(lambda x:-x[-1],w,jac=lambda x:grad,method="SLSQP",
                       constraints=[dict(type="ineq",fun=lambda x:constraint(x.tobytes())[0],
                                         jac=lambda x:constraint(x.tobytes())[1])],
                       bounds=[(v-radius,v+radius) for v in w[:-1]]+[(-1,.99)],options=opts)
        ff = unit(unpack(res.x[:2*len(f)]))
        gg = unit(unpack(res.x[2*len(f):-1]))
        pp = split.purity(ff,gg)[0]
        pgg,xx = G.best(G.relative(ff),extra=5)
        prior.append(xx)
        if pgg<1-1e-8 and score(pp,pgg)>score(p,pg):
            best = ff,gg,pp,pgg,xx
            radius = min(.12,radius*1.15)
        else:
            radius *= .56
    return best


def main_refine(div):
    theta=np.pi/div
    m,n=16,18
    rng=np.random.default_rng(121+div)
    G,split=Gaussian(m,theta),Splitter(m,n,theta)
    folder=Path(f"angle{div}")
    labels=[p.stem for p in sorted(folder.glob("*.npz")) if p.stem.startswith(("Rseed","Dseed","seed"))]
    rank=[]
    for label in labels:
        z=np.load(folder/(label+".npz"))
        d=z["p"]-z["pg"]
        rank.append((float(d/(1-z["pg"])),float(d),label))
    for ratio in (True,False):
        top=[]
        for row in sorted(rank,key=lambda v:-v[0 if ratio else 1]):
            if all(abs(row[0]-old[0])>1e-7 for old in top):
                top.append(row)
            if len(top)>=3:break
        for _,__,label in top:
            z=np.load(folder/(label+".npz"))
            f=unit(np.pad(z["f"],(0,m-len(z["f"]))))
            g=np.pad(z["g"],(0,n-len(z["g"])))
            p,g=optimize_partner(split,f,[g]+trial_seeds(f,n,rng,4))
            ans=refine(f,g,split,G,ratio)
            save(folder,("localR_" if ratio else "localD_")+label,*ans)

if __name__=="__main__":
    main_refine(int(sys.argv[1]))
