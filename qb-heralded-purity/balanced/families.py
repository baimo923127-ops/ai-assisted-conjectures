"""Project Gaussian combs onto 16 Fock levels and refine without symmetry constraints."""
from refine import *


def oscillator(x,n):
    a=np.exp(-x*x/2)/np.pi**.25
    vals=[a]
    if n>1: vals.append(np.sqrt(2)*x*a)
    for j in range(2,n):
        vals.append(np.sqrt(2/j)*x*vals[-1]-np.sqrt((j-1)/j)*vals[-2])
    return np.array(vals)


def projected_combs(m):
    x=np.linspace(-14,14,1401)
    basis=oscillator(x,m)
    k=np.arange(-10,11)[:,None]
    for offset in [0,.5]:
        for spacing in [2.2,3.2,4.0]:
            for width in [.22,.42,.65]:
                for envelope in [.8,1.35,2.2]:
                    for phase in [0,np.pi/2]:
                        centers=k+offset
                        packets=np.exp(-.5*((x-spacing*centers)/width)**2)
                        weights=np.exp(-.5*(centers/envelope)**2+1j*phase*centers**2)
                        yield unit(basis @ (weights*packets).sum(axis=0))


def run(div):
    theta=np.pi/div
    folder=Path(f"angle{div}")
    m,n=16,20
    split,G=Splitter(m,n,theta),Gaussian(m,theta)
    rng=np.random.default_rng(383+div)
    batch=[]
    for k,f in enumerate(projected_combs(m)):
        g=np.pad(f,(0,n-m))
        p=split.purity(f,g)[0]
        z=G.relative(f)
        pg=max((G.bank@(z@z.conj().T).conj().ravel()).real)
        batch.append(((p-pg)/(1-pg),k,f,g))
    chosen=sorted(batch,key=lambda a:-a[0])[:3]
    paths=list(folder.glob("local*.npz"))
    def score(path):
        z=np.load(path)
        return (z["p"]-z["pg"])/(1-z["pg"])
    for j,path in enumerate(sorted(paths,key=score,reverse=True)[:2]):
        z=np.load(path)
        chosen.append((0,"v"+str(j),z["f"],np.pad(z["g"],(0,n-len(z["g"])))))
    for _,k,f,g in chosen:
        p,g=optimize_partner(split,f,[g]+trial_seeds(f,n,rng,4))
        pgg,x=G.best(G.relative(f))
        save(folder,f"family0_{k}",f,g,p,pgg,x)
        ans=refine(f,g,split,G,True,rounds=18)
        save(folder,f"familyR_{k}",*ans)
        ans=refine(ans[0],ans[1],split,G,False,rounds=12)
        save(folder,f"familyD_{k}",*ans)

if __name__=="__main__":
    run(int(sys.argv[1]))
