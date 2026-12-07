"""Independent position SVD plus enlarged-general-partner and Gaussian searches."""
from families import *
from scipy.ndimage import maximum_filter


def exact_wave(c,x):
    # Clenshaw recursion in an orthonormal Hermite basis, normalized on R.
    b1,b2=0.,0.
    for j in range(len(c)-1,-1,-1):
        b0=c[j]+np.sqrt(2/(j+1))*x*b1-np.sqrt((j+1)/(j+2))*b2
        b1,b2=b0,b1
    return np.pi**(-.25)*np.exp(-x*x/2)*b1


def grid_svd(f,g,xg,theta,L,n):
    x=np.linspace(-L,L,n)
    t,r=np.cos(theta),np.sin(theta)
    F=exact_wave(f,t*x[:,None]+r*x[None,:])
    y=-r*x[:,None]+t*x[None,:]
    w=np.tanh(xg[0])*np.exp(1j*xg[1])
    a=(1-w)/(1+w)
    gauss=(a.real/np.pi)**.25*np.exp(-a*y*y/2)
    ans=[]
    for partner in (exact_wave(g,y),gauss):
        singular=np.linalg.svd(F*partner*(x[1]-x[0]),compute_uv=False)
        sq=singular**2
        ans.append([float(np.sum(sq**2)/sum(sq)**2),float(sum(sq))])
    return ans


def full_gaussian(G,z):
    rho=z@z.conj().T
    rgrid=np.r_[0,np.arange(.025,3.01,.025),3.5,4,5,6,8,12,16]
    phase=np.arange(160)*2*np.pi/160
    # Kernel phase is exactly exp(i*(i-j)*chi), permitting a dense grid.
    ij=G.j[:,None]-G.j[None,:]
    ph=np.exp(1j*phase[:,None]*ij.ravel())
    grid=np.array([(ph@(G.kernel(r,0)*rho.conj()).ravel()).real for r in rgrid])
    peaks=(grid==maximum_filter(grid,size=3,mode=("nearest","wrap")))
    peaks[0,:]=False
    seeds=[(0.,0.),*[(rgrid[i],phase[j]) for i,j in zip(*np.where(peaks))]]
    best=(-1,None)
    for x in seeds:
        res=minimize(lambda v:-np.vdot(G.kernel(*v),rho).real,x,method="Nelder-Mead",
                     options=dict(initial_simplex=np.array([x,np.add(x,[.04,0]),np.add(x,[0,.08])]),
                                  xatol=5e-10,fatol=2e-15,maxiter=250))
        if -res.fun>best[0]:best=-res.fun,res.x
    # Analytic majorant for the finite compression for every |r|>=16.
    q=G.q
    B=q/np.cosh(16)**2/(1-q*q)
    tail=(np.sum((G.coeff*B**G.j)**2)/np.cosh(16)/np.sqrt(1-q*q))
    return *best,len(seeds),tail


def run_verify(div):
    theta=np.pi/div
    rng=np.random.default_rng(961+div)
    folder=Path(f"angle{div}")
    scores=[]
    for path in sorted(folder.glob("*.npz")):
        if path.stem.startswith(("check_","final_")):continue
        z=np.load(path)
        p,pg=float(z["p"]),float(z["pg"])
        scores.append(((p-pg)/(1-pg),p-pg,path))
    selected=[]
    for column in (0,1):
        count=0
        for row in sorted(scores,key=lambda v:-v[column]):
            if any(abs(row[0]-s[0])<1e-8 for s in selected):continue
            selected.append(row)
            count+=1
            if count >= (3 if column==0 else 1):break
    out=[]
    for _,__,path in selected:
        print("checking",path,flush=True)
        z=np.load(path)
        f,g=z["f"],z["g"]
        G=Gaussian(len(f),theta)
        pg,x,peaks,tail=full_gaussian(G,G.relative(f))
        per_size=[]
        for n,starts in [(32,10),(48,20)]:
            split=Splitter(len(f),n,theta)
            gs=[np.pad(g,(0,n-len(g))),*trial_seeds(f,n,rng,starts)]
            p,g=optimize_partner(split,f,gs)
            per_size.append([n,len(gs),float(p)])
        grids=[grid_svd(f,g,x,theta,L,N) for L,N in ((15,200),(18,288))]
        name="check_"+path.stem
        save(folder,name,f,g,p,pg,x)
        row=dict(name=name,pg=float(pg),x=list(x),peaks=peaks,tail=float(tail),
                 sizes=per_size,grids=grids,R=float((p-pg)/(1-pg)),delta=float(p-pg))
        if div==4:
            rel=G.relative(f)
            row["spectral_cap"]=float(np.linalg.eigvalsh(rel@rel.conj().T)[-1])
        print(json.dumps(row),flush=True)
        out.append(row)
        Path(f"verified{div}.json").write_text(json.dumps(out,indent=2))

if __name__=="__main__":
    run_verify(int(sys.argv[1]))
