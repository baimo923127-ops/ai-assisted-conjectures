"""One last cutoff increase, independent SVD, and text coefficient exports."""
from verify import *


def finish(div):
    theta=np.pi/div
    rng=np.random.default_rng(2357+div)
    folder=Path(f"angle{div}")
    prev=json.loads(Path(f"verified{div}.json").read_text())
    out=[]
    for rec in prev:
        z=np.load(folder/(rec["name"]+".npz"))
        f,g,pg,x=z["f"],z["g"],float(z["pg"]),z["x"]
        n=72
        split=Splitter(len(f),n,theta)
        gs=[np.pad(g,(0,n-len(g))),*trial_seeds(f,n,rng,12)]
        p,g=optimize_partner(split,f,gs)
        name="final_"+rec["name"][6:]
        save(folder,name,f,g,p,pg,x)
        row=dict(rec,name=name,R=float((p-pg)/(1-pg)),delta=float(p-pg),
                 sizes=rec["sizes"]+[[n,len(gs),float(p)]],
                 grid72=grid_svd(f,g,x,theta,19,320))
        out.append(row)
        print(json.dumps(row),flush=True)
    for tag,field in [("R","R"),("D","delta")]:
        row=max(out,key=lambda d:d[field])
        z=np.load(folder/(row["name"]+".npz"))
        data=[]
        for j,g in enumerate(z["g"]):
            f=z["f"][j] if j<len(z["f"]) else 0j
            data.append([j,f.real,f.imag,g.real,g.imag])
        note=f"theta=pi/{div}  criterion={field}  source={row['name']}  phi dimension={len(z['f'])}"
        np.savetxt(folder/(tag+".txt"),data,header=note+"\nn  Re(phi)  Im(phi)  Re(gamma)  Im(gamma)",
                   fmt=["%d"]+["%.17g"]*4)
    Path(f"final{div}.json").write_text(json.dumps(out,indent=2))

if __name__=="__main__":
    finish(int(sys.argv[1]))
