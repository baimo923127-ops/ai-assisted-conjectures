"""Cover the entire Gaussian parameter space with an explicit interpolation error.

The mesh error is analytic. FFT and matrix evaluations here use binary64.
"""
from model import *
from pathlib import Path
import json


def cover(G,f):
    L=6
    scale=512
    count=8192
    rho=G.relative(f)
    rho=rho@rho.conj().T
    offset=G.j[:,None]-G.j[None,:]
    idx=(offset+G.m-1).ravel()
    best=0.
    for j in range(scale*L+1):
        h=G.kernel(j/scale,0)
        coeff=(h*rho.conj()).ravel()
        bins=(np.bincount(idx,weights=coeff.real)+1j*np.bincount(idx,weights=coeff.imag))
        freq=np.zeros(count,complex)
        freq[np.arange(1-G.m,G.m) % count]=bins
        # Sign reversal merely reorders the periodic phase grid.
        best=max(best,np.fft.fft(freq).real.max())
    err=((np.sqrt(7)+1)/scale**2+(G.m-1)**2*(2*np.pi/count)**2)/8
    q=G.q
    tail=(np.sum((G.coeff*(q/np.cosh(L)**2/(1-q*q))**G.j)**2)/
          (np.cosh(L)*np.sqrt(1-q*q)))
    return float(best),float(err),float(tail)


if __name__=="__main__":
    records=[]
    for div in (4,6,10):
        rows=json.loads(Path(f"final{div}.json").read_text())
        for key in ("R","delta"):
            row=max(rows,key=lambda v:v[key])
            z=np.load(Path(f"angle{div}")/(row["name"]+".npz"))
            G=Gaussian(len(z["f"]),np.pi/div)
            peak,err,tail=cover(G,z["f"])
            upper=max(peak+err,tail)
            p=row["sizes"][-1][-1]
            rec=dict(div=div,criterion=key,name=row["name"],grid_peak=peak,
                     mesh_error=err,tail=tail,pg_upper=upper,pg_found=row["pg"],
                     R_lower=(p-upper)/(1-upper),delta_lower=p-upper)
            assert upper>=row["pg"]-1e-12
            records.append(rec)
            print(json.dumps(rec),flush=True)
    Path("cover.json").write_text(json.dumps(records,indent=2))
