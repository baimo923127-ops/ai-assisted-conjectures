"""Exact rational half-splitter certificate. No floating-point tests."""
import sympy as s
u,v,w,t,x = s.symbols("u v w t x",real=True)
F = s.Poly((1+(v+u)**4/16)*(1+(v-u)**4/16)*s.Rational(2,5),u,v)
# Input Bargmann norm squared = 1+4!/16=5/2.
rows = {}
cols = {}
for (i,j),c in F.terms():
    assert i%2==0
    rows.setdefault(j,{})[i]=c
    cols[j]=cols.get(j,0)+c*s.factorial2(i-1)*w**(i//2)
p = sum(s.factorial(j)*s.factorial(k)*
        sum(a*b*s.factorial(i) for i,a in row.items() if (b:=rows[k].get(i,0)))**2
        for j,row in rows.items() for k in rows)
Q=0
for j,col in cols.items():
    for (i,),a in s.Poly(col,w).terms():
        for (k,),b in s.Poly(col,w).terms():
            assert (i-k)%2==0
            Q+=s.factorial(j)*a*b*t**(i+k)*s.chebyshevt(abs(i-k)//2,x)
Q=s.expand(Q)
print("P(f,f) =",p,"; phase polynomial Q =",Q)
assert s.Poly(Q,x).degree()==2
assert all(c>=0 for c in s.Poly(Q.coeff(x,2),t).all_coeffs())
# Convex in cos(2 chi), hence both endpoints suffice. Check the rational
# upper bound by exact root counting over the closed unit interval.
cap=s.Rational(383,1000)
for sign in (-1,1):
    gap=s.Poly(cap**2-(1-t*t)*Q.subs(x,sign)**2,t)
    print("endpoint",sign,"roots in [0,1] =",gap.count_roots(0,1),
          "; gap at 0 =",gap.eval(0))
    assert gap.count_roots(0,1)==0 and gap.eval(0)>0 and gap.eval(1)>0
lower=(p-cap)/(1-cap)
assert lower>s.Rational(1,49)
print("P_G <",cap,"; R >",lower,";",float(lower))
