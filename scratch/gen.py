import sys, itertools
sys.path.insert(0,'.')
from gq import *
from fractions import Fraction as Fr
c=[G(3,-6),G(6,-3),G(1,2),G(-2,-1),G(0,-4),G(4,0)]
def sa(i,n): return [k for k in range(n+1) if k!=i]  # succAbove i : Fin n -> Fin (n+1)
def concyc(z):
    M=[[G(w.n2()),G(w.r),G(w.i),G(1)] for w in z]; return det(M).r
# for sub i (omit i), family omit j (index into sub)
plan={}
for i in [4,5,0]:
    sub=sa(i,5)
    fams=[]
    for j in range(5):
        fam=[sub[k] for k in sa(j,4)]
        m=miquel([c[k] for k in fam]); fams.append((j,fam,m))
    plan[i]=fams
    print(i,[(j,fam,m) for j,fam,m in fams])
