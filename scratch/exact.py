import sympy as sp, itertools, sys, random
I=sp.I
def cj(z): return sp.conjugate(z)
def ev(z): return sp.nsimplify(sp.expand(z)) 
def simp(z):
    z=sp.expand(z); r,i=sp.re(z),sp.im(z); return sp.nsimplify(r)+I*sp.nsimplify(i)
def Q(z):
    z=sp.radsimp(sp.expand(z)); return sp.simplify(sp.re(z))+I*sp.simplify(sp.im(z))
def kern(cs):
    n=len(cs); a=[1/cj(x) for x in cs]; t=[-x/cj(x) for x in cs]; m=n//2
    dP,dQ=(m,m-1) if n%2==0 else (m,m)
    rows=[[t[k]**j for j in range(dP+1)]+[-a[k]*t[k]**j for j in range(dQ+1)] for k in range(n)]
    N=n+1; v=[]
    for j in range(N):
        sub=sp.Matrix([[rows[k][l] for l in range(N) if l!=j] for k in range(n)])
        v.append(Q((-1)**j*sub.det(method='berkowitz')))
    return v[:dP+1], v[dP+1:]
def second(c,d): return Q((cj(c)*d-c*cj(d))/(cj(c)-cj(d)))
def miquel(cs):
    P,Qq=kern(cs); return Q(-Qq[1]/P[2])
def clif6(cs):
    P,Qq=kern(cs); return P,Qq
def tri(a,b,c): return Q(sp.Matrix([[1,a,cj(a)],[1,b,cj(b)],[1,c,cj(c)]]).det())
def cyc(a,b,c): return Q(sp.Matrix([[z,z*cj(z),cj(z)] for z in (a,b,c)]).det())
def genpos(c):
    n=len(c)
    L=[Q(cj(c[i])*c[j]-c[i]*cj(c[j])) for i in range(n) for j in range(i+1,n)]+[tri(*[c[i] for i in S]) for S in itertools.combinations(range(n),3)]+[cyc(*[c[i] for i in S]) for S in itertools.combinations(range(n),3)]
    return all(x!=0 for x in L)
if __name__=="__main__":
  random.seed(int(sys.argv[1]))
  R=int(sys.argv[2])
  while True:
      c=[sp.Integer(random.randint(-R,R))+I*random.randint(-R,R) for _ in range(6)]
      if genpos(c): break
  P,Qq=kern(c); Z=Q(-Qq[2]/P[3]); print('c',c,'Z',Z)
  Pw=Q(1/cj(Z))
  c2=[Q(ck/(1-2*sp.re(cj(ck)*Pw))) for ck in c]
  print('c2',c2)
  print('genpos c2',genpos(c2))
  P,Qq=kern(c2); print('P3',P[3])
  for i in range(2):
      sub=[c2[k] for k in range(6) if k!=i]
      pts=[miquel([sub[k] for k in S]) for S in itertools.combinations(range(5),4)]
      print('sub',i,pts)
      d=[Q(p-pts[0]) for p in pts]
      print(' collinear:',[Q(sp.im(x*cj(d[1]))) for x in d], 'dir', Q(d[1]/abs(d[1])) if False else Q(d[1]/cj(d[1])))
  