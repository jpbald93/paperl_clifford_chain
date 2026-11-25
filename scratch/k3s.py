import sympy as sp, sys
sys.path.insert(0,'.')
from exact import kern, Q, cj, I
s=sp.symbols('s',real=True)
c=[sp.Rational(1,2)+I/3, -1+I, -sp.Rational(1,2)-I, 2-I, (1+2*I)*s]
P,Qq=kern(c)
num=sp.factor(sp.numer(sp.together(P[0])))
print(sp.Poly(sp.numer(sp.together(sp.expand(P[0]))),s).degree())
print(sp.factor(sp.together(P[0])))
