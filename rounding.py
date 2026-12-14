"""Exact rational check of the board coefficient for the analytic constant 5/sqrt(2*pi).

No floating point is used. An optional --witness flag prints the rational
upper bounds for Mathlib's pi_lower_bound tactic. Run with Python 3.10+.
"""
from fractions import Fraction as Q
from math import gcd, isqrt
from sys import argv
def ensure(cond):
    if not cond:raise ArithmeticError('invalid coefficient certificate')
def atan_bounds(r,terms):
    # Alternating Taylor sums enclose arctan(1/r) between successive truncations.
    a=sum((Q((-1)**i,(2*i+1)*r**(2*i+1)) for i in range(terms)),Q(0))
    b=a+Q((-1)**terms,(2*terms+1)*r**(2*terms+1))
    return min(a,b),max(a,b)
def bounds():
    # Machin's identity pi = 16 arctan(1/5) - 4 arctan(1/239).
    x,y=atan_bounds(5,93)
    u,v=atan_bounds(239,30)
    return 16*x-4*v,16*y-4*u
def best():
    lo,hi=bounds()
    # Maintain consecutive fractions a/b < 5/sqrt(2*pi) < c/d.
    a,b,c,d=1,1,2,1
    limit=10**40
    while a+c<limit and b+d<limit:
        n,m=a+c,b+d
        if 2*hi*n*n<25*m*m:a,b=n,m
        elif 2*lo*n*n>25*m*m:c,d=n,m
        else:raise ArithmeticError('need narrower pi bounds')
    ensure(2*hi*a*a<25*b*b and 2*lo*c*c>25*d*d)
    ensure(max(a,b,c,d)<limit and gcd(c,d)==1)
    # Since cb-ad=1, any fraction between them is a positive integer
    # combination of these two numerator/denominator vectors.
    ensure(c*b-a*d==1 and max(a+c,b+d)>=limit)
    return Q(a,b),Q(c,d)
def radicals():
    _,upper=best()
    threshold=Q(25,2)/upper**2
    # The resulting inequalities are rechecked from scratch by Lean.
    scale=10**190
    x=0
    series=[]
    for n in range(1,155):
        squared=(2*scale+x)*scale
        x=1+isqrt(squared-1)
        ensure((x-1)**2<squared<=x*x)
        u=Q(x,scale)
        series.append(u)
        if u<=2-(threshold/2**(n+1))**2:return threshold,series
    raise ArithmeticError('increase precision')
if __name__=='__main__':
    l,r=best()
    threshold,seq=radicals()
    if '--witness' in argv:
        print('  pi_lower_bound ['+',\n    '.join(map(str,seq))+']')
    else:
        print('lower',l)
        print('upper',r)
        print('determinant',r.numerator*l.denominator-l.numerator*r.denominator)
        print('sum of numerators',l.numerator+r.numerator)
        print('sufficient lower bound for pi',threshold)
        print('upper radical bounds checked',len(seq))
        print('PASS. The upper fraction is the least rational above 5/sqrt(2*pi) with both integers at most 40 digits.')

