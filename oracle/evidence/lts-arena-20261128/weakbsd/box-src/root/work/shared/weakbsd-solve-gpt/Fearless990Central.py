#!/usr/bin/env python3
"""Rational central-value interval for 990b1 under its known modularity,
positive root number and coefficient bound. Uses standard bounds on pi."""
from fractions import Fraction as Q
from math import factorial
from Fearless990b1 import coefficients
N=990; model=(1,-1,0,-10734,430740); M=256
a=coefficients(N,model,M)
sqrtlo=Q(31464,1000); sqrthi=Q(31465,1000)
assert sqrtlo**2<N<sqrthi**2
pilo=Q(314159,100000); pihi=Q(314160,100000)
xlo=2*pilo/sqrthi; xhi=2*pihi/sqrtlo
assert 0<xlo<xhi<1
def expneg(x,n): return sum((-x)**j/Q(factorial(j)) for j in range(n+1))
qlo=expneg(xhi,9); qhi=expneg(xlo,10)
assert Q(4,5)<qlo<qhi< Q(83,100)
lower=sum(Q(a[n],n)*(qlo if a[n]>=0 else qhi)**n for n in range(1,M+1))
upper=sum(Q(a[n],n)*(qhi if a[n]>=0 else qlo)**n for n in range(1,M+1))
tail=qhi**(M+1)*(Q(M+1)/(1-qhi)+qhi/(1-qhi)**2)
assert lower>tail
print("q0 interval",float(qlo),float(qhi))
print("Central L(1) interval",float(2*(lower-tail)),float(2*(upper+tail)))
print("tail",float(tail),"positive", lower>tail)
