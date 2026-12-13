"""Exact independent verifier, Python standard library. Run with python3 -B."""
import json, subprocess
from copy import deepcopy
from fractions import Fraction as Q
from pathlib import Path
from math import comb
def require(test):
    if not test: raise ValueError('invalid certificate')
def check(row,params):
    d,c,e=row['d'],Q(row['c']),row['e']
    require((d,c)==params and e in (0,1))
    q=list(map(Q,row['q']))
    a=list(map(Q,row['gegen']))
    require(q and q[-1] and sum(q)==1 and len(a)==2*len(q)+e)
    require(a[0]>0 and min(a)>=0)
    B=sum(a)/a[0]
    require(B==Q(row['ratio']) and type(row['upper']) is int and int(B)==row['upper'])
    # Explicit generating function for Gegenbauer with lambda=(d-2)/2.
    def rising(x,n):
        z=Q(1)
        for i in range(n): z*=x+i
        return z
    lam=Q(d-2,2)
    # Degree <= m and equality on m+1 distinct rationals.
    for j in range(len(a)):
        t=Q(2*j,len(a)-1)-1
        val=Q(0)
        for k,b in enumerate(a):
            p=sum((-1)**i*rising(lam,k-i)*comb(k,i)*rising(k-2*i+1,i)*(2*t)**(k-2*i)
                  for i in range(k//2+1))/rising(2*lam,k)
            val+=p*b
        require(val==(t-c)*(1+t)**e*sum(b*t**i for i,b in enumerate(q))**2)
if __name__=='__main__':
    print(subprocess.check_output(['date','+%F'],text=True).strip())
    data=json.loads(Path(__file__).with_name('spherical_certs_v1.json').read_text())['certs']
    params=[(d,Q(1,2)) for d in range(4,25)]+[(6,Q(1,4)),(7,Q(1,3)),(22,Q(1,6)),(23,Q(1,3))]
    require(len(data)==len(params))
    bad=0
    for row,pair in zip(data,params):
        check(row,pair)
        for key in row:
            for i in range(len(row[key]) if isinstance(row[key],list) else 1):
                r=deepcopy(row)
                if isinstance(r[key],list): r[key][i]=str(Q(r[key][i])+Q(1,99991))
                elif isinstance(r[key],int): r[key]+=1
                else: r[key]=str(Q(r[key])+Q(1,99991))
                try: check(r,pair)
                except ValueError: bad+=1
                else: raise RuntimeError((pair,key,i))
        print(pair[0],str(pair[1]),row['ratio'],row['upper'])
    print('PASS',len(data),'rejected mutations',bad)
