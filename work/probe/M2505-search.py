from fractions import Fraction as F
from math import gcd,lcm
from random import Random
def rref(rows,n):
    a=[list(map(F,row)) for row in rows]
    piv=[]; k=0
    for j in range(n):
        p=next((i for i in range(k,len(a)) if a[i][j]),None)
        if p is None: continue
        a[k],a[p]=a[p],a[k]
        d=a[k][j]; a[k]=[x/d for x in a[k]]
        for i in range(len(a)):
            if i!=k and a[i][j]:
                d=a[i][j]; a[i]=[x-d*y for x,y in zip(a[i],a[k])]
        piv.append(j); k+=1
    return a,piv
def nullcols(rows,n):
    a,piv=rref(rows,n); free=[j for j in range(n) if j not in piv]
    return [tuple((F(int(j==k)) if j in free else -a[piv.index(j)][k]) for k in free) for j in range(n)]
def reduce(B,m,b=0):
    for k,(v,t) in reversed(sorted(B.items())):
        if m>>k&1: m^=v; b^=t
    return m,b
def add(B,m,b):
    m,b=reduce(B,m,b)
    if m==0: return -1 if b else 0
    B[m.bit_length()-1]=(m,b)
    return 1
def parity(row):
    return (0,1) if sum(row)%2 else (sum((x%2)<<i for i,x in enumerate(row)), int(sum(row)%4==2))
def close(A,n):
    B={}
    for row in A:
        if add(B,*parity(row))<0: return None
    keys=[0]+[(1<<i)^(1<<j) for i in range(n) for j in range(i+1,n)]
    for _ in range(n+2):
        reps=[]; forms={}
        for p in keys:
            m,b=reduce(B,p)
            if m not in forms:
                forms[m]=(len(reps),b,p); reps.append(p)
        index={p:(forms[reduce(B,p)[0]][0],forms[reduce(B,p)[0]][1]^reduce(B,p)[1]) for p in keys}
        lifted=[]
        for j in range(n):
            for row in A:
                r=[0]*len(reps)
                for i,x in enumerate(row):
                    k,flip=index[(1<<i)^(1<<j)]
                    r[k]+=(-1 if flip else 1)*x
                lifted.append(r)
        cols=nullcols(lifted,len(reps))
        if any(not any(c) for c in cols): return None
        same={}; changes=0
        for k,col in enumerate(cols):
            first=next(x for x in col if x)
            unit=tuple(x/first for x in col)
            if unit in same:
                j,y=same[unit]
                if abs(first)!=abs(y): return None
                progress=add(B,reps[k]^reps[j],int(first!=y))
                if progress<0: return None
                changes+=progress
            else: same[unit]=(k,first)
        if changes==0: return B
    return B
def primitive(row):
    d=lcm(*(x.denominator for x in row)); out=[int(d*x) for x in row]; g=gcd(*out) or 1
    return [x//g for x in out]
rng=Random(22505)
for n in [5,6,7]:
    for k in range(2000):
        a=[rng.randint(-4,4) for _ in range(n)]
        if sum(a)%2 or gcd(*a)!=1: continue
        b=[1]*5+[0]*(n-5)
        A=[a,[x+4*y for x,y in zip(a,b)]]
        if gcd(*A[1])!=1: continue
        B=close(A,n)
        if B is None: continue
        rs=[primitive(r) for r in rref(A,n)[0]]
        BB=B.copy(); reject=False
        for r in rs:
            if add(BB,*parity(r))<0: reject=True; break
        if reject:
            print(n,A,'fixed board',B,'primitive RREF',rs,flush=True)
            break
    else: continue
    break

