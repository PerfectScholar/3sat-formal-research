from pathlib import Path
exec(Path("work/probe/M2505-search.py").read_text().split("rng=Random(22505)")[0])

def dyadic(A,n,k=40):
    rows=[]
    for row in A:
        if sum(row)%2: return None
        rows.append(list(row)+[sum(row)//2])
    M=1<<k
    rows=[[x%M for x in r] for r in rows]
    B={}
    while k:
        pivot=next(((i,r) for i in range(n) for r in rows if r[i]&1),None)
        if pivot:
            i,p=pivot
            m=sum((x&1)<<j for j,x in enumerate(p[:n]))
            if add(B,m,p[n]&1)<0:return None
            rows=[[(p[i]*x-r[i]*y)%M for x,y in zip(r,p)] for r in rows]
        else:
            if any(r[n]&1 for r in rows):return None
            rows=[[x//2 for x in r] for r in rows];M//=2;k-=1
    return B

def quotient(A,n,B):
    keys=[0]+[(1<<i)^(1<<j) for i in range(n) for j in range(i+1,n)]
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
    active=[i for i in range(len(reps)) if any(r[i] for r in lifted)]
    return [[r[i] for i in active] for r in lifted],[reps[i] for i in active]
def close2(A,n,extra):
    B=dyadic(A,n)
    if B is None:return None,None
    init=B.copy()
    for _ in range(n+2):
        L,reps=quotient(A,n,B)
        cols=nullcols(L,len(reps))
        if any(not any(c) for c in cols): return init,None
        same={}; changes=0
        results=[]
        for k,col in enumerate(cols):
            first=next(x for x in col if x)
            unit=tuple(x/first for x in col)
            if unit in same:
                j,y=same[unit]
                if abs(first)!=abs(y): return init,None
                results.append((reps[k]^reps[j],int(first!=y)))
            else:same[unit]=(k,first)
        if extra:
            G=dyadic(L,len(reps))
            if G is None:return init,None
            for mask,rhs in G.values():
                source=0
                for i,p in enumerate(reps):
                    if (mask>>i)&1:source^=p
                results.append((source,rhs^(mask.bit_count()%2)))
        for m,b in results:
            p=add(B,m,b)
            if p<0:return init,None
            changes+=p
        if changes==0:return init,B
    return init,B

rng=Random(2508)
for n in [4,5,6,7]:
    for t in range(3000):
        A=[[rng.randint(-5,5) for _ in range(n)] for _ in range(rng.choice([1,2,2,3]))]
        if any(sum(a)%2 for a in A):continue
        init,old=close2(A,n,False)
        if old is None:continue
        _,new=close2(A,n,True)
        if new is None or len(new)>len(old):
            print(n,A,'initial',init,'old fixed',old,'new',new,flush=True)
            if new is None:quit()
    else:continue
    break

