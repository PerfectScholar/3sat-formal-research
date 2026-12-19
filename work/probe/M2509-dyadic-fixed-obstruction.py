from pathlib import Path
exec(Path("work/probe/M2508-dyadic-product-search.py").read_text().split("rng=Random(2508)")[0])
from itertools import product
rng=Random(2509)
for n in [5,6,7,8]:
    for t in range(2500):
        A=[[rng.randint(-7,7) for _ in range(n)] for _ in range(rng.choice([1,1,2,2,3]))]
        if any(sum(a)%2 for a in A): continue
        init,new=close2(A,n,True)
        if new is None: continue
        sat=any(all(sum(c*s for c,s in zip(row,z))==0 for row in A) for z in product([-1,1],repeat=n))
        if not sat:
            print(n,A,'init',init,'fixed',new,flush=True)
            if len(init)==len(new):quit()
    else:continue
    break

