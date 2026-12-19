from pathlib import Path
exec(Path("work/probe/M2505-search.py").read_text().split("rng=Random(22505)")[0])
rng=Random(22506)
for n in [5,6,7,8]:
    for k in range(200):
        tail=[rng.randint(-6,6) for _ in range(n-2)]
        a=[4,0]+tail
        b=[0,4]+[x+4*rng.randint(-2,2) for x in tail]
        if gcd(*a)!=1 or gcd(*b)!=1 or sum(a)%2 or sum(b)%2 or sum(a)%4!=sum(b)%4: continue
        diff=[(y-x)//4 for x,y in zip(a,b)]
        if sum(diff)%2!=1: continue
        B=close([a,b],n)
        if B is not None:
            print(n,[a,b],B,'hidden primitive difference',diff,flush=True)
            raise SystemExit
print('no candidate')

