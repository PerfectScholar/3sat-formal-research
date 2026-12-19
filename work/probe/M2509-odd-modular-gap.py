from pathlib import Path
exec(Path("work/probe/M2509-dyadic-fixed-obstruction.py").read_text().split("rng=Random(2509)")[0])
rng=Random(12509)
for n in [4,5,6]:
    for t in range(1000):
        A=[[3*rng.randint(1,4) for _ in range(n-1)]+[2]]
        if sum(A[0])%2:continue
        init,new=close2(A,n,True)
        if new is not None and len(init)==len(new):
            print(n,A,'init',init,'fixed',new,flush=True);quit()

