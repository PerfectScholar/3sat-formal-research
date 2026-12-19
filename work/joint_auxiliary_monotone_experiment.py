"""Bounded SAT synthesis of two six-literal boundaries with positive exterior literals.

Only clauses with auxiliaries and at most one exterior block are needed for
the monotone search. A selected row constrains the singleton choices its
auxiliary phase permits. Every singleton pair must have a common phase.
For every phase both assignments with one block empty and the other full
must violate a selected row. A solver result is experimental evidence.
"""

from argparse import ArgumentParser
from contextlib import nullcontext
from itertools import combinations, product
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess

solver = Path(__file__).resolve().parent / "lean-4.36.0-rc2-windows/bin/cadical.exe"
parser = ArgumentParser(description=__doc__)
parser.add_argument("auxiliaries", type=int, choices=(4, 5))
parser.add_argument("--certificate-dir", type=Path)
args = parser.parse_args()
k = args.auxiliaries
states = range(1 << k)
public = (range(1,7),range(7,13))
internal = range(13,13+k)
count = 0
constraints = []

def fresh():
    global count
    count += 1
    return count

def off(lit, state):
    return bool(state & (1 << (abs(lit)-13))) != (lit > 0)

available = {(i,y): fresh() for b in public for i in b for y in states}
for i in public[0]:
    for j in public[1]:
        witnesses = []
        for y in states:
            witness = fresh()
            witnesses.append(witness)
            constraints.extend(([-witness,available[i,y]],[-witness,available[j,y]]))
        constraints.append(witnesses)
constraints.extend(([available[1,0]],[available[7,0]]))
for boundary in public:
    for y in states:
        for triple in combinations(boundary,3):
            constraints.append([-available[i,y] for i in triple])
rejects = {(side,y): [] for side in (0,1) for y in states}
selected = {}
for side, boundary in enumerate(public):
    for np in range(3):
        for p in combinations(boundary, np):
            for na in range(1, 4-np):
                for a in combinations(internal, na):
                    for signs in product((-1,1), repeat=na):
                        signed = tuple(x*s for x,s in zip(a,signs))
                        clause = p + signed
                        if clause not in selected:
                            selected[clause] = fresh()
                        take = selected[clause]
                        for y in states:
                            if all(off(lit,y) for lit in signed):
                                rejects[side,y].append(take)
                                for i in boundary:
                                    if i not in p:
                                        constraints.append([-take,-available[i,y]])
constraints.extend(rejects.values())
print(k,count,len(constraints),flush=True)
directory = TemporaryDirectory() if args.certificate_dir is None else nullcontext(args.certificate_dir)
with directory as td:
    cnf = Path(td) / "joint.cnf"
    command = [solver, "-q", "-c", "1250000", cnf]
    if args.certificate_dir is not None:
        cnf.parent.mkdir(parents=True, exist_ok=True)
        proof = cnf.with_suffix(".lrat")
        if cnf.exists() or proof.exists():
            parser.error("joint.cnf or joint.lrat already exists in the certificate directory")
        command = [solver, "-q", "-c", "1250000", "--lrat=true", "--binary=true", cnf, proof]
    with cnf.open("w", encoding="ascii") as stream:
        stream.write(f"p cnf {count} {len(constraints)}\n")
        stream.writelines(" ".join(map(str,row)) + " 0\n" for row in constraints)
    try:
        res = subprocess.run(command,timeout=95,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    except subprocess.TimeoutExpired:
        print("solver time limit reached", flush=True)
        raise SystemExit(0)
    print("solver result", res.returncode,flush=True)
    print(*(line for line in res.stdout.splitlines() if not line.startswith("v ")),sep="\n")
    if res.returncode == 10:
        assignment = {int(s) for l in res.stdout.splitlines() if l.startswith("v ") for s in l[2:].split()}
        answer = [list(c) for c,v in selected.items() if v in assignment]
        for y in states:
            for boundary in public:
                assert any(all(abs(lit)>=13 and off(lit,y) or abs(lit) in boundary and lit>0 for lit in row) for row in answer)
        for i in public[0]:
            for j in public[1]:
                assert any(all(i in c or j in c or any(abs(lit)>=13 and not off(lit,y) for lit in c) for c in answer) for y in states)
        print(answer)
