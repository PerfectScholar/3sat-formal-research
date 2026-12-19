from collections import Counter, defaultdict
import csv
from pathlib import Path
from statistics import median
with Path('outputs/3sat-runs.csv').open() as f:
    rows = list(csv.DictReader(f))
with Path('outputs/3sat-summary.csv').open() as f:
    summary = list(csv.DictReader(f))
print(len(rows),len(rows)//5,Counter(r['reference'] for r in rows if r['stage']=='K0'))
for fam in ('tseitin_unsat','tseitin_sat','random_4.26'):
    for n in (9,12,15,18,24,30,36,45,60,72,96):
        print(fam,n,' | '.join('{} {} {} {}'.format(r['stage'],r['completed'],r['median_steps'],r['median_branches'])
                               for r in summary if r['family']==fam and int(r['variables'])==n))
    group=[r for r in rows if r['family']==fam]
    for stage in ('K0','K1','K2','K3-CDCL','K3-affine'):
        sample=[r for r in group if r['stage']==stage]
        print(stage,Counter(r['result'] for r in sample),'fallback',Counter(r['fallback'] for r in sample),
              'branches',sum(int(r['branches']) for r in sample),'learned',sum(int(r['learned_clauses']) for r in sample))
    print()
compare=[r for r in rows if r['family']=='random_4.26' and r['result']!='CAP']
paired=defaultdict(dict)
for r in compare:
    if r['stage'] in ('K3-CDCL','K3-affine'):
        paired[r['seed']][r['stage']]=r
ratios=[int(x['K3-affine']['steps'])/int(x['K3-CDCL']['steps']) for x in paired.values()
        if all(k in x for k in ('K3-CDCL','K3-affine'))]
print('Random K3 pair count and ratio median',len(ratios),median(ratios))
print('At n=96', [(r['family'],r['median_steps']) for r in summary if r['variables']=='96' and r['stage']=='K3-affine'])
