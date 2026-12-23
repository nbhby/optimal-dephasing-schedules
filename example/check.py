"""Enumerate all labelled schedules for the seven-tick table. Python 3."""
import json
from itertools import combinations,product,accumulate
from collections import Counter
n,p,s=7,2,3
paths=[tuple(accumulate((p-n if j in down else p for j in range(n)),initial=0))
       for down in combinations(range(n),p)]
def losses(h):
    return sum(sum(row)**2 for row in zip(*h)),sum(x*x for row in h for x in row)
tally=Counter(losses(h) for h in product(paths,repeat=s))
opt=min(map(sum,tally))
R=[(j*p)%n for j in range(n+1)]
K=[min(range(s+1),key=lambda k:(s*r-n*k)**2+(s-k)*r*r+k*(r-n)**2) for r in R]
table=[tuple(r-n*(a<k) for r,k in zip(R,K)) for a in range(s)]
assert all(h in paths for h in table)
assert losses(table)==(28,140) and opt==168 and sum(tally.values())==9261
isolated=min(paths,key=lambda h:sum(i*i for i in h))
assert losses([isolated]*s)==(252,84)
print(json.dumps(dict(rows=table,schedules=sum(tally.values()),minimum=opt,
      minimizing_schedules=sum(v for k,v in tally.items() if sum(k)==opt),
      optimal_common_private=[list(k) for k in sorted(tally) if sum(k)==opt],
      repeated_common_private=losses([isolated]*s)),indent=2))
