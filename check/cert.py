"""Decode the nine TeX blocks. Python 3.10+ standard library."""
from itertools import combinations
from collections import Counter
from pathlib import Path
import sys
def check(ok):
    if not ok: raise ValueError('bad certificate')
s=Path(sys.argv[1]).read_text().split('  W  m  N  rows\n')[1].split('\\end{verbatim}')[0].split()
for weight,m,n in [(96,12,13),(108,13,14),(121,14,15),(136,15,16),(150,16,17),
                   (102,12,14),(128,15,15),(144,16,16),(163,17,18)]:
    check(tuple(map(int,s[:3]))==(weight,m,n))
    R=[int(x,16) for x in s[3:3+m]]
    s=s[3+m:]
    check(len(R)==m and min(R)>=0 and max(R)<1<<n)
    w=Counter(x.bit_count() for x in R)
    check(sum(k*v for k,v in w.items())==weight)
    a=Counter((x&y&z).bit_count() for x,y,z in combinations(R,3))
    b=Counter(sum(all(x>>i&1 for i in q) for x in R) for q in combinations(range(n),4))
    check(max(a)<=3 and max(b)<=2)
    print(weight,sorted(w.items()),[a[i] for i in range(4)],[b[i] for i in range(3)])
    if weight==102:
        for q in combinations(range(n),7):
            f=sum(1<<j for j in q)
            check(any((x&y&f).bit_count()>3 for x,y in combinations(R,2)))
check(not s)
