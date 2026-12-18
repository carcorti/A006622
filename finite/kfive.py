"""Small certificate for the ten positions of a saturated row."""
from itertools import combinations as choose
from collections import Counter
edges=list(choose(range(5),2))
stars=[{e for e in edges if v in e} for v in range(5)]
A=[set(edges)-s for s in stars]
cycles=[set(c) for c in choose(edges,5) if all(len(s.intersection(c))==2 for s in stars)]
def check(x):
    if not x:raise ValueError('failed finite test')
check(len(cycles)==12)
for omit in cycles:
    R=A+[s for s in cycles if s!=omit and not s.isdisjoint(omit)]
    check(len(R)==15 and all(sum(e in r for r in R)==8 for e in edges))
    def peak(I):
        return max(len(R[i]&R[j]&R[k]) for i,j,k in choose(I,3))
    good=[I for I in choose(range(15),5) if peak(I)<=1]
    check(len(good)==13 and all(peak(I)==1 for I in good))
    check(all(peak(I)>=2 for I in choose(range(15),6)))
    print(''.join(str(edges.index(e)) for e in sorted(omit)),len(good),Counter(sum(i<5 for i in I) for I in good))
print('PASS')
