"""Rule out 129 ones on 15 by 15. The row support domain is still 15 columns."""
from itertools import combinations_with_replacement
from core14 import go

def profiles():
    for v in combinations_with_replacement(range(8,13),15):
        if sum(v)==129 and sum(v[-8:])<=74 and sum(v[-2:])<=22:
            yield v[::-1]

if __name__=='__main__':
    W=list(profiles())
    if len(W)!=15:raise ValueError('profile count')
    for w in W:
        counts=go(w)
        print(''.join(format(n,'x') for n in w),*(counts[i] for i in range(16)),flush=True)
    print('PASS 15')
