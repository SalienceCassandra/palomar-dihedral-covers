"""Independent exact and numerical cross-checks of the collected paper. No original solver imports."""
import itertools as it, math,json, pathlib
import numpy as np

from collections import Counter
import csv
out={}
# Full-cover SVD independently from explicit permutation multiplication in S3 / semidirect product D8.
def full_counts(g):
    if g=='S3':
        elements=list(it.permutations(range(3)))
        mul=lambda a,b:tuple(a[b[i]] for i in range(3))
    else:
        elements=list(it.product(range(4),range(2)))
        mul=lambda a,b:((a[0]+(-1)**a[1]*b[0])%4,(a[1]+b[1])%2)
    N=len(elements); lookup={a:i for i,a in enumerate(elements)}
    table=np.array([[lookup[mul(a,b)] for b in elements] for a in elements])
    with pathlib.Path(__file__).with_name(g+'_assignments.csv').open() as stream:
        decisions={row['tuple']:bool(int(row['admissible'])) for row in csv.DictReader(stream)}
    cnt=[0,0,0]
    for xs in it.product(range(N),repeat=4):
        H={0}; queue=[0]
        while queue:
            a=queue.pop()
            for b in xs:
                v=int(table[a,b])
                if v not in H:H.add(v);queue.append(v)
        if len(H)<N:continue
        cnt[0]+=1
        labs=np.array([[0,0,0],[0,xs[0],xs[1]],[0,xs[2],xs[3]]])
        A=np.zeros((3*N,3*N)); h=np.arange(N)
        for i,j in it.product(range(3),repeat=2):
            A[i*N+h,j*N+table[h,labs[i,j]]]=1.
        sv=np.linalg.svd(A,compute_uv=False)
        assert decisions[''.join(map(str,xs))]==(sv[1]<=math.sqrt(8)+1e-10)
        cnt[1]+=sv[1] <= math.sqrt(8)+1e-10
        cnt[2]+=abs(sv[0]-3)<1e-10
    return [N**4,*map(int,cnt)]
out['nonabelian_full_cover_SVD']={g:full_counts(g) for g in ['S3','D8']}
assert out['nonabelian_full_cover_SVD']=={'S3':[1296,1170,1170,1170],'D8':[4096,3360,2640,3360]}
print("PASS — SVD comparison",out)
