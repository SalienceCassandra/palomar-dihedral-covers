import itertools as it, numpy as np, json, csv
from collections import Counter
from pathlib import Path

def matkey(a): return tuple(a.flatten())
def perm_mat(p):
 a=np.zeros((3,3),dtype=np.int64)
 for i,j in enumerate(p): a[j,i]=1
 return a

def exact_coeff(M):
 # det(tI+M), via Newton identities, exact Python ints in traces (small matrices).
 n=len(M); power=np.eye(n,dtype=np.int64); traces=[]; e=[1]
 for k in range(1,n+1):
  power=power@M; traces.append(int(np.trace(power)))
  v=sum((-1)**(i-1)*e[k-i]*traces[i-1] for i in range(1,k+1)); assert v%k==0
  e.append(v//k)
 return e

def setup(kind):
 if kind=='S3':
  ps=list(it.permutations(range(3))); full=[perm_mat(p) for p in ps]
  # standard representation on basis e0-e2,e1-e2
  basis=np.array([[1,0],[0,1],[-1,-1]],dtype=np.int64)
  std=[(a@basis)[:2,:] for a in full]
  chars=[[(-1)**sum(p[i]>p[j] for i in range(3) for j in range(i+1,3)) for p in ps]]
  names=[''.join(str(i+1) for i in p) for p in ps]
 else:
  R=np.array([[0,-1],[1,0]],dtype=np.int64); S=np.diag([1,-1]);
  std=[np.linalg.matrix_power(R,i)@np.linalg.matrix_power(S,j) for i in range(4) for j in range(2)]
  full=std; names=[f'r^{i}s^{j}' for i in range(4) for j in range(2)]
  chars=[[(-1)**(a*i+b*j) for i in range(4) for j in range(2)] for a,b in [(1,0),(0,1),(1,1)]]
 keys={matkey(a):i for i,a in enumerate(full)}; N=len(full)
 mul=[[keys[matkey(a@b)] for b in full] for a in full]
 inv=[next(j for j in range(N) if mul[i][j]==0) for i in range(N)]
 def subgroup(xs):
  H={0}; todo=[0]
  while todo:
   h=todo.pop()
   for x in xs:
    y=mul[h][x]
    if y not in H: H.add(y);todo.append(y)
  return H
 classes=[min(mul[mul[j][i]][inv[j]] for j in range(N)) for i in range(N)]
 reps=[[[np.array([[c]],dtype=np.int64) for c in ch],1] for ch in chars]+[[std,2]]
 def sector(xs,rep,dim):
  labels=[[0,0,0],[0,xs[0],xs[1]],[0,xs[2],xs[3]]]
  B=np.block([[rep[i] for i in row] for row in labels]); C=np.block([[rep[inv[labels[i][j]]] for i in range(3)] for j in range(3)])
  M=8*np.eye(3*dim,dtype=np.int64)-B@C
  coeff=exact_coeff(M); ev=np.linalg.eigvals(B@C); assert max(abs(ev.imag))<1e-7
  val=max(ev.real); good=all(x>=0 for x in coeff); assert good==(val<=8+1e-7)
  return good, coeff, float(val)
 with Path(__file__).with_name(kind+'_assignments.csv').open() as f:
  archive={x['tuple']:x for x in csv.DictReader(f)}
 counts=Counter(); examples={}; signatures={}; pairs={}; allrows=[]
 for xs in it.product(range(N),repeat=4):
  if len(subgroup(xs))!=N: continue
  res=[sector(xs,*r) for r in reps]; flags=tuple(v[0] for v in res); counts[flags]+=1
  record={'labels':[names[x] for x in xs],'indices':xs,'coeffs':[v[1] for v in res],'max_eigen_BC':[v[2] for v in res]}
  exact=archive[''.join(map(str,xs))]
  assert record['coeffs'][:-1]==json.loads(exact['ordered_scalar_polynomials'])
  assert record['coeffs'][-1]==json.loads(exact['matrix_polynomial'])
  examples.setdefault(str(flags),record)
  # same full scalar edge observations and same individual conjugacy classes
  sig=(tuple(tuple(ch[x] for x in xs) for ch in chars),tuple(classes[x] for x in xs))
  if sig in signatures and signatures[sig][0]!=flags[-1]:
   if not pairs: pairs={'signature':sig,'good':record if flags[-1] else signatures[sig][1],'bad':signatures[sig][1] if flags[-1] else record}
  else: signatures[sig]=(flags[-1],record)
  allrows.append((xs,flags))
 # independent full cover eigenvalue check on each selected example
 for record in list(examples.values())+([pairs['good'],pairs['bad']] if pairs else []):
  xs=record['indices']; labels=[[0,0,0],[0,xs[0],xs[1]],[0,xs[2],xs[3]]]; A=np.zeros((3*N,3*N),dtype=int)
  for i,j,h in it.product(range(3),range(3),range(N)): A[i*N+h,j*N+mul[h][labels[i][j]]]=1
  sv=np.linalg.svd(A,compute_uv=False); expected=[3,0,0]
  for rep,dim in reps:
   B=np.block([[rep[i] for i in row] for row in labels]); C=np.block([[rep[inv[labels[i][j]]] for i in range(3)] for j in range(3)])
   expected.extend(np.repeat(np.sqrt(np.maximum(0,np.linalg.eigvals(B@C).real)),dim))
  assert np.max(np.abs(np.sort(sv)-np.sort(expected)))<1e-6
  record['full_cover_second_singular']=float(sv[1])
 return {'group':kind,'all_assignments':N**4,'connected':len(allrows),'counts':{str(k):v for k,v in counts.items()},'examples':examples,'same_scalar_and_conjugacy_pair':pairs,'scalar_pass':sum(v for k,v in counts.items() if all(k[:-1])),'all_pass':sum(v for k,v in counts.items() if all(k)),'scalar_pass_matrix_fail':sum(v for k,v in counts.items() if all(k[:-1]) and not k[-1]),'matrix_pass_scalar_fail':sum(v for k,v in counts.items() if k[-1] and not all(k[:-1]))}
if __name__=='__main__':
 results=[setup(g) for g in ['S3','D8']]; assert [(a['connected'],a['scalar_pass'],a['all_pass']) for a in results]==[(1170,1170,1170),(3360,3360,2640)]; Path(__file__).with_name('verified_nonabelian.json').write_text(json.dumps(results,indent=2)+'\n'); print(json.dumps(results,indent=2))
