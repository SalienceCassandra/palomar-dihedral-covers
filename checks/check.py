"""Exact classification of normalized S3 and D8 voltages. Python 3.10+, stdlib only."""
from collections import defaultdict
from functools import cache
from itertools import combinations, permutations, product
from pathlib import Path
from math import comb
import csv
import json

OUT = Path(__file__).resolve().parent
if not __debug__:
    raise SystemExit("Run without -O to enable all mathematical assertions.")


def det_t_plus(M):
    """Coefficients of det(tI + M) in descending order, by signed permutations.

    State indexed by used columns after i rows. Appending column j incurs
    one new inversion per already chosen column strictly larger than j.
    The diagonal polynomial entry is multiplied out in the same recurrence.
    """
    n = len(M)
    partial = {0: [1]}
    for i, row in enumerate(M):
        new = {}
        for used, coeffs in partial.items():
            free = ((1 << n) - 1) ^ used
            while free:
                bit = free & -free
                free ^= bit
                j = bit.bit_length() - 1
                if row[j] == 0 and i != j:
                    continue
                sign = (-1) ** ((used >> (j + 1)).bit_count())
                dest = new.setdefault(used | bit, [0] * (i + 2))
                for d, c in enumerate(coeffs):
                    dest[d] += sign * c * row[j]
                    if i == j:
                        dest[d + 1] += sign * c
        partial = new
    return tuple(reversed(partial[(1 << n) - 1]))


def monic_divide(a, b):
    """Exact monic polynomial quotient, both inputs descending."""
    assert b[0] == 1
    a = list(a)
    result = []
    for k in range(len(a) - len(b) + 1):
        lead = a[k]
        result.append(lead)
        for j, c in enumerate(b):
            a[k+j] -= lead*c
    assert not any(a)
    return tuple(result)


def mul(A, B):
    cols = tuple(zip(*B))
    return tuple(tuple(sum(u*v for u, v in zip(a, b)) for b in cols) for a in A)


def perm_matrix(p):
    return tuple(tuple(int(p[j] == i) for j in range(3)) for i in range(3))


def group(kind):
    """Faithful signed permutation matrices, group operation from composition."""
    if kind == "S3":
        ps = tuple(permutations(range(3)))
        A = tuple(perm_matrix(p) for p in ps)
        chars = [tuple((-1)**sum(p[i] > p[j] for i, j in combinations(range(3), 2))
                       for p in ps)]
        names = ["".join(str(i + 1) for i in p) for p in ps]
    else:
        R = ((0, -1), (1, 0))
        S = ((1, 0), (0, -1))
        x = ((1, 0), (0, 1))
        reps = []
        for _ in range(4):
            reps.extend((x, mul(x, S)))
            x = mul(x, R)
        A = tuple(reps)
        chars = [tuple((-1)**(a*i + b*j) for i, j in product(range(4), range(2)))
                 for a, b in ((1, 0), (0, 1), (1, 1))]
        names = ["1", "s", "r", "rs", "r^2", "r^2s", "r^3", "r^3s"]
    G = range(len(A))
    tab = [[A.index(mul(g,h)) for h in A] for g in A]
    inv = [A.index(tuple(zip(*g))) for g in A]
    assert all(tab[g][inv[g]] == tab[inv[g]][g] == 0 for g in G)
    for chi in chars:
        assert all(chi[tab[g][h]] == chi[g]*chi[h] for g,h in product(G, repeat=2))
    scalar = [tuple(((c,),) for c in chi) for chi in chars]
    return G, tab, inv, scalar, A, names


def grid(x):
    return ((0,0,0), (0,x[0],x[1]), (0,x[2],x[3]))


@cache
def block_polynomial(X):
    """X is a 3x3 grid of signed permutation blocks. No inverse approximation."""
    m = len(X[0][0])
    B = tuple(tuple(x for block in row for x in block[i])
              for row in X for i in range(m))
    gram = mul(B, tuple(zip(*B)))
    D = tuple(tuple(8*int(i == j) - val for j, val in enumerate(row))
              for i, row in enumerate(gram))
    return det_t_plus(D)


def get_spectrum(x, scalar, rep, kind):
    def sector(A):
        X = tuple(tuple(A[g] for g in row) for row in grid(x))
        return block_polynomial(X)
    s = tuple(sector(c) for c in scalar)
    q = sector(rep)
    if kind == 'S3':
        # Permutation action on R^3 = trivial + standard. Remove exactly the
        # trivial K3,3 Gram factor (t-1)(t+8)^2, avoiding a non-orthogonal basis.
        q = monic_divide(q, (1,15,48,-64))
    assert len(q) == 7 and q[0] == 1 and q[1] == 30
    return s, q


def passes(q):
    return min(q) >= 0


def shifted_nonnegative(q, a, b):
    """Whether all coefficients of b^n q(t+a/b) are nonnegative, b positive."""
    n = len(q)-1
    return all(sum(q[n-i] * comb(i,j) * a**(i-j) * b**(n-i+j)
                   for i in range(j, n+1)) >= 0 for j in range(n+1))


@cache
def singular_interval(q):
    """Exact rational bisection, enclosing largest singular value to 1e-12."""
    den = 10**12
    lo, hi = 0, 3*den
    def enough(k):
        return shifted_nonnegative(q, k*k - 8*den*den, den*den)
    assert not enough(lo) and enough(hi)
    while hi - lo > 1:
        middle = (lo+hi)//2
        if enough(middle):
            hi = middle
        else:
            lo = middle
    return lo, hi


def pack(t):
    return ''.join(map(str,t))


def encode(t):
    return json.dumps(t, separators=(',',':'))


def write_csv(filename, rows):
    with (OUT / filename).open('w', encoding='utf-8', newline='') as f:
        writer = csv.DictWriter(f, fieldnames=list(rows[0]), lineterminator='\n')
        writer.writeheader()
        writer.writerows(rows)


def classify(kind):
    G, tab, inv, scalar, A, names = group(kind)
    def generates(x):
        seen = {0}
        todo = [0]
        while todo:
            a = todo.pop()
            for b in x:
                y = tab[a][b]
                if y not in seen:
                    seen.add(y)
                    todo.append(y)
        return len(seen) == len(G)
    generated = {x for x in product(G, repeat=4) if generates(x)}
    # Enumerate all automorphisms rather than assuming a presentation of Aut(G).
    autos = []
    for perm in permutations(list(G)[1:]):
        a = (0,)+perm
        if all(a[tab[g][h]] == tab[a[g]][a[h]] for g,h in product(G, repeat=2)):
            autos.append(a)
    inner = {tuple(tab[tab[h][g]][inv[h]] for g in G) for h in G}
    assert inner.issubset(autos)
    cl = [min(a[g] for a in inner) for g in G]
    def sigs(x):
        single = tuple(cl[u] for u in x)
        pair = single + tuple(cl[tab[u][v]] for u,v in combinations(x,2))
        pair_inv = pair + tuple(cl[tab[u][inv[v]]] for u,v in combinations(x,2))
        triple = pair_inv + tuple(cl[tab[tab[u][v]][w]] for u,v,w in permutations(x,3))
        # In addition check the full class observations of all signed words
        # of length <=2, allowing repeats and either order.
        letters = x + tuple(inv[v] for v in x)
        all_short = tuple(cl[u] for u in letters) + tuple(
            cl[tab[u][v]] for u,v in product(letters,repeat=2))
        return single, pair, pair_inv, triple, all_short
    def apply(a,x):
        return tuple(a[g] for g in x)
    def canonical(x):
        return min(apply(a,x) for a in inner)
    # Check the generalized dihedral criteria independently on all four-tuples,
    # including those which do not generate the group. The rotation subgroup
    # is the determinant +1 subgroup in the indicated faithful real action.
    rotations = {0,3,4} if kind == 'S3' else {0,2,4,6}
    assert all((tab[u][v] in rotations) == ((u in rotations) == (v in rotations))
               for u,v in product(G,repeat=2))
    assert all(inv[u]==u for u in G if u not in rotations)
    def sparse(x):
        return (tuple(cl[u] for u in x),
                tuple(cl[tab[u][inv[v]]] for u,v in combinations(x,2)
                      if (u in rotations)==(v in rotations)))
    all_fibres, sparse_fibres = defaultdict(set), defaultdict(set)
    for x in product(G,repeat=4):
        all_fibres[sigs(x)[4]].add(x)
        sparse_fibres[sparse(x)].add(x)
    assert {frozenset(v) for v in sparse_fibres.values()} == {
        frozenset(v) for v in all_fibres.values()}
    ambiguous_all = 0
    for fibre in all_fibres.values():
        x = min(fibre)
        y = tuple(inv[u] for u in x)
        candidates = {apply(a,z) for z in (x,y) for a in inner}
        assert candidates == fibre
        ambiguous = canonical(x) != canonical(y)
        ambiguous_all += ambiguous
        separated = False
        for i,j,k in product(range(4),repeat=3):
            u,v,w = x[i],x[j],x[k]
            if u not in rotations or v in rotations or w in rotations:
                continue
            difference = tab[v][w]
            predicted = inv[u]!=u and inv[difference]!=difference
            actual = cl[tab[u][difference]] != cl[tab[inv[u]][difference]]
            assert actual == predicted
            separated |= actual
        assert separated == ambiguous
    def orbit(x):
        M = grid(x)
        trans = tuple(tuple(inv[M[j][i]] for j in range(3)) for i in range(3))
        perms = tuple(permutations(range(3)))
        members = set()
        for matrix, rows, cols in product((M,trans),perms,perms):
            Z = tuple(tuple(matrix[i][j] for j in cols) for i in rows)
            renorm = tuple(tab[tab[tab[Z[0][0]][inv[Z[i][0]]]][Z[i][j]]][inv[Z[0][j]]]
                           for i,j in product((1,2), repeat=2))
            members.update(apply(a,renorm) for a in autos)
        return members
    reps = {}
    orbit_sizes = {}
    for x in sorted(generated):
        if x in reps:
            continue
        members = orbit(x)
        assert x == min(members) and members <= generated and members.isdisjoint(reps)
        orbit_sizes[x] = len(members)
        for y in members:
            reps[y] = x
    assert set(reps) == generated
    by_conj = {x:canonical(x) for x in generated}
    classes = sorted(set(by_conj.values()))
    buckets = [defaultdict(list) for _ in range(5)]
    results, rows, orbit_rows = {}, [], []
    for x in sorted(generated):
        ss, q = get_spectrum(x, scalar, A, kind)
        assert all(map(passes,ss))
        ok = passes(q)
        # Every connected assignment is recomputed, including every orbit member.
        results[x] = (tuple(sorted(ss)), q, ok)
        assert results[x] == results[reps[x]]
        if x == by_conj[x]:
            for sig, table in zip(sigs(x), buckets):
                table[sig].append(x)
        r = dict(tuple=pack(x),inner_rep=pack(by_conj[x]),orbit_rep=pack(reps[x]),
                 admissible=int(ok),determinant=q[-1],matrix_polynomial=encode(q),
                 ordered_scalar_polynomials=encode(ss))
        rows.append(r)
        if x == reps[x]:
            lo,hi = max(singular_interval(p) for p in ss+(q,))
            orbit_rows.append(dict(rep=pack(x),size=orbit_sizes[x],admissible=int(ok),
                                   determinant=q[-1],matrix_polynomial=encode(q),
                                   ordered_scalar_polynomials=encode(ss),
                                   max_sv_lower_times_1e12=lo,max_sv_upper_times_1e12=hi))
    write_csv(kind + '_assignments.csv', rows)
    write_csv(kind + '_orbits.csv', orbit_rows)
    # Pair partitions are identical even after observation of every signed
    # word of length <=2. Equality of counts alone would not prove this.
    partition = lambda t: {tuple(v) for v in t.values()}
    assert partition(buckets[1]) == partition(buckets[2]) == partition(buckets[4])
    assert all(len(v)==1 for v in buckets[3].values())
    amb = []
    for sig, bucket in sorted(buckets[2].items()):
        if len(bucket)==1:
            continue
        assert len(bucket)==2
        x,y = bucket
        sx, sy = sigs(x), sigs(y)
        assert sx[2] == sy[2] and sx[4] == sy[4] and sx[3] != sy[3]
        diff = next(i for i,(m,n) in enumerate(zip(sx[3][16:],sy[3][16:])) if m!=n)
        word = tuple(permutations(range(1,5),3))[diff]
        amb.append(dict(x=pack(x),y=pack(y),pair_signature=pack(sig),
                        orbit_x=pack(reps[x]),orbit_y=pack(reps[y]),
                        admissible_x=int(results[x][2]),admissible_y=int(results[y][2]),
                        distinguishing_triple=pack(word),triple_class_x=sx[3][16+diff],
                        triple_class_y=sy[3][16+diff]))
    from collections import Counter
    summary=Counter((results[x][1]==results[y][1],sum([int(results[x][2]),int(results[y][2])]))
            for b in buckets[2].values() if len(b)==2 for x,y in [b])
    assert summary==({'S3':{(True,2):10,(False,2):30},'D8':{(True,2):20,(False,2):60,(False,1):40}}[kind])
    write_csv(kind+'_ambiguous_pairs.csv',amb)
    stats = dict(label_names=names, all_assignments=len(G)**4, connected=len(generated),
                 including_disconnected=dict(sparse_pair_signatures=len(sparse_fibres),
                                             ambiguous_pair_signatures=ambiguous_all),
                 scalar_pass=len(generated), full_pass=sum(v[2] for v in results.values()),
                 automorphisms=len(autos),inner_automorphisms=len(inner),
                 tuple_classes=len(classes),signatures=[len(t) for t in buckets],
                 ambiguous_pair_signatures=len(amb),
                 ambiguous_with_different_pass=sum(v['admissible_x']!=v['admissible_y'] for v in amb),
                 ambiguous_with_different_orbit=sum(v['orbit_x']!=v['orbit_y'] for v in amb),
                 total_orbits=len(orbit_sizes),
                 failed_orbit_sizes_and_determinants={pack(x):[size,results[x][1][-1]]
                    for x,size in orbit_sizes.items() if not results[x][2]})
    expected = {'S3':(1170,1170,195,[61,155,155,195,155],40,10),
                'D8':(3360,2640,840,[414,720,720,840,720],120,18)}
    assert (len(generated),stats['full_pass'],len(classes),stats['signatures'],
            len(amb),len(orbit_sizes)) == expected[kind], stats
    assert (stats['ambiguous_with_different_pass'],stats['ambiguous_with_different_orbit']) == (
        (0,30) if kind=='S3' else (40,100))
    if kind=='D8':
        assert stats['failed_orbit_sizes_and_determinants']=={
            '0012':[144,-1024], '0112':[144,-512], '0120':[288,-256], '0130':[144,-1792]}
        witness = {}
        for label, pos, neg in [('manuscript',(0,1,2,5),(0,1,2,1)),
                                ('pair_matched',(0,1,2,7),(0,1,2,3))]:
            assert results[pos][2] and not results[neg][2]
            assert sigs(pos)[0] == sigs(neg)[0]
            assert all(tuple(C[g] for g in pos) == tuple(C[g] for g in neg) for C in scalar)
            if label=='pair_matched':
                assert sigs(pos)[4] == sigs(neg)[4] and sigs(pos)[2] == sigs(neg)[2]
                assert sigs(pos)[3] != sigs(neg)[3]
            else:
                assert results[pos][1] == (1,30,357,2132,6628,9920,5376)
                assert results[neg][1] == (1,30,349,1948,5124,4864,-256)
            witness[label] = {}
            for x in (pos, neg):
                ss,q,ok = results[x]
                sx = sigs(x)
                witness[label][pack(x)] = dict(labels=[names[i] for i in x],orbit=pack(reps[x]),
                    passes=ok,determinant=q[-1],polynomial=q,sorted_scalar_polynomials=ss,
                    singular_interval_times_1e12=max(singular_interval(w) for w in ss+(q,)),
                    pair_signature=pack(sx[2]),x2_inverse_x4=names[tab[x[1]][inv[x[3]]]],
                    x2_x3_x4=names[tab[tab[x[1]][x[2]]][x[3]]],
                    x3_x2_x4=names[tab[tab[x[2]][x[1]]][x[3]]])
        assert witness['pair_matched']['0123']['x3_x2_x4']=='1'
        assert witness['pair_matched']['0127']['x3_x2_x4']=='r^2'
        stats['witnesses'] = witness
    return stats


if __name__ == "__main__":
    result = {g: classify(g) for g in ("S3","D8")}
    report = json.dumps(result, indent=2) + '\n'
    (OUT/'summary.json').write_text(report, encoding='utf-8')
    print(report, end='')
    print('PASS — connected assignments, exact sectors, orbits, pair fibres and witnesses')
