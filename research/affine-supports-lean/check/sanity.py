"""Small numerical cross-check of the statements used in the Lean files (not a proof).
1. Kloosterman sums, a and c nonzero: max |K(a,c)| <= 2 sqrt(p) for small primes; Kloosterman's bound |K|^4 <= 3 p^3.
2. Fourth moments of the Fourier blocks: axis block equals p*|aff| - |energy|; product block equals the sum of
   complete exponential sums; both are compared with direct matrix computations.
3. |aff| <= (2D-1) d^2, |exc| <= (D+1) d^2 for random palettes and polynomials.
4. Fourier identity for the pair count."""
import cmath, math, random
random.seed(20261201)
def e(p, t): return cmath.exp(2j*math.pi*(t % p)/p)
def kl(p, al, ga): return sum(e(p, al*r + ga*pow(r, -1, p)) for r in range(1, p))
bad = 0
for p in [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101]:
    mx = max(abs(kl(p, 1, c)) for c in range(1, p))
    assert mx <= 2*math.sqrt(p) + 1e-9, p
    assert mx**4 <= 3*p**3 + 1e-6, p
print('Weil bound and the fourth-moment bound hold for all odd primes up to 101 (numerically)')
def test(p, D, d):
    co = [random.randrange(p) for _ in range(D)] + [random.randrange(1, p)]
    beta = lambda x: sum(c*pow(x, i, p) for i, c in enumerate(co)) % p
    A = set(random.sample(range(1, p), d))
    b = {a: beta(a) for a in range(1, p)}
    inv = lambda x: pow(x, -1, p)
    energy = [(x, y, z) for x in A for y in A for z in A if y*z*inv(x) % p in A]
    def k1(x, y, z):
        w = y*z*inv(x) % p
        return ((b[y]-b[x])*inv(x) + (b[z]-b[w])*inv(z)) % p
    def k2(x, y, z):
        w = y*z*inv(x) % p
        return ((b[x]-b[z]) + x*inv(y)*(b[w]-b[y])) % p
    aff = [w for w in energy if k1(*w) == 0]; exc = [w for w in aff if k2(*w) == 0]
    assert len(aff) <= (2*D-1)*d*d and len(exc) <= (D+1)*d*d, (p, D, d, len(aff), len(exc))
    U = range(1, p)
    N = {(r, s): (e(p, -b[r*inv(s) % p]*s) if r*inv(s) % p in A else 0) for r in U for s in U}
    def gram(M):
        tot = 0
        for j in U:
            for k in U:
                tot += abs(sum(M[i, j]*M[i, k].conjugate() if M[i, k] != 0 else 0 for i in U))**2
        return tot
    g = gram(N); assert abs(g - (p*len(aff) - len(energy))) < 1e-5*max(1, g), (g, p*len(aff)-len(energy))
    for t in random.sample(list(U), min(2, p-1)):
        M = {}
        for r in U:
            for s in U:
                a = r*s*inv(t) % p
                M[r, s] = e(p, b[a]*(t*inv(r) - t*inv(s))) if a in A else 0
        g = gram(M); h = sum(kl(p, k1(*w), t*k2(*w)) for w in energy)
        assert abs(g - h) < 1e-5*max(1, g), (g, h)
        assert g <= p*len(exc) + 2*math.sqrt(p)*len(energy) + 1e-6
    # fibres of the product of the two phase coefficients, and the moment bound without Weil's theorem
    cnt = {}
    for w in energy:
        v = k1(*w)*k2(*w) % p
        cnt[v] = cnt.get(v, 0) + 1
    assert all(c <= 2*D*d*d for v, c in cnt.items() if v), (p, D, d, cnt)
    assert all(abs(sum(abs(kl(p, 1, t*x))**4 for x in range(p))) <= 3*p**3 + 1e-6 for t in [1, p-1])
    t = random.randrange(1, p)
    h = sum(abs(kl(p, k1(*w), t*k2(*w))) for w in energy)
    assert h <= p*len(exc) + d**3 + (6*D*p**3*d**11)**.25 + 1e-6, (p, D, d, h)
    # pair count identity
    E = set((random.randrange(p), random.randrange(p)) for _ in range(random.randrange(1, p*p)))
    T = sum(1 for a in A for (x, y) in E if (inv(a)*(y-b[a]) % p, (a*x+b[a]) % p) in E)
    ft = {(x, y): sum(e(p, x*u+y*v) for (u, v) in E) for x in range(p) for y in range(p)}
    S = sum(ft[a*y % p, inv(a)*x % p].conjugate()*ft[x, y]*e(p, b[a]*(inv(a)*x-y)) for a in A for x in range(p) for y in range(p))
    assert abs(S - p*p*T) < 1e-4*p*p*max(1, T)
    lam = ((2*D-1)*p*d*d + 2*math.sqrt(p)*d**3)**.25
    m = len(E)
    assert d*m*m <= p*p*T + lam*(p*p*m - m*m) + 1e-6
n = 0
for p in [3, 5, 7, 11]:
    for D in range(2, min(p, 5)):
        for d in range(1, p):
            test(p, D, d); n += 1
print('block moments, counts, pair-count identity and the spectral inequality agree in', n, 'random cases')
# a palette that satisfies condition B, found greedily, checked against inequality (11)
def greedy(p, D, seed):
    rnd = random.Random(seed)
    co = [rnd.randrange(p) for _ in range(D)] + [rnd.randrange(1, p)]
    beta = lambda x: sum(c*pow(x, i, p) for i, c in enumerate(co)) % p
    b = {a: beta(a) for a in range(1, p)}
    col = {}   # (x,y) -> a
    inc = [(a, x) for a in range(1, p) for x in range(p)]; rnd.shuffle(inc)
    def ok(a, x):
        y = (a*x+b[a]) % p
        if (x, y) in col: return False
        col[x, y] = a
        good = True
        for x2 in range(p):
            if x2 == x or (x2, y) not in col: continue
            for y2 in range(p):
                if y2 == y or (x, y2) not in col or (x2, y2) not in col: continue
                if len({col[x, y], col[x2, y], col[x, y2], col[x2, y2]}) < 4: good = False; break
            if not good: break
        if not good: del col[x, y]
        return good
    for a, x in inc: ok(a, x)
    A = sorted(set(col.values())); X = sorted(set(x for x, _ in col)); d = len(A); m = len(col)
    R = d*len(X) - m
    inv = lambda x: pow(x, -1, p)
    E = set(col)
    T = sum(1 for a in A for (x, y) in E if (inv(a)*(y-b[a]) % p, (a*x+b[a]) % p) in E)
    assert m <= T <= m + 2*d*R, (m, T, d, R)
    lam = ((2*D-1)*p*d*d + 2*math.sqrt(p)*d**3)**.25
    assert (d+lam)*m*m <= p*p*((1+lam)*m + 2*d*R) + 1e-6
    return p, D, d, m, R, T
for p in [5, 7, 11, 13]:
    for D in [2, 3]:
        print('condition-B palette (p, D, d, m, R, T):', greedy(p, D, 10*p+D))
