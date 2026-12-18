"""Exact finite tests for Borel fields with no Borel algebraically closed extension.

Python 3.10+ with assertions enabled, standard library only. These samples do
not test a category or an infinite-field theorem. See paper.pdf for proofs.
"""
from itertools import product
from collections import Counter
from math import comb

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def delta(x):
    return tuple(a-b for a in x for b in x)


def add(x,y):
    return tuple(a+b for a,b in zip(x,y,strict=True))


def sub(x,y):
    return tuple(a-b for a,b in zip(x,y,strict=True))


def pairs():
    # Two-point probability space, C=Z, T=Z/q. Keep the second entries
    # as integers (reducing them modulo q would create fake torsion).
    tested=0
    for q in (2,3,5,7):
        def projection(x,y):
            assert all(t%q==0 for t in y)
            return tuple(a%q for a in x),sub(delta(x),y)
        for u in product(range(q),repeat=2):
            for d in product((-q,0,q),repeat=4):
                a,w=projection(u,d)
                assert a==u and sub(delta(a),w)==d
                assert all(t%q==0 for t in sub(delta(a),w))
                assert (not any(q*c for c in w))==(a[0]==a[1] and not any(d))
                for z in product((-q,0,q),repeat=2):
                    assert projection(add(u,z),add(d,delta(z)))==(a,w)
                tested+=1
    print(tested,"integer-lift pairs with torsion and kernel translations checked")


def strips():
    # On a five-point grid test every subset of the vertical strips for
    # every sampled kernel vector. In general P_i need not preserve ker(pi).
    n=5
    cases=bad=0
    for v in product((-2,0,2),repeat=n):
        w=delta(v)
        size=sum(a!=0 for a in v)
        assert sum(a!=0 for a in w)<=2*size*n
        for keep in product((0,1),repeat=n):
            x=tuple(t*keep[i] for i,t in enumerate(v))
            y=tuple(t*keep[i//n] for i,t in enumerate(w))
            assert sum(t!=0 for t in x)<=size
            assert sum(t!=0 for t in y)<=2*size*n
            assert all(a%2==0 for a in sub(delta(x),y))
            bad+=int(delta(x)!=y)
            cases+=1
        pieces=[tuple(t if j==i else 0 for j,t in enumerate(v)) for i in range(n)]
        assert tuple(map(sum,zip(*pieces)))==v
        assert tuple(map(sum,zip(*(delta(z) for z in pieces))))==w
    assert bad>0
    print(cases,"strip masks on kernel elements,",bad,"leave the kernel before reassembly")


def fractions():
    # Solve a*g=b*f by successive nullspaces, and compare exact reduced
    # fractions. Include common factors, unequal degrees and constants.
    p=3
    def trim(f):
        f=list(f)
        while f and f[-1]==0:f.pop()
        return tuple(f)
    def mul(f,g):
        r=[0]*(len(f)+len(g)-1)
        for i,u in enumerate(f):
            for j,w in enumerate(g):r[i+j]=(r[i+j]+u*w)%p
        return trim(r)
    def null_vector(M):
        n=len(M[0]);piv=[]
        for j in range(n):
            r=len(piv)
            k=next((i for i in range(r,len(M)) if M[i][j]),None)
            if k is None:continue
            M[k],M[r]=M[r],M[k]
            inv=pow(M[r][j],-1,p)
            M[r]=[(x*inv)%p for x in M[r]]
            for i,row in enumerate(M):
                if i!=r and row[j]:
                    M[i]=[(x-row[j]*y)%p for x,y in zip(row,M[r])]
            piv.append(j)
        if len(piv)==n:return None
        j=next(k for k in range(n) if k not in piv)
        v=[0]*n;v[j]=1
        for i,k in enumerate(piv):v[k]=(-M[i][j])%p
        return v
    def reduce_pair(f,g):
        for n in range(1,max(len(f),len(g))+1):
            def at(poly,i):return poly[i] if 0<=i<len(poly) else 0
            rows=[[at(g,h-i) for i in range(n)]+[(-at(f,h-i))%p for i in range(n)]
                  for h in range(n+max(len(f),len(g))-1)]
            v=null_vector(rows)
            if v is not None:
                a,b=trim(v[:n]),trim(v[n:])
                assert a and b and mul(a,g)==mul(b,f)
                return a,b
        raise AssertionError
    P=[trim(t) for t in product(range(p),repeat=3) if any(t)]
    factors=[f for f in P if len(f)<=2]
    seen={}
    tests=0
    for f,g in product(P,repeat=2):
        a,b=reduce_pair(f,g)
        # Independent brute-force least degree comparison among all pairs.
        for c,d in product(P,repeat=2):
            if max(len(c),len(d))<max(len(a),len(b)):
                assert mul(c,g)!=mul(d,f)
        for t in factors:
            assert reduce_pair(mul(f,t),mul(g,t))==(a,b)
            tests+=1
        seen[a,b]=True
    print(tests,"common-factor reductions and",len(P)**2,"degree checks over F_3,",len(seen),"distinct ratios")


def reindex():
    # Formal letters (v_i, e, u_i, tau). The tau coefficient is read mod q.
    # Verify both signs of the change of names, including its inverse.
    count=0
    for q in (2,3,5,7):
        for n,m,d in product(range(-5,6),range(-5,6),range(q)):
            w=(n,m,d)
            transforms=[((m,n,d),lambda a,b,c:(b,a,c)),
                        ((n,m-n,d),lambda a,b,c:(a,b+a,c)),
                        ((n,m,(d-n)%q),lambda a,b,c:(a,b,(c+a)%q))]
            for new,restore in transforms:
                assert restore(*new)==w
                count+=1
    print(count,"inverse renamings keeping the evaluated list fixed")


def twists():
    # A nonmultiplicative section produces the cocycle of this example.
    # Basis indices lie in Z^2. Scalars lie in F_17.
    p=17
    def add(a,b):return tuple(x+y for x,y in zip(a,b))
    def inv(a):return tuple(-x for x in a)
    def section(a):
        x,y=a
        return pow(3,(x*y+x**3+2*y*y)%16,p)
    def d(a,b):return section(a)*section(b)*pow(section(add(a,b)),-1,p)%p
    def shift(f,b,c=1):
        return {add(a,b):x*d(a,b)*c%p for a,x in f.items()}
    def normal(f,g):
        opts=[]
        for b in g:
            a=inv(b)
            c=pow(g[b]*d(b,a),-1,p)
            u,v=shift(f,a,c),shift(g,a,c)
            assert v[0,0]==1
            opts.append((tuple(sorted(u.items())),tuple(sorted(v.items()))))
        return min(opts)
    grid=list(product(range(-2,3),repeat=2))
    for a,b,c in product(grid,repeat=3):
        assert d(a,b)*d(add(a,b),c)%p==d(b,c)*d(a,add(b,c))%p
    f={(-3,1):8,(0,0):4,(1,3):2}
    g={(1,2):1,(1,-2):2,(0,1):5,(-1,2):7}
    pair=normal(f,g)
    for b,c in product(grid,range(1,p)):
        assert normal(shift(f,b,c),shift(g,b,c))==pair
    print(len(grid)**3,"cocycle equalities and",len(grid)*(p-1),"unit normalizations in a twisted lattice ring checked")

def difference():
    # Exact finite function spaces, with a common value mod constants.
    for p,n in [(2,7),(3,5),(5,4),(7,3)]:
        vals=list(product(range(p),repeat=n))
        def delta(v):return tuple((a-b)%p for a in v for b in v)
        classes=Counter(delta(v) for v in vals)
        assert len(classes)==p**(n-1) and set(classes.values())=={p}
        for v in vals:
            t=delta(v)
            assert all((t[i*n+j]+t[j*n+k]-t[i*n+k])%p==0 for i,j,k in product(range(n),repeat=3))
        print("Difference sample in characteristic",p,":",len(vals),"vectors,",len(classes),"images, kernel size",p)

def artin_schreier_lift(p):
    # L/F_p given by X^p-X=1. Its Frobenius is x -> x+1.
    # Elements are coefficient lists of degree <p. All equality tests are exact.
    def add(a,b):return tuple((x+y)%p for x,y in zip(a,b))
    def sub(a,b):return tuple((x-y)%p for x,y in zip(a,b))
    def shift(a,t):
        return tuple(sum(a[i]*comb(i,j)*t**(i-j) for i in range(j,p))%p for j in range(p))
    def diff(a):return sub(shift(a,1),a)
    def trace(a):
        s=(0,)*p
        for t in range(p):s=add(s,shift(a,t))
        return s
    one=(1,)+(0,)*(p-1)
    # Choose u so that Tr(u)=1. Here the base field is F_p,
    # so u^p-u = sigma(u)-u and b=u is a convenient solution.
    u=(0,)*(p-1)+(p-1,)
    assert trace(u)==one
    b=u
    assert sub(shift(b,1),b)==diff(u)
    # For this example sigma-1 is exactly the Artin-Schreier operator on L.
    assert trace(b)==one
    # Track tau^j(y)=y+acc and the equation at every step.
    acc=(0,)*p
    for j in range(1,p*p+1):
        acc=add(shift(acc,1),u)
        assert add(b,diff(acc))==shift(b,j)
        if j==p:assert acc==one
        if j%p==0:assert (not any(acc))==(j==p*p)
    print("Cyclic lift in characteristic",p,": degree",p,"to",p**2,"verified")


def kummer_lift(p,q,m):
    # Over F_p, choose a primitive g and z satisfying z^(q^(m+1))=g.
    # Frobenius sends z to eta*z with eta in F_p of order q^(m+1).
    assert all(p%i for i in range(2,p))
    n=q**m
    assert (p-1)%(q*n)==0
    g=next(i for i in range(2,p) if len({pow(i,j,p) for j in range(1,p)})==p-1)
    eta=pow(g,(p-1)//(q*n),p)
    orbit=[pow(eta,i,p) for i in range(q*n)]
    assert len(set(orbit))==q*n
    assert len({pow(i,q,p) for i in orbit})==n
    assert pow(eta,n,p)!=1 and pow(eta,n*q,p)==1
    print("Kummer lift over F_"+str(p),": degree",n,"to",n*q,"verified")

def intersection(p):
    # Check the annihilator formula for all pairs of subspaces in F_p^3.
    vs=list(product(range(p),repeat=3))
    zero=(0,0,0)
    def perp(U):
        return frozenset(v for v in vs if all(sum(x*y for x,y in zip(v,w))%p==0 for w in U))
    planes={perp([v]) for v in vs if v!=zero}
    spaces={frozenset([zero]),frozenset(vs)}|planes|{perp(U) for U in planes}
    assert len(spaces)==2+2*(p**2+p+1)
    ann={U:perp(U) for U in spaces}
    for L,M in product(spaces,repeat=2):
        sums={tuple((x+y)%p for x,y in zip(v,w)) for v,w in product(ann[L],ann[M])}
        assert sums==ann[L&M]
    print(len(spaces)**2,"annihilator tests over F_"+str(p))

if __name__=='__main__':
    pairs()
    strips()
    fractions()
    reindex()
    twists()
    difference()
    for p in [2,3,5]:intersection(p)
    for p in [2,3,5,7,11,13]:artin_schreier_lift(p)
    for t in [(5,2,1),(17,2,3),(97,2,4),(19,3,1),(109,3,2),(101,5,1),(197,7,1)]:kummer_lift(*t)
    print("PASS. Finite identities only. The separate Lean audit covers the statements listed in lean/verification.txt.")
