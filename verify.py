"""Finite consistency checks for Borel fields with no Borel algebraically closed extension.
Run with standard Python 3.10+ and assertions enabled. No external data are used.
These checks concern finite identities. The Sobolev, category and coding proofs
and the infinite Galois assertions are mathematical arguments in paper.pdf.
"""
from itertools import product, combinations
from collections import Counter
from math import comb, gcd

if not __debug__:
    raise RuntimeError("Assertions are required")

def rotation_tests():
    # For fixed z, u_w(zeta^i z) are represented by distinct formal symbols.
    # Rotation by j replaces the two subscripts by -j and 1-j.
    counts=0
    for q in [2,3,5,7,11,13,17,19,23,29,31]:
        for start in range(q):
            net=Counter()
            for j in range(q):
                net[(start-j)%q]+=1
                net[(start+1-j)%q]-=1
            assert not any(net.values())
            counts+=1
        # Exponents in mu_(q^2). Each possible lift of zeta^(-1) has order q^2.
        for r in range(q):
            a=q*r-1
            assert (q*a)%(q*q)==q*q-q and gcd(a,q*q)==1
    print(counts,"rotated formal product identities and the corresponding endpoint orders checked")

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
    rotation_tests()
    twists()
    difference()
    for p in [2,3,5]:intersection(p)
    for p in [2,3,5,7,11,13]:artin_schreier_lift(p)
    for t in [(5,2,1),(17,2,3),(97,2,4),(19,3,1),(109,3,2),(101,5,1),(197,7,1)]:kummer_lift(*t)
    print("PASS. Finite identities only. No formal or independent verification is asserted.")

