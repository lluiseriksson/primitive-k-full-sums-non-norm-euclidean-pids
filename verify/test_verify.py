"""Regression and cross-implementation tests."""
from struct import pack
import pytest
import cover
from pathlib import Path
import bounds as h
import arithmetic as a
import verify_zero_float as v


@pytest.fixture(scope='session')
def binary(tmp_path_factory):
    return v.build(tmp_path_factory.mktemp('cpp'))


@pytest.mark.parametrize('d',h.FIELDS)
def test_join(binary,d):
    line,classes = v.read(d,10,v.execute(binary,d,10))
    assert line.startswith('join ')
    assert classes==a.small_join(d,10)==set(v.EXPECTED[d])


@pytest.mark.parametrize('d',h.FIELDS)
def test_units(d):
    n,_,u = a.unit_sieve(d)
    assert n=={53:52,56:30,61:29,69:33,77:49}[d]
    assert len(u)==int(d==56)


@pytest.mark.parametrize('d',h.FIELDS)
def test_witnesses(d):
    for t in v.EXPECTED[d]:
        assert a.add(t[0],a.add(*t[1:]))==a.ZERO
        assert all(a.coprime(d,t[i],t[i-1]) for i in range(3))
        assert a.orbit(d,t)==t
        assert a.depth(d,t) == 5
        for e in [a.UNITS[d],a.inverse(d,a.UNITS[d]),(-1,0)]:
            w = tuple(a.mul(d,x,e) for x in reversed(t))
            assert a.height2(d,w)==a.height2(d,t) and a.orbit(d,w)==t


@pytest.mark.parametrize('d',h.FIELDS)
def test_caps(d):
    n,C = h.reciprocal(d)
    assert (n,C)=={53:(31,663),56:(59,1193),61:(40,875),69:(41,912),77:(33,743)}[d]
    assert h.limits(d,5)[1]>v.BITS>=h.limits(d,6)[1]
    assert all(h.cap(d,j)>h.cap(d,j+1) for j in range(5,100))
    assert n*h.gap(d)<2*h.S*h.cap(d,n)
    assert all((j-1)*h.cap(d,j)<C for j in range(5,n+1))


@pytest.mark.parametrize('d',h.FIELDS)
def test_algebra(d):
    x,y = (3,-5),(-1,7)
    assert a.norm(d,a.mul(d,x,y))==a.norm(d,x)*a.norm(d,y)
    assert a.mul(d,x,a.bar(d,x))==(a.norm(d,x),0)
    assert a.sign(d,x)==-1 and a.sign(d,y)==1
    assert a.sign(d,a.ZERO)==0
    assert a.mul(d,a.UNITS[d],a.inverse(d,a.UNITS[d]))==a.ONE


def test_split_minor():
    for d,p,q,r in [(61,(3,1),(4,-1),3),(69,(3,1),(4,-1),5)]:
        assert abs(a.norm(d,p))==abs(a.norm(d,q))==r
        assert a.coprime(d,p,q)
        assert not a.coprime(d,p,(r,0))
    for d in h.FIELDS:
        for t in v.EXPECTED[d]:
            assert a.orbit(d,tuple(a.bar(d,x) for x in t))==t


def test_endpoints():
    t = (a.ONE,a.ONE,(-2,0))
    assert a.inside(56,t,1) and not a.inside(56,t,0)
    for e in range(5,11):
        assert a.iroot(37**e-1,e)==36
        assert a.iroot(37**e,e)==37


def test_residual():
    assert all(a.residual(x) for x in [1,32,64,3**5*7**6,101**8])
    assert not a.residual(3**4*5**5) and not a.residual(17*19)
    assert a.depth(69,(a.ONE,(6840,1872)))==3
    assert not a.residual(3**5*17**4)


def test_bad_streams():
    with pytest.raises(ArithmeticError):
        v.validate_anchors(53,1,pack('=qq',2,0)*2)
    with pytest.raises(ArithmeticError):
        v.validate_anchors(56,5,b'')
    with pytest.raises(ArithmeticError):
        v.read(53,10,'join 53 5 10 5 15 0 0 0 0')


def test_directed_arithmetic():
    assert v.audit()==(0,0,0)
    h.constant_check()
    h.arch()
    h.local_check()
    for x in [2,3,4,5,7,11,17,19,23,53,61]:
        lo,hi = h.logq(x)
        assert lo<=hi<h.upper(x) and h.upper(x)-h.F(1,h.S)<lo


@pytest.mark.parametrize('d,pattern',[(53,'II'),(56,'RI'),(61,'IS'),(69,'IR'),(77,'II')])
def test_splitting(d,pattern):
    assert ''.join('IRS'[a.splitting(d,p)+1] for p in (2,3))==pattern
    rows = a.minkowski(d)
    assert len(rows)==2+pattern.count('S')
    for p,r,x in rows:
        assert abs(a.norm(d,x))==(p*p if r is None else p)
        if r is not None:
            assert (x[0]+x[1]*r)%p==0


def test_order_counts():
    for k in range(5,11):
        assert [sum(a.depth(d,t)>=k for t in v.EXPECTED[d]) for d in h.FIELDS]==[
            0,int(k==5),0,int(k==5),0]


@pytest.mark.parametrize('d',h.FIELDS)
def test_basis_and_ramification(d):
    assert h.ODD[d]==tuple(p for p in a.primes(d) if p>3 and d%p==0)
    assert (h.losses(d,5)[1]==h.F(7,23))==(d%3==0)
    for p in a.primes(101):
        roots = sum((x*x-d%2*x-d//4)%p==0 for x in range(p))
        assert roots==1+a.splitting(d,p)


@pytest.mark.parametrize('d',h.FIELDS)
def test_sieve_witnesses(d):
    _,survivors,orbits = a.unit_sieve(d)
    assert survivors=={56:[(1,1,32)],69:[(3,1,15552)]}.get(d,[])
    for j,sigma,n in survivors:
        x = a.ONE
        for _ in range(j):
            x = a.mul(d,x,a.UNITS[d])
        x = x if sigma==1 else a.neg(x)
        t = a.add(a.ONE,x)
        assert abs(a.norm(d,t))==n
        assert a.depth(d,(t,))==(5 if d==56 else 3)
        assert (a.orbit(d,(a.ONE,x,a.neg(t))) in orbits)==(d==56)


@pytest.mark.parametrize('d',h.FIELDS)
def test_dyadic_boundary(binary,d):
    for bits in (3,4,5,6,7):
        _,data = v.read(d,bits,v.execute(binary,d,bits))
        assert data==a.small_join(d,bits)=={t for t in v.EXPECTED[d] if a.inside(d,t,bits)}


def test_exact_cover():
    assert [cover.division_cover(d)[:2] for d in h.FIELDS]==[
        (1202,98),(132,4),(762,22),(340,12),(156,4)]
    assert [h.F(k,s*s) for s,k,_,_ in cover.DATA.values()]==[
        h.F(9,7),h.F(5,4),h.F(1611,1525),h.F(25,23),h.F(19,11)]
    assert cover.source()==Path(__file__).resolve().parents[1].joinpath('RealKFull','Trees.lean').read_text()


def test_bad_split_with_same_norm():
    u = (3,1)
    w = a.mul(61,u,a.mul(61,u,u))
    good = a.mul(61,w,a.mul(61,u,u))
    bad = a.mul(61,w,(3,0))
    assert a.norm(61,good)==a.norm(61,bad)==-243
    assert v.good_content(61,a.gcd(*good))
    assert not v.good_content(61,a.gcd(*bad))
    assert v.good_content(56,16) and v.good_content(69,9)
    assert v.good_content(61,2**5) and not v.good_content(53,3**3)


@pytest.mark.parametrize('d',h.FIELDS)
def test_join_intermediate(binary,d):
    line,classes = v.read(d,22,v.execute(binary,d,22))
    assert int(line.split()[5])>100
    assert classes==set(v.EXPECTED[d])


def test_paper_margin_column():
    tex = Path(__file__).resolve().parents[1].joinpath('paper','main.tex').read_text()
    table = tex.split(r'm_*\\ \midrule',1)[1].split(r'\end{array}',1)[0]
    column = [int(x.split('&')[-1].split('\\')[0]) for x in table.splitlines() if '&' in x]
    assert column==h.margin_indices()
