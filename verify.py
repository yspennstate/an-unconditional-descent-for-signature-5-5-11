"""Run python3 verify.py in this directory. Requires PARI/GP on the path."""
import pathlib
import subprocess
import sys
from hashlib import sha256
sys.dont_write_bytecode = True
from descent import U, V, W, E, Z, T, add, elem, knorm, mod, mul, norm, rankbasis, red, sat, scale, times, det


def classes():
    data = pathlib.Path("primes.txt").read_bytes()
    assert sha256(data).hexdigest() == "a1a8df483f96da9e23df40ebd12e7c24bfa0262a6bc0301383d506e39947dbff"
    run = subprocess.run(["gp", "-qf", "class.gp"], timeout=120, check=True,
                         text=True, stdout=subprocess.PIPE)
    print(run.stdout, end="")
    assert run.stdout.splitlines()[-1] == "CLASS OK"


def odd_log(u):
    # Solve u * h = t u' modulo (2,t^11). Encode h_1,h_3,...,h_9.
    assert mod(u[0], 2) != Z
    inv = mul(u[0], u[0])
    h = [Z]
    for i in range(1, 11):
        a = scale(u[i], i)
        for j in range(1, i):
            a = add(a, mul(u[j], h[i-j]))
        h.append(mod(mul(inv, a), 2))
    return sum((a+2*b) << (2*j) for j, (a,b) in enumerate(h[1::2]))


def descent():
    sat()
    assert norm(V) == (1,2) and abs(knorm(norm(W))) == 5**5
    assert norm(W) == (1175,725)
    assert red(W) == [0]*5
    G = [times(u, elem(0, norm(u))) for u in U[2:] + [V,W]]
    columns = list(map(odd_log, G))
    print("Odd logarithmic coefficients", *(format(c,"03x") for c in columns))
    assert columns == [0x155,0x38b,0x30d,0x02c,0x3c7,0x172,
                       0x2d9,0x105,0x3eb,0x247,0x155,0x275]
    masks = list(rankbasis(columns))
    assert masks == [0x118, 0x401]
    H = times(times(G[3], G[4]), G[8])
    assert red(H) == [4,3,3,4,2]
    matrix = [[(a,0) for a in red([Z]*i+H)] for i in range(5)]
    assert det(matrix)[0] % 5 == 3
    print("DESCENT OK")


# Arithmetic in (Z/9)[theta][X], theta^2 = 1-theta. Ascending coefficients.
def trim(a):
    b = [mod(c, 9) for c in a]
    while b and b[-1] == Z:
        b.pop()
    return b


def plus(a, b):
    n = max(len(a), len(b))
    return trim([add(c,d) for c,d in zip(a+[Z]*(n-len(a)), b+[Z]*(n-len(b)))])


def neg(a):
    return trim([scale(c,-1) for c in a])


def prod(a, b):
    v = [Z]*(len(a)+len(b)-1)
    for i,c in enumerate(a):
        for j,d in enumerate(b):
            v[i+j] = add(v[i+j], mul(c,d))
    return trim(v)


def cinv(c):
    a,b = c
    return mod(scale((a-b,-b), pow(knorm(c), -1, 9)),9)


def qr(a,b):
    assert b
    c = cinv(b[-1])
    q = [Z]*(len(a)-len(b)+1)
    while a and len(a) >= len(b):
        i = len(a)-len(b)
        q[i] = mod(mul(a[-1],c),9)
        a = plus(a, neg([Z]*i+prod([q[i]],b)))
    return q,a


def rem(a,b):
    return qr(a,b)[1]


def exact(a,b):
    q,r = qr(a,b)
    assert not r
    return q


def inverse(a,b):
    # Solve the multiplication matrix by elimination with unit pivots.
    n = len(b)-1
    cols = [rem([Z]*i+a,b) for i in range(n)]
    M = [[v[i] if i<len(v) else Z for v in cols]+[E if i==0 else Z] for i in range(n)]
    for j in range(n):
        k = next(i for i in range(j,n) if mod(M[i][j],3) != Z)
        M[j],M[k] = M[k],M[j]
        s = cinv(M[j][j])
        M[j] = [mod(mul(s,c),9) for c in M[j]]
        for i in range(n):
            if i != j:
                t = scale(M[i][j],-1)
                M[i] = [mod(add(c,mul(t,d)),9) for c,d in zip(M[i],M[j])]
    z = trim([v[-1] for v in M])
    assert rem(prod(z,a),b) == [E]
    return z


A = mod(scale(cinv((2,-1)),4),9)
f = trim([add(E,scale(A,-1))]+[Z]*10+[A])
x1 = [(8,0), E]


def reduce_pair(u,v):
    assert not rem(plus(f,neg(prod(v,v))),u)
    while len(u)>6:
        d = len(u)-1
        w = exact(plus(f,neg(prod(v,v))),u)
        assert len(w)-1 == max(11,2*d-2)-d
        u = prod([cinv(w[-1])],w)
        v = rem(neg(v),u)
    return u,v


def double(pair):
    u,v = pair
    q = exact(plus(f,neg(prod(v,v))),u)
    h = rem(prod(q,inverse(plus(v,v),u)),u)
    return reduce_pair(prod(u,u),plus(v,prod(u,h)))


def small(d):
    u,v = x1,[E]
    for _ in range(abs(d)-1):
        q = exact(plus(f,neg(prod(v,v))),u)
        h = rem(prod(q,[(5,0)]),x1)
        v = plus(v,prod(h,u))
        u = prod(u,x1)
    assert not rem(plus(f,neg(prod(v,v))),u)
    return u,v if d>0 else neg(v)


def step(pair,d):
    u,v = double(pair)
    if not d:
        return u,v
    g,b = small(d)
    h = rem(prod(plus(b,neg(v)),inverse(u,g)),g)
    return reduce_pair(prod(u,g),plus(v,prod(u,h)))


def chabauty():
    pair = small(3)
    m = 3
    for d in (0,1,2,2,0,0,-2,0,1,0,0,-1):
        pair = step(pair,d)
        m = 2*m+d
        if m==6:
            u,v = pair
        if m in (6,14791):
            print(m, [[a+9*b for a,b in poly] for poly in pair])
    w,z = pair
    assert m==14791 and len(u)==len(w)==6
    assert all(mod(c,3)==Z for c in plus(w,neg(u))+plus(z,neg(v)))
    inverse(trim([scale(c,i) for i,c in enumerate(u) if i]),u)
    h = [(a//3,b//3) for a,b in plus(w,neg(u))]
    g = prod(h,inverse(v,u))
    values = []
    for i in range(5):
        r = rem([Z]*i+g,u)
        values.append(mod(scale((r+[Z]*5)[4],-1),3))
    assert values==[Z,E,(0,2),E,E]
    print("Logarithms divided by 3 modulo 3", values)
    print("CHABAUTY OK")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    classes()
    descent()
    chabauty()
