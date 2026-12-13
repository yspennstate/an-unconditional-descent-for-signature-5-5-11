"""Exact finite calculations over the integers. Run with Python 3."""
from itertools import product

# Pair (a,b) denotes a + b*z, z^2 = 1-z. Lists in increasing t-degree.
Z, E, T = (0,0), (1,0), (0,1)
def add(x,y): return (x[0]+y[0],x[1]+y[1])
def scale(x,r): return (x[0]*r,x[1]*r)
def mul(x,y):
    a,b=x
    c,d=y
    return a*c+b*d,a*d+b*c-b*d
def mod(x,m): return (x[0]%m,x[1]%m)
def knorm(x): return x[0]**2-x[0]*x[1]-x[1]**2
def elem(i,x=E): return [Z]*i+[x]+[Z]*(10-i)
def plus(u,v): return [add(a,b) for a,b in zip(u,v)]
def times(u,v):
    w=[Z]*11
    for i,a in enumerate(u):
        if a==Z: continue
        for j,b in enumerate(v):
            if b==Z: continue
            c=mul(a,b)
            if i+j>=11: c=mul((0,2),c)
            k=(i+j)%11
            w[k]=add(w[k],c)
    return w
def det(M):
    # Cofactor expansion with memoization by column subset
    d={0:E}
    for row in M:
        h={}
        for m,v in d.items():
            s=1
            for i,x in enumerate(row):
                if m>>i&1: continue
                n=m|(1<<i)
                h[n]=add(h.get(n,Z),scale(mul(v,x),s))
                s=-s
        d=h
    return d[(1<<len(M))-1]
def norm(u): return det([times(u,elem(i)) for i in range(11)])
def rankbasis(vectors):
    B={}
    for i,x in enumerate(vectors):
        y=1<<i
        while x:
            k=x.bit_length()
            if k not in B:
                B[k]=x,y
                break
            a,b=B[k]
            x,y=x^a,y^b
        else:
            yield y
def rank(v): return len(v)-len(list(rankbasis(v)))
def unit(row):
    return list(zip(row[:11],row[11:]))
U=list(map(unit,[
[-1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[-1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[-1, -1, 0, -1, 0, -1, 0, -1, 0, -1, 0, 0, -1, 0, -1, 0, -1, 0, -1, 0, -1, 0],
[1, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, -1, 0, 1, 1, 0, 0, 0, 0, 0],
[-1, 0, -1, 0, 0, 0, 1, 0, 1, 0, 0, 1, -2, 0, -1, 0, 1, 0, 1, 0, 0, 0],
[-2, -1, 1, -1, 0, 2, 0, 0, 1, -1, -1, 1, 0, -2, 1, 1, -1, 1, 1, -1, 0, 0],
[1, 2, -1, 0, -1, -3, 0, -1, -1, 1, -1, -2, -1, -1, 2, 3, 2, 3, 1, 0, 1, 0],
[-2, -4, -5, -4, -2, 0, 2, 4, 4, 3, 1, 1, -1, -2, -2, -1, 0, 1, 2, 2, 1, 0],
[-1, -1, 0, 0, 2, -1, 1, -1, 0, -1, 1, 2, 0, 1, -1, -1, -1, 1, 0, 1, 0, 0],
[-1, 1, 1, 1, 2, 1, 0, 0, -2, -2, -2, -2, -1, 1, 2, 2, 1, 0, -1, -2, -1, -1],
[0, 1, 2, 3, 2, 2, -1, -1, -3, -2, -2, -1, 0, 1, 2, 1, 1, -1, -1, -2, -1, -1]
]))
V=plus(elem(0),elem(1))
W=unit([0,0,0,-2,0,1,0,-1,0,1,0,1,1,0,0,0,1,0,-1,0,0,0])
def evaluate(u,p,t):
    z=pow(t,11,p)*pow(2,-1,p)%p
    assert (z*z+z-1)%p==0
    return sum((a+z*b)*pow(t,i,p) for i,(a,b) in enumerate(u))%p
def sat():
    assert len(U)==12 and all(abs(knorm(norm(u)))==1 for u in U)
    assert U[0]==elem(0,(-1,0)) and U[1]==elem(0,T)
    M=[]
    for p in range(3,200,2):
        if p in (5,11) or any(p%d==0 for d in range(2,p)): continue
        for t in range(p):
            if (t**22+2*t**11-4)%p: continue
            chars=[pow(evaluate(u,p,t),(p-1)//2,p) for u in U]
            assert 0 not in chars
            row=sum(1<<i for i,c in enumerate(chars) if c==p-1)
            if rank(M+[row])>len(M):
                M.append(row)
                print('prime, root, character row',p,t,format(row,'03x'))
                if len(M)==12: return
    raise ValueError('insufficient characters')
def dy(u):
    # Work modulo t^22 = 4*z^2
    u=[mod(x,4) for x in times(times(u,u),u)]
    assert mod(u[0],2)==E
    b=0
    for j in range(1,22):
        x=u[j%11]
        if j>=11:
            assert mod(x,2)==(E if j==11 else Z)
            x=mul((x[0]//2,x[1]//2),(1,1))
        x=mod(x,2)
        if x==Z: continue
        if j%2:
            b |= (x[0]+2*x[1]) << (j-1)
            v=elem(0)
            for bit,y in zip(x,(E,T)):
                if bit:
                    c=elem(j%11,y if j<11 else mul((0,2),y))
                    v=times(v,plus(elem(0),c))
        else:
            v=plus(elem(0),elem(j//2,mod(mul(x,x),2)))
            v=times(v,v)
        u=[mod(y,4) for y in times(u,v)]
    assert u==elem(0)
    return b
F=[Z,E,T,(1,1)]
def irreducible(g):
    d=len(g)-1
    for k in range(1,d//2+1):
        for a in product(F,repeat=k):
            h=g.copy()
            for i in range(d,k-1,-1):
                for j in range(k):
                    h[i-k+j]=mod(add(h[i-k+j],mul(h[i],a[j])),2)
            if h[:k]==[Z]*k: return False
    return True
def traceok(g):
    d=len(g)-1
    sums=[(d,0)]
    for n in range(1,12):
        s=scale(g[d-n],n) if n<=d else Z
        for j in range(1,min(n-1,d)+1): s=add(s,mul(g[d-j],sums[n-j]))
        sums.append(mod(s,2))
    return mul(add(sums[0],sums[11]),(1,1))[1]%2==0
def loc(g):
    d=len(g)-1
    assert d<=5 and g[-1]==E and irreducible(g) and traceok(g)
    v=[Z]*11
    v[:2*d+1:2]=g[::-1]
    if d%2: v=times(v,elem(0,(-3,-1)))
    return v
def localbasis():
    R=[]
    for d in range(1,6):
        for r in product(F,repeat=d):
            g=list(r)+[E]
            if irreducible(g) and traceok(g):
                for a in (F[:3] if d==1 else [Z]):
                    h=g.copy()
                    h[0]=add(g[0],scale(a,2))
                    v=dy(loc(h))
                    if rank(R+[v])>len(R):
                        print('local polynomial, column',h,hex(v))
                        R.append(v)
                        if len(R)==10: return R
    raise ValueError('insufficient local points')
def red(v):
    # Residue field at t^5+t^4+4t^3+4t^2+3t+1 over F_5
    q=[(a+2*b)%5 for a,b in v]
    for i in reversed(range(5,len(q))):
        for j,c in enumerate([1,3,4,4,1]):
            q[i-5+j]=(q[i-5+j]-c*q[i])%5
    return q[:5]
def main():
    sat()
    print('norms',list(map(norm,U+[V,W])))
    assert norm(V)==(1,2) and abs(knorm(norm(W)))==5**5
    assert red(W)==[0]*5 and evaluate(V,5,4)==0
    R=localbasis()
    G=[times(u,elem(0,norm(u))) for u in U[2:]+[V,W]]
    cols=R+list(map(dy,G))
    print('dyadic',rank(cols),[hex(k) for k in rankbasis(cols)])
    print('global columns',[hex(dy(g)) for g in G])
    assert rank(R)==10 and rank(cols)==20
    H=times(times(G[3],G[4]),G[8])
    D=dy(loc([(-1,0),E]))
    print('H, D',hex(dy(H)),hex(D))
    assert D and D==dy(times(G[0],G[10]))
    assert rank(R+[dy(H),D])==10
    assert all(dy(times(g,h))==dy(g)^dy(h) for g in G for h in G)
    assert red(H)==[4,3,3,4,2]
    M=[[(u,0) for u in red([Z]*i+H)] for i in range(5)]
    assert det(M)[0]%5==3
    print('quintic residue, norm',red(H),det(M)[0]%5)
if __name__=='__main__': main()
