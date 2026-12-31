# SPDX-License-Identifier: Apache-2.0
"""Check a replacement for the finite implication of Proposition 2, using exact arithmetic.
No numerical solver, external package, or manuscript file is used by this checker.
"""
from fractions import Fraction as Q
from math import lcm
import json
from itertools import product
import lzma
from pathlib import Path

UNIT = 10 ** 10
B, K, EPS = Q(717, 200), Q(517, 200), Q(1, 10**8)
OMEGA = B - 3 - EPS
BANDS = {'x': (0, 24, 29, 33, 37, 100), 'y': (0, 16, 21, 25, 29, 100)}
BASE = 'xyutzw'
NAMES = tuple(p + n for p in ('', 'i', 'o') for n in BASE)
COORDS = ['1', 'xi', 'slack'] + [v+n for n in NAMES for v in 'abFJPQSfkglcdorHG']
NUMBER = {key:index for index,key in enumerate(COORDS)}
INCOMING = dict(zip('utzw', 'fkco'))
OUTGOING = dict(zip('utzw', 'lgdr'))

def pivot_valid(w):
    if not w or any(type(v) is not int or v < 0 for v in w.values()):
        return False
    for key in w:
        if key in ('U','V','I','J','pq','pi','jq','ji'):
            continue
        if not (len(key)>2 and key[0] in 'iq' and key[1] in 'PFT'
                and key[2:].isdigit() and 1<=int(key[2:])<=500):
            return False
    # For p=0 and p=1-q, test each segment of the price polynomial.
    cuts=sorted({0,1000}|{int(k[2:]) for k in w if len(k)>2})
    M=2*lcm(*cuts[1:-1])
    U,V,I,J,pq,pi,jq,ji=[w.get(k,0) for k in ('U','V','I','J','pq','pi','jq','ji')]
    for u,i,j in product(range(2),repeat=3):
        # p = u*(1-q)
        C=-200*(u*U+i*I+j*J)+517*(u*pq+(u+i)*pi+j*jq+(j+i)*ji)-717*(u*i*pi+i*j*ji)
        B=200*(u*U-V)+517*((1-u)*pq-u*pi+jq)-717*(u*pq-u*i*pi+j*jq)
        A=717*u*pq
        for l,h in zip(cuts,cuts[1:]):
            a,b,c=A*M,B*M,C*M
            for key,wt in w.items():
                if len(key)<=2:continue
                t=int(key[2:])
                # 717/2 - 200 = 317/2, so evaluate with a second factor of two
                if t<=l:m,n=0,317*M
                else:m,n=717*1000*(M//t),-400*M
                if key[0]=='i':
                    b += i*wt*m//2
                    c += i*wt*n//2
                else:
                    a += wt*m//2
                    b += wt*n//2
            if min(a*x*x+b*x*1000+c*10**6 for x in (l,h)) < 0:
                return False
            if a>0 and 2*a*l < -b*1000 < 2*a*h and b*b>4*a*c:
                return False
    return True

def require(test, *args):
    if not test:
        raise ValueError('failed check', *args)

def unique(items):
    result = dict(items)
    require(len(result) == len(items), 'duplicate key')
    return result

def decode(line):
    return json.loads(line, object_pairs_hook=unique)

class Row(dict):
    """The constant coefficient is stored with key '1'."""
    def __add__(self, x):
        if not isinstance(x, Row):
            x = Row({'1':x})
        out = self.copy()
        for v,w in x.items():
            out[v] = out.get(v,0) + w
        return Row(out)
    __radd__ = __add__
    def __neg__(self):
        return Row({v:-w for v,w in self.items()})
    def __sub__(self, x):
        return self + (-x)
    def __rsub__(self, x):
        return -self + x
    def __mul__(self, x):
        return Row({v:w*x for v,w in self.items()})
    __rmul__ = __mul__
    def __truediv__(self, x):
        return self * Q(1,x)

X = {k:Row({k:1}) for k in COORDS}
XI = X['xi']
SLACK = X['slack']

def pivot_row(w, n, rev, E):
    # The origin and partner are exchanged together with all associated fields.
    a,b,F,J,P,H = (X[v+n] for v in ('baJFQG' if rev else 'abFJPH'))
    C = P/2 + E*H
    terms = {'U':1-a-F, 'V':1-b-J, 'I':1-b, 'J':1-a}
    for key in ('pq','pi','jq','ji'):
        terms[key] = -K-XI
    out = Row()
    for key, weight in w.items():
        if key in terms:
            z = terms[key]
        else:
            c = Q(500,int(key[2:]))
            D = {'F':F, 'P':C, 'T':C+(1-1/c)*(C-F)}[key[1]]
            z = -K*a-XI-K*c*D
        out += weight*z
    return out / 10**9

def band_rows(n, index, E):
    A,C,v,U = (X[var+n] for var in ('JQgG' if n=='x' else 'FPfH'))
    low,high = [Q(t,100) for t in BANDS[n][index:index+2]]
    return {'branch '+n:low-C, 'trim '+n:U-(1-low)*v,
            'top '+n:A-C/2-high/2-E*(1-high)*v,
            'join '+n:2*A+(1-2*E)*U-C-high-(1-high)*v}

def distance(tag,i,j):
    if tag=='in' and j in BASE and i=='i'+j:
        return X['a'+j]
    if tag=='out' and i in BASE and j=='o'+i:
        return X['b'+i]
    if i in INCOMING and tag=={'u':'f','t':'k','z':'P','w':'O'}[i]:
        return X['a'+j]+X[INCOMING[i]+j]
    if j in OUTGOING and tag=={'u':'l','t':'g','z':'S','w':'Q'}[j]:
        return X['b'+i]+X[OUTGOING[j]+i]
    raise ValueError('unknown pair',tag,i,j)

def pair_row(tag,i,j,code,L,A,Beta,ratio):
    # Table 2 and (20)–(21). L,A,Beta are lambda,alpha,beta. ratio = omega/lambda.
    require(i in NAMES and j in NAMES and len(code)==2)
    a = lambda v:X[v+i]
    b = lambda v:X[v+j]
    R = {'P':a('P'), 'S':b('S'), 'Z':a('c')+b('d')}[code[0]]
    D1 = X['at']+X['ft']
    D2 = X['au']+X['ku']
    Vz = X['bt']+X['dt']
    Vw = X['au']+X['ou']
    Vs = X['bt']+X['St']
    N = a('f')+b('g')
    code2 = code[1]
    T = {'P':(D1+D2,a('P')), 'Q':(D1+D2,b('Q')),
         'v':(D1+D2,a('c')+b('d')), 'w':(D1+D2,a('o')+b('r')),
         'r':(D1+b('l')+X['bt'],a('P')), 's':(D1+a('k')+X['au'],b('Q')),
         'h':(D1+b('l')+Vz,a('c')), 'b':(D1+a('k')+Vw,b('r')),
         'm':(N+D2,0), 'a':(N+Vs,0), 'c':(N+Vw,0)}
    x,y = T[code2]
    z = (A-L)*{'h':b('d'),'b':a('o')}.get(code2,0)
    C = a('a')+b('b')+(R+L*x+A*y+z+(1-Beta)*(a('k')+b('g')))/2
    h = L-OMEGA
    if tag=='min':
        require((i,j)==('x','y'))
        return C+ratio*SLACK-h+XI
    return C-(1-ratio)*SLACK-h-K*distance(tag,i,j)

def row(key,pivots,L,A,Beta,E,ratio):
    fields = key.split()
    if key=='fixz':
        return X['Py']-X['cy']
    if key=='fixw':
        return X['Qx']-X['rx']
    if len(key)==3 and key[0] in '+-':
        i,j = key[1:]
        expr = X['a'+j]+X[INCOMING[i]+j]-X['b'+i]-X[OUTGOING[j]+i]
        return expr if key[0]=='+' else -expr
    if len(fields)==2:
        tag,n = fields
        require(n in NAMES)
        f = lambda k:X[k+n]
        return {'c':f('c')-f('P'), 'd':f('d')-f('S'), 'r':f('r')-f('Q'),
                'H':f('H')-f('f'), 'G':f('G')-f('g'),
                'F':f('F')-f('P')-E*f('H'), 'J':f('J')-f('Q')-E*f('G'),
                'meanF':f('P')/2+Q(27,100)*f('f')-f('F'),
                'meanJ':f('Q')/2+Q(27,100)*f('g')-f('J')}[tag]
    if key.startswith('@'):
        name,d,index = fields
        require(name[1:] in NAMES and d in ('0','1') and int(index)>=0)
        return pivot_row(pivots[int(index)],name[1:],int(d),E)
    return pair_row(*fields,L,A,Beta,ratio)

def compile_rows(tags,pivots):
    # Coefficients are affine in L,A,Beta,E,omega/L separately and jointly.
    # Compile their six basis values so the verification loop works on integers only.
    bandids = {tag+n:j for j,k in enumerate(tags)
               for tag in ('branch ','trim ','top ','join ') for n in ('x','y') if k==tag+n}
    units = [(0,)*5] + [tuple(int(i==j) for j in range(5)) for i in range(5)]
    def linear(expressions):
        keys = set().union(*expressions)
        for k in keys:
            base = expressions[0].get(k,0)
            yield NUMBER[k], (base,*(v.get(k,0)-base for v in expressions[1:]))
    rows = {j:list(linear([row(k,pivots,*x) for x in units])) for j,k in enumerate(tags)
            if j not in bandids.values()}
    bands = {}
    for n in ('x','y'):
        for index in range(5):
            values = [band_rows(n,index,x[3]) for x in units]
            bands[n,index] = {bandids[k]:list(linear([m[k] for m in values]))
                              for k in values[0] if k in bandids}
    allrows = [*rows.values(),*(a for b in bands.values() for a in b.values())]
    den = lcm(*(x.denominator for r in allrows for _,vs in r for x in vs))
    def scale(p):
        return [(j,*(int(den*x) for x in vs)) for j,vs in p]
    rows = {k:scale(v) for k,v in rows.items()}
    bands = {b:{k:scale(v) for k,v in m.items()} for b,m in bands.items()}
    def specialize(scales):
        l,a,b,e,_ = scales
        def exact(r):
            # Stored denominator den * UNIT * l. This retains the whole slack box [0,1].
            return [(j, (v*UNIT+x*l+y*a+z*b+w*e)*l + s*int(OMEGA*UNIT)*UNIT)
                    for j,v,x,y,z,w,s in r]
        base = [None]*len(tags)
        for k,v in rows.items():
            base[k]=exact(v)
        patches = {ij:{k:exact(v) for k,v in tab.items()} for ij,tab in bands.items()}
        for y in range(5):
            for x in range(5):
                for patch in (patches['x',x],patches['y',y]):
                    for k,v in patch.items():
                        base[k]=v
                yield base, den*UNIT*l
    return specialize

def minimum(rows,weights):
    require(type(weights) is list and len(weights)%2==0 and
            all(type(n) is int and n>=0 for n in weights),'bad integer weight')
    sums = [0]*len(COORDS)
    for k,a in zip(weights[::2],weights[1::2]):
        for j,c in rows[k]:
            sums[j] += a*c
    return sums[0]+sum(c for c in sums[1:] if c<0)

def log_bounds(r):
    v = (r-1)/(r+1)
    lo = 2*sum(v**(2*j+1)/(2*j+1) for j in range(6))
    return lo,lo+2*v**13/(13*(1-v*v))

def direct_rows(tags,pivots):
    # Slower check with no coefficient compilation or interpolation in the parameters.
    def specialize(scales):
        lam,alpha,beta,E,_ = (Q(v,UNIT) for v in scales)
        def sparse(r):
            return [(NUMBER[key],value) for key,value in r.items()]
        branch = {n:[band_rows(n,index,E) for index in range(5)] for n in ('x','y')}
        base = [None]*len(tags)
        for j,k in enumerate(tags):
            if k not in branch['x'][0] and k not in branch['y'][0]:
                base[j] = sparse(row(k,pivots,lam,alpha,beta,E,OMEGA/lam))
        for y in range(5):
            for x in range(5):
                patch = branch['x'][x] | branch['y'][y]
                for k,r in patch.items():
                    if k in tags:
                        base[tags.index(k)] = sparse(r)
                yield base,1
    return specialize

def check(source,verbose=False,direct=False):
    params = decode(next(source))
    p = params['pivots']
    tags = params['keys']
    require(params['units']==UNIT and len(tags)==len(set(tags)))
    require(all(pivot_valid(w) for w in p),'pivot polynomial test')
    specialize = (direct_rows if direct else compile_rows)(tags,p)
    m = params['scales']
    require(type(m) is int and m>0)
    t = 2
    qlo = qhi = prev = 0
    worst = None
    require(m==279 and len(p)==49, "witness dimensions")
    for i in range(m):
        scales,*certs = decode(next(source))
        require(len(certs)==25 and all(type(k) is int for k in scales))
        L,A,Beta,E,R = (Q(v,UNIT) for v in scales)
        if i==212:
            require(t<Q(5,2)<=t*R and L==Q(772733,10**6),'example in Section 7.2')
        lo,hi = log_bounds(R)
        require(OMEGA<L<1 and prev<=L and R>1 and L<=A<=Beta<=1,'order',i)
        require(A<=L+qlo and Beta>=min(1,L+qhi+L*hi),'probabilities',i)
        require(Q(1,t)<=E<=Q(1,2),'exit',i)
        if i==0: require(4-L<=B,'descendants')
        if i+1==m:require(Beta==1,'last row')
        prev = L
        qlo += L*lo
        qhi += L*hi
        t *= R
        for j,(rows,d) in enumerate(specialize(scales)):
            gap = Q(minimum(rows,certs[j]),d)
            require(gap>0,'nonpositive minimum',i,j,gap)
            if worst is None or gap<worst:
                worst,where = gap,(i,j)
            if verbose:print(i,j,gap)
    require(not source.read().strip(),'trailing data')
    require(t<=Q(27,10) and 1<=L+qlo<=L+qhi<=1+EPS,'normalization')
    mu = L*t
    require(mu+B+4*EPS<Q(5664071,10**6),'factor')
    print(f'{len(p)} valid pivot combinations. {25*m} strictly positive case minima.')
    print('Minimum',worst,'at',where, 'with floor',worst//1)
    print('Upper bounds rounded upward to 12 decimal places (as integers times 10^-12)')
    for k,v in [('t_end',t),('mass',L+qhi),('mu',mu),('mu+B+4*epsilon',mu+B+4*EPS)]:
        print(k,-((-v*10**12)//1))

if __name__=='__main__':
    import sys
    path = Path(__file__).with_name('tour.jsonl.xz')
    with lzma.open(path,'rt',encoding='utf-8') as f:
        check(f,'--all' in sys.argv[1:], '--direct' in sys.argv[1:])
