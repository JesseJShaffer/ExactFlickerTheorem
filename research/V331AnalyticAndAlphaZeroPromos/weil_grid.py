"""Rational grid replay for the two v3.30 normalizations at height zero.
All operations on the grid are integer operations. Quadrature is a finite model.
"""
from fractions import Fraction as F
from math import isqrt
from functools import lru_cache

H = 30030
KINDS = ("zeta", "chi_-4", "chi_+12", "dedekind_Q_i", "dedekind_Q_sqrt3")


def turn(pw):
    return (1, (0, 1, 0, -1)[pw % 4],
            (0, 1, 0, 0, 0, -1, 0, -1, 0, 0, 0, 1)[pw % 12])


class Grid:
    def __init__(self, bits):
        self.unit = u = 1 << bits
        self.ln2 = self.log_unit(2*u)
        self.horizon = self.log_int(H)
        # Fixed rational inputs log(pi) + Euler's constant, as in Bridge 4.
        self.offset = round(u * F("1.72194555075093303474993944143546114268945"))
        self.nodes = self.gauss24()

    def log_unit(self, x):
        u = self.unit
        a = (x-u)*u//(x+u)
        b = a*a//u
        ans = 0
        for j in range(1, 115, 2):
            ans += a//j
            a = a*b//u
        return 2*ans

    @lru_cache(None)
    def log_int(self, x):
        k = x.bit_length()-1
        return k*self.ln2+self.log_unit(self.unit*x >> k)

    @lru_cache(None)
    def exp_grid(self, x):
        u = self.unit
        k, y = divmod(x, self.ln2)
        a = u
        for j in range(46, 0, -1):
            a = u + a*y//(j*u)
        return a << k if k >= 0 else a >> -k

    def cosh_grid(self, x):
        return (self.exp_grid(x)+self.exp_grid(-x))//2

    def cos_grid(self, x):
        u = self.unit
        y = x//512
        a = u
        for j in range(42, 0, -2):
            a = u - a*y*y//(u*u*j*(j-1))
        for _ in range(9):
            a = 2*a*a//u-u
        return a

    def gauss24(self):
        u = self.unit

        def poly(t):
            a, b = u, t
            for j in range(2, 25):
                a, b = b, ((2*j-1)*t*b//u-(j-1)*a)//j
            return a, b

        nodes = []
        for j in range(256):
            lo, hi = j*u//256, (j+1)*u//256
            sg = poly(lo)[1] > 0
            if sg == (poly(hi)[1] > 0):
                continue
            while hi-lo > 1:
                mid = (hi+lo)//2
                if (poly(mid)[1] > 0) == sg:
                    lo = mid
                else:
                    hi = mid
            a, b = poly(lo)
            wt = 2*(u*u-lo*lo)*u//(576*a*a)
            assert abs(b) < 2048
            nodes.extend([(lo, wt), (-lo, wt)])
        assert len(nodes) == 24 and abs(sum(w for _,w in nodes)-2*u) < 1000000
        return nodes

    def quad(self, width, idx, splits=1):
        u = self.unit
        for j in range(splits):
            for t, w in self.nodes:
                yield (width*idx + width*((2*j+1)*u+t)//(2*splits*u), w*width//(2*splits*u))

    def b3(self, t):
        u, t = self.unit, abs(t)
        if t >= 2*u:
            return 0
        if t >= u:
            v = 2*u-t
            return v*v*v//(6*u*u)
        return (4*u*u*u-6*t*t*u+3*t*t*t)//(6*u*u)

    def powers(self, bank):
        u = self.unit
        for p in bank:
            pw, y = p, self.log_int(p)
            while pw <= H:
                yield y, 2*self.log_int(p)*u//isqrt(pw*u*u), turn(pw)
                pw *= p
                y += self.log_int(p)

    def make(self, bank, size, precision, pole_scale):
        u, width = self.unit, self.horizon//(2*size+2)
        qlog = [self.log_int(n)-self.offset for n in (1, 4, 12)]
        # Fold the four B-splines into a pair at distances i+j and |i-j|.
        def pair(index, z):
            return width*(self.b3(z-index*u)+self.b3(z+index*u))//(4*u)
        pairs = range(2*size+1)
        zero = [pair(i,0) for i in pairs]
        tail = -self.log_unit(u-u//(H*H))
        sums = [[f*(v+tail)//u for f in zero] for v in qlog]
        for idx in range(2*size+2):
            for y,w in self.quad(width,idx):
                t = self.exp_grid(-2*y)
                a = self.exp_grid(-y//2)
                b = self.exp_grid(-3*y//2)
                for i,f in enumerate(zero):
                    g = pair(i,y*u//width)
                    for j,l in enumerate((a,b,a)):
                        sums[j][i] += 2*w*(f*t-g*l)//((u-t)*u)
        for y,w,chi in self.powers(bank):
            k = y//width
            for i in range(max(0,k-1),min(k+3,2*size+1)):
                val = w*pair(i,y*u//width)//u
                for j,c in enumerate(chi):
                    sums[j][i] -= c*val
        fac = 8*(self.cosh_grid(width//2)-u)*u//width
        pole = [round(F(pole_scale*fac*self.cosh_grid((i+1)*width//2),u*u)) for i in range(size)]
        for kind,indices in zip(KINDS, [(0,), (1,), (2,), (0,1), (0,2)]):
            def cell(i,j):
                total = sum(sums[k][abs(i-j)]+sums[k][i+j+2] for k in indices)
                return round(F(total*precision,u))-(precision//10000000 if i == j else 0)
            yield kind, [[cell(i,j) for j in range(size)] for i in range(size)], pole if 0 in indices else []

    def dipole(self, bank):
        u, h = self.unit, self.horizon//20
        t = -self.log_unit(u-self.exp_grid(-4*h))
        arch = [4*(self.log_int(k)-self.offset+t)//3 for k in (1,4,12)]
        pole, p_h, q_neg = 0, [0]*3, [0,0]

        def profile(y):
            z = y*u//h
            return 2*self.b3(z)-self.b3(z-18*u)-self.b3(z+18*u)

        for idx in (0,1,16,17,18,19):
            for y,w in self.quad(h,idx,9):
                g = profile(y)
                f = g*self.cos_grid(20*y)//u
                pole += 4*w*f*self.cosh_grid(y//2)//(u*u)
                # Paired transforms at offsets 0 and 40 in the quartet.
                for k,z in enumerate((y//5,y//4)):
                    q_neg[k] += 4*w*g*self.cosh_grid(z)*(u+self.cos_grid(40*y))//(u*u*u)
                t = self.exp_grid(-2*y)
                f0 = 4*u//3 if idx < 2 else 0
                for k,j in enumerate((1,3,1)):
                    arch[k] += 2*w*(f0*t-f*self.exp_grid(-j*y//2))//(u*(u-t))
        for y,w,chi in self.powers(bank):
            val = w*profile(y)*self.cos_grid(20*y)//(u*u)
            for k,c in enumerate(chi):
                p_h[k] += c*val
        return [[round(F(z*1000000000,u)) for z in (p,a,b,*q_neg)]
                for p,a,b in zip((pole,0,0),arch,p_h)]


def project(mat, pole):
    if not pole:
        return mat
    r = range(1,len(mat))
    a = pole[0]
    return [[a*a*mat[i][j]-a*pole[i]*mat[0][j]-a*pole[j]*mat[i][0]+pole[i]*pole[j]*mat[0][0]
             for j in r] for i in r]


def ldlt(mat):
    r = range(len(mat))
    d, l = [], [[F(i == j) for j in r] for i in r]
    for j in r:
        for i in range(j,len(mat)):
            a = mat[i][j]-sum(l[i][k]*l[j][k]*d[k] for k in range(j))
            if i == j:
                assert a
                d.append(F(a))
            else:
                l[i][j] = a / d[j]
    assert all(mat[i][j] == sum(l[i][k]*l[j][k]*d[k] for k in r) for i in r for j in r)
    return l, d


def panel(target):
    # Leading minors are the diagonal entries. Normalize columns in Lean.
    lower, pivots = ldlt(target)
    assert all(x > 0 for x in pivots)
    scale, diagonal = 1, []
    for x in pivots:
        scale *= x
        assert scale.denominator == 1
        diagonal.append(scale.numerator)
    data = [lower[i][j]*diagonal[j] for i in range(len(target)) for j in range(i+1)]
    assert all(v.denominator == 1 for v in data)
    return [v.numerator for v in data]


def lean_data(bank):
    names = ['zeta30', 'chi4Grid', 'chi12Grid', 'gaussGrid', 'sqrt3Grid']
    for name, (kind, cells, pole) in zip(names, Grid(116).make(bank,10,1000000000,10000000)):
        lower = [v for i,row in enumerate(cells) for v in row[:i+1]]
        rect = project(cells,pole)
        yield (f"def {name} : GridCert :=\n  ⟨{lower},\n   {pole},\n   {panel(rect)}⟩\n"
               f"theorem {name}_ldlt_checked : checkGrid {name} {len(rect)} = true := by rfl\n")
