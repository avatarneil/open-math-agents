"""Checker for HelfgottMixedOrbitEntropy.html.

Certifies, with a tangent-bracket bound in double precision, the one-variable inequality
    M_{a,w} := max_{w x + (1-w) y = 0.1} [ a w H(x) + (1-w)/3 H(y) ] <= (a - 1/2) h,
a = 1 - 1/(2t), at (w, t) = (0.15, 50), which gives rate >= h for all pair
fractions w <= 0.15.  Also: tabulates the new rate R_t(w) = 2(a h - M_{a,w}),
the previous array rate, and the cut-construction rate 2(h - g(w)); computes
thresholds; and sanity-checks the per-star chain on random joint laws.
Run: python3 -I HelfgottMixedOrbitEntropy.py  (standard library only)
"""
import itertools, math, random

def Hf(x):
    if x <= 0 or x >= 1: return 0.0
    return -x*math.log(x) - (1-x)*math.log(1-x)

h = Hf(0.1)

def certify(w, t):
    """Tangent-bracket certificate in double precision.  phi is concave, so for any
    xL < xR with phi'(xL) > 0 > phi'(xR) the two tangent lines bound phi everywhere and
    max phi <= value at their intersection.  Returns (bound, target, margin); the margin
    is checked to exceed 1e-6, far above double rounding (~1e-15)."""
    a = 1 - 1/(2*t); s = 0.1
    def phi(x):
        y = (s - w*x)/(1-w); return a*w*Hf(x) + (1-w)/3*Hf(y)
    def dphi(x):
        y = (s - w*x)/(1-w); return a*w*math.log((1-x)/x) - w/3*math.log((1-y)/y)
    lo, hi = 1e-9, min(1-1e-9, s/w - 1e-9)
    for _ in range(200):
        m = (lo+hi)/2
        if dphi(m) > 0: lo = m
        else: hi = m
    xL, xR = lo - 1e-7, hi + 1e-7
    dL, dR = dphi(xL), dphi(xR)
    assert dL > 1e-9 and dR < -1e-9
    pL, pR = phi(xL), phi(xR)
    xs = (pR - pL + dL*xL - dR*xR)/(dL - dR)
    bound = pL + dL*(xs - xL)
    target = (a - 0.5)*h
    return bound, target, target - bound

def M(w, a):
    """float value of M_{a,w} at the cut fraction 0.1 (interior Lagrange point)."""
    if w == 0: return Hf(0.1)/3
    if w == 1: return a*Hf(0.1)
    def df(x):
        y = (0.1 - w*x)/(1-w)
        return a*math.log((1-x)/x) - math.log((1-y)/y)/3
    lo, hi = max(1e-12, (0.1-(1-w))/w + 1e-12), min(1-1e-12, 0.1/w - 1e-12)
    for _ in range(200):
        m = (lo+hi)/2
        if df(m) > 0: lo = m
        else: hi = m
    x = (lo+hi)/2; y = (0.1 - w*x)/(1-w)
    return a*w*Hf(x) + (1-w)/3*Hf(y)

def rate_new(w, t):  # in units of nats per N
    a = 1 - 1/(2*t); return 2*(a*h - M(w, a))

def rate_new_inf(w): return 2*(h - M(w, 1.0))

def rate_old(w):
    return max((4/3 - 1/t)*h - w*t*math.log(2)/3 for t in range(3, 200))

def g_cut(w):  # max (w/2)H(x) + (1-w)/3 H(y), w x + (1-w) y = 0.1
    if w == 0: return h/3
    if w == 1: return h/2
    def df(x):
        y = (0.1 - w*x)/(1-w)
        return 0.5*math.log((1-x)/x) - math.log((1-y)/y)/3
    lo, hi = max(1e-12, (0.1-(1-w))/w + 1e-12), min(1-1e-12, 0.1/w - 1e-12)
    for _ in range(200):
        m = (lo+hi)/2
        if df(m) > 0: lo = m
        else: hi = m
    x = (lo+hi)/2; y = (0.1 - w*x)/(1-w)
    return w/2*Hf(x) + (1-w)/3*Hf(y)

def bisect(f, lo, hi):
    for _ in range(100):
        m = (lo+hi)/2
        if f(m) > 0: lo = m
        else: hi = m
    return (lo+hi)/2

def F_pi(w, a, pi):  # single-bit objective after optimizing the decomposition, cut fraction pi
    def df(x):
        y = (pi - w*x)/(1-w)
        return a*math.log((1-x)/x) - math.log((1-y)/y)/3
    lo, hi = max(1e-12, (pi-(1-w))/w + 1e-12), min(1-1e-12, pi/w - 1e-12)
    for _ in range(200):
        m = (lo+hi)/2
        if df(m) > 0: lo = m
        else: hi = m
    x = (lo+hi)/2; y = (pi - w*x)/(1-w)
    return a*Hf(pi) - a*w*Hf(x) - (1-w)/3*Hf(y)

def star_chain_check(trials=3000, seed=1):
    """Random joint laws of (T, X) with X in {0,1}^t: check
       I(T;X)/2 + (1-w)/6 H(X|T=3) + (sum_e H(X_e) - H(X))/(2t)
         >= avg_e [ (1-1/(2t)) I(T;X_e) + (1-w)(2/3-1/(2t)) H(X_e|T=3) ]."""
    rng = random.Random(seed); worst = 1e9
    def ent(p): return -sum(q*math.log(q) for q in p if q > 0)
    for _ in range(trials):
        t = rng.choice([3, 4, 5]); w = rng.random()
        cells = list(itertools.product([0, 1], repeat=t))
        def law():
            v = [rng.random()**rng.choice([1, 4, 12]) for _ in cells]; s = sum(v); return [x/s for x in v]
        q2, q3 = law(), law()
        p = [w*a + (1-w)*b for a, b in zip(q2, q3)]
        HX = ent(p); I = HX - w*ent(q2) - (1-w)*ent(q3)
        marg = lambda q, e: sum(qq for qq, c in zip(q, cells) if c[e])
        Hm = lambda x: Hf(x)
        Le = sum(Hm(marg(p, e)) for e in range(t))
        lhs = I/2 + (1-w)/6*ent(q3) + (Le - HX)/(2*t)
        rhs = 0
        for e in range(t):
            pe, p2, p3 = marg(p, e), marg(q2, e), marg(q3, e)
            Ie = Hm(pe) - w*Hm(p2) - (1-w)*Hm(p3)
            rhs += (1-1/(2*t))*Ie + (1-w)*(2/3-1/(2*t))*Hm(p3)
        rhs /= t
        worst = min(worst, lhs - rhs)
    return worst

if __name__ == '__main__':
    b, tgt, mg = certify(0.15, 50)
    print('M_{a,0.15} upper bound (t=50):', b)
    print('target (a-1/2)h              :', tgt, ' margin', mg)
    assert mg > 1e-6
    print('=> rate >= h for every pair fraction w <= 0.15 (monotone in w)')
    # sanity: rate_new(0,t) equals the odd-entropy triple rate (4/3-1/t)h
    for t in (3, 6, 50):
        assert abs(rate_new(0, t) - (4/3 - 1/t)*h) < 1e-12
    # minimum over cut fraction pi in [0.1, 0.5] is at 0.1
    for w in (0.05, 0.15, 0.5, 0.9):
        vals = [F_pi(w, 1 - 1/100, 0.1 + 0.4*k/400) for k in range(401)]
        assert min(vals) == vals[0], w
    print('threshold t->inf : w* =', bisect(lambda w: rate_new_inf(w) - h, 1e-6, 0.5))
    for t in (6, 10, 20, 50, 100):
        print(f'threshold t={t:<4}: w* =', bisect(lambda w: rate_new(w, t) - h, 1e-6, 0.5))
    print('old array threshold h/(12 log 2) =', h/(12*math.log(2)))
    print('\n w     old/h    new(t=inf)/h  cut/h')
    for w in (0, .02, .0391, .08, .12, .15, .1592, .2, .3, .5, .7, .9, 1):
        print(f'{w:5.4f} {max(rate_old(w),0)/h:8.4f} {rate_new_inf(w)/h:10.4f} {2*(h-g_cut(w))/h:9.4f}')
    print('\nper-star chain, worst slack over random laws:', star_chain_check())
