"""Independent integer interval test. No imports, data files or floating point."""
if not __debug__:
    raise RuntimeError("Run without -O so certificates are checked.")

S = 10**64
D, B, L = 2**26, 40, 2821772544
n = D // 2
goal = S // 10**6


def up(a, b):
    assert b > 0
    return -((-a) // b)


def render(x, digits, upwards=False):
    a = x * 10**digits
    r = up(a, S) if upwards else a // S
    return f"{r // 10**digits}.{r % 10**digits:0{digits}d}"


def report(label, pair, digits=23):
    lo, hi = pair
    assert 0 < lo <= hi
    print(f"{label} in [{render(lo, digits)}, {render(hi, digits, True)}]")


def atan_inverse(m):
    # Alternating, even number of terms gives a lower partial sum.
    lo = hi = 0
    for i in range(120):
        d = (2*i+1)*m**(2*i+1)
        z = (-1)**i * S
        lo += z // d
        hi += up(z, d)
    return lo, hi + up(S, 241*m**241)


def log_at(x):
    # Scaled integer x/S in [1,2], y=1-S/x in [0,1/2].
    assert S <= x <= 2*S
    lower = upper = S
    lo = hi = 0
    for j in range(1, 200):
        lower = lower * (x-S) // x
        upper = up(upper * (x-S), x)
        lo += lower // j
        hi += up(upper, j)
    return lo, hi + up(2*S, 200*2**200)


def exp_minus(x):
    # Taylor around zero through the odd term 201 and the even term 202.
    assert 0 <= x <= 32*S
    lo = hi = tl = th = S
    for j in range(1, 203):
        tl = tl*x // (S*j)
        th = up(th*x, S*j)
        if j % 2:
            lo -= th
            hi -= tl
        else:
            if j < 202:
                lo += tl
            hi += th
    assert 0 < lo <= hi and hi-lo < 10**11
    return lo, hi


p2 = atan_inverse(2)
p3 = atan_inverse(3)
pi_lo, pi_hi = 4*(p2[0]+p3[0]), 4*(p2[1]+p3[1])
ln2l, ln2h = log_at(2*S)
# log(2*pi) = log(pi/2) + 2 log(2).
cl = log_at(pi_lo//2)[0] + 2*ln2l
ch = log_at(up(pi_hi, 2))[1] + 2*ln2h
assert 3*S < pi_lo < pi_hi < 4*S and ch-cl < 10**9


def offset(bits):
    # Input is S times a (possibly nonintegral) number of bits.
    b = bits - D*B*S
    assert b > 0
    return b*ln2l//S - n*ch, up(b*ln2h, S) - n*cl


def at_point(x):
    # x is S times the positive tail argument, with x/S > n+1+200.
    a = x - (n+1)*S
    assert a > 200*S
    # Density by elementary telescope for the Stirling residual.
    dl = (x - n*S) - n*log_at(up(x, n))[1] + (cl+25*ln2l)//2 + S//(12*(n+1))
    dh = (x - n*S) - n*log_at(x//n)[0] + up(ch+25*ln2h, 2) + up(S, 12*n)
    fl, fh = exp_minus(dh)[0], exp_minus(dl)[1]
    # r_j = j*x/(x-n-1-j+r_{j+1}), j=1..200 (unscaled notation).
    # Start with r_201 in [0, infinity), then enclose r_200 explicitly.
    rl, rh = 0, up(200*x*S, a-200*S)
    for j in range(199, 0, -1):
        den = a-j*S
        rl, rh = j*x*S//(den+rh), up(j*x*S, den+rl)
    ml, mh = x*S//(a+rh), up(x*S, a+rl)
    ql, qh = fl*ml//S, up(fh*mh, S)
    assert 0 < ql < qh < S and qh-ql < 10**44
    return ql, qh, ml, mh


def tails(base, t):
    # Both Q and Q/f are decreasing. Evaluate endpoints independently.
    lo, hi = base
    ql, _, ml, _ = at_point(hi+t)
    _, qh, _, mh = at_point(lo+t)
    return ql, qh, ml, mh


charge = up(D*S, 4*2**(2*B))


def slope(base, t):
    _, _, ml, mh = tails(base, t)
    el, eh = exp_minus(t)
    return el*(S+ml)-S*S, eh*(S+mh)-S*S


def upper_box(base, t, u):
    assert t < u and slope(base, t)[0] > 0 and slope(base, u)[1] < 0
    ql, qh, _, _ = tails(base, t)
    el, eh = exp_minus(u)
    return (S-eh)*ql//S+charge-1, up((S-el)*qh, S)+charge


def lower_test(base, t):
    ql, qh, _, _ = tails(base, t)
    al, ah, _, _ = tails(base, 0)
    el, eh = exp_minus(t)
    return ql-up(eh*(ah+charge), S), qh-el*(al+charge-1)//S


def root_box(base):
    t, u = 705*S//100, 708*S//100
    for _ in range(34):
        mid = (t+u)//2
        sl, sh = slope(base, mid)
        if sl > 0:
            t = mid
        else:
            assert sh < 0
            u = mid
    return t, u


def limiting_bits(upper):
    # Bracket one success and one failure cutoff with rational candidates.
    low, high = (L-1)*S, L*S
    for _ in range(15):
        mid = (low+high)//2
        base = offset(mid)
        t, u = root_box(base)
        test = upper_box(base, t, u) if upper else lower_test(base, 707*S//100)
        if test[1] < goal:
            high = mid
        else:
            assert test[0] > goal
            low = mid
    return high if upper else low


def enhanced_lower(bits):
    # Credit the first 32 whole intervals above v=1 in the Gaussian dual.
    base = offset(bits)
    assert (L-1)*S <= bits <= L*S
    t = 707*S//100
    el, eh = exp_minus(t)
    lo, _ = lower_test(base, t)
    z = offset(L*S)
    assert offset((L-1)*S)[0] - 6*ln2h > n*S
    ql, _, _, mh = tails(z, 0)
    # f_n(z) = n/z * f_{n+1}(z) and f_n is decreasing on this band.
    dens = n*S*(ql*S//mh)//z[1]
    integral = sum(S//m for m in range(1,33)) - 5*ln2h - log_at(33*S//32)[1] - 2*eh
    assert integral > 55*S//100
    bonus = el*integral*dens//(S*S) - 32*charge
    assert bonus > 0
    return lo + bonus


def enhanced_upper(bits):
    # Gaussian coupling on ||Z|| <= (1+1/256)*sqrt(D).
    # Fail probability <= exp(-512) < S^(-1).
    assert D//(2*256**2) == 512 and 2**512 > S
    base = offset(bits)
    slack = up(257*D*S, 256*2**B)+up(D*S, 2*2**(2*B))
    z = (base[0]-slack, base[1]-slack)
    ql0, qh, _, _ = tails(z, 0)
    assert up(qh+charge, 2) < goal
    ql2, qh2, _, _ = tails((z[0]+ln2l,z[1]+ln2h), 0)
    bl, bh = 2*ql2-qh, 2*qh2-ql0
    assert 0 < bl <= bh
    def sign(t):
        ql, qh, ml, mh = tails(z, t)
        el, eh = exp_minus(t)
        return el*bl*ml - qh*S*S, eh*bh*mh - ql*S*S
    t, u = 7*S, 72*S//10
    for _ in range(25):
        mid = (t+u)//2
        sl, sh = sign(mid)
        if sl > 0:
            t = mid
        else:
            assert sh < 0
            u = mid
    assert t > ln2h and sign(t)[0] > 0 and sign(u)[1] < 0
    return tails(z,t)[1] - exp_minus(u)[0]*bl//S + 1


def refined_bits(upper):
    l, r = (L-1)*S, L*S
    for _ in range(22):
        mid = (l+r)//2
        if (enhanced_upper(mid) if upper else enhanced_lower(mid)) < goal:
            r = mid
        else:
            l = mid
    return r if upper else l


def support_budget():
    # The upper epsilon quantile of Gamma(n,1) lies between y0 and y1.
    # Work with Q_n = Q_{n+1} - f_{n+1}.
    def prob_density(y):
        ql, qh, ml, mh = at_point(y)
        fl, fh = ql*S//mh, up(qh*S, ml)
        return ql-fh, qh-fl, fl, fh
    a = offset(L*S)
    y0, y1 = a[0], a[1]+16*S
    for _ in range(48):
        y = (y0+y1)//2
        ql, qh, _, _ = prob_density(y)
        if ql > goal:
            y0 = y
        elif qh < goal:
            y1 = y
        else:
            # The interval straddles the goal. Keep the two proven signs.
            break
    assert prob_density(y0)[0] > goal > prob_density(y1)[1]
    # Compare exp(C+y) f_{n+1}(y) to exp(bits log 2) without large powers.
    def fails(bits):
        z = offset(bits)
        return prob_density(y0)[2] > exp_minus(y0-z[1])[1]
    def succeeds(bits):
        z = offset(bits)
        return prob_density(y1)[3] < exp_minus(y1-z[0]+up(2*D*S,2**(2*B)))[0]
    l, r = (L-21)*S, (L-20)*S
    assert fails(l) and succeeds(r)
    for _ in range(20):
        mid = (l+r)//2
        if fails(mid):
            l = mid
        else:
            assert succeeds(mid)
            r = mid
    print(f"Support only: failure through {render(l,8)}, success from {render(r,8,True)}")
    print(f"Arbitrary weights: smallest exponent for a power-of-two support budget {L-20}")


def allocations(n_units, cells):
    if cells == 1:
        yield (n_units,)
    else:
        for i in range(n_units+1):
            for tail in allocations(n_units-i, cells-1):
                yield (i,)+tail


def rounding_test():
    # Exhaust all 4-label laws in multiples of 1/11 and caps 1,2,4,8.
    count = 0
    for N in (1, 2, 4, 8):
        choices = list(allocations(N, 4))
        for law in allocations(11, 4):
            v = [N*x for x in law]     # 11 times the ideal counts
            f = [x % 11 for x in v]
            error = min(sum(max(0, v[i]-11*w[i]) for i in range(4)) for w in choices)
            assert error == sum(sorted(f, reverse=True)[sum(f)//11:])
            def test(j, r):
                if j == 0:
                    return sum(11*min(x, r)-r*min(x, 11) for x in v)
                if j == 1:
                    return sum(11*min(x, r)-r*x for x in f)
                return sum((11-r)*min(x, r) for x in v)
            for r in range(12):
                assert test(0, r) <= test(1, r) <= test(2, r)
            assert 11*error == max(test(1, r) for r in range(12))
            count += 1
    print("Exact four-label allocation and dual checks:", count)


def phase_test():
    # Enclose int_0^z exp(-x^2/2) dx, z = 1 or 2.
    def integral(z):
        a = b = 0
        den = 1
        for j in range(42):
            m = S*(-1)**j*z**(2*j+1)
            d = (2*j+1)*den
            a += m//d
            b += up(m,d)
            den *= 2*(j+1)
        return a, b+up(S*z**85, 85*den)
    # Exact comparisons to sqrt(2*pi) via squaring.
    for z, low, high in ((1,341,342),(2,477,478)):
        l, r = integral(z)
        assert 1000**2*l*l > 2*pi_hi*S*low**2
        assert 1000**2*r*r < 2*pi_lo*S*high**2
    print("Adverse control: width 2, clipping .2 and .6 reverse phase order.")


def main():
    report("pi", (pi_lo,pi_hi), 32)
    report("log(2)", (ln2l,ln2h), 32)
    low = lower_test(offset((L-1)*S), 707*S//100)
    base = offset(L*S)
    high = upper_box(base, 705*S//100, 708*S//100)
    report("L-1 Gaussian lower expression", low)
    report("L uniform upper expression", high)
    assert low[0] > 100040653*S//10**14 > goal
    assert high[1] < 99984540*S//10**14 < goal
    t, u = root_box(base)
    report("L optimizing t (upper envelope)", (t,u), 13)
    report("L tighter upper expression", upper_box(base, t, u))
    raw = tails(offset((L+12)*S), 0)
    report("L+12 information-tail bound Q + charge", (raw[0]+charge-1, raw[1]+charge))
    assert raw[1]+charge < goal-S//10**10
    assert L*10**8 < D*4204768760
    l, r = limiting_bits(False), limiting_bits(True)
    assert (L-1)*S < l < r < L*S and (r-l)*100 < S
    assert lower_test(offset(l), 707*S//100)[0] > goal
    assert upper_box(offset(r), *root_box(offset(r)))[1] < goal
    print(f"Failure for log2 N <= {render(l, 8)}")
    print(f"Success for log2 N >= {render(r, 8, True)}")
    l, r = refined_bits(False), refined_bits(True)
    assert (L-1)*S < l < r < L*S and (r-l)*800 < S
    assert enhanced_lower(l) > goal and enhanced_upper(r) < goal
    # Guard the decimal cutoffs printed in the accompanying proof too.
    assert enhanced_lower(((L-1)*10**8+68753862)*(S//10**8)) > goal
    assert enhanced_upper(((L-1)*10**8+68864847)*(S//10**8)) < goal
    print(f"Refined failure for log2 N <= {render(l, 8)}")
    print(f"Refined success for log2 N >= {render(r, 8, True)}")
    support_budget()
    rounding_test()
    phase_test()
    print(f"PASS: minimax fair-bit cap {L}.")


if __name__ == "__main__":
    main()
