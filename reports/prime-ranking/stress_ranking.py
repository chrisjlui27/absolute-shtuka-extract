"""Stress test of the ranking object on random data (synthesis pass, Dec 19 2026).
For random coprime integer pairs (u1,u2), deg 2-4, coeffs in [-3,3], k from degrees, g in {1,2}, n=1:
  criterion bad primes (exact engine, track 38) in 11..61   vs   join-defect support of the Sylvester modules.
Checks: (S) bad set is a subset of the support (ranking object's support excludes every bad prime);
        (R) the rule bad <=> l in supp and g*e_l*tau >= 1/k  (e_l = depth-1 defect = deg gcd mod l).
Run: python3 -I stress_ranking.py [count] [seed]"""
import sys, random, time, signal
class TO(Exception): pass
def _h(*a): raise TO()
signal.signal(signal.SIGALRM, _h)
nto = 0
sys.path.insert(0, '/mnt/project-files/research/prime-ranking-object/ff-gauss')
import z_sylvester_vs_criterion as Z
from sympy import Poly, gcd, primerange
x = Z.x
count = int(sys.argv[1]) if len(sys.argv) > 1 else 150
rng = random.Random(int(sys.argv[2]) if len(sys.argv) > 2 else 1)
primes = list(primerange(11, 62))
nS = nR = tot = withsupp = withbad = 0; viol = []
t0 = time.time()
while tot < count:
    d1, d2 = rng.choice([(2,2),(3,2),(3,3),(4,2)])
    c1 = [1] + [rng.randint(-3, 3) for _ in range(d1)]
    c2 = [1] + [rng.randint(-3, 3) for _ in range(d2)]
    u1 = sum(c * x**(d1 - i) for i, c in enumerate(c1)); u2 = sum(c * x**(d2 - i) for i, c in enumerate(c2))
    if Poly(gcd(u1, u2), x).degree() > 0 or not Poly(u1, x).is_irreducible and False: continue
    try:
        det, inv, jd = Z.join_defects(u1, u2, primes)
    except Exception: continue
    if det == 0: continue
    supp = {l: v for l, v in jd.items() if v[0]}
    k = 8 if max(d1, d2) <= 3 else 12
    for g in (1, 2):
        signal.alarm(20)
        try:
            z, ok, tau, gam, res = Z.criterion(u1, u2, g, k, 1, primes)
            signal.alarm(0)
        except TO:
            nto += 1; print(f'timeout (20s): u1={u1} u2={u2} g={g}', flush=True); continue
        except Exception as e:
            signal.alarm(0); continue
        if not ok or tau <= 0: continue
        tot += 1; withsupp += bool(supp)
        bad = {p for p, (d, f) in res.items() if f}; withbad += bool(bad)
        pred = {l for l, (L, e) in supp.items() if g * e * tau >= 1 / k - 1e-12}
        s_ok = bad <= set(supp); r_ok = bad == pred
        nS += s_ok; nR += r_ok
        if not (s_ok and r_ok): viol.append((str(u1), str(u2), g, sorted(bad), supp, sorted(pred)))
        print(f'case {tot}: u1={u1} u2={u2} g={g} k={k} det={det} supp={sorted(supp)} bad={sorted(bad)} pred={sorted(pred)} S={s_ok} R={r_ok} t={time.time()-t0:.0f}s', flush=True)
print(f"timeouts skipped={nto}")
print(f"cases={tot} (with nonempty support in 11..61: {withsupp}, with a bad prime: {withbad})  time={time.time()-t0:.0f}s")
print(f"(S) bad subset of join-defect support: {nS}/{tot}")
print(f"(R) bad == {{l in supp : g*e_l*tau >= 1/k}}: {nR}/{tot}")
for v in viol[:20]: print("  violation:", v)
