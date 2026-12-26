# Checks for the top-face memo: Gaussian ceiling G(Q), monotonicity, Chernoff => V <= log q,
# scale mixtures, Rademacher, and the prime-weight reduction.
import numpy as np
from scipy import stats, integrate, optimize
Z = stats.norm
def h(x): return np.minimum(5.0, np.maximum(0.0, -1.0 - x))
def G(R):
    if R <= 0: return 0.0
    s = np.sqrt(R)
    return integrate.quad(lambda z: h(s*z)*Z.pdf(z), -12.0, 12.0, points=[-6/s,-1/s], limit=400)[0]
print("G(12) =", G(12.0))
# closed form check: dG/dsigma = phi(1/s) - phi(6/s) > 0
for R in [0.5,2,6,12,20,50]:
    s=np.sqrt(R); print(f"R={R:5}: G={G(R):.6f}  dG/ds={Z.pdf(1/s)-Z.pdf(6/s):.6f}")
# Rademacher with variance 12 (excluded by rotations): value
s=np.sqrt(12); print("Rademacher var 12:", 0.5*h(s)+0.5*h(-s))
# Chernoff check for scale mixture with V > log q on a set of mass p: find s, beta violating
def log_put(sd, a):
    # log E (N(0,sd^2) - a)_+ for a>0, stable: sd*phi(t)*(1 - t*erfcx(t/sqrt2)*sqrt(pi/2)), t=a/sd
    from scipy.special import erfcx
    t=a/sd
    mills = erfcx(t/np.sqrt(2))*np.sqrt(np.pi/2)   # Phibar(t)/phi(t)
    return np.log(sd) + Z.logpdf(t) + np.log1p(-t*mills)
def chernoff_gap(V, Qv, p, s):
    # mass p of the mixture at conditional variance V; beta = -s^2 V; compare logs
    beta = -s*s*V; sd = s*np.sqrt(V)
    return np.log(p)+log_put(sd, -beta), beta + s*s*Qv/2
for V in [1.05, 1.2, 1.5]:
    for s in [2,4,8,12,20,40]:
        l,r = chernoff_gap(V*np.log(2), np.log(2), 0.01, s)
        print(f"V={V}log2 p=0.01 s={s}: logLHS={l:.2f} logRHS={r:.2f} violated={l>r}")
# scale mixtures: (1-t) delta_0 + t N(0,12)  -> c = t*G(12) (radial); W uniform on [0,1]:
print("radial t=0.5:", 0.5*G(12))
print("W~U[0,1]:", integrate.quad(lambda w: G(12*w), 0, 1)[0])
# prime weights w_p after best dilation: c = G(12 * min w / max w)
for ws in [(1,1),(1,0.8),(1,0.5),(1,0.1)]:
    print("weights",ws,"c =",G(12*min(ws)/max(ws)))
