# Control for h2b: replace the true carry e2 (all pairs) by adjacent pairs only; the solver should then fail often.
import random, itertools
src=open('h2.py').read().replace("for k,l in itertools.combinations(idx,2): e2^=basis[k]&basis[l]","for k,l in zip(idx,idx[1:]): e2^=basis[k]&basis[l]")
ns={}; exec(compile(src.replace('if __name__=="__main__":','if False:'),'h2c','exec'),ns)
exec(open('h2b_gen.py').read(),ns)
random.seed(3); f=0;T=300
for t in range(T):
    n,m=random.choice([(4,4),(5,5),(6,6)])
    g=ns['gen_struct'](n,m)
    ok,d,no=ns['test'](n,m,g)
    f+= (not ok)
print("control (wrong carry) fails",f,"/",T)
