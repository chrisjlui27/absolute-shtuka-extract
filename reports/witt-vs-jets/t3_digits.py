# T3: the same fact on actual numbers.  Functions of x in Z/p^2 vs x in F_p[t]/t^2, values in F_p.
# Translation by the lowest digit, applied p times: over Z it moves the next digit (carry); over F_p[t] it does nothing.
for p in [3, 5, 7]:
    top_Z = lambda x: (x // p) % p                    # digit 1 of x in Z/p^2
    ok_Z = all(top_Z((x + p*1) % p**2) == (top_Z(x) + 1) % p for x in range(p*p))
    # (T_1 - 1)^p f == (T_p - 1) f  mod p, for f = (digit 1)^k
    from math import comb
    def Dp(f, h, x, M): return sum((-1)**(p-i) * comb(p, i) * f((x + i*h) % M) for i in range(p+1)) % p
    ok_diff = all(Dp(lambda y: top_Z(y)**k, 1, x, p*p) == (top_Z((x+p) % (p*p))**k - top_Z(x)**k) % p for k in range(1, p) for x in range(p*p))
    # F_p[t]/t^2: elements (c0, c1) = c0 + c1 t; translate by 1 (constant) p times
    ok_F = all(((c0 + p) % p, c1) == (c0, c1) for c0 in range(p) for c1 in range(p))
    zero_F = all(sum((-1)**(p-i) * comb(p, i) * (c1**k) for i in range(p+1)) % p == 0 for k in range(1, p) for c1 in range(p))
    print(f"p={p}: Z/p^2: p steps of +1 raise digit 1 by one: {ok_Z}; (T_1-1)^p (digit1)^k == (T_p-1)(digit1)^k mod p: {ok_diff}")
    print(f"      F_p[t]/t^2: p steps of +1 change nothing: {ok_F}; (T_1-1)^p kills every function of the t-coefficient: {zero_F}")
