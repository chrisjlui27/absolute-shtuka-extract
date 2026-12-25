"""Outcome permutations of ZMod 8 used in MuxIdentities.lean (pairing_eq_of_perm).
iso(k, k', l, l') returns sigma with ker(k o sigma) = ker(l), ker(k' o sigma) = ker(l')."""
exec(open('perms_base.py').read())
def J(*fs): return [tuple(f[e] for f in fs) for e in O]
f0=(0,0,0,0,1,1,1,1); f1=(0,0,1,1,1,0,1,0); f2=(0,1,1,0,0,1,1,0)
print("(Z', e2) ~ (sel, mux):", iso(topp,bit2,sel,mux))
print("(Z', e1 xor e2) ~ (sel, mux):", iso(topp,xr,sel,mux))
print("(Z', (f0,f1)) ~ (Z', Z):", iso(topp,J(f0,f1),topp,top))
print("(Z', (f1,f2)) ~ (sel, (c0,mux)):", iso(topp,J(f1,f2),sel,c0mux))
print("(Z', (f0,f2)) ~ (sel, (c0,mux)):", iso(topp,J(f0,f2),sel,c0mux))
