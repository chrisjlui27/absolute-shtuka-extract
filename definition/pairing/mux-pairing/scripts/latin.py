import sys
sys.setrecursionlimit(10000)
def search(N, PZ, PZp, limit=1):
    # PZ[i]=block of i under Z ; rows L_E: D->m(E,D) must preserve partition Z ; columns R_D: E->m(E,D) preserve Z'
    # T[E][D]
    T=[[None]*N for _ in range(N)]
    rowused=[set() for _ in range(N)]; colused=[set() for _ in range(N)]
    # row E: map on Z-blocks: rowmap[E][blockZ(D)] = blockZ(m(E,D)) injective ; col D: colmap[D][blockZp(E)] = blockZp(m)
    rowmap=[dict() for _ in range(N)]; rowimg=[set() for _ in range(N)]
    colmap=[dict() for _ in range(N)]; colimg=[set() for _ in range(N)]
    cells=[(E,D) for E in range(N) for D in range(N)]
    sols=[]
    def cands(E,D):
        out=[]
        for v in range(N):
            if v in rowused[E] or v in colused[D]: continue
            b=PZ[D]; bv=PZ[v]
            if b in rowmap[E]:
                if rowmap[E][b]!=bv: continue
            elif bv in rowimg[E]: continue
            c=PZp[E]; cv=PZp[v]
            if c in colmap[D]:
                if colmap[D][c]!=cv: continue
            elif cv in colimg[D]: continue
            out.append(v)
        return out
    def rec():
        best=None
        for (E,D) in cells:
            if T[E][D] is None:
                cs=cands(E,D)
                if not cs: return False
                if best is None or len(cs)<len(best[1]): best=((E,D),cs)
                if len(cs)==1: break
        if best is None:
            sols.append([r[:] for r in T]); return len(sols)>=limit
        (E,D),cs=best
        for v in cs:
            T[E][D]=v; rowused[E].add(v); colused[D].add(v)
            nr= PZ[D] not in rowmap[E]; nc= PZp[E] not in colmap[D]
            if nr: rowmap[E][PZ[D]]=PZ[v]; rowimg[E].add(PZ[v])
            if nc: colmap[D][PZp[E]]=PZp[v]; colimg[D].add(PZp[v])
            if rec(): return True
            T[E][D]=None; rowused[E].discard(v); colused[D].discard(v)
            if nr: del rowmap[E][PZ[D]]; rowimg[E].discard(PZ[v])
            if nc: del colmap[D][PZp[E]]; colimg[D].discard(PZp[v])
        return False
    rec(); return sols
if __name__=="__main__":
    N=8
    PZ=[i//2 for i in range(N)]
    PZp=[((i+1)%N)//2 for i in range(N)]
    s=search(N,PZ,PZp)
    print("8-cycle:", "FOUND" if s else "none")
    for r in (s[0] if s else []): print(r)
    N=6
    s=search(6,[i//2 for i in range(6)],[((i+1)%6)//2 for i in range(6)])
    print("6-cycle:", "FOUND" if s else "none")
    for r in (s[0] if s else []): print(r)
