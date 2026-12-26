# Adjoint Selmer round: common brief (Dec 26 2026)

**Question (Lui):** how big is the adjoint Selmer group of the Frey curve E_{a,b,c}: y² = x(x−a)(x+b), a+b=c coprime? Background: `/mnt/project-files/research/l-functions-motives/memo.md` (read §0 items 3–6 and §6.3 first). There, abc ⇔ deg φ_E ≪ N^{2+ε}, checked identity log deg φ = 2h_F + log N + log L(Sym²E,1) − c₀ on 20 Frey curves, and through Mazur/Hida/Agashe–Ribet–Stein (ARS): |Sel(Ad ρ_{E,ℓ})| ≈ ℓ-part of the congruence number η_f, a multiple of deg φ with equal ℓ-parts when ℓ² ∤ N. So abc's content ≈ "size of the Frey representation's deformation tangent space ≤ N^{2+ε}". In function fields Szpiro's proof of the same inequality runs through the Kodaira–Spencer map of the Frey family.

**Context you can rely on.** Alpöge's release (reading edition `AndrewVSutherland/alpoge-anon-claude` on GitHub) proves full effective abc in Lean; it reads no L-function and no Selmer group. Our repo `chrisjlui27/absolute-shtuka-extract` (cloned at /home/user/absolute-shtuka-extract) has `l-functions-motives/` (PR 82) with Lean `src/AbsoluteShtuka/LFunctions/ModularDegree.lean` and `Converse.lean`. Project memory notes on Kummer torsors (rad = conductor, level lowering ℓ | v_p Δ) and the Ш bound (Goldfeld–Szpiro) exist; the Ш line is retired, do not revive it.

**Marks** in memos: [L] compiled Lean, [S] read in release source, [N] checked numerically here, [K] known in the literature (cite), [R] our reading. Every claim gets a mark. Say plainly what you did not check.

**Environment.** No PARI binary; `pip install cypari2` works (PyPI allowed). Network allowlist includes arxiv.org, github.com, raw.githubusercontent.com, www.numdam.org (sometimes blocked), math.mit.edu, www.math.brown.edu; most other hosts are refused. Few CPU cores: keep scripts under a few minutes each.

**Files.** Write your memo and scripts in your own subfolder `/mnt/project-files/research/adjoint-selmer/<pass-name>/` (memo named `<pass-name>-memo.md`, scripts + `*-out.txt` outputs). `/mnt/project-files` is a network mount: always use a trailing slash on its path, never search the whole folder, re-read a file about ten seconds after writing it. Keep scratch work in /tmp. Do not edit other passes' folders, do not commit or push to git, do not touch project memory.

**Memo shape** (≤ ~12 KB): §0 answer in one screen (verdict first), then the work, then "not checked", then sources with links. Your final message back: a ≤ 300-word summary with the verdict, the 3–5 key facts with marks, and the memo path.
