# Common brief: census of existence sites (Dec 26 2026)

Goal: an inventory, not a verdict. For every theorem of the release, list every place where its proof takes a NON-CONSTRUCTED object as a hypothesis-like input. We have a frozen prediction that there is exactly one such input; your job is to try to break it, and to report exactly what you find either way. Do not round findings toward "one site".

## Sources (already cloned; read-only; do not build Lean)
- Release (Alpöge et al., Sutherland edition) @ d4095ec: ~/src/alpoge-anon-claude. 15 projects under projects/, 56 statement parts. Exact declaration-level dependency graphs, one per part: explorer/data/views/<Part>/graph.json.gz. Keys: name (decl names), files[i].path, file, l0/l1 (line range), kind, thm, deps (flat list, pairs [target, edgeType, ...] so targets = deps[i][0::2]), roots. Helper class G in /mnt/project-files/research/track36-shtuka-extraction/g.py (load, down-closure, up-closure, find by suffix). Structure fields are not nodes. Names are de-obfuscated but often machine-flavoured (e.g. dualNumber_3); read the source to know what a decl says. A graph is 100k+ nodes; load takes seconds.
- Sernau's rewriting (lsernau/abc-lean @ 6b1a33c): ~/src/abc-lean, 2,511 files under src/. One tree proving all theorems; readable, with docstrings. src/Theorems/*.lean are the top-level statements. Import-closure helper: ~/census/imp.py (import closure is an over-approximation of proof dependence; say which one you used).

## Definitions
- Existence site: a theorem whose statement is `Nonempty S` or `∃ x : S, …` for a structure S carrying axioms/fields, whose proof needs a soft device (Zorn, compactness/Tychonoff, ultrafilter/ultralimit/ultraproduct, Hahn–Banach, invariant mean/Markov–Kakutani, Baire, Banach limit), and whose witness the consumers use only through its fields.
- NOT an existence site: explicit constructions (even noncomputable), routine Mathlib choice (bases, algebraic closure, Haar measure, Frobenius elements, maximal ideals), ∃ of a number/prime/point found by counting or pigeonhole.
- Borderline cases: list them separately with one line on why they are borderline. Do not silently drop them.
- Known sites: release `ArithmeticProofFramework.nonempty_arithmeticGaussianGeometry_*` (Nonempty ArithmeticGaussianGeometry); Sernau `AdelicModel.nonempty K` (src/New/Model/Adelic/Main.lean:83), called at exactly two places by text search: src/New/WittVanishing/DigitHeight/Scales.lean:82 (`exists_heightScales`, field F) and src/New/Zeta/CastelnuovoSeveri.lean:122 (field L Galois ∋ √−1).

## Rules
- Cite file:line for every claim. Mark each claim as CHECKED (you read the code or ran a query) or INFERRED.
- Write scripts under ~/census/<your-name>/ and your memo plus script outputs under /mnt/project-files/research/existence-census/<your-name>/ (network mount: use trailing slashes on directory paths, never search the whole mount, re-read a file ~10 s after writing it).
- Do not edit anything outside your own folders. No Lean builds. No subagents.
- Your final message: under 500 words, findings first, with the path of your memo.
