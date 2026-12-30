# Cold referee of statement v5 (30 Dec 2026)

An independent Claude session read `definition-statement-v5-gln.md` against `constantterm/gln` @ 9924a353b and
`lsernau/abc-lean` @ 6b1a33c, source only (no Lean build). Verdict: mostly matches source; one count error, three
wrong attributions, two §6 mismatches, several overstatements. 16 corrections, all applied in v5 before commit
(listed in v5 Appendix C). Verified as correct: the gln field quotations, `tail_le`, Sernau's 15 fields and integer
twist, the datum constants (e⁻⁷ at variance 4 vs e⁻⁵ at variance 12), the existence proof with dilation, the three
`nonempty` call sites, `norm_sq` for every model with no extra hypothesis, `isLaw_gaussian` (needs only
DimensionsMultiply), `dim_step`, `frame_distributive`, `IsGood`, `Extends`, `proposition_one`, `exists_restriction`,
`extends_comp`, `exists_models`, and that gln's abc and RH do not import the good-model modules.
