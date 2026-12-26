# own-abc: our own abc proof, level 2

abc compiled along the project's 11-step readable chain, every step marked **ours** or **imported**.
Start with [`LEDGER.md`](LEDGER.md). Top theorems: `OwnAbc.abc_of_datum`, `OwnAbc.abc` in `OwnAbc/Abc.lean`
(axioms `propext, Classical.choice, Quot.sound`). Build: `lake build OwnAbc.Check` from the repo root
(on this container the check needed `sysctl vm.max_map_count=262144`; the audit takes ~25 min).
