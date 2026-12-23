# tensor-networks

Standalone Lean package (Mathlib only, Lean 4.34.1, Mathlib `d13f23b`), from the Dec 22–23 2026 thread
"Build the curved point from tensor networks". Memo: `research/tensor-network-holography/` in the project files.

* `TensorNetworks/CrossingMean.lean`: **averaging flattening ranks across the square's two crossing cuts
  (the Crofton mean) is not B-good** in the sense of Vrana–Zuiddam (arXiv 2611.34664). The side-pairings
  `Φ_AB⊗Φ_CD`, `Φ_AD⊗Φ_BC` and their superposition are fixed by `M^{⊗4}` for every orthogonal `M`
  (so they are jointly irreducible), and the Crofton mean of the superposition exceeds the sum of the
  other two (`croftonMean_not_good`; square weights at `d = 6`: `crofton_square_not_good`). Hence no
  spectral point agrees with the Crofton mean on jointly irreducible tensors.
* `TensorNetworks/TreeClosure.lean`: the four-point (tree) condition is closed under pointwise limits,
  scales `δ` linearly, and survives adding a star metric; the Euclidean square violates it. So limits,
  rescalings of hyperbolic bulks and Vrana–Zuiddam star interpolations of tree-like points stay tree-like.

Build: `lake build`. Axioms: `check-output.txt` (`lake env lean Check.lean`).
