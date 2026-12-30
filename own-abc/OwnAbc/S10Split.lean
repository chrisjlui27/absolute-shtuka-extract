import Mathlib

/-!
# Step 10, CN: the diagonal splits into odd-graded rank-one pieces

Status: **ours** (Mathlib only). `step10-cn-math.md`, §3.1 (a).

The polynomials `H r b` (`H r 0 = 0`, `H 0 (b+1) = [b = 0] − X² H 0 b`,
`H (r+1) (b+1) = H r (b+1) + H r b − X² H (r+1) b`) have generating function
`Σ_b H r b t^b = t(1+t)^r / (1+X²t)^(r+1)`. Summing the geometric series in `r`, with
`(1+X²s)(1+X²t) − X²(1+s)(1+t) = (1−X²)(1−X²st)`, gives
`Σ_r (1−X²) X^(2r+1) H r (a+1) H r (b+1) = δ_ab X^(2a+1)`. The `r`-th term is divisible by `X^(2r+1)`.

In Lean we telescope instead of using power series. `U N a b` is the partial sum over `r < N`, and
`E N a b = (H N (a+1) + X² H N a)(H N (b+1) + X² H N b)` is the coefficient form of the tail `q^N`. `shift` is the
coefficient form of `q · (1+X²s)(1+X²t) = X²(1+s)(1+t)`. `diag_split` follows by induction on `a`. It holds modulo
`X^(2N+1)`, which is stronger than the release's `X^N` (`valuationSubringInProof.powDvdRange_2`).
-/

namespace OwnAbc.Step10

open Polynomial Finset

variable {K : Type} [CommRing K]

/-- The change-of-basis polynomials. -/
noncomputable def H : ℕ → ℕ → K[X]
  | _, 0 => 0
  | 0, b + 1 => (if b = 0 then 1 else 0) - X ^ 2 * H 0 b
  | r + 1, b + 1 => H r (b + 1) + H r b - X ^ 2 * H (r + 1) b

theorem H_zero (r : ℕ) : H (K := K) r 0 = 0 := by cases r <;> rw [H]

theorem H_base (b : ℕ) : H (K := K) 0 (b + 1) + (X : K[X]) ^ 2 * H 0 b = if b = 0 then 1 else 0 := by
  rw [H]
  ring

theorem H_step (r b : ℕ) :
    H (K := K) (r + 1) (b + 1) + (X : K[X]) ^ 2 * H (r + 1) b = H r (b + 1) + H r b := by
  rw [H]
  ring

/-- Partial sums of the kernel. -/
noncomputable def U (N a b : ℕ) : K[X] :=
  ∑ r ∈ range N, (1 - X ^ 2) * X ^ (2 * r + 1) * H r a * H r b

/-- The tail factor. -/
noncomputable def E (N a b : ℕ) : K[X] :=
  (H N (a + 1) + X ^ 2 * H N a) * (H N (b + 1) + X ^ 2 * H N b)

theorem U_zero_left (N b : ℕ) : U (K := K) N 0 b = 0 := by
  simp [U, H_zero]

theorem U_zero_right (N a : ℕ) : U (K := K) N a 0 = 0 := by
  simp [U, H_zero]

theorem shift (N a b : ℕ) : U (K := K) N (a + 1) (b + 1) =
    X ^ 2 * U N a b + X * (if a = 0 then 1 else 0) * (if b = 0 then 1 else 0) - X ^ (2 * N + 1) * E N a b := by
  induction N with
  | zero =>
    have e : E (K := K) 0 a b = (if a = 0 then 1 else 0) * (if b = 0 then 1 else 0) := by
      simp only [E, H_base]
    simp only [U, range_zero, sum_empty, e]
    ring
  | succ N ih =>
    have e : E (K := K) (N + 1) a b = (H N (a + 1) + H N a) * (H N (b + 1) + H N b) := by
      simp only [E, H_step]
    have hU : ∀ a b, U (K := K) (N + 1) a b = U N a b + (1 - X ^ 2) * X ^ (2 * N + 1) * H N a * H N b :=
      fun a b => sum_range_succ _ _
    rw [hU, hU, ih, e]
    simp only [E]
    ring

/-- **The diagonal splits** (`step10-cn-math.md` §3.1 (a)):
`δ_ab X^(2a+1) ≡ Σ_{r<N} (1−X²) X^(2r+1) H r (a+1) H r (b+1)  (mod X^(2N+1))`. -/
theorem diag_split (N a b : ℕ) :
    X ^ (2 * N + 1) ∣ (if a = b then (X : K[X]) ^ (2 * a + 1) else 0) - U N (a + 1) (b + 1) := by
  induction a generalizing b with
  | zero =>
    rw [shift, U_zero_left]
    refine ⟨E N 0 b, ?_⟩
    rcases b with _ | b <;> simp
  | succ a ih =>
    rw [shift]
    rcases b with _ | b
    · rw [U_zero_right]
      exact ⟨E N (a + 1) 0, by simp⟩
    · obtain ⟨c, hc⟩ := ih b
      refine ⟨X ^ 2 * c + E N (a + 1) (b + 1), ?_⟩
      have h1 : (if a + 1 = b + 1 then (X : K[X]) ^ (2 * (a + 1) + 1) else 0) =
          X ^ 2 * (if a = b then X ^ (2 * a + 1) else 0) := by
        by_cases q : a = b <;> simp [q, pow_add, pow_mul]; ring
      rw [h1]
      simp only [Nat.add_one_ne_zero, ite_false, mul_zero, add_zero]
      linear_combination X ^ 2 * hc

/-- The release's form: modulo `X^N`, summed over `range N`. -/
theorem diag_split_weak (N a b : ℕ) :
    X ^ N ∣ (if a = b then (X : K[X]) ^ (2 * a + 1) else 0) -
      ∑ r ∈ range N, (1 - X ^ 2) * H r (a + 1) * X ^ (2 * r + 1) * H r (b + 1) := by
  have h := diag_split (K := K) N a b
  have e : U (K := K) N (a + 1) (b + 1) =
      ∑ r ∈ range N, (1 - X ^ 2) * H r (a + 1) * X ^ (2 * r + 1) * H r (b + 1) :=
    sum_congr rfl fun r _ => by ring
  rw [← e]
  exact (pow_dvd_pow X (by omega)).trans h

end OwnAbc.Step10
