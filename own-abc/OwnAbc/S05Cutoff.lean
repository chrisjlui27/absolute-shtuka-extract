import OwnAbc.S05Parameters

/-!
# Step 5h. The geometry's cutoffs sit below `tower 2 (12j + 65)`

Status: **ours** (Mathlib only). Human proof §9, "constants and the order of quantifiers".

The cutoff at level `j` is `B_j = F(3r + 5, 2, m + 1, k) + 2`, where `F` is the criterion budget that the geometry
supplies (a fixed composite of explicit functions, copied below from the release's definitions; `Bridge` checks the
copy by `rfl`). Everything here is bookkeeping: we track `log₂` of each layer of the composite.

Write `h = 4j − ⌊j/11⌋ − 2`, `m = 2^h`, `n = m + 1`, and `Q = j (j + 51) (h + 4) n²`.

* `k ≤ 2^(8n(h+4))`: the eliminant degree `κ` has `log₂ κ ≈ 2m (4h + 14)` because of `(2m)!` and `(N+1)^(2m)`.
* Each layer then multiplies the exponent by a fixed polynomial: the Witt-size layer gives `≈ 2^28 j (h+4) n²`,
  the `logSqrtLog` layer `≈ 2^25 Q`, the geometry's polynomial `L(n, x) = ((100x³)^200 3^(100n²))^(530 M(n))`
  multiplies by `≈ 2^25 n`. In total `log₂ B_j ≤ 2^55 · n · Q`.
* `n³ ≤ 2^(3h+1)` and `3h = 12j − 3⌊j/11⌋ − 6`, so it remains to show `j (j+51)(h+4) ≤ 2^(15 + 3⌊j/11⌋)`.
  This is where `⌊j/11⌋` is needed: the factor `8^⌊j/11⌋` pays for the cubic `j (j+51)(4j+2)`. The worst
  case is `j = 10`, where `25 620 ≤ 32 768`.
-/

namespace OwnAbc.Cutoff
open Params

/-! ## The release's composite, copied -/

def sqrtLog (b : ℕ) : ℕ := 2 * Nat.sqrt (Nat.log 2 (6 * b) + 1) + 3
def logSqrtLog (c n E : ℕ) : ℕ := 4 * 2 ^ (c * (Nat.log 2 n + 2) * n ^ 2 * sqrtLog (c * n) ^ 2) *
  (128 * n ^ 3 * sqrtLog (c * n) ^ 2 * (c * n) ^ 4 * E ^ 4) ^ (c * n)
def comparison (L : ℕ → ℕ → ℕ) (c n E k : ℕ) : ℕ := L n ((k + 1) * logSqrtLog c n E ^ 2)
def arith27 (s k : ℕ) : ℕ := (2 * k + 2) ^ (4 * s + 12)
def size2 (a s n k : ℕ) : ℕ := (2 * k + 2) ^ ((4 * s + 14) * ((2 * s + 3) * a * n) + 10 * (s + 2))
def size3 (F : ℕ → ℕ → ℕ → ℕ → ℕ) (a s n k : ℕ) : ℕ :=
  (F ((2 * s + 3) * a) n (arith27 s k) (size2 a s n k) + 1) * size2 a s n k
def size16 (F : ℕ → ℕ → ℕ → ℕ → ℕ) (a s n k : ℕ) : ℕ :=
  (10 ^ 4 * k ^ 8 * (F ((4 * s + 2) * a) s n (1000 * k ^ 8) + 1)) ^ 2
/-- The criterion budget built from a polynomial bound `L` (release: `towerConstantsSize`). -/
def budget (L : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ := size16 (size3 (comparison L))
def maxM (M n : ℕ) : ℕ := max (max n 10) M
def M5 (n : ℕ) : ℕ := 84 * n + 94 + maxM 2000 n
/-- The geometry's polynomial bound (release: `arithmeticInProof_7`). -/
def geomL (n m : ℕ) : ℕ := ((100 * m ^ 3) ^ 200 * 3 ^ (100 * n ^ 2)) ^ (M5 n * 530)
/-- The eliminant degree (release: `factorialInProof_5`). -/
def fact5 (r m N : ℕ) : ℕ := (r * (m + 1) + 2) * N * (r * m).factorial * (N + 1) ^ (r * m)
/-- The cutoff `B_j` (release: `logRadicalCutoff`). -/
def cutoff (B : ℕ → ℕ → ℕ → ℕ → ℕ) (j : ℕ) : ℕ :=
  B (3 * injOnDistinct j + 5) 2 (depth j + 1) (Params.size fact5 j) + 2

/-! ## Exponent bookkeeping -/

theorem le_two_pow_mul {a b e f : ℕ} (ha : a ≤ 2 ^ e) (hb : b ≤ 2 ^ f) : a * b ≤ 2 ^ (e + f) := by
  rw [pow_add]; exact Nat.mul_le_mul ha hb

theorem le_two_pow_pow {a e : ℕ} (k : ℕ) (ha : a ≤ 2 ^ e) : a ^ k ≤ 2 ^ (e * k) := by
  rw [pow_mul]; exact Nat.pow_le_pow_left ha k

theorem two_pow_mono {e f : ℕ} (h : e ≤ f) : 2 ^ e ≤ 2 ^ f := Nat.pow_le_pow_right (by norm_num) h

theorem add_four_le_two_pow {D : ℕ} (h : 3 ≤ D) : D + 4 ≤ 2 ^ D := by
  induction D with
  | zero => omega
  | succ d ih =>
    rcases Nat.lt_or_ge d 3 with hd | hd
    · interval_cases d <;> simp_all
    · have := ih hd; rw [pow_succ]; omega

theorem self_le_two_pow (j : ℕ) : j ≤ 2 ^ j := (Nat.lt_two_pow_self).le


/-! ## The degree budget `k` -/

theorem fact5_le (m D N : ℕ) (hD1 : 1 ≤ D) (hm' : m = 2 ^ D) (hN1 : N + 1 ≤ 2 ^ (3 * D + 13)) :
    fact5 2 m N ≤ 2 ^ (4 * D + 15 + 2 * m * (4 * D + 14)) := by
  unfold fact5
  have a1 : 2 * (m + 1) + 2 ≤ 2 ^ (D + 2) := by
    have : 2 ≤ 2 ^ D := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ D := by
          exact two_pow_mono hD1
    rw [pow_succ, pow_succ, ← hm']; omega
  have a2 : N ≤ 2 ^ (3 * D + 13) := by omega
  have a3 : (2 * m).factorial ≤ 2 ^ ((D + 1) * (2 * m)) := by
    have e : 2 * m = 2 ^ (D + 1) := by rw [pow_succ, hm']; ring
    calc (2 * m).factorial ≤ (2 * m) ^ (2 * m) := Nat.factorial_le_pow _
      _ = (2 ^ (D + 1)) ^ (2 * m) := by rw [← e]
      _ = 2 ^ ((D + 1) * (2 * m)) := (pow_mul _ _ _).symm
  have a4 : (N + 1) ^ (2 * m) ≤ 2 ^ ((3 * D + 13) * (2 * m)) := le_two_pow_pow _ hN1
  have := le_two_pow_mul (le_two_pow_mul (le_two_pow_mul a1 a2) a3) a4
  refine this.trans (le_of_eq ?_)
  congr 1; ring


theorem size_bounds (j : ℕ) (hj : 2 ≤ j) :
    (600 * j) ^ 3 * (depth j + 1) ^ 2 ≤ Params.size fact5 j ∧
    Params.size fact5 j ≤ 2 ^ (8 * (depth j + 1) * (depthSize j + 4)) := by
  have hD6 : 6 ≤ depthSize j := by simp only [depthSize]; omega
  set D := depthSize j with hD
  set m := depth j with hm
  have hm' : m = 2 ^ D := rfl
  have hm64 : 64 ≤ m := by rw [hm']; calc 64 = 2 ^ 6 := by norm_num
                                       _ ≤ 2 ^ D := two_pow_mono hD6
  set N := sizeDepth j with hN
  have hNe : N = (m + 1) ^ 2 * (1600 * D + 7080) := by
    simp only [hN, sizeDepth, depthSizeSize, mvPolynomialIdentity]; rw [← hm, ← hD]; ring
  have hn1 : m + 1 ≤ 2 ^ (D + 1) := by rw [pow_succ, ← hm']; omega
  have hN1 : N + 1 ≤ 2 ^ (3 * D + 13) := by
    have h1 : (m + 1) ^ 2 ≤ 2 ^ (2 * D + 2) := by
      have := Nat.pow_le_pow_left hn1 2; rwa [← pow_mul, show (D + 1) * 2 = 2 * D + 2 by ring] at this
    have h2 : 1600 * D + 7081 ≤ 2 ^ 11 * 2 ^ D := by have := add_four_le_two_pow (D := D) (by omega); omega
    have h3 : 1 ≤ (m + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
    calc N + 1 ≤ (m + 1) ^ 2 * (1600 * D + 7081) := by rw [hNe]; nlinarith
      _ ≤ 2 ^ (2 * D + 2) * (2 ^ 11 * 2 ^ D) := Nat.mul_le_mul h1 h2
      _ = 2 ^ (3 * D + 13) := by rw [← pow_add, ← pow_add]; ring_nf
  have hNn : (m + 1) ^ 2 ≤ N := by rw [hNe]; nlinarith
  have hκ := fact5_le m D N (by omega) hm' hN1
  have hr : (600 * j + 2) ^ 3 ≤ 2 ^ (3 * (j + 10)) := by
    have h0 : 600 * j + 2 ≤ 2 ^ (j + 10) := by
      have := self_le_two_pow j
      rw [pow_add]; omega
    have h := le_two_pow_pow 3 h0
    rw [mul_comm (j + 10) 3] at h; exact h
  have hk : Params.size fact5 j = (600 * j + 2) ^ 3 * (N + 1) + 4 * fact5 2 m N + 2 := rfl
  rw [hk]
  refine ⟨?_, ?_⟩
  · calc (600 * j) ^ 3 * (m + 1) ^ 2 ≤ (600 * j + 2) ^ 3 * (N + 1) := by
          gcongr; omega; omega
      _ ≤ _ := by omega
  · have hjD : j ≤ D := by simp only [hD, depthSize]; omega
    have hDm : D + 4 ≤ m := by rw [hm']; exact add_four_le_two_pow (by omega)
    set X := m * D with hX
    have ht : 8 * (m + 1) * (D + 4) = 8 * X + 32 * m + 8 * D + 32 := by rw [hX]; ring
    have he : 4 * D + 15 + 2 * m * (4 * D + 14) = 8 * X + 28 * m + 4 * D + 15 := by rw [hX]; ring
    rw [ht]; rw [he] at hκ
    set u := 8 * X + 32 * m + 8 * D + 30 with hu
    have ht2 : 8 * X + 32 * m + 8 * D + 32 = u + 2 := by omega
    rw [ht2, pow_add]
    have b1 : (600 * j + 2) ^ 3 * (N + 1) ≤ 2 ^ u :=
      (le_two_pow_mul hr hN1).trans (two_pow_mono (by omega))
    have b2 : 4 * fact5 2 m N ≤ 2 * 2 ^ u := by
      have e2 : 2 * 2 ^ u = 2 ^ 2 * 2 ^ (u - 1) := by
        rw [← pow_add, show 2 + (u - 1) = u + 1 by omega, pow_succ]; ring
      rw [e2]; exact Nat.mul_le_mul (by norm_num) (hκ.trans (two_pow_mono (by omega)))
    have b3 : 2 ≤ 2 ^ u := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ _ := two_pow_mono (by omega)
    omega


/-! ## Layer by layer -/

theorem M5_le (n : ℕ) (hn : 48 ≤ n) : M5 n ≤ 128 * n := by
  simp only [M5, maxM]
  have : max (max n 10) 2000 ≤ n + 2000 := max_le (max_le (by omega) (by omega)) (by omega)
  omega

/-- The geometry's polynomial, in exponents. -/
theorem geomL_le (n x e : ℕ) (hn : 48 ≤ n) (hx : x ≤ 2 ^ e) :
    geomL n x ≤ 2 ^ ((1400 + 600 * e + 200 * n ^ 2) * (128 * n * 530)) := by
  unfold geomL
  have h1 : 100 * x ^ 3 ≤ 2 ^ (7 + e * 3) := le_two_pow_mul (by norm_num) (le_two_pow_pow 3 hx)
  have h2 : 3 ^ (100 * n ^ 2) ≤ 2 ^ (2 * (100 * n ^ 2)) := le_two_pow_pow _ (by norm_num)
  have h3 := le_two_pow_mul (le_two_pow_pow 200 h1) h2
  have h4 := le_two_pow_pow (M5 n * 530) h3
  refine h4.trans (two_pow_mono ?_)
  have hM := M5_le n hn
  have e1 : (7 + e * 3) * 200 + 2 * (100 * n ^ 2) = 1400 + 600 * e + 200 * n ^ 2 := by ring
  rw [e1]; exact Nat.mul_le_mul_left _ (by omega)

theorem sqrtLog_sq_le (j D n c : ℕ) (hj : 2 ≤ j) (hDj : D + 2 ≤ 4 * j) (hn : n ≤ 2 ^ (D + 1))
    (hc : c ≤ 2 ^ 17 * j) (hc1 : 1 ≤ c) (hn1 : 1 ≤ n) : sqrtLog (c * n) ^ 2 ≤ 129 * j := by
  unfold sqrtLog
  have hlt : 6 * (c * n) < 2 ^ (21 + D + j) := by
    have hjj := self_le_two_pow j
    have : 8 * (c * n) ≤ 2 ^ (21 + D + j) := by
      calc 8 * (c * n) ≤ 8 * (2 ^ 17 * 2 ^ j * 2 ^ (D + 1)) := by gcongr; omega
        _ = 2 ^ (21 + D + j) := by rw [← pow_add, ← pow_add]; ring_nf
    have : 0 < c * n := Nat.mul_pos hc1 hn1
    omega
  have ht : Nat.log 2 (6 * (c * n)) < 21 + D + j :=
    Nat.log_lt_of_lt_pow (by positivity) hlt
  set s := Nat.sqrt (Nat.log 2 (6 * (c * n)) + 1)
  have hs : s * s ≤ Nat.log 2 (6 * (c * n)) + 1 := Nat.sqrt_le _
  nlinarith [sq_nonneg ((2 : ℤ) * s - 3)]

theorem inner_le (j n c k : ℕ) (hj : 2 ≤ j) (hn1 : 1 ≤ n) (hc : c ≤ 2 ^ 17 * j) (S : ℕ) (hS : S ≤ 129 * j)
    (hk' : (600 * j) ^ 3 * n ^ 2 ≤ k) : 128 * n ^ 3 * S * (c * n) ^ 4 ≤ 1000 * k ^ 8 := by
  calc 128 * n ^ 3 * S * (c * n) ^ 4 ≤ 128 * n ^ 3 * (129 * j) * (2 ^ 17 * j * n) ^ 4 := by gcongr
    _ = (128 * 129 * 2 ^ 68) * (j ^ 5 * n ^ 7) := by ring
    _ ≤ (1000 * 600 ^ 24) * (j ^ 24 * n ^ 16) := by
        exact Nat.mul_le_mul (by norm_num) (Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (by norm_num))
          (Nat.pow_le_pow_right hn1 (by norm_num)))
    _ = 1000 * ((600 * j) ^ 3 * n ^ 2) ^ 8 := by ring
    _ ≤ 1000 * k ^ 8 := by gcongr

theorem logSqrtLog_le (c n E D S P : ℕ) (hlog : Nat.log 2 n = D) (hS : sqrtLog (c * n) ^ 2 ≤ S)
    (hin : 128 * n ^ 3 * sqrtLog (c * n) ^ 2 * (c * n) ^ 4 ≤ E) (hE : E ≤ 2 ^ (20 * P)) :
    logSqrtLog c n E ≤ 2 ^ (2 + c * (D + 2) * n ^ 2 * S + 100 * P * (c * n)) := by
  unfold logSqrtLog
  rw [hlog]
  have h1 : 2 ^ (c * (D + 2) * n ^ 2 * sqrtLog (c * n) ^ 2) ≤ 2 ^ (c * (D + 2) * n ^ 2 * S) :=
    two_pow_mono (Nat.mul_le_mul_left _ hS)
  have h2 : 128 * n ^ 3 * sqrtLog (c * n) ^ 2 * (c * n) ^ 4 * E ^ 4 ≤ 2 ^ (20 * P * 5) := by
    calc _ ≤ E * E ^ 4 := Nat.mul_le_mul_right _ hin
      _ = E ^ 5 := by ring
      _ ≤ _ := le_two_pow_pow 5 hE
  have h3 := le_two_pow_pow (c * n) h2
  have := le_two_pow_mul (le_two_pow_mul (show 4 ≤ 2 ^ 2 by norm_num) h1) h3
  refine this.trans (le_of_eq (congrArg _ ?_)); ring


/-- The exponents of all layers, added up. -/
theorem exponent_arith (j D n P a1 c lT Lls Lx LG LF : ℕ) (hj : 2 ≤ j) (hn : 65 ≤ n)
    (hP : P = 8 * (8 * n * (D + 4)) + 12) (ha1 : a1 = 10 * (3 * (600 * j) + 5)) (hc : c ≤ 2 ^ 17 * j)
    (hlT : lT = P * (154 * a1 * n + 40)) (hLls : Lls = 2 + c * (D + 2) * n ^ 2 * (129 * j) + 100 * P * (c * n))
    (hLx : Lx = lT + 1 + 2 * Lls) (hLG : LG = (1400 + 600 * Lx + 200 * n ^ 2) * (128 * n * 530))
    (hLF : LF = LG + 1 + lT) :
    2 * (14 + 8 * (8 * n * (D + 4)) + LF + 1) + 1 ≤ 2 ^ 55 * (n * (j * (j + 51) * (D + 4) * n ^ 2)) := by
  obtain ⟨Y, hY⟩ : ∃ Y, Y = n * (D + 4) := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = j * (D + 4) * n ^ 2 := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = j * (j + 51) * (D + 4) * n ^ 2 := ⟨_, rfl⟩
  rw [← hQ]
  have hWY : j * Y * n = W := by rw [hY, hW]; ring
  have hQW : Q = j * W + 51 * W := by rw [hQ, hW]; ring
  have hY12 : 12 ≤ Y := by rw [hY]; nlinarith
  have hjn : 1 ≤ j * n := by nlinarith
  have hYW : Y ≤ W := by
    rw [← hWY]
    calc Y = Y * 1 := (mul_one _).symm
      _ ≤ Y * (j * n) := Nat.mul_le_mul_left _ hjn
      _ = j * Y * n := by ring
  have hW1 : 1 ≤ W := by omega
  have hP' : P ≤ 65 * Y := by rw [hP, hY]; ring_nf; ring_nf at hY12; omega
  have ha1' : a1 ≤ 18050 * j := by omega
  -- the Witt-size layer
  have b1 : lT ≤ 180683100 * W := by
    have h1 : 154 * a1 * n + 40 ≤ 2779740 * (j * n) := by nlinarith
    calc lT ≤ (65 * Y) * (2779740 * (j * n)) := by rw [hlT]; exact Nat.mul_le_mul hP' h1
      _ = 180683100 * (j * Y * n) := by ring
      _ = _ := by rw [hWY]
  -- the `logSqrtLog` layer
  have b2a : c * (D + 2) * n ^ 2 * (129 * j) ≤ 129 * 2 ^ 17 * (j * W) := by
    calc c * (D + 2) * n ^ 2 * (129 * j) ≤ (2 ^ 17 * j) * (D + 4) * n ^ 2 * (129 * j) := by gcongr; omega
      _ = 129 * 2 ^ 17 * (j * W) := by rw [hW]; ring
  have b2b : 100 * P * (c * n) ≤ 6500 * 2 ^ 17 * W := by
    calc 100 * P * (c * n) ≤ 100 * (65 * Y) * (2 ^ 17 * j * n) := by gcongr
      _ = 6500 * 2 ^ 17 * (j * Y * n) := by ring
      _ = _ := by rw [hWY]
  have b3 : Lx ≤ 2 ^ 26 * Q := by
    rw [hQW, hLx, hLls]
    generalize c * (D + 2) * n ^ 2 * (129 * j) = A at b2a ⊢
    generalize 100 * P * (c * n) = B at b2b ⊢
    generalize j * W = JW at b2a ⊢
    linarith
  -- the geometry's polynomial
  have hQn : 424 * n ^ 2 ≤ Q := by
    have : 2 * 53 * 4 ≤ j * (j + 51) * (D + 4) := Nat.mul_le_mul (Nat.mul_le_mul hj (by omega)) (by omega)
    rw [hQ]; exact Nat.mul_le_mul_right _ this
  have hn2 : 1 ≤ n ^ 2 := Nat.one_le_pow _ _ (by omega)
  have b4 : LG ≤ 2 ^ 52 * (n * Q) := by
    have h1 : 1400 + 600 * Lx + 200 * n ^ 2 ≤ 601 * 2 ^ 26 * Q := by
      generalize n ^ 2 = n2 at hQn hn2 ⊢; linarith only [b3, hQn, hn2]
    calc LG ≤ (601 * 2 ^ 26 * Q) * (128 * n * 530) := by rw [hLG]; exact Nat.mul_le_mul_right _ h1
      _ = (601 * 2 ^ 26 * 128 * 530) * (n * Q) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by norm_num)
  have hQnQ : Q ≤ n * Q := Nat.le_mul_of_pos_left _ (by omega)
  have hWQ : W ≤ Q := by rw [hQW]; nlinarith
  have e8 : 8 * (8 * n * (D + 4)) = 64 * Y := by rw [hY]; ring
  rw [e8, hLF]
  generalize n * Q = NQ at b4 hQnQ ⊢
  linarith only [b4, hQnQ, hWQ, hYW, b1, hW1]


theorem succ_le_two_pow {T e : ℕ} (h : T ≤ 2 ^ e) : T + 1 ≤ 2 ^ (e + 1) := by
  have := Nat.one_le_two_pow (n := e); rw [pow_succ]; omega

/-- **The budget at level `j`, in one exponent.** -/
theorem budget_le (j D n k : ℕ) (hj : 2 ≤ j) (hD : 6 ≤ D) (hDj : D + 2 ≤ 4 * j) (hn : n = 2 ^ D + 1)
    (hk : k ≤ 2 ^ (8 * n * (D + 4))) (hk' : (600 * j) ^ 3 * n ^ 2 ≤ k) :
    budget geomL (3 * (600 * j) + 5) 2 n k + 2 ≤ 2 ^ (2 ^ 55 * (n * (j * (j + 51) * (D + 4) * n ^ 2))) := by
  have h2D : 64 ≤ 2 ^ D := by calc 64 = 2 ^ 6 := by norm_num
                                _ ≤ 2 ^ D := two_pow_mono hD
  have hn65 : 65 ≤ n := by omega
  have hn1 : 1 ≤ n := by omega
  have hnD : n ≤ 2 ^ (D + 1) := by rw [pow_succ]; omega
  obtain ⟨K, hK⟩ : ∃ K, K = 8 * n * (D + 4) := ⟨_, rfl⟩
  rw [← hK] at hk
  obtain ⟨P, hPdef⟩ : ∃ P, P = 8 * K + 12 := ⟨_, rfl⟩
  obtain ⟨k1, hk1⟩ : ∃ k1, k1 = 1000 * k ^ 8 := ⟨_, rfl⟩
  have hk8 : k ^ 8 ≤ 2 ^ (K * 8) := le_two_pow_pow 8 hk
  have hP : 2 * k1 + 2 ≤ 2 ^ P := by
    have hkpos : 1 ≤ k ^ 8 := Nat.one_le_pow _ _ (by
      have : 1 ≤ (600 * j) ^ 3 * n ^ 2 := Nat.mul_pos (by positivity) (by positivity); omega)
    have e : 2 ^ P = 2 ^ 12 * 2 ^ (K * 8) := by rw [← pow_add, hPdef]; ring_nf
    rw [e, hk1]; nlinarith
  have hE : arith27 2 k1 ≤ 2 ^ (20 * P) := by
    have := le_two_pow_pow 20 hP; unfold arith27; rw [mul_comm 20 P]; exact this
  have hEk : k1 ≤ arith27 2 k1 := by
    unfold arith27
    calc k1 ≤ 2 * k1 + 2 := by omega
      _ ≤ (2 * k1 + 2) ^ (4 * 2 + 12) := Nat.le_self_pow (by norm_num) _
  obtain ⟨a1, ha1⟩ : ∃ a1, a1 = 10 * (3 * (600 * j) + 5) := ⟨_, rfl⟩
  obtain ⟨c, hcdef⟩ : ∃ c, c = 7 * a1 := ⟨_, rfl⟩
  have hc : c ≤ 2 ^ 17 * j := by rw [hcdef, ha1]; norm_num; omega
  have hc1 : 1 ≤ c := by rw [hcdef, ha1]; omega
  have hsq := sqrtLog_sq_le j D n c hj hDj hnD hc hc1 hn1
  have hin : 128 * n ^ 3 * sqrtLog (c * n) ^ 2 * (c * n) ^ 4 ≤ arith27 2 k1 := by
    rw [hk1] at hEk ⊢; exact (inner_le j n c k hj hn1 hc _ hsq hk').trans hEk
  have hlog : Nat.log 2 n = D :=
    Nat.log_eq_of_pow_le_of_lt_pow (by omega) (by rw [pow_succ]; omega)
  have hlls := logSqrtLog_le c n (arith27 2 k1) D (129 * j) P hlog hsq hin hE
  have hT : size2 a1 2 n k1 ≤ 2 ^ (P * (154 * a1 * n + 40)) := by
    unfold size2
    rw [show (4 * 2 + 14) * ((2 * 2 + 3) * a1 * n) + 10 * (2 + 2) = 154 * a1 * n + 40 by ring]
    exact le_two_pow_pow _ hP
  obtain ⟨lT, hlT⟩ : ∃ lT, lT = P * (154 * a1 * n + 40) := ⟨_, rfl⟩
  obtain ⟨Lls, hLls⟩ : ∃ L, L = 2 + c * (D + 2) * n ^ 2 * (129 * j) + 100 * P * (c * n) := ⟨_, rfl⟩
  obtain ⟨Lx, hLx⟩ : ∃ L, L = lT + 1 + 2 * Lls := ⟨_, rfl⟩
  obtain ⟨LG, hLG⟩ : ∃ L, L = (1400 + 600 * Lx + 200 * n ^ 2) * (128 * n * 530) := ⟨_, rfl⟩
  obtain ⟨LF, hLF⟩ : ∃ L, L = LG + 1 + lT := ⟨_, rfl⟩
  rw [← hlT] at hT; rw [← hLls] at hlls
  have hx : (size2 a1 2 n k1 + 1) * logSqrtLog c n (arith27 2 k1) ^ 2 ≤ 2 ^ Lx := by
    rw [hLx, mul_comm 2 Lls]; exact le_two_pow_mul (succ_le_two_pow hT) (le_two_pow_pow 2 hlls)
  have hG := geomL_le n _ Lx (by omega) hx
  rw [← hLG] at hG
  have hF : size3 (comparison geomL) a1 2 n k1 ≤ 2 ^ LF := by
    show (geomL n ((size2 a1 2 n k1 + 1) * logSqrtLog ((2 * 2 + 3) * a1) n (arith27 2 k1) ^ 2) + 1) *
      size2 a1 2 n k1 ≤ 2 ^ LF
    rw [show (2 * 2 + 3) * a1 = c by rw [hcdef]]
    rw [hLF]; exact le_two_pow_mul (succ_le_two_pow hG) hT
  have hfin := exponent_arith j D n P a1 c lT Lls Lx LG LF hj hn65 (by rw [hPdef, hK]) (by rw [ha1]) hc hlT hLls hLx
    hLG hLF
  have hB : budget geomL (3 * (600 * j) + 5) 2 n k ≤ 2 ^ ((14 + K * 8 + (LF + 1)) * 2) := by
    show (10 ^ 4 * k ^ 8 * (size3 (comparison geomL) ((4 * 2 + 2) * (3 * (600 * j) + 5)) 2 n (1000 * k ^ 8) + 1)) ^ 2
      ≤ _
    rw [show (4 * 2 + 2) * (3 * (600 * j) + 5) = a1 by rw [ha1], ← hk1]
    exact le_two_pow_pow 2 (le_two_pow_mul (le_two_pow_mul (by norm_num) hk8) (succ_le_two_pow hF))
  have hB2 : budget geomL (3 * (600 * j) + 5) 2 n k + 2 ≤ 2 ^ ((14 + K * 8 + (LF + 1)) * 2 + 1) := by
    have h1 : 2 ≤ 2 ^ ((14 + K * 8 + (LF + 1)) * 2) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ _ := two_pow_mono (by omega)
    rw [pow_succ]; omega
  refine hB2.trans (two_pow_mono ?_)
  rw [hK] at *
  linarith only [hfin]

/-! ## The final arithmetic in `j` -/

theorem cubic_le (q : ℕ) : (11 * q + 10) * (11 * q + 61) * (44 * q + 42) ≤ 2 ^ (15 + 3 * q) := by
  induction q with
  | zero => norm_num
  | succ q ih =>
    have h8 : 2 ^ (15 + 3 * (q + 1)) = 8 * 2 ^ (15 + 3 * q) := by
      rw [show 15 + 3 * (q + 1) = (15 + 3 * q) + 3 by ring, pow_add]; ring
    rw [h8]
    have : (11 * (q + 1) + 10) * (11 * (q + 1) + 61) * (44 * (q + 1) + 42) ≤
        8 * ((11 * q + 10) * (11 * q + 61) * (44 * q + 42)) := by
      ring_nf; nlinarith [Nat.zero_le (q ^ 3), Nat.zero_le (q ^ 2), Nat.zero_le q]
    omega

theorem final_arith (j D n : ℕ) (hj : 2 ≤ j) (hD : D = 4 * j - j / 11 - 2) (hn : n = 2 ^ D + 1) :
    2 ^ 55 * (n * (j * (j + 51) * (D + 4) * n ^ 2)) ≤ 2 ^ (12 * j + 65) := by
  set q := j / 11 with hq
  have hjq : j ≤ 11 * q + 10 := by omega
  have hqj : 11 * q ≤ j := by omega
  have hD4 : D + 4 ≤ 4 * j + 2 := by omega
  have hD2 : 2 ≤ D := by omega
  have hcube : j * (j + 51) * (D + 4) ≤ 2 ^ (15 + 3 * q) := by
    calc j * (j + 51) * (D + 4) ≤ (11 * q + 10) * (11 * q + 61) * (44 * q + 42) := by
          apply Nat.mul_le_mul (Nat.mul_le_mul hjq (by omega)) (by omega)
      _ ≤ _ := cubic_le q
  have hn3 : n ^ 3 ≤ 2 ^ (3 * D + 1) := by
    have h4 : 4 ≤ 2 ^ D := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ D := two_pow_mono hD2
    have h5 : 4 * n ≤ 5 * 2 ^ D := by omega
    have : 64 * n ^ 3 ≤ 125 * (2 ^ D) ^ 3 := by
      have := Nat.pow_le_pow_left h5 3; nlinarith [this]
    have e : 2 ^ (3 * D + 1) = 2 * (2 ^ D) ^ 3 := by rw [pow_succ, pow_mul']; ring
    rw [e]; have hb := Nat.zero_le ((2 ^ D) ^ 3); linarith
  have hexp : 55 + (15 + 3 * q) + (3 * D + 1) = 12 * j + 65 := by omega
  calc 2 ^ 55 * (n * (j * (j + 51) * (D + 4) * n ^ 2))
      = 2 ^ 55 * (j * (j + 51) * (D + 4)) * n ^ 3 := by ring
    _ ≤ 2 ^ 55 * 2 ^ (15 + 3 * q) * 2 ^ (3 * D + 1) := by gcongr
    _ = 2 ^ (12 * j + 65) := by rw [← pow_add, ← pow_add, hexp]

/-- **Step 5h.** The geometry's cutoffs sit below `tower 2 (12j + 65)`. -/
theorem cutoff_le_tower (j : ℕ) (hj : 2 ≤ j) : cutoff (budget geomL) j ≤ tower 2 (12 * j + 65) := by
  obtain ⟨hk', hk⟩ := size_bounds j hj
  have hD6 : 6 ≤ depthSize j := by simp only [depthSize]; omega
  have hDj : depthSize j + 2 ≤ 4 * j := by simp only [depthSize]; omega
  have h := budget_le j (depthSize j) (depth j + 1) (Params.size fact5 j) hj hD6 hDj rfl hk hk'
  have hf := final_arith j (depthSize j) (depth j + 1) hj rfl rfl
  show budget geomL (3 * (600 * j) + 5) 2 (depth j + 1) (Params.size fact5 j) + 2 ≤ 2 ^ (2 ^ (12 * j + 65))
  exact h.trans (two_pow_mono hf)

end OwnAbc.Cutoff
