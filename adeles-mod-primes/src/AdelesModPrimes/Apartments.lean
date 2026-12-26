import Mathlib
import AdelesModPrimes.SplitLayer

/-!
# Apartments through the arithmetic flag of `ℤ/p^a` (round 6, slug `apartments`)

1. `digitSpace_entropy`, `digitSpace_mi` : on the uniform digit space `Fin a → ZMod p`, the
   digit-subset variables `δ_S = (d_k)_{k ∈ S}` have `H(δ_S) = |S| log p` and
   `I(δ_S; δ_T) = |S ∩ T| log p` (the Boolean orthant; flat Gram).
2. `digits_injective`, `digits_bijective` : the base-`p` digit map `ZMod (p^a) → (Fin a → ZMod p)`
   is a bijection.  `entropy_uniform_bij` : entropies transport along bijections of uniform spaces.
3. `frame_entropy`, `frame_mi` : the same flat Gram for the digit variables of uniform `ℤ/p^a`;
   `frame_digit_indep` (`I(d_j; d_k) = 0`, `j ≠ k`), `frame_digit_entropy` (`H(d_k) = log p`).
4. `prefix_of_mod`, `mod_of_prefix` : `n mod p^k` and the prefix `(d_0,…,d_{k-1})` are functions of
   each other (the arithmetic chain is the chain of prefixes of the frame).
5. `frame_perm_entropy`, `frame_perm_mi` : the flat Gram of the transported frame `δ_S ∘ g` is the
   same for EVERY bijection `g` of `ℤ/p^a` (in particular for the filtration-preserving group);
   `perm_prefix_of_mod` : if `g` preserves the filtration, the transported prefixes are still
   functions of `n mod p^k` (and conversely), so `g` maps apartments through the chain to
   apartments through the chain.
6. `boolean_positions` : the arithmetic step of the classification: `x ∈ [0,1]^a` with
   `Σ x_k² = Σ x_k` forces `x_k ∈ {0,1}`.
-/

open Real Finset

namespace AdelesModPrimes.Apartments
open AdelesModPrimes.CommutativeNoGo AdelesModPrimes.AffineLayer
  AdelesModPrimes.PrimeLevelCone AdelesModPrimes.SplitLayer

/-! ### 0. Entropy along bijections of uniform spaces -/

section transport
variable {Ω Ω' : Type} [Fintype Ω] [Fintype Ω'] [Nonempty Ω] [Nonempty Ω']

lemma law_uniform_bij {α : Type} [DecidableEq α] (f : Ω → Ω') (hf : Function.Bijective f)
    (X : Ω' → α) (x : α) :
    (FinProb.uniform Ω).law (fun ω => X (f ω)) x = (FinProb.uniform Ω').law X x := by
  unfold FinProb.law FinProb.uniform
  simp only
  rw [Fintype.card_of_bijective hf]
  exact Fintype.sum_bijective f hf _ _ fun _ => rfl

theorem entropy_uniform_bij {α : Type} [Fintype α] [DecidableEq α] (f : Ω → Ω')
    (hf : Function.Bijective f) (X : Ω' → α) :
    (FinProb.uniform Ω).entropy (fun ω => X (f ω)) = (FinProb.uniform Ω').entropy X := by
  unfold FinProb.entropy
  simp_rw [law_uniform_bij f hf]

theorem mi_uniform_bij {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (f : Ω → Ω') (hf : Function.Bijective f) (X : Ω' → α) (Y : Ω' → β) :
    mi (FinProb.uniform Ω) (fun ω => X (f ω)) (fun ω => Y (f ω)) =
      mi (FinProb.uniform Ω') X Y := by
  unfold mi
  rw [entropy_uniform_bij f hf X, entropy_uniform_bij f hf Y,
    entropy_uniform_bij f hf (fun ω' => (X ω', Y ω'))]

end transport

/-! ### 1. The digit space: a Boolean orthant -/

section digitSpace
variable {p : ℕ} {a : ℕ}

/-- The digit-subset variable `δ_S`: restriction to the digit positions in `S`. -/
def res (S : Finset (Fin a)) : (Fin a → ZMod p) →+ (S → ZMod p) where
  toFun x i := x i
  map_zero' := rfl
  map_add' _ _ := rfl

lemma res_surj (S : Finset (Fin a)) : Function.Surjective (res (p := p) S) := by
  intro y
  classical
  refine ⟨fun i => if h : i ∈ S then y ⟨i, h⟩ else 0, ?_⟩
  funext i
  simp [res, i.2]

theorem digitSpace_entropy [NeZero p] (S : Finset (Fin a)) :
    (FinProb.uniform (Fin a → ZMod p)).entropy (res (p := p) S) = S.card * Real.log p := by
  rw [entropy_hom_surj _ (res_surj S), Fintype.card_fun, ZMod.card, Fintype.card_coe]
  push_cast
  rw [Real.log_pow]

lemma joint_res_inj (S T : Finset (Fin a)) :
    Function.Injective (fun y : ↥(S ∪ T) → ZMod p =>
      ((fun i : S => y ⟨i, Finset.mem_union_left T i.2⟩),
        (fun i : T => y ⟨i, Finset.mem_union_right S i.2⟩))) := by
  intro y y' h
  simp only [Prod.mk.injEq] at h
  funext ⟨i, hi⟩
  rcases Finset.mem_union.mp hi with hS | hT
  · exact congrFun h.1 ⟨i, hS⟩
  · exact congrFun h.2 ⟨i, hT⟩

/-- **Flat Gram of the digit frame**: `I(δ_S; δ_T) = |S ∩ T| · log p`. -/
theorem digitSpace_mi [NeZero p] (S T : Finset (Fin a)) :
    mi (FinProb.uniform (Fin a → ZMod p)) (res (p := p) S) (res (p := p) T) =
      (S ∩ T).card * Real.log p := by
  unfold mi
  have e : (fun x => (res (p := p) S x, res (p := p) T x)) = fun x =>
      (fun y : ↥(S ∪ T) → ZMod p =>
        ((fun i : S => y ⟨i, Finset.mem_union_left T i.2⟩),
          (fun i : T => y ⟨i, Finset.mem_union_right S i.2⟩))) (res (p := p) (S ∪ T) x) := by
    funext x; rfl
  rw [e, entropy_comp_inj _ _ (joint_res_inj S T), digitSpace_entropy, digitSpace_entropy,
    digitSpace_entropy]
  have h := Finset.card_union_add_card_inter S T
  have h' : ((S ∪ T).card : ℝ) + (S ∩ T).card = S.card + T.card := by exact_mod_cast h
  linear_combination (-Real.log p) * h'

end digitSpace

/-! ### 2. Base-`p` digits of `ℤ/p^a` -/

section digits
variable {p : ℕ} [NeZero p] {a : ℕ}

/-- `d_k(n)`, the `k`-th base-`p` digit of the representative `n.val ∈ [0, p^a)`. -/
def digit (n : ZMod (p ^ a)) (k : ℕ) : ℕ := (n.val / p ^ k) % p

/-- The digit vector, valued in `ZMod p`. -/
def digits (n : ZMod (p ^ a)) : Fin a → ZMod p := fun k => (digit n k : ZMod p)

lemma digit_lt (n : ZMod (p ^ a)) (k : ℕ) : digit n k < p :=
  Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne p))

lemma digits_val (n : ZMod (p ^ a)) (k : Fin a) : (digits n k).val = digit n k := by
  simp [digits, ZMod.val_natCast, Nat.mod_eq_of_lt (digit_lt n k)]

omit [NeZero p] in
/-- `x mod p^k` is determined by the first `k` digits. -/
lemma mod_pow_eq_of_digits {x y k : ℕ} (h : ∀ j < k, (x / p ^ j) % p = (y / p ^ j) % p) :
    x % p ^ k = y % p ^ k := by
  induction k with
  | zero => simp [Nat.mod_one]
  | succ k ih =>
    rw [Nat.mod_pow_succ, Nat.mod_pow_succ, ih (fun j hj => h j (by omega)), h k (by omega)]

theorem digits_injective : Function.Injective (digits (p := p) (a := a)) := by
  intro n n' h
  have hd : ∀ j < a, (n.val / p ^ j) % p = (n'.val / p ^ j) % p := by
    intro j hj
    have := congrArg ZMod.val (congrFun h ⟨j, hj⟩)
    rwa [digits_val, digits_val] at this
  have := mod_pow_eq_of_digits hd
  have hn : n.val < p ^ a := ZMod.val_lt n
  have hn' : n'.val < p ^ a := ZMod.val_lt n'
  rw [Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hn'] at this
  exact ZMod.val_injective _ this

theorem digits_bijective : Function.Bijective (digits (p := p) (a := a)) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨digits_injective, ?_⟩
  rw [ZMod.card, Fintype.card_fun, ZMod.card, Fintype.card_fin]

/-- The digit-subset variable on `ℤ/p^a`. -/
def frame (S : Finset (Fin a)) (n : ZMod (p ^ a)) : S → ZMod p := res S (digits n)

/-- `H(δ_S) = |S| log p` on uniform `ℤ/p^a`. -/
theorem frame_entropy (S : Finset (Fin a)) :
    (FinProb.uniform (ZMod (p ^ a))).entropy (frame (p := p) S) = S.card * Real.log p := by
  rw [show frame (p := p) S = fun n => res S (digits n) from rfl,
    entropy_uniform_bij _ digits_bijective, digitSpace_entropy]

/-- **The digit frame of `ℤ/p^a` is flat**: `I(δ_S; δ_T) = |S ∩ T| log p`. -/
theorem frame_mi (S T : Finset (Fin a)) :
    mi (FinProb.uniform (ZMod (p ^ a))) (frame (p := p) S) (frame (p := p) T) =
      (S ∩ T).card * Real.log p := by
  rw [show frame (p := p) S = fun n => res S (digits n) from rfl,
    show frame (p := p) T = fun n => res T (digits n) from rfl,
    mi_uniform_bij _ digits_bijective (res S) (res T), digitSpace_mi]

theorem frame_digit_entropy (k : Fin a) :
    (FinProb.uniform (ZMod (p ^ a))).entropy (frame (p := p) {k}) = Real.log p := by
  rw [frame_entropy, Finset.card_singleton, Nat.cast_one, one_mul]

/-- Distinct digits are independent: `I(d_j; d_k) = 0`. -/
theorem frame_digit_indep {j k : Fin a} (hjk : j ≠ k) :
    mi (FinProb.uniform (ZMod (p ^ a))) (frame (p := p) {j}) (frame (p := p) {k}) = 0 := by
  rw [frame_mi]
  have : ({j} ∩ {k} : Finset (Fin a)) = ∅ := by
    ext i; simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
    rintro ⟨rfl, rfl⟩; exact hjk rfl
  rw [this]; simp

/-! ### 3. The arithmetic chain is the chain of prefixes -/

/-- The prefix `(d_0,…,d_{k-1})` as a function of `n mod p^k` (here `k ≤ a`):
`d_j = ((n mod p^k) mod p^{j+1}) / p^j`. -/
theorem prefix_of_mod {k : ℕ} (hk : k ≤ a) (n : ZMod (p ^ a)) (j : ℕ) (hj : j < k) :
    digit n j = (((ZMod.castHom (pow_dvd_pow p hk) (ZMod (p ^ k)) n).val % p ^ (j + 1)) / p ^ j) := by
  have hv : (ZMod.castHom (pow_dvd_pow p hk) (ZMod (p ^ k)) n).val = n.val % p ^ k := by
    rw [ZMod.castHom_apply, ← ZMod.natCast_val, ZMod.val_natCast]
  rw [hv, Nat.mod_mod_of_dvd _ (pow_dvd_pow p (by omega : j + 1 ≤ k)), Nat.mod_pow_succ,
    digit]
  have hp : 0 < p ^ j := pow_pos (Nat.pos_of_ne_zero (NeZero.ne p)) j
  rw [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt (Nat.mod_lt _ hp), zero_add]

omit [NeZero p] in
lemma mod_eq_sum_digits (n : ZMod (p ^ a)) (k : ℕ) :
    n.val % p ^ k = ∑ j ∈ Finset.range k, digit n j * p ^ j := by
  induction k with
  | zero => simp [Nat.mod_one]
  | succ k ih => rw [Nat.mod_pow_succ, ih, Finset.sum_range_succ, digit]; ring

/-- `n mod p^k` as a function of the prefix: `n mod p^k = Σ_{j<k} d_j p^j`. -/
theorem mod_of_prefix {k : ℕ} (hk : k ≤ a) (n : ZMod (p ^ a)) :
    (ZMod.castHom (pow_dvd_pow p hk) (ZMod (p ^ k)) n).val =
      ∑ j ∈ Finset.range k, digit n j * p ^ j := by
  have hv : (ZMod.castHom (pow_dvd_pow p hk) (ZMod (p ^ k)) n).val = n.val % p ^ k := by
    rw [ZMod.castHom_apply, ← ZMod.natCast_val, ZMod.val_natCast]
  rw [hv]
  exact mod_eq_sum_digits n k


end digits

/-! ### 4. Invariance under bijections; filtration-preserving bijections keep the chain -/

section perm
variable {p : ℕ} [NeZero p] {a : ℕ}

/-- The transported frame `δ_S ∘ g` has the same entropies for every bijection `g`. -/
theorem frame_perm_entropy (g : Equiv.Perm (ZMod (p ^ a))) (S : Finset (Fin a)) :
    (FinProb.uniform (ZMod (p ^ a))).entropy (fun n => frame (p := p) S (g n)) =
      S.card * Real.log p := by
  rw [entropy_uniform_bij g g.bijective, frame_entropy]

/-- **Flat Gram is invariant**: `I(δ_S∘g; δ_T∘g) = |S ∩ T| log p` for every bijection `g`
(so in particular for `Aff(ℤ/p^a)` and for the filtration-preserving group). -/
theorem frame_perm_mi (g : Equiv.Perm (ZMod (p ^ a))) (S T : Finset (Fin a)) :
    mi (FinProb.uniform (ZMod (p ^ a))) (fun n => frame (p := p) S (g n))
      (fun n => frame (p := p) T (g n)) = (S ∩ T).card * Real.log p := by
  rw [mi_uniform_bij g g.bijective (frame S) (frame T), frame_mi]

/-- If `g` preserves the filtration at level `k` (i.e. `g` induces a map `σ` on `ℤ/p^k`), the
transported prefix `(d_j ∘ g)_{j<k}` is a function of `n mod p^k`, so the transported frame still
has the arithmetic chain as its chain of prefixes (the converse direction is `mod_of_prefix`
applied to `g⁻¹`). -/
theorem perm_prefix_of_mod {k : ℕ} (hk : k ≤ a) (g : Equiv.Perm (ZMod (p ^ a)))
    (σ : ZMod (p ^ k) → ZMod (p ^ k))
    (hσ : ∀ n, ZMod.castHom (pow_dvd_pow p hk) (ZMod (p ^ k)) (g n) =
      σ (ZMod.castHom (pow_dvd_pow p hk) (ZMod (p ^ k)) n))
    (n : ZMod (p ^ a)) (j : ℕ) (hj : j < k) :
    digit (g n) j =
      ((σ (ZMod.castHom (pow_dvd_pow p hk) (ZMod (p ^ k)) n)).val % p ^ (j + 1)) / p ^ j := by
  rw [prefix_of_mod hk (g n) j hj, hσ]

end perm

/-! ### 5. Positions of chain-flat variables are Boolean -/

/-- If `0 ≤ x_k ≤ 1` and `Σ x_k² = Σ x_k` then each `x_k ∈ {0,1}`.  (In the memo `x_k log p =
I(X; n mod p^{k+1} | n mod p^k) ∈ [0, log p]` and flatness gives `Σ x_k² = H(X)/log p = Σ x_k`.) -/
theorem boolean_positions {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ x i) (h1 : ∀ i ∈ s, x i ≤ 1)
    (h : ∑ i ∈ s, x i ^ 2 = ∑ i ∈ s, x i) : ∀ i ∈ s, x i = 0 ∨ x i = 1 := by
  have hz : ∑ i ∈ s, x i * (1 - x i) = 0 := by
    rw [← sub_eq_zero.mpr h.symm]; rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hnn : ∀ i ∈ s, 0 ≤ x i * (1 - x i) := fun i hi =>
    mul_nonneg (h0 i hi) (by linarith [h1 i hi])
  intro i hi
  have := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hz i hi
  rcases mul_eq_zero.mp this with h | h
  · exact Or.inl h
  · exact Or.inr (by linarith)

end AdelesModPrimes.Apartments

#print axioms AdelesModPrimes.Apartments.entropy_uniform_bij
#print axioms AdelesModPrimes.Apartments.digitSpace_entropy
#print axioms AdelesModPrimes.Apartments.digitSpace_mi
#print axioms AdelesModPrimes.Apartments.digits_bijective
#print axioms AdelesModPrimes.Apartments.frame_entropy
#print axioms AdelesModPrimes.Apartments.frame_mi
#print axioms AdelesModPrimes.Apartments.frame_digit_entropy
#print axioms AdelesModPrimes.Apartments.frame_digit_indep
#print axioms AdelesModPrimes.Apartments.prefix_of_mod
#print axioms AdelesModPrimes.Apartments.mod_of_prefix
#print axioms AdelesModPrimes.Apartments.frame_perm_entropy
#print axioms AdelesModPrimes.Apartments.frame_perm_mi
#print axioms AdelesModPrimes.Apartments.perm_prefix_of_mod
#print axioms AdelesModPrimes.Apartments.boolean_positions
