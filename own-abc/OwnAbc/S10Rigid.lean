import OwnAbc.S10Geo

/-!
# Step 10: the rigidity lemma of the gadget bound

Status: **ours** (Mathlib only). `step10-rigidity-math.md`, §4–§5.

For a finite point set `Λ` in `[−R, R]²` with corners `c i j` at `(±R, ±R)`, and any `GeoSpace` with a *short*
map `ι` (distances `≤` Euclidean except on the two long diagonals) whose diagonal sum is `≥ 4√2 R − γ`, the bilinear
square `Φ` on the corners is `ℓ¹`-Lipschitz and reproduces all distances to `ι p` up to `κ` (`rigidity`). The exact
case `γ = 0` is `Short.dist_eq`. `γ > 0` follows by compactness over ultralimits (`ultra`), which are again
`GeoSpace`s because every axiom is a closed condition on finitely many points.
-/

namespace OwnAbc.Step10

open Set Filter Topology

local notation "E²" => EuclideanSpace ℝ (Fin 2)

/-- The affine coordinate `[−R, R] → [0, 1]`. -/
noncomputable def uR (R t : ℝ) : ℝ := (t + R) / (2 * R)

variable {R : ℝ}

theorem uR_mem (hR : 0 < R) {t : ℝ} (ht : |t| ≤ R) : uR R t ∈ Icc (0 : ℝ) 1 :=
  ⟨div_nonneg (by linarith [(abs_le.1 ht).1]) (by positivity),
    (div_le_one (by positivity)).2 (by linarith [(abs_le.1 ht).2])⟩

theorem uR_sub (hR : 0 < R) (s t : ℝ) : (uR R s - uR R t) * (2 * R) = s - t := by
  unfold uR; field_simp; ring

theorem uR_R (hR : 0 < R) : uR R R = 1 := by unfold uR; field_simp; ring

theorem uR_neg : uR R (-R) = 0 := by simp [uR]

theorem dist_sq_uR (hR : 0 < R) (a b : E²) :
    dist a b ^ 2 = (2 * R) ^ 2 * ((uR R (a 0) - uR R (b 0)) ^ 2 + (uR R (a 1) - uR R (b 1)) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs,
    sq_abs, ← uR_sub hR (a 0), ← uR_sub hR (a 1)]
  ring

/-- The bilinear square on four corners, in plane coordinates. -/
noncomputable def Φ {P : Type} (G : GeoSpace P) (k : Bool → Bool → P) (R : ℝ) (a : E²) : P :=
  G.S (k false false) (k true false) (k true true) (k false true) (uR R (a 0)) (uR R (a 1))

variable {Λ P : Type} {pos : Λ → E²} {c : Bool → Bool → Λ}

/-- `ι` is short: no pair except the two long diagonals is stretched. -/
def Short (pos : Λ → E²) (c : Bool → Bool → Λ) (G : GeoSpace P) (ι : Λ → P) : Prop :=
  ∀ p q : Λ, (∀ i j, (p, q) ≠ (c i j, c (!i) (!j))) → G.d (ι p) (ι q) ≤ dist (pos p) (pos q)

section
variable (hR : 0 < R) (hc : ∀ i j, pos (c i j) = !₂[if i then R else -R, if j then R else -R])
include hR hc

theorem corner_inj {i j i' j' : Bool} (h : c i j = c i' j') : i = i' ∧ j = j' := by
  have h' := (hc i j).symm.trans ((congrArg pos h).trans (hc i' j'))
  have h0 : (if i then R else -R) = if i' then R else -R := congrArg (· 0) h'
  have h1 : (if j then R else -R) = if j' then R else -R := congrArg (· 1) h'
  constructor
  · cases i <;> cases i' <;> simp at h0 ⊢ <;> linarith
  · cases j <;> cases j' <;> simp at h1 ⊢ <;> linarith

theorem Short.corner {G : GeoSpace P} {ι : Λ → P} (h : Short pos c G ι) (i j : Bool) {p : Λ}
    (hp : p ≠ c (!i) (!j)) : G.d (ι (c i j)) (ι p) ≤ dist (pos (c i j)) (pos p) := by
  refine h _ _ fun i' j' he => hp ?_
  obtain ⟨rfl, rfl⟩ := corner_inj hR hc (congrArg Prod.fst he)
  exact congrArg Prod.snd he

theorem dist_corner_sq (i j : Bool) (a : E²) : dist (pos (c i j)) a ^ 2 =
    (2 * R) ^ 2 * (((if i then 1 else 0) - uR R (a 0)) ^ 2 + ((if j then 1 else 0) - uR R (a 1)) ^ 2) := by
  rw [dist_sq_uR hR, hc]
  cases i <;> cases j <;> simp [uR_R hR, uR_neg]

theorem Short.side {G : GeoSpace P} {ι : Λ → P} (h : Short pos c G ι) {i j i' j' : Bool}
    (hij : (i == i') ≠ (j == j')) : G.d (ι (c i j)) (ι (c i' j')) ≤ 2 * R := by
  refine (h.corner hR hc i j fun he => hij ?_).trans (le_of_sq_le_sq ?_ (by positivity))
  · obtain ⟨rfl, rfl⟩ := corner_inj hR hc he
    cases i <;> cases j <;> rfl
  · rw [dist_corner_sq hR hc, hc]
    cases i <;> cases j <;> cases i' <;> cases j' <;> simp [uR_R hR, uR_neg] at hij ⊢

/-- The bilinear square is `ℓ¹`-Lipschitz for every short `ι`. -/
theorem Short.lip {G : GeoSpace P} {ι : Λ → P} (h : Short pos c G ι) {a a' : E²} (ha : ∀ i, |a i| ≤ R)
    (ha' : ∀ i, |a' i| ≤ R) :
    G.d (Φ G (fun i j => ι (c i j)) R a) (Φ G (fun i j => ι (c i j)) R a') ≤ |a 0 - a' 0| + |a 1 - a' 1| := by
  refine (G.S_lip (L := 2 * R) (h.side hR hc (by simp)) (h.side hR hc (by simp)) (h.side hR hc (by simp))
    (h.side hR hc (by simp)) (uR_mem hR (ha 0)) (uR_mem hR (ha 1)) (uR_mem hR (ha' 0))
    (uR_mem hR (ha' 1))).trans_eq ?_
  rw [← uR_sub hR (a 0), ← uR_sub hR (a 1), abs_mul _ (2 * R), abs_mul _ (2 * R),
    abs_of_pos (show 0 < 2 * R by positivity)]

/-- **§4, the exact case.** With diagonal sum `≥ 4√2 R`, `Φ` reproduces every distance to `ι p` exactly. -/
theorem Short.dist_eq {G : GeoSpace P} {ι : Λ → P} (h : Short pos c G ι)
    (hd : 4 * √2 * R ≤ G.d (ι (c true true)) (ι (c false false)) + G.d (ι (c true false)) (ι (c false true)))
    {a : E²} (ha : ∀ i, |a i| ≤ R) {p : Λ} (hp : ∀ i, |pos p i| ≤ R) :
    G.d (Φ G (fun i j => ι (c i j)) R a) (ι p) = dist a (pos p) := by
  have sq : Sq G (2 * R) (ι (c false false)) (ι (c true false)) (ι (c true true)) (ι (c false true)) :=
    G.sq_of_le (h.side hR hc (by simp)) (h.side hR hc (by simp)) (h.side hR hc (by simp))
      (h.side hR hc (by simp)) (by rw [G.d_comm (ι (c false false))]; linarith)
  have cb : ∀ i j, G.d (ι (c i j)) (ι p) ^ 2 ≤ (2 * R) ^ 2 *
      (((if i then 1 else 0) - uR R (pos p 0)) ^ 2 + ((if j then 1 else 0) - uR R (pos p 1)) ^ 2) := fun i j => by
    by_cases he : p = c (!i) (!j)
    · have diag : G.d (ι (c i j)) (ι (c (!i) (!j))) ^ 2 = 2 * (2 * R) ^ 2 := by
        cases i <;> cases j
        exacts [sq.ac, G.d_comm _ _ ▸ sq.bd, sq.bd, G.d_comm _ _ ▸ sq.ac]
      rw [he, diag, hc]
      cases i <;> cases j <;> simp [uR_R hR, uR_neg] <;> linarith
    · rw [← dist_corner_sq hR hc]
      exact pow_le_pow_left₀ (G.d_nonneg _ _) (h.corner hR hc i j he) 2
  refine (sq_eq_sq₀ (G.d_nonneg _ _) dist_nonneg).1 ?_
  rw [dist_sq_uR hR]
  exact sq.dist_S_eq ⟨by simpa using cb false false, by simpa using cb true false, by simpa using cb true true,
    by simpa using cb false true⟩ (uR_mem hR (hp 0)) (uR_mem hR (hp 1)) (uR_mem hR (ha 0)) (uR_mem hR (ha 1))

theorem Short.bound {G : GeoSpace P} {ι : Λ → P} (h : Short pos c G ι) (p : Λ) :
    G.d (ι (c false false)) (ι p) ≤ dist (pos (c false false)) (pos p) + 4 * R := by
  by_cases he : p = c true true
  · have := G.d_tri (ι (c false false)) (ι (c true false)) (ι (c true true))
    have h₁ := h.side hR hc (i := false) (j := false) (i' := true) (j' := false) (by simp)
    have h₂ := h.side hR hc (i := true) (j := false) (i' := true) (j' := true) (by simp)
    rw [he]
    linarith [dist_nonneg (x := pos (c false false)) (y := pos (c true true))]
  · linarith [h.corner hR hc false false he]

end

/-- **Ultralimits.** Sequences at bounded distance from base points, with the limit distance and coordinatewise
interpolation, form a `GeoSpace`. -/
theorem ultra {P : ℕ → Type} (G : ∀ n, GeoSpace (P n)) (o : ∀ n, P n) (𝒰 : Ultrafilter ℕ) :
    ∃ (Q : Type) (H : GeoSpace Q) (π : ∀ n, Q → P n),
      (∀ x : ∀ n, P n, (∃ b, ∀ n, (G n).d (o n) (x n) ≤ b) → ∃ q, ∀ n, π n q = x n) ∧
      (∀ n p q, ∀ r ∈ Icc (0 : ℝ) 1, π n (H.m p q r) = (G n).m (π n p) (π n q) r) ∧
      ∀ p q, Tendsto (fun n => (G n).d (π n p) (π n q)) 𝒰 (𝓝 (H.d p q)) := by
  classical
  let Q := {x : ∀ n, P n // ∃ b, ∀ n, (G n).d (o n) (x n) ≤ b}
  have bdd : ∀ p q : Q, ∃ b, ∀ n, (G n).d (p.1 n) (q.1 n) ≤ b := fun ⟨p, b, hb⟩ ⟨q, b', hb'⟩ =>
    ⟨b + b', fun n => ((G n).d_tri _ (o n) _).trans (add_le_add ((G n).d_comm _ _ ▸ hb n) (hb' n))⟩
  have ex : ∀ p q : Q, ∃ t, Tendsto (fun n => (G n).d (p.1 n) (q.1 n)) 𝒰 (𝓝 t) := fun p q => by
    obtain ⟨b, hb⟩ := bdd p q
    obtain ⟨t, -, ht⟩ := isCompact_Icc (a := (0 : ℝ)) (b := b).ultrafilter_le_nhds
      (𝒰.map fun n => (G n).d (p.1 n) (q.1 n))
      (le_principal_iff.2 (mem_map.2 (Eventually.of_forall fun n => ⟨(G n).d_nonneg _ _, hb n⟩)))
    exact ⟨t, ht⟩
  choose D hD using ex
  have hmB : ∀ p q : Q, ∀ r ∈ Icc (0 : ℝ) 1, ∃ b, ∀ n, (G n).d (o n) ((G n).m (p.1 n) (q.1 n) r) ≤ b :=
    fun p q r hr => by
      obtain ⟨b, hb⟩ := p.2
      obtain ⟨b', hb'⟩ := bdd p q
      refine ⟨b + b', fun n => ((G n).d_tri _ (p.1 n) _).trans (add_le_add (hb n) ?_)⟩
      rw [(G n).m_left _ _ r hr]
      exact (mul_le_of_le_one_left ((G n).d_nonneg _ _) hr.2).trans (hb' n)
  let mQ : Q → Q → ℝ → Q := fun p q r =>
    if hr : r ∈ Icc (0 : ℝ) 1 then ⟨fun n => (G n).m (p.1 n) (q.1 n) r, hmB p q r hr⟩ else p
  have hm : ∀ n p q, ∀ r ∈ Icc (0 : ℝ) 1, (mQ p q r).1 n = (G n).m (p.1 n) (q.1 n) r := fun n p q r hr => by
    simp only [mQ, hr, dite_true]
  have L := fun p q => hD p q
  let H : GeoSpace Q :=
    { d := D, m := mQ
      d_nonneg := fun p q => ge_of_tendsto (L p q) (Eventually.of_forall fun n => (G n).d_nonneg _ _)
      d_self := fun p => tendsto_nhds_unique (L p p) (by simp only [(G _).d_self]; exact tendsto_const_nhds)
      d_comm := fun p q => tendsto_nhds_unique (L p q) ((L q p).congr fun n => (G n).d_comm _ _)
      d_tri := fun p q r => le_of_tendsto_of_tendsto (L p r) ((L p q).add (L q r))
        (Eventually.of_forall fun n => (G n).d_tri _ _ _)
      m_left := fun p q r hr => tendsto_nhds_unique (L _ _) (((L p q).const_mul r).congr fun n => by
        rw [hm n p q r hr, (G n).m_left _ _ r hr])
      m_right := fun p q r hr => tendsto_nhds_unique (L _ _) (((L p q).const_mul (1 - r)).congr fun n => by
        rw [hm n p q r hr, (G n).m_right _ _ r hr])
      cn_m := fun x v r hr z => le_of_tendsto_of_tendsto ((L _ _).pow 2)
        ((((L x z).pow 2).const_mul (1 - r)).add (((L v z).pow 2).const_mul r) |>.sub
          (((L x v).pow 2).const_mul (r * (1 - r))))
        (Eventually.of_forall fun n => by
          simp only [hm n x v r hr]
          exact ((G n).cn_m _ _ r hr _).trans_eq (by ring))
      quad := fun a b c e => le_of_tendsto_of_tendsto (((L a c).pow 2).add ((L b e).pow 2))
        (((((L a b).pow 2).add ((L b c).pow 2)).add ((L c e).pow 2)).add ((L e a).pow 2))
        (Eventually.of_forall fun n => (G n).quad _ _ _ _)
      busemann := fun p q p' q' r hr => le_of_tendsto_of_tendsto (L _ _)
        (((L p p').const_mul (1 - r)).add ((L q q').const_mul r))
        (Eventually.of_forall fun n => by
          simp only [hm n _ _ r hr]
          exact (G n).busemann _ _ _ _ r hr)
      geo := fun p q r hr s hs => tendsto_nhds_unique (L _ _) (((L p q).const_mul |r - s|).congr fun n => by
        rw [hm n p q r hr, hm n p q s hs, (G n).geo _ _ r hr s hs]) }
  exact ⟨Q, H, fun n q => q.1 n, fun x hx => ⟨⟨x, hx⟩, fun _ => rfl⟩, hm, L⟩

/-- The exact case passes to sequences whose diagonal defect tends to `0`. -/
theorem tendsto_of_defect {P : ℕ → Type} (hR : 0 < R)
    (hc : ∀ i j, pos (c i j) = !₂[if i then R else -R, if j then R else -R])
    (G : ∀ n, GeoSpace (P n)) (ι : ∀ n, Λ → P n) (h : ∀ n, Short pos c (G n) (ι n))
    (hd : ∀ n : ℕ, 4 * √2 * R - 1 / (n + 1) ≤
      (G n).d (ι n (c true true)) (ι n (c false false)) + (G n).d (ι n (c true false)) (ι n (c false true)))
    {a : E²} (ha : ∀ i, |a i| ≤ R) {p : Λ} (hp : ∀ i, |pos p i| ≤ R) :
    Tendsto (fun n => (G n).d (Φ (G n) (fun i j => ι n (c i j)) R a) (ι n p)) (hyperfilter ℕ)
      (𝓝 (dist a (pos p))) := by
  obtain ⟨Q, H, π, hsurj, hm, hlim⟩ := ultra G (fun n => ι n (c false false)) (hyperfilter ℕ)
  choose ι' hι using fun p => hsurj (fun n => ι n p) ⟨_, fun n => (h n).bound hR hc p⟩
  have short : Short pos c H ι' := fun p q hpq =>
    le_of_tendsto' (hlim _ _) fun n => by rw [hι, hι]; exact h n p q hpq
  have full : 4 * √2 * R - 0 ≤
      H.d (ι' (c true true)) (ι' (c false false)) + H.d (ι' (c true false)) (ι' (c false true)) :=
    le_of_tendsto_of_tendsto'
      (tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat.mono_left Nat.hyperfilter_le_atTop))
      ((hlim _ _).add (hlim _ _)) fun n => by simpa only [hι] using hd n
  rw [← short.dist_eq hR hc (by linarith) ha hp]
  refine (hlim _ _).congr fun n => ?_
  simp only [Φ, GeoSpace.S, hm n _ _ _ (uR_mem hR (ha 0)), hm n _ _ _ (uR_mem hR (ha 1)), hι]

/-- **The rigidity lemma** (release `distBound_156`), for every `GeoSpace`. -/
theorem rigidity [Fintype Λ] (pos : Λ → E²) (R κ : ℝ) (hR : 0 < R) (hκ : 0 < κ) (c : Bool → Bool → Λ)
    (hc : ∀ i j, pos (c i j) = !₂[if i then R else -R, if j then R else -R]) (hΛ : ∀ p i, |pos p i| ≤ R) :
    ∃ γ > 0, ∀ {P : Type} (G : GeoSpace P) (ι : Λ → P), Short pos c G ι →
      4 * √2 * R - γ ≤ G.d (ι (c true true)) (ι (c false false)) + G.d (ι (c true false)) (ι (c false true)) →
      ∃ Φ' : E² → P, (∀ a a' : E², (∀ i, |a i| ≤ R) → (∀ i, |a' i| ≤ R) →
          G.d (Φ' a) (Φ' a') ≤ |a 0 - a' 0| + |a 1 - a' 1|) ∧
        ∀ a : E², (∀ i, |a i| ≤ R) → ∀ p : Λ, |G.d (Φ' a) (ι p) - dist a (pos p)| ≤ κ := by
  suffices h : ∃ γ > 0, ∀ (P : Type) (G : GeoSpace P) (ι : Λ → P), Short pos c G ι →
      4 * √2 * R - γ ≤ G.d (ι (c true true)) (ι (c false false)) + G.d (ι (c true false)) (ι (c false true)) →
      ∀ a : E², (∀ i, |a i| ≤ R) → ∀ p : Λ,
        |G.d (Φ G (fun i j => ι (c i j)) R a) (ι p) - dist a (pos p)| ≤ κ by
    obtain ⟨γ, hγ, h⟩ := h
    exact ⟨γ, hγ, fun G ι hs hd => ⟨_, fun _ _ => hs.lip hR hc, h _ G ι hs hd⟩⟩
  by_contra! hbad
  choose P G ι hs hd a ha p hp using fun n : ℕ => hbad (1 / (n + 1)) (by positivity)
  obtain ⟨q, hq⟩ : ∃ q, ∀ᶠ n in hyperfilter ℕ, p n = q :=
    Ultrafilter.eventually_exists_iff.1 (.of_forall fun n => ⟨p n, rfl⟩)
  have coord : ∀ i, ∃ t ∈ Icc (-R) R, Tendsto (fun n => a n i) (hyperfilter ℕ) (𝓝 t) := fun i =>
    isCompact_Icc.ultrafilter_le_nhds ((hyperfilter ℕ).map fun n => a n i)
      (le_principal_iff.2 (mem_map.2 (Eventually.of_forall fun n => abs_le.1 (ha n i))))
  choose t ht hlim using coord
  let b : E² := WithLp.toLp 2 t
  have hb : ∀ i, |b i| ≤ R := fun i => abs_le.2 (ht i)
  have hab : Tendsto a (hyperfilter ℕ) (𝓝 b) :=
    ((PiLp.continuous_toLp 2 _).tendsto t).comp (tendsto_pi_nhds.2 hlim)
  have hl1 : Tendsto (fun n => |a n 0 - b 0| + |a n 1 - b 1|) (hyperfilter ℕ) (𝓝 0) := by
    simpa using ((hlim 0).sub_const (t 0)).abs.add ((hlim 1).sub_const (t 1)).abs
  have hlimb := (tendsto_of_defect hR hc G ι hs hd hb (hΛ q)).sub (hab.dist (tendsto_const_nhds (x := pos q)))
  have hsum := hl1.add hlimb.abs
  rw [sub_self, abs_zero, add_zero] at hsum
  obtain ⟨n, hn, hsmall⟩ := (hq.and (hsum.eventually (gt_mem_nhds hκ))).exists
  have hlip := (hs n).lip hR hc (ha n) hb
  have h₁ := (G n).d_tri (Φ (G n) (fun i j => ι n (c i j)) R (a n)) (Φ (G n) (fun i j => ι n (c i j)) R b) (ι n q)
  have h₂ := (G n).d_tri (Φ (G n) (fun i j => ι n (c i j)) R b) (Φ (G n) (fun i j => ι n (c i j)) R (a n)) (ι n q)
  rw [(G n).d_comm (Φ (G n) _ R b) (Φ (G n) _ R (a n))] at h₂
  have hpn := hp n
  rw [hn] at hpn
  refine hpn.not_ge (abs_le.2 ⟨?_, ?_⟩)
  · linarith [neg_abs_le ((G n).d (Φ (G n) (fun i j => ι n (c i j)) R b) (ι n q) - dist (a n) (pos q))]
  · linarith [le_abs_self ((G n).d (Φ (G n) (fun i j => ι n (c i j)) R b) (ι n q) - dist (a n) (pos q))]

end OwnAbc.Step10
