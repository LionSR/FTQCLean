/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Expander.QuantumTanner.Mixing
import FTQCLean.Classical.TensorCodes.RobustComplex

/-!
# The distance of quantum Tanner codes

We instantiate the abstract weight-reduction theorem `RobustComplex.Link.exists_reduce` on the
quadripartite left-right Cayley complex. The generator vertices are those of types `00` and `11`
(coded `(false, h)` and `(true, h)` in `Bool × G`), where the `X`-checks `C_A ⊗ C_B` live; the
check vertices are those of types `10` and `01`, where the local views of a word of `C_Z^⊥` lie
in `C_A ⊞ C_B`. The row `a` of the view at the `00` vertex `h` is the row `a` of the view at the
`10` vertex `a h`, its column `b` the column `b` at the `01` vertex `h b`; at the `11` vertex `k`
rows go to the `01` vertex `a⁻¹ k` and columns to the `10` vertex `k b⁻¹`.

## Main results

* `QuantumTanner.hammingNorm_sub_place`: adding a local generator changes the weight by the
  change of the local view.
* `QuantumTanner.link_compatible`: the views are glued along rows and columns.
* `QuantumTanner.sum_deg_le_of_card_le`, `QuantumTanner.sum_hammingNorm_pair_le`: the mixing
  hypotheses of the abstract theorem, from edge counts. They serve both this file and the dual
  side, where the two kinds of vertices are exchanged.
* `QuantumTanner.exists_reduce_of_views`: the reduction step for either side.
* `QuantumTanner.mem_C_X_of_mem_dual_C_Z`: **low-weight words of `C_Z^⊥` lie in `C_X`**, so the
  `Z`-distance of the quantum Tanner code is linear in its length under the Leverrier–Zémor
  hypotheses (Theorem 1 and Theorem 17).

## References

* A. Leverrier and G. Zémor, *Quantum Tanner codes*, FOCS 2022, arXiv:2202.13641, §4.
-/

open Finset LinearCode RobustComplex

namespace QuantumTanner

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {A B : Finset G}

/-! ### Local views and weights -/

omit [Group G] in
/-- The weight of a local view counts the nonzero squares at the vertex. -/
theorem hammingNorm_view {L : Sq A B → G} {s : G → A × B → Sq A B} (hs : IsChart L s) (h : G)
    (x : Sq A B → F2) : hammingNorm (view s h x) = #{q | L q = h ∧ x q ≠ 0} := by
  unfold hammingNorm view
  refine Finset.card_nbij' (s h) (fun q => (q.2.1, q.2.2)) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.coe_filter, Finset.mem_univ, true_and] at hp ⊢
    exact ⟨hs.label h p, hp⟩
  · intro q hq
    simp only [Finset.coe_filter, Finset.mem_univ, true_and] at hq
    refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)
    change x (s h (q.2.1, q.2.2)) ≠ 0
    rw [← hq.1, hs.eq q]
    exact hq.2
  · intro p _; exact hs.coords h p
  · intro q hq
    simp only [Finset.coe_filter, Finset.mem_univ, true_and] at hq
    rw [← hq.1]; exact hs.eq q

omit [Group G] in
/-- Summing the weights of the local views over a set of vertices of one type. -/
theorem sum_hammingNorm_view {L : Sq A B → G} {s : G → A × B → Sq A B} (hs : IsChart L s)
    (P : Finset G) (x : Sq A B → F2) :
    ∑ h ∈ P, hammingNorm (view s h x) = #{q | L q ∈ P ∧ x q ≠ 0} := by
  rw [Finset.card_eq_sum_card_fiberwise (f := L) (t := P)
    (fun q hq => (Finset.mem_filter.1 hq).2.1)]
  refine Finset.sum_congr rfl fun h hh => ?_
  rw [hammingNorm_view hs, Finset.filter_filter]
  congr 1
  ext q
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨⟨h1 ▸ hh, h2⟩, h1⟩
  · rintro ⟨⟨_, h2⟩, h1⟩; exact ⟨h1, h2⟩

omit [Group G] [DecidableEq G] in
/-- Every square lies at exactly one vertex of each type: the view weights sum to the weight. -/
theorem sum_univ_hammingNorm_view {L : Sq A B → G} {s : G → A × B → Sq A B} (hs : IsChart L s)
    (x : Sq A B → F2) : ∑ h, hammingNorm (view s h x) = hammingNorm x := by
  classical
  rw [sum_hammingNorm_view hs]
  simp [hammingNorm]

omit [Group G] in
/-- **Adding a local generator** changes the weight by the change of the local view:
`|x - place h c| + |x_h| = |x| + |x_h - c|`. -/
theorem hammingNorm_sub_place {L : Sq A B → G} {s : G → A × B → Sq A B} (hs : IsChart L s)
    (h : G) (x : Sq A B → F2) (c : A × B → F2) :
    hammingNorm (x - place L h c) + hammingNorm (view s h x) =
      hammingNorm x + hammingNorm (view s h x - c) := by
  have hv : view s h (x - place L h c) = view s h x - c := by
    funext p
    simp only [view, Pi.sub_apply, place_apply, hs.label h p, ↓reduceIte, hs.coords h p]
  have split : ∀ y : Sq A B → F2, hammingNorm y =
      #{q | L q = h ∧ y q ≠ 0} + #{q | ¬L q = h ∧ y q ≠ 0} := by
    intro y
    unfold hammingNorm
    rw [← Finset.card_filter_add_card_filter_not (fun q => L q = h)]
    simp only [Finset.filter_filter, and_comm]
  have hoff : #{q | ¬L q = h ∧ (x - place L h c) q ≠ 0} = #{q | ¬L q = h ∧ x q ≠ 0} := by
    congr 1
    refine Finset.filter_congr fun q _ => ?_
    simp only [Pi.sub_apply, place_apply]
    by_cases hq : L q = h
    · simp [hq]
    · simp [hq]
  rw [split (x - place L h c), split x, hoff, ← hammingNorm_view hs, ← hammingNorm_view hs, hv]
  ring

/-! ### The link between generator and check vertices -/

/-- The local view at a generator vertex: type `00` for `false`, type `11` for `true`. -/
def genView (x : Sq A B → F2) (t : Bool × G) : A × B → F2 :=
  bif t.1 then view sq11 t.2 x else view sq00 t.2 x

/-- The local view at a check vertex: type `10` for `false`, type `01` for `true`. -/
def chkView (x : Sq A B → F2) (v : Bool × G) : A × B → F2 :=
  bif v.1 then view sq01 v.2 x else view sq10 v.2 x

variable (A B) in
/-- The gluing of the left-right Cayley complex. -/
def link : Link A B (Bool × G) (Bool × G) where
  rN t a := bif t.1 then (true, (a : G)⁻¹ * t.2) else (false, (a : G) * t.2)
  cN t b := bif t.1 then (false, t.2 * (b : G)⁻¹) else (true, t.2 * (b : G))
  rB v a := bif v.1 then (true, (a : G) * v.2) else (false, (a : G)⁻¹ * v.2)
  cB v b := bif v.1 then (false, v.2 * (b : G)⁻¹) else (true, v.2 * (b : G))
  rN_rB := by rintro ⟨_ | _, h⟩ a <;> simp
  cN_cB := by rintro ⟨_ | _, h⟩ b <;> simp

omit [Fintype G] [DecidableEq G] in
theorem link_compatible (x : Sq A B → F2) : (link A B).Compatible (genView x) (chkView x) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨_ | _, h⟩ a b <;> simp [genView, chkView, link, view, sq00, sq10, sq01, sq11]
  · rintro ⟨_ | _, h⟩ a b <;> simp [genView, chkView, link, view, sq00, sq10, sq01, sq11,
      mul_assoc]

/-! ### Splitting vertex sets by type -/

omit [Group G] in
/-- The slice of a set of typed vertices at one type. -/
def sl (T : Finset (Bool × G)) (i : Bool) : Finset G := {h | (i, h) ∈ T}

omit [Group G] in
theorem sum_split {M : Type*} [AddCommMonoid M] (f : Bool × G → M) (T : Finset (Bool × G)) :
    ∑ t ∈ T, f t = ∑ h ∈ sl T false, f (false, h) + ∑ h ∈ sl T true, f (true, h) := by
  rw [← Finset.univ_inter T, ← Finset.sum_ite_mem, Fintype.sum_prod_type, Fintype.sum_bool,
    add_comm]
  simp only [sl, Finset.sum_filter, Finset.univ_inter]

omit [Group G] in
theorem card_split (T : Finset (Bool × G)) :
    (T.card : ℝ) = (sl T false).card + (sl T true).card := by
  have := sum_split (fun _ => (1 : ℝ)) T
  simpa using this

omit [Group G] in
theorem sum_card_eq_card_prod {α : Type*} [Fintype α] (P : Finset G) (R : G → α → Prop)
    [∀ h a, Decidable (R h a)] :
    ∑ h ∈ P, #{a | R h a} = #{e : G × α | e.1 ∈ P ∧ R e.1 e.2} := by
  classical
  have := RobustComplex.Link.card_filter_prod (fun (h : G) (a : α) => h ∈ P ∧ R h a)
  rw [this, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ P)]
  have h2 : ∑ h ∈ Finset.univ.filter (fun h => ¬h ∈ P), #{a | h ∈ P ∧ R h a} = 0 :=
    Finset.sum_eq_zero fun h hh => by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun _ _ hR => (Finset.mem_filter.1 hh).2 hR.1
  rw [h2, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
  refine Finset.sum_congr rfl fun h hh => ?_
  congr 1
  exact Finset.filter_congr fun a _ => by simp [hh]

/-! ### The mixing hypotheses -/

omit [Group G] [Fintype G] [DecidableEq G] in
/-- `√(ab) + √(ac) + √(dc) + √(db) ≤ 2 √((b + c)(a + d))`. -/
theorem four_sqrt_le {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    √(a * b) + √(a * c) + √(d * c) + √(d * b) ≤ 2 * √((b + c) * (a + d)) := by
  rw [Real.sqrt_mul ha, Real.sqrt_mul ha, Real.sqrt_mul hd, Real.sqrt_mul hd]
  set p := √a + √d
  set q := √b + √c
  have hp : p ^ 2 ≤ 2 * (a + d) := by
    have h1 := Real.sq_sqrt ha
    have h2 := Real.sq_sqrt hd
    nlinarith [sq_nonneg (√a - √d)]
  have hq : q ^ 2 ≤ 2 * (b + c) := by
    have h1 := Real.sq_sqrt hb
    have h2 := Real.sq_sqrt hc
    nlinarith [sq_nonneg (√b - √c)]
  have hpq : 0 ≤ p * q := by positivity
  have e : √a * √b + √a * √c + √d * √c + √d * √b = p * q := by ring
  rw [e]
  have h4 : (p * q) ^ 2 ≤ (2 * √((b + c) * (a + d))) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    have := mul_le_mul hp hq (sq_nonneg _) (by positivity)
    nlinarith
  exact (pow_le_pow_iff_left₀ hpq (by positivity) two_ne_zero).1 h4

/-- **Mixing between generator and check vertices**, from the four edge counts of a link whose rows
join vertices of the same kind and whose columns exchange the two kinds. -/
theorem sum_deg_le_of_card_le (L : Link A B (Bool × G) (Bool × G)) {Δ : ℕ} {lam : ℝ}
    (hΔA : A.card ≤ Δ) (hΔB : B.card ≤ Δ) (hlam : 0 ≤ lam) (S T : Finset (Bool × G))
    (hr : ∀ i, (#{e : G × A | e.1 ∈ sl T i ∧ L.rN (i, e.1) e.2 ∈ S} : ℝ) ≤
      A.card * #(sl T i) * #(sl S i) / Fintype.card G + lam * √(#(sl T i) * #(sl S i)))
    (hc : ∀ i, (#{e : G × B | e.1 ∈ sl T i ∧ L.cN (i, e.1) e.2 ∈ S} : ℝ) ≤
      B.card * #(sl T i) * #(sl S !i) / Fintype.card G + lam * √(#(sl T i) * #(sl S !i))) :
    (∑ t ∈ T, L.deg S t : ℝ) ≤
      Δ / Fintype.card G * S.card * T.card + 2 * lam * √(S.card * T.card) := by
  rw [← Nat.cast_sum, sum_split]
  simp only [Link.deg, Finset.sum_add_distrib, sum_card_eq_card_prod]
  push_cast
  have h1 := hr false
  have h2 := hc false
  have h3 := hr true
  have h4 := hc true
  simp only [Bool.not_false, Bool.not_true] at h2 h4
  rw [card_split S, card_split T]
  set t0 : ℝ := ((sl T false).card : ℝ)
  set t1 : ℝ := ((sl T true).card : ℝ)
  set s0 : ℝ := ((sl S false).card : ℝ)
  set s1 : ℝ := ((sl S true).card : ℝ)
  have hG : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hsq := four_sqrt_le (a := t0) (b := s0) (c := s1) (d := t1) (by positivity)
    (by positivity) (by positivity) (by positivity)
  have hmean : (A.card : ℝ) * t0 * s0 / Fintype.card G + B.card * t0 * s1 / Fintype.card G +
      A.card * t1 * s1 / Fintype.card G + B.card * t1 * s0 / Fintype.card G ≤
      Δ / Fintype.card G * (s0 + s1) * (t0 + t1) := by
    have hA' : (A.card : ℝ) ≤ Δ := by exact_mod_cast hΔA
    have hB' : (B.card : ℝ) ≤ Δ := by exact_mod_cast hΔB
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, ← add_div, ← add_div]
    refine div_le_div_of_nonneg_right ?_ hG.le
    have : 0 ≤ t0 * s0 := by positivity
    have : 0 ≤ t0 * s1 := by positivity
    have : 0 ≤ t1 * s1 := by positivity
    have : 0 ≤ t1 * s0 := by positivity
    nlinarith
  nlinarith

/-- Mixing between generator and check vertices of the left-right Cayley complex. -/
theorem sum_deg_le {Δ : ℕ} {lam : ℝ} (hΔA : A.card ≤ Δ) (hΔB : B.card ≤ Δ) (hlam : 0 ≤ lam)
    (hA : ∀ w : G → ℝ, ∑ g, w g = 0 → ∑ g, leftOp A w g ^ 2 ≤ lam ^ 2 * ∑ g, w g ^ 2)
    (hB : ∀ v : G → ℝ, ∑ g, v g = 0 → ∑ g, rightOp B v g ^ 2 ≤ lam ^ 2 * ∑ g, v g ^ 2)
    (S T : Finset (Bool × G)) :
    (∑ t ∈ T, (link A B).deg S t : ℝ) ≤
      Δ / Fintype.card G * S.card * T.card + 2 * lam * √(S.card * T.card) := by
  refine sum_deg_le_of_card_le _ hΔA hΔB hlam S T ?_ ?_ <;> rintro (_ | _)
  · simpa [link, sl] using card_rowL_le hlam hA (sl T false) (sl S false)
  · simpa [link, sl] using card_rowR_le hlam hA (sl T true) (sl S true)
  · simpa [link, sl] using card_colL_le hlam hB (sl T false) (sl S true)
  · simpa [link, sl] using card_colR_le hlam hB (sl T true) (sl S false)

omit [Group G] [Fintype G] [DecidableEq G] in
/-- `√(p₀ q₁) + √(q₀ p₁) ≤ √((p₀ + p₁)(q₀ + q₁))`. -/
theorem two_sqrt_le {p₀ p₁ q₀ q₁ : ℝ} (hp₀ : 0 ≤ p₀) (hp₁ : 0 ≤ p₁) (hq₀ : 0 ≤ q₀)
    (hq₁ : 0 ≤ q₁) : √(p₀ * q₁) + √(q₀ * p₁) ≤ √((p₀ + p₁) * (q₀ + q₁)) := by
  rw [Real.sqrt_mul hp₀, Real.sqrt_mul hq₀]
  have h1 := Real.sq_sqrt hp₀
  have h2 := Real.sq_sqrt hp₁
  have h3 := Real.sq_sqrt hq₀
  have h4 := Real.sq_sqrt hq₁
  have hl : 0 ≤ √p₀ * √q₁ + √q₀ * √p₁ := by positivity
  have h5 : (√p₀ * √q₁ + √q₀ * √p₁) ^ 2 ≤ (√((p₀ + p₁) * (q₀ + q₁))) ^ 2 := by
    rw [Real.sq_sqrt (by positivity)]
    nlinarith [sq_nonneg (√p₀ * √q₀ - √p₁ * √q₁)]
  exact (pow_le_pow_iff_left₀ hl (by positivity) two_ne_zero).1 h5

omit [Group G] [DecidableEq G] in
/-- The local views at the vertices of two types carry twice the weight. -/
theorem sum_hammingNorm_pair {L : Bool → Sq A B → G} {s : Bool → G → A × B → Sq A B}
    (hs : ∀ i, IsChart (L i) (s i)) {x : Sq A B → F2} {Y : Bool × G → A × B → F2}
    (hY : ∀ i h, Y (i, h) = view (s i) h x) : ∑ v, hammingNorm (Y v) = 2 * hammingNorm x := by
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [hY]
  rw [sum_univ_hammingNorm_view (hs _), sum_univ_hammingNorm_view (hs _)]
  ring

omit [DecidableEq G] in
/-- **Mixing among the vertices of two diagonal types**: when the views vanish outside `Q`, the
weight carried by the vertices of `P` is controlled by the square graph. -/
theorem sum_hammingNorm_pair_le [DecidableEq G] {L : Bool → Sq A B → G}
    {s : Bool → G → A × B → Sq A B} (hs : ∀ i, IsChart (L i) (s i)) {Δ : ℕ} {lam : ℝ}
    (hΔA : A.card ≤ Δ) (hΔB : B.card ≤ Δ) (hlam : 0 ≤ lam)
    (hsq : ∀ P Q : Finset G, (#{q : Sq A B | L false q ∈ P ∧ L true q ∈ Q} : ℝ) ≤
      A.card * B.card * P.card * Q.card / Fintype.card G + lam * lam * √(P.card * Q.card))
    {x : Sq A B → F2} {Y : Bool × G → A × B → F2} (hY : ∀ i h, Y (i, h) = view (s i) h x)
    (P Q : Finset (Bool × G)) (hQ : ∀ v ∉ Q, Y v = 0) :
    (∑ v ∈ P, hammingNorm (Y v) : ℝ) ≤
      (Δ : ℝ) ^ 2 / Fintype.card G * P.card * Q.card + lam ^ 2 * √(P.card * Q.card) := by
  -- nonzero squares at `P` see vertices of `Q`
  have hmem : ∀ i q, x q ≠ 0 → L i q ∈ sl Q i := fun i q hq => by
    simp only [sl, Finset.mem_filter, Finset.mem_univ, true_and]
    by_contra hn
    have := congrFun ((hY i (L i q)).symm.trans (hQ _ hn)) (q.2.1, q.2.2)
    simp only [view, (hs i).eq q, Pi.zero_apply] at this
    exact hq this
  have e1 : #{q | L false q ∈ sl P false ∧ x q ≠ 0} ≤
      #{q | L false q ∈ sl P false ∧ L true q ∈ sl Q true} :=
    Finset.card_le_card fun q hq => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      exact ⟨hq.1, hmem _ q hq.2⟩
  have e2 : #{q | L true q ∈ sl P true ∧ x q ≠ 0} ≤
      #{q | L false q ∈ sl Q false ∧ L true q ∈ sl P true} :=
    Finset.card_le_card fun q hq => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      exact ⟨hmem _ q hq.2, hq.1⟩
  rw [← Nat.cast_sum, sum_split]
  simp only [hY]
  rw [sum_hammingNorm_view (hs _), sum_hammingNorm_view (hs _)]
  have m1 := hsq (sl P false) (sl Q true)
  have m2 := hsq (sl Q false) (sl P true)
  rify at e1 e2
  push_cast
  rw [card_split P, card_split Q]
  set p₀ : ℝ := ((sl P false).card : ℝ)
  set p₁ : ℝ := ((sl P true).card : ℝ)
  set q₀ : ℝ := ((sl Q false).card : ℝ)
  set q₁ : ℝ := ((sl Q true).card : ℝ)
  have hG : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hsq := two_sqrt_le (p₀ := p₀) (p₁ := p₁) (q₀ := q₀) (q₁ := q₁) (by positivity)
    (by positivity) (by positivity) (by positivity)
  have hAB : (A.card : ℝ) * B.card ≤ (Δ : ℝ) ^ 2 := by
    have hA' : (A.card : ℝ) ≤ Δ := by exact_mod_cast hΔA
    have hB' : (B.card : ℝ) ≤ Δ := by exact_mod_cast hΔB
    nlinarith [(Nat.cast_nonneg A.card : (0 : ℝ) ≤ A.card),
      (Nat.cast_nonneg B.card : (0 : ℝ) ≤ B.card)]
  have hmean : (A.card : ℝ) * B.card * p₀ * q₁ / Fintype.card G +
      A.card * B.card * q₀ * p₁ / Fintype.card G ≤
      (Δ : ℝ) ^ 2 / Fintype.card G * (p₀ + p₁) * (q₀ + q₁) := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
    refine div_le_div_of_nonneg_right ?_ hG.le
    have : 0 ≤ p₀ * q₁ := by positivity
    have : 0 ≤ q₀ * p₁ := by positivity
    have : 0 ≤ p₀ * q₀ := by positivity
    have : 0 ≤ p₁ * q₁ := by positivity
    nlinarith
  have hl2 : 0 ≤ lam * lam := mul_nonneg hlam hlam
  have : lam * lam * (√(p₀ * q₁) + √(q₀ * p₁)) ≤ lam * lam * √((p₀ + p₁) * (q₀ + q₁)) :=
    mul_le_mul_of_nonneg_left hsq hl2
  nlinarith

/-! ### The distance theorem -/

variable {CA : LinearCode F2 A} {CB : LinearCode F2 B}

theorem place_mem_C_X_00 {c : A × B → F2} (hc : c ∈ productCode CA CB) (h : G) :
    place (L00 A B) h c ∈ (code CA CB).C_X := by
  refine ⟨(Pi.single h ⟨c, hc⟩, 0), ?_⟩
  rw [checkMap_apply, Finset.sum_eq_single h (fun h' _ hh' => by simp [Pi.single_eq_of_ne hh'])
    (by simp)]
  simp

theorem place_mem_C_X_11 {c : A × B → F2} (hc : c ∈ productCode CA CB) (h : G) :
    place (L11 A B) h c ∈ (code CA CB).C_X := by
  refine ⟨(0, Pi.single h ⟨c, hc⟩), ?_⟩
  rw [checkMap_apply, Finset.sum_eq_single (s := Finset.univ) (f := fun h' =>
      place (L11 A B) h' ((Pi.single h ⟨c, hc⟩ : G → productCode CA CB) h' :
        A × B → F2)) h (fun h' _ hh' => by simp [Pi.single_eq_of_ne hh']) (by simp)]
  simp

omit [Group G] in
/-- Adding local generators one by one: if every nonzero `x ∈ D` of weight at most `W` has a local
view that a generator in `C ≤ D` makes lighter, then all these `x` lie in `C`. -/
theorem mem_of_reduce {L : Bool → Sq A B → G} {s : Bool → G → A × B → Sq A B}
    (hs : ∀ i, IsChart (L i) (s i)) {C D : Submodule F2 (Sq A B → F2)} (hCD : C ≤ D) {W : ℕ}
    (hred : ∀ x ∈ D, x ≠ 0 → hammingNorm x ≤ W → ∃ i h c, place (L i) h c ∈ C ∧
      hammingNorm (view (s i) h x - c) < hammingNorm (view (s i) h x))
    {x : Sq A B → F2} (hx : x ∈ D) (hxW : hammingNorm x ≤ W) : x ∈ C := by
  induction hn : hammingNorm x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
  by_cases hx0 : x = 0
  · rw [hx0]; exact Submodule.zero_mem _
  obtain ⟨i, h, c, hc, hlt⟩ := hred x hx hx0 hxW
  have hw := hammingNorm_sub_place (hs i) h x c
  have hmem := ih _ (by omega) (Submodule.sub_mem _ hx (hCD hc)) (by omega) rfl
  simpa using Submodule.add_mem _ hmem hc

theorem two_mul_div_mul_le {K N d W m g : ℕ} (hd : 0 < d) (hg : 0 < g) (hN : N * d ≤ 2 * W)
    (hW : 4 * K * W ≤ m * d * g) : 2 * ((K : ℝ) / g) * N ≤ m := by
  have h : 2 * K * N ≤ m * g := Nat.le_of_mul_le_mul_right
    (by linarith [Nat.mul_le_mul_left (2 * K) hN]) hd
  rw [show 2 * ((K : ℝ) / g) * N = 2 * K * N / g by ring, div_le_iff₀ (by exact_mod_cast hg)]
  exact_mod_cast h

section

/- The Leverrier–Zémor hypotheses. `Cay(G, A)` and `Cay(G, B)` are spectral expanders with constant
`λ`, and `|A|, |B| ≤ Δ`. The local codes have distance at least `d`, and `C_A ⊞ C_B` is `w`-robust
and resistant to puncturing. The inequalities on the parameters hold for `W = Θ(|G|)` and large `Δ`
when `λ = O(√Δ)`, `d = Θ(Δ)` and `w = Δ^{3/2 - ε}`. -/
variable {Δ d w κ d₁ d' w' m₀ W : ℕ} {lam : ℝ}
  (hΔA : A.card ≤ Δ) (hΔB : B.card ≤ Δ) (hlam : 0 ≤ lam)
  (hA : ∀ v : G → ℝ, ∑ g, v g = 0 → ∑ g, leftOp A v g ^ 2 ≤ lam ^ 2 * ∑ g, v g ^ 2)
  (hB : ∀ v : G → ℝ, ∑ g, v g = 0 → ∑ g, rightOp B v g ^ 2 ≤ lam ^ 2 * ∑ g, v g ^ 2)
  (hdA : ∀ a ∈ CA, a ≠ 0 → d ≤ hammingNorm a) (hdB : ∀ b ∈ CB, b ≠ 0 → d ≤ hammingNorm b)
  (hrob : IsRobust CA CB d d w) (hκ : ∀ m, m * d ≤ w → m ≤ κ) (hκd : κ < d)
  (hpunct : ∀ (A' : Finset A) (B' : Finset B), A'ᶜ.card + B'ᶜ.card ≤ d₁ →
    IsRobust (CA.puncture A') (CB.puncture B') d' d' w')
  (hd' : 0 < d') (hd'd : d' + d₁ ≤ d) (hw' : 2 * w' ≤ d' * d')
  (hκw' : (A.card + B.card) * κ ≤ w')
  (hdec : 3 * ((A.card + B.card) * κ) + 2 * (d₁ * (A.card + B.card)) < m₀ * (d - κ))
  (hw0 : 0 < w)
  (hC1 : 4 * Δ * W ≤ (d - κ) * d * Fintype.card G)
  (hC2 : 4 * Δ ^ 2 * W ≤ w * d * Fintype.card G)
  (hC3 : 16 * lam ^ 4 ≤ (w : ℝ) ^ 2)
  (hC4 : 64 * m₀ * lam ^ 2 ≤ ((d - κ : ℕ) : ℝ) ^ 2)
  (hC5 : 2 * ((A.card + B.card : ℕ) : ℝ) * (32 * lam ^ 6 + 16 * lam ^ 4 * w) <
    (d₁ + 1) * (w : ℝ) ^ 2 * ((d - κ : ℕ) : ℝ))

include hΔA hΔB hlam hA hB hdA hdB hrob hκ hκd hpunct hd' hd'd hw' hκw' hdec hw0 hC1
  hC2 hC3 hC4 hC5

omit hΔA hΔB hA hB in
/-- **The reduction step** of the distance proof, for either side of the code. Let the views `X`
and `Y` of a nonzero word `x` of weight at most `W` be glued by a link with the two mixing
properties, with every `Y v` in `C_A ⊞ C_B`. Then some `X t` can be brought strictly closer to
`C_A ⊗ C_B`. -/
theorem exists_reduce_of_views {L : Link A B (Bool × G) (Bool × G)} {x : Sq A B → F2}
    {X Y : Bool × G → A × B → F2} (hXY : L.Compatible X Y)
    (hdeg : ∀ S T : Finset (Bool × G), (∑ t ∈ T, L.deg S t : ℝ) ≤
      Δ / Fintype.card G * S.card * T.card + 2 * lam * √(S.card * T.card))
    (hmix : ∀ P Q : Finset (Bool × G), (∀ v ∉ Q, Y v = 0) → (∑ v ∈ P, hammingNorm (Y v) : ℝ) ≤
      (Δ : ℝ) ^ 2 / Fintype.card G * P.card * Q.card + lam ^ 2 * √(P.card * Q.card))
    (hsum : ∑ v, hammingNorm (Y v) = 2 * hammingNorm x) (hY : ∀ v, Y v ∈ dualTensor CA CB)
    (hx0 : x ≠ 0) (hxW : hammingNorm x ≤ W) :
    ∃ t, ∃ c ∈ productCode CA CB, hammingNorm (X t - c) < hammingNorm (X t) := by
  have hne : ∃ v, Y v ≠ 0 := by
    by_contra! h
    have : 0 < hammingNorm x := hammingNorm_pos_iff.2 hx0
    simp only [h, hammingNorm_zero, Finset.sum_const_zero] at hsum
    omega
  have hd0 : 0 < d := by omega
  have hG : 0 < Fintype.card G := Fintype.card_pos
  -- few check views are nonzero
  have hScard : #{v | Y v ≠ 0} * d ≤ 2 * W := by
    calc #{v | Y v ≠ 0} * d = #{v | Y v ≠ 0} • d := by rw [smul_eq_mul]
      _ ≤ ∑ v ∈ {v | Y v ≠ 0}, hammingNorm (Y v) :=
          Finset.card_nsmul_le_sum _ _ _ fun v hv => by
            have := min_le_hammingNorm_of_mem_dualTensor hdA hdB (hY v)
              (Finset.mem_filter.1 hv).2
            rwa [min_self] at this
      _ ≤ ∑ v, hammingNorm (Y v) := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      _ ≤ 2 * W := by omega
  exact Link.exists_reduce (μ := (Δ : ℝ) / Fintype.card G) (lam := 2 * lam)
    (μQ := (Δ : ℝ) ^ 2 / Fintype.card G) (lamQ := lam ^ 2) hXY hdA hdB hrob hκ hκd hpunct hd' hd'd
    hw' (by simpa [Fintype.card_coe] using hκw') (by simpa [Fintype.card_coe] using hdec) hw0
    (by positivity) (by positivity) (by positivity) hdeg hmix hY
    (two_mul_div_mul_le hd0 hG hScard hC1)
    (by exact_mod_cast two_mul_div_mul_le hd0 hG hScard hC2) (by rwa [← pow_mul])
    (by linarith) (by rw [Fintype.card_coe, Fintype.card_coe]; linarith) hne

/-- **The reduction step** for `C_Z^⊥`: a nonzero word of weight at most `W` has a generator vertex
whose local view can be brought strictly closer to `C_A ⊗ C_B`. -/
theorem exists_reduce_genView {x : Sq A B → F2} (hx : x ∈ (code CA CB).C_Z.dual) (hx0 : x ≠ 0)
    (hxW : hammingNorm x ≤ W) :
    ∃ t, ∃ c ∈ productCode CA CB, hammingNorm (genView x t - c) < hammingNorm (genView x t) := by
  have hs : ∀ i, IsChart (bif i then L01 A B else L10 A B) (bif i then sq01 else sq10) := by
    rintro (_ | _)
    exacts [isChart_10, isChart_01]
  have hY : ∀ i h, chkView x (i, h) = view (bif i then sq01 else sq10) h x := by
    rintro (_ | _) h <;> rfl
  refine exists_reduce_of_views hlam hdA hdB hrob hκ hκd hpunct hd' hd'd hw' hκw' hdec hw0 hC1 hC2
    hC3 hC4 hC5
    (link_compatible x) (sum_deg_le hΔA hΔB hlam hA hB)
    (sum_hammingNorm_pair_le hs hΔA hΔB hlam (card_square_le hlam hlam hA hB) hY)
    (sum_hammingNorm_pair hs hY) ?_ hx0 hxW
  rintro ⟨_ | _, h⟩
  exacts [((mem_dual_C_Z_iff x).1 hx h).1, ((mem_dual_C_Z_iff x).1 hx h).2]

/-- **Distance of quantum Tanner codes** (Leverrier–Zémor, Theorems 1 and 17, `Z`-side): under the
Leverrier–Zémor hypotheses, every word of `C_Z^⊥` of weight at most `W` lies in `C_X`, so the
`Z`-distance is larger than `W`. -/
theorem mem_C_X_of_mem_dual_C_Z {x : Sq A B → F2} (hx : x ∈ (code CA CB).C_Z.dual)
    (hxW : hammingNorm x ≤ W) : x ∈ (code CA CB).C_X := by
  refine mem_of_reduce (L := fun i => bif i then L11 A B else L00 A B)
    (s := fun i => bif i then sq11 else sq00) ?_ (fun _ h => (code CA CB).orth h)
    (fun x hx hx0 hxW => ?_) hx hxW
  · rintro (_ | _)
    exacts [isChart_00, isChart_11]
  · obtain ⟨⟨_ | _, h⟩, c, hc, hlt⟩ := exists_reduce_genView hΔA hΔB hlam hA hB hdA hdB hrob
      hκ hκd hpunct hd' hd'd hw' hκw' hdec hw0 hC1 hC2 hC3 hC4 hC5 hx hx0 hxW
    exacts [⟨false, h, c, place_mem_C_X_00 hc h, hlt⟩, ⟨true, h, c, place_mem_C_X_11 hc h, hlt⟩]

end

end QuantumTanner
