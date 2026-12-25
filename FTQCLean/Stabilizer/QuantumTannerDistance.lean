/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.QuantumTannerMixing
import FTQCLean.Classical.RobustComplex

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
* `QuantumTanner.sum_deg_le`, `QuantumTanner.sum_hammingNorm_chkView_le`: the mixing
  hypotheses of the abstract theorem, from spectral bounds on `Cay(G, A)` and `Cay(G, B)`.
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

/-- The four edge counts making up the degree sum. -/
theorem sum_deg_eq (S T : Finset (Bool × G)) :
    ∑ t ∈ T, (link A B).deg S t =
      #{e : G × A | e.1 ∈ sl T false ∧ (e.2 : G) * e.1 ∈ sl S false} +
      #{e : G × B | e.1 ∈ sl T false ∧ e.1 * (e.2 : G) ∈ sl S true} +
      (#{e : G × A | e.1 ∈ sl T true ∧ (e.2 : G)⁻¹ * e.1 ∈ sl S true} +
      #{e : G × B | e.1 ∈ sl T true ∧ e.1 * (e.2 : G)⁻¹ ∈ sl S false}) := by
  have h0 : ∀ h, (link A B).deg S (false, h) =
      #{a : A | (a : G) * h ∈ sl S false} + #{b : B | h * (b : G) ∈ sl S true} := by
    intro h
    unfold Link.deg
    congr 1 <;> congr 1 <;> exact Finset.filter_congr fun a _ => by simp [link, sl]
  have h1 : ∀ k, (link A B).deg S (true, k) =
      #{a : A | (a : G)⁻¹ * k ∈ sl S true} + #{b : B | k * (b : G)⁻¹ ∈ sl S false} := by
    intro k
    unfold Link.deg
    congr 1 <;> congr 1 <;> exact Finset.filter_congr fun a _ => by simp [link, sl]
  rw [sum_split]
  simp only [h0, h1, Finset.sum_add_distrib]
  rw [sum_card_eq_card_prod, sum_card_eq_card_prod, sum_card_eq_card_prod,
    sum_card_eq_card_prod]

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

/-- **Mixing between generator and check vertices.** -/
theorem sum_deg_le {Δ : ℕ} {lam : ℝ} (hΔA : A.card ≤ Δ) (hΔB : B.card ≤ Δ) (hlam : 0 ≤ lam)
    (hA : ∀ w : G → ℝ, ∑ g, w g = 0 → ∑ g, leftOp A w g ^ 2 ≤ lam ^ 2 * ∑ g, w g ^ 2)
    (hB : ∀ v : G → ℝ, ∑ g, v g = 0 → ∑ g, rightOp B v g ^ 2 ≤ lam ^ 2 * ∑ g, v g ^ 2)
    (S T : Finset (Bool × G)) :
    (∑ t ∈ T, (link A B).deg S t : ℝ) ≤
      Δ / Fintype.card G * S.card * T.card + 2 * lam * √(S.card * T.card) := by
  have hId := sum_deg_eq (A := A) (B := B) S T
  have hcast : (∑ t ∈ T, ((link A B).deg S t : ℝ)) =
      ((∑ t ∈ T, (link A B).deg S t : ℕ) : ℝ) := by push_cast; rfl
  rw [hcast, hId]
  push_cast
  have h1 := card_rowL_le hlam hA (sl T false) (sl S false)
  have h2 := card_colL_le hlam hB (sl T false) (sl S true)
  have h3 := card_rowR_le hlam hA (sl T true) (sl S true)
  have h4 := card_colR_le hlam hB (sl T true) (sl S false)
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

omit [Fintype G] [DecidableEq G] in
theorem view_sq01_L01 (x : Sq A B → F2) (q : Sq A B) :
    view sq01 (L01 A B q) x (q.2.1, q.2.2) = x q := by
  simp only [view]; rw [isChart_01.eq q]

omit [Fintype G] [DecidableEq G] in
theorem view_sq10_L10 (x : Sq A B → F2) (q : Sq A B) :
    view sq10 (L10 A B q) x (q.2.1, q.2.2) = x q := by
  simp only [view]; rw [isChart_10.eq q]

omit [DecidableEq G] in
/-- **Mixing among check vertices**: the weight carried by check vertices of `P` is controlled
by the square graph, when the views vanish outside `Q`. -/
theorem sum_hammingNorm_chkView_le {Δ : ℕ} {lam : ℝ} (hΔA : A.card ≤ Δ) (hΔB : B.card ≤ Δ)
    (hlam : 0 ≤ lam)
    (hA : ∀ w : G → ℝ, ∑ g, w g = 0 → ∑ g, leftOp A w g ^ 2 ≤ lam ^ 2 * ∑ g, w g ^ 2)
    (hB : ∀ v : G → ℝ, ∑ g, v g = 0 → ∑ g, rightOp B v g ^ 2 ≤ lam ^ 2 * ∑ g, v g ^ 2)
    (x : Sq A B → F2) (P Q : Finset (Bool × G)) (hQ : ∀ v ∉ Q, chkView x v = 0) :
    (∑ v ∈ P, hammingNorm (chkView x v) : ℝ) ≤
      (Δ : ℝ) ^ 2 / Fintype.card G * P.card * Q.card + lam ^ 2 * √(P.card * Q.card) := by
  classical
  have hcast : (∑ v ∈ P, (hammingNorm (chkView x v) : ℝ)) =
      ((∑ v ∈ P, hammingNorm (chkView x v) : ℕ) : ℝ) := by push_cast; rfl
  rw [hcast, sum_split]
  simp only [chkView, Bool.cond_false, Bool.cond_true]
  rw [sum_hammingNorm_view isChart_10, sum_hammingNorm_view isChart_01]
  -- nonzero squares at `P` see check vertices of `Q`
  have e1 : #{q | L10 A B q ∈ sl P false ∧ x q ≠ 0} ≤
      #{q | L10 A B q ∈ sl P false ∧ L01 A B q ∈ sl Q true} := by
    refine Finset.card_le_card fun q hq => ?_
    obtain ⟨h1, h2⟩ := (Finset.mem_filter.1 hq).2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, ?_⟩
    simp only [sl, Finset.mem_filter, Finset.mem_univ, true_and]
    by_contra hn
    have := congrFun (hQ _ hn) (q.2.1, q.2.2)
    simp only [chkView, Bool.cond_true, Pi.zero_apply] at this
    rw [view_sq01_L01] at this
    exact h2 this
  have e2 : #{q | L01 A B q ∈ sl P true ∧ x q ≠ 0} ≤
      #{q | L10 A B q ∈ sl Q false ∧ L01 A B q ∈ sl P true} := by
    refine Finset.card_le_card fun q hq => ?_
    obtain ⟨h1, h2⟩ := (Finset.mem_filter.1 hq).2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, h1⟩
    simp only [sl, Finset.mem_filter, Finset.mem_univ, true_and]
    by_contra hn
    have := congrFun (hQ _ hn) (q.2.1, q.2.2)
    simp only [chkView, Bool.cond_false, Pi.zero_apply] at this
    rw [view_sq10_L10] at this
    exact h2 this
  have m1 := card_square_le hlam hlam hA hB (sl P false) (sl Q true)
  have m2 := card_square_le hlam hlam hA hB (sl Q false) (sl P true)
  have e1' : ((#{q | L10 A B q ∈ sl P false ∧ x q ≠ 0} : ℕ) : ℝ) ≤
      #{q | L10 A B q ∈ sl P false ∧ L01 A B q ∈ sl Q true} := by exact_mod_cast e1
  have e2' : ((#{q | L01 A B q ∈ sl P true ∧ x q ≠ 0} : ℕ) : ℝ) ≤
      #{q | L10 A B q ∈ sl Q false ∧ L01 A B q ∈ sl P true} := by exact_mod_cast e2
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

omit [DecidableEq G] in
theorem sum_hammingNorm_chkView (x : Sq A B → F2) :
    ∑ v, hammingNorm (chkView x v) = 2 * hammingNorm x := by
  classical
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [chkView, Bool.cond_true, Bool.cond_false]
  rw [sum_univ_hammingNorm_view isChart_01, sum_univ_hammingNorm_view isChart_10]
  ring

/-- **The reduction step** of the distance proof: a nonzero word of `C_Z^⊥` of weight at most
`W` has a generator vertex whose local view can be brought strictly closer to `C_A ⊗ C_B`. -/
theorem exists_reduce_genView {Δ d w κ d₁ d' w' m₀ W : ℕ} {lam : ℝ}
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
    {x : Sq A B → F2} (hx : x ∈ (code CA CB).C_Z.dual) (hx0 : x ≠ 0)
    (hxW : hammingNorm x ≤ W) :
    ∃ t, ∃ c ∈ productCode CA CB, hammingNorm (genView x t - c) < hammingNorm (genView x t) := by
  have hY : ∀ v, chkView x v ∈ dualTensor CA CB := by
    rintro ⟨_ | _, h⟩
    · exact ((mem_dual_C_Z_iff x).1 hx h).1
    · exact ((mem_dual_C_Z_iff x).1 hx h).2
  have hne : ∃ v, chkView x v ≠ 0 := by
    obtain ⟨q, hq⟩ : ∃ q, x q ≠ 0 := by
      by_contra h
      push Not at h
      exact hx0 (funext h)
    refine ⟨(false, L10 A B q), fun h0 => hq ?_⟩
    have := congrFun h0 (q.2.1, q.2.2)
    simp only [chkView, Bool.cond_false, Pi.zero_apply] at this
    rwa [view_sq10_L10] at this
  -- the support of the check views is small
  have hd0 : 0 < d := by omega
  have hScard : #{v | chkView x v ≠ 0} * d ≤ 2 * W := by
    calc #{v | chkView x v ≠ 0} * d = #{v | chkView x v ≠ 0} • d := by rw [smul_eq_mul]
      _ ≤ ∑ v ∈ {v | chkView x v ≠ 0}, hammingNorm (chkView x v) :=
          Finset.card_nsmul_le_sum _ _ _ fun v hv => by
            have := min_le_hammingNorm_of_mem_dualTensor hdA hdB (hY v)
              (Finset.mem_filter.1 hv).2
            rwa [min_self] at this
      _ ≤ ∑ v, hammingNorm (chkView x v) :=
          Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      _ = 2 * hammingNorm x := sum_hammingNorm_chkView x
      _ ≤ 2 * W := Nat.mul_le_mul_left _ hxW
  have hG : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hC1' : 2 * ((Δ : ℝ) / Fintype.card G) * (#{v | chkView x v ≠ 0} : ℕ) ≤
      ((d - κ : ℕ) : ℝ) := by
    have hn : 2 * Δ * #{v | chkView x v ≠ 0} ≤ (d - κ) * Fintype.card G := by
      have : 2 * Δ * #{v | chkView x v ≠ 0} * d ≤ (d - κ) * Fintype.card G * d := by
        have h1 : 2 * Δ * (#{v | chkView x v ≠ 0} * d) ≤ 2 * Δ * (2 * W) :=
          Nat.mul_le_mul_left _ hScard
        calc 2 * Δ * #{v | chkView x v ≠ 0} * d = 2 * Δ * (#{v | chkView x v ≠ 0} * d) := by
              ring
          _ ≤ 2 * Δ * (2 * W) := h1
          _ = 4 * Δ * W := by ring
          _ ≤ (d - κ) * d * Fintype.card G := hC1
          _ = (d - κ) * Fintype.card G * d := by ring
      exact Nat.le_of_mul_le_mul_right this hd0
    have hn' : (2 * Δ * #{v | chkView x v ≠ 0} : ℝ) ≤ ((d - κ : ℕ) : ℝ) * Fintype.card G := by
      exact_mod_cast hn
    rw [show 2 * ((Δ : ℝ) / Fintype.card G) * ((#{v | chkView x v ≠ 0} : ℕ) : ℝ) =
      (2 * Δ * #{v | chkView x v ≠ 0}) / Fintype.card G by ring, div_le_iff₀ hG]
    exact hn'
  have hC2' : 2 * ((Δ : ℝ) ^ 2 / Fintype.card G) * (#{v | chkView x v ≠ 0} : ℕ) ≤ w := by
    have hn : 2 * Δ ^ 2 * #{v | chkView x v ≠ 0} ≤ w * Fintype.card G := by
      have : 2 * Δ ^ 2 * #{v | chkView x v ≠ 0} * d ≤ w * Fintype.card G * d := by
        have h1 : 2 * Δ ^ 2 * (#{v | chkView x v ≠ 0} * d) ≤ 2 * Δ ^ 2 * (2 * W) :=
          Nat.mul_le_mul_left _ hScard
        calc 2 * Δ ^ 2 * #{v | chkView x v ≠ 0} * d =
              2 * Δ ^ 2 * (#{v | chkView x v ≠ 0} * d) := by ring
          _ ≤ 2 * Δ ^ 2 * (2 * W) := h1
          _ = 4 * Δ ^ 2 * W := by ring
          _ ≤ w * d * Fintype.card G := hC2
          _ = w * Fintype.card G * d := by ring
      exact Nat.le_of_mul_le_mul_right this hd0
    have hn' : (2 * (Δ : ℝ) ^ 2 * #{v | chkView x v ≠ 0} : ℝ) ≤ (w : ℝ) * Fintype.card G := by
      exact_mod_cast hn
    rw [show 2 * ((Δ : ℝ) ^ 2 / Fintype.card G) * ((#{v | chkView x v ≠ 0} : ℕ) : ℝ) =
      (2 * Δ ^ 2 * #{v | chkView x v ≠ 0}) / Fintype.card G by ring, div_le_iff₀ hG]
    exact hn'
  have hC3' : 16 * (lam ^ 2) ^ 2 ≤ (w : ℝ) ^ 2 := by
    rw [← pow_mul]; exact hC3
  have hC4' : 16 * (m₀ : ℝ) * (2 * lam) ^ 2 ≤ ((d - κ : ℕ) : ℝ) ^ 2 := by
    have e : 16 * (m₀ : ℝ) * (2 * lam) ^ 2 = 64 * m₀ * lam ^ 2 := by ring
    rw [e]; exact hC4
  have hC5' : 2 * ((Fintype.card A + Fintype.card B : ℕ) : ℝ) *
      (8 * (lam ^ 2) ^ 2 * (2 * lam) ^ 2 + 4 * lam ^ 2 * (2 * lam) ^ 2 * w) <
      (d₁ + 1) * (w : ℝ) ^ 2 * ((d - κ : ℕ) : ℝ) := by
    have e : 8 * (lam ^ 2) ^ 2 * (2 * lam) ^ 2 + 4 * lam ^ 2 * (2 * lam) ^ 2 * w =
        32 * lam ^ 6 + 16 * lam ^ 4 * (w : ℝ) := by ring
    rw [e, Fintype.card_coe, Fintype.card_coe]
    exact hC5
  obtain ⟨t, c, hc, hlt⟩ := Link.exists_reduce (L := link A B) (μ := (Δ : ℝ) / Fintype.card G)
    (lam := 2 * lam) (μQ := (Δ : ℝ) ^ 2 / Fintype.card G) (lamQ := lam ^ 2)
    (link_compatible x) hdA hdB hrob hκ hκd hpunct hd' hd'd hw'
    (by simpa [Fintype.card_coe] using hκw') (by simpa [Fintype.card_coe] using hdec) hw0
    (by positivity) (by positivity) (by positivity) (sum_deg_le hΔA hΔB hlam hA hB)
    (fun P Q hQ => sum_hammingNorm_chkView_le hΔA hΔB hlam hA hB x P Q hQ) hY hC1' hC2'
    hC3' hC4' hC5' hne
  exact ⟨t, c, hc, hlt⟩

/-- **Distance of quantum Tanner codes** (Leverrier–Zémor, Theorems 1 and 17, `Z`-side). Let
`Cay(G, A)` and `Cay(G, B)` be spectral expanders with constant `λ`, `|A|, |B| ≤ Δ`, and let the
local codes `C_A`, `C_B` have distance at least `d` with `C_A ⊞ C_B` `w`-robust and resistant to
puncturing as in `hpunct`. Under the parameter inequalities `hC1`–`hC5` and `hdec` (which hold
for `W = Θ(|G|)` and large `Δ` when `λ = O(√Δ)`, `d = Θ(Δ)`, `w = Δ^{3/2 - ε}`), every word of
`C_Z^⊥` of weight at most `W` lies in `C_X`: the `Z`-distance is larger than `W`. -/
theorem mem_C_X_of_mem_dual_C_Z {Δ d w κ d₁ d' w' m₀ W : ℕ} {lam : ℝ}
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
    {x : Sq A B → F2} (hx : x ∈ (code CA CB).C_Z.dual) (hxW : hammingNorm x ≤ W) :
    x ∈ (code CA CB).C_X := by
  induction hn : hammingNorm x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
  by_cases hx0 : x = 0
  · rw [hx0]; exact Submodule.zero_mem _
  obtain ⟨t, c, hc, hlt⟩ := exists_reduce_genView hΔA hΔB hlam hA hB hdA hdB hrob hκ hκd hpunct
    hd' hd'd hw' hκw' hdec hw0 hC1 hC2 hC3 hC4 hC5 hx hx0 hxW
  rcases t with ⟨_ | _, h⟩
  · -- a generator at a vertex of type `00`
    have hw := hammingNorm_sub_place isChart_00 h x c
    have hX : genView x (false, h) = view sq00 h x := rfl
    rw [hX] at hlt
    have hp := place_mem_C_X_00 hc h
    have hx' : x - place (L00 A B) h c ∈ (code CA CB).C_Z.dual :=
      Submodule.sub_mem _ hx ((code CA CB).orth hp)
    have hmem := ih _ (by omega) hx' (by omega) rfl
    have e : x = (x - place (L00 A B) h c) + place (L00 A B) h c := by abel
    rw [e]
    exact Submodule.add_mem _ hmem hp
  · -- a generator at a vertex of type `11`
    have hw := hammingNorm_sub_place isChart_11 h x c
    have hX : genView x (true, h) = view sq11 h x := rfl
    rw [hX] at hlt
    have hp := place_mem_C_X_11 hc h
    have hx' : x - place (L11 A B) h c ∈ (code CA CB).C_Z.dual :=
      Submodule.sub_mem _ hx ((code CA CB).orth hp)
    have hmem := ih _ (by omega) hx' (by omega) rfl
    have e : x = (x - place (L11 A B) h c) + place (L11 A B) h c := by abel
    rw [e]
    exact Submodule.add_mem _ hmem hp

end QuantumTanner
