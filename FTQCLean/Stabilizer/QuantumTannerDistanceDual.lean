/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.QuantumTannerDistance

/-!
# The distance of quantum Tanner codes: the dual side and the full distance

The roles of the vertex types are exchanged: the generators of `C_Z` (words of `C_A^⊥ ⊗ C_B^⊥`)
live at the vertices of types `10` and `01`, and a word of `C_X^⊥` has local views in
`C_A^⊥ ⊞ C_B^⊥` at the vertices of types `00` and `11`. The gluing is the inverse link.

## Main results

* `QuantumTanner.mem_C_Z_of_mem_dual_C_X`: low-weight words of `C_X^⊥` lie in `C_Z`.
* `QuantumTanner.distGE_code`: **quantum Tanner codes have distance larger than `W`** under the
  Leverrier–Zémor hypotheses on both pairs of local codes.

## References

* A. Leverrier and G. Zémor, *Quantum Tanner codes*, FOCS 2022, arXiv:2202.13641, Theorem 17.
-/

open Finset LinearCode RobustComplex

namespace QuantumTanner

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {A B : Finset G}

/-! ### The inverse link -/

variable (A B) in
/-- The gluing seen from the vertices of types `10` (`false`) and `01` (`true`). -/
def dlink : Link A B (Bool × G) (Bool × G) where
  rN := (link A B).rB
  cN := (link A B).cB
  rB := (link A B).rN
  cB := (link A B).cN
  rN_rB := by rintro ⟨_ | _, h⟩ a <;> simp [link]
  cN_cB := by rintro ⟨_ | _, h⟩ b <;> simp [link]

omit [Fintype G] [DecidableEq G] in
theorem dlink_compatible (x : Sq A B → F2) : (dlink A B).Compatible (chkView x) (genView x) := by
  refine ⟨fun t a b => ?_, fun t b' b => ?_⟩
  · have := (link_compatible x).1 ((link A B).rB t a) a b
    rw [(link A B).rN_rB] at this
    exact this.symm
  · have := (link_compatible x).2 ((link A B).cB t b) b' b
    rw [(link A B).cN_cB] at this
    exact this.symm

/-! ### Mixing for the inverse link -/

theorem sum_ddeg_eq (S T : Finset (Bool × G)) :
    ∑ t ∈ T, (dlink A B).deg S t =
      #{e : G × A | e.1 ∈ sl T false ∧ (e.2 : G)⁻¹ * e.1 ∈ sl S false} +
      #{e : G × B | e.1 ∈ sl T false ∧ e.1 * (e.2 : G) ∈ sl S true} +
      (#{e : G × A | e.1 ∈ sl T true ∧ (e.2 : G) * e.1 ∈ sl S true} +
      #{e : G × B | e.1 ∈ sl T true ∧ e.1 * (e.2 : G)⁻¹ ∈ sl S false}) := by
  have h0 : ∀ h, (dlink A B).deg S (false, h) =
      #{a : A | (a : G)⁻¹ * h ∈ sl S false} + #{b : B | h * (b : G) ∈ sl S true} := by
    intro h
    unfold Link.deg
    congr 1 <;> congr 1 <;> exact Finset.filter_congr fun a _ => by simp [dlink, link, sl]
  have h1 : ∀ k, (dlink A B).deg S (true, k) =
      #{a : A | (a : G) * k ∈ sl S true} + #{b : B | k * (b : G)⁻¹ ∈ sl S false} := by
    intro k
    unfold Link.deg
    congr 1 <;> congr 1 <;> exact Finset.filter_congr fun a _ => by simp [dlink, link, sl]
  rw [sum_split]
  simp only [h0, h1, Finset.sum_add_distrib]
  rw [sum_card_eq_card_prod, sum_card_eq_card_prod, sum_card_eq_card_prod,
    sum_card_eq_card_prod]

/-- Mixing between generator and check vertices for the inverse link. -/
theorem sum_ddeg_le {Δ : ℕ} {lam : ℝ} (hΔA : A.card ≤ Δ) (hΔB : B.card ≤ Δ) (hlam : 0 ≤ lam)
    (hA : ∀ w : G → ℝ, ∑ g, w g = 0 → ∑ g, leftOp A w g ^ 2 ≤ lam ^ 2 * ∑ g, w g ^ 2)
    (hB : ∀ v : G → ℝ, ∑ g, v g = 0 → ∑ g, rightOp B v g ^ 2 ≤ lam ^ 2 * ∑ g, v g ^ 2)
    (S T : Finset (Bool × G)) :
    (∑ t ∈ T, (dlink A B).deg S t : ℝ) ≤
      Δ / Fintype.card G * S.card * T.card + 2 * lam * √(S.card * T.card) := by
  have hId := sum_ddeg_eq (A := A) (B := B) S T
  have hcast : (∑ t ∈ T, ((dlink A B).deg S t : ℝ)) =
      ((∑ t ∈ T, (dlink A B).deg S t : ℕ) : ℝ) := by push_cast; rfl
  rw [hcast, hId]
  push_cast
  have h1 := card_rowR_le hlam hA (sl T false) (sl S false)
  have h2 := card_colL_le hlam hB (sl T false) (sl S true)
  have h3 := card_rowL_le hlam hA (sl T true) (sl S true)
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
theorem view_sq00_L00 (x : Sq A B → F2) (q : Sq A B) :
    view sq00 (L00 A B q) x (q.2.1, q.2.2) = x q := by
  simp only [view]; rw [isChart_00.eq q]

omit [Fintype G] [DecidableEq G] in
theorem view_sq11_L11 (x : Sq A B → F2) (q : Sq A B) :
    view sq11 (L11 A B q) x (q.2.1, q.2.2) = x q := by
  simp only [view]; rw [isChart_11.eq q]

/-- Squares between `P` (type `00`) and `Q` (type `11`). -/
theorem card_square_le' {lamA lamB : ℝ} (hlamA : 0 ≤ lamA) (hlamB : 0 ≤ lamB)
    (hA : ∀ w : G → ℝ, ∑ g, w g = 0 → ∑ g, leftOp A w g ^ 2 ≤ lamA ^ 2 * ∑ g, w g ^ 2)
    (hB : ∀ v : G → ℝ, ∑ g, v g = 0 → ∑ g, rightOp B v g ^ 2 ≤ lamB ^ 2 * ∑ g, v g ^ 2)
    (P Q : Finset G) :
    (#{q : Sq A B | L00 A B q ∈ P ∧ L11 A B q ∈ Q} : ℝ) ≤
      A.card * B.card * P.card * Q.card / Fintype.card G +
        lamA * lamB * √(P.card * Q.card) := by
  have h := Bipartite.card_le_mixing isRegular_L00 isRegular_L11
    (mul_nonneg hlamA hlamB) (isSpectral_square hA hB) P Q
  have hG : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have e : ((Fintype.card (Sq A B) : ℕ) : ℝ) * P.card * Q.card /
      (Fintype.card G * Fintype.card G) = A.card * B.card * P.card * Q.card / Fintype.card G := by
    simp only [Sq, Fintype.card_prod, Fintype.card_coe]
    push_cast
    field_simp
  rwa [e] at h

omit [DecidableEq G] in
/-- Mixing among the vertices of types `00` and `11` through the square graph `(L00, L11)`. -/
theorem sum_hammingNorm_genView_le {Δ : ℕ} {lam : ℝ} (hΔA : A.card ≤ Δ) (hΔB : B.card ≤ Δ)
    (hlam : 0 ≤ lam)
    (hA : ∀ w : G → ℝ, ∑ g, w g = 0 → ∑ g, leftOp A w g ^ 2 ≤ lam ^ 2 * ∑ g, w g ^ 2)
    (hB : ∀ v : G → ℝ, ∑ g, v g = 0 → ∑ g, rightOp B v g ^ 2 ≤ lam ^ 2 * ∑ g, v g ^ 2)
    (x : Sq A B → F2) (P Q : Finset (Bool × G)) (hQ : ∀ v ∉ Q, genView x v = 0) :
    (∑ v ∈ P, hammingNorm (genView x v) : ℝ) ≤
      (Δ : ℝ) ^ 2 / Fintype.card G * P.card * Q.card + lam ^ 2 * √(P.card * Q.card) := by
  classical
  have hcast : (∑ v ∈ P, (hammingNorm (genView x v) : ℝ)) =
      ((∑ v ∈ P, hammingNorm (genView x v) : ℕ) : ℝ) := by push_cast; rfl
  rw [hcast, sum_split]
  simp only [genView, Bool.cond_false, Bool.cond_true]
  rw [sum_hammingNorm_view isChart_00, sum_hammingNorm_view isChart_11]
  -- nonzero squares at `P` see check vertices of `Q`
  have e1 : #{q | L00 A B q ∈ sl P false ∧ x q ≠ 0} ≤
      #{q | L00 A B q ∈ sl P false ∧ L11 A B q ∈ sl Q true} := by
    refine Finset.card_le_card fun q hq => ?_
    obtain ⟨h1, h2⟩ := (Finset.mem_filter.1 hq).2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, ?_⟩
    simp only [sl, Finset.mem_filter, Finset.mem_univ, true_and]
    by_contra hn
    have := congrFun (hQ _ hn) (q.2.1, q.2.2)
    simp only [genView, Bool.cond_true, Pi.zero_apply] at this
    rw [view_sq11_L11] at this
    exact h2 this
  have e2 : #{q | L11 A B q ∈ sl P true ∧ x q ≠ 0} ≤
      #{q | L00 A B q ∈ sl Q false ∧ L11 A B q ∈ sl P true} := by
    refine Finset.card_le_card fun q hq => ?_
    obtain ⟨h1, h2⟩ := (Finset.mem_filter.1 hq).2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, h1⟩
    simp only [sl, Finset.mem_filter, Finset.mem_univ, true_and]
    by_contra hn
    have := congrFun (hQ _ hn) (q.2.1, q.2.2)
    simp only [genView, Bool.cond_false, Pi.zero_apply] at this
    rw [view_sq00_L00] at this
    exact h2 this
  have m1 := card_square_le' hlam hlam hA hB (sl P false) (sl Q true)
  have m2 := card_square_le' hlam hlam hA hB (sl Q false) (sl P true)
  have e1' : ((#{q | L00 A B q ∈ sl P false ∧ x q ≠ 0} : ℕ) : ℝ) ≤
      #{q | L00 A B q ∈ sl P false ∧ L11 A B q ∈ sl Q true} := by exact_mod_cast e1
  have e2' : ((#{q | L11 A B q ∈ sl P true ∧ x q ≠ 0} : ℕ) : ℝ) ≤
      #{q | L00 A B q ∈ sl Q false ∧ L11 A B q ∈ sl P true} := by exact_mod_cast e2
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

theorem place_mem_C_Z_10 {c : A × B → F2} (hc : c ∈ productCode CA.dual CB.dual) (h : G) :
    place (L10 A B) h c ∈ (code CA CB).C_Z := by
  refine ⟨(Pi.single h ⟨c, hc⟩, 0), ?_⟩
  rw [checkMap_apply, Finset.sum_eq_single h (fun h' _ hh' => by simp [Pi.single_eq_of_ne hh'])
    (by simp)]
  simp

theorem place_mem_C_Z_01 {c : A × B → F2} (hc : c ∈ productCode CA.dual CB.dual) (h : G) :
    place (L01 A B) h c ∈ (code CA CB).C_Z := by
  refine ⟨(0, Pi.single h ⟨c, hc⟩), ?_⟩
  rw [checkMap_apply, Finset.sum_eq_single (s := Finset.univ) (f := fun h' =>
      place (L01 A B) h' ((Pi.single h ⟨c, hc⟩ : G → productCode CA.dual CB.dual) h' :
        A × B → F2)) h (fun h' _ hh' => by simp [Pi.single_eq_of_ne hh']) (by simp)]
  simp

omit [DecidableEq G] in
theorem sum_hammingNorm_genView (x : Sq A B → F2) :
    ∑ v, hammingNorm (genView x v) = 2 * hammingNorm x := by
  classical
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [genView, Bool.cond_true, Bool.cond_false]
  rw [sum_univ_hammingNorm_view isChart_11, sum_univ_hammingNorm_view isChart_00]
  ring

/-- **Distance of quantum Tanner codes, `X`-side** (Leverrier–Zémor, Theorem 17). The same
hypotheses for the dual local codes `C_A^⊥`, `C_B^⊥` make every word of `C_X^⊥` of weight at
most `W` a word of `C_Z`. -/
theorem mem_C_Z_of_mem_dual_C_X {Δ d w κ d₁ d' w' m₀ W : ℕ} {lam : ℝ}
    (hΔA : A.card ≤ Δ) (hΔB : B.card ≤ Δ) (hlam : 0 ≤ lam)
    (hA : ∀ v : G → ℝ, ∑ g, v g = 0 → ∑ g, leftOp A v g ^ 2 ≤ lam ^ 2 * ∑ g, v g ^ 2)
    (hB : ∀ v : G → ℝ, ∑ g, v g = 0 → ∑ g, rightOp B v g ^ 2 ≤ lam ^ 2 * ∑ g, v g ^ 2)
    (hdA : ∀ a ∈ CA.dual, a ≠ 0 → d ≤ hammingNorm a)
    (hdB : ∀ b ∈ CB.dual, b ≠ 0 → d ≤ hammingNorm b)
    (hrob : IsRobust CA.dual CB.dual d d w) (hκ : ∀ m, m * d ≤ w → m ≤ κ) (hκd : κ < d)
    (hpunct : ∀ (A' : Finset A) (B' : Finset B), A'ᶜ.card + B'ᶜ.card ≤ d₁ →
      IsRobust (CA.dual.puncture A') (CB.dual.puncture B') d' d' w')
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
    {x : Sq A B → F2} (hx : x ∈ (code CA CB).C_X.dual) (hxW : hammingNorm x ≤ W) :
    x ∈ (code CA CB).C_Z := by
  induction hn : hammingNorm x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
  by_cases hx0 : x = 0
  · rw [hx0]; exact Submodule.zero_mem _
  have hY : ∀ v, genView x v ∈ dualTensor CA.dual CB.dual := by
    rintro ⟨_ | _, h⟩
    · exact ((mem_dual_C_X_iff x).1 hx h).1
    · exact ((mem_dual_C_X_iff x).1 hx h).2
  have hne : ∃ v, genView x v ≠ 0 := by
    obtain ⟨q, hq⟩ : ∃ q, x q ≠ 0 := by
      by_contra h
      push Not at h
      exact hx0 (funext h)
    refine ⟨(false, L00 A B q), fun h0 => hq ?_⟩
    have := congrFun h0 (q.2.1, q.2.2)
    simp only [genView, Bool.cond_false, Pi.zero_apply] at this
    rwa [view_sq00_L00] at this
  -- the support of the check views is small
  have hd0 : 0 < d := by omega
  have hScard : #{v | genView x v ≠ 0} * d ≤ 2 * W := by
    calc #{v | genView x v ≠ 0} * d = #{v | genView x v ≠ 0} • d := by rw [smul_eq_mul]
      _ ≤ ∑ v ∈ {v | genView x v ≠ 0}, hammingNorm (genView x v) :=
          Finset.card_nsmul_le_sum _ _ _ fun v hv => by
            have := min_le_hammingNorm_of_mem_dualTensor hdA hdB (hY v)
              (Finset.mem_filter.1 hv).2
            rwa [min_self] at this
      _ ≤ ∑ v, hammingNorm (genView x v) :=
          Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      _ = 2 * hammingNorm x := sum_hammingNorm_genView x
      _ ≤ 2 * W := Nat.mul_le_mul_left _ hxW
  have hG : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hC1' : 2 * ((Δ : ℝ) / Fintype.card G) * (#{v | genView x v ≠ 0} : ℕ) ≤
      ((d - κ : ℕ) : ℝ) := by
    have hn : 2 * Δ * #{v | genView x v ≠ 0} ≤ (d - κ) * Fintype.card G := by
      have : 2 * Δ * #{v | genView x v ≠ 0} * d ≤ (d - κ) * Fintype.card G * d := by
        have h1 : 2 * Δ * (#{v | genView x v ≠ 0} * d) ≤ 2 * Δ * (2 * W) :=
          Nat.mul_le_mul_left _ hScard
        calc 2 * Δ * #{v | genView x v ≠ 0} * d = 2 * Δ * (#{v | genView x v ≠ 0} * d) := by
              ring
          _ ≤ 2 * Δ * (2 * W) := h1
          _ = 4 * Δ * W := by ring
          _ ≤ (d - κ) * d * Fintype.card G := hC1
          _ = (d - κ) * Fintype.card G * d := by ring
      exact Nat.le_of_mul_le_mul_right this hd0
    have hn' : (2 * Δ * #{v | genView x v ≠ 0} : ℝ) ≤ ((d - κ : ℕ) : ℝ) * Fintype.card G := by
      exact_mod_cast hn
    rw [show 2 * ((Δ : ℝ) / Fintype.card G) * ((#{v | genView x v ≠ 0} : ℕ) : ℝ) =
      (2 * Δ * #{v | genView x v ≠ 0}) / Fintype.card G by ring, div_le_iff₀ hG]
    exact hn'
  have hC2' : 2 * ((Δ : ℝ) ^ 2 / Fintype.card G) * (#{v | genView x v ≠ 0} : ℕ) ≤ w := by
    have hn : 2 * Δ ^ 2 * #{v | genView x v ≠ 0} ≤ w * Fintype.card G := by
      have : 2 * Δ ^ 2 * #{v | genView x v ≠ 0} * d ≤ w * Fintype.card G * d := by
        have h1 : 2 * Δ ^ 2 * (#{v | genView x v ≠ 0} * d) ≤ 2 * Δ ^ 2 * (2 * W) :=
          Nat.mul_le_mul_left _ hScard
        calc 2 * Δ ^ 2 * #{v | genView x v ≠ 0} * d =
              2 * Δ ^ 2 * (#{v | genView x v ≠ 0} * d) := by ring
          _ ≤ 2 * Δ ^ 2 * (2 * W) := h1
          _ = 4 * Δ ^ 2 * W := by ring
          _ ≤ w * d * Fintype.card G := hC2
          _ = w * Fintype.card G * d := by ring
      exact Nat.le_of_mul_le_mul_right this hd0
    have hn' : (2 * (Δ : ℝ) ^ 2 * #{v | genView x v ≠ 0} : ℝ) ≤ (w : ℝ) * Fintype.card G := by
      exact_mod_cast hn
    rw [show 2 * ((Δ : ℝ) ^ 2 / Fintype.card G) * ((#{v | genView x v ≠ 0} : ℕ) : ℝ) =
      (2 * Δ ^ 2 * #{v | genView x v ≠ 0}) / Fintype.card G by ring, div_le_iff₀ hG]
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
  obtain ⟨t, c, hc, hlt⟩ := Link.exists_reduce (L := dlink A B) (μ := (Δ : ℝ) / Fintype.card G)
    (lam := 2 * lam) (μQ := (Δ : ℝ) ^ 2 / Fintype.card G) (lamQ := lam ^ 2)
    (dlink_compatible x) hdA hdB hrob hκ hκd hpunct hd' hd'd hw'
    (by simpa [Fintype.card_coe] using hκw') (by simpa [Fintype.card_coe] using hdec) hw0
    (by positivity) (by positivity) (by positivity) (sum_ddeg_le hΔA hΔB hlam hA hB)
    (fun P Q hQ => sum_hammingNorm_genView_le hΔA hΔB hlam hA hB x P Q hQ) hY hC1' hC2'
    hC3' hC4' hC5' hne
  rcases t with ⟨_ | _, h⟩
  · -- a generator at a vertex of type `10`
    have hw := hammingNorm_sub_place isChart_10 h x c
    have hX : chkView x (false, h) = view sq10 h x := rfl
    rw [hX] at hlt
    have hp := place_mem_C_Z_10 hc h
    have hx' : x - place (L10 A B) h c ∈ (code CA CB).C_X.dual :=
      Submodule.sub_mem _ hx ((code CA CB).C_Z_le_C_X_dual hp)
    have hmem := ih _ (by omega) hx' (by omega) rfl
    have e : x = (x - place (L10 A B) h c) + place (L10 A B) h c := by abel
    rw [e]
    exact Submodule.add_mem _ hmem hp
  · -- a generator at a vertex of type `01`
    have hw := hammingNorm_sub_place isChart_01 h x c
    have hX : chkView x (true, h) = view sq01 h x := rfl
    rw [hX] at hlt
    have hp := place_mem_C_Z_01 hc h
    have hx' : x - place (L01 A B) h c ∈ (code CA CB).C_X.dual :=
      Submodule.sub_mem _ hx ((code CA CB).C_Z_le_C_X_dual hp)
    have hmem := ih _ (by omega) hx' (by omega) rfl
    have e : x = (x - place (L01 A B) h c) + place (L01 A B) h c := by abel
    rw [e]
    exact Submodule.add_mem _ hmem hp

/-- **Quantum Tanner codes have distance larger than `W`** (Leverrier–Zémor, Theorem 17): with
the hypotheses of `mem_C_X_of_mem_dual_C_Z` for `(C_A, C_B)` and of `mem_C_Z_of_mem_dual_C_X`
for `(C_A^⊥, C_B^⊥)` (same parameters), both the `X`- and the `Z`-distance exceed `W`. -/
theorem distGE_code {Δ d w κ d₁ d' w' m₀ W : ℕ} {lam : ℝ}
    (hΔA : A.card ≤ Δ) (hΔB : B.card ≤ Δ) (hlam : 0 ≤ lam)
    (hA : ∀ v : G → ℝ, ∑ g, v g = 0 → ∑ g, leftOp A v g ^ 2 ≤ lam ^ 2 * ∑ g, v g ^ 2)
    (hB : ∀ v : G → ℝ, ∑ g, v g = 0 → ∑ g, rightOp B v g ^ 2 ≤ lam ^ 2 * ∑ g, v g ^ 2)
    (hdA : ∀ a ∈ CA, a ≠ 0 → d ≤ hammingNorm a) (hdB : ∀ b ∈ CB, b ≠ 0 → d ≤ hammingNorm b)
    (hdA' : ∀ a ∈ CA.dual, a ≠ 0 → d ≤ hammingNorm a)
    (hdB' : ∀ b ∈ CB.dual, b ≠ 0 → d ≤ hammingNorm b)
    (hrob : IsRobust CA CB d d w) (hrob' : IsRobust CA.dual CB.dual d d w)
    (hκ : ∀ m, m * d ≤ w → m ≤ κ) (hκd : κ < d)
    (hpunct : ∀ (A' : Finset A) (B' : Finset B), A'ᶜ.card + B'ᶜ.card ≤ d₁ →
      IsRobust (CA.puncture A') (CB.puncture B') d' d' w')
    (hpunct' : ∀ (A' : Finset A) (B' : Finset B), A'ᶜ.card + B'ᶜ.card ≤ d₁ →
      IsRobust (CA.dual.puncture A') (CB.dual.puncture B') d' d' w')
    (hd' : 0 < d') (hd'd : d' + d₁ ≤ d) (hw' : 2 * w' ≤ d' * d')
    (hκw' : (A.card + B.card) * κ ≤ w')
    (hdec : 3 * ((A.card + B.card) * κ) + 2 * (d₁ * (A.card + B.card)) < m₀ * (d - κ))
    (hw0 : 0 < w)
    (hC1 : 4 * Δ * W ≤ (d - κ) * d * Fintype.card G)
    (hC2 : 4 * Δ ^ 2 * W ≤ w * d * Fintype.card G)
    (hC3 : 16 * lam ^ 4 ≤ (w : ℝ) ^ 2)
    (hC4 : 64 * m₀ * lam ^ 2 ≤ ((d - κ : ℕ) : ℝ) ^ 2)
    (hC5 : 2 * ((A.card + B.card : ℕ) : ℝ) * (32 * lam ^ 6 + 16 * lam ^ 4 * w) <
      (d₁ + 1) * (w : ℝ) ^ 2 * ((d - κ : ℕ) : ℝ)) :
    (code CA CB).toStabCode.DistGE (W + 1) := by
  rw [CSSCode.distGE_toStabCode_iff]
  refine ⟨fun x hx hw => ?_, fun z hz hw => ?_⟩
  · exact mem_C_X_of_mem_dual_C_Z hΔA hΔB hlam hA hB hdA hdB hrob hκ hκd hpunct hd' hd'd hw'
      hκw' hdec hw0 hC1 hC2 hC3 hC4 hC5 hx (by omega)
  · exact mem_C_Z_of_mem_dual_C_X hΔA hΔB hlam hA hB hdA' hdB' hrob' hκ hκd hpunct' hd' hd'd
      hw' hκw' hdec hw0 hC1 hC2 hC3 hC4 hC5 hz (by omega)

/-! ### Rate -/

/-- **Rate of quantum Tanner codes** with `|A| = |B| = Δ` and `dim C_A + dim C_B = Δ`:
`n (k_A - k_B)² ≤ k Δ²`, where `n = |G| Δ²`. With `k_A = ρ Δ` this is `k ≥ (1 - 2ρ)² n`. -/
theorem card_mul_sq_le_numLogical {Δ : ℕ} (hA : A.card = Δ) (hB : B.card = Δ)
    (hk : Module.finrank F2 CA + Module.finrank F2 CB = Δ) :
    ((Fintype.card G * Δ ^ 2 : ℕ) : ℤ) *
        ((Module.finrank F2 CA : ℤ) - Module.finrank F2 CB) ^ 2 ≤
      ((code CA CB).toStabCode.numLogical : ℤ) * Δ ^ 2 := by
  classical
  have h := card_le_numLogical_add (CA := CA) (CB := CB)
  have hA' := finrank_dual_add_finrank CA
  have hB' := finrank_dual_add_finrank CB
  rw [Fintype.card_coe] at hA' hB'
  set kA := Module.finrank F2 CA
  set kB := Module.finrank F2 CB
  have e1 : Module.finrank F2 CA.dual = kB := by omega
  have e2 : Module.finrank F2 CB.dual = kA := by omega
  rw [e1, e2, hA, hB] at h
  have h1 : ((Fintype.card G : ℕ) : ℤ) * Δ ^ 2 ≤
      ((code CA CB).toStabCode.numLogical : ℤ) + 4 * Fintype.card G * kA * kB := by
    have : ((Fintype.card G * (Δ * Δ) : ℕ) : ℤ) ≤ (((code CA CB).toStabCode.numLogical +
        2 * Fintype.card G * (kA * kB + kB * kA) : ℕ) : ℤ) := by exact_mod_cast h
    push_cast at this
    nlinarith
  have hΔ : (Δ : ℤ) = kA + kB := by exact_mod_cast hk.symm
  push_cast
  calc (Fintype.card G : ℤ) * Δ ^ 2 * ((kA : ℤ) - kB) ^ 2 =
        ((Fintype.card G : ℤ) * Δ ^ 2 - 4 * Fintype.card G * kA * kB) * Δ ^ 2 := by
        rw [hΔ]; ring
    _ ≤ ((code CA CB).toStabCode.numLogical : ℤ) * Δ ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)

end QuantumTanner
