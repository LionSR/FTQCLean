/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.BalancedProductSubsystem
import FTQCLean.Stabilizer.HorizontalSplitBalancing

/-!
# The distance-balanced horizontal subsystem code

Breuckmann–Eberhardt (arXiv:2012.09271v3, `sec_explicit.tex`, lines 3–11) apply the distance
balancing of Evra–Kaufman–Zémor (arXiv:2004.07935) to the horizontal subsystem code of
§`sec:subsystemofourthing`. The horizontal split of the balanced code is
`DistanceBalancing.balancedSplit`. For the Breuckmann–Eberhardt family it gives the balanced
subsystem code with `K ≍ N^{4/5}` and dressed distance `≳ N^{3/5}`, without any hypothesis on the
checks of the quotient Tanner code.

**Scope restriction (odd lift):** `|H|` is odd, the standing assumption `ℓ` odd of the source
(§`sec:subsystemofourthing`).

## Main definitions

* `BalancedProductCodes.beBalancedSubsystem`: the balanced subsystem code.

## Main statements

* `BalancedProductCodes.parameters_beBalancedSubsystem`: number of qubits, number of logical
  qubits and dressed distance.
* `BalancedProductCodes.scaling_beBalancedSubsystem`: `K ≍ N^{4/5}` and dressed distance
  `≳ N^{3/5}`, as explicit inequalities.
-/

open Finset Matrix Module

namespace BalancedProductCodes

open LiftedExpander LiftedExpanderBound BalancedLifted

/-! ### The balanced Breuckmann–Eberhardt subsystem code -/

section BE

variable {G : Type} [Group G] [Fintype G] [DecidableEq G] {J : Type} [Fintype J] [DecidableEq J]
variable (H : Subgroup G) [DecidablePred (· ∈ H)]
variable {R M : Type} [Fintype R] [Fintype M] [DecidableEq R] [DecidableEq M]

/-- The horizontal split of the distance-balanced Breuckmann–Eberhardt code `beBalanced`
(arXiv:2012.09271v3, `sec_explicit.tex`, line 6): `DistanceBalancing.balancedSplit` applied to
the split `beSplit` of `beCode`. -/
theorem beBalancedSplit {r : ℕ} (t : J → G) (h : Matrix (Fin r) (J ⊕ J) F2) {s : H}
    (hs : ∀ g, g ∈ Subgroup.zpowers s) (hodd : Odd (Fintype.card H)) (Hc : Matrix R M F2)
    (hHc : Hc.rank = Fintype.card R) : (beBalanced H t h s Hc).IsHorizontalSplit
      (DistanceBalancing.vertTensor _ R M ((vertX (tannerLift (quotEdge H t) (quotVoltage H t) h)
        s).comap (LinearEquiv.funCongrLeft F2 F2 (E₁ _ _).symm).toLinearMap) ⊓
          DistanceBalancing.rowKernel _ Hc)
      (DistanceBalancing.vertTensor _ R M ((vertZ (tannerLift (quotEdge H t) (quotVoltage H t) h)
        s).comap (LinearEquiv.funCongrLeft F2 F2 (E₁ _ _).symm).toLinearMap))
      (Sum.elim (fun p => ((E₁ _ _).symm.symm p.1).isLeft = true) fun _ => True) :=
  DistanceBalancing.balancedSplit Hc hHc (css_beComplex H t h s)
    ((beSplit H t h hs hodd).reindex (E₁ _ _).symm)

/-- **The distance-balanced horizontal subsystem code** of Breuckmann–Eberhardt
(arXiv:2012.09271v3, `sec_explicit.tex`, Theorem `thm:explicitfamily` and Corollary
`cor:explicitfamily`, lines 3–11, with the subsystem code of Corollary
`cor:distanceboundssybsystemcode`): the vertical classes of the balanced code are gauge qubits. -/
noncomputable def beBalancedSubsystem {r : ℕ} (t : J → G) (h : Matrix (Fin r) (J ⊕ J) F2)
    {s : H} (hs : ∀ g, g ∈ Subgroup.zpowers s) (hodd : Odd (Fintype.card H))
    (Hc : Matrix R M F2) (hHc : Hc.rank = Fintype.card R) :
    SubsystemCode (DistanceBalancing.Qubit (beComplex H t h s) R M) :=
  (beBalancedSplit H t h hs hodd Hc hHc).subsystem

/-- **Parameters of the distance-balanced subsystem code** (arXiv:2012.09271v3, `sec_explicit.tex`,
Theorem `thm:explicitfamily` and Corollary `cor:explicitfamily`, lines 3–11; review §4.4,
L584–585). Under the hypotheses of `parameters_beBalanced` with `|H|` odd in place of independent
quotient checks: `N = (|J| + r)|G||M| + r|G||R|` qubits, `K` logical qubits with
`(|J| − r)|G| l ≤ K |H| ≤ (|J| + r)|G| l`, and dressed distance at least
`min(⌈γ |H|⌉ d_c, ⌈min(α/2, αβ/4) |J| |G|⌉)`.

**Scope restriction (odd lift):** `|H|` odd, the source's standing assumption. -/
theorem parameters_beBalancedSubsystem {r : ℕ} (t : J → G) (h : Matrix (Fin r) (J ⊕ J) F2)
    {s : H} (hs : ∀ g, g ∈ Subgroup.zpowers s) (hodd : Odd (Fintype.card H)) {α β : ℝ} {w : ℕ}
    (hα : 0 < α) (hβ : 0 < β)
    (hrow : (tannerMatrix (cayleyEdge t) h).RowWeightLe w)
    (hcol : (tannerMatrix (cayleyEdge t) h).ColWeightLe w)
    (hexp : IsExpanding (tannerMatrix (cayleyEdge t) h) α β)
    (hexpT : IsExpanding (tannerMatrix (cayleyEdge t) h)ᵀ α β)
    {Hc : Matrix R M F2} (hHc : Hc.rank = Fintype.card R) {dc : ℕ}
    (hdc : ∀ v, Hc *ᵥ v = 0 → v ≠ 0 → dc ≤ hammingNorm v) :
    Fintype.card (DistanceBalancing.Qubit (beComplex H t h s) R M) =
        (Fintype.card J + r) * Fintype.card G * Fintype.card M +
          r * Fintype.card G * Fintype.card R ∧
      (Fintype.card J - r) * Fintype.card G * finrank F2 (LinearCode.ofCheck Hc) ≤
        (beBalancedSubsystem H t h hs hodd Hc hHc).numLogical * Fintype.card H ∧
      (beBalancedSubsystem H t h hs hodd Hc hHc).numLogical * Fintype.card H ≤
        (Fintype.card J + r) * Fintype.card G * finrank F2 (LinearCode.ofCheck Hc) ∧
      ((min (⌈min (min (α / 2) (α * β / 4)) (α * min β 1 / (4 * w)) * Fintype.card H⌉₊ * dc)
          ⌈min (α / 2) (α * β / 4) * (Fintype.card J * Fintype.card G)⌉₊ : ℕ) : ℕ∞) ≤
        (beBalancedSubsystem H t h hs hodd Hc hHc).dressedDistance := by
  set l := finrank F2 (LinearCode.ofCheck Hc)
  set K := (beBalancedSubsystem H t h hs hodd Hc hHc).numLogical
  have hKb : (beSubsystem H t h hs hodd).numLogical * l ≤ K := by
    have := DistanceBalancing.numLogical_mul_finrank_le_balanced hHc (css_beComplex H t h s)
      ((beSplit H t h hs hodd).reindex (E₁ _ _).symm)
    exact (congrArg (· * l) (CSSCode.IsHorizontalSplit.numLogical_reindex _ _).symm).trans_le this
  have hKs : K ≤ (beCode H t h s).toStabCode.numLogical * l := by
    rw [← numLogical_beBalanced H t h s hHc]
    exact CSSCode.IsHorizontalSplit.numLogical_le _
  refine ⟨card_qubits_beBalanced H t h s, ?_, ?_, ?_⟩
  · have h1 := card_sub_mul_card_le_numLogical_beSubsystem H t h hs hodd
    calc (Fintype.card J - r) * Fintype.card G * l
        ≤ (beSubsystem H t h hs hodd).numLogical * Fintype.card H * l :=
          Nat.mul_le_mul_right _ h1
      _ = (beSubsystem H t h hs hodd).numLogical * l * Fintype.card H := by ring
      _ ≤ K * Fintype.card H := Nat.mul_le_mul_right _ hKb
  · have h1 := numLogical_beCode_mul_card_le H t h hs
    calc K * Fintype.card H
        ≤ (beCode H t h s).toStabCode.numLogical * l * Fintype.card H :=
          Nat.mul_le_mul_right _ hKs
      _ = (beCode H t h s).toStabCode.numLogical * Fintype.card H * l := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ h1
  · refine SubsystemCode.le_dressedDistance_iff.2
      (DistanceBalancing.dressedDistGE_balancedSplit hHc (css_beComplex H t h s)
        ((beSplit H t h hs hodd).reindex (E₁ _ _).symm) ?_ hdc ?_)
    · refine CSSCode.le_xDistance_iff.1 ?_
      rw [xDistance_css_beComplex]
      exact CSSCode.le_xDistance_iff.2 (xDistGE_beCode H t h hs hα hβ hrow hcol hexp hexpT)
    · exact CSSCode.IsHorizontalSplit.reindex_dressedZ_hyp (E₁ _ _).symm
        fun z hz hw => mem_sup_vertZ_beCode_of_lt H t h hs hβ hexp hz hw

/-- **`K ∈ Θ(N^{4/5})` and dressed distance `Ω(N^{3/5})` for the balanced subsystem code**
(arXiv:2012.09271v3, `sec_explicit.tex`, Corollary `cor:explicitfamily`, lines 9–11; review
§4.4, L584–585), as explicit inequalities: the statement of `scaling_beBalanced` for
`beBalancedSubsystem`, with `|H|` odd in place of independent quotient checks and the dressed
distance in place of the distance.

**Scope restriction (odd lift):** `|H|` odd, the source's standing assumption. -/
theorem scaling_beBalancedSubsystem {r : ℕ} (t : J → G) (h : Matrix (Fin r) (J ⊕ J) F2)
    {s : H} (hs : ∀ g, g ∈ Subgroup.zpowers s) (hodd : Odd (Fintype.card H)) {α β : ℝ} {w : ℕ}
    (hα : 0 < α) (hβ : 0 < β)
    (hrow : (tannerMatrix (cayleyEdge t) h).RowWeightLe w)
    (hcol : (tannerMatrix (cayleyEdge t) h).ColWeightLe w)
    (hexp : IsExpanding (tannerMatrix (cayleyEdge t) h) α β)
    (hexpT : IsExpanding (tannerMatrix (cayleyEdge t) h)ᵀ α β)
    {Hc : Matrix R M F2} (hHc : Hc.rank = Fintype.card R) {dc : ℕ}
    (hdc : ∀ v, Hc *ᵥ v = 0 → v ≠ 0 → dc ≤ hammingNorm v) {ρ δ A : ℝ} (hA : 0 < A)
    (hρ : 0 ≤ ρ) (hδ : 0 ≤ δ)
    (hl : ρ * Fintype.card M ≤ finrank F2 (LinearCode.ofCheck Hc))
    (hdcm : δ * Fintype.card M ≤ dc)
    (hg1 : (Fintype.card H : ℝ) ^ 3 ≤ A * Fintype.card G)
    (hg2 : (Fintype.card G : ℝ) ≤ A * Fintype.card H ^ 3)
    (hm1 : (Fintype.card H : ℝ) ^ 2 ≤ A * Fintype.card M)
    (hm2 : (Fintype.card M : ℝ) ≤ A * Fintype.card H ^ 2) :
    let N : ℝ := Fintype.card (DistanceBalancing.Qubit (beComplex H t h s) R M)
    let K : ℝ := (beBalancedSubsystem H t h hs hodd Hc hHc).numLogical
    let γ : ℝ := min (min (α / 2) (α * β / 4)) (α * min β 1 / (4 * w))
    let c : ℝ := min (α / 2) (α * β / 4)
    let D₀ : ℕ := min (⌈γ * Fintype.card H⌉₊ * dc) ⌈c * (Fintype.card J * Fintype.card G)⌉₊
    (D₀ : ℕ∞) ≤ (beBalancedSubsystem H t h hs hodd Hc hHc).dressedDistance ∧
      (((Fintype.card J - r : ℕ) : ℝ) * ρ) ^ 5 * N ^ 4 ≤
        (((Fintype.card J + 2 * r : ℕ) : ℝ) * A ^ 2) ^ 4 * (A ^ 2 * K) ^ 5 ∧
      ((Fintype.card J + r : ℕ) : ℝ) ^ 4 * K ^ 5 ≤
        (((Fintype.card J + r : ℕ) : ℝ) * A ^ 2) ^ 5 * (A ^ 2 * N) ^ 4 ∧
      min (γ * δ) (c * Fintype.card J) ^ 5 * N ^ 3 ≤
        (((Fintype.card J + 2 * r : ℕ) : ℝ) * A ^ 2) ^ 3 * (A * D₀) ^ 5 := by
  intro N K γ c D₀
  obtain ⟨hNeq, hKlo, hKhi, hD⟩ :=
    parameters_beBalancedSubsystem H t h hs hodd hα hβ hrow hcol hexp hexpT hHc hdc
  have hhpos : (0 : ℝ) < Fintype.card H := by exact_mod_cast Fintype.card_pos
  have hR : Fintype.card R ≤ Fintype.card M := hHc ▸ Matrix.rank_le_card_width Hc
  have hlm : finrank F2 (LinearCode.ofCheck Hc) ≤ Fintype.card M := by
    have := Submodule.finrank_le (LinearCode.ofCheck Hc)
    rwa [Module.finrank_fintype_fun_eq_card] at this
  have hNle : N ≤ ((Fintype.card J + 2 * r : ℕ) : ℝ) *
      ((Fintype.card G : ℝ) * Fintype.card M) := by
    have : Fintype.card (DistanceBalancing.Qubit (beComplex H t h s) R M) ≤
        (Fintype.card J + 2 * r) * (Fintype.card G * Fintype.card M) := by
      rw [hNeq]
      have := Nat.mul_le_mul_left (r * Fintype.card G) hR
      calc (Fintype.card J + r) * Fintype.card G * Fintype.card M +
            r * Fintype.card G * Fintype.card R
          ≤ (Fintype.card J + r) * Fintype.card G * Fintype.card M +
            r * Fintype.card G * Fintype.card M := Nat.add_le_add_left this _
        _ = _ := by ring
    change ((Fintype.card (DistanceBalancing.Qubit (beComplex H t h s) R M) : ℕ) : ℝ) ≤ _
    exact_mod_cast this
  have hNge : ((Fintype.card J + r : ℕ) : ℝ) * ((Fintype.card G : ℝ) * Fintype.card M) ≤ N := by
    have : (Fintype.card J + r) * (Fintype.card G * Fintype.card M) ≤
        Fintype.card (DistanceBalancing.Qubit (beComplex H t h s) R M) := by
      rw [hNeq, ← mul_assoc]
      exact Nat.le_add_right _ _
    change _ ≤ ((Fintype.card (DistanceBalancing.Qubit (beComplex H t h s) R M) : ℕ) : ℝ)
    exact_mod_cast this
  have hγ0 : 0 ≤ γ := le_min (le_min (by positivity) (by positivity))
    (div_nonneg (mul_nonneg hα.le (le_min hβ.le zero_le_one)) (by positivity))
  have hc0 : 0 ≤ c := le_min (by positivity) (by positivity)
  refine ⟨hD, ?_, ?_, ?_⟩
  · refine scaling_rate (K := K) hhpos hA (by positivity) (by positivity) hρ (by positivity)
      (by positivity) (by positivity) hNle ?_ hl hg1 hm1 hg2 hm2
    change _ ≤ (((beBalancedSubsystem H t h hs hodd Hc hHc).numLogical : ℕ) : ℝ) * _
    exact_mod_cast hKlo
  · refine scaling_rate_upper (K := K)
      (l := (finrank F2 (LinearCode.ofCheck Hc) : ℝ)) hhpos hA (by positivity)
      (by positivity) (by positivity) (by positivity) hNge ?_ (by exact_mod_cast hlm) hg1 hm1
      hg2 hm2
    change (((beBalancedSubsystem H t h hs hodd Hc hHc).numLogical : ℕ) : ℝ) * _ ≤ _
    exact_mod_cast hKhi
  · refine scaling_distance (dc := (dc : ℝ)) (g := (Fintype.card G : ℝ)) hhpos hA
      (by positivity) hγ0 hδ (by positivity) (by positivity) (by positivity) hNle ?_ hdcm hg1
      hm1 hg2 hm2
    simp only [D₀, Nat.cast_min, Nat.cast_mul]
    refine min_le_min ?_ ?_
    · exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Nat.cast_nonneg _)
    · calc c * Fintype.card J * Fintype.card G = c * (Fintype.card J * Fintype.card G) := by ring
        _ ≤ _ := Nat.le_ceil _

end BE

end BalancedProductCodes
