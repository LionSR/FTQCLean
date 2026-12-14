/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Assumptions.NonMarkovianOverhead
import FTQCLean.FT.GenericThreshold
import Mathlib.Algebra.Order.Field.GeomSum

/-!
# Lemma 15.7 with truncated extended rectangles, and Theorem 15.5 for a general protocol

`FTQCLean.FT.Assumptions.NonMarkovian` proves the analytic part of Gottesman's Lemma 15.7 for
pairwise disjoint extended rectangles. This file proves the full lemma for the fault-tolerant
simulation `FT(C)` of a one-block circuit (`FTQCLean.FT.ExRec.BadRectangles`), with the truncated
exRecs of Procedure 14.1, and connects it to the generic exRec framework and to concatenation.

## The difficulty, and an erratum

For coherent and non-Markovian noise the level-`(k+1)` fault-path operators are
`W'_Ω = D ∘ ∑_{Φ ↦ Ω} W_Φ` (eq. (15.67)), and their superset sums are the decoded sums
`E'_S = D (∑_{Φ, S ⊆ bad Φ} W_Φ)` (eqs. (15.69)-(15.71)). A sum of operators cannot be bounded by
overestimating the set summed over, so the book rewrites the set `{Φ | S ⊆ bad Φ}` as a condition
on the faults inside the exRecs of `S` (eq. (15.72)) and applies inclusion-exclusion. With
truncation this rewriting is false: whether an exRec is bad depends on whether the next exRec is
bad, hence on faults outside it (`NonMarkovianLevel.badness_not_local`, a two-location
counterexample for `t = 1`).

The repair: the indicator of `{Φ | T ⊆ bad Φ}` is expanded with `[j bad] = [b_j] - [c_j] [j+1 bad]`
(`b_j`: more than `t` faults in the untruncated exRec of `j`; `c_j`: in the untruncated but not in
the truncated one) into chains `c_j ⋯ c_{k-1} b_k` from each vertex of `T` to the next one. Each
chain is an event local to the exRecs it crosses and forces more than `t` faults in the exRec of
`j` and one fault on every crossed EC link; the chains of distinct vertices of `T` live in
disjoint regions. Signed functions of the fault path are handled through *amplitude
representations* `G Φ = ∑_{Υ ⊆ Φ} a Υ` (`AmplitudeRep.HasRep`), whose cost `∑ |a Υ| q ^ |Υ|`
bounds `‖∑_Φ G Φ W_Φ‖` for every locally bounded weight, adds under sums and multiplies over
disjoint supports. The geometric series of chains gives the level map
`q ↦ p' = C(A, t + 1) (2 e q) ^ (t + 1) ρ (1 + 2 ρ)`, `ρ = (1 + 2 q) ^ A`, under the smallness
condition `2 e A q ρ ≤ 1 / 2`: the book's rate (15.66) times `ρ (1 + 2 ρ)`, a factor at most `5`
for `q ≤ 1 / (8 A)`.

## The model

* The fault paths are sets of locations of `FT(C)` (`StripExRec.Site`); `W` is any weight with
  values in a real normed space that is locally bounded (`IsLocallyBounded`) with a uniform rate
  `q`: Lemma 15.6 (`FTQCLean.FT.Assumptions.NonMarkovianModel`) or the purified coherent model.
* Badness is that of Procedure 14.1 with the criterion of Definition 14.4 (`StripExRec.bad`).
* The ideal decoder `D` is an additive map that does not increase norms (for instance the left
  multiplication by the \*-decoder unitary); eq. (15.62) is proved for a decoder that relabels
  the computational basis.
* Concatenation is assumed level by level, as in `FTQCLean.FT.GenericThreshold`: each level is a
  reduction `q ↦ c q ^ (t + 1)` of locally bounded weights, which `strip_step` provides for every
  `FT(C)`.

Not formalized: the malignant-set criterion (Definition 14.7) under coherent noise, multi-block
circuits, and the identification of the decoded operators with the logical circuit beyond the
Pauli-frame model of Lemma 14.5.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3: Lemma 15.7 (eqs. (15.59)-(15.90)), Claim 15.8, Theorem 15.5 (eqs. (15.91)-(15.102)),
with Procedure 14.1, Definition 14.4 and Lemma 14.5.

## Main definitions

* `AmplitudeRep.HasRep`: amplitude representations of signed functions of fault paths.
* `StripCoherent.stripRate`, `StripCoherent.SmallRate`: the level map and its domain.
* `NonMarkovianLevel.levelWeight`: the level-`(k+1)` operators `W'_Ω` of eq. (15.67).
* `NonMarkovianLevel.towerRate`: the level rates `p_th (q₀ / p_th) ^ ((t + 1) ^ l)`.

## Main statements

* `AmplitudeRep.norm_sum_smul_le`, `AmplitudeRep.HasRep.mul`, `AmplitudeRep.hasRep_indicator`:
  the amplitude bound, products over disjoint supports, and local events (Claim 15.8).
* `StripCoherent.badN_congr`: badness depends only on the exRecs from the vertex on.
* `StripCoherent.ind_badN`: the signed expansion of badness.
* `StripCoherent.hasRep_allBad`, `StripCoherent.norm_sum_superset_bad_le`: **Lemma 15.7 with
  truncated exRecs**, `‖∑_{T ⊆ bad Φ} W_Φ‖ ≤ p' ^ |T|`.
* `NonMarkovianLevel.sum_levelWeight`, `NonMarkovianLevel.sum_superset_levelWeight`,
  `NonMarkovianLevel.isLocallyBounded_stripLevelWeight`: eqs. (15.63)-(15.71) and (15.65).
* `PauliFrame.LocatedProtocol.nonMarkovian_levelReduction`: Lemma 15.7 for every located
  protocol, together with Lemma 14.5 (the decoded operators act ideally outside `Ω`).
* `NonMarkovianLevel.isLocallyBounded_tower`, `NonMarkovianLevel.norm_bad_le_tower`,
  `NonMarkovianLevel.exists_level_tower_lt`, `NonMarkovianLevel.exists_strip_threshold`:
  **Theorem 15.5** for a tower of level reductions, and a positive threshold for `FT(C)`.
* `NonMarkovianLevel.sum_decoded_eq`: the decoded output distribution, eq. (15.62).
* `NonMarkovianLevel.badness_not_local`: the erratum to eq. (15.72).
-/

open Finset

/-! ## Part 1: amplitude representations -/

namespace AmplitudeRep

variable {Loc : Type*} [Fintype Loc]

/-- A real function `G` of the fault paths has an *amplitude representation* supported in `C` of
cost at most `κ` at the rate `q`: `G Φ = ∑_{Υ ⊆ Φ} a Υ` for coefficients `a` vanishing outside the
subsets of `C`, with `∑_Υ |a Υ| q ^ |Υ| ≤ κ`. Then `∑_Φ G Φ W_Φ = ∑_Υ a Υ E_Υ` for every weight
`W` with superset sums `E_Υ`, so a locally bounded weight gives `‖∑_Φ G Φ W_Φ‖ ≤ κ`
(`norm_sum_smul_le`). This is the bookkeeping of Claim 15.8 (eqs. (15.74)-(15.84)): a sum of
operators over a set of fault paths is controlled by the signed expansion of the indicator of the
set, not by its size. -/
def HasRep (q : ℝ) (C : Finset Loc) (G : Finset Loc → ℝ) (κ : ℝ) : Prop :=
  ∃ a : Finset Loc → ℝ, (∀ Υ, a Υ ≠ 0 → Υ ⊆ C) ∧ (∀ Φ, G Φ = ∑ Υ ∈ Φ.powerset, a Υ) ∧
    ∑ Υ, |a Υ| * q ^ #Υ ≤ κ

section Basic

variable {q : ℝ} {C : Finset Loc} {G : Finset Loc → ℝ} {κ : ℝ}

theorem HasRep.mono (h : HasRep q C G κ) {C' : Finset Loc} (hC : C ⊆ C') {κ' : ℝ}
    (hκ : κ ≤ κ') : HasRep q C' G κ' := by
  obtain ⟨a, ha, hG, hc⟩ := h
  exact ⟨a, fun Υ h => (ha Υ h).trans hC, hG, hc.trans hκ⟩

theorem HasRep.congr (h : HasRep q C G κ) {G' : Finset Loc → ℝ} (hG : ∀ Φ, G Φ = G' Φ) :
    HasRep q C G' κ := by
  obtain ⟨a, ha, hG', hc⟩ := h
  exact ⟨a, ha, fun Φ => (hG Φ).symm.trans (hG' Φ), hc⟩

theorem HasRep.cost_nonneg (hq : 0 ≤ q) (h : HasRep q C G κ) : 0 ≤ κ := by
  obtain ⟨a, -, -, hc⟩ := h
  exact le_trans (sum_nonneg fun Υ _ => mul_nonneg (abs_nonneg _) (pow_nonneg hq _)) hc

/-- The constant function `1` costs `1`. -/
theorem hasRep_one : HasRep (Loc := Loc) q ∅ (fun _ => 1) 1 := by
  classical
  refine ⟨fun Υ => if Υ = ∅ then 1 else 0, fun Υ h => ?_, fun Φ => ?_, ?_⟩
  · by_cases hΥ : Υ = ∅
    · rw [hΥ]
    · exact absurd (ite_eq_right_iff.mpr fun h' => absurd h' hΥ) h
  · simp
  · rw [sum_eq_single (∅ : Finset Loc) (fun Υ _ hΥ => by simp [hΥ]) (by simp)]
    simp

theorem HasRep.neg (h : HasRep q C G κ) : HasRep q C (fun Φ => -G Φ) κ := by
  obtain ⟨a, ha, hG, hc⟩ := h
  refine ⟨fun Υ => -a Υ, fun Υ h => ha Υ (neg_ne_zero.mp h), fun Φ => by
    simp only; rw [hG, sum_neg_distrib], by simpa using hc⟩

end Basic

variable [DecidableEq Loc] {q : ℝ} {C D : Finset Loc} {G H : Finset Loc → ℝ} {κ κ' : ℝ}

/-- **The amplitude bound**: a weight that is locally bounded with the uniform rate `q`, summed
against a function with an amplitude representation of cost `κ`, has norm at most `κ`. -/
theorem norm_sum_smul_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {W : Finset Loc → E} (hW : IsLocallyBounded W fun _ => q) (h : HasRep q C G κ) :
    ‖∑ Φ, G Φ • W Φ‖ ≤ κ := by
  obtain ⟨a, -, hG, hκ⟩ := h
  have hsum : ∑ Φ, G Φ • W Φ = ∑ Υ, a Υ • ∑ Φ with Υ ⊆ Φ, W Φ := by
    simp_rw [hG, sum_smul, smul_sum]
    refine sum_comm' fun Φ Υ => ?_
    simp [mem_powerset]
  rw [hsum]
  refine (norm_sum_le _ _).trans (le_trans (sum_le_sum fun Υ _ => ?_) hκ)
  rw [norm_smul, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  simpa [prod_const] using hW Υ

theorem HasRep.add (h₁ : HasRep q C G κ) (h₂ : HasRep q D H κ') (hq : 0 ≤ q) :
    HasRep q (C ∪ D) (fun Φ => G Φ + H Φ) (κ + κ') := by
  obtain ⟨a, ha, hG, hc⟩ := h₁
  obtain ⟨b, hb, hH, hc'⟩ := h₂
  refine ⟨fun Υ => a Υ + b Υ, fun Υ h => ?_, fun Φ => by
    simp only; rw [hG, hH, sum_add_distrib], ?_⟩
  · simp only at h
    by_cases haΥ : a Υ = 0
    · rw [haΥ, zero_add] at h
      exact (hb Υ h).trans subset_union_right
    · exact (ha Υ haΥ).trans subset_union_left
  · calc ∑ Υ, |a Υ + b Υ| * q ^ #Υ ≤ ∑ Υ, (|a Υ| * q ^ #Υ + |b Υ| * q ^ #Υ) :=
          sum_le_sum fun Υ _ => by
            rw [← add_mul]
            exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (pow_nonneg hq _)
      _ ≤ κ + κ' := by rw [sum_add_distrib]; exact add_le_add hc hc'

theorem HasRep.sub (h₁ : HasRep q C G κ) (h₂ : HasRep q D H κ') (hq : 0 ≤ q) :
    HasRep q (C ∪ D) (fun Φ => G Φ - H Φ) (κ + κ') :=
  (h₁.add h₂.neg hq).congr fun _ => (sub_eq_add_neg _ _).symm

omit [Fintype Loc] in
theorem union_sdiff_of_subset' (Υ C : Finset Loc) : Υ ∩ C ∪ Υ \ C = Υ := by
  ext x
  by_cases hx : x ∈ C <;> simp []

omit [Fintype Loc] in
/-- The subsets of `S` split along `C`: `Υ ↦ (Υ ∩ C, Υ \ C)`. -/
theorem sum_powerset_eq_sum_inter_sdiff {M : Type*} [AddCommMonoid M] (S C : Finset Loc)
    (f : Finset Loc → M) :
    ∑ Υ ∈ S.powerset, f Υ = ∑ Υ₁ ∈ (S ∩ C).powerset, ∑ Υ₂ ∈ (S \ C).powerset, f (Υ₁ ∪ Υ₂) := by
  rw [← sum_product']
  refine sum_nbij' (fun Υ => (Υ ∩ C, Υ \ C)) (fun p => p.1 ∪ p.2) ?_ ?_ ?_ ?_ ?_
  · intro Υ hΥ
    simp only [mem_product, mem_powerset] at hΥ ⊢
    exact ⟨inter_subset_inter_right hΥ, sdiff_subset_sdiff hΥ le_rfl⟩
  · intro p hp
    simp only [mem_product, mem_powerset] at hp ⊢
    exact union_subset (hp.1.trans inter_subset_left) (hp.2.trans sdiff_subset)
  · intro Υ _
    exact union_sdiff_of_subset' Υ C
  · intro p hp
    simp only [mem_product, mem_powerset] at hp
    have h1 : p.1 ⊆ C := hp.1.trans inter_subset_right
    have h2 : Disjoint p.2 C := disjoint_of_subset_left hp.2 sdiff_disjoint
    refine Prod.ext ?_ ?_
    · rw [union_inter_distrib_right, inter_eq_left.mpr h1, disjoint_iff_inter_eq_empty.mp h2,
        union_empty]
    · rw [union_sdiff_distrib, sdiff_eq_empty_iff_subset.mpr h1, empty_union,
        sdiff_eq_self_of_disjoint h2]
  · intro Υ _
    rw [union_sdiff_of_subset' Υ C]

/-- **Products over disjoint supports**: amplitude representations supported in disjoint sets
multiply, and so do their costs. -/
theorem HasRep.mul (h₁ : HasRep q C G κ) (h₂ : HasRep q D H κ') (hCD : Disjoint C D)
    (hq : 0 ≤ q) : HasRep q (C ∪ D) (fun Φ => G Φ * H Φ) (κ * κ') := by
  obtain ⟨a, ha, hG, hc⟩ := h₁
  obtain ⟨b, hb, hH, hc'⟩ := h₂
  have hsa : ∀ Φ : Finset Loc, ∑ Υ ∈ (Φ ∩ C).powerset, a Υ = ∑ Υ ∈ Φ.powerset, a Υ := by
    intro Φ
    refine sum_subset (powerset_mono.mpr inter_subset_left) fun Υ hΥ hΥ' => ?_
    by_contra hne
    exact hΥ' (mem_powerset.mpr (subset_inter (mem_powerset.mp hΥ) (ha Υ hne)))
  have hsb : ∀ Φ : Finset Loc, ∑ Υ ∈ (Φ \ C).powerset, b Υ = ∑ Υ ∈ Φ.powerset, b Υ := by
    intro Φ
    refine sum_subset (powerset_mono.mpr sdiff_subset) fun Υ hΥ hΥ' => ?_
    by_contra hne
    refine hΥ' (mem_powerset.mpr fun x hx => mem_sdiff.mpr ⟨mem_powerset.mp hΥ hx, fun hxC => ?_⟩)
    exact disjoint_left.mp hCD hxC (hb Υ hne hx)
  have hsplit : ∀ Υ₁ Υ₂ : Finset Loc, Υ₁ ⊆ C → Disjoint Υ₂ C →
      (Υ₁ ∪ Υ₂) ∩ C = Υ₁ ∧ (Υ₁ ∪ Υ₂) \ C = Υ₂ := fun Υ₁ Υ₂ h1 h2 =>
    ⟨by rw [union_inter_distrib_right, inter_eq_left.mpr h1, disjoint_iff_inter_eq_empty.mp h2,
        union_empty],
      by rw [union_sdiff_distrib, sdiff_eq_empty_iff_subset.mpr h1, empty_union,
        sdiff_eq_self_of_disjoint h2]⟩
  refine ⟨fun Υ => a (Υ ∩ C) * b (Υ \ C), fun Υ h => ?_, fun Φ => ?_, ?_⟩
  · have hb' := hb _ (right_ne_zero_of_mul h)
    intro x hx
    by_cases hxC : x ∈ C
    · exact mem_union_left _ hxC
    · exact mem_union_right _ (hb' (mem_sdiff.mpr ⟨hx, hxC⟩))
  · simp only
    rw [hG, hH, ← hsa, ← hsb, sum_mul_sum, sum_powerset_eq_sum_inter_sdiff Φ C]
    refine sum_congr rfl fun Υ₁ hΥ₁ => sum_congr rfl fun Υ₂ hΥ₂ => ?_
    have h1 : Υ₁ ⊆ C := (mem_powerset.mp hΥ₁).trans inter_subset_right
    have h2 : Disjoint Υ₂ C := disjoint_of_subset_left (mem_powerset.mp hΥ₂) sdiff_disjoint
    rw [(hsplit Υ₁ Υ₂ h1 h2).1, (hsplit Υ₁ Υ₂ h1 h2).2]
  · have hA : 0 ≤ ∑ Υ, |a Υ| * q ^ #Υ :=
      sum_nonneg fun Υ _ => mul_nonneg (abs_nonneg _) (pow_nonneg hq _)
    have hB : 0 ≤ ∑ Υ, |b Υ| * q ^ #Υ :=
      sum_nonneg fun Υ _ => mul_nonneg (abs_nonneg _) (pow_nonneg hq _)
    calc ∑ Υ, |a (Υ ∩ C) * b (Υ \ C)| * q ^ #Υ
        = ∑ Υ ∈ (univ : Finset Loc).powerset, |a (Υ ∩ C) * b (Υ \ C)| * q ^ #Υ := by
          rw [powerset_univ]
      _ = ∑ Υ₁ ∈ (univ ∩ C).powerset, ∑ Υ₂ ∈ (univ \ C).powerset,
            (|a Υ₁| * q ^ #Υ₁) * (|b Υ₂| * q ^ #Υ₂) := by
          rw [sum_powerset_eq_sum_inter_sdiff univ C]
          refine sum_congr rfl fun Υ₁ hΥ₁ => sum_congr rfl fun Υ₂ hΥ₂ => ?_
          have h1 : Υ₁ ⊆ C := (mem_powerset.mp hΥ₁).trans inter_subset_right
          have h2 : Disjoint Υ₂ C := disjoint_of_subset_left (mem_powerset.mp hΥ₂) sdiff_disjoint
          rw [(hsplit Υ₁ Υ₂ h1 h2).1, (hsplit Υ₁ Υ₂ h1 h2).2, abs_mul,
            card_union_of_disjoint (disjoint_of_subset_left h1 h2.symm), pow_add]
          ring
      _ = (∑ Υ₁ ∈ (univ ∩ C).powerset, |a Υ₁| * q ^ #Υ₁) *
            ∑ Υ₂ ∈ (univ \ C).powerset, |b Υ₂| * q ^ #Υ₂ := by rw [sum_mul_sum]
      _ ≤ (∑ Υ, |a Υ| * q ^ #Υ) * ∑ Υ, |b Υ| * q ^ #Υ := by
          refine mul_le_mul (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun Υ _ _ =>
            mul_nonneg (abs_nonneg _) (pow_nonneg hq _))
            (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun Υ _ _ =>
            mul_nonneg (abs_nonneg _) (pow_nonneg hq _))
            (sum_nonneg fun Υ _ => mul_nonneg (abs_nonneg _) (pow_nonneg hq _)) hA
      _ ≤ κ * κ' := mul_le_mul hc hc' hB (hA.trans hc)

omit [Fintype Loc] [DecidableEq Loc] in
/-- **Möbius inversion on the Boolean lattice**:
`∑_{Υ ⊆ S} ∑_{Ξ ⊆ Υ} (-1)^{|Υ| - |Ξ|} G Ξ = G S`. -/
theorem sum_powerset_moebius (G : Finset Loc → ℝ) (S : Finset Loc) :
    ∑ Υ ∈ S.powerset, ∑ Ξ ∈ Υ.powerset, (-1 : ℝ) ^ (#Υ - #Ξ) * G Ξ = G S := by
  classical
  rw [sum_comm' (t' := S.powerset) (s' := fun Ξ => Icc Ξ S) fun Υ Ξ => by
    simp only [mem_powerset, mem_Icc]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨⟨h2, h1⟩, h2.trans h1⟩
    · rintro ⟨⟨h1, h2⟩, -⟩; exact ⟨h2, h1⟩]
  simp_rw [← sum_mul]
  rw [sum_eq_single S]
  · simp
  · intro Ξ hΞ hne
    have hsub := mem_powerset.mp hΞ
    have hd : ∀ V ∈ (S \ Ξ).powerset, Disjoint Ξ V := fun V hV =>
      disjoint_left.mpr fun x hx hxV => (mem_sdiff.mp (mem_powerset.mp hV hxV)).2 hx
    rw [Icc_eq_image_powerset hsub, sum_image]
    · have hpow : ∀ V ∈ (S \ Ξ).powerset, (-1 : ℝ) ^ (#(Ξ ∪ V) - #Ξ) = (-1) ^ #V := by
        intro V hV
        rw [card_union_of_disjoint (hd V hV), Nat.add_sub_cancel_left]
      have hz := congrArg (Int.cast (R := ℝ)) (sum_powerset_neg_one_pow_card (x := S \ Ξ))
      push_cast at hz
      rw [sum_congr rfl hpow, hz]
      have hne' : S \ Ξ ≠ ∅ := fun h => hne (Subset.antisymm hsub (sdiff_eq_empty_iff_subset.mp h))
      simp [hne']
    · intro V hV V' hV' h
      have h' := congrArg (· \ Ξ) h
      simpa [union_sdiff_cancel_left (hd V (mem_coe.mp hV)),
        union_sdiff_cancel_left (hd V' (mem_coe.mp hV'))] using h'
  · intro h
    exact absurd (mem_powerset_self S) h

/-- **The amplitude representation of a local event** (Gottesman, eqs. (15.79)-(15.84)). Let `E`
be a set of fault paths that only depends on the faults inside `C`, and let every `Ξ ⊆ C` in `E`
satisfy an upward-closed condition `U`. Then the indicator of `E` has an amplitude representation
supported in `C` of cost `∑_{Υ ⊆ C, U Υ} (2 q) ^ |Υ|`: as in the book, a positive sum over the
sets satisfying `U`, each counted `2 ^ |Υ|` times. The condition `U` may overestimate `E`. -/
theorem hasRep_indicator (hq : 0 ≤ q) {E U : Finset Loc → Prop} [DecidablePred E]
    [DecidablePred U] (C : Finset Loc) (hloc : ∀ Φ, E Φ ↔ E (Φ ∩ C)) (hEU : ∀ Ξ, E Ξ → U Ξ)
    (hU : ∀ Ξ Υ, Ξ ⊆ Υ → U Ξ → U Υ) :
    HasRep q C (fun Φ => if E Φ then 1 else 0) (∑ Υ ∈ C.powerset with U Υ, (2 * q) ^ #Υ) := by
  set G : Finset Loc → ℝ := fun Φ => if E Φ then 1 else 0 with hGdef
  refine ⟨fun Υ => if Υ ⊆ C then ∑ Ξ ∈ Υ.powerset, (-1 : ℝ) ^ (#Υ - #Ξ) * G Ξ else 0,
    fun Υ h => ?_, fun Φ => ?_, ?_⟩
  · by_contra hc
    exact h (ite_eq_right_iff.mpr fun h' => absurd h' hc)
  · simp only
    rw [← sum_filter, show Φ.powerset.filter (· ⊆ C) = (Φ ∩ C).powerset by
      ext Υ; simp [subset_inter_iff], sum_powerset_moebius]
    simp only [hGdef, ← hloc Φ]
  · have hzero : ∀ Υ ∈ (univ : Finset (Finset Loc)), Υ ∉ C.powerset →
        |(if Υ ⊆ C then ∑ Ξ ∈ Υ.powerset, (-1 : ℝ) ^ (#Υ - #Ξ) * G Ξ else 0)| * q ^ #Υ = 0 :=
      fun Υ _ hΥ => by rw [ite_eq_right_iff.mpr fun h => absurd (mem_powerset.mpr h) hΥ]; simp
    rw [← sum_subset (subset_univ C.powerset) hzero, sum_filter]
    refine sum_le_sum fun Υ hΥ => ?_
    rw [ite_eq_left (mem_powerset.mp hΥ)]
    have habs : |∑ Ξ ∈ Υ.powerset, (-1 : ℝ) ^ (#Υ - #Ξ) * G Ξ| ≤
        #(Υ.powerset.filter E) := by
      refine (abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
      rw [card_filter, Nat.cast_sum]
      refine sum_congr rfl fun Ξ _ => ?_
      simp only [hGdef, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      split_ifs <;> simp
    split_ifs with hUΥ
    · calc |∑ Ξ ∈ Υ.powerset, (-1 : ℝ) ^ (#Υ - #Ξ) * G Ξ| * q ^ #Υ
          ≤ (#(Υ.powerset.filter E) : ℝ) * q ^ #Υ :=
            mul_le_mul_of_nonneg_right habs (pow_nonneg hq _)
        _ ≤ (2 ^ #Υ : ℝ) * q ^ #Υ := by
            refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hq _)
            have := card_le_card (filter_subset E Υ.powerset)
            rw [card_powerset] at this
            exact_mod_cast this
        _ = (2 * q) ^ #Υ := (mul_pow _ _ _).symm
    · have he : Υ.powerset.filter E = ∅ :=
        filter_false_of_mem fun Ξ hΞ hE => hUΥ (hU Ξ Υ (mem_powerset.mp hΞ) (hEU Ξ hE))
      rw [he, card_empty, Nat.cast_zero] at habs
      have : |∑ Ξ ∈ Υ.powerset, (-1 : ℝ) ^ (#Υ - #Ξ) * G Ξ| = 0 :=
        le_antisymm habs (abs_nonneg _)
      rw [this, zero_mul]

/-! ### Positive sums over disjoint blocks -/

omit [Fintype Loc] in
/-- Splitting a subset of a disjoint union of blocks into its pieces, with a threshold `θ i` on
the block `i`: a positive weight multiplicative over the blocks sums to at most the product over
the blocks (the counting of eqs. (15.85)-(15.89)). -/
theorem sum_pow_le_prod_blocks {ι : Type*} (T : Finset ι) (R : ι → Finset Loc)
    (hR : (T : Set ι).PairwiseDisjoint R) (θ : ι → ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ∑ Υ ∈ (T.biUnion R).powerset with ∀ i ∈ T, θ i ≤ #(Υ ∩ R i), x ^ #Υ ≤
      ∏ i ∈ T, ∑ Y ∈ (R i).powerset with θ i ≤ #Y, x ^ #Y := by
  classical
  rw [prod_sum]
  let φ : Finset Loc → ∀ i ∈ T, Finset Loc := fun Υ i _ => Υ ∩ R i
  have hpieces : ∀ Υ ∈ (T.biUnion R).powerset, Υ = T.biUnion fun i => Υ ∩ R i := by
    intro Υ hΥ
    rw [← inter_biUnion, inter_eq_left.mpr (mem_powerset.mp hΥ)]
  have hcard : ∀ Υ ∈ (T.biUnion R).powerset, #Υ = ∑ i ∈ T, #(Υ ∩ R i) := by
    intro Υ hΥ
    conv_lhs => rw [hpieces Υ hΥ]
    refine card_biUnion fun i hi j hj hij => ?_
    exact Disjoint.mono inter_subset_right inter_subset_right (hR hi hj hij)
  have hinj : Set.InjOn φ ↑((T.biUnion R).powerset.filter
      fun Υ => ∀ i ∈ T, θ i ≤ #(Υ ∩ R i)) := by
    intro Υ hΥ Υ' hΥ' h
    rw [hpieces Υ (mem_filter.mp hΥ).1, hpieces Υ' (mem_filter.mp hΥ').1]
    refine biUnion_congr rfl fun i hi => ?_
    exact congrFun (congrFun h i) hi
  calc ∑ Υ ∈ (T.biUnion R).powerset with ∀ i ∈ T, θ i ≤ #(Υ ∩ R i), x ^ #Υ
      = ∑ Υ ∈ (T.biUnion R).powerset with ∀ i ∈ T, θ i ≤ #(Υ ∩ R i),
          ∏ i ∈ T.attach, x ^ #(φ Υ i.val i.property) := by
        refine sum_congr rfl fun Υ hΥ => ?_
        rw [hcard Υ (mem_filter.mp hΥ).1, ← prod_pow_eq_pow_sum]
        exact (prod_attach T fun i => x ^ #(Υ ∩ R i)).symm
    _ = ∑ g ∈ ((T.biUnion R).powerset.filter fun Υ => ∀ i ∈ T, θ i ≤ #(Υ ∩ R i)).image φ,
          ∏ i ∈ T.attach, x ^ #(g i.val i.property) :=
        (sum_image (f := fun g : ∀ i ∈ T, Finset Loc => ∏ i ∈ T.attach, x ^ #(g i.val i.property))
          hinj).symm
    _ ≤ ∑ g ∈ T.pi fun i => (R i).powerset.filter fun Y => θ i ≤ #Y,
          ∏ i ∈ T.attach, x ^ #(g i.val i.property) := by
        refine sum_le_sum_of_subset_of_nonneg ?_ fun g _ _ => prod_nonneg fun i _ =>
          pow_nonneg hx _
        intro g hg
        obtain ⟨Υ, hΥ, rfl⟩ := mem_image.mp hg
        refine mem_pi.mpr fun i hi => mem_filter.mpr ⟨mem_powerset.mpr inter_subset_right, ?_⟩
        exact (mem_filter.mp hΥ).2 i hi

omit [Fintype Loc] in
/-- **Counting witnesses inside a region** (eqs. (15.85)-(15.90)): the sets `Υ ⊆ C` meeting each
of the disjoint blocks `R i ⊆ C` in at least `θ i` locations have total weight at most the product
of the block sums times `(1 + x) ^ |C|`, the factor for the locations of `C` outside the blocks
(present because `C` may contain overlaps of exRecs that carry no witness). -/
theorem sum_witness_le {ι : Type*} (C : Finset Loc) (T : Finset ι) (R : ι → Finset Loc)
    (hR : (T : Set ι).PairwiseDisjoint R) (hRC : ∀ i ∈ T, R i ⊆ C) (θ : ι → ℕ) {x : ℝ}
    (hx : 0 ≤ x) :
    ∑ Υ ∈ C.powerset with ∀ i ∈ T, θ i ≤ #(Υ ∩ R i), x ^ #Υ ≤
      (∏ i ∈ T, ∑ Y ∈ (R i).powerset with θ i ≤ #Y, x ^ #Y) * (1 + x) ^ #C := by
  classical
  set B := T.biUnion R with hBdef
  have hBC : B ⊆ C := biUnion_subset.mpr hRC
  rw [sum_filter, sum_powerset_eq_sum_inter_sdiff C B, inter_eq_right.mpr hBC]
  have key : ∀ Υ₁ ∈ B.powerset, ∀ Υ₂ ∈ (C \ B).powerset,
      (if ∀ i ∈ T, θ i ≤ #((Υ₁ ∪ Υ₂) ∩ R i) then x ^ #(Υ₁ ∪ Υ₂) else 0) =
      (if ∀ i ∈ T, θ i ≤ #(Υ₁ ∩ R i) then x ^ #Υ₁ else 0) * x ^ #Υ₂ := by
    intro Υ₁ h1 Υ₂ h2
    have h1' := mem_powerset.mp h1
    have h2' := mem_powerset.mp h2
    have hd : Disjoint Υ₁ Υ₂ :=
      disjoint_left.mpr fun y hy hy2 => (mem_sdiff.mp (h2' hy2)).2 (h1' hy)
    have hiR : ∀ i ∈ T, (Υ₁ ∪ Υ₂) ∩ R i = Υ₁ ∩ R i := by
      intro i hi
      ext y
      simp only [mem_inter, mem_union]
      constructor
      · rintro ⟨hy | hy, hyR⟩
        · exact ⟨hy, hyR⟩
        · exact absurd (mem_biUnion.mpr ⟨i, hi, hyR⟩) (mem_sdiff.mp (h2' hy)).2
      · rintro ⟨hy, hyR⟩
        exact ⟨Or.inl hy, hyR⟩
    have hc : (∀ i ∈ T, θ i ≤ #((Υ₁ ∪ Υ₂) ∩ R i)) ↔ ∀ i ∈ T, θ i ≤ #(Υ₁ ∩ R i) :=
      forall₂_congr fun i hi => by rw [hiR i hi]
    by_cases h : ∀ i ∈ T, θ i ≤ #(Υ₁ ∩ R i)
    · rw [ite_eq_left (hc.mpr h), ite_eq_left h, card_union_of_disjoint hd, pow_add]
    · rw [ite_eq_right (fun h' => h (hc.mp h')), ite_eq_right h, zero_mul]
  rw [sum_congr rfl fun Υ₁ h1 => sum_congr rfl fun Υ₂ h2 => key Υ₁ h1 Υ₂ h2]
  simp_rw [← mul_sum]
  rw [← sum_mul]
  have h2 : ∑ Υ₂ ∈ (C \ B).powerset, x ^ #Υ₂ = (1 + x) ^ #(C \ B) := by
    have h := sum_pow_mul_eq_add_pow x 1 (C \ B)
    simpa [add_comm] using h
  rw [h2, ← sum_filter]
  exact mul_le_mul (sum_pow_le_prod_blocks T R hR θ hx)
    (pow_le_pow_right₀ (by linarith) (card_le_card sdiff_subset)) (pow_nonneg (by linarith) _)
    (prod_nonneg fun i _ => sum_nonneg fun Y _ => pow_nonneg hx _)

end AmplitudeRep

/-! ## Part 2: Procedure 14.1 under coherent noise -/

namespace StripCoherent

open StripExRec AmplitudeRep

variable {n : ℕ} {Le Lp Lm : Type*} {Lg : Fin n → Type*}

set_option hygiene false in
/-- The locations of `FT(C)` for the one-block circuit with `n` gates. -/
local notation "𝕊" => Site n Le Lp Lm Lg

/-! ### The position of a location in the chain of exRecs -/

/-- The last vertex whose exRec contains the location: the vertex after an EC link, and the vertex
of a gadget. -/
def hiS : 𝕊 → ℕ
  | Sum.inl (k, _) => k.val + 1
  | Sum.inr (Sum.inl _) => 0
  | Sum.inr (Sum.inr (Sum.inl ⟨i, _⟩)) => i.val + 1
  | Sum.inr (Sum.inr (Sum.inr _)) => n + 1

/-- The first vertex whose exRec contains the location: the vertex before an EC link, and the
vertex of a gadget. -/
def loS : 𝕊 → ℕ
  | Sum.inl (k, _) => k.val
  | Sum.inr (Sum.inl _) => 0
  | Sum.inr (Sum.inr (Sum.inl ⟨i, _⟩)) => i.val + 1
  | Sum.inr (Sum.inr (Sum.inr _)) => n + 1

theorem hiS_le (x : 𝕊) : hiS x ≤ n + 1 := by
  rcases x with ⟨k, a⟩ | a | ⟨i, a⟩ | a <;> simp only [hiS] <;> omega

theorem loS_le_hiS (x : 𝕊) : loS x ≤ hiS x := by
  rcases x with ⟨k, a⟩ | a | ⟨i, a⟩ | a <;> simp [hiS, loS]

theorem hiS_le_loS_add_one (x : 𝕊) : hiS x ≤ loS x + 1 := by
  rcases x with ⟨k, a⟩ | a | ⟨i, a⟩ | a <;> simp [hiS, loS]

/-- An exRec of the vertex `j` (truncated when `cut`) contains exactly the locations whose range of
vertices contains `j` (whose last vertex is `j`). -/
theorem inExRec_iff (j : Fin (n + 2)) (cut : Bool) (x : 𝕊) :
    inExRec j cut x = true ↔ (if cut then j.val = hiS x else loS x ≤ j.val ∧ j.val ≤ hiS x) := by
  rcases x with ⟨k, a⟩ | a | ⟨i, a⟩ | a <;> cases cut <;> simp [inExRec, hiS, loS] <;> omega

variable [Fintype Le] [Fintype Lp] [Fintype Lm] [∀ i, Fintype (Lg i)]

/-- The untruncated exRec of the vertex `j`, empty for `j > n + 1`. -/
def fullN (j : ℕ) : Finset 𝕊 :=
  univ.filter fun x => loS x ≤ j ∧ j ≤ hiS x

/-- The truncated exRec of the vertex `j` (its leading EC and its gadget), empty for `j > n + 1`. -/
def truncN (j : ℕ) : Finset 𝕊 :=
  univ.filter fun x => j = hiS x

/-- The locations of the EC gadget on the link `k` (between the vertices `k` and `k + 1`). -/
def linkN (k : ℕ) : Finset 𝕊 :=
  univ.filter fun x => loS x = k ∧ hiS x = k + 1

/-- The locations of the exRecs of the vertices from `m` on: the region on which the badness of
the vertices from `m` on depends. -/
def fut (m : ℕ) : Finset 𝕊 :=
  univ.filter fun x => m ≤ hiS x

@[simp] theorem mem_fullN {j : ℕ} {x : 𝕊} : x ∈ fullN j ↔ loS x ≤ j ∧ j ≤ hiS x := by
  simp [fullN]

@[simp] theorem mem_truncN {j : ℕ} {x : 𝕊} : x ∈ truncN j ↔ j = hiS x := by
  simp [truncN]

@[simp] theorem mem_linkN {k : ℕ} {x : 𝕊} : x ∈ linkN k ↔ loS x = k ∧ hiS x = k + 1 := by
  simp [linkN]

@[simp] theorem mem_fut {m : ℕ} {x : 𝕊} : x ∈ fut m ↔ m ≤ hiS x := by
  simp [fut]

theorem exRec_false_eq (j : Fin (n + 2)) :
    exRec (Le := Le) (Lp := Lp) (Lm := Lm) (Lg := Lg) j false = fullN j.val := by
  ext x
  simp [mem_exRec, inExRec_iff]

theorem exRec_true_eq (j : Fin (n + 2)) :
    exRec (Le := Le) (Lp := Lp) (Lm := Lm) (Lg := Lg) j true = truncN j.val := by
  ext x
  simp [mem_exRec, inExRec_iff]

theorem truncN_subset_fullN (j : ℕ) : truncN (Le := Le) (Lp := Lp) (Lm := Lm) (Lg := Lg) j ⊆
    fullN j := fun x hx => by
  have := loS_le_hiS x
  simp only [mem_truncN, mem_fullN] at hx ⊢
  omega

theorem fullN_last :
    fullN (Le := Le) (Lp := Lp) (Lm := Lm) (Lg := Lg) (n + 1) = truncN (n + 1) := by
  ext x
  have := hiS_le x
  have := loS_le_hiS x
  simp only [mem_fullN, mem_truncN]
  constructor
  · rintro ⟨-, h⟩; omega
  · intro h; omega

theorem linkN_subset_fullN (k : ℕ) : linkN (Le := Le) (Lp := Lp) (Lm := Lm) (Lg := Lg) k ⊆
    fullN (k + 1) := fun x hx => by
  simp only [mem_linkN, mem_fullN] at hx ⊢
  omega

theorem disjoint_linkN_fullN {i j : ℕ} (h : j < i) :
    Disjoint (linkN (Le := Le) (Lp := Lp) (Lm := Lm) (Lg := Lg) i) (fullN j) :=
  disjoint_left.mpr fun x hx hx' => by
    simp only [mem_linkN, mem_fullN] at hx hx'
    omega

theorem disjoint_linkN {i i' : ℕ} (h : i ≠ i') :
    Disjoint (linkN (Le := Le) (Lp := Lp) (Lm := Lm) (Lg := Lg) i) (linkN i') :=
  disjoint_left.mpr fun x hx hx' => by
    simp only [mem_linkN] at hx hx'
    omega

theorem fullN_subset_fut {m i : ℕ} (h : m ≤ i) :
    fullN (Le := Le) (Lp := Lp) (Lm := Lm) (Lg := Lg) i ⊆ fut m := fun x hx => by
  simp only [mem_fullN, mem_fut] at hx ⊢
  omega

theorem truncN_subset_fut {m i : ℕ} (h : m ≤ i) :
    truncN (Le := Le) (Lp := Lp) (Lm := Lm) (Lg := Lg) i ⊆ fut m :=
  (truncN_subset_fullN i).trans (fullN_subset_fut h)

theorem fut_anti {m m' : ℕ} (h : m ≤ m') :
    fut (Le := Le) (Lp := Lp) (Lm := Lm) (Lg := Lg) m' ⊆ fut m := fun x hx => by
  simp only [mem_fut] at hx ⊢
  omega

/-- A truncated exRec does not meet the exRecs of the later vertices. -/
theorem disjoint_truncN_fut {l m : ℕ} (h : l + 1 ≤ m) :
    Disjoint (truncN (Le := Le) (Lp := Lp) (Lm := Lm) (Lg := Lg) l) (fut m) :=
  disjoint_left.mpr fun x hx hx' => by
    simp only [mem_truncN, mem_fut] at hx hx'
    omega

variable [DecidableEq Le] [DecidableEq Lp] [DecidableEq Lm] [∀ i, DecidableEq (Lg i)]

theorem fullN_sdiff_truncN (j : ℕ) : fullN (Le := Le) (Lp := Lp) (Lm := Lm) (Lg := Lg) j \
    truncN j ⊆ linkN j := fun x hx => by
  have := hiS_le_loS_add_one x
  simp only [mem_sdiff, mem_fullN, mem_truncN, mem_linkN] at hx ⊢
  omega

/-- The locations of the exRecs of the vertices `j, …, k - 1`. -/
def spanLt (j k : ℕ) : Finset 𝕊 :=
  (Ico j k).biUnion fullN

theorem mem_spanLt {j k : ℕ} {x : 𝕊} : x ∈ spanLt j k ↔ ∃ i, j ≤ i ∧ i < k ∧ x ∈ fullN i := by
  simp [spanLt, and_assoc]

theorem fullN_subset_spanLt {j k i : ℕ} (hj : j ≤ i) (hk : i < k) :
    fullN (Le := Le) (Lp := Lp) (Lm := Lm) (Lg := Lg) i ⊆ spanLt j k :=
  fun _ hx => mem_spanLt.mpr ⟨i, hj, hk, hx⟩

theorem spanLt_mono {j k k' : ℕ} (h : k ≤ k') :
    spanLt (Le := Le) (Lp := Lp) (Lm := Lm) (Lg := Lg) j k ⊆ spanLt j k' := fun x hx => by
  obtain ⟨i, hji, hik, hxi⟩ := mem_spanLt.mp hx
  exact mem_spanLt.mpr ⟨i, hji, by omega, hxi⟩

theorem spanLt_subset_fut (j k : ℕ) :
    spanLt (Le := Le) (Lp := Lp) (Lm := Lm) (Lg := Lg) j k ⊆ fut j := fun x hx => by
  obtain ⟨i, hji, -, hxi⟩ := mem_spanLt.mp hx
  exact fullN_subset_fut hji hxi

/-- The exRecs of the vertices before `k` do not meet those of the vertices from `k + 1` on. -/
theorem disjoint_spanLt_fut {j k m : ℕ} (h : k + 1 ≤ m) :
    Disjoint (spanLt (Le := Le) (Lp := Lp) (Lm := Lm) (Lg := Lg) j k) (fut m) :=
  disjoint_left.mpr fun x hx hx' => by
    obtain ⟨i, -, hik, hxi⟩ := mem_spanLt.mp hx
    have := hiS_le_loS_add_one x
    simp only [mem_fullN, mem_fut] at hxi hx'
    omega

theorem card_spanLt_le {A : ℕ}
    (hA : ∀ j, #(fullN (Le := Le) (Lp := Lp) (Lm := Lm) (Lg := Lg) j) ≤ A) (j k : ℕ) :
    #(spanLt (Le := Le) (Lp := Lp) (Lm := Lm) (Lg := Lg) j k) ≤ (k - j) * A := by
  refine card_biUnion_le.trans ?_
  calc ∑ i ∈ Ico j k, #(fullN (Le := Le) (Lp := Lp) (Lm := Lm) (Lg := Lg) i)
      ≤ ∑ _i ∈ Ico j k, A := sum_le_sum fun i _ => hA i
    _ = (k - j) * A := by rw [sum_const, Nat.card_Ico, smul_eq_mul]


/-! ### The badness of a vertex as a signed combination of local events -/

/-- The indicator of a proposition, as a real number. -/
def ind (P : Prop) [Decidable P] : ℝ := if P then 1 else 0

theorem ind_and (P Q : Prop) [Decidable P] [Decidable Q] : ind (P ∧ Q) = ind P * ind Q := by
  unfold ind
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

theorem ind_congr {P Q : Prop} [Decidable P] [Decidable Q] (h : P ↔ Q) : ind P = ind Q := by
  unfold ind
  by_cases hP : P
  · rw [ite_eq_left hP, ite_eq_left (h.mp hP)]
  · rw [ite_eq_right hP, ite_eq_right (fun hQ => hP (h.mpr hQ))]

theorem ind_true {P : Prop} [Decidable P] (h : P) : ind P = 1 := ite_eq_left h

theorem ind_false {P : Prop} [Decidable P] (h : ¬P) : ind P = 0 := ite_eq_right h

variable (t : ℕ)

/-- The untruncated exRec of `j` has more than `t` faults of `Φ`. -/
def bF (Φ : Finset 𝕊) (j : ℕ) : Prop := t + 1 ≤ #(Φ ∩ fullN j)

/-- The truncated exRec of `j` has more than `t` faults of `Φ`. -/
def aT (Φ : Finset 𝕊) (j : ℕ) : Prop := t + 1 ≤ #(Φ ∩ truncN j)

/-- The untruncated exRec of `j` has more than `t` faults, the truncated one at most `t`: the
vertex `j` is bad exactly when its successor is good. -/
def cE (Φ : Finset 𝕊) (j : ℕ) : Prop := bF t Φ j ∧ ¬aT t Φ j

/-- The vertex `j` is bad for `Φ` (Procedure 14.1, Definition 14.4). -/
def badN (Φ : Finset 𝕊) (j : ℕ) : Prop := ∃ h : j < n + 2, (⟨j, h⟩ : Fin (n + 2)) ∈ bad t Φ

/-- The vertices `j, …, i - 1` all satisfy `cE`. -/
def chainE (Φ : Finset 𝕊) (j i : ℕ) : Prop := ∀ k ∈ Ico j i, cE t Φ k

/-- All the vertices of `T` are bad. -/
def allBad (Φ : Finset 𝕊) (T : Finset ℕ) : Prop := ∀ i ∈ T, badN t Φ i

instance (Φ : Finset 𝕊) (j : ℕ) : Decidable (bF t Φ j) := inferInstanceAs (Decidable (_ ≤ _))
instance (Φ : Finset 𝕊) (j : ℕ) : Decidable (aT t Φ j) := inferInstanceAs (Decidable (_ ≤ _))
instance (Φ : Finset 𝕊) (j : ℕ) : Decidable (cE t Φ j) := inferInstanceAs (Decidable (_ ∧ _))
instance (Φ : Finset 𝕊) (j : ℕ) : Decidable (badN t Φ j) := inferInstanceAs (Decidable (∃ _, _))
instance (Φ : Finset 𝕊) (j i : ℕ) : Decidable (chainE t Φ j i) :=
  inferInstanceAs (Decidable (∀ _ ∈ _, _))
instance (Φ : Finset 𝕊) (T : Finset ℕ) : Decidable (allBad t Φ T) :=
  inferInstanceAs (Decidable (∀ _ ∈ _, _))

variable {t}

theorem aT_imp_bF {Φ : Finset 𝕊} {j : ℕ} (h : aT t Φ j) : bF t Φ j :=
  h.trans (card_le_card (inter_subset_inter_left (truncN_subset_fullN j)))

omit [Fintype Le] [Fintype Lp] [Fintype Lm] [∀ i, Fintype (Lg i)] [DecidableEq Le] [DecidableEq Lp]
  [DecidableEq Lm] [∀ i, DecidableEq (Lg i)] in
theorem not_badN_of_le {Φ : Finset 𝕊} {j : ℕ} (h : n + 2 ≤ j) : ¬badN t Φ j :=
  fun ⟨hj, _⟩ => by omega

omit [Fintype Le] [Fintype Lp] [Fintype Lm] [∀ i, Fintype (Lg i)] [DecidableEq Le] [DecidableEq Lp]
  [DecidableEq Lm] [∀ i, DecidableEq (Lg i)] in
/-- The truncation of Procedure 14.1 in terms of the badness of the successor. -/
theorem cutOf_eq {Φ : Finset 𝕊} {j : ℕ} (hj : j < n + 2) :
    cutOf t Φ ⟨j, hj⟩ = decide (badN t Φ (j + 1)) := by
  by_cases hj1 : j + 1 < n + 2
  · rw [Bool.eq_iff_iff, cutOf_eq_true_iff (by simpa using hj1), decide_eq_true_iff]
    exact ⟨fun h => ⟨hj1, h⟩, fun ⟨_, h⟩ => h⟩
  · have hl : (⟨j, hj⟩ : Fin (n + 2)) = Fin.last (n + 1) := Fin.ext (by simp; omega)
    rw [hl, cutOf_last, eq_comm, decide_eq_false_iff_not]
    exact not_badN_of_le (by omega)

/-- **The rule of Procedure 14.1**: a vertex whose successor is bad is bad when its truncated
exRec has more than `t` faults, and otherwise when its untruncated exRec has. -/
theorem badN_iff {Φ : Finset 𝕊} {j : ℕ} (hj : j < n + 2) :
    badN t Φ j ↔ if badN t Φ (j + 1) then aT t Φ j else bF t Φ j := by
  have h : badN t Φ j ↔ (⟨j, hj⟩ : Fin (n + 2)) ∈ bad t Φ := ⟨fun ⟨_, h⟩ => h, fun h => ⟨hj, h⟩⟩
  rw [h, mem_bad_iff, faultsIn_eq, cutOf_eq hj]
  by_cases hs : badN t Φ (j + 1)
  · rw [decide_eq_true hs, exRec_true_eq, ite_eq_left hs]
    rfl
  · rw [decide_eq_false hs, exRec_false_eq, ite_eq_right hs]
    rfl

/-- **The signed expansion of badness**: `[j bad] = [b_j] - [c_j] [j + 1 bad]`, where `b_j` says
that the untruncated exRec of `j` has more than `t` faults and `c_j` that the untruncated one has
but the truncated one has not. -/
theorem ind_badN {Φ : Finset 𝕊} {j : ℕ} (hj : j < n + 2) :
    ind (badN t Φ j) = ind (bF t Φ j) - ind (cE t Φ j) * ind (badN t Φ (j + 1)) := by
  have h := badN_iff (t := t) (Φ := Φ) hj
  by_cases hs : badN t Φ (j + 1)
  · rw [ite_eq_left hs] at h
    rw [ind_congr h, ind_true hs, mul_one,
      show ind (cE t Φ j) = ind (bF t Φ j ∧ ¬aT t Φ j) from rfl, ind_and]
    by_cases ha : aT t Φ j
    · rw [ind_true ha, ind_true (aT_imp_bF ha), ind_false (not_not.mpr ha)]
      ring
    · rw [ind_false ha, ind_true ha]
      ring
  · rw [ite_eq_right hs] at h
    rw [ind_congr h, ind_false hs]
    ring

theorem chainE_self (Φ : Finset 𝕊) (j : ℕ) : chainE t Φ j j := fun k hk => by
  simp at hk

theorem chainE_succ {Φ : Finset 𝕊} {j i : ℕ} (hji : j ≤ i) :
    chainE t Φ j (i + 1) ↔ chainE t Φ j i ∧ cE t Φ i := by
  constructor
  · intro h
    exact ⟨fun k hk => h k (by simp at hk ⊢; omega), h i (by simp; omega)⟩
  · rintro ⟨h, hi⟩ k hk
    simp only [mem_Ico] at hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk.2 with hk' | rfl
    · exact h k (by simp; omega)
    · exact hi

/-! ### Locality -/

omit [Fintype Le] [Fintype Lp] [Fintype Lm] [∀ i, Fintype (Lg i)] in
theorem inter_eq_inter_of_subset {Φ Φ' C X : Finset 𝕊} (h : Φ ∩ C = Φ' ∩ C) (hX : X ⊆ C) :
    Φ ∩ X = Φ' ∩ X := by
  rw [← inter_eq_right.mpr hX, ← inter_assoc, h, inter_assoc]

/-- **Badness looks only forwards**: whether the vertex `j` is bad depends only on the faults in
the exRecs of the vertices from `j` on. -/
theorem badN_congr {Φ Φ' : Finset 𝕊} {j : ℕ} (h : Φ ∩ fut j = Φ' ∩ fut j) :
    badN t Φ j ↔ badN t Φ' j := by
  suffices key : ∀ d j, n + 2 = j + d → ∀ Φ Φ' : Finset 𝕊, Φ ∩ fut j = Φ' ∩ fut j →
      (badN t Φ j ↔ badN t Φ' j) by
    by_cases hj : n + 2 ≤ j
    · exact ⟨fun h' => absurd h' (not_badN_of_le hj), fun h' => absurd h' (not_badN_of_le hj)⟩
    · exact key (n + 2 - j) j (by omega) Φ Φ' h
  intro d
  induction d with
  | zero =>
    intro j hj Φ Φ' _
    exact ⟨fun h => absurd h (not_badN_of_le (by omega)),
      fun h => absurd h (not_badN_of_le (by omega))⟩
  | succ d ih =>
    intro j hj Φ Φ' h
    have hjl : j < n + 2 := by omega
    have hs := ih (j + 1) (by omega) Φ Φ' (inter_eq_inter_of_subset h (fut_anti (by omega)))
    have hfull := inter_eq_inter_of_subset h (fullN_subset_fut (le_refl j))
    have htrunc := inter_eq_inter_of_subset h (truncN_subset_fut (le_refl j))
    rw [badN_iff hjl, badN_iff hjl]
    by_cases hb : badN t Φ (j + 1)
    · rw [ite_eq_left hb, ite_eq_left (hs.mp hb)]
      exact iff_of_eq (congrArg (t + 1 ≤ #·) htrunc)
    · rw [ite_eq_right hb, ite_eq_right (fun h' => hb (hs.mpr h'))]
      exact iff_of_eq (congrArg (t + 1 ≤ #·) hfull)

omit [DecidableEq Le] [DecidableEq Lp] [DecidableEq Lm] [∀ i, DecidableEq (Lg i)] in
theorem linkN_subset_fullN_self (k : ℕ) : linkN (Le := Le) (Lp := Lp) (Lm := Lm) (Lg := Lg) k ⊆
    fullN k := fun x hx => by
  simp only [mem_linkN, mem_fullN] at hx ⊢
  omega

theorem bF_inter {Φ C : Finset 𝕊} {k : ℕ} (h : fullN k ⊆ C) : bF t (Φ ∩ C) k ↔ bF t Φ k := by
  unfold bF
  rw [inter_assoc, inter_eq_right.mpr h]

theorem aT_inter {Φ C : Finset 𝕊} {k : ℕ} (h : truncN k ⊆ C) : aT t (Φ ∩ C) k ↔ aT t Φ k := by
  unfold aT
  rw [inter_assoc, inter_eq_right.mpr h]

theorem cE_inter {Φ C : Finset 𝕊} {k : ℕ} (h : fullN k ⊆ C) : cE t (Φ ∩ C) k ↔ cE t Φ k :=
  and_congr (bF_inter h) (not_congr (aT_inter ((truncN_subset_fullN k).trans h)))

theorem chainE_inter {Φ C : Finset 𝕊} {j i : ℕ} (h : ∀ k ∈ Ico j i, fullN k ⊆ C) :
    chainE t (Φ ∩ C) j i ↔ chainE t Φ j i :=
  forall₂_congr fun k hk => cE_inter (h k hk)

/-- Under `c_i` the EC link `i` carries a fault. -/
theorem cE_linkN_nonempty {Φ : Finset 𝕊} {i : ℕ} (h : cE t Φ i) : (Φ ∩ linkN i).Nonempty := by
  by_contra hne
  rw [not_nonempty_iff_eq_empty] at hne
  have hsub : Φ ∩ fullN i ⊆ Φ ∩ truncN i := fun x hx => by
    rw [mem_inter] at hx ⊢
    refine ⟨hx.1, ?_⟩
    by_contra hxt
    have hxl := fullN_sdiff_truncN i (mem_sdiff.mpr ⟨hx.2, hxt⟩)
    exact (notMem_empty x) (hne ▸ mem_inter.mpr ⟨hx.1, hxl⟩)
  exact h.2 (h.1.trans (card_le_card hsub))

/-! ### The cost of the level reduction -/

/-- The smallness condition on the rate `q` under which the chain expansion converges:
`2 e A q (1 + 2 q) ^ A ≤ 1 / 2`. -/
def SmallRate (A : ℕ) (q : ℝ) : Prop :=
  0 ≤ q ∧ A * Real.exp 1 * (2 * q) * (1 + 2 * q) ^ A ≤ 1 / 2

/-- The cost of a chain term reaching `L` vertices beyond the first. -/
noncomputable def termCost (A t : ℕ) (q : ℝ) (L : ℕ) : ℝ :=
  A.choose (t + 1) * (Real.exp 1 * (2 * q)) ^ (t + 1) * (A * Real.exp 1 * (2 * q)) ^ (L - 1) *
    ((1 + 2 * q) ^ A) ^ (L + 1)

/-- **The rate of the coherent level reduction with truncated exRecs**:
`p' = C(A, t + 1) (2 e q) ^ (t + 1) ρ (1 + 2 ρ)` with `ρ = (1 + 2 q) ^ A`. The book's rate
(15.66) is the first two factors; the factor `ρ (1 + 2 ρ) ≤ 5` for `q ≤ 1 / (8 A)` pays for the
truncation of exRecs, which makes badness depend on the later exRecs. -/
noncomputable def stripRate (A t : ℕ) (q : ℝ) : ℝ :=
  A.choose (t + 1) * (Real.exp 1 * (2 * q)) ^ (t + 1) * (1 + 2 * q) ^ A *
    (1 + 2 * (1 + 2 * q) ^ A)

theorem stripRate_nonneg {A t : ℕ} {q : ℝ} (hq : 0 ≤ q) : 0 ≤ stripRate A t q := by
  unfold stripRate
  positivity

theorem SmallRate.small {A : ℕ} {q : ℝ} (h : SmallRate A q) : (A : ℝ) * (2 * q) ≤ 1 / 2 := by
  obtain ⟨hq, h⟩ := h
  have he : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have hρ : (1 : ℝ) ≤ (1 + 2 * q) ^ A := one_le_pow₀ (by linarith)
  have h0 : 0 ≤ (A : ℝ) * (2 * q) := by positivity
  calc (A : ℝ) * (2 * q) ≤ A * Real.exp 1 * (2 * q) * (1 + 2 * q) ^ A := by
        have h1 : (A : ℝ) * (2 * q) ≤ A * (2 * q) * Real.exp 1 := le_mul_of_one_le_right h0 he
        have h2 : (A : ℝ) * (2 * q) * Real.exp 1 ≤
            A * (2 * q) * Real.exp 1 * (1 + 2 * q) ^ A :=
          le_mul_of_one_le_right (by positivity) hρ
        nlinarith
    _ ≤ 1 / 2 := h

/-- The chain terms sum to at most the rate: a geometric series of ratio at most `1 / 2`. -/
theorem sum_termCost_le {A t : ℕ} {q : ℝ} (h : SmallRate A q) (N : ℕ) :
    ∑ L ∈ range (N + 1), termCost A t q L ≤ stripRate A t q := by
  obtain ⟨hq, hr⟩ := h
  set B : ℝ := A.choose (t + 1) * (Real.exp 1 * (2 * q)) ^ (t + 1) with hB
  set ρ : ℝ := (1 + 2 * q) ^ A with hρ
  set r : ℝ := A * Real.exp 1 * (2 * q) * ρ with hrdef
  have hB0 : 0 ≤ B := by positivity
  have hρ0 : 0 ≤ ρ := by positivity
  have hr0 : 0 ≤ r := by positivity
  have hterm : ∀ L, termCost A t q (L + 1) = B * ρ ^ 2 * r ^ L := by
    intro L
    simp only [termCost, Nat.add_sub_cancel, hrdef, mul_pow, ← hρ]
    ring
  have h0 : termCost A t q 0 = B * ρ := by simp [termCost, ← hB, ← hρ]
  rw [sum_range_succ', h0]
  simp_rw [hterm]
  rw [← mul_sum]
  have hgeom : ∑ i ∈ range N, r ^ i ≤ 2 := by
    rw [range_eq_Ico]
    refine (geom_sum_Ico_le_of_lt_one hr0 (by linarith)).trans ?_
    rw [pow_zero, div_le_iff₀ (by linarith)]
    linarith
  calc B * ρ ^ 2 * ∑ i ∈ range N, r ^ i + B * ρ ≤ B * ρ ^ 2 * 2 + B * ρ := by
        gcongr
    _ = stripRate A t q := by simp only [stripRate, ← hB, ← hρ]; ring

/-- **The amplitude representation of a chain term**: an event `E` local to `C ⊆ spanLt j (k+1)`
that forces more than `t` faults in a block `R₀ ⊆ fullN j` and a fault on every link strictly
between `j` and `k` costs at most `termCost A t q (k - j)`. -/
theorem hasRep_chainTerm {A : ℕ} {q : ℝ} (hq : SmallRate A q)
    (hA : ∀ j, #(fullN (Le := Le) (Lp := Lp) (Lm := Lm) (Lg := Lg) j) ≤ A)
    {E : Finset 𝕊 → Prop} [DecidablePred E] {j k : ℕ} (hjk : j ≤ k) {C R₀ : Finset 𝕊}
    (hC : C ⊆ spanLt j (k + 1)) (hR₀ : R₀ ⊆ fullN j) (hR₀C : R₀ ⊆ C)
    (hlinkC : ∀ i ∈ Ioo j k, linkN i ⊆ C) (hloc : ∀ Φ, E Φ ↔ E (Φ ∩ C))
    (hwit : ∀ Φ, E Φ → t + 1 ≤ #(Φ ∩ R₀) ∧ ∀ i ∈ Ioo j k, (Φ ∩ linkN i).Nonempty) :
    HasRep q C (fun Φ => ind (E Φ)) (termCost A t q (k - j)) := by
  have hq0 := hq.1
  have hsm := hq.small
  set x : ℝ := 2 * q with hx
  have hx0 : 0 ≤ x := by positivity
  set R : ℕ → Finset 𝕊 := fun i => if i = j then R₀ else linkN i with hRdef
  set θ : ℕ → ℕ := fun i => if i = j then t + 1 else 0 + 1 with hθdef
  set T : Finset ℕ := insert j (Ioo j k) with hTdef
  have hjT : j ∉ Ioo j k := by simp
  have hRj : R j = R₀ := by simp [hRdef]
  have hθj : θ j = t + 1 := by simp [hθdef]
  have hRi : ∀ i ∈ Ioo j k, R i = linkN i := fun i hi => by
    have : i ≠ j := by simp at hi; omega
    simp [hRdef, this]
  have hθi : ∀ i ∈ Ioo j k, θ i = 0 + 1 := fun i hi => by
    have : i ≠ j := by simp at hi; omega
    simp [hθdef, this]
  set U : Finset 𝕊 → Prop := fun Υ => ∀ i ∈ T, θ i ≤ #(Υ ∩ R i) with hUdef
  have hEU : ∀ Ξ, E Ξ → U Ξ := by
    intro Ξ hE i hi
    obtain ⟨h1, h2⟩ := hwit Ξ hE
    rcases mem_insert.mp hi with rfl | hi'
    · rw [hθj, hRj]; exact h1
    · rw [hθi i hi', hRi i hi', zero_add]
      exact card_pos.mpr (h2 i hi')
  have hU : ∀ Ξ Υ, Ξ ⊆ Υ → U Ξ → U Υ := fun Ξ Υ h hΞ i hi =>
    (hΞ i hi).trans (card_le_card (inter_subset_inter_right h))
  have hrep := hasRep_indicator hq0 C hloc hEU hU
  refine (hrep.mono subset_rfl ?_).congr fun Φ => rfl
  have hdisj : (T : Set ℕ).PairwiseDisjoint R := by
    intro i hi i' hi' hne
    have hi1 : i = j ∨ i ∈ Ioo j k := mem_insert.mp hi
    have hi2 : i' = j ∨ i' ∈ Ioo j k := mem_insert.mp hi'
    change Disjoint (R i) (R i')
    rcases hi1 with h1 | h1 <;> rcases hi2 with h2 | h2
    · exact absurd (h1.trans h2.symm) hne
    · rw [h1, hRj, hRi i' h2]
      exact (disjoint_linkN_fullN (by simp at h2; omega)).symm.mono_left hR₀
    · rw [h2, hRj, hRi i h1]
      exact (disjoint_linkN_fullN (by simp at h1; omega)).mono_right hR₀
    · rw [hRi i h1, hRi i' h2]
      exact disjoint_linkN hne
  have hRC : ∀ i ∈ T, R i ⊆ C := by
    intro i hi
    rcases mem_insert.mp hi with rfl | hi'
    · rw [hRj]; exact hR₀C
    · rw [hRi i hi']; exact hlinkC i hi'
  have hw := sum_witness_le C T R hdisj hRC θ hx0
  have hblock : ∑ Y ∈ (R j).powerset with θ j ≤ #Y, x ^ #Y ≤
      A.choose (t + 1) * (Real.exp 1 * x) ^ (t + 1) := by
    rw [hRj, hθj]
    refine NonMarkovianThreshold.sum_powerset_card_gt_le
      ((card_le_card hR₀).trans (hA j)) hx0 ?_
    have : x * ((A : ℝ) - t - 1) ≤ x * A := by
      apply mul_le_mul_of_nonneg_left _ hx0; have : (0 : ℝ) ≤ t := by positivity
      linarith
    nlinarith
  have hlink : ∀ i ∈ Ioo j k, ∑ Y ∈ (R i).powerset with θ i ≤ #Y, x ^ #Y ≤
      A * Real.exp 1 * x := by
    intro i hi
    rw [hRi i hi, hθi i hi]
    have h := NonMarkovianThreshold.sum_powerset_card_gt_le (t := 0)
      ((card_le_card (linkN_subset_fullN i)).trans (hA (i + 1))) hx0 (by push_cast; nlinarith)
    simpa [Nat.choose_one_right, mul_assoc] using h
  have hprod : ∏ i ∈ T, ∑ Y ∈ (R i).powerset with θ i ≤ #Y, x ^ #Y ≤
      A.choose (t + 1) * (Real.exp 1 * x) ^ (t + 1) * (A * Real.exp 1 * x) ^ (k - j - 1) := by
    rw [hTdef, prod_insert hjT]
    refine mul_le_mul hblock ?_ (prod_nonneg fun i _ => sum_nonneg fun Y _ => pow_nonneg hx0 _)
      (by positivity)
    calc ∏ i ∈ Ioo j k, ∑ Y ∈ (R i).powerset with θ i ≤ #Y, x ^ #Y
        ≤ ∏ _i ∈ Ioo j k, (A * Real.exp 1 * x) :=
          prod_le_prod₀ (fun i _ => sum_nonneg fun Y _ => pow_nonneg hx0 _) hlink
      _ = (A * Real.exp 1 * x) ^ (k - j - 1) := by rw [prod_const, Nat.card_Ioo]
  have hCcard : #C ≤ (k - j + 1) * A := by
    refine (card_le_card hC).trans ((card_spanLt_le hA j (k + 1)).trans (le_of_eq ?_))
    congr 1
    omega
  have hpowC : (1 + x) ^ #C ≤ ((1 + x) ^ A) ^ (k - j + 1) := by
    rw [← pow_mul, mul_comm A]
    exact pow_le_pow_right₀ (by linarith) hCcard
  calc ∑ Υ ∈ C.powerset with U Υ, (2 * q) ^ #Υ
      ≤ (∏ i ∈ T, ∑ Y ∈ (R i).powerset with θ i ≤ #Y, x ^ #Y) * (1 + x) ^ #C := hw
    _ ≤ (A.choose (t + 1) * (Real.exp 1 * x) ^ (t + 1) * (A * Real.exp 1 * x) ^ (k - j - 1)) *
          ((1 + x) ^ A) ^ (k - j + 1) :=
        mul_le_mul hprod hpowC (by positivity) (by positivity)
    _ = termCost A t q (k - j) := by simp only [termCost, hx]

/-! ### Lemma 15.7 for Procedure 14.1 -/

/-- The least element of `T`, or `n + 2` if `T` is empty. -/
def minOr (n : ℕ) (T : Finset ℕ) : ℕ := if h : T.Nonempty then T.min' h else n + 2

omit [DecidableEq Le] [DecidableEq Lp] [DecidableEq Lm] [∀ i, DecidableEq (Lg i)] in
/-- **Lemma 15.7 with truncated exRecs, the combinatorial core.** The indicator that all the
vertices of `T` are bad (Procedure 14.1) has an amplitude representation supported in the exRecs
of the vertices from `min T` on, of cost `p' ^ |T|` with `p' = stripRate A t q`.

The indicator does not factor over the vertices of `T`: whether a vertex is bad depends on whether
its successor is bad, so on faults outside its own exRec. It is expanded instead by
`[i bad] = [b_i] - [c_i] [i + 1 bad]` into chains `c_j c_{j+1} ⋯ c_{k-1} b_k` running from a
vertex `j` of `T` up to the next vertex of `T`; each chain is an event local to the exRecs it
crosses, forces more than `t` faults in the exRec of `j` and one more fault on each crossed link,
and the chains of distinct vertices of `T` live in disjoint regions. -/
theorem hasRep_allBad {A : ℕ} {q : ℝ} (hq : SmallRate A q)
    (hA : ∀ j, #(fullN (Le := Le) (Lp := Lp) (Lm := Lm) (Lg := Lg) j) ≤ A) (T : Finset ℕ)
    (hT : ∀ i ∈ T, i < n + 2) :
    HasRep q (fut (Le := Le) (Lp := Lp) (Lm := Lm) (Lg := Lg) (minOr n T))
      (fun Φ => ind (allBad t Φ T)) (stripRate A t q ^ #T) := by
  classical
  have hq0 := hq.1
  have hK0 := stripRate_nonneg (A := A) (t := t) hq0
  induction T using Finset.induction_on_min with
  | empty =>
    refine (hasRep_one.mono (empty_subset _) (by simp)).congr fun Φ => ?_
    exact (ind_true fun i hi => absurd hi (notMem_empty i)).symm
  | insert j T' hj ih =>
    have hjn : j < n + 2 := hT j (mem_insert_self _ _)
    have ihT := ih fun i hi => hT i (mem_insert_of_mem hi)
    set m := minOr n T' with hmdef
    have hjm : j < m := by
      rw [hmdef, minOr]
      split_ifs with hne
      · exact hj _ (min'_mem _ _)
      · exact hjn
    have hmT : m < n + 2 → m ∈ T' := by
      rw [hmdef, minOr]
      split_ifs with hne
      · exact fun _ => min'_mem _ _
      · exact fun h => absurd h (lt_irrefl _)
    have hm2 : m ≤ n + 2 := by
      rw [hmdef, minOr]
      split_ifs with hne
      · exact (hT _ (mem_insert_of_mem (min'_mem _ _))).le
      · exact le_rfl
    set l := m - 1 with hldef
    have hlm : l + 1 = m := by omega
    have hjl : j ≤ l := by omega
    -- the base identity: `[l bad] [T' bad] = [a_l] [T' bad]`
    have hbase : ∀ Φ : Finset 𝕊, ind (badN t Φ l) * ind (allBad t Φ T') =
        ind (aT t Φ l) * ind (allBad t Φ T') := by
      intro Φ
      by_cases hall : allBad t Φ T'
      · rw [ind_true hall, mul_one, mul_one]
        refine ind_congr ?_
        have hl2 : l < n + 2 := by omega
        rw [badN_iff hl2]
        by_cases hm : m < n + 2
        · have hb : badN t Φ (l + 1) := by rw [hlm]; exact hall m (hmT hm)
          rw [ite_eq_left hb]
        · have hb : ¬badN t Φ (l + 1) := not_badN_of_le (by omega)
          have hln : l = n + 1 := by omega
          rw [ite_eq_right hb, bF, aT, hln, fullN_last]
      · rw [ind_false hall, mul_zero, mul_zero]
    have hdisj_fut : ∀ C : Finset 𝕊, C ⊆ spanLt j l ∪ truncN l → Disjoint C (fut m) := by
      intro C hC
      refine Disjoint.mono_left hC (disjoint_union_left.mpr ⟨?_, ?_⟩)
      · exact disjoint_spanLt_fut (by omega)
      · exact disjoint_truncN_fut (by omega)
    have hregion_fut : spanLt (Le := Le) (Lp := Lp) (Lm := Lm) (Lg := Lg) j l ∪ truncN l ⊆
        fut j := union_subset (spanLt_subset_fut j l) (truncN_subset_fut hjl)
    -- the inner induction along the chain
    have claim : ∀ d i, i + d = l → j ≤ i →
        HasRep q (fut (Le := Le) (Lp := Lp) (Lm := Lm) (Lg := Lg) j)
          (fun Φ => ind (chainE t Φ j i) * ind (badN t Φ i) *
          ind (allBad t Φ T')) ((∑ L ∈ Ico (i - j) (l - j + 1), termCost A t q L) *
            stripRate A t q ^ #T') := by
      intro d
      induction d with
      | zero =>
        intro i hi hji
        have hil : i = l := by omega
        rw [hil]
        set R₀ : Finset 𝕊 := if j < l then fullN j else truncN j with hR₀def
        have hterm : HasRep q (spanLt (Le := Le) (Lp := Lp) (Lm := Lm) (Lg := Lg) j l ∪ truncN l)
            (fun Φ => ind (chainE t Φ j l ∧ aT t Φ l)) (termCost A t q (l - j)) := by
          refine hasRep_chainTerm (E := fun Φ => chainE t Φ j l ∧ aT t Φ l) hq hA hjl
            (union_subset (spanLt_mono (by omega))
              ((truncN_subset_fullN l).trans (fullN_subset_spanLt hjl (by omega))))
            (R₀ := R₀) ?_ ?_ ?_ ?_ ?_
          · rw [hR₀def]; split_ifs
            · exact subset_rfl
            · exact truncN_subset_fullN j
          · rw [hR₀def]; split_ifs with h
            · exact (fullN_subset_spanLt le_rfl h).trans subset_union_left
            · have : j = l := by omega
              rw [this]; exact subset_union_right
          · intro i' hi'
            simp only [mem_Ioo] at hi'
            exact (linkN_subset_fullN_self i').trans
              ((fullN_subset_spanLt hi'.1.le hi'.2).trans subset_union_left)
          · intro Φ
            refine and_congr (chainE_inter fun k hk => ?_).symm (aT_inter subset_union_right).symm
            simp only [mem_Ico] at hk
            exact (fullN_subset_spanLt hk.1 hk.2).trans subset_union_left
          · rintro Φ ⟨hch, ha⟩
            refine ⟨?_, fun i' hi' => cE_linkN_nonempty (hch i' ?_)⟩
            · rw [hR₀def]; split_ifs with h
              · exact (hch j (by simp; omega)).1
              · have : j = l := by omega
                rw [this]; exact ha
            · simp only [mem_Ioo, mem_Ico] at hi' ⊢; omega
        have hprod := hterm.mul ihT (hdisj_fut _ subset_rfl) hq0
        refine (hprod.mono (union_subset hregion_fut (fut_anti hjm.le)) ?_).congr fun Φ => ?_
        · rw [Nat.Ico_succ_singleton, sum_singleton]
        · rw [ind_and, mul_assoc, ← hbase Φ, ← mul_assoc]
      | succ d ihd =>
        intro i hi hji
        have hil : i < l := by omega
        have hin : i < n + 2 := by omega
        have hnext := ihd (i + 1) (by omega) (by omega)
        have hterm : HasRep q (spanLt (Le := Le) (Lp := Lp) (Lm := Lm) (Lg := Lg) j (i + 1))
            (fun Φ => ind (chainE t Φ j i ∧ bF t Φ i)) (termCost A t q (i - j)) := by
          refine hasRep_chainTerm (E := fun Φ => chainE t Φ j i ∧ bF t Φ i) hq hA hji subset_rfl
            (R₀ := fullN j) subset_rfl (fullN_subset_spanLt le_rfl (by omega)) ?_ ?_ ?_
          · intro i' hi'
            simp only [mem_Ioo] at hi'
            exact (linkN_subset_fullN_self i').trans (fullN_subset_spanLt hi'.1.le (by omega))
          · intro Φ
            refine and_congr (chainE_inter fun k hk => ?_).symm
              (bF_inter (fullN_subset_spanLt hji (by omega))).symm
            simp only [mem_Ico] at hk
            exact fullN_subset_spanLt hk.1 (by omega)
          · rintro Φ ⟨hch, hb⟩
            refine ⟨?_, fun i' hi' => cE_linkN_nonempty (hch i' ?_)⟩
            · rcases Nat.lt_or_ge j i with h | h
              · exact (hch j (by simp; omega)).1
              · have : j = i := by omega
                rw [this]; exact hb
            · simp only [mem_Ioo, mem_Ico] at hi' ⊢; omega
        have hprod := hterm.mul ihT (disjoint_spanLt_fut (by omega)) hq0
        have hsub := hprod.sub hnext hq0
        refine (hsub.mono (union_subset (union_subset (spanLt_subset_fut j _)
          (fut_anti hjm.le)) subset_rfl) (le_of_eq ?_)).congr fun Φ => ?_
        · rw [sum_eq_sum_Ico_succ_bot (by omega : i - j < l - j + 1),
            show i - j + 1 = i + 1 - j by omega]
          ring
        · rw [ind_badN hin, ind_and, ind_congr (chainE_succ hji), ind_and]
          ring
    have hfin := claim (l - j) j (by omega) le_rfl
    have hmin : minOr n (insert j T') = j := by
      rw [minOr, dite_eq_left (insert_nonempty j T')]
      refine le_antisymm (min'_le _ _ (mem_insert_self _ _)) (le_min' _ _ _ fun y hy => ?_)
      rcases mem_insert.mp hy with rfl | hy
      · exact le_rfl
      · exact (hj y hy).le
    have hjT' : j ∉ T' := fun h => lt_irrefl j (hj j h)
    rw [hmin, card_insert_of_notMem hjT', pow_succ']
    refine (hfin.mono subset_rfl ?_).congr fun Φ => ?_
    · refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hK0 _)
      rw [Nat.sub_self, ← range_eq_Ico]
      exact sum_termCost_le hq _
    · rw [ind_true (chainE_self Φ j), one_mul, ← ind_and]
      exact ind_congr ⟨fun ⟨h1, h2⟩ i hi => (mem_insert.mp hi).elim (fun h => h ▸ h1) (h2 i),
        fun h => ⟨h j (mem_insert_self _ _), fun i hi => h i (mem_insert_of_mem hi)⟩⟩

/-- **Lemma 15.7 for the fault-tolerant simulation of a one-block circuit, with truncated
exRecs** (Gottesman, eqs. (15.69)-(15.90), with Procedure 14.1). Let the weight `W` of the fault
paths of `FT(C)` be locally bounded with the uniform rate `q`, with the smallness condition
`SmallRate A q`, and let every exRec have at most `A` locations. Then for every set `T` of
logical locations, the sum of `W` over the fault paths for which all the exRecs of `T` are bad
(Procedure 14.1, truncation included) has norm at most `p' ^ |T|`, with
`p' = stripRate A t q = C(A, t + 1) (2 e q) ^ (t + 1) ρ (1 + 2 ρ)`, `ρ = (1 + 2 q) ^ A`. -/
theorem norm_sum_superset_bad_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {A : ℕ} {q : ℝ} (hq : SmallRate A q)
    (hA : ∀ (j : Fin (n + 2)) (cut : Bool),
      #(exRec (Le := Le) (Lp := Lp) (Lm := Lm) (Lg := Lg) j cut) ≤ A)
    {W : Finset 𝕊 → E} (hW : IsLocallyBounded W fun _ => q) (T : Finset (Fin (n + 2))) :
    ‖∑ Φ with T ⊆ bad t Φ, W Φ‖ ≤ stripRate A t q ^ #T := by
  have hA' : ∀ j, #(fullN (Le := Le) (Lp := Lp) (Lm := Lm) (Lg := Lg) j) ≤ A := by
    intro j
    by_cases hj : j < n + 2
    · have h := hA ⟨j, hj⟩ false
      rwa [exRec_false_eq] at h
    · have : fullN (Le := Le) (Lp := Lp) (Lm := Lm) (Lg := Lg) j = ∅ :=
        eq_empty_of_forall_notMem fun x hx => by
          have := hiS_le x
          simp only [mem_fullN] at hx
          omega
      rw [this, card_empty]
      exact Nat.zero_le _
  have hrep := hasRep_allBad (t := t) hq hA' (T.map Fin.valEmbedding) fun i hi => by
    obtain ⟨i', _, rfl⟩ := mem_map.mp hi
    exact i'.isLt
  have hsum : ∑ Φ with T ⊆ bad t Φ, W Φ =
      ∑ Φ, ind (allBad t Φ (T.map Fin.valEmbedding)) • W Φ := by
    rw [sum_filter]
    refine sum_congr rfl fun Φ _ => ?_
    have hiff : T ⊆ bad t Φ ↔ allBad t Φ (T.map Fin.valEmbedding) := by
      constructor
      · intro h i hi
        obtain ⟨i', hi', rfl⟩ := mem_map.mp hi
        exact ⟨i'.isLt, h hi'⟩
      · intro h i hi
        obtain ⟨_, hb⟩ := h i.val (mem_map.mpr ⟨i, hi, rfl⟩)
        exact hb
    by_cases hT : T ⊆ bad t Φ
    · rw [ite_eq_left hT, ind_true (hiff.mp hT), one_smul]
    · rw [ite_eq_right hT, ind_false (fun h => hT (hiff.mpr h)), zero_smul]
  rw [hsum]
  simpa using norm_sum_smul_le hW hrep

end StripCoherent

/-! ## Part 3: Lemma 15.7 and the threshold for non-Markovian noise -/

namespace NonMarkovianLevel

open AmplitudeRep StripCoherent StripExRec

section Abstract

variable {Loc Loc' : Type*} [Fintype Loc] [Fintype Loc'] [DecidableEq Loc']
  {E E' : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup E']

/-- **The level-`(k + 1)` fault-path operators of Lemma 15.7** (Gottesman, eq. (15.67)):
`W'_Ω = D ∘ ∑_{Φ ↦ Ω} W_Φ`, the ideal (\*-)decoder `D` applied to the sum of the level-`k`
operators over the fault paths `Φ` whose set of bad exRecs is exactly `Ω`. -/
def levelWeight (bad : Finset Loc → Finset Loc') (D : E →+ E') (W : Finset Loc → E)
    (Ω : Finset Loc') : E' :=
  D (∑ Φ with bad Φ = Ω, W Φ)

/-- **Eq. (15.63)**: the level-`(k + 1)` operators sum to the decoded evolution,
`∑_Ω W'_Ω = D (∑_Φ W_Φ)`. -/
theorem sum_levelWeight (bad : Finset Loc → Finset Loc') (D : E →+ E') (W : Finset Loc → E) :
    ∑ Ω, levelWeight bad D W Ω = D (∑ Φ, W Φ) := by
  simp only [levelWeight]
  rw [← map_sum, Finset.sum_fiberwise]

/-- **Eqs. (15.69)-(15.71)**: the superset sums of the level-`(k + 1)` operators are the decoded
sums over the fault paths for which all the exRecs of `S` are bad,
`E'_S = D (∑_{Φ, S ⊆ bad Φ} W_Φ)`. -/
theorem sum_superset_levelWeight (bad : Finset Loc → Finset Loc') (D : E →+ E')
    (W : Finset Loc → E) (S : Finset Loc') :
    ∑ Ω with S ⊆ Ω, levelWeight bad D W Ω = D (∑ Φ with S ⊆ bad Φ, W Φ) := by
  simp only [levelWeight]
  rw [← map_sum]
  congr 1
  rw [← Finset.sum_fiberwise_of_maps_to (s := univ.filter fun Φ => S ⊆ bad Φ)
    (t := univ.filter fun Ω => S ⊆ Ω) (g := bad) (fun Φ hΦ => by simpa using hΦ)]
  refine sum_congr rfl fun Ω hΩ => ?_
  rw [filter_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext Φ
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · intro h
    exact ⟨h ▸ (mem_filter.mp hΩ).2, h⟩
  · exact fun h => h.2

/-- **Lemma 15.7, the reduction step**: if the decoder does not increase norms and the sums over
the fault paths with all exRecs of `S` bad are bounded by `∏_{l ∈ S} p' l`, the level-`(k + 1)`
operators are locally bounded with the rates `p'` (eq. (15.65)). -/
theorem isLocallyBounded_levelWeight {bad : Finset Loc → Finset Loc'} (D : E →+ E')
    (hD : ∀ x, ‖D x‖ ≤ ‖x‖) {W : Finset Loc → E} {p' : Loc' → ℝ}
    (h : ∀ S, ‖∑ Φ with S ⊆ bad Φ, W Φ‖ ≤ ∏ l ∈ S, p' l) :
    IsLocallyBounded (levelWeight bad D W) p' := fun S => by
  rw [sum_superset_levelWeight]
  exact (hD _).trans (h S)

omit [Fintype Loc] in
theorem IsLocallyBounded.mono_const {W : Finset Loc' → E'}
    {q q' : ℝ} (h : IsLocallyBounded W fun _ => q) (hq : 0 ≤ q) (hle : q ≤ q') :
    IsLocallyBounded W fun _ => q' := fun S =>
  (h S).trans (by rw [prod_const, prod_const]; exact pow_le_pow_left₀ hq hle _)

end Abstract

section Strip

variable {n : ℕ} {Le Lp Lm : Type*} {Lg : Fin n → Type*} [Fintype Le] [Fintype Lp] [Fintype Lm]
  [∀ i, Fintype (Lg i)] [DecidableEq Le] [DecidableEq Lp] [DecidableEq Lm]
  [∀ i, DecidableEq (Lg i)] {E E' : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  [SeminormedAddCommGroup E']

/-- **Lemma 15.7 for the fault-tolerant simulation of a one-block circuit** (Gottesman, Lemma
15.7, with the truncated exRecs of Procedure 14.1). If the fault-path operators `W` of `FT(C)` are
locally bounded with the uniform rate `q` (eq. (15.61)), the decoder does not increase norms, every
exRec has at most `A` locations and `SmallRate A q`, then the level-one operators
`W'_Ω = D ∘ ∑_{bad Φ = Ω} W_Φ` are locally bounded with the rate `stripRate A t q`
(eqs. (15.64)-(15.66)). -/
theorem isLocallyBounded_stripLevelWeight (t : ℕ) {A : ℕ} {q : ℝ} (hq : SmallRate A q)
    (hA : ∀ (j : Fin (n + 2)) (cut : Bool),
      #(exRec (Le := Le) (Lp := Lp) (Lm := Lm) (Lg := Lg) j cut) ≤ A)
    (D : E →+ E') (hD : ∀ x, ‖D x‖ ≤ ‖x‖) {W : Finset (Site n Le Lp Lm Lg) → E}
    (hW : IsLocallyBounded W fun _ => q) :
    IsLocallyBounded (levelWeight (bad t) D W) fun _ => stripRate A t q :=
  isLocallyBounded_levelWeight D hD fun S => by
    rw [prod_const]
    exact norm_sum_superset_bad_le hq hA hW S

/-- The constant of the level map `q ↦ c q ^ (t + 1)` for rates at most `q₀`. -/
noncomputable def stripConst (A t : ℕ) (q₀ : ℝ) : ℝ :=
  A.choose (t + 1) * (2 * Real.exp 1) ^ (t + 1) * (1 + 2 * q₀) ^ A * (1 + 2 * (1 + 2 * q₀) ^ A)

theorem stripConst_pos (A t : ℕ) {q₀ : ℝ} (hq₀ : 0 ≤ q₀) (hA : t + 1 ≤ A) :
    0 < stripConst A t q₀ := by
  have : (0 : ℝ) < A.choose (t + 1) := by exact_mod_cast Nat.choose_pos hA
  unfold stripConst
  positivity

theorem stripRate_le {A t : ℕ} {q q₀ : ℝ} (hq : 0 ≤ q) (hle : q ≤ q₀) :
    stripRate A t q ≤ stripConst A t q₀ * q ^ (t + 1) := by
  have hq₀ : 0 ≤ q₀ := hq.trans hle
  have hρ : (1 + 2 * q) ^ A ≤ (1 + 2 * q₀) ^ A := pow_le_pow_left₀ (by linarith) (by linarith) _
  have h1 : (0 : ℝ) ≤ (1 + 2 * q) ^ A := by positivity
  have hC : (0 : ℝ) ≤ A.choose (t + 1) * (2 * Real.exp 1) ^ (t + 1) * q ^ (t + 1) := by positivity
  calc stripRate A t q
      = A.choose (t + 1) * (2 * Real.exp 1) ^ (t + 1) * q ^ (t + 1) *
          ((1 + 2 * q) ^ A * (1 + 2 * (1 + 2 * q) ^ A)) := by
        unfold stripRate; rw [show Real.exp 1 * (2 * q) = 2 * Real.exp 1 * q by ring, mul_pow]
        ring
    _ ≤ A.choose (t + 1) * (2 * Real.exp 1) ^ (t + 1) * q ^ (t + 1) *
          ((1 + 2 * q₀) ^ A * (1 + 2 * (1 + 2 * q₀) ^ A)) := by
        gcongr
    _ = stripConst A t q₀ * q ^ (t + 1) := by unfold stripConst; ring

theorem _root_.StripCoherent.SmallRate.mono {A : ℕ} {q q₀ : ℝ} (h : SmallRate A q₀) (hq : 0 ≤ q)
    (hle : q ≤ q₀) : SmallRate A q := by
  have hq₀ := h.1
  refine ⟨hq, le_trans ?_ h.2⟩
  have hρ : (1 + 2 * q) ^ A ≤ (1 + 2 * q₀) ^ A := pow_le_pow_left₀ (by linarith) (by linarith) _
  gcongr

/-- **One level of the non-Markovian tower** for `FT(C)`: rate `q ≤ q₀` becomes rate at most
`stripConst A t q₀ * q ^ (t + 1)` (the level map of eq. (15.66), with the truncation factor). -/
theorem strip_step (t : ℕ) {A : ℕ} {q q₀ : ℝ} (hq₀ : SmallRate A q₀) (hq : 0 ≤ q) (hle : q ≤ q₀)
    (hA : ∀ (j : Fin (n + 2)) (cut : Bool),
      #(exRec (Le := Le) (Lp := Lp) (Lm := Lm) (Lg := Lg) j cut) ≤ A)
    (D : E →+ E') (hD : ∀ x, ‖D x‖ ≤ ‖x‖) {W : Finset (Site n Le Lp Lm Lg) → E}
    (hW : IsLocallyBounded W fun _ => q) :
    IsLocallyBounded (levelWeight (bad t) D W) fun _ => stripConst A t q₀ * q ^ (t + 1) :=
  IsLocallyBounded.mono_const (isLocallyBounded_stripLevelWeight t (hq₀.mono hq hle) hA D hD hW)
    (stripRate_nonneg hq) (stripRate_le hq hle)

end Strip

/-! ### Lemma 15.7 together with Lemma 14.5 for a located protocol -/

/-- **Lemma 15.7 for every located one-block protocol** (Gottesman, Lemma 15.7 with
Definition 10.5 and Lemma 14.5). Let `P` be a located fault-tolerant protocol for a code correcting
`t` errors, `C` a one-block circuit with a deterministic ideal outcome, and `W` the fault-path
operators of `FT(C)` under non-Markovian noise, locally bounded with the uniform rate `q`
(as Lemma 15.6 provides). With `W'_Ω = D ∘ ∑_{bad Φ = Ω} W_Φ` for a norm-nonincreasing decoder `D`:
* the `W'_Ω` sum to the decoded evolution (eq. (15.63));
* they are locally bounded with the rate `stripRate A t q` (eqs. (15.64)-(15.66));
* every branch of `FT(C)` that contributes to `W'_Ω` is simulated by the logical circuit with
  faults exactly at `Ω` and ideal elsewhere (Lemma 14.5 in the frame model): `W'_Ω` acts ideally
  outside `Ω`. -/
theorem _root_.PauliFrame.LocatedProtocol.nonMarkovian_levelReduction {ι : Type} [Fintype ι]
    {V : Submodule F2 (Symp ι F2)} {t : ℕ} {Gt Le Lp Lm : Type}
    {Lg : Gt → Type} [Fintype Le] [Fintype Lp] [Fintype Lm] [∀ g, Fintype (Lg g)]
    [DecidableEq Le] [DecidableEq Lp] [DecidableEq Lm] [∀ g, DecidableEq (Lg g)]
    (P : PauliFrame.LocatedProtocol ι V t Gt Le Lp Lm Lg) {n : ℕ} (c : Fin n → Gt)
    (hdet : P.IsDeterministic c) {A : ℕ} (hA : PauliFrame.ExRecSizeLE Le Lp Lm Lg A) {q : ℝ}
    (hq : SmallRate A q) {E E' : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup E'] (D : E →+ E') (hD : ∀ x, ‖D x‖ ≤ ‖x‖)
    {W : Finset (Site n Le Lp Lm (fun i => Lg (c i))) → E} (hW : IsLocallyBounded W fun _ => q) :
    (∑ Ω, levelWeight (bad t) D W Ω = D (∑ Φ, W Φ)) ∧
      IsLocallyBounded (levelWeight (bad t) D W) (fun _ => stripRate A t q) ∧
      ∀ (Ω : Finset (Fin (n + 2))) (Φ : Finset (Site n Le Lp Lm (fun i => Lg (c i)))),
        bad t Φ = Ω → ∀ b : P.Branches c, b.Confined Φ →
          ∃ o : PauliFrame.LogicalFaults V n, P.logFlip c Ω o = b.flip :=
  ⟨sum_levelWeight _ _ _,
    isLocallyBounded_stripLevelWeight t hq
      (fun j cut => PauliFrame.LocatedProtocol.card_exRec_le_of_exRecSizeLE c hA j cut) D hD hW,
    fun _ _ hΦ _ hb => hΦ ▸ PauliFrame.LocatedProtocol.exists_logFlip_eq hdet hb⟩

/-! ### Concatenation: Theorem 15.5 for a general protocol -/

section Tower

variable {c q₀ : ℝ} {t : ℕ}

/-- The rate at level `l` of the tower, `p_th (q₀ / p_th) ^ ((t + 1) ^ l)` with
`p_th = thresholdRate c t` (eq. (15.96)). -/
noncomputable def towerRate (c : ℝ) (t : ℕ) (q₀ : ℝ) (l : ℕ) : ℝ :=
  thresholdRate c t * (q₀ / thresholdRate c t) ^ ((t + 1) ^ l)

theorem towerRate_zero (hc : 0 < c) : towerRate c t q₀ 0 = q₀ := by
  have := (thresholdRate_pos (t := t) hc).ne'
  simp only [towerRate, pow_zero, pow_one]
  field_simp

theorem towerRate_succ (hc : 0 < c) (ht : t ≠ 0) (l : ℕ) :
    towerRate c t q₀ (l + 1) = c * towerRate c t q₀ l ^ (t + 1) := by
  have hp := thresholdRate_pos (t := t) hc
  have hpow := thresholdRate_pow hc ht
  have hcp : c * thresholdRate c t ^ (t + 1) = thresholdRate c t := by
    rw [pow_succ, ← mul_assoc, hpow, mul_inv_cancel₀ hc.ne', one_mul]
  simp only [towerRate]
  rw [mul_pow, ← pow_mul, ← pow_succ, ← mul_assoc, hcp]

theorem towerRate_nonneg (hc : 0 < c) (hq₀ : 0 ≤ q₀) (l : ℕ) : 0 ≤ towerRate c t q₀ l := by
  have := thresholdRate_pos (t := t) hc
  unfold towerRate
  positivity

theorem towerRate_le (hc : 0 < c) (hq₀ : 0 ≤ q₀) (hle : q₀ ≤ thresholdRate c t) (l : ℕ) :
    towerRate c t q₀ l ≤ q₀ := by
  have hp := thresholdRate_pos (t := t) hc
  have hx0 : 0 ≤ q₀ / thresholdRate c t := div_nonneg hq₀ hp.le
  have hx1 : q₀ / thresholdRate c t ≤ 1 := (div_le_one hp).mpr hle
  have h1 : (q₀ / thresholdRate c t) ^ ((t + 1) ^ l) ≤ (q₀ / thresholdRate c t) ^ 1 :=
    pow_le_pow_of_le_one hx0 hx1 (Nat.one_le_pow _ _ (Nat.succ_pos t))
  calc towerRate c t q₀ l ≤ thresholdRate c t * (q₀ / thresholdRate c t) ^ 1 :=
        mul_le_mul_of_nonneg_left h1 hp.le
    _ = q₀ := by rw [pow_one]; field_simp

/-- Below the threshold the level rates tend to `0`, doubly exponentially. -/
theorem tendsto_towerRate (hc : 0 < c) (ht : t ≠ 0) (hq₀ : 0 ≤ q₀)
    (hlt : q₀ < thresholdRate c t) : Filter.Tendsto (towerRate c t q₀) Filter.atTop (nhds 0) := by
  have hp := thresholdRate_pos (t := t) hc
  have hx0 : 0 ≤ q₀ / thresholdRate c t := div_nonneg hq₀ hp.le
  have hx1 : q₀ / thresholdRate c t < 1 := (div_lt_one hp).mpr hlt
  have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one hx0 hx1).comp
    (tendsto_pow_atTop_atTop_of_one_lt (by omega : 1 < t + 1))
  have h2 := h1.const_mul (thresholdRate c t)
  rw [mul_zero] at h2
  exact h2

variable {Loc : ℕ → Type*} [∀ k, Fintype (Loc k)] [∀ k, DecidableEq (Loc k)] {E : ℕ → Type*}
  [∀ k, SeminormedAddCommGroup (E k)]

/-- **Concatenated non-Markovian level reduction** (Gottesman, eqs. (15.91)-(15.96)). Let
`W k` be the fault-path operators of the level-`k` simulation, `W L` the physical ones,
locally bounded with the uniform rate `q₀ ≤ p_th` (Lemma 15.6), and let every level reduce a
rate `q ≤ q₀` to `c q ^ (t + 1)` (Lemma 15.7: `strip_step` for the simulation of a one-block
circuit). Then the operators `W 0` of the simulated circuit are locally bounded with the rate
`p_th (q₀ / p_th) ^ ((t + 1) ^ L)`. -/
theorem isLocallyBounded_tower (hc : 0 < c) (ht : t ≠ 0) (hq₀ : 0 ≤ q₀)
    (hle : q₀ ≤ thresholdRate c t) (W : ∀ k, Finset (Loc k) → E k) (L : ℕ)
    (hL : IsLocallyBounded (W L) fun _ => q₀)
    (hstep : ∀ k < L, ∀ q, 0 ≤ q → q ≤ q₀ → IsLocallyBounded (W (k + 1)) (fun _ => q) →
      IsLocallyBounded (W k) fun _ => c * q ^ (t + 1)) :
    IsLocallyBounded (W 0) fun _ => towerRate c t q₀ L := by
  have key : ∀ i k, k + i = L → IsLocallyBounded (W k) fun _ => towerRate c t q₀ i := by
    intro i
    induction i with
    | zero =>
      intro k hk
      obtain rfl : k = L := by omega
      simpa [towerRate_zero hc] using hL
    | succ i ih =>
      intro k hk
      have h := hstep k (by omega) (towerRate c t q₀ i) (towerRate_nonneg hc hq₀ i)
        (towerRate_le hc hq₀ hle i) (ih (k + 1) (by omega))
      rwa [← towerRate_succ hc ht] at h
  exact key L 0 (by omega)

/-- **Theorem 15.5 for a general protocol, the bound** (Gottesman, eqs. (15.97)-(15.102)): with
the hypotheses of `isLocallyBounded_tower`, the bad part `∑_{Ω ≠ ∅} W_Ω` of the simulated
evolution of a circuit of `T` locations has norm at most `(1 + p_L) ^ T - 1`,
`p_L = p_th (q₀ / p_th) ^ ((t + 1) ^ L)`; the output is then within trace distance twice that
of the ideal one (`two_mul_sqrt_one_sub_le`). -/
theorem norm_bad_le_tower (hc : 0 < c) (ht : t ≠ 0) (hq₀ : 0 ≤ q₀)
    (hle : q₀ ≤ thresholdRate c t) (W : ∀ k, Finset (Loc k) → E k) (L : ℕ)
    (hL : IsLocallyBounded (W L) fun _ => q₀)
    (hstep : ∀ k < L, ∀ q, 0 ≤ q → q ≤ q₀ → IsLocallyBounded (W (k + 1)) (fun _ => q) →
      IsLocallyBounded (W k) fun _ => c * q ^ (t + 1)) :
    ‖∑ Ω with Ω.Nonempty, W 0 Ω‖ ≤ (1 + towerRate c t q₀ L) ^ Fintype.card (Loc 0) - 1 := by
  have h := NonMarkovianThreshold.norm_sum_nonempty_le
    (isLocallyBounded_tower hc ht hq₀ hle W L hL hstep)
  rwa [prod_const, card_univ] at h

/-- **Theorem 15.5 for a general protocol, the threshold** (Gottesman, Theorem 15.5): below the
threshold, the bound of `norm_bad_le_tower` for a circuit of `T` locations is below any `ε > 0`
from some level of concatenation on. -/
theorem exists_level_tower_lt (hc : 0 < c) (ht : t ≠ 0) (hq₀ : 0 ≤ q₀)
    (hlt : q₀ < thresholdRate c t) (T : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀, ∀ L ≥ L₀, (1 + towerRate c t q₀ L) ^ T - 1 < ε := by
  have h := (((tendsto_towerRate hc ht hq₀ hlt).const_add 1).pow T).sub_const 1
  simp only [add_zero, one_pow, sub_self] at h
  obtain ⟨L₀, hL₀⟩ := Filter.eventually_atTop.mp (h.eventually (gt_mem_nhds hε))
  exact ⟨L₀, hL₀⟩

end Tower

/-- **The threshold for `FT(C)` is positive** (non-vacuity of `isLocallyBounded_tower` with
`strip_step`): for exRecs of at most `A ≥ t + 1` locations there is a physical rate `q₀ > 0`
with `SmallRate A q₀` and `q₀ < p_th = thresholdRate (stripConst A t q₀) t`. -/
theorem exists_strip_threshold (A t : ℕ) (hA : t + 1 ≤ A) :
    ∃ q₀ : ℝ, 0 < q₀ ∧ SmallRate A q₀ ∧ q₀ < thresholdRate (stripConst A t q₀) t := by
  set K := stripConst A t 1 with hK
  have hKpos : 0 < K := stripConst_pos A t zero_le_one hA
  have hpK := thresholdRate_pos (t := t) hKpos
  have he := Real.exp_pos 1
  set q₀ : ℝ := min (1 / (4 * Real.exp 1 * (A + 1) * 3 ^ A)) (thresholdRate K t / 2) with hq₀
  have hpos1 : 0 < 1 / (4 * Real.exp 1 * (A + 1) * 3 ^ A) := by positivity
  have hq₀pos : 0 < q₀ := lt_min hpos1 (by linarith)
  have hq₀1 : q₀ ≤ 1 / (4 * Real.exp 1 * (A + 1) * 3 ^ A) := min_le_left _ _
  have hq₀2 : q₀ ≤ thresholdRate K t / 2 := min_le_right _ _
  have hden : (1 : ℝ) ≤ 4 * Real.exp 1 * (A + 1) * 3 ^ A := by
    have h1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    have h3 : (1 : ℝ) ≤ 3 ^ A := one_le_pow₀ (by norm_num)
    have hA1 : (1 : ℝ) ≤ A + 1 := by linarith [(Nat.cast_nonneg A : (0 : ℝ) ≤ A)]
    calc (1 : ℝ) ≤ 4 * 1 * 1 * 1 := by norm_num
      _ ≤ 4 * Real.exp 1 * (A + 1) * 3 ^ A := by gcongr
  have hq₀le1 : q₀ ≤ 1 := hq₀1.trans ((div_le_one (by positivity)).mpr hden)
  refine ⟨q₀, hq₀pos, ⟨hq₀pos.le, ?_⟩, ?_⟩
  · have hρ : (1 + 2 * q₀) ^ A ≤ 3 ^ A := pow_le_pow_left₀ (by linarith) (by linarith) _
    have hmul : 4 * Real.exp 1 * (A + 1) * 3 ^ A * q₀ ≤ 1 := by
      rwa [le_div_iff₀ (by positivity), mul_comm] at hq₀1
    have hA' : (A : ℝ) ≤ A + 1 := by linarith
    calc (A : ℝ) * Real.exp 1 * (2 * q₀) * (1 + 2 * q₀) ^ A
        ≤ (A + 1) * Real.exp 1 * (2 * q₀) * 3 ^ A := by gcongr
      _ = (4 * Real.exp 1 * (A + 1) * 3 ^ A * q₀) / 2 := by ring
      _ ≤ 1 / 2 := by linarith
  · have hc : stripConst A t q₀ ≤ K := by
      unfold stripConst
      rw [hK]
      unfold stripConst
      have hρ : (1 + 2 * q₀) ^ A ≤ (1 + 2 * 1) ^ A := pow_le_pow_left₀ (by linarith) (by linarith) _
      gcongr
    have hanti : thresholdRate K t ≤ thresholdRate (stripConst A t q₀) t := by
      unfold thresholdRate
      refine Real.rpow_le_rpow_of_nonpos (stripConst_pos A t hq₀pos.le hA) hc ?_
      rcases Nat.eq_zero_or_pos t with ht | ht
      · simp [ht]
      · have : (0 : ℝ) < t := by exact_mod_cast ht
        exact div_nonpos_of_nonpos_of_nonneg (by norm_num) this.le
    linarith

end NonMarkovianLevel

/-! ## Part 4: the decoded distribution and an erratum -/

namespace NonMarkovianLevel

open StripExRec StripCoherent

/-- **The decoded output distribution, eq. (15.62)**. Let the ideal \*-decoder act on the
computational basis of the output qubits of `FT(U)` as a relabeling `e : X ≃ Y × S` of the basis
states `x` into a logical basis state and a syndrome, and let `ψ` be the final state of system and
environment `B`. The probability of the logical outcome `y` after the decoder,
`∑_{s, b} |⟨y, s, b| (D ⊗ I) ψ⟩|²`, equals the probability that the classical decoding
`f x = (e x).1` of the measured output of `FT(U)` is `y`, `∑_{x, f x = y} ∑_b |⟨x, b|ψ⟩|²`. -/
theorem sum_decoded_eq {X Y S B : Type*} [Fintype X] [Fintype S] [Fintype B]
    [DecidableEq Y] (e : X ≃ Y × S) (ψ : X × B → ℂ) (y : Y) :
    ∑ s, ∑ b, ‖ψ (e.symm (y, s), b)‖ ^ 2 = ∑ x with (e x).1 = y, ∑ b, ‖ψ (x, b)‖ ^ 2 := by
  symm
  refine sum_nbij' (fun x => (e x).2) (fun s => e.symm (y, s)) ?_ ?_ ?_ ?_ ?_
  · exact fun _ _ => mem_coe.mpr (mem_univ _)
  · intro s _
    simp
  · intro x hx
    have hx' : (e x).1 = y := (mem_filter.mp hx).2
    rw [← hx']
    simp
  · intro s _
    simp
  · intro x hx
    have hx' : (e x).1 = y := (mem_filter.mp hx).2
    rw [← hx']
    simp

/-- The circuit of the counterexample: a preparation, no gate, a measurement, one location per
gadget. -/
abbrev TinySite : Type := Site 0 Unit Unit Unit fun _ => Empty

/-- **Erratum to eq. (15.72)**: with the truncation of Procedure 14.1, whether an exRec is bad is
not determined by the faults inside it, nor inside any set of locations of its exRec. For a code
correcting `t = 1` error, the fault paths `{prep, ec}` and `{prep, ec, meas}` have the same faults
in the (untruncated) preparation exRec, but the preparation exRec is bad for the first and good
for the second: in the second, the measurement exRec is bad, so the preparation exRec is truncated
and keeps one fault only. The book's step `{Φ | ∃ Ξ ⊇ Ω, Φ ↦ Ξ} = {Φ | Φ ∩ C_Ω ↦ Ω}` therefore
fails, and the bound of Lemma 15.7 needs the chain expansion of `hasRep_allBad`. -/
theorem badness_not_local :
    ∃ Φ₁ Φ₂ : Finset TinySite, Φ₁ ∩ exRec 0 false = Φ₂ ∩ exRec 0 false ∧ (0 : Fin 2) ∈ bad 1 Φ₁ ∧
      (0 : Fin 2) ∉ bad 1 Φ₂ := by
  refine ⟨{Site.prep (), Site.ec 0 ()}, {Site.prep (), Site.ec 0 (), Site.meas ()}, ?_, ?_, ?_⟩
  · decide
  · have h : badN 1 ({Site.prep (), Site.ec 0 ()} : Finset TinySite) 0 := by
      rw [badN_iff (by norm_num), ite_eq_right (by
        rw [badN_iff (by norm_num), ite_eq_right (not_badN_of_le (by norm_num))]
        decide)]
      decide
    exact h.2
  · intro h0
    have h : badN 1 ({Site.prep (), Site.ec 0 (), Site.meas ()} : Finset TinySite) 0 :=
      ⟨by norm_num, h0⟩
    rw [badN_iff (by norm_num), ite_eq_left (by
      rw [badN_iff (by norm_num), ite_eq_right (not_badN_of_le (by norm_num))]
      decide)] at h
    revert h
    decide

end NonMarkovianLevel
