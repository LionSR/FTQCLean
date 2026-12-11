/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Assumptions.NonMarkovianLevelReduction

/-!
# Amplitude representations with a rate at every location

`AmplitudeRep.HasRep` bounds `‖∑_Φ G Φ W_Φ‖` for fault-path operators `W` that are locally
bounded with one rate. In a tower with magic states the locations carry two rates: the first
rectangle on a qubit of the register inherits the faults of the encoder of this qubit and of the
raw magic state, which do not decrease with the level. This file states the same calculus for
rates `ρ : Loc → ℝ` that depend on the location: a function `G` of the fault paths has a
representation of cost `κ` when `G Φ = ∑_{Υ ⊆ Φ} a Υ` with `∑_Υ |a Υ| ∏_{l ∈ Υ} ρ l ≤ κ`.

## Main definitions

* `AmplitudeRep.HasRepW ρ C G κ`: a representation of `G` supported in `C` of cost at most `κ`
  at the rates `ρ`.

## Main statements

* `AmplitudeRep.norm_sum_smul_le_of_hasRepW`: `‖∑_Φ G Φ W_Φ‖ ≤ κ` for `W` locally bounded with
  the rates `ρ` (Lemma 15.6, eqs. (15.41)-(15.42), with a weight).
* `AmplitudeRep.HasRepW.add`, `sub`, `mul`, `prod`, `comap`, `HasRep.toW`: the calculus.
* `AmplitudeRep.hasRepW_one_sub_prod`: "at least one of several events on disjoint supports".
* `AmplitudeRep.hasRepW_two_le`: "at least two of several events on disjoint supports", of cost
  `C(N, 2) ε ^ 2 (1 + ε) ^ (N - 2)`; for `N = 15` this is the count of the malignant pairs of a
  round of distillation.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.2, Lemma 15.6 (p. 309) and the sums over fault paths in the proof of Lemma 15.7
(eqs. (15.59)-(15.104)).
-/

open Finset

namespace AmplitudeRep

variable {Loc : Type*} [Fintype Loc]

/-- A real function `G` of the fault paths has an *amplitude representation at the rates `ρ`*
supported in `C` of cost at most `κ`: `G Φ = ∑_{Υ ⊆ Φ} a Υ` for coefficients `a` vanishing
outside the subsets of `C`, with `∑_Υ |a Υ| ∏_{l ∈ Υ} ρ l ≤ κ`. -/
def HasRepW (ρ : Loc → ℝ) (C : Finset Loc) (G : Finset Loc → ℝ) (κ : ℝ) : Prop :=
  ∃ a : Finset Loc → ℝ, (∀ Υ, a Υ ≠ 0 → Υ ⊆ C) ∧ (∀ Φ, G Φ = ∑ Υ ∈ Φ.powerset, a Υ) ∧
    ∑ Υ, |a Υ| * ∏ l ∈ Υ, ρ l ≤ κ

section Basic

variable {ρ : Loc → ℝ} {C : Finset Loc} {G : Finset Loc → ℝ} {κ : ℝ}

/-- A representation stays one with a larger support and a larger cost. -/
theorem HasRepW.mono (h : HasRepW ρ C G κ) {C' : Finset Loc} (hC : C ⊆ C') {κ' : ℝ}
    (hκ : κ ≤ κ') : HasRepW ρ C' G κ' := by
  obtain ⟨a, ha, hG, hc⟩ := h
  exact ⟨a, fun Υ h => (ha Υ h).trans hC, hG, hc.trans hκ⟩

/-- A representation of a function is one of every function equal to it. -/
theorem HasRepW.congr (h : HasRepW ρ C G κ) {G' : Finset Loc → ℝ} (hG : ∀ Φ, G Φ = G' Φ) :
    HasRepW ρ C G' κ := by
  obtain ⟨a, ha, hG', hc⟩ := h
  exact ⟨a, ha, fun Φ => (hG Φ).symm.trans (hG' Φ), hc⟩

-- SKEL unit=g15.magic_amprep size=S route=the coefficient 1 at the empty set, as hasRep_one
/-- The constant `1` has a representation of cost `1` with empty support. -/
theorem hasRepW_one : HasRepW (Loc := Loc) ρ ∅ (fun _ => 1) 1 := by
  sorry

-- SKEL unit=g15.magic_amprep size=S route=the same coefficients; the product over Υ is q ^ #Υ
/-- A representation at a uniform rate `q` is one at any rates between `0` and `q` on its
support. -/
theorem HasRep.toW {q : ℝ} (h : HasRep q C G κ) (hρ0 : ∀ l ∈ C, 0 ≤ ρ l)
    (hρ : ∀ l ∈ C, ρ l ≤ q) : HasRepW ρ C G κ := by
  sorry

end Basic

variable [DecidableEq Loc] {ρ : Loc → ℝ} {C D : Finset Loc} {G H : Finset Loc → ℝ} {κ κ' : ℝ}

-- SKEL unit=g15.magic_amprep size=S route=as AmplitudeRep.norm_sum_smul_le
/-- **The norm bound of a representation** (Lemma 15.6 with a weight): for fault-path operators
locally bounded with the rates `ρ`, the sum weighted by `G` has norm at most the cost. -/
theorem norm_sum_smul_le_of_hasRepW {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {W : Finset Loc → E} (hW : IsLocallyBounded W ρ) (h : HasRepW ρ C G κ) :
    ‖∑ Φ, G Φ • W Φ‖ ≤ κ := by
  sorry

-- SKEL unit=g15.magic_amprep size=S route=the single coefficient 1 at {l}
/-- The indicator of a fault at the location `l` has a representation of cost `ρ l`. -/
theorem hasRepW_mem (ρ : Loc → ℝ) (l : Loc) :
    HasRepW ρ {l} (fun Φ => if l ∈ Φ then 1 else 0) (ρ l) := by
  sorry

-- SKEL unit=g15.magic_amprep size=S route=sum of the coefficients, as HasRep.add
/-- Representations add. -/
theorem HasRepW.add (h₁ : HasRepW ρ C G κ) (h₂ : HasRepW ρ D H κ') (hρ : ∀ l, 0 ≤ ρ l) :
    HasRepW ρ (C ∪ D) (fun Φ => G Φ + H Φ) (κ + κ') := by
  sorry

-- SKEL unit=g15.magic_amprep size=S route=difference of the coefficients, as HasRep.sub
/-- Representations subtract, with the sum of the costs. -/
theorem HasRepW.sub (h₁ : HasRepW ρ C G κ) (h₂ : HasRepW ρ D H κ') (hρ : ∀ l, 0 ≤ ρ l) :
    HasRepW ρ (C ∪ D) (fun Φ => G Φ - H Φ) (κ + κ') := by
  sorry

-- SKEL unit=g15.magic_amprep size=M route=convolution of the coefficients, as HasRep.mul
/-- **Representations on disjoint supports multiply**, with the product of the costs. -/
theorem HasRepW.mul (h₁ : HasRepW ρ C G κ) (h₂ : HasRepW ρ D H κ') (hCD : Disjoint C D)
    (hρ : ∀ l, 0 ≤ ρ l) : HasRepW ρ (C ∪ D) (fun Φ => G Φ * H Φ) (κ * κ') := by
  sorry

-- SKEL unit=g15.magic_amprep size=S route=induction on the finite set with HasRepW.mul
/-- **A finite product of representations on pairwise disjoint supports.** -/
theorem HasRepW.prod {ι : Type*} (s : Finset ι) {Cs : ι → Finset Loc}
    {Gs : ι → Finset Loc → ℝ} {κs : ι → ℝ} (h : ∀ i ∈ s, HasRepW ρ (Cs i) (Gs i) (κs i))
    (hd : (s : Set ι).PairwiseDisjoint Cs) (hρ : ∀ l, 0 ≤ ρ l) :
    HasRepW ρ (s.biUnion Cs) (fun Φ => ∏ i ∈ s, Gs i Φ) (∏ i ∈ s, κs i) := by
  sorry

omit [DecidableEq Loc] in
-- SKEL unit=g15.magic_amprep size=M route=coefficients carried to the images of the sets
/-- **Transport of a representation along an injection of the locations**: a function of the
fault paths of `Loc'` read on the preimage of a fault path of `Loc`. -/
theorem HasRepW.comap {Loc' : Type*} [Fintype Loc'] (f : Loc' ↪ Loc)
    {C' : Finset Loc'} {G' : Finset Loc' → ℝ} (h : HasRepW (fun l' => ρ (f l')) C' G' κ) :
    HasRepW ρ (C'.map f) (fun Φ => G' (Φ.preimage f f.injective.injOn)) κ := by
  sorry

-- SKEL unit=g15.magic_amprep size=M route=expand the product over the nonempty subsets of s
/-- **At least one of several events on disjoint supports**: for functions `Gs i` with
representations of costs `κs i` on pairwise disjoint supports, `1 - ∏ (1 - Gs i)` has a
representation of cost `∏ (1 + κs i) - 1`. -/
theorem hasRepW_one_sub_prod {ι : Type*} (s : Finset ι) {Cs : ι → Finset Loc}
    {Gs : ι → Finset Loc → ℝ} {κs : ι → ℝ} (h : ∀ i ∈ s, HasRepW ρ (Cs i) (Gs i) (κs i))
    (hd : (s : Set ι).PairwiseDisjoint Cs) (hρ : ∀ l, 0 ≤ ρ l) :
    HasRepW ρ (s.biUnion Cs) (fun Φ => 1 - ∏ i ∈ s, (1 - Gs i Φ)) (∏ i ∈ s, (1 + κs i) - 1) := by
  sorry

-- SKEL unit=g15.magic_amprep size=M route=coefficient (-1)^|I| (|I| - 1) of the product over I
/-- **At least two of several events on disjoint supports**: for functions `Gs i` with values
in `{0, 1}` and representations of cost `ε` on pairwise disjoint supports, the indicator that
at least two of them are `1` has a representation of cost `C(N, 2) ε ^ 2 (1 + ε) ^ (N - 2)`,
`N` the number of functions. -/
theorem hasRepW_two_le {ι : Type*} (s : Finset ι) {Cs : ι → Finset Loc}
    {Gs : ι → Finset Loc → ℝ} {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ i ∈ s, HasRepW ρ (Cs i) (Gs i) ε)
    (hval : ∀ i ∈ s, ∀ Φ, Gs i Φ = 0 ∨ Gs i Φ = 1) (hd : (s : Set ι).PairwiseDisjoint Cs)
    (hρ : ∀ l, 0 ≤ ρ l) :
    HasRepW ρ (s.biUnion Cs) (fun Φ => if 2 ≤ #{i ∈ s | Gs i Φ = 1} then 1 else 0)
      ((#s).choose 2 * ε ^ 2 * (1 + ε) ^ (#s - 2)) := by
  sorry

end AmplitudeRep
