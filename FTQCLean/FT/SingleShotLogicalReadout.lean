/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SingleShotNoisyMeasure
import FTQCLean.FT.SingleShotCircuitNoisyMeas

/-!
# Logical outcomes of a transversal measurement

A transversal measurement of a code block reads a bit string `y = c + e`: the ideal outcome `c`, a
codeword (`HX *ᵥ c = 0`), plus an error `e` (data error plus read-out flips). The read-out
decoder `decS₁` corrects `y` from its syndrome `HX *ᵥ y = HX *ᵥ e`, and a logical outcome is the
parity `ℓ ⬝ᵥ _` of the corrected bits for a logical operator `ℓ` orthogonal to the stabilizer
space `S`. The files `FTQCLean.FT.SingleShotMeasure`, `FTQCLean.FT.SingleShotNoisyMeasure` and
`FTQCLean.FT.SingleShotCircuitNoisyMeas` call a measurement wrong (`MeasError`,
`NoisyMeasError`, `CircNoisyMeasError`) when the corrected error `e + (decS₁ (HX *ᵥ e)).2` leaves
`S`. Here we show that this is the right notion: without it every logical outcome is correct, and
when `S` is cut out of `ker HX` by the logical operators, some logical outcome is wrong with it.

## Main statements

* `SingleShotBlocks.logical_readout_eq`: if the corrected error lies in `S`, every logical
  outcome of the corrected read-out equals that of the ideal outcome.
* `SingleShotBlocks.exists_logical_readout_ne`, `SingleShotBlocks.logical_readout_iff`: the
  converse, when `S` is the part of `ker HX` orthogonal to the logical operators.
* `SingleShotBlocks.not_measError_readout`, `SingleShotBlocks.not_noisyMeasError_readout`,
  `SingleShotBlocks.not_circNoisyMeasError_readout`: no measurement error gives correct logical
  outcomes.
* `SingleShotBlocks.sum_wrongNoisyReadout_le`: the probability of a wrong logical outcome of some
  measurement is at most the probability of `NoisyMeasError` of some measurement.

## Sources

* O. Fawzi, A. Grospellier, A. Leverrier, *Constant overhead quantum fault-tolerance with quantum
  expander codes*, arXiv:1808.03821.
* D. Gottesman, *Fault-tolerant quantum computation with constant overhead*, arXiv:1310.2984,
  Section 5.
-/

open Finset Matrix Relation SingleShot SingleShotPerc

namespace SingleShotBlocks

open SingleShotCSS

section Generic

variable {κ Q : Type*} [Fintype Q]

/-- **Correct logical read-out**: if the error `e`, corrected by the decoder from its syndrome,
lies in `S`, then for every codeword `c` and every logical operator `ℓ` orthogonal to `S`, the
logical outcome `ℓ ⬝ᵥ _` of the corrected read-out `c + e + (decS₁ (HX *ᵥ (c + e))).2` is the
ideal outcome `ℓ ⬝ᵥ c`. -/
theorem logical_readout_eq (HX : Matrix κ Q F2) (S : Submodule F2 (Q → F2)) {c e : Q → F2}
    (hc : HX *ᵥ c = 0) (decS₁ : (κ → F2) → (κ → F2) × (Q → F2)) {ℓ : Q → F2}
    (hℓ : ∀ s ∈ S, ℓ ⬝ᵥ s = 0) (he : e + (decS₁ (HX *ᵥ e)).2 ∈ S) :
    ℓ ⬝ᵥ (c + e + (decS₁ (HX *ᵥ (c + e))).2) = ℓ ⬝ᵥ c := by
  rw [mulVec_add, hc, zero_add, add_assoc, dotProduct_add, hℓ _ he, add_zero]

/-- **A corrected error outside `S` gives a wrong logical outcome**: if `S` contains every vector
of `ker HX` orthogonal to all logical operators of `Lg`, and the corrected error
`e + (decS₁ (HX *ᵥ e)).2` lies in `ker HX` but not in `S`, then for every codeword `c` some
`ℓ ∈ Lg` reads the corrected read-out wrongly. -/
theorem exists_logical_readout_ne (HX : Matrix κ Q F2) (S : Submodule F2 (Q → F2))
    (Lg : Set (Q → F2)) (hSL : ∀ v, HX *ᵥ v = 0 → (∀ ℓ ∈ Lg, ℓ ⬝ᵥ v = 0) → v ∈ S)
    {c e : Q → F2} (hc : HX *ᵥ c = 0) (decS₁ : (κ → F2) → (κ → F2) × (Q → F2))
    (hker : HX *ᵥ (e + (decS₁ (HX *ᵥ e)).2) = 0) (he : e + (decS₁ (HX *ᵥ e)).2 ∉ S) :
    ∃ ℓ ∈ Lg, ℓ ⬝ᵥ (c + e + (decS₁ (HX *ᵥ (c + e))).2) ≠ ℓ ⬝ᵥ c := by
  by_contra hcon
  push Not at hcon
  refine he (hSL _ hker fun ℓ hℓ => ?_)
  have h := hcon ℓ hℓ
  rw [mulVec_add, hc, zero_add, add_assoc, dotProduct_add] at h
  simpa using h

/-- **Correct logical read-out is equivalent to a corrected error in `S`**, when `S` is the part
of `ker HX` orthogonal to the logical operators of `Lg` and the corrected error lies in
`ker HX`. -/
theorem logical_readout_iff (HX : Matrix κ Q F2) (S : Submodule F2 (Q → F2))
    (Lg : Set (Q → F2)) (hLS : ∀ ℓ ∈ Lg, ∀ s ∈ S, ℓ ⬝ᵥ s = 0)
    (hSL : ∀ v, HX *ᵥ v = 0 → (∀ ℓ ∈ Lg, ℓ ⬝ᵥ v = 0) → v ∈ S)
    {c e : Q → F2} (hc : HX *ᵥ c = 0) (decS₁ : (κ → F2) → (κ → F2) × (Q → F2))
    (hker : HX *ᵥ (e + (decS₁ (HX *ᵥ e)).2) = 0) :
    (∀ ℓ ∈ Lg, ℓ ⬝ᵥ (c + e + (decS₁ (HX *ᵥ (c + e))).2) = ℓ ⬝ᵥ c) ↔
      e + (decS₁ (HX *ᵥ e)).2 ∈ S := by
  refine ⟨fun h => ?_, fun he ℓ hℓ => logical_readout_eq HX S hc decS₁ (hLS ℓ hℓ) he⟩
  by_contra he
  obtain ⟨ℓ, hℓ, hne⟩ := exists_logical_readout_ne HX S Lg hSL hc decS₁ hker he
  exact hne (h ℓ hℓ)

end Generic

variable {β κ Q : Type*} [Fintype β] [DecidableEq β] [Fintype κ] [Fintype Q] [DecidableEq κ]
  [DecidableEq Q] {HX : Matrix κ Q F2}

/-- **No wrong measured outcome gives correct logical outcomes**: if the measurement of block
`m.2` after `m.1` rounds is not a `MeasError`, then for every codeword `c` and every logical
operator `ℓ` orthogonal to `S`, the decoded read-out of `c` plus the block error has logical
outcome `ℓ ⬝ᵥ c`. -/
theorem not_measError_readout {S : Submodule F2 (Q → F2)} {T : ℕ}
    {decS : (β × κ → F2) → (β × κ → F2) × (β × Q → F2)} {L : ℕ → (β × Q → F2) → β × Q → F2}
    {decS₁ : (κ → F2) → (κ → F2) × (Q → F2)} {m : ℕ × β}
    {Φ : Finset (Fin T × ((β × Q) ⊕ (β × κ)))} (h : ¬ MeasError HX S decS L decS₁ m Φ)
    {c : Q → F2} (hc : HX *ᵥ c = 0) {ℓ : Q → F2} (hℓ : ∀ s ∈ S, ℓ ⬝ᵥ s = 0) :
    ℓ ⬝ᵥ (c + blk (physG (bdiag HX) decS L m.1 Φ) m.2 +
      (decS₁ (HX *ᵥ (c + blk (physG (bdiag HX) decS L m.1 Φ) m.2))).2) = ℓ ⬝ᵥ c :=
  logical_readout_eq HX S hc decS₁ hℓ (not_not.1 h)

/-- **No wrong measured outcome with noisy read-out gives correct logical outcomes**: if the
measurement of block `m.2` after `m.1` rounds is not a `NoisyMeasError`, then for every codeword
`c` and every logical operator `ℓ` orthogonal to `S`, the decoded read-out of `c` plus the block
error plus the read-out flips has logical outcome `ℓ ⬝ᵥ c`. -/
theorem not_noisyMeasError_readout {S : Submodule F2 (Q → F2)} {T : ℕ}
    {decS : (β × κ → F2) → (β × κ → F2) × (β × Q → F2)} {L : ℕ → (β × Q → F2) → β × Q → F2}
    {decS₁ : (κ → F2) → (κ → F2) × (Q → F2)} {m : Fin (T + 1) × β}
    {Φ : Finset ((Fin T × ((β × Q) ⊕ (β × κ))) ⊕ (Fin (T + 1) × (β × Q)))}
    (h : ¬ NoisyMeasError HX S decS L decS₁ m Φ)
    {c : Q → F2} (hc : HX *ᵥ c = 0) {ℓ : Q → F2} (hℓ : ∀ s ∈ S, ℓ ⬝ᵥ s = 0) :
    ℓ ⬝ᵥ (c + (blk (physG (bdiag HX) decS L m.1 Φ.toLeft) m.2 + readout m Φ) +
      (decS₁ (HX *ᵥ (c + (blk (physG (bdiag HX) decS L m.1 Φ.toLeft) m.2 +
        readout m Φ)))).2) = ℓ ⬝ᵥ c :=
  logical_readout_eq HX S hc decS₁ hℓ (not_not.1 h)

omit [Fintype κ] [DecidableEq κ] [DecidableEq Q] in
open ConstantOverheadCircuit SingleShotCirc in
/-- **No wrong measured outcome of the circuit gives correct logical outcomes**: if the
measurement of block `m.2` after `m.1` rounds of the circuit is not a `CircNoisyMeasError`, then
for every codeword `c` and every logical operator `ℓ` orthogonal to `Sb`, the decoded read-out of
`c` plus the frame-corrected data plus the read-out flips has logical outcome `ℓ ⬝ᵥ c`. -/
theorem not_circNoisyMeasError_readout {S T : ℕ} {τ : β × κ → β × Q → Fin S}
    {L : ℕ → (β × Q → F2) → β × Q → F2} {Sb : Submodule F2 (Q → F2)}
    {decS : (β × κ → F2) → (β × κ → F2) × (β × Q → F2)}
    {decS₁ : (κ → F2) → (κ → F2) × (Q → F2)} {m : Fin (T + 1) × β}
    {x : ExtLoc (β × Q) (β × κ) S T → F2} {y : RLoc β Q T → F2}
    (h : ¬ CircNoisyMeasError HX τ L Sb decS decS₁ m x y)
    {c : Q → F2} (hc : HX *ᵥ c = 0) {ℓ : Q → F2} (hℓ : ∀ s ∈ Sb, ℓ ⬝ᵥ s = 0) :
    ℓ ⬝ᵥ (c + (blk (dataG L x m.1 + frameG (bdiag HX) τ L decS x m.1) m.2 +
        fun q => y (m.1, (m.2, q))) +
      (decS₁ (HX *ᵥ (c + (blk (dataG L x m.1 + frameG (bdiag HX) τ L decS x m.1) m.2 +
        fun q => y (m.1, (m.2, q)))))).2) = ℓ ⬝ᵥ c :=
  logical_readout_eq HX Sb hc decS₁ hℓ (not_not.1 h)

variable (HX) in
/-- A **wrong logical outcome with noisy read-out**: for some codeword `c` and some logical
operator `ℓ` orthogonal to `S`, the decoded read-out of `c` plus the error of block `m.2` after
`m.1` rounds plus the read-out flips has logical outcome different from `ℓ ⬝ᵥ c`. -/
def WrongNoisyReadout (S : Submodule F2 (Q → F2)) {T : ℕ}
    (decS : (β × κ → F2) → (β × κ → F2) × (β × Q → F2)) (L : ℕ → (β × Q → F2) → β × Q → F2)
    (decS₁ : (κ → F2) → (κ → F2) × (Q → F2)) (m : Fin (T + 1) × β)
    (Φ : Finset ((Fin T × ((β × Q) ⊕ (β × κ))) ⊕ (Fin (T + 1) × (β × Q)))) : Prop :=
  ∃ c : Q → F2, HX *ᵥ c = 0 ∧ ∃ ℓ : Q → F2, (∀ s ∈ S, ℓ ⬝ᵥ s = 0) ∧
    ℓ ⬝ᵥ (c + (blk (physG (bdiag HX) decS L m.1 Φ.toLeft) m.2 + readout m Φ) +
      (decS₁ (HX *ᵥ (c + (blk (physG (bdiag HX) decS L m.1 Φ.toLeft) m.2 +
        readout m Φ)))).2) ≠ ℓ ⬝ᵥ c

noncomputable instance (S : Submodule F2 (Q → F2)) {T : ℕ}
    (decS : (β × κ → F2) → (β × κ → F2) × (β × Q → F2)) (L : ℕ → (β × Q → F2) → β × Q → F2)
    (decS₁ : (κ → F2) → (κ → F2) × (Q → F2)) (m : Fin (T + 1) × β) :
    DecidablePred (WrongNoisyReadout HX S decS L decS₁ m) :=
  Classical.decPred _

/-- **A wrong logical outcome is a wrong measured outcome**: `WrongNoisyReadout` implies
`NoisyMeasError`. -/
theorem noisyMeasError_of_wrongNoisyReadout {S : Submodule F2 (Q → F2)} {T : ℕ}
    {decS : (β × κ → F2) → (β × κ → F2) × (β × Q → F2)} {L : ℕ → (β × Q → F2) → β × Q → F2}
    {decS₁ : (κ → F2) → (κ → F2) × (Q → F2)} {m : Fin (T + 1) × β}
    {Φ : Finset ((Fin T × ((β × Q) ⊕ (β × κ))) ⊕ (Fin (T + 1) × (β × Q)))}
    (h : WrongNoisyReadout HX S decS L decS₁ m Φ) : NoisyMeasError HX S decS L decS₁ m Φ := by
  obtain ⟨c, hc, ℓ, hℓ, hne⟩ := h
  intro hmem
  exact hne (not_noisyMeasError_readout (not_not.2 hmem) hc hℓ)

/-- **A wrong logical outcome is at most as likely as a wrong measured outcome**: for nonnegative
weights `w`, the weight of the fault paths on which some measurement of `Meas` has a wrong
logical outcome is at most the weight of those on which some measurement is a
`NoisyMeasError`. -/
theorem sum_wrongNoisyReadout_le {S : Submodule F2 (Q → F2)} {T : ℕ}
    {decS : (β × κ → F2) → (β × κ → F2) × (β × Q → F2)} {L : ℕ → (β × Q → F2) → β × Q → F2}
    {decS₁ : (κ → F2) → (κ → F2) × (Q → F2)} (Meas : Finset (Fin (T + 1) × β))
    {w : Finset ((Fin T × ((β × Q) ⊕ (β × κ))) ⊕ (Fin (T + 1) × (β × Q))) → ℝ}
    (hw : ∀ Φ, 0 ≤ w Φ) :
    ∑ Φ with ∃ m ∈ Meas, WrongNoisyReadout HX S decS L decS₁ m Φ, w Φ ≤
      ∑ Φ with ∃ m ∈ Meas, NoisyMeasError HX S decS L decS₁ m Φ, w Φ := by
  refine sum_le_sum_of_subset_of_nonneg (fun Φ hΦ => ?_) fun Φ _ _ => hw Φ
  obtain ⟨m, hm, h⟩ := (mem_filter.1 hΦ).2
  exact mem_filter.2 ⟨mem_univ _, m, hm, noisyMeasError_of_wrongNoisyReadout h⟩

end SingleShotBlocks
