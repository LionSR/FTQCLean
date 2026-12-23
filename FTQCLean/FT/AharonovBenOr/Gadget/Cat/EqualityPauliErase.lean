/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Cat.EqualityPauliReadout

/-!
# Selected record erasure for native cat comparison

Off-diagonal terms are retained by the record test on the overlap of their
possible tapes. This is a raw-record calculation, not an instrument that
can be substituted for an earlier record-dependent operation.
-/

open Matrix ManyBody QuantumCircuit
open FTQCLean.ReversibleArithmetic

namespace FTQCLean.AharonovBenOr.Cat.Equality

variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
variable (p : ℕ) [Fact p.Prime]

def readCatSource (P : Error I K p) (y : Candidate I p) : Candidate I p :=
  fun i => y i - P.x (.inl i)

/-- The only possible record for this folded term, at this fixed output cat. -/
def predictedTape (edges : Addresses I K) (P : Error I K p) (y : Candidate I p) :
    Record K p :=
  diff p edges (readCatSource p P y) + fun k => P.x (.inr k)

/-- Embed a correlated cat and reference into an exactly fresh verifier tape. -/
def freshPacketKet {R : Type} (ψ : Candidate I p → R → ℂ) : Packet I K p → R → ℂ :=
  fun a v => if (fun k : K => a (.inr k)) = 0 then ψ (fun i => a (.inl i)) v else 0

/-- On the unique predicted record, the Weyl phase multiplies the pulled-back
cat amplitude. The reference label is unchanged. -/
noncomputable def predictedAmplitude {R : Type} (edges : Addresses I K)
    (P : Error I K p) (ψ : Candidate I p → R → ℂ) (y : Candidate I p) (u : R) : ℂ :=
  readPhase p P (preReadPacket p P y (predictedTape p edges P y)) *
    ψ (readCatSource p P y) u

/-- Factor out the nonzero amplitude before comparing two candidate output words. -/
theorem compareRawKet_predicted {R : Type} (edges : Addresses I K)
    (xs : List (ComparePauli I K p)) (ks : List K) (hn : ks.Nodup)
    (hall : ∀ k, k ∈ ks) (hs : xs.map Prod.fst = comparisonSteps ks)
    (ψ : Candidate I p → R → ℂ) (y : Candidate I p) (r : Record K p) (u : R) :
    compareRawKet p edges xs (freshPacketKet p ψ) y r u =
      let P := comparePauliFold p edges xs 1
      if r = predictedTape p edges P y then predictedAmplitude p edges P ψ y u else 0 := by
  change compareRawKet p edges xs
    (fun a v => if (fun k : K => a (.inr k)) = 0 then ψ (fun i => a (.inl i)) v else 0)
    y r u = _
  rw [compareRawKet_fresh p edges xs ks hn hall hs]
  let P := comparePauliFold p edges xs 1
  change (if r = predictedTape p edges P y then
    readPhase p P (preReadPacket p P y r) * ψ (readCatSource p P y) u else 0) = _
  by_cases h : r = predictedTape p edges P y
  · rw [ite_eq_left h]
    change _ = if r = predictedTape p edges P y then predictedAmplitude p edges P ψ y u else 0
    rw [ite_eq_left h, h]; rfl
  · change _ = if r = predictedTape p edges P y then predictedAmplitude p edges P ψ y u else 0
    rw [ite_eq_right h, ite_eq_right h]

/-- Selector identity used after the outcome is no longer needed by feedback.
Different histories with identical raw labels can interfere inside the same
selected block. A set of allowed records can represent acceptance or rejection. -/
theorem sum_compareRawKet_cross_selected {R : Type} (edges : Addresses I K)
    (xs zs : List (ComparePauli I K p)) (ks : List K) (hn : ks.Nodup)
    (hall : ∀ k, k ∈ ks)
    (hx : xs.map Prod.fst = comparisonSteps ks) (hz : zs.map Prod.fst = comparisonSteps ks)
    (S : Finset (Record K p)) (ψ φ : Candidate I p → R → ℂ)
    (y y' : Candidate I p) (u v : R) :
    (∑ r ∈ S, compareRawKet p edges xs (freshPacketKet p ψ) y r u *
      star (compareRawKet p edges zs (freshPacketKet p φ) y' r v)) =
    let P := comparePauliFold p edges xs 1
    let Q := comparePauliFold p edges zs 1
    let a := predictedTape p edges P y
    let b := predictedTape p edges Q y'
    if a ∈ S ∧ a = b then
      predictedAmplitude p edges P ψ y u * star (predictedAmplitude p edges Q φ y' v)
    else 0 := by
  simp only [compareRawKet_predicted p edges xs ks hn hall hx,
    compareRawKet_predicted p edges zs ks hn hall hz]
  let P := comparePauliFold p edges xs 1
  let Q := comparePauliFold p edges zs 1
  let a := predictedTape p edges P y
  let b := predictedTape p edges Q y'
  let A := predictedAmplitude p edges P ψ y u
  let B := predictedAmplitude p edges Q φ y' v
  change (∑ r ∈ S, (if r = a then A else 0) * star (if r = b then B else 0)) =
    if a ∈ S ∧ a = b then A * star B else 0
  calc
    _ = ∑ r ∈ S, if r = a then A * star (if a = b then B else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro r _
      by_cases h : r = a
      · subst r
        simp
      · simp [h]
    _ = _ := by
      rw [Finset.sum_ite_eq']
      by_cases hm : a ∈ S <;> by_cases he : a = b <;> simp [hm, he]

end FTQCLean.AharonovBenOr.Cat.Equality
