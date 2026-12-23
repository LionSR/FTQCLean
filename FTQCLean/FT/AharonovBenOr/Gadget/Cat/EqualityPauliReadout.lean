/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Cat.EqualityPauliLedger

/-!
# Retained raw records for the coherent cat comparison

Pulling a fixed raw output back through a Pauli changes both the source
packet and the complex coefficient. The reference index is not pulled back.
-/

open Matrix ManyBody QuantumCircuit
open FTQCLean.ReversibleArithmetic

namespace FTQCLean.AharonovBenOr.Cat.Equality

variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
variable (p : ℕ) [Fact p.Prime]

/-- Pull back a recorded packet through the translation part of its Pauli. -/
def preReadPacket (P : Error I K p) (y : Candidate I p) (r : Record K p) :
    Packet I K p :=
  pack p y r - P.x

/-- The phase is evaluated at the input to the Pauli, not at the reported packet. -/
noncomputable def readPhase (P : Error I K p) (a : Packet I K p) : ℂ :=
  QuditPauli.phaseChar p P.phase * QuditPauli.phaseChar p (P.z ⬝ᵥ a)

private theorem pauli_mulVec_pullback (P : Error I K p) (ψ : Packet I K p → ℂ)
    (t : Packet I K p) :
    (P.toMatrix *ᵥ ψ) t = readPhase p P (t - P.x) * ψ (t - P.x) := by
  have h (a : Packet I K p) : t = a + P.x ↔ a = t - P.x :=
    ⟨fun e => eq_sub_iff_add_eq.mpr e.symm, fun e => (eq_sub_iff_add_eq.mp e).symm⟩
  simp only [Matrix.mulVec, dotProduct, QuditPauli.toMatrix_apply, readPhase,
    ite_mul, zero_mul, h, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The readout slice of the actual coherent history, with an arbitrary
untouched reference. The input may correlate the cat with the whole tape. -/
noncomputable def compareRawKet {R : Type} (edges : Addresses I K)
    (xs : List (ComparePauli I K p)) (ψ : Packet I K p → R → ℂ)
    (y : Candidate I p) (r : Record K p) (u : R) : ℂ :=
  (compareHistory p edges xs *ᵥ fun a => ψ a u) (pack p y r)

/-- The retained record is affine in the folded translation and the bra of
the record does not dephase earlier chronological fault histories. -/
theorem compareRawKet_eq {R : Type} (edges : Addresses I K)
    (xs : List (ComparePauli I K p)) (ks : List K) (hn : ks.Nodup)
    (hs : xs.map Prod.fst = comparisonSteps ks)
    (ψ : Packet I K p → R → ℂ) (y : Candidate I p) (r : Record K p) (u : R) :
    compareRawKet p edges xs ψ y r u =
      let P := comparePauliFold p edges xs 1
      let a := preReadPacket p P y r
      readPhase p P a * ψ (before p edges ks.toFinset a) u := by
  rw [compareRawKet, compareHistory_eq, hs, steps_comparisonSteps, ← Matrix.mulVec_mulVec,
    pauli_mulVec_pullback, core_mulVec p edges ks hn]
  rfl

/-- Compare two histories at the same actual readout, before summing over
records. Their ideal preimages and relative complex phase are separate. -/
theorem compareRawKet_cross {R : Type} (edges : Addresses I K)
    (xs zs : List (ComparePauli I K p)) (ks : List K) (hn : ks.Nodup)
    (hx : xs.map Prod.fst = comparisonSteps ks) (hz : zs.map Prod.fst = comparisonSteps ks)
    (ψ φ : Packet I K p → R → ℂ) (y y' : Candidate I p) (r : Record K p) (u v : R) :
    compareRawKet p edges xs ψ y r u * star (compareRawKet p edges zs φ y' r v) =
      let P := comparePauliFold p edges xs 1
      let Q := comparePauliFold p edges zs 1
      let a := preReadPacket p P y r
      let b := preReadPacket p Q y' r
      (readPhase p P a * star (readPhase p Q b)) *
        (ψ (before p edges ks.toFinset a) u * star (φ (before p edges ks.toFinset b) v)) := by
  rw [compareRawKet_eq p edges xs ks hn hx, compareRawKet_eq p edges zs ks hn hz]
  simp only [star_mul]
  ring

omit [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K] in
/-- The scratch supplied to the ideal inverse is the actual report minus
the folded scratch shift. The cat part is independently pulled back. -/
theorem preReadPacket_split (P : Error I K p) (y : Candidate I p) (r : Record K p) :
    preReadPacket p P y r =
      pack p (fun i => y i - P.x (.inl i)) (fun k => r k - P.x (.inr k)) := by
  funext s
  cases s <;> rfl


/-- For fresh scratch the raw report must equal the ideal comparison on
the pulled-back cat plus the folded scratch shift. A populated scratch
input, by contrast, must be evaluated at its full preimage. -/
theorem compareRawKet_fresh {R : Type} (edges : Addresses I K)
    (xs : List (ComparePauli I K p)) (ks : List K) (hn : ks.Nodup)
    (hall : ∀ k, k ∈ ks) (hs : xs.map Prod.fst = comparisonSteps ks)
    (ψ : Candidate I p → R → ℂ) (y : Candidate I p) (r : Record K p) (u : R) :
    compareRawKet p edges xs
      (fun a v => if (fun k => a (.inr k)) = 0 then ψ (fun i => a (.inl i)) v else 0)
      y r u =
    let P := comparePauliFold p edges xs 1
    let x := fun i : I => y i - P.x (.inl i)
    let d := fun k : K => P.x (.inr k)
    if r = diff p edges x + d then
      readPhase p P (preReadPacket p P y r) * ψ x u else 0 := by
  rw [compareRawKet_eq p edges xs ks hn hs]
  dsimp only
  let P := comparePauliFold p edges xs 1
  let x : Candidate I p := fun i => y i - P.x (.inl i)
  let d : Record K p := fun k => P.x (.inr k)
  have hc : before p edges ks.toFinset (preReadPacket p P y r) =
      pack p x (r - d - diff p edges x) := by
    funext j
    cases j with
    | inl i => rfl
    | inr k => simp [before, preReadPacket, pack, x, d, hall]
  rw [hc]
  change readPhase p P (preReadPacket p P y r) *
      (if r - d - diff p edges x = 0 then ψ x u else 0) =
      if r = diff p edges x + d then readPhase p P (preReadPacket p P y r) * ψ x u else 0
  have h : r - d - diff p edges x = 0 ↔ r = diff p edges x + d := by
    rw [sub_eq_zero, sub_eq_iff_eq_add]
  by_cases hr : r = diff p edges x + d
  · rw [ite_eq_left (h.mpr hr), ite_eq_left hr]
  · rw [ite_eq_right (fun hs' => hr (h.mp hs')), ite_eq_right hr, mul_zero]

end FTQCLean.AharonovBenOr.Cat.Equality
