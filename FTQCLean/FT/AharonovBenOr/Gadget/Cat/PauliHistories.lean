/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Cat.DataCoupling

/-!
# Pauli faults in the native comparator

Coherent histories of several Pauli faults, erasure of records, and the routing of a reserve cat
with misreported decisions.
-/

section

open Matrix ManyBody QuantumCircuit
open FTQCLean.ReversibleArithmetic

namespace FTQCLean.AharonovBenOr.Cat.Equality

variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]

variable (p : ℕ) [Fact p.Prime]

/-!
## Coherent Pauli histories in the native comparator

Each list entry is one chronological native SUM occurrence followed by its
Pauli. The folded error retains its central phase as well as both coordinates.
An edge phase mask accounts for all controls sharing a dirty verifier wire.
-/

/-- A native time slot and its full post-gate Pauli, including phase. -/
abbrev ComparePauli (I K : Type) (p : ℕ) := (K × Bool) × Error I K p

/-- Move each accumulated Pauli through the next native comparator, then
multiply the new fault on the left. Order controls the central Weyl phase. -/
def comparePauliFold (edges : Addresses I K)
    (xs : List (ComparePauli I K p)) (P : Error I K p) : Error I K p :=
  xs.foldl (fun Q entry => entry.2 * evolve p edges entry.1 Q) P

/-- The actual matrix history, without any intermediate measurement. -/
noncomputable def compareHistory (edges : Addresses I K) :
    List (ComparePauli I K p) → Matrix (Packet I K p) (Packet I K p) ℂ
  | [] => 1
  | x :: xs => compareHistory edges xs * (x.2.toMatrix * (stepGate p edges x.1).op)

/-- Exact matrix factorization, so the simplification is valid on every
coherent superposition and with an untouched reference register. -/
theorem compareHistory_mul_pauli (edges : Addresses I K)
    (xs : List (ComparePauli I K p)) (P : Error I K p) :
    compareHistory p edges xs * P.toMatrix =
      (comparePauliFold p edges xs P).toMatrix *
        (steps p edges (xs.map Prod.fst)).op := by
  induction xs generalizing P with
  | nil => simp [compareHistory, comparePauliFold, steps]
  | cons x xs ih =>
    rw [compareHistory, Matrix.mul_assoc, Matrix.mul_assoc, stepGate_mul_error,
      ← Matrix.mul_assoc x.2.toMatrix, ← map_mul, ← Matrix.mul_assoc, ih]
    simp only [comparePauliFold, List.foldl_cons, List.map_cons, steps, UnitaryCircuit.op_comp,
      Matrix.mul_assoc]

/-- The folded operator agrees with the physical history at the full
output packet, not just after taking absolute squares of the entries. -/
theorem compareHistory_eq (edges : Addresses I K) (xs : List (ComparePauli I K p)) :
    compareHistory p edges xs =
      (comparePauliFold p edges xs 1).toMatrix *
        (steps p edges (xs.map Prod.fst)).op := by
  simpa only [map_one, Matrix.mul_one] using compareHistory_mul_pauli p edges xs 1

/-- A coherent expansion over histories on one fixed schedule retains
complex weights. The matrix identity does not dephase across faults. -/
theorem sum_compareHistory_eq {A : Type} (edges : Addresses I K) (S : Finset A)
    (w : A → ℂ) (xs : A → List (ComparePauli I K p)) (bs : List (K × Bool))
    (h : ∀ a ∈ S, (xs a).map Prod.fst = bs) :
    (∑ a ∈ S, w a • compareHistory p edges (xs a)) =
      (∑ a ∈ S, w a • (comparePauliFold p edges (xs a) 1).toMatrix) *
        (steps p edges bs).op := by
  rw [Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro a ha
  rw [compareHistory_eq, h a ha, Matrix.smul_mul]

omit [Fintype I] [Fintype K] in
private theorem evolve_cat_x (edges : Addresses I K) (b : K × Bool)
    (P : Error I K p) (i : I) : (evolve p edges b P).x (.inl i) = P.x (.inl i) := by
  by_cases hb : b.2 <;> simp [evolve, hb, QuditPauli.sumGateFun, QuditPauli.sumGateInvFun, target]

/-- Every cat X shift comes from an incoming shift or a direct cat shift
at a fault occurrence. In contrast, cat Z can propagate from a verifier. -/
theorem comparePauliFold_cat_x (edges : Addresses I K) (xs : List (ComparePauli I K p))
    (P : Error I K p) (i : I) :
    (comparePauliFold p edges xs P).x (.inl i) =
      P.x (.inl i) + (xs.map fun x => x.2.x (.inl i)).sum := by
  induction xs generalizing P with
  | nil => simp [comparePauliFold]
  | cons x xs ih =>
    rw [show comparePauliFold p edges (x :: xs) P =
      comparePauliFold p edges xs (x.2 * evolve p edges x.1 P) from rfl, ih]
    simp only [GenPauli.mul_x, Pi.add_apply, evolve_cat_x, List.map_cons, List.sum_cons]
    abel

/-- The support budget separates direct cat errors from verifier phase
errors, which can return to the cat at either endpoint of their edge. -/
def ComparePhaseMask (T : Set I) (J : Set K)
    (P : Error I K p) : Prop :=
  (∀ i ∉ T, P.x (.inl i) = 0 ∧ P.z (.inl i) = 0) ∧ (∀ j ∉ J, P.z (.inr j) = 0)

omit [DecidableEq I] [DecidableEq K] in
private theorem comparePhaseMask_mul (T : Set I) (J : Set K)
    (P Q : Error I K p) (hP : ComparePhaseMask p T J P)
    (hQ : ComparePhaseMask p T J Q) :
    ComparePhaseMask p T J (P * Q) := by
  refine ⟨fun i hi => ?_, fun j hj => ?_⟩
  · simp [GenPauli.mul_x, GenPauli.mul_z, (hP.1 i hi).1, (hP.1 i hi).2,
      (hQ.1 i hi).1, (hQ.1 i hi).2]
  · simp [GenPauli.mul_z, hP.2 j hj, hQ.2 j hj]

omit [Fintype I] [Fintype K] in
private theorem comparePhaseMask_evolve (edges : Addresses I K) (T : Set I) (J : Set K)
    (hJ : ∀ j ∈ J, (edges j).1 ∈ T ∧ (edges j).2 ∈ T)
    (b : K × Bool) (P : Error I K p) (hP : ComparePhaseMask p T J P) :
    ComparePhaseMask p T J (evolve p edges b P) := by
  refine ⟨fun i hi => ⟨(evolve_cat_x p edges b P i).trans (hP.1 i hi).1, ?_⟩, fun j hj => ?_⟩
  · have hz := (hP.1 i hi).2
    by_cases hc : (Sum.inl i : Site I K) = control edges b
    · have hnot : b.1 ∉ J := by
        intro hm
        cases hb : b.2
        · apply hi
          rw [show i = (edges b.1).1 by simpa [control, hb] using hc]
          exact (hJ b.1 hm).1
        · apply hi
          rw [show i = (edges b.1).2 by simpa [control, hb] using hc]
          exact (hJ b.1 hm).2
      have ht : P.z (target b) = 0 := hP.2 b.1 hnot
      rw [hc] at hz
      by_cases hb : b.2 <;> simp [evolve, hb, QuditPauli.sumGateFun, QuditPauli.sumGateInvFun,
        hc, hz, ht]
    · by_cases hb : b.2 <;> simp [evolve, hb, QuditPauli.sumGateFun, QuditPauli.sumGateInvFun,
        Function.update_of_ne hc, hz]
  · have hz := hP.2 j hj
    by_cases hb : b.2 <;> simp [evolve, hb, QuditPauli.sumGateFun, QuditPauli.sumGateInvFun,
      control, hz]

/-- A fixed support mask for every branch of a coherent fault expansion.
The mask need not be tight and its justification does not depend on
cancellation of phases or measurement probabilities. -/
theorem comparePauliFold_mask (edges : Addresses I K) (T : Set I) (J : Set K)
    (hJ : ∀ j ∈ J, (edges j).1 ∈ T ∧ (edges j).2 ∈ T)
    (xs : List (ComparePauli I K p)) (P : Error I K p)
    (hP : ComparePhaseMask p T J P)
    (hx : ∀ x ∈ xs, ComparePhaseMask p T J x.2) :
    ComparePhaseMask p T J (comparePauliFold p edges xs P) := by
  induction xs generalizing P with
  | nil => exact hP
  | cons x xs ih =>
    exact ih _ (comparePhaseMask_mul p T J _ _
      (hx x (List.mem_cons_self ..)) (comparePhaseMask_evolve p edges T J hJ x.1 P hP))
      (fun y hy => hx y (List.mem_cons_of_mem _ hy))

/-!
## Retained raw records for the coherent cat comparison

Pulling a fixed raw output back through a Pauli changes both the source
packet and the complex coefficient. The reference index is not pulled back.
-/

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

/-!
## Selected record erasure for native cat comparison

Off-diagonal terms are retained by the record test on the overlap of their
possible tapes. This is a raw-record calculation, not an instrument that
can be substituted for an earlier record-dependent operation.
-/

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

/-!
## Record-controlled reserve routing

A second candidate may already be correlated with the first candidate and an
external reference. Deliver the first candidate on acceptance and the reserve
on rejection, retaining the unused candidate and the full comparison record.
-/

/-- Controlled permutation on the two cat registers for a fixed raw report. -/
def reserveRoute (S : Finset (Record K p)) (r : Record K p) :
    Equiv.Perm (Candidate I p × Candidate I p) :=
  if r ∈ S then Equiv.refl _ else Equiv.prodComm _ _

omit [Fintype I] [DecidableEq I] [DecidableEq K] [Fact p.Prime] in
theorem reserveRoute_involutive (S : Finset (Record K p)) (r : Record K p) :
    Function.Involutive (reserveRoute (I := I) p S r) := by
  intro a
  by_cases h : r ∈ S <;> simp [reserveRoute, h]

/-- Inverse routing on the delivered and retained labels. Swapping does not
discard the rejected candidate or redraw the comparison record. -/
noncomputable def reserveRawKet {R : Type} (edges : Addresses I K)
    (xs : List (ComparePauli I K p)) (S : Finset (Record K p))
    (ψ : Candidate I p → Candidate I p → R → ℂ)
    (d e : Candidate I p) (r : Record K p) (u : R) : ℂ :=
  if r ∈ S then compareRawKet p edges xs (freshPacketKet p (fun c v => ψ c e v)) d r u
  else compareRawKet p edges xs (freshPacketKet p (fun c v => ψ c d v)) e r u

/-- Evaluating an actual routed packet is a pullback along the controlled
permutation, with the same tape and reference. -/
theorem reserveRawKet_apply_route {R : Type} (edges : Addresses I K)
    (xs : List (ComparePauli I K p)) (S : Finset (Record K p))
    (ψ : Candidate I p → Candidate I p → R → ℂ)
    (a : Candidate I p × Candidate I p) (r : Record K p) (u : R) :
    reserveRawKet p edges xs S ψ (reserveRoute p S r a).1 (reserveRoute p S r a).2 r u =
      compareRawKet p edges xs (freshPacketKet p (fun c w => ψ c a.2 w)) a.1 r u := by
  by_cases h : r ∈ S <;> simp [reserveRoute, reserveRawKet, h]

/-- Cross terms of two fault histories after routing and erasing only the
comparison record. The reserve/retained labels and reference remain live. -/
theorem sum_reserveRawKet_cross {R : Type} (edges : Addresses I K)
    (xs zs : List (ComparePauli I K p)) (ks : List K) (hn : ks.Nodup)
    (hall : ∀ k, k ∈ ks)
    (hx : xs.map Prod.fst = comparisonSteps ks) (hz : zs.map Prod.fst = comparisonSteps ks)
    (S : Finset (Record K p)) (ψ φ : Candidate I p → Candidate I p → R → ℂ)
    (d e d' e' : Candidate I p) (u v : R) :
    (∑ r, reserveRawKet p edges xs S ψ d e r u *
      star (reserveRawKet p edges zs S φ d' e' r v)) =
    let P := comparePauliFold p edges xs 1
    let Q := comparePauliFold p edges zs 1
    (if predictedTape p edges P d ∈ S ∧ predictedTape p edges P d = predictedTape p edges Q d'
      then predictedAmplitude p edges P (fun c w => ψ c e w) d u *
        star (predictedAmplitude p edges Q (fun c w => φ c e' w) d' v) else 0) +
    (if predictedTape p edges P e ∉ S ∧ predictedTape p edges P e = predictedTape p edges Q e'
      then predictedAmplitude p edges P (fun c w => ψ c d w) e u *
        star (predictedAmplitude p edges Q (fun c w => φ c d' w) e' v) else 0) := by
  let A := fun r : Record K p =>
    compareRawKet p edges xs (freshPacketKet p (fun c w => ψ c e w)) d r u *
      star (compareRawKet p edges zs (freshPacketKet p (fun c w => φ c e' w)) d' r v)
  let B := fun r : Record K p =>
    compareRawKet p edges xs (freshPacketKet p (fun c w => ψ c d w)) e r u *
      star (compareRawKet p edges zs (freshPacketKet p (fun c w => φ c d' w)) e' r v)
  have hsplit : (∑ r, reserveRawKet p edges xs S ψ d e r u *
      star (reserveRawKet p edges zs S φ d' e' r v)) =
      (∑ r ∈ S, A r) + (∑ r ∈ Finset.univ.filter (· ∉ S), B r) := by
    have hS : Finset.univ.filter (· ∈ S) = S := by ext r; simp
    have hA : (∑ r ∈ S, A r) = ∑ r, if r ∈ S then A r else 0 := by
      rw [← Finset.sum_filter, hS]
    rw [hA, Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro r _
    by_cases h : r ∈ S <;> simp [h, reserveRawKet, A, B]
  rw [hsplit]
  unfold A B
  rw [sum_compareRawKet_cross_selected p edges xs zs ks hn hall hx hz,
    sum_compareRawKet_cross_selected p edges xs zs ks hn hall hx hz]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- A parsed decision is not a substitute for the raw record. Two histories
routed to the same output by the same decision still cannot interfere unless
their raw records agree. -/
theorem reserveRawKet_cross_zero_of_distinct {R : Type} (edges : Addresses I K)
    (xs zs : List (ComparePauli I K p)) (ks : List K) (hn : ks.Nodup)
    (hall : ∀ k, k ∈ ks)
    (hx : xs.map Prod.fst = comparisonSteps ks) (hz : zs.map Prod.fst = comparisonSteps ks)
    (S : Finset (Record K p)) (ψ φ : Candidate I p → Candidate I p → R → ℂ)
    (d e d' e' : Candidate I p) (u v : R)
    (hd : predictedTape p edges (comparePauliFold p edges xs 1) d ≠
      predictedTape p edges (comparePauliFold p edges zs 1) d')
    (he : predictedTape p edges (comparePauliFold p edges xs 1) e ≠
      predictedTape p edges (comparePauliFold p edges zs 1) e') :
    (∑ r, reserveRawKet p edges xs S ψ d e r u *
      star (reserveRawKet p edges zs S φ d' e' r v)) = 0 := by
  rw [sum_reserveRawKet_cross p edges xs zs ks hn hall hx hz]
  simp [hd, he]

/-!
## Post-routing Pauli faults on the two cat ports

The classical report is read before the controlled exchange. A Pauli on its
quantum outputs does not change that report, but it changes the two labels
used to test record agreement and can change the relative phase.
-/

def portSource (P : Error I I p) (a : Candidate I p) (s : I → I ⊕ I) :
    Candidate I p :=
  fun i => a i - P.x (s i)

/-- Raw leaf after applying an actual Weyl matrix to the delivered and unused
cat ports at a fixed classical outcome; no action on the external reference. -/
noncomputable def reservePauliKet {R : Type} (edges : Addresses I K)
    (xs : List (ComparePauli I K p)) (S : Finset (Record K p))
    (ψ : Candidate I p → Candidate I p → R → ℂ) (P : Error I I p)
    (d e : Candidate I p) (r : Record K p) (u : R) : ℂ :=
  (P.toMatrix *ᵥ fun a => reserveRawKet p edges xs S ψ
    (fun i => a (.inl i)) (fun i => a (.inr i)) r u) (pack p d e)

/-- Pull the output labels back through the fault, evaluating its phase at
the pre-translation labels. Acceptance still uses the original tape. -/
theorem reservePauliKet_eq {R : Type} (edges : Addresses I K)
    (xs : List (ComparePauli I K p)) (S : Finset (Record K p))
    (ψ : Candidate I p → Candidate I p → R → ℂ) (P : Error I I p)
    (d e : Candidate I p) (r : Record K p) (u : R) :
    reservePauliKet p edges xs S ψ P d e r u =
    readPhase p P (pack p d e - P.x) *
      reserveRawKet p edges xs S ψ (portSource p P d Sum.inl)
        (portSource p P e Sum.inr) r u := by
  have h (a : Packet I I p) : pack p d e = a + P.x ↔ a = pack p d e - P.x :=
    ⟨fun q => eq_sub_iff_add_eq.mpr q.symm, fun q => (eq_sub_iff_add_eq.mp q).symm⟩
  simp only [reservePauliKet, Matrix.mulVec, dotProduct, QuditPauli.toMatrix_apply, readPhase,
    ite_mul, zero_mul, h, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rfl

/-- On rejection the outgoing unused-port shift affects the tested candidate;
the delivered-port shift affects only the reserve input label. -/
theorem reservePauliKet_rejected {R : Type} (edges : Addresses I K)
    (xs : List (ComparePauli I K p)) (S : Finset (Record K p))
    (ψ : Candidate I p → Candidate I p → R → ℂ) (P : Error I I p)
    (d e : Candidate I p) (r : Record K p) (u : R) (hr : r ∉ S) :
    reservePauliKet p edges xs S ψ P d e r u =
    readPhase p P (pack p d e - P.x) *
      compareRawKet p edges xs (freshPacketKet p (fun c w => ψ c (portSource p P d Sum.inl) w))
        (portSource p P e Sum.inr) r u := by
  rw [reservePauliKet_eq]
  simp [reserveRawKet, hr]

/-- Pullback commutes with the final sum over the actual raw report. The two
physical histories may have different outgoing Weyl errors and preimages. -/
theorem sum_reservePauliKet_cross {R : Type} (edges : Addresses I K)
    (xs zs : List (ComparePauli I K p)) (S : Finset (Record K p))
    (ψ φ : Candidate I p → Candidate I p → R → ℂ) (P Q : Error I I p)
    (d e d' e' : Candidate I p) (u v : R) :
    (∑ r, reservePauliKet p edges xs S ψ P d e r u *
      star (reservePauliKet p edges zs S φ Q d' e' r v)) =
    (readPhase p P (pack p d e - P.x) * star (readPhase p Q (pack p d' e' - Q.x))) *
      ∑ r, reserveRawKet p edges xs S ψ (portSource p P d Sum.inl)
        (portSource p P e Sum.inr) r u *
        star (reserveRawKet p edges zs S φ (portSource p Q d' Sum.inl)
          (portSource p Q e' Sum.inr) r v) := by
  simp only [reservePauliKet_eq, Finset.mul_sum, star_mul]
  apply Finset.sum_congr rfl
  intro r _
  ring

/-- Even after distinct quantum output faults, unmatched original reports
kill a cross term. Both possible inverse routes must be checked. -/
theorem sum_reservePauliKet_cross_zero_of_distinct {R : Type} (edges : Addresses I K)
    (xs zs : List (ComparePauli I K p)) (ks : List K) (hn : ks.Nodup)
    (hall : ∀ k, k ∈ ks)
    (hx : xs.map Prod.fst = comparisonSteps ks) (hz : zs.map Prod.fst = comparisonSteps ks)
    (S : Finset (Record K p)) (ψ φ : Candidate I p → Candidate I p → R → ℂ)
    (P Q : Error I I p) (d e d' e' : Candidate I p) (u v : R)
    (hd : predictedTape p edges (comparePauliFold p edges xs 1) (portSource p P d Sum.inl) ≠
      predictedTape p edges (comparePauliFold p edges zs 1) (portSource p Q d' Sum.inl))
    (he : predictedTape p edges (comparePauliFold p edges xs 1) (portSource p P e Sum.inr) ≠
      predictedTape p edges (comparePauliFold p edges zs 1) (portSource p Q e' Sum.inr)) :
    (∑ r, reservePauliKet p edges xs S ψ P d e r u *
      star (reservePauliKet p edges zs S φ Q d' e' r v)) = 0 := by
  rw [sum_reservePauliKet_cross,
    reserveRawKet_cross_zero_of_distinct p edges xs zs ks hn hall hx hz _ _ _ _ _ _ _ _ _ hd he,
    mul_zero]

/-!
## Misreported decisions with retained raw records

The raw comparison record has already been copied at the readout cut.
The classical controller can route using a different reported value.
Keeping both records prevents the classical control path from spuriously
recombining quantum branches with different raw measurement histories.
-/

def reportAccepted (S : Finset (Record K p)) (f : Record K p → Record K p) :
    Finset (Record K p) :=
  Finset.univ.filter fun r => f r ∈ S

omit [Fintype I] [DecidableEq I] in
theorem mem_reportAccepted (S : Finset (Record K p)) (f : Record K p → Record K p)
    (r : Record K p) : r ∈ reportAccepted p S f ↔ f r ∈ S := by
  simp [reportAccepted]

/-- At fixed original record, attach the controller's report and route according
to that report. A deterministic controller need not be injective. -/
noncomputable def reportedReserveKet {R : Type} (edges : Addresses I K)
    (xs : List (ComparePauli I K p)) (S : Finset (Record K p))
    (f : Record K p → Record K p) (ψ : Candidate I p → Candidate I p → R → ℂ)
    (d e : Candidate I p) (r q : Record K p) (u : R) : ℂ :=
  if q = f r then reserveRawKet p edges xs (reportAccepted p S f) ψ d e r u else 0

/-- Tracing the controller report at a fixed raw record imposes equality of
the two reports; it does not erase the raw record. -/
theorem sum_reportedReserveKet_cross {R : Type} (edges : Addresses I K)
    (xs zs : List (ComparePauli I K p)) (S : Finset (Record K p))
    (f g : Record K p → Record K p) (ψ φ : Candidate I p → Candidate I p → R → ℂ)
    (d e d' e' : Candidate I p) (r : Record K p) (u v : R) :
    (∑ q, reportedReserveKet p edges xs S f ψ d e r q u *
      star (reportedReserveKet p edges zs S g φ d' e' r q v)) =
    if f r = g r then reserveRawKet p edges xs (reportAccepted p S f) ψ d e r u *
      star (reserveRawKet p edges zs (reportAccepted p S g) φ d' e' r v)
    else 0 := by
  let A := reserveRawKet p edges xs (reportAccepted p S f) ψ d e r u
  let B := reserveRawKet p edges zs (reportAccepted p S g) φ d' e' r v
  change (∑ q, (if q = f r then A else 0) * star (if q = g r then B else 0)) = _
  calc
    _ = ∑ q, if q = f r then A * star (if f r = g r then B else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro q _
      by_cases h : q = f r
      · subst q
        simp
      · simp [h]
    _ = _ := by
      rw [Finset.sum_ite_eq']
      by_cases h : f r = g r <;> simp [h, A, B]

/-- If the recorded controller outputs agree, the pullback of acceptance
also agrees at this raw record. Report faults cannot create an
accept/reject interference term. -/
theorem reportedReserveKet_cross_decision_zero {R : Type} (edges : Addresses I K)
    (xs zs : List (ComparePauli I K p)) (S : Finset (Record K p))
    (f g : Record K p → Record K p) (ψ φ : Candidate I p → Candidate I p → R → ℂ)
    (d e d' e' : Candidate I p) (r : Record K p) (u v : R)
    (hf : f r ∈ S) (hg : g r ∉ S) :
    (∑ q, reportedReserveKet p edges xs S f ψ d e r q u *
      star (reportedReserveKet p edges zs S g φ d' e' r q v)) = 0 := by
  rw [sum_reportedReserveKet_cross, ite_eq_right (show f r ≠ g r from fun h => hg (h ▸ hf))]

/-- The matching-report selector is applied to raw records, not to
histories. Tests of both acceptance and rejection can use the two selectors
separately without identifying raw measurements with the same report. -/
theorem sum_reportedReserveKet_cross_selected {R : Type} (edges : Addresses I K)
    (xs zs : List (ComparePauli I K p)) (S : Finset (Record K p))
    (f g : Record K p → Record K p) (ψ φ : Candidate I p → Candidate I p → R → ℂ)
    (d e d' e' : Candidate I p) (u v : R) :
    (∑ r, ∑ q, reportedReserveKet p edges xs S f ψ d e r q u *
      star (reportedReserveKet p edges zs S g φ d' e' r q v)) =
    (∑ r ∈ Finset.univ.filter (fun r => f r = g r ∧ f r ∈ S),
      compareRawKet p edges xs (freshPacketKet p (fun c w => ψ c e w)) d r u *
        star (compareRawKet p edges zs (freshPacketKet p (fun c w => φ c e' w)) d' r v)) +
    (∑ r ∈ Finset.univ.filter (fun r => f r = g r ∧ f r ∉ S),
      compareRawKet p edges xs (freshPacketKet p (fun c w => ψ c d w)) e r u *
        star (compareRawKet p edges zs (freshPacketKet p (fun c w => φ c d' w)) e' r v)) := by
  simp only [sum_reportedReserveKet_cross, Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r _
  by_cases h : f r = g r
  · by_cases hr : f r ∈ S
    · have hq : g r ∈ S := h ▸ hr
      simp [h, hq, reserveRawKet, mem_reportAccepted]
    · have hq : g r ∉ S := h ▸ hr
      simp [h, hq, reserveRawKet, mem_reportAccepted]
  · simp [h]

/-- With one common reporting rule the final raw-record sum has exactly
the old form with the acceptance set pulled back, even for a constant rule.
This step would not be valid if the circuit needed the raw record later. -/
theorem sum_reportedReserveKet_cross_same {R : Type} (edges : Addresses I K)
    (xs zs : List (ComparePauli I K p)) (S : Finset (Record K p))
    (f : Record K p → Record K p) (ψ φ : Candidate I p → Candidate I p → R → ℂ)
    (d e d' e' : Candidate I p) (u v : R) :
    (∑ r, ∑ q, reportedReserveKet p edges xs S f ψ d e r q u *
      star (reportedReserveKet p edges zs S f φ d' e' r q v)) =
    ∑ r, reserveRawKet p edges xs (reportAccepted p S f) ψ d e r u *
      star (reserveRawKet p edges zs (reportAccepted p S f) φ d' e' r v) := by
  simp only [sum_reportedReserveKet_cross, ite_true]

end FTQCLean.AharonovBenOr.Cat.Equality

end

/-!
## Exact multi-occurrence X ledger for the native cat comparator

The native addressed comparator already supplies the coherent branch
operators and one-location Pauli support. Here we retain the chronology
of arbitrary local X translations: a scratch translation never returns
to the cat word and adds its entire signed shift to the returned tape.
This basis calculation does not identify coherent histories with the
same report or replace the paper's noisy equality and reserve circuit.
-/

namespace FTQCLean.AharonovBenOr.Cat.Equality

variable {I E : Type} (p : ℕ)

abbrev CatCompareState (p : ℕ) (I E : Type) := Candidate I p × Record E p

/-- One oriented SUM location. Its scratch target never controls a cat
gate, independent of the order used to execute these locations. -/
structure CatCompareCell (I E : Type) where
  control : I
  target : E
  subtract : Bool

variable [DecidableEq E]

/-- One elementary control-to-target basis update. -/
def CatCompareCell.apply (c : CatCompareCell I E) (z : CatCompareState p I E) :
    CatCompareState p I E :=
  (z.1, fun e => if e = c.target then
    z.2 e + (if c.subtract then -z.1 c.control else z.1 c.control) else z.2 e)

/-- One physical fault translation after the SUM, on at most the cat
control and the scratch target. Phases are outside this shift ledger. -/
def CatCompareCell.shift (c : CatCompareCell I E) [DecidableEq I]
    (a b : ZMod p) (z : CatCompareState p I E) : CatCompareState p I E :=
  (fun i => z.1 i + if i = c.control then a else 0,
    fun e => z.2 e + if e = c.target then b else 0)

/-- Faulted run retains one pair of shifts per *physical* SUM occurrence,
rather than treating both cat legs of a difference as a single gate. -/
def runCatCompare [DecidableEq I]
    (steps : List (CatCompareCell I E × (ZMod p × ZMod p)))
    (z : CatCompareState p I E) : CatCompareState p I E :=
  steps.foldl (fun w (c, a, b) => c.shift p a b (c.apply p w)) z

/-- The output cat word depends on the control shifts only. No causal
path brings a scratch X shift back to any cat leg. -/
theorem runCatCompare_fst [DecidableEq I]
    (steps : List (CatCompareCell I E × (ZMod p × ZMod p)))
    (z : CatCompareState p I E) (i : I) :
    (runCatCompare p steps z).1 i =
      z.1 i + (steps.map fun w => if i = w.1.control then w.2.1 else 0).sum := by
  induction steps generalizing z with
  | nil => simp [runCatCompare]
  | cons w tail ih =>
    change (runCatCompare p tail (w.1.shift p w.2.1 w.2.2 (w.1.apply p z))).1 i = _
    rw [ih]
    simp only [CatCompareCell.shift, CatCompareCell.apply, List.map_cons, List.sum_cons,
      add_assoc]

/-- If no occurrence with a nonzero control shift addresses a leg,
that leg is unchanged for the full verification schedule. -/
theorem runCatCompare_fst_of_noControlShift [DecidableEq I]
    (steps : List (CatCompareCell I E × (ZMod p × ZMod p)))
    (z : CatCompareState p I E) (i : I)
    (h : ∀ w ∈ steps, i = w.1.control → w.2.1 = 0) :
    (runCatCompare p steps z).1 i = z.1 i := by
  rw [runCatCompare_fst]
  suffices (steps.map fun w => if i = w.1.control then w.2.1 else 0).sum = 0 by
    rw [this, add_zero]
  induction steps with
  | nil => rfl
  | cons w tail ih =>
    rw [List.map_cons, List.sum_cons, ih (fun v hv => h v (List.mem_cons_of_mem _ hv))]
    by_cases hw : i = w.1.control
    · simp [hw, h w (List.mem_cons_self ..) hw]
    · simp [hw]

/-- Adding an arbitrary scratch-only translation before the run preserves
the final word and adds that same translation to the final tape. -/
theorem runCatCompare_addScratch [DecidableEq I]
    (steps : List (CatCompareCell I E × (ZMod p × ZMod p)))
    (z : CatCompareState p I E) (δ : E → ZMod p) :
    runCatCompare p steps (z.1, z.2 + δ) =
      let w := runCatCompare p steps z
      (w.1, w.2 + δ) := by
  induction steps generalizing z with
  | nil => rfl
  | cons w tail ih =>
    let step := fun z => w.1.shift p w.2.1 w.2.2 (w.1.apply p z)
    change runCatCompare p tail (step (z.1, z.2 + δ)) =
      ((runCatCompare p tail (step z)).1, (runCatCompare p tail (step z)).2 + δ)
    have h : step (z.1, z.2 + δ) = ((step z).1, (step z).2 + δ) := by
      refine Prod.ext (by rfl) ?_
      funext e
      by_cases he : e = w.1.target <;>
        simp only [step, CatCompareCell.apply, CatCompareCell.shift, Pi.add_apply, he,
          ite_true, ite_false] <;> abel
    rw [h, ih]

/-- Erase scratch translations while keeping every physical location,
order and control translation fixed. -/
def clearCatScratchShifts (steps : List (CatCompareCell I E × (ZMod p × ZMod p))) :
    List (CatCompareCell I E × (ZMod p × ZMod p)) :=
  steps.map fun w => (w.1, w.2.1, 0)

/-- Scratch-only X faults contribute an exact signed sum to the tape,
even with arbitrary other control translations in the same execution. -/
theorem runCatCompare_clearScratchShifts [DecidableEq I]
    (steps : List (CatCompareCell I E × (ZMod p × ZMod p)))
    (z : CatCompareState p I E) :
    runCatCompare p steps z =
      let clean := runCatCompare p (clearCatScratchShifts p steps) z
      (clean.1, clean.2 + fun e =>
        (steps.map fun w => if e = w.1.target then w.2.2 else 0).sum) := by
  induction steps generalizing z with
  | nil =>
    change z = (z.1, z.2 + 0)
    rw [add_zero]
  | cons w tail ih =>
    let actual := w.1.shift p w.2.1 w.2.2 (w.1.apply p z)
    let clean := w.1.shift p w.2.1 0 (w.1.apply p z)
    let δ : E → ZMod p := fun e => if e = w.1.target then w.2.2 else 0
    have h : actual = (clean.1, clean.2 + δ) := by
      refine Prod.ext (by rfl) ?_
      funext e
      simp [actual, clean, δ, CatCompareCell.shift]
    change runCatCompare p tail actual =
      ((runCatCompare p (clearCatScratchShifts p tail) clean).1,
        (runCatCompare p (clearCatScratchShifts p tail) clean).2 +
          fun e => δ e + (tail.map fun v => if e = v.1.target then v.2.2 else 0).sum)
    rw [h, runCatCompare_addScratch, ih]
    refine Prod.ext (by rfl) ?_
    funext e
    simp only [Pi.add_apply]
    abel

section Native

variable [DecidableEq I] [Fact p.Prime]

/-- Recover the control, target and sign from one native occurrence.
False selects the negative SUM on the first address endpoint. -/
def compareCell (edges : Addresses I E) (b : E × Bool) : CatCompareCell I E :=
  ⟨if b.2 then (edges b.1).2 else (edges b.1).1, b.1, !b.2⟩

omit [DecidableEq E] [DecidableEq I] [Fact p.Prime] in
private theorem compareSplit_apply (z : CatCompareState p I E) (i : Site I E) :
    split p z i = pack p z.1 z.2 i := rfl

/-- Under packet packing, one ledger cell is exactly the basis action
of the native positive SUM or its inverse at the same address. -/
theorem pack_compareCell_apply (edges : Addresses I E) (b : E × Bool)
    (z : CatCompareState p I E) :
    split p ((compareCell edges b).apply p z) =
      if b.2 then addEquiv p edges b (split p z)
      else (addEquiv p edges b).symm (split p z) := by
  obtain ⟨k, s⟩ := b
  funext j
  cases s <;> cases j with
  | inl i =>
    simp [compareCell, CatCompareCell.apply, compareSplit_apply, pack, addEquiv,
      QuditClifford.sumEquiv, target]
  | inr e =>
    by_cases h : e = k
    · subst e
      simp [compareCell, CatCompareCell.apply, compareSplit_apply, pack, addEquiv,
        QuditClifford.sumEquiv, control, target, sub_eq_add_neg]
    · simp [compareCell, CatCompareCell.apply, compareSplit_apply, pack, addEquiv,
        QuditClifford.sumEquiv, target, h]

/-- Native basis translation supported on the two ends of the specified
physical SUM location. The scratch and control remain disjoint. -/
def shiftPacket (edges : Addresses I E) (b : E × Bool) (a t : ZMod p)
    (z : Packet I E p) : Packet I E p :=
  fun i => z i + (if i = control edges b then a else 0) +
    if i = target b then t else 0

theorem pack_compareCell_shift (edges : Addresses I E) (b : E × Bool)
    (a t : ZMod p) (z : CatCompareState p I E) :
    split p ((compareCell edges b).shift p a t z) =
      shiftPacket p edges b a t (split p z) := by
  funext i
  cases i with
  | inl i =>
    by_cases h : i = (if b.2 then (edges b.1).2 else (edges b.1).1) <;>
      simp [compareSplit_apply, pack, CatCompareCell.shift, shiftPacket, control, target,
        compareCell, h]
  | inr e =>
    by_cases h : e = b.1 <;>
      simp [compareSplit_apply, pack, CatCompareCell.shift, shiftPacket, control, target,
        compareCell, h]

/-- Chronological native basis program with post-gate X shifts.
The address list may repeat tags, but each list occurrence carries its
own fault data; physical aliasing across calls is a separate premise. -/
def runNativeCompareX (edges : Addresses I E)
    (steps : List ((E × Bool) × (ZMod p × ZMod p))) (z : Packet I E p) :
    Packet I E p :=
  steps.foldl (fun w (b, a, t) =>
    shiftPacket p edges b a t
      (if b.2 then addEquiv p edges b w else (addEquiv p edges b).symm w)) z

/-- Exact agreement with native addressed basis dynamics at every
cut. Keeping the full packet here avoids dropping scratch records. -/
theorem runNativeCompareX_eq (edges : Addresses I E)
    (steps : List ((E × Bool) × (ZMod p × ZMod p))) (z : CatCompareState p I E) :
    runNativeCompareX p edges steps (split p z) =
      split p (runCatCompare p (steps.map fun w => (compareCell edges w.1, w.2)) z) := by
  induction steps generalizing z with
  | nil => rfl
  | cons w tail ih =>
    let c := compareCell edges w.1
    change runNativeCompareX p edges tail
        (shiftPacket p edges w.1 w.2.1 w.2.2
          (if w.1.2 then addEquiv p edges w.1 (split p z)
            else (addEquiv p edges w.1).symm (split p z))) =
      split p (runCatCompare p (tail.map fun v => (compareCell edges v.1, v.2))
        (c.shift p w.2.1 w.2.2 (c.apply p z)))
    rw [← pack_compareCell_apply, ← pack_compareCell_shift, ih]

/-- A scratch fault cannot alter a cat coordinate, even with arbitrary
later control faults. Cat X support is bounded by the controls of the
locations with nonzero cat translation. -/
theorem runNativeCompareX_cat (edges : Addresses I E)
    (steps : List ((E × Bool) × (ZMod p × ZMod p))) (z : CatCompareState p I E) (i : I) :
    runNativeCompareX p edges steps (split p z) (.inl i) =
      z.1 i + (steps.map fun w =>
        if i = (compareCell edges w.1).control then w.2.1 else 0).sum := by
  rw [runNativeCompareX_eq]
  change (runCatCompare p _ z).1 i = _
  rw [runCatCompare_fst, List.map_map]
  rfl

/-- The tape retains the exact scratch shifts; equal cat words are not
a license to identify the resulting full native branch histories. -/
theorem runNativeCompareX_tape (edges : Addresses I E)
    (steps : List ((E × Bool) × (ZMod p × ZMod p))) (z : CatCompareState p I E) (e : E) :
    runNativeCompareX p edges steps (split p z) (.inr e) =
      runNativeCompareX p edges (steps.map fun w => (w.1, w.2.1, 0)) (split p z) (.inr e) +
        (steps.map fun w => if e = w.1.1 then w.2.2 else 0).sum := by
  rw [runNativeCompareX_eq, runNativeCompareX_eq]
  change (runCatCompare p _ z).2 e = (runCatCompare p _ z).2 e + _
  rw [runCatCompare_clearScratchShifts]
  simp only [Pi.add_apply, clearCatScratchShifts, List.map_map]
  rfl

end Native

end FTQCLean.AharonovBenOr.Cat.Equality
