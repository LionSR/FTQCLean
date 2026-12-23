/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Cat.EqualityFaultSupport
import FTQCLean.FT.AharonovBenOr.Gadget.Cat.AdjacentVerification
import FTQCLean.FT.AharonovBenOr.Gadget.Cat.DataCoupling

/-!
# Accepted candidate after one comparison interaction fault

The input to the comparison is the clean cat. A single Pauli follows one
native SUM or inverse SUM, on its two outputs. The other comparisons,
including preparation and raw readout of all fresh verifiers, are ideal.
-/

open Matrix QuantumCircuit
open scoped Kronecker

namespace FTQCLean.AharonovBenOr.Cat.Equality

variable {J K : Type} [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
variable (p : ℕ) [Fact p.Prime]

abbrev Wire (J : Type) := Cat.Site J

def throughInteraction (pre : List K) (b : K × Bool) : List (K × Bool) :=
  comparisonSteps pre ++ if b.2 then [(b.1, false), (b.1, true)] else [(b.1, false)]

theorem steps_append (edges : Addresses (Wire J) K) (pre post : List (K × Bool)) :
    (steps p edges (pre ++ post)).op = (steps p edges post).op * (steps p edges pre).op := by
  induction pre with
  | nil => simp [steps]
  | cons j js ih =>
    simp only [List.cons_append, steps, UnitaryCircuit.op_comp, ih, Matrix.mul_assoc]

omit [Fintype K] [DecidableEq K] in
private theorem through_append_after (pre post : List K) (b : K × Bool) :
    throughInteraction pre b ++ afterInteraction b post =
      comparisonSteps (pre ++ b.1 :: post) := by
  obtain ⟨k, o⟩ := b
  cases o <;> simp [throughInteraction, afterInteraction, comparisonSteps, List.append_assoc]

/-- Matrix of the actual addressed sequence with the location Pauli
inserted immediately after interaction `b`. -/
noncomputable def faultOp (edges : Addresses (Wire J) K) (pre post : List K) (b : K × Bool)
    (P : Error (Wire J) K p) : Matrix (Packet (Wire J) K p) (Packet (Wire J) K p) ℂ :=
  ((steps p edges (afterInteraction b post)).op * P.toMatrix) *
    (steps p edges (throughInteraction pre b)).op

private theorem faultOp_eq (edges : Addresses (Wire J) K) (pre post : List K) (b : K × Bool)
    (P Q : Error (Wire J) K p)
    (h : (steps p edges (afterInteraction b post)).op * P.toMatrix =
      Q.toMatrix * (steps p edges (afterInteraction b post)).op) :
    faultOp p edges pre post b P = Q.toMatrix * (core p edges (pre ++ b.1 :: post)).op := by
  rw [faultOp, h, Matrix.mul_assoc, ← steps_append, through_append_after, steps_comparisonSteps]

/-- Insert fresh verifiers and select their physical computational
readout. The preparation and read matrices are those of the native schedule. -/
noncomputable def faultyCandidateBranch (edges : Addresses (Wire J) K)
    (pre post : List K) (b : K × Bool) (P : Error (Wire J) K p) (r : Record K p) :
    Matrix (Word J p) (Word J p) ℂ :=
  fun y x => faultOp p edges pre post b P (pack p y r) (pack p x 0)

theorem faultyCandidateBranch_eq_layers (edges : Addresses (Wire J) K)
    (pre post : List K) (b : K × Bool) (P : Error (Wire J) K p)
    (f : (freshLayer p edges).Index) (d : (readLayer p edges).Index) (y x : Word J p) :
    (((readLayer p edges).kraus KrausGate.ev d * faultOp p edges pre post b P) *
      (freshLayer p edges).kraus KrausGate.ev f) (port p y) (port p x) =
      faultyCandidateBranch p edges pre post b P (readValue p d) y x := by
  rw [Matrix.mul_apply]
  simp only [freshLayer_kraus, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Matrix.mul_apply, readLayer_kraus, ite_mul, zero_mul, one_mul,
    faultyCandidateBranch]

def candidateX (Q : Error (Wire J) K p) : Word J p := fun i => Q.x (.inl i)

def candidateZ (Q : Error (Wire J) K p) : ZMod p := ∑ i : Wire J, Q.z (.inl i)

def verifierX (Q : Error (Wire J) K p) : Record K p := fun k => Q.x (.inr k)

omit [Fintype K] [DecidableEq K] in
private theorem clean_diff (edges : Addresses (Wire J) K) (y : Word J p)
    (h : onSupport p Finset.univ y) : diff p edges y = 0 := by
  have hy (i : Wire J) : y i = y none := by
    cases i with
    | none => rfl
    | some j => simpa only [onSupport, Finset.mem_univ, ite_true] using h j
  funext k
  simp [diff, hy]

private theorem core_column (edges : Addresses (Wire J) K) (ks : List K)
    (hn : ks.Nodup) (hall : ∀ k, k ∈ ks) (y : Packet (Wire J) K p) (x : Word J p) :
    (core p edges ks).op y (pack p x 0) =
      if y = pack p x (diff p edges x) then 1 else 0 := by
  calc
    _ = ((core p edges ks).op *ᵥ Pi.single (pack p x 0) 1) y := by
      rw [Matrix.mulVec_single_one, Matrix.col_apply]
    _ = _ := ?_
  simp only [core_mulVec p edges ks hn, Pi.single_apply]
  congr 1
  apply propext
  constructor
  · intro h
    funext s
    cases s with
    | inl i => exact congrFun h (.inl i)
    | inr k =>
      have hk : k ∈ ks.toFinset := List.mem_toFinset.mpr (hall k)
      have hd : y (.inr k) - diff p edges (fun i => y (.inl i)) k = 0 := by
        simpa only [before, pack, Pi.zero_apply, hk, ite_true] using congrFun h (.inr k)
      have hx : (fun i => y (.inl i)) = x := funext fun i => congrFun h (.inl i)
      rw [hx] at hd
      exact sub_eq_zero.mp hd
  · rintro rfl
    funext s
    cases s with
    | inl _ => rfl
    | inr k =>
      have hk : k ∈ ks.toFinset := List.mem_toFinset.mpr (hall k)
      simp [before, pack, hk]

private theorem faultKet_entry (edges : Addresses (Wire J) K) (pre post : List K)
    (b : K × Bool) (P Q : Error (Wire J) K p)
    (hc : faultOp p edges pre post b P = Q.toMatrix * (core p edges (pre ++ b.1 :: post)).op)
    (hn : (pre ++ b.1 :: post).Nodup) (hall : ∀ k, k ∈ pre ++ b.1 :: post)
    (r : Record K p) (y : Word J p) :
    (faultyCandidateBranch p edges pre post b P r *ᵥ catKet p) y =
      ∑ x : Word J p, Q.toMatrix (pack p y r) (pack p x 0) * catKet p x := by
  simp only [Matrix.mulVec, dotProduct, faultyCandidateBranch, hc, Matrix.mul_apply,
    core_column p edges _ hn hall, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : onSupport p Finset.univ x
  · rw [clean_diff p edges x hx]
  · simp [catKet, partialCat, hx]

private theorem error_entry (Q : Error (Wire J) K p) (r : Record K p) (y x : Word J p) :
    Q.toMatrix (pack p y r) (pack p x 0) =
      if x = y - candidateX p Q ∧ r = verifierX p Q then
        QuditPauli.phaseChar p Q.phase *
          QuditPauli.phaseChar p (∑ i : Wire J, Q.z (.inl i) * x i) else 0 := by
  rw [QuditPauli.toMatrix_apply]
  have he : pack p y r = pack p x 0 + Q.x ↔ x = y - candidateX p Q ∧ r = verifierX p Q := by
    constructor
    · intro h
      exact ⟨funext fun i => (eq_sub_iff_add_eq.mpr (congrFun h (.inl i)).symm),
        funext fun k => by
          simpa only [Pi.add_apply, pack, Pi.zero_apply, zero_add, verifierX] using
            congrFun h (.inr k)⟩
    · rintro ⟨hx, hr⟩
      funext s
      cases s with
      | inl i => exact (eq_sub_iff_add_eq.mp (congrFun hx i)).symm
      | inr k =>
        simpa only [Pi.add_apply, pack, Pi.zero_apply, zero_add, verifierX] using congrFun hr k
  simp [he, dotProduct, Fintype.sum_sum_type, pack]

omit [Fintype K] [DecidableEq K] in
private theorem phase_constant (Q : Error (Wire J) K p) (x : Word J p) :
    QuditPauli.phaseChar p (∑ i : Wire J, Q.z (.inl i) * x i) * catKet p x =
      shiftedCat p none (candidateZ p Q) x := by
  unfold shiftedCat
  by_cases hx : onSupport p Finset.univ x
  · have hy (i : Wire J) : x i = x none := by
      cases i with
      | none => rfl
      | some j => simpa only [onSupport, Finset.mem_univ, ite_true] using hx j
    have he : (∑ i : Wire J, Q.z (.inl i) * x i) = candidateZ p Q * x none := by
      simp only [hy, candidateZ, Finset.sum_mul]
    rw [he]
  · simp [catKet, partialCat, hx]

/-- An exact conditional branch once a Pauli has been conjugated
through the physical suffix. -/
theorem faultyCandidate_of_output (edges : Addresses (Wire J) K) (pre post : List K)
    (b : K × Bool) (P Q : Error (Wire J) K p)
    (he : (steps p edges (afterInteraction b post)).op * P.toMatrix =
      Q.toMatrix * (steps p edges (afterInteraction b post)).op)
    (hn : (pre ++ b.1 :: post).Nodup) (hall : ∀ k, k ∈ pre ++ b.1 :: post)
    (r : Record K p) :
    faultyCandidateBranch p edges pre post b P r *ᵥ catKet p =
      if r = verifierX p Q then
        QuditPauli.phaseChar p Q.phase • Coupling.residualCat p (candidateX p Q) (candidateZ p Q)
      else 0 := by
  funext y
  rw [faultKet_entry p edges pre post b P Q (faultOp_eq p edges pre post b P Q he) hn hall]
  simp only [error_entry]
  by_cases hr : r = verifierX p Q
  · simp only [hr, eq_self, and_true, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, Pi.smul_apply, smul_eq_mul, Coupling.residualCat, mul_assoc, phase_constant]
  · simp [hr]

/-- At most one candidate shift, phases confined to two endpoints, and
the complete exact unnormalized branch for every verifier report. -/
theorem faultyCandidate_clean (edges : Addresses (Wire J) K) (pre post : List K)
    (b : K × Bool) (P : Error (Wire J) K p)
    (hP : ∀ s ∉ pair edges b, P.x s = 0 ∧ P.z s = 0)
    (hn : (pre ++ b.1 :: post).Nodup) (hall : ∀ k, k ∈ pre ++ b.1 :: post) :
    ∃ Q : Error (Wire J) K p, Confined p edges b.1 Q ∧
      (∀ i, Sum.inl i ≠ control edges b → candidateX p Q i = 0) ∧
      ∀ r, faultyCandidateBranch p edges pre post b P r *ᵥ catKet p =
        if r = verifierX p Q then
          QuditPauli.phaseChar p Q.phase • Coupling.residualCat p (candidateX p Q) (candidateZ p Q)
        else 0 := by
  obtain ⟨Q, hc, hx, he⟩ := contained_suffix p edges b post P hP
  exact ⟨Q, hc, fun i hi => (hx i).trans (hP (.inl i) (by simp [hi, target])).1,
    faultyCandidate_of_output p edges pre post b P Q he hn hall⟩

end FTQCLean.AharonovBenOr.Cat.Equality
