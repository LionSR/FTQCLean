/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.Surface.Seam.PatchDistance

/-!
# Physical readout of both inherited patch syndromes

A fresh ancilla reads each inherited row, one row at a time on the enlarged
patch. The scan follows the last ideal seam read and precedes bridge readout.
Only the two original patch data registers carry an initial Pauli X error.
-/

open Finset Matrix QuantumCircuit
open LatticeSurgery.Seam.Noise
open LatticeSurgery.Seam.Persistent (shift zMask projector_shift)

namespace LatticeSurgery.Seam.Early

variable {m : ℕ}

/-- The native prep/CNOT/read Kraus branch, indexed by its reported bit. -/
noncomputable def rowBranch (j : OldZ m) (b : F2) :=
  let u := zMask (.inl j)
  ((Bulk.instrument u).kraus KrausGate.ev ((Bulk.outcomeEquiv u).symm b)).submatrix
    Bulk.label Bulk.label

theorem rowBranch_eq (j : OldZ m) (b : F2) :
    rowBranch j b = Bulk.read (zMask (.inl j)) b := by
  rw [rowBranch,Bulk.instrument_branch]
  exact congrArg _ ((Bulk.outcomeEquiv _).apply_symm_apply b)

/-- The old checks act on patch data and have no support on a bridge. -/
theorem bulk_dot (j : OldZ m) (y : DataBits m) :
    zMask (.inl j) ⬝ᵥ y = (checks m).row j ⬝ᵥ (y ∘ Sum.inl) := by
  rw [dotProduct,Fintype.sum_sum_type]
  have silent (i : Fin m) : zMask (.inl j) (.inr i) = 0 := by
    rcases j with ⟨a,b⟩|⟨a,b⟩ <;> rfl
  simp only [silent,zero_mul,sum_const_zero,add_zero]
  rfl

/-- Pull one physical old-check branch across the first extraction. -/
theorem row_pull (j : OldZ m) (b : F2) (s : Rows m) :
    rowBranch j b * ideal s = ideal s * Bulk.read ((checks m).row j) b := by
  rw [rowBranch_eq,Bulk.read_eq,Bulk.read_eq,zproj,zproj]
  ext y x
  rw [diagonal_mul,mul_diagonal]
  by_cases copy : y ∘ Sum.inl = x
  · rw [bulk_dot,copy,mul_comm]
  · simp [ideal,branch_apply,copy]

theorem row_after_error (e : Word m) (j : OldZ m) (b : F2) (s : Rows m)
    {ψ : Word m → ℂ} (enc : ψ ∈ (incoming m).codeSpace) :
    let φ := ideal s *ᵥ (shift e *ᵥ ψ)
    rowBranch j b *ᵥ φ = if b = oldWord e j then φ else 0 := by
  dsimp only
  rw [Matrix.mulVec_mulVec,row_pull,← Matrix.mulVec_mulVec,Bulk.read_eq,
    Matrix.mulVec_mulVec ψ (Pauli.measProj _ _) (shift e),projector_shift,
    ← Matrix.mulVec_mulVec,← Bulk.read_eq]
  have fixed := StabCode.mem_codeSpace.mp enc _ (restrict_z j)
  change Pauli.toMatrix (Pauli.ofZ ((checks m).row j)) *ᵥ ψ = ψ at fixed
  have h := Persistent.read_eigen ((checks m).row j) 0 (b + oldWord e j) ψ (by simpa using fixed)
  change ideal s *ᵥ (shift e *ᵥ (Bulk.read _ (b + oldWord e j) *ᵥ ψ)) = _
  rw [h]
  by_cases fit : b = oldWord e j
  · simp [fit,F2.add_self]
  · simp [fit,show b + oldWord e j ≠ 0 from fun z => fit (CharTwo.add_eq_zero.mp z)]

/-- Serial product of actual row branches in the specified order. Repeated
indices are allowed. The target is re-prepared on each invocation. -/
noncomputable def scanRows (js : List (OldZ m)) (w : OldWord m) :=
  (js.map (fun j => rowBranch j (w j))).reverse.prod

theorem scanRows_error (js : List (OldZ m)) (w : OldWord m) (e : Word m) (s : Rows m)
    {ψ : Word m → ℂ} (enc : ψ ∈ (incoming m).codeSpace) :
    let φ := ideal s *ᵥ (shift e *ᵥ ψ)
    scanRows js w *ᵥ φ = if ∀ j ∈ js, w j = oldWord e j then φ else 0 := by
  dsimp only
  induction js with
  | nil => simp [scanRows]
  | cons j js ih =>
    have step : scanRows (j::js) w = scanRows js w * rowBranch j (w j) := by simp [scanRows]
    rw [step,← Matrix.mulVec_mulVec,row_after_error _ _ _ _ enc]
    simp only [List.forall_mem_cons]
    by_cases same : w j = oldWord e j
    · simp only [same,ite_true,true_and,ih]
    · simp only [false_and,ite_false,Matrix.mulVec_zero,same]

/-- Branch on the enlarged patch after the initial seam word, a list of
ideal rereads, and one actual ancilla read per inherited row on both sides. -/
noncomputable def beforeSplit (e : Word m) (s : Rows m) (rs : List (Rows m)) (w : OldWord m) :=
  scanRows univ.toList w * (rereads rs (ideal s) * shift e)

/-- All transcripts, including impossible ones. Surviving inherited reads
leave the unnormalized corrupted seam branch unchanged. -/
theorem beforeSplit_apply (e : Word m) (s : Rows m) (rs : List (Rows m)) (w : OldWord m)
    {ψ : Word m → ℂ} (enc : ψ ∈ (incoming m).codeSpace) :
    beforeSplit e s rs w *ᵥ ψ =
      if (∀ v ∈ rs, v = s) ∧ w = oldWord e then ideal s *ᵥ (shift e *ᵥ ψ) else 0 := by
  rw [beforeSplit,rereads_ideal]
  by_cases same : ∀ v ∈ rs, v = s
  · rw [ite_eq_left same,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,scanRows_error _ _ _ _ enc]
    have fit : (∀ j ∈ univ.toList, w j = oldWord e j) ↔ w = oldWord e := by simp [funext_iff]
    exact if_ctx_congr (fit.trans (and_iff_right same).symm) (fun _ => rfl) (fun _ => rfl)
  · simp [same]

end LatticeSurgery.Seam.Early
