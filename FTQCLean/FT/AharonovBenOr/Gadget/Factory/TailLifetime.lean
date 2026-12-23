/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.TailChronology

/-!
# The reference retained by the physical paired instrument

The paired copy, predicate, replacement and report act as a
rectangular matrix on the active registers, tensored with identity
on the incoming reference register. Its matrix equality includes the
dirty output records. A linear operator on that reference can be
moved to the output of every report branch.
-/

open Matrix
open scoped Kronecker

namespace FTQCLean.AharonovBenOr.ElementaryReplacement

open PairedReplacement (Input Live)
open FactoryProbes (lift)

variable {I R : Type} [Fintype I] [DecidableEq I] [DecidableEq R]
variable (p : ℕ) [Fact p.Prime]

local notation "W" => I → ZMod p
local instance : DecidableEq (W) := inferInstance
local instance : DecidableEq (PairedReplacement.Probe I p) := inferInstance
local instance {S : Type} [DecidableEq S] :
    DecidableEq (PairedReplacement.Live S I p) := inferInstance
local instance {S : Type} [DecidableEq S] : DecidableEq (Input S I p) := inferInstance
local instance : DecidableEq (PairedReplacement.Bank I p) := inferInstance
local instance {S : Type} [DecidableEq S] :
    DecidableEq (PairedReplacement.Output S I p) := inferInstance
local instance {S : Type} [DecidableEq S] : DecidableEq (WithWork S I p) := inferInstance

/-- Split out the reference without changing a physical probe or dit. -/
def refInput : Input R I p ≃ Input Unit I p × R where
  toFun x := (((((), x.1.1.2), x.1.2), x.2), x.1.1.1)
  invFun x := (((x.2, x.1.1.1.2), x.1.1.2), x.1.2)
  left_inv _ := rfl
  right_inv x := by rcases x with ⟨⟨⟨⟨⟨⟩, _⟩, _⟩, _⟩, _⟩; rfl

/-- The same reference is still present after the final flag readout. -/
def refOutput : WithWork R I p ≃ WithWork Unit I p × R where
  toFun
    | (((((r, a), b), w), bank), s) => (((((((), a), b), w), bank), s), r)
  invFun
    | (((((((), a), b), w), bank), s), r) => (((((r, a), b), w), bank), s)
  left_inv _ := rfl
  right_inv x := by rcases x with ⟨⟨⟨⟨⟨⟨⟨⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩; rfl

/-- Extend a reference operator at the input of the paired tail. -/
noncomputable def refInOp (E : Matrix R R ℂ) : Matrix (Input R I p) (Input R I p) ℂ :=
  ((1 : Matrix (Input Unit I p) (Input Unit I p) ℂ) ⊗ₖ E).submatrix (refInput p) (refInput p)

/-- Extend a reference operator after the reported paired instrument. -/
noncomputable def refOutOp (E : Matrix R R ℂ) : Matrix (WithWork R I p) (WithWork R I p) ℂ :=
  ((1 : Matrix (WithWork Unit I p) (WithWork Unit I p) ℂ) ⊗ₖ E).submatrix
    (refOutput p) (refOutput p)

variable [Fintype R]

local instance : Fintype (Input R I p) := inferInstance
local instance : Fintype (WithWork R I p) := inferInstance
local instance : Fintype (PairedReplacement.Bank I p) := inferInstance
local instance : Fintype (WithWork Unit I p) := inferInstance

/-- The physical instrument has the same nonreference kernel for
every reference input. In particular this is a matrix equality for
arbitrary coherent inputs rather than a statement about selected kets. -/
theorem replacementBranch_ref (C D : Set W) (f : W) :
    replacementBranch p R C D f =
      lift (replacementBranch p Unit C D f) (refInput p) (refOutput p) := by
  ext y x
  rw [lift, Matrix.submatrix_apply, Matrix.kronecker_apply]
  simp only [replacementBranch, prepareAndReplace_eq, Matrix.diagonal_mul,
    Matrix.basisInclusion, Matrix.submatrix_apply, id_eq, Function.Embedding.trans_apply,
    Matrix.one_apply]
  let q := appendScratch p (PairedReplacement.replaced p C D x)
  have hq : refOutput p q =
      (appendScratch p (PairedReplacement.replaced p C D (refInput p x).1), (refInput p x).2) := by
    rcases x with ⟨⟨⟨r, a⟩, b⟩, w⟩
    rfl
  have he : y = q ↔ (refOutput p y).1 =
      appendScratch p (PairedReplacement.replaced p C D (refInput p x).1) ∧
      (refOutput p y).2 = (refInput p x).2 := by
    rw [← (refOutput p).apply_eq_iff_eq, hq]
    exact Iff.of_eq (Prod.mk.injEq _ _ _ _)
  let A := PairedReplacement.flags p y.1.2 = f
  let B := (refOutput p y).1 =
    appendScratch p (PairedReplacement.replaced p C D (refInput p x).1)
  let F := (refOutput p y).2 = (refInput p x).2
  change (if A then (1 : ℂ) else 0) * (if y = q then 1 else 0) =
    ((if A then 1 else 0) * (if B then 1 else 0)) * (if F then 1 else 0)
  simp only [he]
  change (if A then (1 : ℂ) else 0) * (if B ∧ F then 1 else 0) =
    ((if A then 1 else 0) * (if B then 1 else 0)) * (if F then 1 else 0)
  by_cases ha : A <;> by_cases hb : B <;> by_cases hf : F <;> simp [ha, hb, hf]

/-- Push a reference operator through each fixed final report without
normalization or summing over the physical output record. -/
theorem replacementBranch_ref_transport (C D : Set W) (f : W) (E : Matrix R R ℂ) :
    replacementBranch p R C D f * refInOp p E =
      refOutOp p E * replacementBranch p R C D f := by
  rw [replacementBranch_ref]
  simp only [refInOp, refOutOp, lift, Matrix.submatrix_mul_equiv,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

omit [DecidableEq R] in
/-- The only output amplitudes mixed by a terminal reference operator
are those with the same entire nonreference record. -/
theorem refOutOp_mulVec (E : Matrix R R ℂ) (ψ : WithWork R I p → ℂ) (y : WithWork R I p) :
    (refOutOp p E *ᵥ ψ) y =
      ∑ t : R, E (refOutput p y).2 t * ψ ((refOutput p).symm ((refOutput p y).1, t)) := by
  classical
  let e := (refOutput (R := R) (I := I) p).trans (Equiv.prodComm _ _)
  have he : refOutOp p E = lift E e e := by
    ext u v
    simp only [refOutOp, lift, Matrix.submatrix_apply, Matrix.kronecker_apply, e,
      Equiv.trans_apply, Equiv.prodComm_apply, Prod.swap]
    exact mul_comm _ _
  rw [he, FactoryProbes.lift_mulVec_fiber]
  rfl

end FTQCLean.AharonovBenOr.ElementaryReplacement

namespace FTQCLean.AharonovBenOr.FinalFactoryFault

open PairedReplacement (Input Live Probe)
open RepeatedExtraction (addressedExtraction wordBasis faultColumns)
open AddressedFaultSupport (eval)
open FactoryInitialization (copyGate)

variable {I R : Type} [Fintype I] [DecidableEq I] [DecidableEq R] [Fintype R]
variable (p : ℕ) [Fact p.Prime]

local notation "W" => I → ZMod p
local notation "Raw" => I → Probe I p
local notation "CopyBasis" => RepeatedExtraction.Basis (Bool × I) I p

local instance : DecidableEq (Probe I p) := inferInstance
local instance : DecidableEq (Live R I p) := inferInstance
local instance : DecidableEq (Input R I p) := inferInstance
local instance : DecidableEq Raw := inferInstance
local instance : DecidableEq (Input R I p × Raw) := inferInstance
local instance : Fintype (Live R I p) := inferInstance
local instance : Fintype (Input R I p) := inferInstance
local instance : Fintype (PairedReplacement.Bank I p) := inferInstance
local instance : Fintype (PairedReplacement.Output R I p) := inferInstance
local instance : Fintype (Input R I p × Raw) := inferInstance

private noncomputable def sourceOnCopy (q : Bool × I) (K : Matrix (ZMod p) (ZMod p) ℂ) :
    Matrix CopyBasis CopyBasis ℂ :=
  ManyBody.placeAt (X := fun _ : RepeatedExtraction.Site (Bool × I) I => ZMod p) (none, q) K

omit [Fact p.Prime] in
private theorem sourceOnCopy_entry (q : Bool × I) (K : Matrix (ZMod p) (ZMod p) ℂ)
    (y x : Probe I p × Raw) :
    sourceOnCopy p q K (wordBasis.symm y) (wordBasis.symm x) =
      ManyBody.placeAt (X := fun _ : Bool × I => ZMod p) q K y.1 x.1 *
        (1 : Matrix Raw Raw ℂ) y.2 x.2 := by
  simp only [sourceOnCopy, ManyBody.placeAt_apply, Matrix.one_apply]
  let A := ∀ t ≠ q, y.1 t = x.1 t
  let B := y.2 = x.2
  let v := K (y.1 q) (x.1 q)
  have he : (∀ z : RepeatedExtraction.Site (Bool × I) I, z ≠ (none, q) →
      wordBasis.symm y z = wordBasis.symm x z) ↔ A ∧ B := by
    constructor
    · intro h
      refine ⟨fun t ht => h (none, t) (fun er => ht (congrArg Prod.snd er)), ?_⟩
      exact funext fun j => funext fun i => h (some j, i) (by simp)
    · rintro ⟨h, hr⟩ ⟨o, t⟩ ht
      cases o with
      | none => exact h t (fun e => ht (congrArg (none, ·) e))
      | some j => exact congrFun (congrFun hr j) t
  simp only [he]
  change (if A ∧ B then v else 0) = (if A then v else 0) * (if B then 1 else 0)
  by_cases ha : A <;> by_cases hb : B <;> simp [ha, hb]

private theorem copySource_eval (q : Bool × I) (K : Matrix (ZMod p) (ZMod p) ℂ)
    (y : Probe I p × Raw) (x : Probe I p) :
    (eval (addressedExtraction (p := p) (PairedReplacement.visits I)) * sourceOnCopy p q K)
        (wordBasis.symm y) (wordBasis.symm (x, 0)) =
      if y.2 = (fun _ => y.1) then
        ManyBody.placeAt (X := fun _ : Bool × I => ZMod p) q K y.1 x else 0 := by
  let v := PairedReplacement.visits I
  have hEval : (eval (addressedExtraction (p := p) v)).submatrix wordBasis.symm wordBasis.symm =
      (Qudit.permMatrix RepeatedExtraction.repeatedSUM :
        Matrix (Probe I p × Raw) (Probe I p × Raw) ℂ) := by
    ext a b
    simp only [Matrix.submatrix_apply]
    rw [RepeatedExtraction.extraction_eval v (Finset.nodup_toList _) (fun i => by
      simp [v, PairedReplacement.visits]), Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  change (eval (addressedExtraction (p := p) v) * sourceOnCopy p q K).submatrix
    wordBasis.symm wordBasis.symm y (x, 0) = _
  rw [← Matrix.submatrix_mul_equiv (eval (addressedExtraction (p := p) v)) (sourceOnCopy p q K)
    wordBasis.symm wordBasis.symm wordBasis.symm, hEval, Qudit.permMatrix_mul_apply,
    Matrix.submatrix_apply, sourceOnCopy_entry, Matrix.one_apply]
  change _ * (if y.2 - (fun _ => y.1) = 0 then (1 : ℂ) else 0) = _
  simp only [sub_eq_zero]
  change ManyBody.placeAt (X := fun _ : Bool × I => ZMod p) q K y.1 x *
    (if y.2 = (fun _ => y.1) then (1 : ℂ) else 0) = _
  split_ifs <;> simp

/-- A local input idle on either still-live labelled probe is charged
at a real touching final copy SUM. This identity holds for arbitrary
incoming data and references, including dirty probe amplitudes. -/
theorem copyBranch_input_source (C D : Set W) (q : Bool × I)
    (K : Matrix (ZMod p) (ZMod p) ℂ) :
    ∃ r : CopyCut (I := I) p, ∀ f : W,
      ElementaryReplacement.replacementBranch p R C D f *
        ((1 : Matrix (Live R I p) (Live R I p) ℂ) ⊗ₖ
          ManyBody.placeAt (X := fun _ : Bool × I => ZMod p) q K) =
        copyBranch p C D r f := by
  have hs : ∃ v ∈ PairedReplacement.visits I, (none, q) ∈ (copyGate p v).ports := by
    refine ⟨(q.2, q), by simp [PairedReplacement.visits], ?_⟩
    simp [copyGate, RepeatedExtraction.extractionGate, FeedbackGate.addressed, FeedbackGate.ports]
  have hE : sourceOnCopy p q K ∈ ManyBody.supportedOperators
      (fun _ : RepeatedExtraction.Site (Bool × I) I => ZMod p) {(none, q)} :=
    ManyBody.placeAt_mem_supportedOperators _ _
  obtain ⟨r, hr⟩ := AddressedIdle.relocate (copyGate p) [] (PairedReplacement.visits I) hE hs
  let c : CopyCut (I := I) p := ⟨r.before, r.gate, r.after, r.cut, r.op, r.supported⟩
  have hrun : eval (addressedExtraction (p := p) r.after) * r.op *
      eval (addressedExtraction (p := p) r.before) =
        eval (addressedExtraction (p := p) (PairedReplacement.visits I)) * sourceOnCopy p q K := by
    simpa [FactoryClockedIdle.copy_address, AddressedIdle.Replacement.run,
      AddressedFaultSupport.eval] using hr
  let P : Matrix (Input R I p) (Input R I p) ℂ :=
    (1 : Matrix (Live R I p) (Live R I p) ℂ) ⊗ₖ
    ManyBody.placeAt (X := fun _ : Bool × I => ZMod p) q K
  have hc : copyColumnsWithFault (R := R) p c = PairedReplacement.copyColumns p R * P := by
    ext ⟨x, raw⟩ y
    rw [copyColumnsWithFault, Matrix.of_apply, faultColumns, Matrix.of_apply]
    change _ * (eval (addressedExtraction (p := p) r.after) * r.op *
      eval (addressedExtraction (p := p) r.before)) (wordBasis.symm (x.2, raw))
        (wordBasis.symm (y.2, 0)) = _
    rw [hrun, copySource_eval, PairedReplacement.copyColumns_eq]
    by_cases he : raw = (fun _ => x.2)
    · subst raw
      rw [ite_eq_left rfl]
      exact (Matrix.basisInclusion_mul_apply_self (PairedReplacement.copyEmbedding p) P x y).symm
    · rw [ite_eq_right he, mul_zero, Matrix.basisInclusion_mul_apply_of_notMem]
      rintro ⟨z, hz⟩
      have hz' : (z, fun _ : I => z.2) = (x, raw) := hz
      rcases Prod.mk.injEq _ _ _ _ |>.mp hz' with ⟨rfl, hw⟩
      exact he hw.symm
  refine ⟨c, fun f => ?_⟩
  change ElementaryReplacement.replacementBranch p R C D f * P = _
  simp only [copyBranch, prepareWithCopyFault, hc, ElementaryReplacement.replacementBranch,
    ElementaryReplacement.prepareAndReplace, PairedReplacement.prepare, projectReport,
    Matrix.mul_assoc]

end FTQCLean.AharonovBenOr.FinalFactoryFault
