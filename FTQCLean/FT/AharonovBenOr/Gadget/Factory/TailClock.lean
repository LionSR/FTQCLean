/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.TailChronology
import FTQCLean.Circuit.AddressedOnsiteClock
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.FrontierClock

/-!
# The inverse Fourier layer and the paired tail

The clock of the inverse Fourier layer and the reference retained by the paired instrument.
-/

open Matrix
open scoped Kronecker

/-!
## The reference retained by the physical paired instrument

The paired copy, predicate, replacement and report act as a
rectangular matrix on the active registers, tensored with identity
on the incoming reference register. Its matrix equality includes the
dirty output records. A linear operator on that reference can be
moved to the output of every report branch.
-/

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

/-!
## The clock of the native inverse Fourier layer

Each prefix and suffix uses the actual onsite weighted inverse gates.
An idle at a different first-word site resolves to its own native
inverse gate. The complement stays live across every inverse tick,
including the probe words and the coherent preliminary bank.
-/

namespace FTQCLean.AharonovBenOr.FactoryInverseClock

open PreparedFactory
open ElementaryReplacement (coordinates)
open RecoveryFaultLocations (FourierDirection fourierLayer fourierLayer_inverse fourierReplacement)

variable {I R : Type} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]

variable (p : ℕ) [Fact p.Prime]

local notation "W" => I → ZMod p
local notation "DitOp" => Matrix (ZMod p) (ZMod p) ℂ
local notation "LiveOp" => Matrix (WithPreBank R I p) (WithPreBank R I p) ℂ
local notation "Rest" => FirstRest R I p

local instance : DecidableEq (Spectators R I p) := inferInstance
local instance : DecidableEq (PreBank I p) := inferInstance
local instance : DecidableEq Rest := inferInstance
local instance : Fintype Rest := inferInstance
local instance : Fintype (WithPreBank R I p) := inferInstance

/-- A cut after this number of gates of the declared coordinate order.
Zero denotes entry and the final index denotes exit. -/
abbrev Cut (I : Type) [Fintype I] := Fin ((coordinates I).length + 1)

/-- The exact occurrence of an inverse gate, followed by any disjoint
first-word slot. A wait on its own wire is charged separately at a
boundary cut, rather than counted as an idle during an active gate. -/
structure FirstSlot (I : Type) [Fintype I] where
  tick : Fin (coordinates I).length
  coordinate : I
  idle : coordinate ≠ (coordinates I)[tick.val]

def FirstSlot.cut (s : FirstSlot I) : Cut I :=
  ⟨s.tick.val + 1, Nat.succ_lt_succ s.tick.isLt⟩

private noncomputable def firstPart (w : I → (ZMod p)ˣ) (xs : List I) : Matrix W W ℂ :=
  AddressedOnsiteClock.run (fun j => FourierDirection.inverse.factor (w j)) xs

private theorem firstPart_split (w : I → (ZMod p)ˣ) (t : Cut I) :
    firstPart p w ((coordinates I).drop t.val) * firstPart p w ((coordinates I).take t.val) =
      fourierLayer .inverse w := by
  apply AddressedOnsiteClock.run_split
  · rw [List.take_append_drop]
    exact Finset.nodup_toList _
  · intro j
    rw [List.take_append_drop]
    simp [coordinates]

/-- The ideal serial cut is the literal existing inverse operator in
the full allocated basis. -/
theorem ideal_split (w : I → (ZMod p)ˣ) (t : Cut I) :
    firstBlockOp p (R := R) (firstPart p w ((coordinates I).drop t.val)) *
      firstBlockOp p (firstPart p w ((coordinates I).take t.val)) = undoFirst p w := by
  rw [← firstBlockOp_mul, firstPart_split, fourierLayer_inverse]
  rfl

/-- Exact physical inverse with one first-word idle replaced at a cut. -/
noncomputable def firstWait (w : I → (ZMod p)ˣ) (t : Cut I) (j : I) (K : DitOp) : LiveOp :=
  firstBlockOp p (firstPart p w ((coordinates I).drop t.val)) *
    firstBlockOp p (ManyBody.placeAt (X := fun _ : I => ZMod p) j K) *
    firstBlockOp p (firstPart p w ((coordinates I).take t.val))

/-- The resolved gate has the physical idle on the input or output
side of the onsite Fourier, according to the actual cut. -/
noncomputable def replacement (w : I → (ZMod p)ˣ) (t : Cut I) (j : I) (K : DitOp) : DitOp :=
  if j ∈ (coordinates I).take t.val then K * FourierDirection.inverse.factor (w j)
  else FourierDirection.inverse.factor (w j) * K

theorem firstWait_eq (w : I → (ZMod p)ˣ) (t : Cut I) (j : I) (K : DitOp) :
    firstWait (R := R) p w t j K = inverseWithGate p w j (replacement p w t j K) := by
  rw [firstWait, ← firstBlockOp_mul, ← firstBlockOp_mul, inverseWithGate]
  congr 1
  apply AddressedOnsiteClock.run_cut
  · rw [List.take_append_drop]
    exact Finset.nodup_toList _
  · intro k
    rw [List.take_append_drop]
    simp [coordinates]

/-- Insert an arbitrary linear operator on the still-live complement
of the first word. Single-dit held idles are instances of this map. -/
noncomputable def restOp (E : Matrix Rest Rest ℂ) : LiveOp :=
  ((1 : Matrix W W ℂ) ⊗ₖ E).submatrix (focusFirst p) (focusFirst p)

private theorem restOp_commute (A : Matrix W W ℂ) (E : Matrix Rest Rest ℂ) :
    Commute (firstBlockOp p A) (restOp p E) := by
  change firstBlockOp p A * restOp p E = restOp p E * firstBlockOp p A
  simp only [firstBlockOp, FactoryProbes.lift, restOp, Matrix.submatrix_mul_equiv,
    ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]

/-- Physical inverse cut with a fault on its complement. The operator
and all outputs remain live before any paired report is fixed. -/
noncomputable def heldWait (w : I → (ZMod p)ˣ) (t : Cut I) (E : Matrix Rest Rest ℂ) : LiveOp :=
  firstBlockOp p (firstPart p w ((coordinates I).drop t.val)) * restOp p E *
    firstBlockOp p (firstPart p w ((coordinates I).take t.val))

theorem heldWait_push (w : I → (ZMod p)ˣ) (t : Cut I) (E : Matrix Rest Rest ℂ) :
    heldWait p w t E = restOp p E * undoFirst p w := by
  rw [heldWait, (restOp_commute p _ E).eq, Matrix.mul_assoc, ideal_split]

/-- On a held wire the same fault may instead be charged at entry to
the inverse layer. This statement alone does not cross a later touch. -/
theorem heldWait_pull (w : I → (ZMod p)ˣ) (t : Cut I) (E : Matrix Rest Rest ℂ) :
    heldWait p w t E = undoFirst p w * restOp p E := by
  rw [heldWait, Matrix.mul_assoc, (restOp_commute p _ E).eq.symm, ← Matrix.mul_assoc, ideal_split]

/-- Actual inverse-stage input with the preliminary record retained. -/
noncomputable def inverseInput (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) : Matrix (WithPreBank R I p) R ℂ :=
  PrivateRejectionFlags.prepareAndControl p (Spectators R I p) (zeroLabelCode α h₀ d) 1 *
    nativeHead p R α ha h₀ e 0

theorem undoInput (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) :
    undoFirst p (polynomialFourierWeights p α ha h₀) * inverseInput (R := R) p α ha h₀ e =
      nativeBeforeTail p R α ha h₀ e 0 := rfl

/-- Exact native first-word idle branch for each paired report. -/
noncomputable def FirstSlot.branch (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (s : FirstSlot I) (K : DitOp) (f : W) :
    Matrix (TailOutput R I p) R ℂ :=
  afterTail p α h₀ d f (firstWait p (polynomialFourierWeights p α ha h₀)
    s.cut s.coordinate K * inverseInput p α ha h₀ e)

/-- Resolve into the same native inverse gate for every final report. -/
theorem FirstSlot.resolve [Nonempty I] (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (s : FirstSlot I) (K : DitOp) :
    ∃ r : LocatedFault p α ha h₀ e, ∀ f : W,
      s.branch (R := R) p α ha h₀ e K f = r.branch p f := by
  refine ⟨.lateGate (.inverseRotation s.coordinate
    (replacement p (polynomialFourierWeights p α ha h₀) s.cut s.coordinate K)), ?_⟩
  intro f
  rw [FirstSlot.branch, firstWait_eq]
  rfl

open PairedReplacement (Probe packProbe)
open ElementaryReplacement (refInput refInOp refOutOp)

local notation "TRef" => TailReference R I p
local notation "Free" => W × Probe I p

local instance : DecidableEq TRef := inferInstance
local instance : Fintype TRef := inferInstance
local instance : Fintype (PairedReplacement.Live TRef I p) := inferInstance
local instance : Fintype (TailInput R I p) := inferInstance
local instance : Fintype (TailOutput R I p) := inferInstance

-- The surviving first-word complement consists of the spare, the
-- two probes, and the portion of the reference that stays a record.
private def restLayout : Rest ≃ Free × TRef where
  toFun
    | (((((r, b), e), c), w), bank) => ((e, packProbe p b c), ((r, w), bank))
  invFun
    | ((e, raw), ((r, w), bank)) =>
      (((((r, fun i => raw (false, i)), e), fun i => raw (true, i)), w), bank)
  left_inv _ := rfl
  right_inv x := by
    rcases x with ⟨⟨e, raw⟩, ⟨r, w⟩, bank⟩
    change ((e, packProbe p (fun i => raw (false, i)) (fun i => raw (true, i))),
      ((r, w), bank)) = ((e, raw), ((r, w), bank))
    exact Prod.ext (Prod.ext rfl (funext fun ⟨b, i⟩ => by cases b <;> rfl)) rfl

/-- The terminal reference as a held operator in the inverse complement. -/
noncomputable def refOnRest (E : Matrix TRef TRef ℂ) : Matrix Rest Rest ℂ :=
  ((1 : Matrix Free Free ℂ) ⊗ₖ E).submatrix (restLayout p) (restLayout p)

omit [Fintype R] [DecidableEq I] [DecidableEq R] in
private theorem refOnRest_reindex (E : Matrix TRef TRef ℂ) :
    (restOp p (refOnRest p E)).submatrix (tailLayout p).symm (tailLayout p).symm =
      refInOp p E := by
  ext ⟨⟨⟨r, a⟩, b⟩, x⟩ ⟨⟨⟨s, c⟩, d⟩, y⟩
  simp only [restOp, refOnRest, refInOp, Matrix.submatrix_apply]
  have hx : packProbe p (fun i => x (false, i)) (fun i => x (true, i)) = x :=
    funext fun ⟨k, i⟩ => by cases k <;> rfl
  have hy : packProbe p (fun i => y (false, i)) (fun i => y (true, i)) = y :=
    funext fun ⟨k, i⟩ => by cases k <;> rfl
  change (if a = c then 1 else 0) * ((if (b, _) = (d, _) then 1 else 0) * E r s) =
    (if ((((), a), b), x) = ((((), c), d), y) then 1 else 0) * E r s
  simp only [hx, hy, Prod.mk.injEq, true_and]
  by_cases ha : a = c <;> by_cases hb : b = d <;> by_cases hxy : x = y <;> simp [ha, hb, hxy]

/-- Fourth-word and preliminary-bank sites at inverse ticks. All
these sites are past their last active gate. They are still output
wires and can carry a changed record. -/
inductive RecordWire (I : Type) [Fintype I] where
  | fourth (site : I)
  | preliminary (lane : I) (site : PrivateRejectionFlags.CompilerSite I p)

/-- A local matrix on the original physical record dit. In particular
the preliminary flag is used at its existing bank site. -/
noncomputable def RecordWire.op (s : RecordWire p I) (K : DitOp) : Matrix TRef TRef ℂ :=
  match s with
  | .fourth j =>
    ((1 : Matrix R R ℂ) ⊗ₖ ManyBody.placeAt (X := fun _ : I => ZMod p) j K) ⊗ₖ
      (1 : Matrix (PreBank I p) (PreBank I p) ℂ)
  | .preliminary j site =>
    (1 : Matrix (R × W) (R × W) ℂ) ⊗ₖ AddressedLaneClock.onLane p j
      (ManyBody.placeAt (X := fun _ : PrivateRejectionFlags.CompilerSite I p => ZMod p) site K)

/-- The exact branch with a reference-side operator inserted during
the native inverse layer. Nothing projects the preliminary report. -/
noncomputable def recordBranchColumns (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (cut : Cut I) (E : Matrix TRef TRef ℂ) :
    Matrix (WithPreBank R I p) R ℂ :=
  heldWait p (polynomialFourierWeights p α ha h₀)
    cut (refOnRest p E) * inverseInput p α ha h₀ e

noncomputable def recordBranchWithPredicate (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (cut : Cut I) (E : Matrix TRef TRef ℂ) (D : Set W) (f : W) :
    Matrix (TailOutput R I p) R ℂ :=
  elementaryTail p (zeroLabelCode α h₀ d) D f (recordBranchColumns p α ha h₀ e cut E)

noncomputable def recordBranch (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (cut : Cut I) (E : Matrix TRef TRef ℂ) (f : W) :
    Matrix (TailOutput R I p) R ℂ :=
  afterTail p α h₀ d f (heldWait p (polynomialFourierWeights p α ha h₀)
    cut (refOnRest p E) * inverseInput p α ha h₀ e)

theorem recordBranch_eq_withPredicate (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (cut : Cut I) (E : Matrix TRef TRef ℂ) (f : W) :
    recordBranch (R := R) p α ha h₀ e cut E f =
      recordBranchWithPredicate p α ha h₀ e cut E (reedSolomon α (2 * d + 1)) f := rfl

/-- A record idle is an exact terminal-record operator on each full
report branch. This applies to any fixed local replacement component
on the fourth word or preliminary bank via `RecordWire.op`. -/
theorem recordBranchWithPredicate_terminal (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I)
    (cut : Cut I) (E : Matrix TRef TRef ℂ) (D : Set W) (f : W) :
    recordBranchWithPredicate p α ha h₀ e cut E D f =
      refOutOp p E * elementaryTail p (zeroLabelCode α h₀ d) D f
        (nativeBeforeTail p R α ha h₀ e 0) := by
  rw [recordBranchWithPredicate, recordBranchColumns, heldWait_push, Matrix.mul_assoc,
    undoInput, elementaryTail,
    ← Matrix.submatrix_mul_equiv _ _ (tailLayout p).symm (tailLayout p).symm (id : R → R),
    refOnRest_reindex, ← Matrix.mul_assoc]
  change (ElementaryReplacement.replacementBranch p TRef _ _ f * refInOp p E) *
    _ = _
  rw [ElementaryReplacement.replacementBranch_ref_transport, Matrix.mul_assoc]
  rfl

theorem recordBranch_terminal (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I)
    (cut : Cut I) (E : Matrix TRef TRef ℂ) (f : W) :
    recordBranch p α ha h₀ e cut E f =
      refOutOp p E * nativeFactoryBranch p R α ha h₀ e 0 f :=
  recordBranchWithPredicate_terminal p α ha h₀ e cut E _ f

/-- Changing a terminal record can mix its amplitudes, but at every
fixed output record the selected data still has the clean zero-label
ket. The statement keeps the unnormalized branch throughout. -/
theorem recordBranch_selectedScalar (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (hm : Fintype.card I = 3 * d + 1)
    (cut : Cut I) (E : Matrix TRef TRef ℂ) (ψ : R → ℂ) (t : FactoryOutputRecord R I p) :
    ∃ c : ℂ, (fun x => (recordBranch p α ha h₀ e cut E t.report *ᵥ ψ)
      (selectedOutputRow p t.reference t.other t.probes t.bank t.scratch x)) =
        c • syndromeTarget (zeroLabelCode α h₀ d).toAddSubgroup := by
  classical
  choose c hc using fun s : TRef =>
    ideal_selectedScalar p α ha h₀ e hm ψ { t with reference := s }
  refine ⟨∑ s, E t.reference s * c s, ?_⟩
  funext x
  rw [recordBranch_terminal, ← Matrix.mulVec_mulVec, ElementaryReplacement.refOutOp_mulVec]
  change (∑ s : TRef, E t.reference s * (nativeFactoryBranch p R α ha h₀ e 0 t.report *ᵥ ψ)
    (selectedOutputRow p s t.other t.probes t.bank t.scratch x)) = _
  simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro s _
  rw [congrFun (hc s) x]
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]

-- Unlike reference-side operators, these are still active at the
-- paired copy or selection stages. Preserve the labelled probe pair.
/-- Extend an operator on the spare and paired probe words over the inverse complement. -/
noncomputable def payloadOnRest (B : Matrix W W ℂ)
    (P : Matrix (Probe I p) (Probe I p) ℂ) : Matrix Rest Rest ℂ :=
  ((B ⊗ₖ P) ⊗ₖ (1 : Matrix TRef TRef ℂ)).submatrix (restLayout p) (restLayout p)

private noncomputable def onSpare (B : Matrix W W ℂ) :
    Matrix (PairedReplacement.Live TRef I p) (PairedReplacement.Live TRef I p) ℂ :=
  FactoryProbes.lift B (FactoryTailChronology.dataLayout p true)
    (FactoryTailChronology.dataLayout p true)

omit [Fintype R] [DecidableEq I] in
private theorem payloadOnRest_reindex (B : Matrix W W ℂ)
    (P : Matrix (Probe I p) (Probe I p) ℂ) :
    (restOp (R := R) p (payloadOnRest p B P)).submatrix
      (tailLayout p).symm (tailLayout p).symm = onSpare p B ⊗ₖ P := by
  ext ⟨⟨⟨r, a⟩, b⟩, x⟩ ⟨⟨⟨s, c⟩, d⟩, y⟩
  simp only [restOp, payloadOnRest, onSpare, FactoryProbes.lift, Matrix.submatrix_apply,
    Matrix.kronecker_apply]
  have hx : packProbe p (fun i => x (false, i)) (fun i => x (true, i)) = x :=
    funext fun ⟨k, i⟩ => by cases k <;> rfl
  have hy : packProbe p (fun i => y (false, i)) (fun i => y (true, i)) = y :=
    funext fun ⟨k, i⟩ => by cases k <;> rfl
  change (if a = c then 1 else 0) *
    ((B b d * P (packProbe p (fun i => x (false, i)) (fun i => x (true, i)))
      (packProbe p (fun i => y (false, i)) (fun i => y (true, i)))) *
      (if r = s then 1 else 0)) = (B b d * (if (r, a) = (s, c) then 1 else 0)) * P x y
  simp only [hx, hy, Prod.mk.injEq]
  by_cases ha : a = c <;> by_cases hr : r = s <;> simp [ha, hr]

/-- The same physical spare dit in the inverse complement. -/
noncomputable def spareWait (j : I) (K : DitOp) : Matrix Rest Rest ℂ :=
  payloadOnRest p (ManyBody.placeAt (X := fun _ : I => ZMod p) j K) 1

/-- Exact physical spare-wire idle through the inverse layer, before
the later selection accesses that wire. -/
noncomputable def spareBranchColumns (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (cut : Cut I) (j : I) (K : DitOp) :
    Matrix (WithPreBank R I p) R ℂ :=
  heldWait p (polynomialFourierWeights p α ha h₀)
    cut (spareWait p j K) * inverseInput p α ha h₀ e

noncomputable def spareBranchWithPredicate (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (cut : Cut I) (j : I) (K : DitOp) (D : Set W) (f : W) :
    Matrix (TailOutput R I p) R ℂ :=
  elementaryTail p (zeroLabelCode α h₀ d) D f (spareBranchColumns p α ha h₀ e cut j K)

noncomputable def spareBranch (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (cut : Cut I) (j : I) (K : DitOp) (f : W) :
    Matrix (TailOutput R I p) R ℂ :=
  afterTail p α h₀ d f (heldWait p (polynomialFourierWeights p α ha h₀)
    cut (spareWait p j K) * inverseInput p α ha h₀ e)

theorem spareBranch_eq_withPredicate (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (cut : Cut I) (j : I) (K : DitOp) (f : W) :
    spareBranch (R := R) p α ha h₀ e cut j K f =
      spareBranchWithPredicate p α ha h₀ e cut j K (reedSolomon α (2 * d + 1)) f := rfl

/-- The spare cannot be treated as a terminal record: the actual
elementary selection schedule touches it. Resolve the inverse wait
into that native schedule after crossing the ideal paired compiler. -/
theorem spareBranchWithPredicate_resolve [Nonempty I] (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (cut : Cut I) (j : I) (K : DitOp) (D : Set W) :
    ∃ r : FinalFactoryFault.SwapCut (I := I) p,
      ∀ f : W, spareBranchWithPredicate (R := R) p α ha h₀ e cut j K D f =
        FinalFactoryFault.branch p (zeroLabelCode α h₀ d) D (.swap r) f *
          (nativeBeforeTail p R α ha h₀ e 0).submatrix (tailLayout p).symm id := by
  let C : Set W := zeroLabelCode α h₀ d
  let c : FactoryTailChronology.HoldCut (I := I) := .scratch
  obtain ⟨r, hr⟩ := FactoryTailChronology.waitingBranch_resolve
    (R := TRef) p C D c true j K
  refine ⟨r, ?_⟩
  intro f
  rw [spareBranchWithPredicate, spareBranchColumns, heldWait_push, Matrix.mul_assoc,
    undoInput, elementaryTail, spareWait,
    ← Matrix.submatrix_mul_equiv _ _ (tailLayout p).symm (tailLayout p).symm
      (id : R → R), payloadOnRest_reindex, ← Matrix.mul_assoc]
  change (ElementaryReplacement.replacementBranch p TRef C D f *
    (FactoryTailChronology.dataWaitOp p true j K ⊗ₖ (1 : Matrix (Probe I p) (Probe I p) ℂ))) *
    _ = _
  rw [← FactoryTailChronology.waitingBranch_at_input p C D c, hr]

theorem spareBranch_resolve [Nonempty I] (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (cut : Cut I) (j : I) (K : DitOp) :
    ∃ r : LocatedFault p α ha h₀ e,
      ∀ f : W, spareBranch (R := R) p α ha h₀ e cut j K f = r.branch p f := by
  obtain ⟨r, h⟩ := spareBranchWithPredicate_resolve (R := R) p α ha h₀ e cut j K
    (reedSolomon α (2 * d + 1))
  exact ⟨.finalTail (.swap r), h⟩

/-- The same labelled physical probe source in the inverse complement. -/
noncomputable def probeWait (q : Bool × I) (K : DitOp) : Matrix Rest Rest ℂ :=
  payloadOnRest p 1 (ManyBody.placeAt (X := fun _ : Bool × I => ZMod p) q K)

omit [DecidableEq I] [Fintype R] in
private theorem onSpare_one :
    onSpare (R := R) (I := I) p 1 = 1 := by
  rw [onSpare, FactoryProbes.lift, Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]

/-- A second- or third-word idle during the inverse stage. The Boolean
label is the physical source label used in the paired copy schedule. -/
noncomputable def probeBranchColumns (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (cut : Cut I) (q : Bool × I) (K : DitOp) :
    Matrix (WithPreBank R I p) R ℂ :=
  heldWait p (polynomialFourierWeights p α ha h₀)
    cut (probeWait p q K) * inverseInput p α ha h₀ e

noncomputable def probeBranchWithPredicate (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (cut : Cut I) (q : Bool × I) (K : DitOp) (D : Set W) (f : W) :
    Matrix (TailOutput R I p) R ℂ :=
  elementaryTail p (zeroLabelCode α h₀ d) D f (probeBranchColumns p α ha h₀ e cut q K)

noncomputable def probeBranch (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (cut : Cut I) (q : Bool × I) (K : DitOp) (f : W) :
    Matrix (TailOutput R I p) R ℂ :=
  afterTail p α h₀ d f (heldWait p (polynomialFourierWeights p α ha h₀)
    cut (probeWait p q K) * inverseInput p α ha h₀ e)

theorem probeBranch_eq_withPredicate (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (cut : Cut I) (q : Bool × I) (K : DitOp) (f : W) :
    probeBranch (R := R) p α ha h₀ e cut q K f =
      probeBranchWithPredicate p α ha h₀ e cut q K (reedSolomon α (2 * d + 1)) f := rfl

/-- Both probe source wires still feed the paired predicate. Charge
the fault at a real downstream copy SUM with the proper source
coordinate and with both dirty output words retained. -/
theorem probeBranchWithPredicate_resolve [Nonempty I] (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I)
    (cut : Cut I) (q : Bool × I) (K : DitOp) (D : Set W) :
    ∃ r : FinalFactoryFault.CopyCut (I := I) p,
      ∀ f : W, probeBranchWithPredicate (R := R) p α ha h₀ e cut q K D f =
        FinalFactoryFault.copyBranch p (zeroLabelCode α h₀ d) D r f *
          (nativeBeforeTail p R α ha h₀ e 0).submatrix (tailLayout p).symm id := by
  let C : Set W := zeroLabelCode α h₀ d
  obtain ⟨r, hr⟩ := FinalFactoryFault.copyBranch_input_source (R := TRef) p C D q K
  refine ⟨r, ?_⟩
  intro f
  rw [probeBranchWithPredicate, probeBranchColumns, heldWait_push, Matrix.mul_assoc,
    undoInput, elementaryTail, probeWait,
    ← Matrix.submatrix_mul_equiv _ _ (tailLayout p).symm (tailLayout p).symm
      (id : R → R), payloadOnRest_reindex, onSpare_one, ← Matrix.mul_assoc]
  rw [hr]

theorem probeBranch_resolve [Nonempty I] (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I)
    (cut : Cut I) (q : Bool × I) (K : DitOp) :
    ∃ r : LocatedFault p α ha h₀ e,
      ∀ f : W, probeBranch (R := R) p α ha h₀ e cut q K f = r.branch p f := by
  obtain ⟨r, h⟩ := probeBranchWithPredicate_resolve (R := R) p α ha h₀ e cut q K
    (reedSolomon α (2 * d + 1))
  exact ⟨.finalCopy r, h⟩

/-- All declared idle wires of the allocated inverse stage. The
first word admits waits outside the active gate's site. The other
registers already exist at every cut of this stage. -/
inductive Idle (I : Type) [Fintype I] where
  | first (slot : FirstSlot I)
  | probe (cut : Cut I) (wire : Bool × I)
  | spare (cut : Cut I) (wire : I)
  | record (cut : Cut I) (wire : RecordWire p I)

/-- Fixed paired-report branch for a single declared local idle. -/
noncomputable def Idle.branch (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (idle : Idle p I) (K : DitOp) (f : W) :
    Matrix (TailOutput R I p) R ℂ :=
  match idle with
  | .first s => s.branch p α ha h₀ e K f
  | .probe t q => probeBranch p α ha h₀ e t q K f
  | .spare t j => spareBranch p α ha h₀ e t j K f
  | .record t s => recordBranch p α ha h₀ e t (s.op p K) f

/-- A single real gate or an output record site accounts for the
idle in all report branches. The terminal alternative only covers
wires whose remaining physical operations act on other registers. -/
theorem Idle.resolve [Nonempty I] (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (idle : Idle p I) (K : DitOp) :
    ∃ r : LocatedFault p α ha h₀ e ⊕ RecordWire p I, ∀ f : W,
      idle.branch (R := R) p α ha h₀ e K f =
        match r with
        | .inl g => g.branch p f
        | .inr s => refOutOp p (s.op p K) * nativeFactoryBranch p R α ha h₀ e 0 f := by
  cases idle with
  | first s =>
    obtain ⟨r, h⟩ := s.resolve (R := R) p α ha h₀ e K
    exact ⟨.inl r, h⟩
  | probe t q =>
    obtain ⟨r, h⟩ := probeBranch_resolve (R := R) p α ha h₀ e t q K
    exact ⟨.inl r, h⟩
  | spare t j =>
    obtain ⟨r, h⟩ := spareBranch_resolve (R := R) p α ha h₀ e t j K
    exact ⟨.inl r, h⟩
  | record t s => exact ⟨.inr s, recordBranch_terminal p α ha h₀ e t (s.op p K)⟩

end FTQCLean.AharonovBenOr.FactoryInverseClock
