/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Cat.DataCoupling

/-!
# One late fault in the native cat parity instrument

The fresh candidate is Fourier transformed and coupled by the native
data-controlled SUM layer. A fault on the outputs of one SUM may shift
its data and target dits simultaneously. The computational report is
read after this insertion, while the outgoing data enters the next round.
-/

open Matrix ManyBody QuantumCircuit
open FTQCLean.ReversibleArithmetic
open scoped Kronecker

namespace FTQCLean.AharonovBenOr.Cat.Transcript

variable {I R : Type} [Fintype I] [DecidableEq I] [DecidableEq R]
variable (p : ℕ) [Fact p.Prime]

/-- Two shifts after the SUM layer. A charged location is represented below
by a shift supported at one common coordinate on both output registers. -/
structure Late (I : Type) (p : ℕ) where
  data : Word I p
  target : Word I p

/-- No insertion at any coordinate. -/
def Late.ideal : Late I p := ⟨0, 0⟩

omit [Fintype I] in
/-- One two-output Pauli shift at an actual coordinate SUM. -/
def Late.coordinate (i : Site I) (e b : ZMod p) : Late I p :=
  ⟨Pi.single i e, Pi.single i b⟩

/-- Fixed raw target record, paired with that round's late shift. -/
structure Round (I : Type) (p : ℕ) where
  late : Late I p
  raw : Word I p

def pairShift (d : Word I p) : Equiv.Perm (R × Word I p) :=
  (Equiv.refl R).prodCongr (Equiv.addRight d)

omit [Fintype I] [DecidableEq I] [DecidableEq R] in
@[simp] theorem pairShift_apply (d : Word I p) (a : R × Word I p) :
    pairShift p d a = (a.1, a.2 + d) := rfl

/-- Onsite Pauli dit shifts after the physical SUM layer. Pairwise disjoint
coordinate gates allow the fault just after a specified gate to be delayed
to the end of this layer. -/
noncomputable def shiftLayer (f : Late I p) :
    UnitaryCircuit (syndromeGeometry (Site I)) (fun _ => ZMod p) :=
  UnitaryCircuit.onsite
    (fun s => Qudit.permMatrix (Equiv.addRight (if s.2 then f.target s.1 else f.data s.1)))
    fun _ => Qudit.permMatrix_mem_unitaryGroup _

theorem shiftLayer_op (f : Late I p) (y x : Site I × Bool → ZMod p) :
    (shiftLayer p f).op y x = if ∀ s, y s = x s +
      (if s.2 then f.target s.1 else f.data s.1) then 1 else 0 := by
  rw [shiftLayer, UnitaryCircuit.op_onsite, piKronecker_apply]
  simp only [Qudit.permMatrix_apply, Equiv.coe_addRight]
  exact Fintype.prod_boole

omit [Fintype I] in
/-- Only the two outputs of the selected coordinate can have nonidentity
local actions for a location fault. -/
theorem coordinate_shift_zero_off (i : Site I) (e b : ZMod p) {j : Site I} (h : j ≠ i) :
    (Late.coordinate p i e b).data j = 0 ∧ (Late.coordinate p i e b).target j = 0 := by
  simp [Late.coordinate, Pi.single_eq_of_ne h]

/-- Shift operator of the actual onsite layer regrouped into the
reference, data and target basis used by the native SUM. -/
noncomputable def shiftWithReference (R : Type) [DecidableEq R] (f : Late I p) :
    Matrix ((R × Word I p) × Word I p) ((R × Word I p) × Word I p) ℂ :=
  let reindex (a : (R × Word I p) × Word I p) :=
    (a.1.1, (syndromeWordBasis p).symm (a.1.2, a.2))
  ((1 : Matrix R R ℂ) ⊗ₖ (shiftLayer p f).op).submatrix reindex reindex

theorem shiftWithReference_eq (R : Type) [DecidableEq R] (f : Late I p) :
    shiftWithReference p R f =
      forwardMatrix ((pairShift (R := R) p f.data).prodCongr (Equiv.addRight f.target)) := by
  ext ⟨⟨r, y⟩, v⟩ ⟨⟨s, x⟩, u⟩
  rw [shiftWithReference, Matrix.submatrix_apply, Matrix.kronecker_apply, shiftLayer_op]
  have he : (∀ a : Site I × Bool, ((syndromeWordBasis p).symm (y, v)) a =
      ((syndromeWordBasis p).symm (x, u)) a +
        if a.2 then f.target a.1 else f.data a.1) ↔ y = x + f.data ∧ v = u + f.target := by
    constructor
    · intro h
      exact ⟨funext fun i => h (i, false), funext fun i => h (i, true)⟩
    · rintro ⟨rfl, rfl⟩ ⟨i, d⟩
      cases d <;> rfl
  simp only [he, forwardMatrix, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
    Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq, Equiv.symm_apply_eq,
    pairShift, Equiv.prodCongr_apply, Equiv.coe_addRight, Matrix.one_apply]
  by_cases h : r = s <;> simp [h]

section Branch

variable [Fintype R]

/-- One actual unnormalized raw-record branch. The candidate is freshly
prepared in the parity ancilla, before the SUM and output fault. -/
noncomputable def nativeLateBranch (R : Type) [Fintype R] [DecidableEq R] (h : Round I p) :
    Matrix (R × Word I p) (R × Word I p) ℂ :=
  let V : Matrix ((R × Word I p) × Word I p) (R × Word I p) ℂ :=
    syndromeSumWithReference p R *
      (KrausFamily.attach (R × Word I p)
        (fun _ : Unit => (parityFourier p).op *ᵥ catKet p)).op ()
  (KrausFamily.traceRight (R × Word I p) (Word I p)).op h.raw *
    (shiftWithReference p R h.late * V)

/-- Readout sees the target output shift in this round. The data output
shift occurs after the measurement coupling and changes the input to later
rounds. Both effects are retained in this fixed physical branch. -/
theorem nativeLateBranch_eq (h : Round I p) :
    nativeLateBranch p R h = forwardMatrix (pairShift p h.late.data) *
      syndromeBranch Prod.snd (parityCode p) (h.raw - h.late.target) := by
  unfold nativeLateBranch
  dsimp only
  rw [shiftWithReference_eq, fourier_catKet, ← coherentSyndromeOp_eq_circuit]
  exact syndromeBranch_after_output_shift _ _ _ _ _

theorem forward_entry {A : Type} [DecidableEq A] (E : Equiv.Perm A) (y x : A) :
    forwardMatrix E y x = if y = E x then 1 else 0 := by
  simp [forwardMatrix, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.symm_apply_eq]

/-- Exact entries of the branch, including the unchanged reference and the
old (pre-fault) syndrome test. -/
theorem nativeLateBranch_apply (h : Round I p) (a b : R × Word I p) :
    nativeLateBranch p R h a b =
      if a = (b.1, b.2 + h.late.data) ∧
          parity p (h.raw - h.late.target) = parity p b.2 then
        syndromeAmplitude (parityCode (I := I) p) else 0 := by
  rw [nativeLateBranch_eq, Matrix.mul_apply]
  simp only [syndromeBranch_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, forward_entry]
  have hp : h.raw - h.late.target - b.2 ∈ parityCode p ↔
      parity p (h.raw - h.late.target) = parity p b.2 := by
    simp only [mem_parityCode, map_sub, sub_eq_zero]
  simp only [pairShift_apply, syndromeTarget, hp]
  split_ifs <;> simp_all

end Branch

end FTQCLean.AharonovBenOr.Cat.Transcript
