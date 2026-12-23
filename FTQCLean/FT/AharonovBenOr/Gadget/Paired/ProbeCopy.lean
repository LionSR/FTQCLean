/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Paired.Probe
import FTQCLean.FT.AharonovBenOr.Gadget.Live.PrivateRejectionFlags

/-!
# Independent physical sources for the paired indications

Copy the two live probes into one private workspace for each output
coordinate. The copy register has two distinct physical dits per word
coordinate. Each private compiler interprets those labels as a single
paired symbol only for its Hamming test.
-/

open Matrix
open scoped Kronecker

namespace FTQCLean.AharonovBenOr.PairedReplacement

open FeedbackGate AddressedFaultSupport
open RepeatedExtraction (wordBasis repeatedSUM extraction_eval addressedExtraction)

variable {I R : Type} [Fintype I] [DecidableEq I] [DecidableEq R]
variable (p : ℕ) [Fact p.Prime]

abbrev Word (I : Type) (p : ℕ) := I → ZMod p
abbrev Probe (I : Type) (p : ℕ) := Bool × I → ZMod p

/-- Computational basis of the two physical probe registers. -/
def packProbe (u v : Word I p) : Probe I p := fun s => if s.1 then v s.2 else u s.2

noncomputable def reject (C D : Set (Word I p)) (w : Probe I p) : ZMod p := by
  classical
  exact if PairedProbe.near C D 1 (fun i => w (false, i)) (fun i => w (true, i)) then 0 else 1

omit [DecidableEq I] in
theorem reject_pack (C D : Set (Word I p)) (u v : Word I p) :
    reject p C D (packProbe p u v) = 0 ↔ PairedProbe.near C D 1 u v := by
  classical
  by_cases h : PairedProbe.near C D 1 u v <;> simp [reject, packProbe, h]

omit [DecidableEq I] in
theorem reject_pack_far (C D : Set (Word I p)) (u v : Word I p)
    (h : ¬PairedProbe.near C D 1 u v) : reject p C D (packProbe p u v) = 1 := by
  classical
  simp [reject, packProbe, h]

abbrev LaneSite (I : Type) (p : ℕ) [Fintype I] [NeZero p] :=
  PrivateRejectionFlags.CompilerSite (Bool × I) p
abbrev Lane (I : Type) (p : ℕ) [Fintype I] [NeZero p] := LaneSite I p → ZMod p
abbrev Bank (I : Type) (p : ℕ) [Fintype I] [NeZero p] := I → Lane I p

noncomputable def predicateOffset (C D : Set (Word I p))
    (raw : Option (Bool × I) → ZMod p) : Option (Bool × I) → ZMod p
  | none => reject p C D (raw ∘ some)
  | some _ => 0

/-- One private arithmetic compiler and one private target per lane. -/
noncomputable def laneSchedule (C D : Set (Word I p)) : List (FeedbackGate (LaneSite I p) p) :=
  FeedbackCircuit.tableSchedule (predicateOffset p C D)

def flags (bank : Bank I p) : Word I p :=
  fun j => bank j (PrivateRejectionFlags.flagSite p)

noncomputable def finishedLane (C D : Set (Word I p)) (w : Probe I p) : Lane I p :=
  let raw := PrivateRejectionFlags.pad p w
  FeedbackCircuit.clean (predicateOffset p C D raw) raw

theorem lane_ideal (C D : Set (Word I p)) (w : Probe I p) :
    schedulePerm (laneSchedule p C D) (PrivateRejectionFlags.cleanLane p w) =
      finishedLane p C D w := by
  simpa only [laneSchedule, PrivateRejectionFlags.cleanLane, finishedLane, zero_add] using
    FeedbackCircuit.tableSchedule_apply (predicateOffset p C D) 0 (PrivateRejectionFlags.pad p w)

noncomputable def predicateBank (C D : Set (Word I p)) : Matrix (Bank I p) (Bank I p) ℂ :=
  Matrix.piKronecker fun _ : I => eval ((laneSchedule p C D).map addressed)

theorem predicateBank_entry (C D : Set (Word I p)) (y : Bank I p) (raw : I → Probe I p) :
    predicateBank p C D y (fun j => PrivateRejectionFlags.cleanLane p (raw j)) =
      if y = (fun j => finishedLane p C D (raw j)) then 1 else 0 := by
  simp only [predicateBank, Matrix.piKronecker_apply, eval_addressed, Qudit.permMatrix_apply,
    lane_ideal]
  rw [Fintype.prod_boole]
  simp only [funext_iff]

abbrev Live (R I : Type) (p : ℕ) := (R × Word I p) × Word I p
abbrev Input (R I : Type) (p : ℕ) := Live R I p × Probe I p
abbrev Output (R I : Type) (p : ℕ) [Fintype I] [NeZero p] := Input R I p × Bank I p

local instance : DecidableEq (Probe I p) := inferInstance
local instance : DecidableEq (Word I p) := inferInstance
local instance : DecidableEq (Live R I p) := inferInstance
local instance : DecidableEq (Input R I p) := inferInstance
local instance : DecidableEq (Bank I p) := inferInstance
local instance : DecidableEq (Output R I p) := inferInstance

/-- Visit every labelled source coordinate and resident copy exactly once. -/
noncomputable def visits (I : Type) [Fintype I] : List (I × (Bool × I)) :=
  (Finset.univ : Finset (I × (Bool × I))).toList

/-- Native SUM columns after initializing each of the two copy banks at zero.
The first and fifth blocks are carried with the arbitrary live reference. -/
noncomputable def copyColumns (R : Type) [DecidableEq R] :
    Matrix (Input R I p × (I → Probe I p)) (Input R I p) ℂ :=
  fun y x => ((1 : Matrix (Live R I p) (Live R I p) ℂ) ⊗ₖ
      eval (addressedExtraction (p := p) (visits I)))
    (y.1.1, wordBasis.symm (y.1.2, y.2)) (x.1, wordBasis.symm (x.2, 0))

def copyEmbedding : Input R I p ↪ Input R I p × (I → Probe I p) :=
  ⟨fun x => (x, fun _ => x.2), fun _ _ h => congrArg Prod.fst h⟩

theorem copyColumns_eq :
    copyColumns (I := I) p R = Matrix.basisInclusion (copyEmbedding p) := by
  ext ⟨⟨r, w⟩, raw⟩ ⟨s, u⟩
  rw [copyColumns, Matrix.kronecker_apply, extraction_eval (visits I) (Finset.nodup_toList _)
    (fun v => by simp [visits]), Qudit.permMatrix_apply]
  change (1 : Matrix (Live R I p) (Live R I p) ℂ) r s * (if
    wordBasis (wordBasis.symm (w, raw)) = repeatedSUM (wordBasis (wordBasis.symm (u, 0)))
    then 1 else 0) = _
  simp only [Equiv.apply_symm_apply, repeatedSUM, ReversibleArithmetic.controlledAdd_apply,
    zero_add, Matrix.one_apply, Prod.mk.injEq]
  change (if r = s then (1 : ℂ) else 0) * (if w = u ∧ raw = (fun _ => u) then 1 else 0) =
    if ((r, w), raw) = ((s, u), fun _ => u) then 1 else 0
  by_cases h : r = s <;> simp [h]

def allocateBank : Input R I p × (I → Probe I p) ↪ Output R I p where
  toFun a := (a.1, fun j => PrivateRejectionFlags.cleanLane p (a.2 j))
  inj' := by
    intro a b h
    exact Prod.ext (congrArg (fun y : Output R I p => y.1) h) (funext fun j => funext fun i =>
      congrArg (fun y : Output R I p => y.2 j (.raw (some i))) h)

variable [Fintype R]

/-- Compose the actual copies and the separate private predicate schedules. -/
noncomputable def prepare (R : Type) [Fintype R] [DecidableEq R] (C D : Set (Word I p)) :
    Matrix (Output R I p) (Input R I p) ℂ :=
  (((1 : Matrix (Input R I p) (Input R I p) ℂ) ⊗ₖ predicateBank p C D) *
    Matrix.basisInclusion (allocateBank p)) * copyColumns p R

noncomputable def prepared (C D : Set (Word I p)) : Input R I p ↪ Output R I p :=
  ⟨fun a => (a, fun _ => finishedLane p C D a.2), fun _ _ h => congrArg Prod.fst h⟩

theorem prepare_eq (C D : Set (Word I p)) :
    prepare p R C D = Matrix.basisInclusion (prepared p C D) := by
  ext ⟨y, bank⟩ x
  rw [prepare, copyColumns_eq, Matrix.mul_basisInclusion_apply, Matrix.mul_basisInclusion_apply,
    Matrix.kronecker_apply]
  change (1 : Matrix (Input R I p) (Input R I p) ℂ) y x *
    predicateBank p C D bank (fun _ => PrivateRejectionFlags.cleanLane p x.2) = _
  rw [predicateBank_entry, Matrix.one_apply]
  change (if y = x then (1 : ℂ) else 0) *
      (if bank = (fun _ => finishedLane p C D x.2) then 1 else 0) =
    if (y, bank) = (x, fun _ => finishedLane p C D x.2) then 1 else 0
  by_cases h : y = x <;> simp [h]

omit [Fintype R] [DecidableEq R] [DecidableEq I] in
theorem prepared_flags (C D : Set (Word I p)) (x : Input R I p) :
    flags p (prepared p C D x).2 = fun _ => reject p C D x.2 := rfl

end FTQCLean.AharonovBenOr.PairedReplacement
