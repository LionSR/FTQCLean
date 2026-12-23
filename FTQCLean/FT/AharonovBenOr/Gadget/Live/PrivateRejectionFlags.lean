/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Syndrome.RepeatedExtraction

/-!
# Preparing physically private polynomial-state rejection flags

Copy the preliminary probe word into a separate resident raw register
per lane. Each lane runs its own bounded-arity predicate computation with
fresh workspace and retains its input word. The resulting flag sites can
be read or used coherently.
-/

open Matrix
open scoped Kronecker

namespace FTQCLean.AharonovBenOr.PrivateRejectionFlags

open FeedbackGate RepeatedExtraction

variable {I R : Type} [Fintype I] [DecidableEq I] [DecidableEq R]
variable (p : ℕ) [Fact p.Prime]

abbrev Word (I : Type) (p : ℕ) := I → ZMod p
abbrev Raw (I : Type) (p : ℕ) := I → Word I p
abbrev CompilerSite (I : Type) (p : ℕ) [Fintype I] [NeZero p] :=
  FeedbackCircuit.Site (Option I) (FeedbackCircuit.factorCount (Option I) p)
abbrev Lane (I : Type) (p : ℕ) [Fintype I] [NeZero p] := CompilerSite I p → ZMod p
abbrev Bank (I : Type) (p : ℕ) [Fintype I] [NeZero p] := I → Lane I p

/-- The preliminary indication is zero precisely at distance at most one.
No nearest-codeword selector or correction word is used. -/
noncomputable def reject (C : Set (Word I p)) (w : Word I p) : ZMod p := by
  classical
  exact if ∃ x ∈ C, hammingDist x w ≤ 1 then 0 else 1

theorem reject_of_near (C : Set (Word I p)) (w x : Word I p)
    (hx : x ∈ C) (h : hammingDist x w ≤ 1) : reject p C w = 0 := by
  classical
  exact ite_eq_left ⟨x, hx, h⟩

theorem reject_of_far (C : Set (Word I p)) (w : Word I p)
    (h : ∀ x ∈ C, 1 < hammingDist x w) : reject p C w = 1 := by
  classical
  exact ite_eq_right (fun ⟨x, hx, hd⟩ => (not_lt_of_ge hd) (h x hx))

def pad (w : Word I p) : Option I → ZMod p
  | none => 0
  | some i => w i

def flagSite : CompilerSite I p := .data none

def flags (z : Bank I p) : Word I p := fun j => z j (flagSite (I := I) p)

noncomputable def predicateOffset (C : Set (Word I p))
    (raw : Option I → ZMod p) : Option I → ZMod p
  | none => reject p C (raw ∘ some)
  | some _ => 0

/-- All predicate workspace is private to this one lane. The target
`.data none` is the physical rejection dit, and all other outputs are idle. -/
noncomputable def laneSchedule (C : Set (Word I p)) : List (FeedbackGate (CompilerSite I p) p) :=
  FeedbackCircuit.tableSchedule (predicateOffset p C)

def cleanLane (w : Word I p) : Lane I p := FeedbackCircuit.clean 0 (pad p w)

noncomputable def finishedLane (C : Set (Word I p)) (w : Word I p) : Lane I p :=
  FeedbackCircuit.clean (predicateOffset p C (pad p w)) (pad p w)

/-- The compiler retains the raw word and returns its local workspace
to zero. Only the rejection qudit receives the computed result. -/
theorem lane_ideal (C : Set (Word I p)) (w : Word I p) :
    schedulePerm (laneSchedule p C) (cleanLane p w) = finishedLane p C w := by
  simpa only [laneSchedule, cleanLane, finishedLane, zero_add] using
    FeedbackCircuit.tableSchedule_apply (predicateOffset p C) 0 (pad p w)

theorem finishedLane_flag (C : Set (Word I p)) (w : Word I p) :
    finishedLane p C w (flagSite p) = reject p C w := rfl

/-- Tensor product of the actual arithmetic gate schedules on disjoint
resident lanes. It performs a separate predicate computation in each lane. -/
noncomputable def predicateBank (C : Set (Word I p)) : Matrix (Bank I p) (Bank I p) ℂ :=
  Matrix.piKronecker fun _ : I => AddressedFaultSupport.eval ((laneSchedule p C).map addressed)

theorem predicateBank_entry (C : Set (Word I p)) (y : Bank I p) (raw : Raw I p) :
    predicateBank p C y (fun j => cleanLane p (raw j)) =
      if y = (fun j => finishedLane p C (raw j)) then 1 else 0 := by
  simp only [predicateBank, Matrix.piKronecker_apply, eval_addressed, Qudit.permMatrix_apply,
    lane_ideal]
  rw [Fintype.prod_boole]
  simp only [funext_iff]

/-- A concrete enumeration of physical source-to-copy SUM locations.
The use of each address once is the required part of the schedule. -/
noncomputable def visits (I : Type) [Fintype I] : List (I × I) :=
  (Finset.univ : Finset (I × I)).toList

omit [DecidableEq I] in
theorem visits_nodup : (visits I).Nodup := Finset.nodup_toList _

omit [DecidableEq I] in
theorem visits_all (v : I × I) : v ∈ visits I := by simp [visits]

abbrev Input (R I : Type) (p : ℕ) := R × Word I p
abbrev Output (R I : Type) (p : ℕ) [Fintype I] [NeZero p] := Input R I p × Bank I p

/-- The matrix columns with all fresh copies zero in the actual fanout
schedule. Its source word and reference remain live. -/
noncomputable def copyColumns (R : Type) [DecidableEq R] :
    Matrix (Input R I p × Raw I p) (Input R I p) ℂ :=
  fun y a => ((1 : Matrix R R ℂ) ⊗ₖ
      AddressedFaultSupport.eval (addressedExtraction (p := p) (visits I)))
    (y.1.1, (wordBasis (p := p)).symm (y.1.2, y.2))
    (a.1, (wordBasis (p := p)).symm (a.2, 0))

def copyEmbedding : Input R I p ↪ Input R I p × Raw I p :=
  ⟨fun a => (a, fun _ => a.2), fun _ _ h => congrArg Prod.fst h⟩

theorem copyColumns_eq : copyColumns (I := I) p R = Matrix.basisInclusion (copyEmbedding p) := by
  ext ⟨⟨r, w⟩, ys⟩ ⟨s, v⟩
  rw [copyColumns, Matrix.kronecker_apply, extraction_eval (visits I) visits_nodup visits_all,
    Qudit.permMatrix_apply]
  change (1 : Matrix R R ℂ) r s * (if wordBasis (wordBasis.symm (w, ys)) =
    repeatedSUM (wordBasis (wordBasis.symm (v, (0 : Raw I p)))) then 1 else 0) = _
  simp only [Equiv.apply_symm_apply, repeatedSUM, ReversibleArithmetic.controlledAdd_apply,
    zero_add, Matrix.one_apply, Prod.mk.injEq]
  change (if r = s then (1 : ℂ) else 0) * (if w = v ∧ ys = (fun _ => v) then 1 else 0) =
    if ((r, w), ys) = ((s, v), fun _ => v) then 1 else 0
  by_cases h : r = s <;> simp [h]

def allocateBank : Input R I p × Raw I p ↪ Output R I p where
  toFun a := (a.1, fun j => cleanLane p (a.2 j))
  inj' := by
    intro a b h
    have hfirst : a.1 = b.1 := congrArg (fun z : Output R I p => z.1) h
    have hbank := congrArg (fun z : Output R I p => z.2) h
    exact Prod.ext hfirst (funext fun j => funext fun i =>
      congrFun (congrFun hbank j) (.raw (some i)))

variable [Fintype R]

/-- The ideal coherent flag source runs the real copy schedule first,
allocates each predicate's workspace, then runs all private predicates. -/
noncomputable def prepare (R : Type) [Fintype R] [DecidableEq R] (C : Set (Word I p)) :
    Matrix (Output R I p) (Input R I p) ℂ :=
  (((1 : Matrix (Input R I p) (Input R I p) ℂ) ⊗ₖ predicateBank p C) *
    Matrix.basisInclusion (allocateBank p)) * copyColumns p R

/-- The oracle-free basis description of the physical preparation. The
raw word, each copy, and clean workspace remain in the output. -/
noncomputable def prepared (C : Set (Word I p)) : Input R I p ↪ Output R I p :=
  ⟨fun a => (a, fun _ => finishedLane p C a.2), fun _ _ h => congrArg Prod.fst h⟩

theorem prepare_eq (C : Set (Word I p)) :
    prepare p R C = Matrix.basisInclusion (prepared p C) := by
  ext ⟨y, bank⟩ x
  rw [prepare, copyColumns_eq, Matrix.mul_basisInclusion_apply, Matrix.mul_basisInclusion_apply,
    Matrix.kronecker_apply]
  change (1 : Matrix (Input R I p) (Input R I p) ℂ) y x *
      predicateBank p C bank (fun _ => cleanLane p x.2) = _
  rw [predicateBank_entry]
  rw [Matrix.one_apply]
  change (if y = x then (1 : ℂ) else 0) *
      (if bank = (fun _ => finishedLane p C x.2) then 1 else 0) =
      if (y, bank) = (x, fun _ => finishedLane p C x.2) then 1 else 0
  by_cases h : y = x <;> simp [h]

omit [Fintype R] [DecidableEq R] in
theorem prepared_flags (C : Set (Word I p)) (x : Input R I p) :
    flags p (prepared p C x).2 = fun _ => reject p C x.2 := rfl

/-- A computational flag branch, used here to describe the coherent
control sectors. The paper can leave these physical flag sites unread. -/
noncomputable def controlBranch (R : Type) [Fintype R] [DecidableEq R]
    (C : Set (Word I p)) (v : Word I p) : Matrix (Output R I p) (Input R I p) ℂ :=
  Matrix.diagonal (fun o : Output R I p => if flags p o.2 = v then (1 : ℂ) else 0) * prepare p R C

/-- Exact unnormalized amplitude in the chosen flag sector, with an
arbitrary reference. The original probe and all raw words remain live. -/
theorem controlBranch_apply (C : Set (Word I p)) (v : Word I p)
    (y : Output R I p) (x : Input R I p) :
    controlBranch p R C v y x =
      if y = prepared p C x ∧ (fun _ => reject p C x.2) = v then 1 else 0 := by
  rw [controlBranch, Matrix.diagonal_mul, prepare_eq]
  change (if flags p y.2 = v then (1 : ℂ) else 0) *
      (if y = prepared p C x then 1 else 0) = _
  by_cases h : y = prepared p C x
  · subst y
    by_cases hv : (fun _ => reject p C x.2) = v <;> simp [prepared_flags, hv]
  · simp [h]

/-- The flag filter acts diagonally on the input probe basis. -/
noncomputable def inputFlagTest (R : Type) [DecidableEq R] (C : Set (Word I p)) (v : Word I p) :
    Matrix (Input R I p) (Input R I p) ℂ :=
  Matrix.diagonal (fun a => if (fun _ => reject p C a.2) = v then 1 else 0)

theorem controlBranch_eq (C : Set (Word I p)) (v : Word I p) :
    controlBranch p R C v = Matrix.basisInclusion (prepared p C) * inputFlagTest p R C v := by
  ext y x
  rw [controlBranch_apply, inputFlagTest, Matrix.mul_diagonal]
  change _ = (if y = prepared p C x then (1 : ℂ) else 0) *
      (if (fun _ => reject p C x.2) = v then 1 else 0)
  split_ifs <;> simp_all

/-- On the ideal prepared image, the unnormalized joint branch retains
all coherences within the specified flag sector. -/
theorem controlBranch_map_on_image (C : Set (Word I p)) (v : Word I p)
    (ρ : Matrix (Input R I p) (Input R I p) ℂ) (a b : Input R I p) :
    (KrausFamily.single (controlBranch p R C v)).map ρ (prepared p C a) (prepared p C b) =
      if (fun _ => reject p C a.2) = v ∧ (fun _ => reject p C b.2) = v then ρ a b else 0 := by
  rw [KrausFamily.map_single, controlBranch_eq]
  let J := Matrix.basisInclusion (prepared (R := R) p C)
  let D := inputFlagTest p R C v
  change ((J * D) * ρ * (J * D)ᴴ) (prepared p C a) (prepared p C b) = _
  rw [show (J * D) * ρ * (J * D)ᴴ = (J * (D * ρ * Dᴴ)) * Jᴴ by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]]
  rw [mul_conjTranspose_basisInclusion_apply_self, basisInclusion_mul_apply_self]
  change (inputFlagTest p R C v * ρ * (inputFlagTest p R C v)ᴴ) a b = _
  rw [inputFlagTest, Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul,
    Pi.star_apply]
  by_cases ha : (fun _ => reject p C a.2) = v <;>
    by_cases hb : (fun _ => reject p C b.2) = v <;> simp [ha, hb]

end FTQCLean.AharonovBenOr.PrivateRejectionFlags
