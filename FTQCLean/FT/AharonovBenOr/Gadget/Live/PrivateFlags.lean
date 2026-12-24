/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Syndrome.RepeatedExtraction
import FTQCLean.FT.AharonovBenOr.Gadget.Recovery.FlaggedCoupling
import QICLean.Algebra.PartialTrace

/-!
# Private rejection flags

Preparation and use of physically separate copies of a rejection flag, their faults, and the phases
they transfer.
-/

/-!
## Preparing physically private polynomial-state rejection flags

Copy the preliminary probe word into a separate resident raw register
per lane. Each lane runs its own bounded-arity predicate computation with
fresh workspace and retains its input word. The resulting flag sites can
be read or used coherently.
-/

section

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

end

/-!
## Using the physical private flag sites

Reindex the coherent prepared bank so its actual output qudits are the
controls of the transversal phase-check coupling. The probe and compiler
workspace remain live. The data and target here are already in the
rotated basis.
-/

section

open Matrix QuantumCircuit
open FTQCLean.ReversibleArithmetic

namespace FTQCLean.AharonovBenOr.PrivateRejectionFlags

variable {I R : Type} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]

variable (p : ℕ) [Fact p.Prime]

abbrev SpareBank (I : Type) (p : ℕ) [Fintype I] [Fact p.Prime] :=
  I → {s : CompilerSite I p // s ≠ flagSite p} → ZMod p

/-- Separate the designated flag site in every lane without copying
or measuring it. -/
def splitFlags : Bank I p ≃ SpareBank I p × Word I p where
  toFun z := (fun j s => z j s.val, flags p z)
  invFun a j s := if h : s = flagSite p then a.2 j else a.1 j ⟨s, h⟩
  left_inv z := by
    funext j s
    by_cases h : s = flagSite p
    · subst s
      simp [flags]
    · simp [h]
  right_inv a := by
    apply Prod.ext
    · funext j s
      exact dite_eq_right s.property
    · funext j
      simp [flags]

abbrev LiveData (R I : Type) (p : ℕ) := (R × Word I p) × Word I p

abbrev ControlInput (R I : Type) (p : ℕ) := Input (LiveData R I p) I p

abbrev ControlOutput (R I : Type) (p : ℕ) [Fintype I] [NeZero p] :=
  Output (LiveData R I p) I p

abbrev Spectator (R I : Type) (p : ℕ) [Fintype I] [Fact p.Prime] :=
  (R × Word I p) × SpareBank I p

-- Keep typeclass search for the nested joint matrix bases at the word
-- and workspace boundaries.
local instance : DecidableEq (Word I p) := inferInstance

local instance : DecidableEq (Bank I p) := inferInstance
local instance : DecidableEq (SpareBank I p) := inferInstance
local instance : DecidableEq (LiveData R I p) := inferInstance
local instance : DecidableEq (ControlInput R I p) := inferInstance
local instance : DecidableEq (ControlOutput R I p) := inferInstance
local instance : DecidableEq (Spectator R I p) := inferInstance

/-- Only reindex physical ports: the flag word supplied to #94 is the
word on the independent predicate output sites. -/
def controlBasis : ControlOutput R I p ≃
    FlaggedCoupling.Joint (Spectator R I p) I p × Word I p where
  toFun
    | ((((r, x), y), w), bank) =>
      (((((r, w), (splitFlags p bank).1), (splitFlags p bank).2), x), y)
  invFun
    | (((((r, w), spare), f), x), y) => ((((r, x), y), w), (splitFlags p).symm (spare, f))
  left_inv z := by
    rcases z with ⟨⟨⟨⟨r, x⟩, y⟩, w⟩, bank⟩
    change ((((r, x), y), w), (splitFlags p).symm (splitFlags p bank)) = _
    rw [Equiv.symm_apply_apply]
  right_inv z := by
    rcases z with ⟨⟨⟨⟨⟨r, w⟩, spare⟩, f⟩, x⟩, y⟩
    dsimp only
    rw [Equiv.apply_symm_apply]

def controlPerm (g : Word I p) : Equiv.Perm (ControlOutput R I p) :=
  (controlBasis p).trans
    ((controlledAdd (FlaggedCoupling.jointOffset p g)).trans (controlBasis p).symm)

/-- Native conditional layer evaluated on the prepared layout. -/
noncomputable def nativeControl (R : Type) [DecidableEq R] (g : Word I p) :
    Matrix (ControlOutput R I p) (ControlOutput R I p) ℂ :=
  (FlaggedCoupling.withReference p (Spectator R I p) g).submatrix (controlBasis p) (controlBasis p)

omit [Fintype R] in
theorem nativeControl_eq (g : Word I p) :
    nativeControl p R g = Qudit.permMatrix (controlPerm p g) := by
  ext y x
  rw [nativeControl, FlaggedCoupling.withReference_eq, Matrix.submatrix_apply,
    Qudit.permMatrix_apply]
  simp only [forwardMatrix, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
    Option.mem_def, Option.some.injEq, Equiv.symm_apply_eq, controlPerm, Equiv.trans_apply]
  exact ite_congr (propext ((controlBasis p).eq_symm_apply.symm)) (fun _ => rfl) (fun _ => rfl)

noncomputable def controlledPrepared (C : Set (Word I p)) (g : Word I p) :
    ControlInput R I p ↪ ControlOutput R I p :=
  (prepared p C).trans (controlPerm p g).toEmbedding

/-- Compose the actual flag preparation with the actual native coupling. -/
noncomputable def prepareAndControl (R : Type) [Fintype R] [DecidableEq R]
    (C : Set (Word I p)) (g : Word I p) : Matrix (ControlOutput R I p) (ControlInput R I p) ℂ :=
  nativeControl p R g * prepare p (LiveData R I p) C

theorem prepareAndControl_eq (C : Set (Word I p)) (g : Word I p) :
    prepareAndControl p R C g = Matrix.basisInclusion (controlledPrepared p C g) := by
  ext y x
  rw [prepareAndControl, nativeControl_eq, prepare_eq, Matrix.mul_basisInclusion_apply,
    Qudit.permMatrix_apply]
  rfl

omit [Fintype R] [DecidableEq R] in
/-- The actual target addition is enabled at a coordinate by that
lane's own physical rejection result. -/
theorem controlledPrepared_target (C : Set (Word I p)) (g : Word I p)
    (r : R) (x y w : Word I p) :
    (controlledPrepared p C g ((((r, x), y), w) : ControlInput R I p)).1.1.2 =
      y + FlaggedCoupling.offset p g (fun _ => reject p C w) x := by
  rfl

/-- The coherent control has unit amplitudes on its output image and
preserves arbitrary input coherences including a live reference. -/
theorem prepareAndControl_map_on_image (C : Set (Word I p)) (g : Word I p)
    (ρ : Matrix (ControlInput R I p) (ControlInput R I p) ℂ) (a b : ControlInput R I p) :
    (KrausFamily.single (prepareAndControl p R C g)).map ρ
        (controlledPrepared p C g a) (controlledPrepared p C g b) = ρ a b := by
  rw [KrausFamily.map_single, prepareAndControl_eq,
    Matrix.mul_conjTranspose_basisInclusion_apply_self, Matrix.basisInclusion_mul_apply_self]

end FTQCLean.AharonovBenOr.PrivateRejectionFlags

end

/-!
## Copy faults before a private rejection decision

Copying a raw source may carry a dit error into many resident words, but
only at one word coordinate. A threshold-one test on every private word
therefore still accepts a clean input. Copying the result of one shared
predicate has a different failure mode.
-/

section

open FTQCLean.AharonovBenOr.FeedbackGate
open FTQCLean.AharonovBenOr.RepeatedExtraction

namespace FTQCLean.AharonovBenOr.PrivateRejectionFlags

variable {I : Type} [Fintype I] [DecidableEq I] (p : ℕ) [Fact p.Prime]

/-- The live source and blank resident copy words. -/
def blankCopies (w : Word I p) : Basis I I p := wordBasis.symm (w, 0)

/-- The actual private words after one copy gate has simultaneous
after-location source and target dit shifts. -/
def faultCopies (before after : List (I × I)) (j i : I) (a b : ZMod p) (w : Word I p) :
    Raw I p :=
  fun k s =>
    schedulePerm (shiftAtCut (before ++ [(j, i)]) after j i a b) (blankCopies p w) (some k, s)

omit [Fintype I] in
/-- One fault can change many words, with the same affected coordinate
in all of them. The suffix order determines each actual shift. -/
theorem faultCopies_eq (before after : List (I × I)) (j i : I) (a b : ZMod p) (w : Word I p)
    (hn : (before ++ (j, i) :: after).Nodup)
    (ha : ∀ z, z ∈ before ++ (j, i) :: after) (k : I) :
    faultCopies p before after j i a b w k =
      w + Pi.single i (reportShift after j i a b k) := by
  funext s
  have h := shiftAtCut_raw (before ++ [(j, i)]) after j i a b
    (by simpa only [List.append_assoc, List.singleton_append] using hn)
    (by simpa only [List.append_assoc, List.singleton_append] using ha)
    (blankCopies p w) k s
  simpa only [faultCopies, blankCopies, wordBasis, Equiv.coe_fn_symm_mk,
    Pi.zero_apply, zero_add, Pi.add_apply] using h

/-- With an input in the tested code and one dit-shift fault at the physical
broadcast location, every private predicate still writes the accept flag.
The clean workspace assumption belongs to the later predicate circuits. -/
theorem copy_fault_accepts (C : Set (Word I p)) (w : Word I p) (hw : w ∈ C)
    (before after : List (I × I)) (j i : I) (a b : ZMod p)
    (hn : (before ++ (j, i) :: after).Nodup)
    (ha : ∀ z, z ∈ before ++ (j, i) :: after) :
    flags p (fun k => schedulePerm (laneSchedule p C)
      (cleanLane p (faultCopies p before after j i a b w k))) = 0 := by
  funext k
  change (schedulePerm (laneSchedule p C)
    (cleanLane p (faultCopies p before after j i a b w k))) (flagSite p) = 0
  rw [lane_ideal, finishedLane_flag, faultCopies_eq p before after j i a b w hn ha]
  apply reject_of_near p C _ w hw
  have h := ClassicalCode.hammingDist_le_card_of_forall_notMem (S := ({i} : Finset I))
    (x := w) (y := w + Pi.single i (reportShift after j i a b k)) (by
      intro s hs
      simp [Pi.single_eq_of_ne (by simpa using hs : s ≠ i)])
  simpa only [Finset.card_singleton] using h

/-- At the published preliminary check, a fault-free data-to-probe SUM
adds the third and fourth block words. Whenever both words are in C₂,
one subsequent broadcast fault still leaves every private flag at zero. -/
theorem polynomial_copy_fault_accepts (α : I → ZMod p) (hα : ∀ i, α i ≠ 0) (d : ℕ)
    (u v : Word I p) (hu : u ∈ zeroLabelCode α hα d) (hv : v ∈ zeroLabelCode α hα d)
    (before after : List (I × I)) (j i : I) (a b : ZMod p)
    (hn : (before ++ (j, i) :: after).Nodup)
    (ha : ∀ z, z ∈ before ++ (j, i) :: after) :
    let C : Set (Word I p) := zeroLabelCode α hα d
    flags p (fun k => schedulePerm (laneSchedule p C)
      (cleanLane p (faultCopies p before after j i a b (u + v) k))) = 0 :=
  copy_fault_accepts p _ _ (Submodule.add_mem _ hu hv) before after j i a b hn ha

/-- A hypothetical shared predicate output, then one fault on the
shared output dit before broadcasting it to the intended controls. -/
noncomputable def sharedFlagCopies (I : Type) [Fintype I] [DecidableEq I] (b e : ZMod p) :
    Word I p :=
  let order := (Finset.univ : Finset (I × Unit)).toList
  let input : Basis Unit I p := wordBasis.symm ((fun _ => b), 0)
  fun j => schedulePerm
    ((.shift (none, ()) e : FeedbackGate (RepeatedExtraction.Site Unit I) p) ::
      extractionSchedule order) input (some j, ())

/-- The outcome of the shared fault is copied to every final flag.
In particular a single shift by `-1` turns a joint rejection into an
all-lane acceptance. -/
theorem sharedFlagCopies_eq (b e : ZMod p) :
    sharedFlagCopies p I b e = fun _ => b + e := by
  funext j
  let order := (Finset.univ : Finset (I × Unit)).toList
  let input : Basis Unit I p := wordBasis.symm ((fun _ => b), 0)
  change schedulePerm ((.shift (none, ()) e : FeedbackGate (RepeatedExtraction.Site Unit I) p) ::
     extractionSchedule order) input (some j, ()) = b + e
  rw [schedulePerm_cons, extraction_raw, List.count_eq_one_of_mem (Finset.nodup_toList _) (by
    simp), Nat.cast_one, one_mul]
  simp [perm_apply, target, offset, input, wordBasis]

end FTQCLean.AharonovBenOr.PrivateRejectionFlags

end

/-!
## Phases and arbitrary replacement faults in private-probe copying

A clock already on a SUM target has a source component under forward
transport. A clock inserted after that SUM retains its physical support
through the rest of the copy schedule. On blank-copy inputs, the source
and copy carry the same basis label, so both output phases appear in
the coherent input phase of the private flag preparation.
-/

section

open Matrix
open scoped Matrix Kronecker

namespace FTQCLean.AharonovBenOr.RepeatedExtraction

open FeedbackGate AddressedFaultSupport

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

variable (p : ℕ) [Fact p.Prime]

/-- Clocks on the two ports, expressed in the addressed schedule's basis. -/
noncomputable def copyClock (j : J) (i : I) (a b : ZMod p) :
    Matrix (Basis I J p) (Basis I J p) ℂ :=
  Matrix.diagonal fun x => QuditPauli.phaseChar p (a * x (none, i) + b * x (some j, i))

private theorem perm_mul_diagonal {α : Type*} [Fintype α] [DecidableEq α]
    (e : Equiv.Perm α) (f g : α → ℂ) (h : ∀ x, f x = g (e x)) :
    Qudit.permMatrix e * Matrix.diagonal f = Matrix.diagonal g * Qudit.permMatrix e := by
  ext y x
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Qudit.permMatrix_apply]
  by_cases hxy : y = e x
  · subst y
    simp [h x]
  · simp [hxy]

/-- Forward through the actual SUM, a preexisting target clock contributes
its negative exponent at the source. This identity holds on arbitrary
target and reference states, including coherent superpositions. -/
theorem copyClock_before_sum (j : J) (i : I) (a b : ZMod p) :
    eval (addressedExtraction (p := p) [(j, i)]) * copyClock p j i a b =
      copyClock p j i (a - b) b * eval (addressedExtraction [(j, i)]) := by
  rw [addressedExtraction, eval_addressed]
  apply perm_mul_diagonal
  intro x
  rw [extraction_data, extraction_raw]
  simp only [List.count_cons_self, List.count_nil, Nat.zero_add, Nat.cast_one, one_mul]
  congr 1
  ring

/-- A clock inserted after its copy-SUM passes to the physical output
with the same two ports and exponents, since the target is never reused
and the suffix never changes the source coordinate. -/
theorem copyClock_through_suffix (after : List (J × I)) (j : J) (i : I)
    (a b : ZMod p) (h : (j, i) ∉ after) :
    eval (addressedExtraction (p := p) after) * copyClock p j i a b =
      copyClock p j i a b * eval (addressedExtraction after) := by
  rw [addressedExtraction, eval_addressed]
  apply perm_mul_diagonal
  intro x
  rw [extraction_data, extraction_raw, List.count_eq_zero_of_not_mem h]
  simp

/-- Exact circuit with a clock on each output of the nominated copy-SUM. -/
noncomputable def evalCopyClock (before after : List (J × I)) (j : J) (i : I)
    (a b : ZMod p) : Matrix (Basis I J p) (Basis I J p) ℂ :=
  eval (addressedExtraction after) * copyClock p j i a b *
    eval (addressedExtraction (before ++ [(j, i)]))

theorem evalCopyClock_eq (before after : List (J × I)) (j : J) (i : I)
    (a b : ZMod p) (h : (j, i) ∉ after) :
    evalCopyClock p before after j i a b =
      copyClock p j i a b * eval (addressedExtraction (before ++ (j, i) :: after)) := by
  rw [evalCopyClock, copyClock_through_suffix p after j i a b h, Matrix.mul_assoc,
    show before ++ (j, i) :: after = (before ++ [(j, i)]) ++ after from
      by simp]
  simp only [addressedExtraction, extractionSchedule, List.map_append, eval_append]

end FTQCLean.AharonovBenOr.RepeatedExtraction

namespace FTQCLean.AharonovBenOr.PrivateRejectionFlags

open RepeatedExtraction

variable {I R : Type} [Fintype I] [DecidableEq I] [DecidableEq R]

variable (p : ℕ) [Fact p.Prime]

local instance : DecidableEq (Word I p) := inferInstance
local instance : DecidableEq (Input R I p) := inferInstance
local instance : DecidableEq (Bank I p) := inferInstance
local instance : DecidableEq (Output R I p) := inferInstance

/-- Clock on the original probe while its arbitrary reference stays live. -/
noncomputable def probeClock (R : Type) [DecidableEq R] (i : I) (z : ZMod p) :
    Matrix (Input R I p) (Input R I p) ℂ :=
  Matrix.diagonal fun a => QuditPauli.phaseChar p (z * a.2 i)

/-- Actual faulted copy circuit on its prepared blank-copy columns. -/
noncomputable def copyClockColumns (R : Type) [DecidableEq R] (before after : List (I × I))
    (j i : I) (a b : ZMod p) :
    Matrix (Input R I p × Raw I p) (Input R I p) ℂ :=
  fun y x => ((1 : Matrix R R ℂ) ⊗ₖ evalCopyClock p before after j i a b)
    (y.1.1, wordBasis.symm (y.1.2, y.2)) (x.1, blankCopies p x.2)

variable [Fintype R]

/-- Same coherent columns as ideal copying with a source clock of combined
exponent. This is an equality on the blank-copy image of the actual network,
separate from physical backward propagation through a gate. -/
theorem copyClockColumns_eq (before after : List (I × I)) (j i : I) (a b : ZMod p)
    (hs : visits I = before ++ (j, i) :: after) :
    copyClockColumns p R before after j i a b =
      copyColumns (I := I) p R * probeClock p R i (a + b) := by
  have hn : (before ++ (j, i) :: after).Nodup := hs ▸ visits_nodup
  have hnot : (j, i) ∉ after := (List.nodup_cons.mp (List.nodup_append.mp hn).2.1).1
  ext y x
  rw [copyClockColumns, Matrix.kronecker_apply, evalCopyClock_eq p before after j i a b hnot,
    copyClock, Matrix.diagonal_mul, ← hs, probeClock, Matrix.mul_diagonal, mul_left_comm]
  change QuditPauli.phaseChar p (a * y.1.2 i + b * y.2 j i) * copyColumns p R y x =
    copyColumns p R y x * QuditPauli.phaseChar p ((a + b) * x.2 i)
  rw [copyColumns_eq]
  by_cases hy : y = copyEmbedding p x
  · subst y
    rw [add_mul]
    exact mul_comm _ _
  · simp [Matrix.basisInclusion, hy]

/-- Run the actual private predicates after the clock-faulted SUM. -/
noncomputable def prepareCopyClock (R : Type) [Fintype R] [DecidableEq R] (C : Set (Word I p))
    (before after : List (I × I)) (j i : I) (a b : ZMod p) :
    Matrix (Output R I p) (Input R I p) ℂ :=
  (((1 : Matrix (Input R I p) (Input R I p) ℂ) ⊗ₖ predicateBank p C) *
    Matrix.basisInclusion (allocateBank p)) * copyClockColumns p R before after j i a b

theorem prepareCopyClock_eq (C : Set (Word I p))
    (before after : List (I × I)) (j i : I) (a b : ZMod p)
    (hs : visits I = before ++ (j, i) :: after) :
    prepareCopyClock p R C before after j i a b = prepare p R C * probeClock p R i (a + b) := by
  simp only [prepareCopyClock, copyClockColumns_eq p before after j i a b hs, prepare,
    Matrix.mul_assoc]

/-- Select the unnormalized private flag sector after the physical copy
fault and predicate bank. -/
noncomputable def copyClockBranch (R : Type) [Fintype R] [DecidableEq R]
    (C : Set (Word I p)) (v : Word I p)
    (before after : List (I × I)) (j i : I) (a b : ZMod p) :
    Matrix (Output R I p) (Input R I p) ℂ :=
  Matrix.diagonal (fun o : Output R I p => if flags p o.2 = v then (1 : ℂ) else 0) *
    prepareCopyClock p R C before after j i a b

theorem copyClockBranch_eq (C : Set (Word I p)) (v : Word I p)
    (before after : List (I × I)) (j i : I) (a b : ZMod p)
    (hs : visits I = before ++ (j, i) :: after) :
    copyClockBranch p R C v before after j i a b =
      controlBranch p R C v * probeClock p R i (a + b) := by
  rw [copyClockBranch, prepareCopyClock_eq p C before after j i a b hs, controlBranch,
    Matrix.mul_assoc]

/-- Complete unnormalized sector identity with a live reference. In
particular the zero-flag branch retains the phase on its off-diagonal
entries; flag acceptance alone does not certify phase coherence. -/
theorem copyClockBranch_map_on_image (C : Set (Word I p)) (v : Word I p)
    (before after : List (I × I)) (j i : I) (a b : ZMod p)
    (hs : visits I = before ++ (j, i) :: after)
    (ρ : Matrix (Input R I p) (Input R I p) ℂ) (x y : Input R I p) :
    (KrausFamily.single (copyClockBranch p R C v before after j i a b)).map ρ
      (prepared p C x) (prepared p C y) =
      if (fun _ => reject p C x.2) = v ∧ (fun _ => reject p C y.2) = v then
        QuditPauli.phaseChar p ((a + b) * x.2 i) * ρ x y *
          star (QuditPauli.phaseChar p ((a + b) * y.2 i)) else 0 := by
  rw [copyClockBranch_eq p C v before after j i a b hs]
  let D := probeClock p R i (a + b)
  let K := controlBranch p R C v
  change (KrausFamily.single (K * D)).map ρ _ _ = _
  rw [show (KrausFamily.single (K * D)).map ρ =
      (KrausFamily.single K).map (D * ρ * Dᴴ) by
    simp only [KrausFamily.map_single, Matrix.conjTranspose_mul, Matrix.mul_assoc]]
  rw [controlBranch_map_on_image]
  simp only [D, probeClock, Matrix.diagonal_conjTranspose, Matrix.mul_diagonal,
    Matrix.diagonal_mul, Pi.star_apply]

open AddressedFaultSupport in
/-- Blank-copy columns with one arbitrary replacement of the addressed SUM.
The same untouched reference is present at the input and output. -/
noncomputable def replacementColumns (R : Type) [DecidableEq R]
    (before after : List (I × I))
    (F : Matrix (Basis I I p) (Basis I I p) ℂ) :
    Matrix (Input R I p × Raw I p) (Input R I p) ℂ :=
  fun y x => ((1 : Matrix R R ℂ) ⊗ₖ
      (eval (addressedExtraction after) * F * eval (addressedExtraction before)))
    (y.1.1, wordBasis.symm (y.1.2, y.2)) (x.1, blankCopies p x.2)

open AddressedFaultSupport FeedbackGate in
omit [Fintype R] in
/-- Every nonzero entry of the actual replacement columns preserves the
original probe and all raw copy dits outside the charged coordinate. -/
theorem replacementColumns_support (before after : List (I × I)) (j i : I)
    (hs : visits I = before ++ (j, i) :: after)
    (F : Matrix (Basis I I p) (Basis I I p) ℂ)
    (hF : F ∈ ManyBody.supportedOperators (fun _ : Site I I => ZMod p)
      (addressed (extractionGate (p := p) (j, i))).ports)
    (y : Input R I p × Raw I p) (x : Input R I p)
    (hne : replacementColumns p R before after F y x ≠ 0)
    (s : Site I I) (hi : s.2 ≠ i) :
    wordBasis.symm (y.1.2, y.2) s = wordBasis.symm (x.2, fun _ => x.2) s := by
  have hu : faultColumns before after F (y.1.2, y.2) x.2 ≠ 0 := by
    intro hz
    apply hne
    rw [replacementColumns, Matrix.kronecker_apply]
    change _ * faultColumns before after F (y.1.2, y.2) x.2 = 0
    rw [hz, mul_zero]
  exact faultColumns_support before after (j, i) (hs ▸ visits_nodup) (hs ▸ visits_all)
    F hF (y.1.2, y.2) x.2 hu s hi

/-- Run the native predicate bank after one arbitrary local replacement
of a copy-SUM, with clean predicate workspaces as in the ideal schedule. -/
noncomputable def prepareCopyReplacement (R : Type) [Fintype R] [DecidableEq R]
    (C : Set (Word I p)) (before after : List (I × I))
    (F : Matrix (Basis I I p) (Basis I I p) ℂ) :
    Matrix (Output R I p) (Input R I p) ℂ :=
  (((1 : Matrix (Input R I p) (Input R I p) ℂ) ⊗ₖ predicateBank p C) *
    Matrix.basisInclusion (allocateBank p)) * replacementColumns p R before after F

open scoped Classical in
/-- On the tested code subspace, every Kraus operator at a copying SUM
feeds only the all-zero flag sector after ideal private predicates.
This is an operator equality on the admissible source basis columns,
so it includes coherent and reference-entangled source inputs. -/
theorem prepareCopyReplacement_accepts (C : Set (Word I p))
    (before after : List (I × I)) (j i : I)
    (hs : visits I = before ++ (j, i) :: after)
    (F : Matrix (Basis I I p) (Basis I I p) ℂ)
    (hF : F ∈ ManyBody.supportedOperators (fun _ : Site I I => ZMod p)
      (FeedbackGate.addressed (extractionGate (p := p) (j, i))).ports) :
    Matrix.diagonal (fun o : Output R I p => if flags p o.2 = 0 then (1 : ℂ) else 0) *
        prepareCopyReplacement p R C before after F *
        Matrix.diagonal (fun x : Input R I p => if x.2 ∈ C then (1 : ℂ) else 0) =
      prepareCopyReplacement p R C before after F *
        Matrix.diagonal (fun x : Input R I p => if x.2 ∈ C then (1 : ℂ) else 0) := by
  classical
  ext y x
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases hx : x.2 ∈ C
  · by_cases hy : flags p y.2 = 0
    · simp [hy, hx]
    · suffices hzero : prepareCopyReplacement p R C before after F y x = 0 by
        simp [hy, hx, hzero]
      rw [prepareCopyReplacement, Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro z _
      by_cases hz : replacementColumns p R before after F z x = 0
      · rw [hz, mul_zero]
      rw [Matrix.mul_basisInclusion_apply, Matrix.kronecker_apply]
      change (1 : Matrix (Input R I p) (Input R I p) ℂ) y.1 z.1 *
        predicateBank p C y.2 (fun k => cleanLane p (z.2 k)) * _ = 0
      rw [predicateBank_entry]
      have hf : flags p (fun k => finishedLane p C (z.2 k)) = 0 := by
        funext k
        rw [show flags p (fun k => finishedLane p C (z.2 k)) k = reject p C (z.2 k) from
          finishedLane_flag p C (z.2 k)]
        apply reject_of_near p C _ x.2 hx
        have hd := ClassicalCode.hammingDist_le_card_of_forall_notMem
          (S := ({i} : Finset I)) (x := x.2) (y := z.2 k) (by
            intro t ht
            exact (replacementColumns_support p before after j i hs F hF z x hz
              (some k, t) (by simpa using ht)).symm)
        simpa only [Finset.card_singleton] using hd
      have hbank : y.2 ≠ (fun k => finishedLane p C (z.2 k)) := fun e =>
        hy (e ▸ hf)
      change (1 : Matrix (Input R I p) (Input R I p) ℂ) y.1 z.1 *
        (if y.2 = (fun k => finishedLane p C (z.2 k)) then 1 else 0) * _ = 0
      simp [hbank]
  · simp [hx]

section Coupling

local instance : DecidableEq (LiveData R I p) := inferInstance
local instance : DecidableEq (ControlInput R I p) := inferInstance
local instance : DecidableEq (ControlOutput R I p) := inferInstance

/-- A clock on the still-live fourth block, after the private predicates.
The third block is a different register in the native coupling layout. -/
noncomputable def retainedProbeClock (R : Type) [DecidableEq R] (i : I) (z : ZMod p) :
    Matrix (ControlOutput R I p) (ControlOutput R I p) ℂ :=
  Matrix.diagonal fun a => QuditPauli.phaseChar p (z * a.1.2 i)

omit [Fintype R] [DecidableEq R] in
private theorem controlPerm_probe (g : Word I p) (x : ControlOutput R I p) :
    (controlPerm p g x).1.2 = x.1.2 := by
  rcases x with ⟨⟨⟨⟨r, d⟩, c⟩, w⟩, bank⟩
  rfl

/-- The original probe clock commutes with the actual flagged coupling. -/
theorem retainedProbeClock_commutes (g : Word I p) (i : I) (z : ZMod p) :
    nativeControl p R g * retainedProbeClock p R i z =
      retainedProbeClock p R i z * nativeControl p R g := by
  rw [nativeControl_eq, retainedProbeClock]
  apply RepeatedExtraction.perm_mul_diagonal
  intro x
  rw [controlPerm_probe]

/-- The full physical preparation and native coupling send an after-SUM
clock to an output clock on the original, still-live fourth probe. -/
theorem copyClock_coupled (C : Set (Word I p)) (g : Word I p)
    (before after : List (I × I)) (j i : I) (a b : ZMod p)
    (hs : visits I = before ++ (j, i) :: after) :
    nativeControl p R g * prepareCopyClock p (LiveData R I p) C before after j i a b =
      retainedProbeClock p R i (a + b) * prepareAndControl p R C g := by
  rw [prepareCopyClock_eq p C before after j i a b hs, ← Matrix.mul_assoc,
    ← prepareAndControl, prepareAndControl_eq]
  ext y x
  rw [probeClock, retainedProbeClock, Matrix.mul_diagonal, Matrix.diagonal_mul]
  change (if y = controlledPrepared p C g x then (1 : ℂ) else 0) *
    QuditPauli.phaseChar p ((a + b) * x.2 i) =
    QuditPauli.phaseChar p ((a + b) * y.1.2 i) *
      (if y = controlledPrepared p C g x then 1 else 0)
  by_cases hy : y = controlledPrepared p C g x
  · subst y
    have hp : (controlledPrepared p C g x).1.2 = x.2 :=
      controlPerm_probe p g (prepared p C x)
    simp [hp]
  · simp [hy]

/-- The same retained clock acts on any selected flag branch carried
through the native coupling. No normalization is introduced. -/
theorem copyClock_branch_coupled (C : Set (Word I p)) (g v : Word I p)
    (before after : List (I × I)) (j i : I) (a b : ZMod p)
    (hs : visits I = before ++ (j, i) :: after) :
    nativeControl p R g * copyClockBranch p (LiveData R I p) C v before after j i a b =
      retainedProbeClock p R i (a + b) *
        (nativeControl p R g * controlBranch p (LiveData R I p) C v) := by
  let D := Matrix.diagonal (fun o : ControlOutput R I p =>
    if flags p o.2 = v then (1 : ℂ) else 0)
  change nativeControl p R g * (D * prepareCopyClock p (LiveData R I p) C before after j i a b) =
    retainedProbeClock p R i (a + b) * (nativeControl p R g * (D * prepare p (LiveData R I p) C))
  have hcomm : nativeControl p R g * D =
      D * nativeControl p R g := by
    rw [nativeControl_eq]
    apply RepeatedExtraction.perm_mul_diagonal
    intro x
    have hb : (controlPerm p g x).2 = x.2 := by
      rcases x with ⟨⟨⟨⟨r, d⟩, c⟩, w⟩, bank⟩
      exact (splitFlags p).symm_apply_apply bank
    change (if flags p x.2 = v then (1 : ℂ) else 0) =
      (if flags p (controlPerm p g x).2 = v then 1 else 0)
    rw [hb]
  have hclock : D * retainedProbeClock p R i (a + b) =
      retainedProbeClock p R i (a + b) * D := by
    ext y x
    rw [retainedProbeClock, Matrix.mul_diagonal, Matrix.diagonal_mul]
    dsimp only [D]
    by_cases h : y = x
    · subst y
      simp [Matrix.diagonal_apply_eq, mul_comm]
    · simp [Matrix.diagonal_apply_ne _ h]
  rw [← Matrix.mul_assoc, hcomm, Matrix.mul_assoc, copyClock_coupled p C g before after j i a b hs,
    ← Matrix.mul_assoc, hclock, Matrix.mul_assoc, prepareAndControl]
  rw [← Matrix.mul_assoc D, ← hcomm, Matrix.mul_assoc]

/-- Discard the fourth probe and all private workspace, retaining the
third block, data block and reference. -/
noncomputable def traceProbeWorkspace (X : Matrix (ControlOutput R I p) (ControlOutput R I p) ℂ) :
    Matrix (LiveData R I p) (LiveData R I p) ℂ :=
  let f : LiveData R I p × (Word I p × Bank I p) → ControlOutput R I p :=
    fun z => ((z.1, z.2.1), z.2.2)
  Matrix.partialTraceRight (X.submatrix f f)

/-- A clock confined to the discarded probe cannot affect this marginal,
even for a reference-entangled input or an unnormalized branch. -/
theorem traceProbeWorkspace_clock (i : I) (z : ZMod p)
    (X : Matrix (ControlOutput R I p) (ControlOutput R I p) ℂ) :
    traceProbeWorkspace p ((retainedProbeClock p R i z) * X *
      (retainedProbeClock p R i z)ᴴ) = traceProbeWorkspace p X := by
  ext u v
  rw [traceProbeWorkspace, traceProbeWorkspace, Matrix.partialTraceRight_apply,
    Matrix.partialTraceRight_apply]
  apply Finset.sum_congr rfl
  intro w _
  rw [Matrix.submatrix_apply, Matrix.submatrix_apply, retainedProbeClock,
    Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul, Pi.star_apply]
  let c := QuditPauli.phaseChar p (z * w.1 i)
  let x := X ((u, w.1), w.2) ((v, w.1), w.2)
  change c * x * star c = x
  have hc : c * star c = 1 := by
    change QuditPauli.phaseChar p _ * star (QuditPauli.phaseChar p _) = 1
    rw [QuditPauli.phaseChar, ZMod.stdAddChar_apply, Complex.star_def, Complex.mul_conj']
    simp
  calc
    c * x * star c = x * (c * star c) := by ring
    _ = x := by rw [hc, mul_one]

/-- After the stipulated discard, the actual data, third block and live
reference have exactly the ideal unnormalized branch, for any flag word. -/
theorem copyClock_controlBranch_marginal (C : Set (Word I p)) (g v : Word I p)
    (before after : List (I × I)) (j i : I) (a b : ZMod p)
    (hs : visits I = before ++ (j, i) :: after)
    (ρ : Matrix (ControlInput R I p) (ControlInput R I p) ℂ) :
    traceProbeWorkspace p ((KrausFamily.single
      (nativeControl p R g * copyClockBranch p (LiveData R I p) C v before after j i a b)).map ρ) =
    traceProbeWorkspace p ((KrausFamily.single
      (nativeControl p R g * controlBranch p (LiveData R I p) C v)).map ρ) := by
  rw [copyClock_branch_coupled p C g v before after j i a b hs]
  let Z := retainedProbeClock p R i (a + b)
  let K := nativeControl p R g * controlBranch p (LiveData R I p) C v
  change traceProbeWorkspace p ((KrausFamily.single (Z * K)).map ρ) =
    traceProbeWorkspace p ((KrausFamily.single K).map ρ)
  rw [show (KrausFamily.single (Z * K)).map ρ = Z * ((KrausFamily.single K).map ρ) * Zᴴ by
    simp only [KrausFamily.map_single, Matrix.conjTranspose_mul, Matrix.mul_assoc]]
  exact traceProbeWorkspace_clock p i (a + b) _

end Coupling

end FTQCLean.AharonovBenOr.PrivateRejectionFlags

end
