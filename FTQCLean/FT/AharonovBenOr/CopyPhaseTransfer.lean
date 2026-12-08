/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.PrivateFlagControl
import FTQCLean.FT.AharonovBenOr.PrivateFlagFaults
import QICLean.Algebra.PartialTrace

/-!
# Phases and arbitrary replacement faults in private-probe copying

A clock already on a SUM target has a source component under forward
transport. A clock inserted after that SUM retains its physical support
through the rest of the copy schedule. On blank-copy inputs, the source
and copy carry the same basis label, so both output phases appear in
the coherent input phase of the private flag preparation.
-/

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
  obtain ⟨E, hE, h⟩ := extraction_one_fault before after (j, i) F hF
  have he : schedulePerm (extractionSchedule (p := p) (visits I)) (blankCopies p x.2) =
      wordBasis.symm (x.2, fun _ => x.2) := by
    apply wordBasis.injective
    rw [extraction_complete (visits I) visits_nodup visits_all, Equiv.apply_symm_apply]
    simp [blankCopies, repeatedSUM, ReversibleArithmetic.controlledAdd_apply]
  have hentry : replacementColumns p R before after F y x =
      (1 : Matrix R R ℂ) y.1.1 x.1 *
        E (wordBasis.symm (y.1.2, y.2)) (wordBasis.symm (x.2, fun _ => x.2)) := by
    rw [replacementColumns, Matrix.kronecker_apply, h, ← hs, addressedExtraction,
      eval_addressed, Qudit.mul_permMatrix_apply, he]
  by_contra hsite
  exact hne (by
    rw [hentry, ManyBody.apply_eq_zero_of_mem_supportedOperators hE (by simpa using hi) hsite,
      mul_zero])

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
