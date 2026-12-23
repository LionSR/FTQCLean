/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.ElementarySwap

/-!
# Attach the elementary swaps to the paired replacement instrument

The existing paired probe preparations supply binary flags on their
whole coherent image. Initialize one private scratch dit per cell, run
the actual addressed elementary schedule, and retain the scratch output.
-/

open Matrix
open scoped Kronecker
open FTQCLean.AddressedFaultSupport

namespace FTQCLean.AharonovBenOr.ElementaryReplacement

open PairedReplacement (Input Output Word Live Probe SpareBank Bank Spectator layout replaced)
open FlaggedCoupling (Grid)

variable {I R : Type} [Fintype I] [DecidableEq I] [DecidableEq R]
variable (p : ℕ) [Fact p.Prime]

abbrev WithWork (R I : Type) (p : ℕ) [Fintype I] [NeZero p] := Output R I p × Word I p

local instance : DecidableEq (Word I p) := inferInstance
local instance : DecidableEq (Probe I p) := inferInstance
local instance : DecidableEq (Live R I p) := inferInstance
local instance : DecidableEq (Input R I p) := inferInstance
local instance : DecidableEq (SpareBank I p) := inferInstance
local instance : DecidableEq (Bank I p) := inferInstance
local instance : DecidableEq (Output R I p) := inferInstance
local instance : DecidableEq (WithWork R I p) := inferInstance
local instance : DecidableEq (Spectator R I p) := inferInstance

/-- The elementary locations visit each coordinate exactly once. -/
noncomputable def coordinates (I : Type) [Fintype I] : List I :=
  (Finset.univ : Finset I).toList

omit [DecidableEq I] in
private theorem coords_nodup : (coordinates I).Nodup := Finset.nodup_toList _

omit [DecidableEq I] in
private theorem coords_complete (i : I) : i ∈ coordinates I := by simp [coordinates]

/-- Clean scratch attachment in the reported output layout. -/
def appendScratch : Output R I p ↪ WithWork R I p :=
  ⟨fun x => (x, 0), fun _ _ h => congrArg Prod.fst h⟩

/-- Actual elementary schedule columns with the scratch initially zero.
The probes, compiler workspace and arbitrary reference are spectators. -/
noncomputable def swapColumns (R : Type) [DecidableEq R] :
    Matrix (WithWork R I p) (Output R I p) ℂ :=
  fun y x => ((1 : Matrix (Spectator R I p) (Spectator R I p) ℂ) ⊗ₖ
    eval (ElementarySwap.addressedSteps p (coordinates I)))
    ((layout p y.1).1, ElementarySwap.withScratch p (layout p y.1).2 y.2)
    ((layout p x).1, ElementarySwap.withScratch p (layout p x).2 0)

omit [DecidableEq R] in
private theorem layout_replace (x : Output R I p) :
    layout p (PairedReplacement.replacePerm p x) =
      ((layout p x).1, PairedReplacement.gridSwap p (layout p x).2) := by
  change layout p ((layout p).symm ((layout p x).1,
    PairedReplacement.gridSwap p (layout p x).2)) = _
  exact Equiv.apply_symm_apply _ _

omit [Fintype I] [DecidableEq I] [Fact p.Prime] in
private theorem withScratch_inj {x y : Grid I p} {a b : Word I p}
    (h : ElementarySwap.withScratch p x a = ElementarySwap.withScratch p y b) :
    x = y ∧ a = b :=
  ⟨funext fun ⟨i, s⟩ => congrFun h (i, some s), funext fun i => congrFun h (i, none)⟩

/-- Exact columns of the elementary swap for binary indication labels.
This gives the reference-stable equality on their coherent span. -/
theorem swapColumns_apply (y : WithWork R I p) (x : Output R I p)
    (h : ElementarySwap.BinaryFlags p (layout p x).2) :
    swapColumns p R y x =
      if y = appendScratch p (PairedReplacement.replacePerm p x) then 1 else 0 := by
  rw [swapColumns, Matrix.kronecker_apply, ElementarySwap.addressedSteps,
    ElementarySwap.eval_schedule, Qudit.permMatrix_apply,
    ElementarySwap.schedule_clean_binary p (coordinates I) coords_nodup coords_complete _ h,
    Matrix.one_apply]
  let a := (layout p y.1).1 = (layout p x).1
  let b := ElementarySwap.withScratch p (layout p y.1).2 y.2 =
      ElementarySwap.withScratch p (PairedReplacement.gridSwap p (layout p x).2) 0
  have he : y = appendScratch p (PairedReplacement.replacePerm p x) ↔ a ∧ b := by
    constructor
    · intro hy
      subst y
      change
        (layout p (PairedReplacement.replacePerm p x)).1 = (layout p x).1 ∧
          ElementarySwap.withScratch p (layout p (PairedReplacement.replacePerm p x)).2 0 =
            ElementarySwap.withScratch p (PairedReplacement.gridSwap p (layout p x).2) 0
      rw [layout_replace]
      exact ⟨rfl, rfl⟩
    · rintro ⟨ha, hb⟩
      obtain ⟨hg, hw⟩ := withScratch_inj p hb
      refine Prod.ext ((layout p).injective ?_) hw
      change layout p y.1 = layout p (PairedReplacement.replacePerm p x)
      rw [layout_replace]
      exact Prod.ext ha hg
  change (if a then (1 : ℂ) else 0) * (if b then 1 else 0) = _
  by_cases ha : a <;> by_cases hb : b <;> simp [he, ha, hb]

omit [DecidableEq R] in
theorem prepared_binary (C D : Set (Word I p)) (x : Input R I p) :
    ElementarySwap.BinaryFlags p (layout p (PairedReplacement.prepared p C D x)).2 := by
  intro i
  change PairedReplacement.flags p (PairedReplacement.prepared p C D x).2 i = 0 ∨
    PairedReplacement.flags p (PairedReplacement.prepared p C D x).2 i = 1
  rw [PairedReplacement.prepared_flags]
  unfold PairedReplacement.reject
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

variable [Fintype R]

open scoped Classical in
/-- Operator equality on the whole binary-control subspace. In particular
the control can be in superposition or entangled with a live reference. -/
theorem swapColumns_binary_eq :
    let P := Matrix.diagonal (fun x : Output R I p =>
      if ElementarySwap.BinaryFlags p (layout p x).2 then (1 : ℂ) else 0)
    swapColumns p R * P =
      Matrix.basisInclusion
        ((PairedReplacement.replacePerm p).toEmbedding.trans (appendScratch p)) * P := by
  dsimp only
  ext y x
  rw [Matrix.mul_diagonal, Matrix.mul_diagonal]
  by_cases h : ElementarySwap.BinaryFlags p (layout p x).2
  · rw [swapColumns_apply p y x h]
    rfl
  · simp [h]

/-- The physical eleven-gate schedule is clean scratch attachment
on coherent kets supported entirely on the zero flag word. -/
theorem swapColumns_mulVec_zero_flags (φ : Output R I p → ℂ)
    (hφ : ∀ x, φ x ≠ 0 → PairedReplacement.flags p x.2 = 0) :
    swapColumns p R *ᵥ φ = Matrix.basisInclusion (appendScratch p) *ᵥ φ := by
  classical
  funext y
  simp only [Matrix.mulVec, dotProduct]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : φ x = 0
  · simp [hx]
  · have h := hφ x hx
    have hbinary : ElementarySwap.BinaryFlags p (layout p x).2 :=
      fun i => Or.inl (congrFun h i)
    rw [swapColumns_apply p y x hbinary, PairedReplacement.replacePerm_of_zero_flags p x h]
    rfl

/-- The composed physical factory tail with eleven elementary swap
locations per coordinate, retaining the scratch output. -/
noncomputable def prepareAndReplace (R : Type) [Fintype R] [DecidableEq R]
    (C D : Set (Word I p)) : Matrix (WithWork R I p) (Input R I p) ℂ :=
  swapColumns p R * PairedReplacement.prepare p R C D

theorem prepareAndReplace_eq (C D : Set (Word I p)) :
    prepareAndReplace p R C D =
      Matrix.basisInclusion ((replaced p C D).trans (appendScratch p)) := by
  ext y x
  rw [prepareAndReplace, PairedReplacement.prepare_eq, Matrix.mul_basisInclusion_apply,
    swapColumns_apply p y _ (prepared_binary p C D x)]
  rfl

/-- No register is measured or normalized by the elementary implementation.
In particular matrix entries between different binary flag sectors survive. -/
theorem prepareAndReplace_map_on_image (C D : Set (Word I p))
    (ρ : Matrix (Input R I p) (Input R I p) ℂ) (x y : Input R I p) :
    (KrausFamily.single (prepareAndReplace p R C D)).map ρ
      (appendScratch p (replaced p C D x)) (appendScratch p (replaced p C D y)) = ρ x y := by
  rw [KrausFamily.map_single, prepareAndReplace_eq]
  let e := (replaced (R := R) p C D).trans (appendScratch p)
  change (Matrix.basisInclusion e * ρ * (Matrix.basisInclusion e)ᴴ) (e x) (e y) = _
  rw [Matrix.mul_conjTranspose_basisInclusion_apply_self, Matrix.basisInclusion_mul_apply_self]

noncomputable def replacementBranch (R : Type) [Fintype R] [DecidableEq R]
    (C D : Set (Word I p)) (f : Word I p) : Matrix (WithWork R I p) (Input R I p) ℂ :=
  Matrix.diagonal (fun o : WithWork R I p =>
    if PairedReplacement.flags p o.1.2 = f then (1 : ℂ) else 0) * prepareAndReplace p R C D

/-- A fixed-flag branch agrees with the original addressed swap branch
and returns the allocated scratch exactly to zero. -/
theorem replacementBranch_eq (C D : Set (Word I p)) (f : Word I p) :
    replacementBranch p R C D f =
      Matrix.basisInclusion (appendScratch p) * PairedReplacement.replacementBranch p R C D f := by
  rw [replacementBranch, prepareAndReplace_eq, ← Matrix.basisInclusion_mul_basisInclusion,
    PairedReplacement.replacementBranch, PairedReplacement.prepareAndReplace_eq,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  congr 1
  ext y x
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
  change (if PairedReplacement.flags p y.1.2 = f then (1 : ℂ) else 0) *
      (if y = appendScratch p x then 1 else 0) =
    (if y = appendScratch p x then 1 else 0) *
      (if PairedReplacement.flags p x.2 = f then 1 else 0)
  by_cases h : y = appendScratch p x
  · subst y
    exact mul_comm _ _
  · simp [h]

/-- The elementary instrument on the two polynomial probe codes of
the published final replacement stage. -/
noncomputable def publishedBranch (R : Type) [Fintype R] [DecidableEq R]
    (α : I → ZMod p) (hα₀ : ∀ i, α i ≠ 0) (d : ℕ) (f : Word I p) :
    Matrix (WithWork R I p) (Input R I p) ℂ :=
  replacementBranch p R (zeroLabelCode α hα₀ d) (reedSolomon α (2 * d + 1)) f

theorem publishedBranch_eq (α : I → ZMod p) (hα₀ : ∀ i, α i ≠ 0) (d : ℕ) (f : Word I p) :
    publishedBranch p R α hα₀ d f =
      Matrix.basisInclusion (appendScratch p) * PairedReplacement.publishedBranch p R α hα₀ d f :=
  replacementBranch_eq p _ _ f

end FTQCLean.AharonovBenOr.ElementaryReplacement
