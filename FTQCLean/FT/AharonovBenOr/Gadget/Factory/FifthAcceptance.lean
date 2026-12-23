/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.ElementaryReplacement
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.FifthPreparation
import FTQCLean.Circuit.KrausMarginals

/-!
# The accepted first-block branch bypasses the fifth resource

A single bad preparation in the fifth block of the five-block factory
can be arbitrarily bad on that block. On the all-zero private flag
branch the physical elementary swap schedule leaves it on its own
wires. Discarding it preserves the whole retained marginal.
-/

open Matrix
open scoped Kronecker

namespace FTQCLean.AharonovBenOr.FifthAcceptance

open PairedReplacement (Word Probe Bank Input Output)
open ElementaryReplacement (WithWork)

variable {I R : Type} [Fintype I] [DecidableEq I] [DecidableEq R]
variable (p : ℕ) [Fact p.Prime]

abbrev RetainedInput (R I : Type) (p : ℕ) := (R × Word I p) × Probe I p
abbrev RetainedOutput (R I : Type) (p : ℕ) [Fintype I] [NeZero p] :=
  (RetainedInput R I p × Bank I p) × Word I p

local instance : DecidableEq (Word I p) := inferInstance
local instance : DecidableEq (Probe I p) := inferInstance
local instance : DecidableEq (Bank I p) := inferInstance
local instance : DecidableEq (PairedReplacement.Live R I p) := inferInstance
local instance : DecidableEq (Input R I p) := inferInstance
local instance : DecidableEq (Output R I p) := inferInstance
local instance : DecidableEq (WithWork R I p) := inferInstance
local instance : DecidableEq (RetainedInput R I p) := inferInstance
local instance : DecidableEq (RetainedOutput R I p) := inferInstance

/-- Put the fifth register in the physical input layout. -/
def inputLayout : (RetainedInput R I p × Word I p) ≃ Input R I p where
  toFun a := ((a.1.1, a.2), a.1.2)
  invFun a := ((a.1.1, a.2), a.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Put the fifth output in a separate factor for the eventual discard.
The first block, probes, scratch, flags and reference remain together. -/
def outputLayout : (RetainedOutput R I p × Word I p) ≃ WithWork R I p where
  toFun a := ((inputLayout p (a.1.1.1, a.2), a.1.1.2), a.1.2)
  invFun a := (((((inputLayout p).symm a.1.1).1, a.1.2), a.2), ((inputLayout p).symm a.1.1).2)
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable def kept (C D : Set (Word I p)) :
    RetainedInput R I p ↪ RetainedOutput R I p :=
  ⟨fun a => ((a, fun _ => PairedReplacement.finishedLane p C D a.2), 0),
    fun _ _ h => congrArg (fun a => a.1.1) h⟩

omit [DecidableEq R] in
theorem replaced_accept [Nonempty I] (C D : Set (Word I p)) (x : Input R I p)
    (h : (fun _ : I => PairedReplacement.reject p C D x.2) = 0) :
    PairedReplacement.replaced p C D x = PairedReplacement.prepared p C D x := by
  obtain ⟨i⟩ := ‹Nonempty I›
  have hz : PairedReplacement.reject p C D x.2 = 0 := congrFun h i
  rcases x with ⟨⟨⟨r, u⟩, v⟩, w⟩
  apply Prod.ext
  · apply Prod.ext
    · rw [PairedReplacement.replaced_blocks, hz]
      change ((r, if (0 : ZMod p) = 1 then v else u), if (0 : ZMod p) = 1 then u else v) =
        ((r, u), v)
      simp
    · rfl
  · exact PairedReplacement.replacePerm_bank p (PairedReplacement.prepared p C D _)

variable [Fintype R]

/-- The retained unnormalized branch, with the original first block kept. -/
noncomputable def keepBranch (R : Type) [Fintype R] [DecidableEq R]
    (C D : Set (Word I p)) : Matrix (RetainedOutput R I p) (RetainedInput R I p) ℂ :=
  Matrix.basisInclusion (kept p C D) * Matrix.diagonal (fun a =>
    if (fun _ : I => PairedReplacement.reject p C D a.2) = 0 then (1 : ℂ) else 0)

/-- The actual elementary all-accept branch with the fifth block
addressed as the last tensor factor. -/
noncomputable def accepted (R : Type) [Fintype R] [DecidableEq R] (C D : Set (Word I p)) :
    Matrix (RetainedOutput R I p × Word I p) (RetainedInput R I p × Word I p) ℂ :=
  (ElementaryReplacement.replacementBranch p R C D 0).submatrix
    (outputLayout p) (inputLayout p)

theorem accepted_eq [Nonempty I] (C D : Set (Word I p)) :
    accepted p R C D = keepBranch p R C D ⊗ₖ (1 : Matrix (Word I p) (Word I p) ℂ) := by
  ext y x
  rw [accepted, Matrix.submatrix_apply, ElementaryReplacement.replacementBranch_eq,
    PairedReplacement.replacementBranch_eq, ← Matrix.mul_assoc,
    Matrix.basisInclusion_mul_basisInclusion, Matrix.mul_diagonal, keepBranch,
    Matrix.kronecker_apply, Matrix.mul_diagonal, Matrix.one_apply]
  let h := (fun _ : I => PairedReplacement.reject p C D x.1.2) = (0 : Word I p)
  change
    (if outputLayout p y =
        ElementaryReplacement.appendScratch p
          (PairedReplacement.replaced p C D (inputLayout p x)) then (1 : ℂ) else 0) *
        (if h then 1 else 0) =
      ((if y.1 = kept p C D x.1 then 1 else 0) * (if h then 1 else 0)) *
        (if y.2 = x.2 then 1 else 0)
  by_cases hx : h
  · have hkeep := replaced_accept p C D (inputLayout p x) hx
    rw [hkeep]
    change (if outputLayout p y = outputLayout p (kept p C D x.1, x.2) then (1 : ℂ) else 0) *
        (if h then 1 else 0) = _
    have he : outputLayout p y = outputLayout p (kept p C D x.1, x.2) ↔
        y = (kept p C D x.1, x.2) := (outputLayout p).apply_eq_iff_eq
    have hs : y = (kept p C D x.1, x.2) ↔ y.1 = kept p C D x.1 ∧ y.2 = x.2 :=
      ⟨fun h => ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩, fun h => Prod.ext h.1 h.2⟩
    by_cases ha : y.1 = kept p C D x.1 <;>
      by_cases hb : y.2 = x.2 <;> simp [he, hs, hx, ha, hb]
  · simp [hx]

/-- Discarding the unused fifth block leaves the exact accepted
unnormalized joint matrix of the first block and live reference. -/
theorem accepted_marginal [Nonempty I] (C D : Set (Word I p))
    (ρ : Matrix (RetainedInput R I p × Word I p) (RetainedInput R I p × Word I p) ℂ) :
    Matrix.partialTraceRight ((KrausFamily.single (accepted p R C D)).map ρ) =
      (KrausFamily.single (keepBranch p R C D)).map (Matrix.partialTraceRight ρ) := by
  rw [accepted_eq, KrausFamily.map_single, KrausFamily.map_single]
  exact Matrix.partialTraceRight_kronecker_conj_of_right_isometry _ _ (by simp) _

/-- An arbitrary trace-preserving replacement of the fifth preparation
has no effect on the accepted output. The statement holds even if the
bad preparation's input was entangled with the retained registers. -/
theorem accepted_after_fifth_channel [Nonempty I] {B : Type} [Fintype B] [DecidableEq B]
    (C D : Set (Word I p)) (Q : KrausFamily B (Word I p)) (hQ : Q.IsTP)
    (ρ : Matrix (RetainedInput R I p × B) (RetainedInput R I p × B) ℂ) :
    Matrix.partialTraceRight ((KrausFamily.single (accepted p R C D)).map
      (((KrausFamily.single
        (1 : Matrix (RetainedInput R I p) (RetainedInput R I p) ℂ)).prod Q).map ρ)) =
        (KrausFamily.single (keepBranch p R C D)).map (Matrix.partialTraceRight ρ) := by
  rw [accepted_marginal, KrausFamily.partialTraceRight_map_prod _ _ hQ]
  congr 1
  rw [KrausFamily.map_single, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]

/-- Compose the new physical fifth preparation with the published
polynomial replacement branch. Its scratch and keep records stay live. -/
theorem accepted_with_prepared_fifth [Nonempty I] {d : ℕ}
    (α : I → ZMod p) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I)
    (ρ : Matrix (RetainedInput R I p) (RetainedInput R I p) ℂ) :
    let C : Set (Word I p) := zeroLabelCode α h₀ d
    let D : Set (Word I p) := reedSolomon α (2 * d + 1)
    Matrix.partialTraceRight ((KrausFamily.single (accepted p R C D)).map
      ((FifthPreparation.prepare p (RetainedInput R I p) α ha h₀ e).map ρ)) =
        (KrausFamily.single (keepBranch p R C D)).map ρ := by
  dsimp only
  rw [accepted_marginal, FifthPreparation.prepare_eq]
  have hnorm : ∑ _ : Unit, star (polynomialLabelKet α h₀ d 0) ⬝ᵥ
      polynomialLabelKet α h₀ d 0 = 1 := by
    simp only [Fintype.sum_unique, dotProduct, polynomialLabelKet, Pi.star_apply,
      show (fun _ : I => (0 : ZMod p)) = (0 : Word I p) from rfl, sub_zero]
    exact syndromeTarget_normalized (zeroLabelCode α h₀ d).toAddSubgroup
  have h := KrausFamily.map_traceRight_map_attach hnorm ρ
  rw [KrausFamily.map_traceRight] at h
  rw [h]

end FTQCLean.AharonovBenOr.FifthAcceptance
