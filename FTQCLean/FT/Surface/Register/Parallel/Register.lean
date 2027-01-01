/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Register.Parallel.Channel
import FTQCLean.FT.Surface.Register.Parallel.Step

/-!
# Decoded smooth and rough merges on an arbitrary register pair

The register lift acts on two specified patches and preserves completeness.
The rough measurement conjugates the smooth one by the ideal involution of
the two patch codes. The model charges the scan and split, with no extra
noise for this duality or the choice of the pair.
-/

open Finset Matrix SurfaceComputation
open LatticeSurgery.Seam

namespace PatchRegister

variable {n : ℕ} {α I : Type} [Fintype α] [DecidableEq α] {i j : Fin n}

theorem lift_mul (h : i ≠ j) (A B : Matrix (α ⊕ α → F2) (α ⊕ α → F2) ℂ) :
    lift i j A * lift i j B = lift i j (A * B) := by
  apply Matrix.mulVec_injective
  funext ψ
  rw [← Matrix.mulVec_mulVec, lift_mulVec_lift h]

omit [DecidableEq α] in
theorem lift_one (h : i ≠ j) :
    lift i j (1 : Matrix (α ⊕ α → F2) (α ⊕ α → F2) ℂ) = 1 := by
  classical
  apply Matrix.mulVec_injective
  funext ψ x
  rw [lift_mulVec h, Matrix.one_mulVec, Matrix.one_mulVec, slice, glue_pick]

omit [Fintype α] [DecidableEq α] in
theorem lift_adjoint (i j : Fin n) (A : Matrix (α ⊕ α → F2) (α ⊕ α → F2) ℂ) :
    (lift i j A)ᴴ = lift i j Aᴴ := by
  classical
  ext x y
  have rev : Off i j y x ↔ Off i j x y := by
    constructor <;> intro h k hi hj <;> exact (h k hi hj).symm
  by_cases h : Off i j x y <;> simp [lift, rev, h]

theorem lift_tp [Fintype I] (h : i ≠ j)
    {A : I → Matrix (α ⊕ α → F2) (α ⊕ α → F2) ℂ} (tp : Kraus.IsTP A) :
    Kraus.IsTP (fun r => lift i j (A r)) := by
  unfold Kraus.IsTP at *
  simp_rw [lift_adjoint, lift_mul h]
  refine Eq.trans ?_ (lift_one (α := α) h)
  rw [← tp]
  ext x y
  simp only [lift, Matrix.sum_apply, Finset.sum_mul]

end PatchRegister

namespace LatticeSurgery.Seam.Parallel

open SurfaceDual PatchRegister

variable {n m T : ℕ} {I : Type} [Fintype I]

theorem dual_isometry (m : ℕ) : (dual m)ᴴ * dual m = 1 := by
  have perm : (wordPerm (trP m))ᴴ = wordPerm (trP m) := by
    have rev (x y : Early.Word m) : x = y ∘ trP m ↔ y = x ∘ trP m := by
      constructor <;> rintro rfl <;>
        simp only [Function.comp_assoc, (trP_involutive m).comp_self, Function.comp_id]
    ext x y
    simp [wordPerm, rev x y]
  have self : (dual m)ᴴ = dual m := by
    rw [dual, hperm, Matrix.conjTranspose_mul, perm, CodeDeformation.conjTranspose_hadamardAll,
      hadamardAll_mul_wordPerm (trP_involutive m)]
  rw [self, dual_mul_self]

/-- A pair and a choice of ZZ (smooth) or XX (rough). -/
structure Pair (n : ℕ) where
  i : Fin n
  j : Fin n
  ne : i ≠ j
  rough : Bool

namespace Pair

noncomputable def oriented (g : Pair n) (A : Matrix (Early.Word m) (Early.Word m) ℂ) :=
  if g.rough then dual m * A * dual m else A

noncomputable def actual (g : Pair n) (f : Faults m T) (r : Record m T) :=
  PatchRegister.lift g.i g.j (g.oriented (f.corrected r))

noncomputable def ideal (g : Pair n) (m : ℕ) (b : F2) :=
  PatchRegister.lift g.i g.j (g.oriented (Split.parityProj m b))

theorem ideal_rough (g : Pair n) (rough : g.rough) (b : F2) :
    g.ideal m b =
      PatchRegister.lift g.i g.j (Pauli.measProj (Pauli.ofX (dualMask m)) b) := by
  rw [ideal, oriented, ite_eq_left rough, dual_parityProj]

private theorem tp_oriented (g : Pair n) {A : I → Matrix (Early.Word m) (Early.Word m) ℂ}
    (tp : Kraus.IsTP A) : Kraus.IsTP (fun i => g.oriented (A i)) := by
  by_cases h : g.rough
  · simp only [oriented, h, ↓reduceIte]
    exact tp_after (tp_correct tp (A := fun _ => dual m) (fun _ => dual_isometry m))
      (dual_isometry m)
  · simpa [oriented, h] using tp

theorem tp_actual (g : Pair n) (f : Faults m T) : Kraus.IsTP (g.actual f) :=
  lift_tp g.ne (g.tp_oriented f.tp_corrected)

theorem tp_ideal (g : Pair n) (m : ℕ) : Kraus.IsTP (g.ideal m) :=
  lift_tp g.ne (g.tp_oriented (tp_parity m))

theorem cut (g : Pair n) (m : ℕ) (b c : F2) :
    g.ideal m b * g.ideal m c = if b = c then g.ideal m c else 0 := by
  have orient (A B : Matrix (Early.Word m) (Early.Word m) ℂ) :
      g.oriented A * g.oriented B = g.oriented (A * B) := by
    unfold oriented
    split_ifs
    · simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (dual m) (dual m), dual_mul_self, Matrix.one_mul]
    · rfl
  rw [ideal, ideal, lift_mul g.ne, orient, parity_mul]
  split_ifs
  · rfl
  · ext x y
    simp [PatchRegister.lift, oriented]

/-- The actual register matrices agree with the existing pair step.
This equality is independent of good or bad faults. -/
theorem merge_actual {Ω Loc : Type} {d : ℕ} {path : Ω → Finset Loc}
    (g : Pair n) (a : Merge Ω Loc d path) (hr : a.rough = g.rough) (ω : Ω) :
    g.actual (a.faults ω) (a.record ω) =
      (PairStep.lift (n := n) ⟨g.i, g.j, g.ne, a.step⟩).op ω := by
  simp only [actual, oriented, PairStep.lift, liftStep, Merge.step, hr]
  split_ifs <;> rfl

private noncomputable def localStep (g : Pair n) (f : Faults m T) :
    Step (Record m T) (Early.Word m) (incoming m).codeSpace :=
  let s := correctedStep (fun _ => f) id
  if g.rough then s.conj (dual m) (fun _ h => dual_mem_codeSpace h) else s

theorem maps (g : Pair n) (b : F2) {ψ : SurfReg n m → ℂ} (enc : ψ ∈ surfRegCode n m) :
    g.ideal m b *ᵥ ψ ∈ surfRegCode n m := by
  let s : Step F2 (Early.Word m) (incoming m).codeSpace :=
    { op := Split.parityProj m
      ideal := Split.parityProj m
      fails := fun _ => False
      needs := fun _ => True
      law := fun _ _ _ => ⟨1, fun _ _ => (one_smul ..).symm⟩
      maps := fun a _ h => Split.projected_mem a h }
  by_cases h : g.rough
  · rw [ideal, oriented, ite_eq_left h]
    exact (liftStep (surfaceCode m).toStabCode g.ne
      (s.conj (dual m) (fun _ h' => dual_mem_codeSpace h'))).maps b ψ enc
  · rw [ideal, oriented, ite_eq_right h]
    exact (liftStep (surfaceCode m).toStabCode g.ne s).maps b ψ enc

theorem resolves (g : Pair n) (f : Faults m T) (good : ¬ f.Fails) :
    Resolves (surfRegCode n m) (g.actual f) (g.ideal m) Record.bit where
  actual := g.tp_actual f
  ideal := g.tp_ideal m
  maps b _ enc := g.maps b enc
  cut := g.cut m
  branch r := by
    let s := liftStep (surfaceCode m).toStabCode g.ne (g.localStep f)
    have ok : ¬ s.fails r := by
      unfold s localStep
      split_ifs <;> exact good
    have need : s.needs r := by
      unfold s localStep
      split_ifs <;> trivial
    have law := s.law r ok need
    simp only [s, localStep, liftStep, ideal, actual, oriented] at law ⊢
    split_ifs at law ⊢ <;> exact law

end Pair

end LatticeSurgery.Seam.Parallel
