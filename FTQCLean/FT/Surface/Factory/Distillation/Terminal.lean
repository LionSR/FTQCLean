/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Factory.Draw
import FTQCLean.FT.Surface.Factory.Distillation.Injection

/-!
# Terminal code test and normalized output

This model includes a perfect terminal stabilizer test. It measures
the code projector versus its complement. It retains the reject mass
and sends an erasure flag to the selector. A passing, nonzero branch
is normalized only after its squared norm has supplied its probability.
-/

open Finset Matrix SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory

open Logical

variable {m : ℕ} {X : Type} [Fintype X] [DecidableEq X]

noncomputable def projector (m : ℕ) := (surfaceCode m).toStabCode.codeSpace.projMatrix

theorem projector_stabilizer (m : ℕ) : projector m = (surfaceCode m).toStabCode.projector :=
  (StabCode.projector_eq_projMatrix _).symm

noncomputable def testOp (m : ℕ) (b : Bool) : Matrix (PatchWord m) (PatchWord m) ℂ :=
  if b then projector m else 1 - projector m

theorem test_tp (m : ℕ) : Kraus.IsTP (testOp m) := by
  unfold Kraus.IsTP
  rw [Fintype.sum_bool]
  simp only [testOp, projector, ↓reduceIte, Bool.false_eq_true, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_one, Submodule.conjTranspose_projMatrix, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.one_mul, Matrix.mul_one, Submodule.projMatrix_mul_self]
  abel

theorem test_fix {v : PatchWord m → ℂ} (h : v ∈ (surfaceCode m).toStabCode.codeSpace) :
    testOp m true *ᵥ v = v := Submodule.projMatrix_mulVec_of_mem _ h

theorem test_kill {v : PatchWord m → ℂ} (h : v ∈ (surfaceCode m).toStabCode.codeSpace) :
    testOp m false *ᵥ v = 0 := by
  change (1 - projector m) *ᵥ v = _
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, projector, Submodule.projMatrix_mulVec_of_mem _ h,
    sub_self]

noncomputable def passed (v : PatchWord m → ℂ) : Patch m where
  ket := normalized (testOp m true *ᵥ v)
  unit := normalized_mass _
  encoded := by
    unfold normalized
    split_ifs
    · exact Target.mem _ _
    · exact Submodule.smul_mem _ _ (Submodule.projMatrix_mulVec_mem _ v)

def Magic (v : PatchWord m → ℂ) : Prop := ∃ c : ℂ, v = c • Target.ket m .t

theorem Magic.mem {v : PatchWord m → ℂ} (h : Magic v) :
    v ∈ (surfaceCode m).toStabCode.codeSpace := by
  obtain ⟨c, rfl⟩ := h
  exact Submodule.smul_mem _ _ (Target.mem _ _)

theorem Magic.perfect {v : PatchWord m → ℂ} (h : Magic v) (live : v ≠ 0) :
    (passed v).Perfect := by
  have ht := test_fix h.mem
  obtain ⟨c, hc⟩ := h
  refine ⟨((Real.sqrt (mass v) : ℂ)⁻¹) * c, ?_⟩
  change normalized (testOp m true *ᵥ v) = _
  rw [ht, normalized, ite_eq_right live, mul_smul, ← hc]

noncomputable def test (m : ℕ) : Process (PatchWord m) (PatchWord m) Bool :=
  ⟨Bool, id, testOp m, test_tp m⟩

abbrev Batch (X : Type) [Fintype X] [DecidableEq X] (m : ℕ) :=
  Process X (PatchWord m) Bool

noncomputable def terminal (K : Batch X m) (ψ : X → ℂ) (unit : mass ψ = 1) :
    Draw (Option (Patch m)) :=
  (K.bind (fun _ => test m)).draw ψ unit fun t =>
    if K.value t.1 && (test m).value t.2 then some (passed (K.run ψ t.1)) else none

/-- The zero-norm convention for normalization never supplies a patch
on a positive-weight history. The two flags remain distinct. -/
theorem terminal_ensures (K : Batch X m) (ψ : X → ℂ) (unit : mass ψ = 1)
    (P : Option (Patch m) → Prop)
    (h : ∀ r b, testOp m b *ᵥ K.run ψ r ≠ 0 →
      P (if K.value r && b then some (passed (K.run ψ r)) else none)) :
    (terminal K ψ unit).Ensures P := by
  refine Process.ensures_draw _ _ _ _ _ ?_
  intro t ht
  rw [Process.run_bind] at ht
  exact h t.1 t.2 ht

def Safe (s : Option (Patch m)) : Prop := ∀ p, s = some p → p.Perfect

theorem terminal_safe (K : Batch X m) (ψ : X → ℂ) (unit : mass ψ = 1)
    (h : ∀ r, K.value r = true → Magic (K.run ψ r)) :
    (terminal K ψ unit).Ensures Safe := by
  refine terminal_ensures K ψ unit Safe fun r b live p he => ?_
  split_ifs at he with ha
  · obtain ⟨ok, hb⟩ := Bool.and_eq_true _ _ |>.mp ha
    subst b
    obtain rfl := Option.some.inj he
    have hv := h r ok
    rw [test_fix hv.mem] at live
    exact hv.perfect live

theorem terminal_accepts (K : Batch X m) (ψ : X → ℂ) (unit : mass ψ = 1)
    (h : ∀ r, K.value r = true → Magic (K.run ψ r))
    (reject : ∀ r, K.value r = false → K.run ψ r = 0) :
    (terminal K ψ unit).Ensures (fun s => s ≠ none) := by
  refine terminal_ensures K ψ unit _ fun r b live => ?_
  cases hq : K.value r with
  | false =>
    rw [reject _ hq, Matrix.mulVec_zero] at live
    exact (live rfl).elim
  | true =>
    cases b with
    | false => exact (live (test_kill (h r hq).mem)).elim
    | true => simp

end LatticeSurgery.Seam.Parallel.Register.Factory
