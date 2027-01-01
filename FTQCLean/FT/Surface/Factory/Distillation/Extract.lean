/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Factory.Distillation.Parity

/-!
# Keeping the target and tracing out the five other patches

The physical work patch and the four measured patches are discarded
in a computational basis. This instrument is complete on the full
space. On a good branch with those patches reset, it leaves a scalar
multiple of the target state.
-/

open Finset Matrix SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory

open Logical

variable {m : ℕ} {X Y R : Type} [Fintype X] [Fintype Y] [Fintype R]
  [DecidableEq X]

noncomputable def select (e : R × Y ≃ X) (r : R) : Matrix Y X ℂ :=
  Matrix.of fun y x => if e (r, y) = x then 1 else 0

omit [Fintype Y] [Fintype R] in
theorem select_apply (e : R × Y ≃ X) (r : R) (ψ : X → ℂ) (y : Y) :
    (select e r *ᵥ ψ) y = ψ (e (r, y)) := by
  simp [select, Matrix.mulVec, dotProduct]

omit [Fintype X] in
theorem select_tp (e : R × Y ≃ X) : Kraus.IsTP (select e) := by
  let _ := Fintype.ofEquiv (R × Y) e
  unfold Kraus.IsTP
  ext x z
  rw [Matrix.sum_apply, Matrix.one_apply]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, select, Matrix.of_apply]
  rw [← Fintype.sum_prod_type' (f := fun r y =>
    star (if e (r, y) = x then (1 : ℂ) else 0) * (if e (r, y) = z then 1 else 0))]
  rw [Equiv.sum_comp e (fun u =>
    star (if u = x then (1 : ℂ) else 0) * (if u = z then 1 else 0))]
  simp [eq_comm]

def target : Fin 6 := (0 : Fin 5).succ

abbrev Spectators (m : ℕ) := {u : SurfReg 6 m // getP target u = 0}

def regroup (m : ℕ) : Spectators m × PatchWord m ≃ SurfReg 6 m where
  toFun s := setP target s.1.val s.2
  invFun u := (⟨setP target u 0, getP_setP _ _⟩, getP target u)
  left_inv := by
    rintro ⟨r, v⟩
    apply Prod.ext
    · apply Subtype.ext
      change setP target (setP target r.val v) 0 = r.val
      rw [setP_setP]
      exact (congrArg (setP target r.val) r.property.symm).trans (setP_getP _ _)
    · exact getP_setP (k := target) r.val v
  right_inv u := by
    change setP target (setP target u 0) (getP target u) = u
    rw [setP_setP, setP_getP]

noncomputable def discard (m : ℕ) : Process (SurfReg 6 m) (PatchWord m) Unit :=
  ⟨Spectators m, fun _ => (), select (regroup m), select_tp _⟩

noncomputable def scalar (r : Spectators m) :=
  ∏ i ∈ univ.erase target, (surfaceLogicalBlock m).ket 0 (getP i r.val)

theorem discard_basis (r : Spectators m) (t : F2) :
    (discard m).run (basis m (extend (join t 0))) r =
      scalar r • (surfaceLogicalBlock m).ket t := by
  funext w
  change (select (regroup m) r *ᵥ _) w = _
  rw [select_apply]
  change basis m _ (setP target r.val w) = _
  rw [basis_at target, getP_setP, Pi.smul_apply, smul_eq_mul, mul_comm (scalar r)]
  have ht : extend (join t 0) target = t := by rw [target, extend_succ, join_head]
  rw [ht]
  refine congrArg ((surfaceLogicalBlock m).ket t w * ·) ?_
  refine prod_congr rfl fun i hi => ?_
  have h := ne_of_mem_erase hi
  rw [getP_setP_ne h]
  have hz : extend (join t 0) i = 0 := by
    cases i using Fin.cases with
    | zero => simp
    | succ j =>
      cases j using Fin.cases with
      | zero => exact (h rfl).elim
      | succ j => simp
  rw [hz]

noncomputable def decodedKet (m : ℕ) (a : F2 → ℂ) : PatchWord m → ℂ :=
  ∑ t, a t • (surfaceLogicalBlock m).ket t

theorem discard_decoded (r : Spectators m) (a : F2 → ℂ) :
    (discard m).run (encode m (∑ t, a t • ket (join t 0))) r =
      scalar r • decodedKet m a := by
  change select (regroup m) r *ᵥ _ = _
  rw [encode, Matrix.mulVec_sum, Matrix.mulVec_sum, decodedKet, Finset.smul_sum]
  refine sum_congr rfl fun t _ => ?_
  have h := discard_basis r t
  change select (regroup m) r *ᵥ _ = _ at h
  rw [Matrix.mulVec_smul, Matrix.mulVec_smul, ← encode, encode_ket, h, smul_comm]

theorem decoded_phase (a : F2 → ℂ) (c : ℂ) (h : ∀ t, a t = c * tPhase ^ t.val) :
    decodedKet m a = (c / invRoot) • Target.ket m .t := by
  rw [decodedKet, show ∀ f : F2 → PatchWord m → ℂ, ∑ t, f t = f 0 + f 1 from
    fun f => Fin.sum_univ_two f, h, h, ZMod.val_zero, ZMod.val_one, pow_zero, pow_one,
    mul_one, Target.ket, LogicalBlock.ketT, LogicalBlock.ketPhase]
  change _ = (c / invRoot) • invRoot • (_ + tPhase • _)
  rw [smul_smul, div_mul_cancel₀ _ invRoot_ne, smul_add, smul_smul]

end LatticeSurgery.Seam.Parallel.Register.Factory
