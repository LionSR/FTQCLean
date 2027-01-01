/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Live.Relay.Round

/-!
# Tracing out framed spectators

After all four checks the target factors from the other five patches.
Arbitrary operations on any spectator preserve that property. This
lets us discard all five physical patches at their true Born weights,
with no measurement of the code projector on the surviving patch.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Relay

open Logical Bell

variable {m : ℕ}

/-- Every fixed computational word on the spectators leaves the
same target ray, possibly with zero amplitude. -/
def FactorsOut (φ : PatchWord m → ℂ) (ψ : SurfReg 6 m → ℂ) : Prop :=
  ∀ y, ∃ c : ℂ, ∀ w, ψ (setP target y w) = c * φ w

namespace FactorsOut

variable {φ : PatchWord m → ℂ} {ψ : SurfReg 6 m → ℂ}

theorem smul (h : FactorsOut φ ψ) (c : ℂ) : FactorsOut φ (c • ψ) := by
  intro y
  obtain ⟨a, ha⟩ := h y
  exact ⟨c * a, fun w => by rw [Pi.smul_apply, smul_eq_mul, ha, mul_assoc]⟩

theorem other (h : FactorsOut φ ψ) {i : Fin 6} (ne : i ≠ target)
    (M : QubitOp (SurfaceQubit m)) : FactorsOut φ (onPatch i M *ᵥ ψ) := by
  intro y
  choose c hc using h
  refine ⟨∑ v, M (getP i y) v * c (setP i y v), fun w => ?_⟩
  rw [onPatch_mulVec, getP_setP_ne ne, Finset.sum_mul]
  refine sum_congr rfl fun v _ => ?_
  rw [PatchRegister.setP_comm (Ne.symm ne), hc, mul_assoc]

theorem here (h : FactorsOut φ ψ) (M : QubitOp (SurfaceQubit m)) :
    FactorsOut (M *ᵥ φ) (onPatch target M *ᵥ ψ) := by
  intro y
  obtain ⟨c, hc⟩ := h y
  refine ⟨c, fun w => ?_⟩
  rw [onPatch_mulVec, getP_setP, Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [setP_setP, hc, mul_left_comm]

theorem frame (h : FactorsOut φ ψ) (a : Frame 6 m) :
    FactorsOut (pa (a target) *ᵥ φ) (a.op *ᵥ ψ) := by
  have move : ∀ v, FactorsOut φ v → FactorsOut φ (a.part (univ.erase target) *ᵥ v) := by
    unfold Frame.part
    apply Finset.noncommProd_induction _ _ _
      (fun A => ∀ v, FactorsOut φ v → FactorsOut φ (A *ᵥ v))
    · intro A B hA hB v hv
      rw [← Matrix.mulVec_mulVec]
      exact hA _ (hB v hv)
    · simp
    · exact fun i hi _ hv => hv.other (ne_of_mem_erase hi) _
  rw [Frame.op, Frame.part_single _ (mem_univ target), ← Matrix.mulVec_mulVec]
  exact (move _ h).here _

theorem take (h : FactorsOut φ ψ) (r : Spectators m) :
    ∃ c : ℂ, (discard m).run ψ r = c • φ := by
  obtain ⟨c, hc⟩ := h r.val
  refine ⟨c, ?_⟩
  funext w
  exact (select_apply (regroup m) r ψ w).trans (hc w)

theorem checked_target (m : ℕ) (φ : Wave) (y : Four) :
    FactorsOut (decodedKet m (result φ y)) (encode m (checked φ univ y)) := by
  rw [checked_full]
  intro v
  let z : Spectators m := ⟨setP target v 0, getP_setP _ _⟩
  refine ⟨scalar z, fun w => ?_⟩
  have hz := congrFun (discard_decoded z (result φ y)) w
  change (select (regroup m) z *ᵥ _) w = _ at hz
  rw [select_apply, Pi.smul_apply, smul_eq_mul] at hz
  simpa only [regroup, Equiv.coe_fn_mk, z, setP_setP] using hz

end FactorsOut

variable {R : Type} {D : R → EndDraw m} {s : Panel m} {p : Supplies m} {q : Children m}

noncomputable def raw (s : Panel m) (p : Supplies m) : Batch (SurfReg 6 m) m :=
  (round s p).bind (takeTarget m)

/-- `raw` includes the physical spectator readouts. Only a zero
four-check word can authorize a successful delivery. -/
theorem raw_branch (ok : ∀ j, (s j).Valid D) (hp : ∀ u, (p u).Carries D (q u))
    (r : (raw s p).Tape) (nz : (raw s p).run (encode m prep) r ≠ 0) :
    ∃ (y : Four) (f : Factors) (a : Single m) (c : ℂ),
      (raw s p).value r = decide (y = 0) ∧ Supported q f ∧ Allowed D a ∧
        (raw s p).run (encode m prep) r = c • pa a *ᵥ decodedKet m (result (post f) y) := by
  unfold raw at r nz ⊢
  let t := r.1
  have live : (round s p).run ((0 : Frame 6 m).op *ᵥ encode m prep) t ≠ 0 := by
    rw [Frame.op_zero, Matrix.one_mulVec]
    intro hz
    apply nz
    rw [Process.run_bind]
    dsimp only [t] at hz
    rw [hz, Process.run, Matrix.mulVec_zero]
  obtain ⟨u, hu, _, b, hb, c, hc⟩ := round_follows ok hp _ (Live.zero D) (encode_mem m prep) t live
  rw [Frame.op_zero, Matrix.one_mulVec] at hc
  let V := fun i => (s i).compare
  have good : ∀ i, ¬ (V i).Bad := fun i => (ok i).clear
  obtain ⟨f, x, hf, hx⟩ := Factory.round_branch good q u
  let y := (Factory.round V q).value u
  have right : FactorsOut (decodedKet m (result (post f) y))
      ((Factory.round V q).run (encode m prep) u) := by
    rw [hx]
    exact (FactorsOut.checked_target m (post f) y).smul x
  have physical : FactorsOut (pa (b target) *ᵥ decodedKet m (result (post f) y))
      ((round s p).run (encode m prep) t) := by
    rw [hc]
    exact (right.frame b).smul c
  obtain ⟨d, hd⟩ := physical.take r.2
  refine ⟨y, f, _, d, ?_, hf, hb target, ?_⟩
  · change decide ((round s p).value t = 0) = decide (y = 0)
    exact congrArg (fun w => decide (w = 0)) hu
  · rw [Process.run_bind]
    exact hd

end LatticeSurgery.Seam.Parallel.Register.Factory.Relay
