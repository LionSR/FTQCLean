/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Register.Teleport

/-!
# The adaptive T gadget on the register

The first parity outcome controls both the reset target and whether to
run the S teleportation. All parity and readout bits are retained until
the final Z correction has been selected.
-/

open Finset Matrix SurfaceComputation PatchRegister

namespace LatticeSurgery.Seam.Parallel.Register

variable {n m : ℕ}
open SurfaceUniversal

namespace Gadget

variable {a i : Fin n} {l : ℕ} {ψ φ : SurfReg n m → ℂ}

def teleport (h : a ≠ i) (dst : F2 → Target) (next : F2 → F2 → Gadget n l) :
    Gadget n (l + 3) :=
  .step (.merge ⟨a, i, h, false⟩) fun b =>
  .step (.gate .had a i h) fun _ =>
  .step (.read a (dst b)) (next b)

theorem teleport_mem (h : a ≠ i) (enc : ψ ∈ surfRegCode n m) (dst : Target) (b u : F2) :
    PatchRegister.lift a i (teleOp m (Target.ket m dst) b u) *ᵥ ψ ∈ surfRegCode n m := by
  rw [← tele_lift h]
  exact Readout.maps _ (Target.mem m dst) _
    (Memory.Gate.had.maps _ ((Pair.mk a i h false).maps b enc))

theorem teleport_lands (h : a ≠ i) (dst : F2 → Target) (next : F2 → F2 → Gadget n l)
    (enc : ψ ∈ surfRegCode n m)
    (act : ∀ b u, (next b u).Lands
      (PatchRegister.lift a i (teleOp m (Target.ket m (dst b)) b u) *ᵥ ψ) φ) :
    (teleport h dst next).Lands ψ φ := by
  unfold teleport
  refine merge _ _ fun b => ?_
  refine gate _ _ _ ?_
  refine read _ _ _ (Memory.Gate.had.maps _ ((Pair.mk a i h false).maps b enc)) fun u => ?_
  rw [tele_lift h]
  exact act b u

def inject (h : a ≠ i) : Gadget n 8 :=
  .step (.read a .t) fun _ =>
    teleport h (fun b => if b = 0 then .zero else .y) fun b u =>
      if b = 0 then
        .step (.gate (controlled u .z) i a h.symm) fun _ => .halt
      else
        teleport h (fun _ => .zero) fun v w =>
          .step (.gate (controlled (u + w + v) .z) i a h.symm) fun _ => .halt

theorem inject_lands (h : a ≠ i) (enc : ψ ∈ surfRegCode n m) (clean : Clean a ψ) :
    (inject h).Lands ψ (phase i m *ᵥ ψ) := by
  unfold inject
  refine read _ _ _ enc fun q => ?_
  let z := q • surfaceXLog m
  have enc₁ := Readout.maps a (Target.mem m .t) z enc
  refine teleport_lands _ _ _ enc₁ fun b u => ?_
  rcases F2.eq_zero_or_eq_one b with rfl | rfl
  · simp only [↓reduceIte]
    refine gate _ _ _ ?_
    rw [Lands]
    let c := (2 : ℂ)⁻¹ * (nX m)⁻¹
    exact ⟨_, phase_branch h enc clean z u c _ (fun α β => teleOp_T _ α β u)⟩
  · simp only [one_ne_zero, ↓reduceIte]
    refine teleport_lands _ _ _ (teleport_mem h enc₁ .y 1 u) fun v w => ?_
    refine gate _ _ _ ?_
    rw [Lands, lift_mulVec_lift h]
    let c := (2 : ℂ)⁻¹ * (nX m)⁻¹ * ((2 : ℂ)⁻¹ * (nX m)⁻¹) * ((-1 : ℂ) ^ u.val * tPhase) *
      (if v = 0 then 1 else (-1 : ℂ) ^ w.val * Complex.I)
    refine ⟨_, phase_branch h enc clean z (u + w + v) c _ ?_⟩
    intro α β
    rw [← Matrix.mulVec_mulVec]
    exact teleOp_T_corrected _ α β u v w

end Gadget

end LatticeSurgery.Seam.Parallel.Register
