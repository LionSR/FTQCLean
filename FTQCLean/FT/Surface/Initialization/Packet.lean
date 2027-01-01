/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Initialization.Prepare
import FTQCLean.FT.Surface.Live.Scanned.Phase

/-!
# The actual private probability law for a block

Use the unnormalized output to compute the weight of each tape.
On every positive-weight tape the normalized vector has the same
ray as the predicted residual. A zero vector has zero weight.
Its default value is a product state.
-/

open Finset Matrix SurfaceComputation

namespace LatticeSurgery.Seam.Parallel.Initialization

open Register.Factory
open Bell (pa Mask)

theorem reverse {V : Type} [MulAction ℂ V] {x y : V} (h : Scanned.Phase x y) :
    Scanned.Phase y x := by
  obtain ⟨c, hc, rfl⟩ := h
  have ne : c ≠ 0 := fun e => by simp [e] at hc
  exact ⟨c⁻¹, by simp [hc], (inv_smul_smul₀ ne _).symm⟩

theorem chain {V : Type} [MulAction ℂ V] {x y z : V}
    (h : Scanned.Phase x y) (k : Scanned.Phase y z) : Scanned.Phase x z := by
  obtain ⟨a, ha, rfl⟩ := h
  obtain ⟨b, hb, rfl⟩ := k
  exact ⟨b * a, by simp [ha, hb], smul_smul ..⟩

theorem unit_phase {I : Type} [Fintype I] {x y : I → ℂ} (hx : mass x = 1) (hy : mass y = 1)
    (h : ∃ c : ℂ, x = c • y) : Scanned.Phase x y := by
  obtain ⟨c, rfl⟩ := h
  exact reverse ⟨c, by simpa only [mass_smul, hy, mul_one] using hx, rfl⟩

structure Block (P : Type) [Fintype P] [DecidableEq P] where
  ket : (P → F2) → ℂ
  unit : mass ket = 1

namespace Block

variable {P : Type} [Fintype P] [DecidableEq P]

open scoped Classical in
noncomputable def pack (v : (P → F2) → ℂ) : Block P :=
  if h : v = 0 then ⟨Patch.product false P, Patch.start false P⟩
  else ⟨Relay.Strip.unitKet v, Relay.Strip.unit_mass h⟩

theorem ray {v w : (P → F2) → ℂ} (ne : v ≠ 0) (unit : mass w = 1)
    (eq : ∃ c : ℂ, v = c • w) : Scanned.Phase (pack v).ket w := by
  obtain ⟨c, e⟩ := eq
  refine unit_phase (pack v).unit unit ⟨Relay.Strip.factor v * c, ?_⟩
  rw [pack, dite_eq_right ne]
  exact (congrArg (Relay.Strip.factor v • ·) e).trans (smul_smul ..)

end Block

namespace Patch

variable {P X Z : Type} [Fintype P] [DecidableEq P] [Fintype X] [DecidableEq X]
  [Fintype Z] [DecidableEq Z] (B : Patch P X Z) (plus : Bool)

variable (f : Pulse P X Z)

noncomputable def sample : Draw (Block P) where
  Tape := Tape P X Z
  weight r := mass (B.prepare plus f r)
  value r := Block.pack (B.prepare plus f r)
  nonneg _ := mass_nonneg _
  total := B.total plus f

theorem sampled :
    (B.sample plus f).Ensures (fun u => Scanned.Phase u.ket (B.displaced plus f)) := by
  intro r hr
  exact Block.ray (fun e => hr.ne (by change 0 = mass (B.prepare plus f _); simp [e]))
    (B.displaced_mass plus f) (B.pure plus f r)

end Patch

end LatticeSurgery.Seam.Parallel.Initialization
