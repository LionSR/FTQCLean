/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Factory.Process
import FTQCLean.FT.Surface.Factory.Distillation.Injection

/-!
# Running Clifford subroutines inside a factory

A device reserves one register instruction. Its built-in supply for
T is zero. The only T inputs used in the round are supplied explicitly
by the fifteen child processes. The guard on a compiled subroutine
excludes a request for a fresh T at every possible feedback outcome.
-/

open Finset Matrix SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory

open Logical

variable {n m l : ℕ}

/-- Private fault data available at one instruction of a factory. -/
structure Device (m : ℕ) where
  merge : Faults m m
  memory : Memory.Fault m m
  flips : Finset (SurfaceQubit m)

namespace Device

def site (d : Device m) (p : Patch m) : Site m := ⟨d.merge, d.memory, d.flips, p.ket⟩

noncomputable def plain (d : Device m) : Site m := d.site (resetZero m)

def Bad (d : Device m) : Prop :=
  d.merge.Fails ∨ d.memory.Fails ∨ Readout.Fails (F2.indicator d.flips)

def Clifford : Act n → Prop
  | .read _ dst => dst ≠ .t
  | _ => True

noncomputable def act (d : Device m) (a : Act n) : Run n m F2 :=
  liftInstrument (a.actual d.plain)

theorem actual_read (i : Fin n) {φ : PatchWord m → ℂ} {e : PatchWord m}
    (ok : ¬ Readout.Fails e) (y : PatchWord m)
    {ψ : SurfReg n m → ℂ} (enc : ψ ∈ surfRegCode n m) :
    Readout.actual i φ e y *ᵥ ψ = Readout.ideal i φ (Readout.decoded y • surfaceXLog m) *ᵥ ψ ∨
      Readout.actual i φ e y *ᵥ ψ = 0 := by
  obtain ⟨z, rfl⟩ := (Equiv.addRight e).surjective y
  change Readout.actual i φ e (z + e) *ᵥ ψ =
    Readout.ideal i φ (Readout.decoded (z + e) • surfaceXLog m) *ᵥ ψ ∨
    Readout.actual i φ e (z + e) *ᵥ ψ = 0
  rw [Readout.actual_eq]
  by_cases hz : z ∈ (surfaceCode m).C_Z.dual
  · left
    rw [Readout.decoded_eq ok hz, Readout.ideal_representative enc _ _ hz]
  · exact Or.inr (Readout.off_support i φ hz enc)

/-- Simulate a single physical instruction on the code. -/
theorem branch {d : Device m} (ok : ¬ d.Bad) (a : Act n) (free : Clifford a)
    {ψ : SurfReg n m → ℂ} (enc : ψ ∈ surfRegCode n m) (r : (d.act a).Tape) :
    (d.act a).run ψ r = 0 ∨ ∃ (q : (a.ideal m).Record) (c : ℂ),
      (d.act a).value r = (a.ideal m).bit q ∧
        (d.act a).run ψ r = c • ((a.ideal m).op q *ᵥ ψ) := by
  simp only [Bad, not_or] at ok
  cases a with
  | merge g =>
    obtain ⟨c, hc⟩ := (g.resolves d.merge ok.1).branch r
    exact Or.inr ⟨Record.bit r, c, rfl, hc _ enc⟩
  | gate g i j h =>
    change Memory.Tape m m at r
    obtain ⟨c, hc⟩ := (d.memory.resolves h ok.2.1).branch r
    refine Or.inr ⟨(), c, rfl, ?_⟩
    change d.memory.applyGate g i j r *ᵥ ψ = c • (g.ideal i m *ᵥ ψ)
    rw [Memory.Fault.applyGate, ← Matrix.mulVec_mulVec, hc _ (g.maps i enc), Matrix.one_mulVec]
  | read i dst =>
    change PatchWord m at r
    have hs : Target.supply d.plain.supply dst = Target.ket m dst := by
      cases dst with
      | zero | plus | y => rfl
      | t => exact (free rfl).elim
    let e := F2.indicator d.flips
    change Readout.actual i (Target.supply d.plain.supply dst) e r *ᵥ ψ = 0 ∨ _
    have h := actual_read (φ := Target.ket m dst) i ok.2.2 r enc
    rcases h with hr | hr
    · let z := Readout.decoded r • surfaceXLog m
      refine Or.inr ⟨z, 1, ?_, ?_⟩
      · change Readout.decoded r = Readout.rawBit z
        rw [Readout.rawBit, dotProduct_comm, smul_dotProduct,
          surfaceXLog_dotProduct_surfaceZLogRight, smul_eq_mul, mul_one]
      · change Readout.actual i (Target.supply d.plain.supply dst) e r *ᵥ ψ =
          (1 : ℂ) • (Readout.ideal i (Target.ket m dst) z *ᵥ ψ)
        rw [hs, one_smul]
        exact hr
    · left
      rw [hs]
      exact hr

def Free : {l : ℕ} → Gadget n l → Prop
  | _, .halt => True
  | _, .step a next => Clifford a ∧ ∀ b, Free (next b)

end Device

end LatticeSurgery.Seam.Parallel.Register.Factory
