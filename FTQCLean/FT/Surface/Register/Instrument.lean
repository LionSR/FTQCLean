/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Register.Parallel.Memory
import FTQCLean.FT.Surface.Register.Parallel.Supply

/-!
# Physical and ideal instruments for a register instruction

Each instrument is trace preserving on the entire register. The controller
sees one decoded bit, or zero for a deterministic gate. On good data all
physical branches stay in the code, and the expectation of every
homogeneous continuation equals the ideal one.
-/

open Finset Matrix SurfaceComputation PatchRegister

namespace LatticeSurgery.Seam.Parallel.Register

variable {n m : ℕ}

/-- A normalized instrument with a private detailed record and one public bit. -/
structure Instrument (n m : ℕ) where
  Record : Type
  [finite : Fintype Record]
  op : Record → Matrix (SurfReg n m) (SurfReg n m) ℂ
  bit : Record → F2
  tp : Kraus.IsTP op

attribute [instance] Instrument.finite

namespace Instrument

noncomputable def eval (K : Instrument n m) (C : F2 → (SurfReg n m → ℂ) → ℝ)
    (ψ : SurfReg n m → ℂ) : ℝ := ∑ r, C (K.bit r) (K.op r *ᵥ ψ)

theorem total {Y : Type} [Fintype Y] (K : Instrument n m)
    (C : F2 → (SurfReg n m → ℂ) → Y → ℝ)
    (tot : ∀ b ψ, ∑ y, C b ψ y = mass ψ) (ψ : SurfReg n m → ℂ) :
    ∑ y, K.eval (fun b φ => C b φ y) ψ = mass ψ := by
  unfold eval
  rw [sum_comm]
  exact (sum_congr rfl fun _ _ => tot _ _).trans (mass_tp K.tp ψ)

def Preserves (K : Instrument n m) : Prop :=
  ∀ r, ∀ ψ ∈ surfRegCode n m, K.op r *ᵥ ψ ∈ surfRegCode n m

end Instrument

/-- The data of one reserved site at one value of the global seed. -/
structure Site (m : ℕ) where
  merge : Faults m m
  memory : Memory.Fault m m
  read : Finset (SurfaceQubit m)
  supply : PatchWord m → ℂ

structure Site.Good (s : Site m) : Prop where
  merge : ¬ s.merge.Fails
  memory : ¬ s.memory.Fails
  read : ¬ Readout.Fails (F2.indicator s.read)
  supply : ∀ dst, ∃ c : ℂ, Target.supply s.supply dst = c • Target.ket m dst

/-- A single operation on an arbitrary register. The second patch in
`gate` participates in memory recovery. -/
inductive Act (n : ℕ)
  | merge (g : Pair n)
  | read (i : Fin n) (target : Target)
  | gate (g : Memory.Gate) (i j : Fin n) (ne : i ≠ j)

namespace Act

noncomputable def ideal (m : ℕ) : Act n → Instrument n m
  | .merge g => ⟨F2, g.ideal m, id, g.tp_ideal m⟩
  | .read i dst => ⟨PatchWord m, Readout.ideal i (Target.ket m dst), Readout.rawBit,
      Readout.tp_ideal i (Target.norm m dst)⟩
  | .gate g i _ _ => ⟨Unit, fun _ => g.ideal i m, fun _ => 0, by
      simp [Kraus.IsTP, g.isometry]⟩

noncomputable def actual (s : Site m) : Act n → Instrument n m
  | .merge g => ⟨Record m m, g.actual s.merge, Record.bit, g.tp_actual _⟩
  | .read i dst => ⟨PatchWord m,
      Readout.actual i (Target.supply s.supply dst) (F2.indicator s.read), Readout.decoded,
      Readout.tp_actual i (Target.supply_mass _ _) _⟩
  | .gate g i j h => ⟨Memory.Tape m m, s.memory.applyGate g i j, fun _ => 0,
      s.memory.tp_applyGate g h⟩

theorem ideal_preserves (a : Act n) (m : ℕ) : (a.ideal m).Preserves := by
  cases a with
  | merge g => exact fun b _ h => g.maps b h
  | read i dst => exact fun z _ h => Readout.maps i (Target.mem m dst) z h
  | gate g i j h => exact fun _ _ enc => g.maps i enc

theorem actual_preserves (a : Act n) {s : Site m} (ok : s.Good) :
    (a.actual s).Preserves := by
  cases a with
  | merge g =>
    intro r ψ enc
    obtain ⟨c, hc⟩ := (g.resolves s.merge ok.merge).branch r
    change g.actual s.merge r *ᵥ ψ ∈ _
    rw [hc _ enc]
    exact Submodule.smul_mem _ _ (g.maps _ enc)
  | read i dst =>
    simp only [Instrument.Preserves, actual]
    intro y ψ enc
    obtain ⟨c, hc⟩ := ok.supply dst
    let e := F2.indicator s.read
    change Readout.actual i (Target.supply s.supply dst) e y *ᵥ ψ ∈ _
    rw [show y = y + e + e by rw [add_assoc, F2.vec_add_self, add_zero],
      Readout.actual_eq, hc]
    exact Readout.maps i (Submodule.smul_mem _ _ (Target.mem m dst)) _ enc
  | gate g i j h =>
    simp only [Instrument.Preserves, actual]
    intro r ψ enc
    obtain ⟨c, hc⟩ := (s.memory.resolves h ok.memory).branch r
    change s.memory.applyGate g i j r *ᵥ ψ ∈ _
    rw [Memory.Fault.applyGate, ← Matrix.mulVec_mulVec, hc _ (g.maps i enc), Matrix.one_mulVec]
    exact Submodule.smul_mem _ _ (g.maps i enc)

theorem continuation (a : Act n) {s : Site m} (ok : s.Good)
    (C : F2 → (SurfReg n m → ℂ) → ℝ)
    (scales : ∀ b (c : ℂ) ψ, C b (c • ψ) = Complex.normSq c * C b ψ)
    {ψ : SurfReg n m → ℂ} (enc : ψ ∈ surfRegCode n m) :
    (a.actual s).eval C ψ = (a.ideal m).eval C ψ := by
  cases a with
  | merge g => exact (g.resolves s.merge ok.merge).continuation C scales enc
  | read i dst =>
    exact Readout.continuation i (Target.supply_mass s.supply dst)
      (Target.norm m dst) (ok.supply dst) ok.read C scales enc
  | gate g i j h =>
    change ∑ r, C 0 (s.memory.applyGate g i j r *ᵥ ψ) = ∑ _ : Unit, C 0 (g.ideal i m *ᵥ ψ)
    simp only [Memory.Fault.applyGate, ← Matrix.mulVec_mulVec]
    simpa only [Matrix.one_mulVec] using
      (s.memory.resolves h ok.memory).continuation (fun _ => C 0)
        (fun _ => scales 0) (g.maps i enc)

end Act

end LatticeSurgery.Seam.Parallel.Register
