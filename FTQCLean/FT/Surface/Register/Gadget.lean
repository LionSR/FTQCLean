/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Register.Controller

/-!
# Compiling a deterministic gate with private feedback

A gadget may use every decoded bit in its internal controller. It returns
only the resulting register to a fixed continuation. If every detailed
branch lands on the target ray, and that target has the original mass,
trace preservation fixes the sum of the branch weights. No such argument
is used to discard an outcome consumed by the outer controller.
-/

open Finset Matrix SurfaceComputation PatchRegister

namespace LatticeSurgery.Seam.Parallel.Register

variable {n m : ℕ}
variable {s k l : ℕ} {Y : Type}

/-- A clean work patch. Reading and resetting it to zero changes only the amplitude. -/
def Clean (i : Fin n) (ψ : SurfReg n m → ℂ) : Prop :=
  ∀ z, Readout.ideal i (Target.ket m .zero) z *ᵥ ψ = Target.ket m .zero z • ψ

theorem mass_isometry {X : Type} [Fintype X] [DecidableEq X] {U : Matrix X X ℂ}
    (h : Uᴴ * U = 1) (ψ : X → ℂ) : mass (U *ᵥ ψ) = mass ψ := by
  apply Complex.ofReal_injective
  rw [mass_complex, mass_complex, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec, h, Matrix.one_mulVec]

namespace Controller

def extend (l : ℕ) : {k : ℕ} → Controller n s Y k → Controller n s Y (l + k)
  | _, .output y => .output y
  | _, .step c a next => .step c a (fun b => (next b).extend l)

def pad (P : Controller n s Y k) (l : ℕ) : Controller n s Y (k + l) :=
  (Nat.add_comm l k) ▸ P.extend l

variable [DecidableEq Y]

theorem ideal_output (y z : Y) (ψ : SurfReg n m → ℂ) :
    (output (n := n) (s := s) (k := k) y).ideal ψ z = if z = y then mass ψ else 0 := by
  rw [ideal, eval]

theorem ideal_step (c : Fin s) (a : Act n) (next : F2 → Controller n s Y k)
    (ψ : SurfReg n m → ℂ) (y : Y) :
    (step c a next).ideal ψ y =
      (a.ideal m).eval (fun b φ => (next b).ideal φ y) ψ := by
  rw [ideal, eval]
  rfl

theorem ideal_zero (P : Controller n s Y k) (y : Y) :
    P.ideal (0 : SurfReg n m → ℂ) y = 0 := by
  simpa using P.ideal_smul 0 (0 : SurfReg n m → ℂ) y

theorem ideal_extend (P : Controller n s Y k) (l : ℕ) (ψ : SurfReg n m → ℂ) (y : Y) :
    (P.extend l).ideal ψ y = P.ideal ψ y := by
  induction P generalizing ψ with
  | output z => rw [extend, ideal_output, ideal_output]
  | step c a next ih => simp only [extend, ideal_step, Instrument.eval, ih]

theorem ideal_cast {k' : ℕ} (e : k = k') (P : Controller n s Y k) (ψ : SurfReg n m → ℂ)
    (y : Y) : (e ▸ P : Controller n s Y k').ideal ψ y = P.ideal ψ y := by
  subst k'
  rfl

theorem ideal_pad (P : Controller n s Y k) (l : ℕ) (ψ : SurfReg n m → ℂ) (y : Y) :
    (P.pad l).ideal ψ y = P.ideal ψ y := by
  rw [pad, ideal_cast, ideal_extend]

end Controller

/-- A private controller with at most `l` instructions before control
returns to the caller. Unused capacity at the end inserts no operation. -/
inductive Gadget (n : ℕ) : ℕ → Type
  | halt {l : ℕ} : Gadget n l
  | step {l : ℕ} (a : Act n) (next : F2 → Gadget n l) : Gadget n (l + 1)

namespace Gadget

def follow (select : Act n → Fin s) (P : Controller n s Y k) :
    {l : ℕ} → Gadget n l → Controller n s Y (k + l)
  | l, .halt => P.pad l
  | _, .step a next => .step (select a) a (fun b => (next b).follow select P)

/-- Every detailed branch is on one ray. Includes the impossible branches. -/
def Lands : {l : ℕ} → Gadget n l → (SurfReg n m → ℂ) → (SurfReg n m → ℂ) → Prop
  | _, .halt, ψ, φ => ∃ c : ℂ, ψ = c • φ
  | _, .step a next, ψ, φ =>
    ∀ r : (a.ideal m).Record, (next ((a.ideal m).bit r)).Lands ((a.ideal m).op r *ᵥ ψ) φ

theorem lands_zero (G : Gadget n l) (φ : SurfReg n m → ℂ) : G.Lands 0 φ := by
  induction G with
  | halt => rw [Lands]; exact ⟨0, (zero_smul ..).symm⟩
  | step a next ih =>
    rw [Lands]
    intro r
    rw [Matrix.mulVec_zero]
    exact ih _

variable {ψ φ : SurfReg n m → ℂ}

theorem gate (g : Memory.Gate) {i j : Fin n} (ne : i ≠ j) (G : Gadget n l)
    (h : G.Lands (g.ideal i m *ᵥ ψ) φ) :
    (step (.gate g i j ne) (fun _ => G)).Lands ψ φ := by
  rw [Lands]
  exact fun _ => h

theorem merge (g : Pair n) (next : F2 → Gadget n l)
    (h : ∀ b, (next b).Lands (g.ideal m b *ᵥ ψ) φ) :
    (step (.merge g) next).Lands ψ φ := by
  rw [Lands]
  exact h

theorem read (i : Fin n) (dst : Target) (next : F2 → Gadget n l)
    (enc : ψ ∈ surfRegCode n m)
    (h : ∀ b, (next b).Lands (Readout.ideal i (Target.ket m dst) (b • surfaceXLog m) *ᵥ ψ) φ) :
    (step (.read i dst) next).Lands ψ φ := by
  rw [Lands]
  change ∀ z : PatchWord m, (next (Readout.rawBit z)).Lands
    (Readout.ideal i (Target.ket m dst) z *ᵥ ψ) φ
  intro z
  by_cases hz : z ∈ (surfaceCode m).C_Z.dual
  · rw [Readout.ideal_representative enc _ _ hz]
    exact h _
  · rw [Readout.off_support _ _ hz enc]
    exact lands_zero _ _

variable [DecidableEq Y] {G : Gadget n l}

theorem follow_weight (select : Act n → Fin s) (P : Controller n s Y k) (y : Y)
    (h : G.Lands ψ φ) :
    (G.follow select P).ideal ψ y * mass φ = P.ideal φ y * mass ψ := by
  induction G generalizing ψ with
  | halt =>
    rw [Lands] at h
    obtain ⟨c, rfl⟩ := h
    rw [follow, Controller.ideal_pad, Controller.ideal_smul, mass_smul]
    ring
  | step a next ih =>
    rw [Lands] at h
    rw [follow, Controller.ideal_step, Instrument.eval, Finset.sum_mul]
    refine Eq.trans (sum_congr rfl fun r _ => ih _ (h r)) ?_
    rw [← Finset.mul_sum, mass_tp (a.ideal m).tp]

theorem follow_eq (select : Act n → Fin s) (P : Controller n s Y k)
    (h : G.Lands ψ φ) (norm : mass φ = mass ψ) :
    (G.follow select P).ideal ψ = P.ideal φ := by
  funext y
  by_cases hz : mass ψ = 0
  · rw [(mass_eq_zero_iff _).mp hz, (mass_eq_zero_iff _).mp (norm.trans hz),
      Controller.ideal_zero, Controller.ideal_zero]
  apply mul_right_cancel₀ hz
  simpa only [norm] using follow_weight select P y h

end Gadget

end LatticeSurgery.Seam.Parallel.Register
