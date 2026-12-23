/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Target.ActiveMass

/-!
# An inhabited family at every active address

An omitted gate has a single identity Kraus operator on its declared
ports. A defective initializer may emit a fixed symbol instead.
These replacements exist even at cuts with dependent local dimensions.
-/

open Matrix Finset

namespace FTQCLean.AharonovBenOr.FactoryMass

open PreparedFactory
open FactoryGateIndex (Tick GateReplacement HeadInput)
open FactoryNativeRecovery (ActiveLocation ActiveReplacement)
open RecoveryComplementaryActiveCoverage (Cut)
open PreparedFactory.Schedule (HeadGate)

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] (p : ℕ) [Fact p.Prime] {k : ℕ}

theorem MatrixTP.singleton {X : Type} [Fintype X] [DecidableEq X] :
    MatrixTP (fun _ : Unit => (1 : Matrix X X ℂ)) := by
  change ∑ _ : Unit, (1 : Matrix X X ℂ)ᴴ * 1 = 1
  simp

theorem ket_singleton (a : ZMod p) : KetTP p (fun _ : Unit => Pi.single a 1) := by
  let V := Matrix.of fun x (_ : PUnit) => (Pi.single a (1 : ℂ)) x
  change ∑ _ : Unit, Vᴴ * V = 1
  rw [Fintype.sum_unique]
  ext i j
  simp [V, Matrix.mul_apply, Pi.single_apply, Subsingleton.elim i j]

theorem head_omit (g : HeadGate) :
    ∃ M : Unit → Matrix (HeadInput p g) (HeadInput p g) ℂ, ForwardTP p g M := by
  cases g with
  | sum12 | sum34 =>
    exact ⟨fun _ => (1 : Matrix (ZMod p × ZMod p) (ZMod p × ZMod p) ℂ),
      MatrixTP.singleton (X := ZMod p × ZMod p)⟩
  | firstFourier | thirdFourier =>
    exact ⟨fun _ => (1 : Matrix (ZMod p) (ZMod p) ℂ), MatrixTP.singleton (X := ZMod p)⟩

theorem port_omit (v : Finset I) :
    ∃ M : Unit → {K : Matrix (I → ZMod p) (I → ZMod p) ℂ //
      K ∈ ManyBody.supportedOperators (fun _ : I => ZMod p) v},
      MatrixTP (fun j => (M j).val) :=
  ⟨fun _ => ⟨1, one_mem _⟩, MatrixTP.singleton⟩

variable (α : I → ZMod p) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) (e : Fin k ↪ I)

set_option maxHeartbeats 650000 in
-- Each constructor specializes a different support subtype of the port matrix.
theorem gate_omit (g : Tick p α ha h₀ e) :
    ∃ M : Unit → GateReplacement p g, GateTP p α ha h₀ e g M := by
  cases g with
  | seed _ _ | inverse _ =>
    exact ⟨fun _ => (1 : Matrix (ZMod p) (ZMod p) ℂ), MatrixTP.singleton (X := ZMod p)⟩
  | fill b i =>
    let g := (FactoryResourceCoverage.Fill p α ha h₀ e)[i.val]
    exact ⟨fun _ => (1 : Matrix (Ports p g.ports) (Ports p g.ports) ℂ),
      MatrixTP.singleton (X := Ports p g.ports)⟩
  | forward i => exact head_omit p (FactoryForwardClock.schedule I)[i.val].2
  | privateProgram i =>
    rcases i with (i | i) | (i | i)
    · exact port_omit p (FactoryInitialization.copyGate p
        (PrivateRejectionFlags.visits I)[i.val]).ports
    · exact port_omit p (i.activeGate p _).addressed.ports
    · exact port_omit p (FactoryInitialization.copyGate p
        (PairedReplacement.visits I)[i.val]).ports
    · exact port_omit p (i.activeGate p _ _).addressed.ports
  | coupling i => exact port_omit p ((i.activeGate _).addressed p).ports
  | selection i => exact port_omit p (FactorySelectionCoverage.gates (I := I) p)[i.val].ports

theorem active_omit (s : ActiveLocation p α ha h₀ e) (a : ZMod p) :
    ∃ M : Unit → ActiveReplacement p s, ActiveTP p α ha h₀ e s M := by
  rcases s with g | l | t
  · exact gate_omit p α ha h₀ e g
  · exact ⟨_, ket_singleton p a⟩
  · exact ⟨fun _ => (1 : Matrix (ZMod p) (ZMod p) ℂ), MatrixTP.singleton (X := ZMod p)⟩

theorem cut_omit (c : Cut p α ha h₀ e) (a : ZMod p) :
    ∃ M : Unit → c.Replacement p, CutTP p α ha h₀ e c M := by
  cases c with
  | early q => exact active_omit p α ha h₀ e q.active a
  | birth q => exact ⟨_, ket_singleton p a⟩
  | terminal q =>
    exact ⟨fun _ => (1 : Matrix (ZMod p) (ZMod p) ℂ), MatrixTP.singleton (X := ZMod p)⟩
  | program t => cases t <;> exact ⟨fun _ => ⟨1, one_mem _⟩, MatrixTP.singleton⟩
  | selection t => exact ⟨fun _ => ⟨1, one_mem _⟩, MatrixTP.singleton⟩

end

end FTQCLean.AharonovBenOr.FactoryMass

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]
  (f : PolynomialFrame I p) (b : Bool)

def omitActive (i : f.Active b) (a : ZMod p) : f.ActiveDevice b i :=
  let h := FactoryMass.cut_omit p f.points f.inj f.nz (f.seeds b) (f.asCut b i) a
  ⟨Unit, h.choose, h.choose_spec⟩

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
