/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Initialization.Residual
import FTQCLean.FT.Surface.Live.Relay.Strip

/-!
# Preparation circuits for square patches and growth strips

The first data entry is the noisy product-state preparation.
The last data pulse applies the correction inferred from the tape,
then incurs its own Pauli mark. The two code families share a ledger
of both native scans. The growth object is used for its CSS matrices
and round identities only.
-/

open Finset Matrix SurfaceComputation
open HGP.OpenPatch (Qubit)

namespace LatticeSurgery.Seam.Parallel.Initialization

open ZFrame CodeGrowth SurfaceGrowth
open LatticeSurgery.Seam.Persistent (shift)
open Register.Factory Memory.Extraction
open Bell (pa Mask)

structure Patch (P X Z : Type) [Fintype P] [DecidableEq P] [Fintype X] [Fintype Z] where
  G : Growth P X Z
  R : Round P Z X
  x : Checks P Z
  z : Checks P X
  scanZ : R.sz.check = G.HZ
  scanX : R.sx.check = G.HX
  dataX : x.H = G.HZ
  dataZ : z.H = G.HX
  lineX : x.line = G.zL
  lineZ : z.line = G.xL

noncomputable def rectangle (a b : ℕ) (h : b ≤ a) (h' : a ≤ b + 1) :
    Patch (Qubit a b) (RX a b) (RZ a b) where
  G := grow₁ (b := b) (le_refl a)
  R := rectRound a b
  x := {
    H := HZ a b
    line := zL a b
    sectionOf := gauge₂ 0
    onto := fun _ => gauge₂_syn _ (by simp)
    count := by simp [Qubit, RZ]; nlinarith
    row := HZ_rowWeightLe a b
    col := HZ_colWeightLe a b
    distance := b + 1
    area := by simp [Qubit]; nlinarith
    protects := protX a b }
  z := {
    H := HX a b
    line := xL a b
    sectionOf := gauge₁ 0
    onto := fun _ => gauge₁_syn _ (by simp)
    count := by simp [Qubit, RX]; nlinarith
    row := HX_rowWeightLe a b
    col := HX_colWeightLe a b
    distance := a + 1
    area := by simp [Qubit]; nlinarith
    protects := protZ a b }
  scanZ := rfl
  scanX := rfl
  dataX := rfl
  dataZ := rfl
  lineX := rfl
  lineZ := rfl

abbrev Pulse (P X Z : Type) [Fintype P] := Ledger P Z X (Fintype.card P)
abbrev Tape (P X Z : Type) [Fintype P] := Expansion.Reports X Z (Fintype.card P)

namespace Patch

variable {P X Z : Type} [Fintype P] [DecidableEq P] [Fintype X] [DecidableEq X]
  [Fintype Z] [DecidableEq Z] (B : Patch P X Z) (plus : Bool)

def raw (P : Type) [Fintype P] : (P → F2) → ℂ :=
  if plus then 1 else Pi.single 0 1

noncomputable def product (P : Type) [Fintype P] [DecidableEq P] :=
  Relay.Strip.unitKet (raw plus P)

noncomputable def goal :=
  if plus then Relay.Strip.plus B.G.toCode else Relay.Strip.zero B.G.toCode

theorem start (P : Type) [Fintype P] [DecidableEq P] : mass (product plus P) = 1 := by
  apply Relay.Strip.unit_mass
  intro h
  have eq := congrFun h 0
  cases plus <;> simp [raw] at eq

omit [DecidableEq Z] in
theorem unit : mass (B.goal plus) = 1 := by
  unfold goal
  have h := Relay.Strip.resets B.G.toCode
  split
  · exact h.1
  exact h.2.1

variable (f : Pulse P X Z)

noncomputable def feed (r : Tape P X Z) : Mask P :=
  (B.x.correction (!plus) (fun i => (r i).1), B.z.correction plus (fun i => (r i).2))

def finalFault : Mask P := (fun p => (finalMark f p).1, fun p => (finalMark f p).2)

noncomputable def op (r : Tape P X Z) :=
  pa (finalFault f) * (pa (B.feed plus r) * B.R.run f r (Fin.last _))

noncomputable def prepare (r : Tape P X Z) := B.op plus f r *ᵥ product plus P

noncomputable def residual : Mask P :=
  (B.x.residual (!plus) (B.R.xHistory f), B.z.residual plus (B.R.zHistory f))

theorem complete : Kraus.IsTP (B.op plus f) := by
  have h : Represents (fun r => B.R.run f r (Fin.last _))
      (fun r => B.G.rounds (B.R.xHistory f) (B.R.zHistory f)
        (fun i => (r i).1) (fun i => (r i).2) (Fin.last _)) :=
    ⟨_, fun r => B.R.growth_through f B.G B.scanZ B.scanX _ r⟩
  apply tp_correct _ (A := fun _ => pa (finalFault f)) (fun _ => Bell.pa_iso _)
  apply tp_correct _ (A := fun r => pa (B.feed plus r)) (fun _ => Bell.pa_iso _)
  apply h.tp
  simp_rw [Expansion.steps]
  exact tp_runPrefix 1 (by simp) _ (Expansion.step_tp _ _ _)

end Patch

end LatticeSurgery.Seam.Parallel.Initialization
