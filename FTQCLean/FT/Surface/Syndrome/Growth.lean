/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Syndrome.Memory

/-!
# Physical extraction during code growth

Growth uses the opposite Pauli order from two-patch memory. This costs
one more sign per round. The two recorded projectors commute by the CSS
identity, including on the first random values of the new checks.
-/

open Finset Matrix ManyBody QuantumCircuit
open HGP.OpenPatch (Qubit)
open ZFrame SurfaceComputation
open LatticeSurgery.Seam.Persistent (shift)
open Toric.Extraction (sign_add)

namespace LatticeSurgery.Seam.Parallel.Memory.Extraction

open LatticeSurgery.Seam.Parallel.Register.Factory
open CodeGrowth SurfaceGrowth

def rectRound (a b : ℕ) : Round (Qubit a b) (RZ a b) (RX a b) where
  sz := ⟨HZ a b, HZ_rowWeightLe a b, HZ_colWeightLe a b⟩
  sx := ⟨HX a b, HX_rowWeightLe a b, HX_colWeightLe a b⟩

namespace Round

variable {P Z X : Type} [Fintype P] [Fintype Z] [Fintype X]
variable [DecidableEq P] [DecidableEq Z] [DecidableEq X]

variable {T : ℕ} (R : Round P Z X) (f : Ledger P Z X T) (G : Growth P X Z)

noncomputable def growthSign (i : Fin (T + 1)) : F2 :=
  R.phase (atRound f i) + R.dataZ (atRound f i) ⬝ᵥ R.dataX (atRound f i)

theorem growth_record (hz : R.sz.check = G.HZ) (hx : R.sx.check = G.HX)
    (i : Fin (T + 1)) (r : Expansion.Reports X Z T) :
    R.record (atRound f i) (r i).1 (r i).2 = F2.sign ℂ (R.growthSign f i) •
      G.round (R.xHistory f) (R.zHistory f) (fun j => (r j).1) (fun j => (r j).2) i := by
  rw [record_eq, hz, hx, CodeGrowth.zph_mul_shift, Matrix.mul_smul, Matrix.mul_smul, smul_smul,
    ← sign_add, Growth.round, x_data, z_data, z_report, x_report, M, zMeas_mul_xMeas G.orth,
    Matrix.mul_assoc]
  rfl

theorem growth_through (hz : R.sz.check = G.HZ) (hx : R.sx.check = G.HX)
    (i : Fin (T + 1)) (r : Expansion.Reports X Z T) :
    R.run f r i = F2.sign ℂ (totalPhase (R.growthSign f) i) •
      G.rounds (R.xHistory f) (R.zHistory f) (fun j => (r j).1) (fun j => (r j).2) i := by
  induction i using Fin.induction with
  | zero =>
    simp only [run, Fin.induction_zero, totalPhase, Growth.rounds]
    exact R.growth_record f G hz hx 0 r
  | succ j ih =>
    simp only [run, Fin.induction_succ, totalPhase, Growth.rounds] at ih ⊢
    rw [R.growth_record f G hz hx, ih, Matrix.smul_mul, Matrix.mul_smul, smul_smul, sign_add]

variable (dx : Decoder (prob G.HZ G.oldZ G.zL T)) (dz : Decoder (prob G.HX G.oldX G.xL T))

/-- Physical repeated extraction, terminal wait, ideal joint readout and gauge correction. -/
noncomputable def growth (r : Expansion.Tape X Z T) :=
  W (corr G.HZ G.oldZ G.zL G.gZ dx (fun j => (r.1 j).1) r.2.1)
      (corr G.HX G.oldX G.xL G.gX dz (fun j => (r.1 j).2) r.2.2) *
    (M G.HZ G.HX r.2.1 r.2.2 * (W (fun q => (finalMark f q).1) (fun q => (finalMark f q).2) *
      R.run f r.1 (Fin.last T)))

theorem growth_eq (hz : R.sz.check = G.HZ) (hx : R.sx.check = G.HX) :
    Represents (R.growth f G dx dz) (Expansion.op G (R.xHistory f) (R.zHistory f) dx dz) := by
  refine ⟨totalPhase (R.growthSign f) (Fin.last T), fun r => ?_⟩
  rw [growth, R.growth_through f G hz hx, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul,
    Expansion.op, Growth.kraus, x_end, z_end]

end Round

end LatticeSurgery.Seam.Parallel.Memory.Extraction
