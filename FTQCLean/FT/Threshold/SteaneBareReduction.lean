/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.SteaneBareProgram
import FTQCLean.FT.Threshold.SteaneFactoryPauliReduction

/-! # One-level Steane simulation on bare qubits

For each original physical seed the coarse program uses the explicitly
projected signed Pauli labels. Coarse histories charge a CNOT once even when
both of its outputs carry a Pauli. The output is the joint computational-basis
measurement of the two bare qubits, with a finite reference traced out. -/

open Finset ExRecWiring Steane713.Ancilla Steane713.Ancilla.FactoryHistory
open Steane713.Syndrome.Wiring Steane713.Syndrome.PauliHistory

namespace Steane713.Syndrome.Bare

variable {E Ref : Type*} [DecidableEq E] {n : ℕ} [Fintype Ref]
variable (s : Schedule E n) (l : Resident s)

def program (P : Fin n → Bool → Label) : List Gate :=
  (List.finRange n).map fun i => match s.ports i with
    | .hadamard a _ => .h (l.bank a) (P i (l.bank a))
    | .cnot .. => .cx (P i false) (P i true)

private theorem lower_coarse (N : Fin n → Bool → Normal) :
    (coarse s l N).map lower = program s l (fun i b => project (N i b)) := by
  simp only [coarse, List.map_map, program]
  apply List.map_congr_left
  intro i _
  cases h : s.ports i <;> simp [coarseGate, h, lower]

variable (z : Ref → Bits → ℂ)

noncomputable def born (P : Fin n → Bool → Label) (b : Bits) : ℝ :=
  ∑ t, Complex.normSq (run (program s l P) (z t) b)

variable (hz : ∑ t, ∑ b, Complex.normSq (z t b) = 1)

theorem logical_born (N : Fin n → Bool → Normal) :
    logicalOut decodeZ (encodedInput z hz) (coarse s l N) =
      born s l z (fun i b => project (N i b)) := by
  funext b
  change readout decodeZ (fun t => runLogic _ (pairKet (z t))) b = _
  simp only [program_transfer, lower_coarse]
  exact readout_born _ b

include hz in
private theorem born_prob (P : Fin n → Bool → Label) : IsProbDist (born s l z P) := by
  have eq := logical_born s l z hz (fun i b => lift (P i b))
  simp only [project_lift] at eq
  rw [← eq]
  exact logical_prob ..

noncomputable def model : NoisyCircuit (Fin n) Bits where
  Real B := {P : Fin n → Bool → Label // ∀ i ∉ B, ∀ b, P i b = 1}
  out r := born s l z r.val
  ideal := born s l z 1
  isProbDist_out r := born_prob s l z hz r.val
  isProbDist_ideal := born_prob s l z hz 1
  out_empty r := by
    have eq : r.val = 1 := funext fun i => funext fun b => r.property i (notMem_empty i) b
    rw [eq]

/-- The same hidden variable fixes the coarse Pauli before any output measurement. -/
def labels (Φ : Finset (Wiring.Site E n)) (h : LayoutHistory E n) (i : Fin n) (b : Bool) : Label :=
  project (WaitHistory.normals s l Φ h.normalized i b)

theorem off_flag {Φ : Finset (Wiring.Site E n)} (h : LayoutHistory E n) {i : Fin n}
    (hi : i ∉ bad s.wire Φ) (b : Bool) : labels s l Φ h i b = 1 := by
  simp [labels, WaitHistory.good_normal s l h.normalized hi b]

variable [Fintype E]

theorem physical_born {Φ : Finset (Wiring.Site E n)} {h : LayoutHistory E n} (inside : h.path ⊆ Φ) :
    WaitHistory.distribution (WaitHistory.assembly s l h.compile) decodeZ (encodedInput z hz) =
      born s l z (labels s l Φ h) :=
  (all_output s l decodeZ (encodedInput z hz) inside).trans (logical_born s l z hz _)

variable {I : Type*} [Fintype I]
variable (ν : AdvNoise (allModel s l decodeZ (encodedInput z hz)) I)

/-- Explicit image of the seed law. In particular the realization field uses the
calculated labels even if some other Pauli would give the same histogram. -/
noncomputable def noise : AdvNoise (model s l z hz) I where
  w := ν.w
  w_nonneg := ν.w_nonneg
  w_sum := ν.w_sum
  path i := bad s.wire (ν.path i)
  real i := ⟨labels s l (ν.path i) (ν.real i).val, fun _ hi => off_flag s l _ hi⟩
  rate := (allReduction s l decodeZ (encodedInput z hz)).rate ν.rate
  sum_superset_le := (allReduction s l decodeZ (encodedInput z hz)).sum_bad_superset_le ν

theorem noise_output : (noise s l z hz ν).out = ν.out := by
  funext b
  apply sum_congr rfl
  intro i _
  exact congrArg (ν.w i * ·) (congrFun (physical_born s l z hz (ν.real i).property).symm b)

theorem noise_rate {q : ℝ} (rate : ∀ a, ν.rate a ≤ q) (i : Fin n) :
    (noise s l z hz ν).rate i ≤ (s.ports i).pairs * q ^ 2 :=
  (all_history s l decodeZ (encodedInput z hz) ν rate).2.2.2 i

end Steane713.Syndrome.Bare
