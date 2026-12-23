/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Compiler.FinitePrecision.Relabel

/-!
# Projective synthesis on finite integer descriptions

A target is represented by the entries of any determinant-one
representative. Addresses are fixed for the entire gate family.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.FinitePrecision

noncomputable section

variable {E : Type} [Fintype E] [DecidableEq E] {m d k : ℕ}

local notation "Mat" => Matrix E E ℂ
local notation "Un" => Matrix.unitaryGroup E ℂ
local notation "SU" => Matrix.specialUnitaryGroup (Fin d) ℂ
local notation "FMat" => Matrix (Fin d) (Fin d) ℂ

open scoped Matrix.Norms.L2Operator
open SolovayKitaev PolynomialDensity

variable {S : Set (Matrix.unitaryGroup E ℂ)} {e : Fin d ≃ E}
    {g : Fin m → Matrix.specialUnitaryGroup (Fin d) ℂ} {q : Data (Fin m) d}
    {A : Fin m → Matrix.unitaryGroup E ℂ} {on : Fin m → Bool}

def ValidFor (q : Data (Fin m) d) (e : Fin d ≃ E) (g : Fin m → SU)
    (V : Un) (p : Tape m d) :=
  ∃ (U : SU) (μ : ℂ), ‖μ‖ = 1 ∧ μ • U.val = (relabel e V).val ∧ Valid q g U p

theorem valid_for [Nonempty E] (q : Data (Fin m) d) (e : Fin d ≃ E)
    (g : Fin m → SU) (V : Un) (k : ℕ) : ∃ p : Tape m d, p.1 = k ∧ ValidFor q e g V p := by
  let : Nonempty (Fin d) := Nonempty.map e.symm inferInstance
  obtain ⟨μ, hμ, hV⟩ := exists_phase_mem_specialUnitaryGroup (relabel e V)
  let U : Matrix.specialUnitaryGroup (Fin d) ℂ := ⟨_, hV⟩
  have hm : μ ≠ 0 := fun h => by simp [h] at hμ
  refine ⟨describe q g U k, rfl, U, μ, hμ, ?_, describe_valid _ _ _ _⟩
  exact smul_inv_smul₀ hm _

theorem emit_length (hq : Ready q g) (A : Fin m → Un) (on : Fin m → Bool) (p : Tape m d) :
    ((emit q on p).map A).length ≤ q.baseline * (p.1 + 1) ^ (3 * q.fan + 1) := by
  rw [List.length_map]
  exact (clean_length _ _).trans (hq.machine_length p)

theorem Addresses.correct (ha : Addresses S e g A on) (hq : Ready q g) {V : Un}
    {p : Tape m d} (hp : ValidFor q e g V p) :
    ∃ z : ℂ, ‖z‖ = 1 ∧
      ‖z • ((emit q on p).map A).prod.val - V.val‖ < radius p.1 := by
  obtain ⟨U, μ, hμ, hU, hp⟩ := hp
  obtain ⟨z, hz, he⟩ := ha.phase (machine q p)
  refine ⟨μ * z, by rw [norm_mul, hμ, hz, one_mul], ?_⟩
  rw [← relabel_norm e, ← hU, ← smul_smul, emit, ← he, ← smul_sub,
    norm_smul, hμ, one_mul]
  exact hq.machine_error hp

end

end FTQCLean.AharonovBenOr.FinitePrecision
