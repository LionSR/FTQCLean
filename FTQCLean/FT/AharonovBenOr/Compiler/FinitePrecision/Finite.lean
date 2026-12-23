/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Compiler.FinitePrecision.ValidTape
import FTQCLean.FT.AharonovBenOr.Compiler.FinitePrecision.Machine

/-!
# Solovay–Kitaev on finite integer input

The stored program is fixed before any requested precision or
target is given. The error guarantee holds for all valid tapes,
including noncanonical encodings of their signed coordinates.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.FinitePrecision

noncomputable section

open scoped Matrix.Norms.L2Operator
open SolovayKitaev

variable {d n j k a b c m : ℕ} {Γ : Type}

local notation "N" => Fin d
local notation "Mat" => Matrix (Fin d) (Fin d) ℂ
local notation "SU" => Matrix.specialUnitaryGroup (Fin d) ℂ

variable {g : Fin m → Matrix.specialUnitaryGroup (Fin d) ℂ}
  {q : Data (Fin m) d} {U : Matrix.specialUnitaryGroup (Fin d) ℂ} {p : Tape m d}

theorem Ready.machine_error (hq : Ready q g) (hp : Valid q g U p) :
    ‖(run g (machine q p)).val - U.val‖ < radius p.1 := by
  obtain ⟨x, y, hx, hy, h₁, h₂⟩ := hp.extend
  rw [machine, Data.compile_agree hq.offset.pos h₁ h₂ le_rfl]
  exact hq.strict hx hy _

theorem Ready.machine_length (hq : Ready q g) (p : Tape m d) :
    (machine q p).length ≤ q.baseline * (p.1 + 1) ^ (3 * q.fan + 1) := by
  rw [← Data.size_eq]
  exact Data.short_output hq.offset.pos _ _ _

theorem finite_synthesis (hr : IsInvClosed (Set.range g))
    (hd : Dense (Subgroup.closure (Set.range g) : Set SU)) :
    ∃ q : Data (Fin m) d, Primrec (machine q) ∧
      (∀ (U : SU) (k : ℕ), ∃ p : Tape m d, p.1 = k ∧ Valid q g U p) ∧
      (∀ (U : SU) p, Valid q g U p → ‖(run g (machine q p)).val - U.val‖ < radius p.1) ∧
      ∀ p, (machine q p).length ≤ q.baseline * (p.1 + 1) ^ (3 * q.fan + 1) := by
  obtain ⟨q, hq⟩ := ready_of_dense hr hd
  exact ⟨q, Effective.machine_primrec _, fun U k => ⟨describe q g U k, rfl, describe_valid q g U k⟩,
    fun _ _ hp => hq.machine_error hp, hq.machine_length⟩

end

end FTQCLean.AharonovBenOr.FinitePrecision
