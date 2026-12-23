/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Compiler.FinitePrecision.Projective

/-!
# A fixed synthesis program for every projectively universal family

The program returns a list of finite addresses. The family
may be infinite, since the finite seed restricts its vocabulary.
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

theorem projective_synthesis [Nonempty E] (hs : Universal S) (e : Fin d ≃ E) :
    ∃ (m : ℕ) (q : Data (Fin m) d) (g : Fin m → SU)
      (A : Fin m → Un) (on : Fin m → Bool),
      Ready q g ∧ Addresses S e g A on ∧ Primrec (emit q on) ∧
      (∀ (V : Un) (k : ℕ), ∃ p : Tape m d, p.1 = k ∧ ValidFor q e g V p) ∧
      (∀ p, ∀ u ∈ (emit q on p).map A, u ∈ S) ∧
      (∀ p, ((emit q on p).map A).length ≤ q.baseline * (p.1 + 1) ^ (3 * q.fan + 1)) ∧
      ∀ (V : Un) p, ValidFor q e g V p →
        ∃ z : ℂ, ‖z‖ = 1 ∧ ‖z • ((emit q on p).map A).prod.val - V.val‖ < radius p.1 := by
  obtain ⟨m, q, g, A, on, hq, ha⟩ := install hs e
  exact ⟨m, q, g, A, on, hq, ha, emit_primrec q on, valid_for q e g,
    fun p => ha.mem (machine q p), emit_length hq A on, fun _ _ hp => ha.correct hq hp⟩

end

end FTQCLean.AharonovBenOr.FinitePrecision
