/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.BitMachine.Time
import FTQCLean.FT.AharonovBenOr.Compiler.FinitePrecision.Universal

/-!
# A finite-description form of Theorem 8, with a Turing running time

The accuracy metric quotients global phase as in Definition 19.
The universal set determines one fixed program. The input must
describe both its finite address book and the target to the
specified precision.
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

open Turing BitTime

theorem theorem8_described [Nonempty E] (hs : Universal S) (e : Fin d ≃ E) :
    ∃ (m : ℕ) (q : Data (Fin m) d) (g : Fin m → SU)
      (A : Fin m → Un) (on : Fin m → Bool) (M : BitTime.Block) (p : Polynomial ℕ),
      Ready q g ∧ Addresses S e g A on ∧
      Function.Injective (tape m d) ∧ Function.Injective (word m) ∧
      Nonempty (TM2ComputableInPolyTime (tape m d) (word m) (emit q on)) ∧
      (∀ (V : Un) (k : ℕ), ∃ t : Tape m d, t.1 = k ∧ ValidFor q e g V t) ∧
      ∀ (V : Un) t, ValidFor q e g V t →
        Nonempty (TM2OutputsInTime M.bundle (tape m d t)
          (some (word m (emit q on t))) (p.eval t.1)) ∧
        (∀ u ∈ (emit q on t).map A, u ∈ S) ∧
        (emit q on t).length ≤ q.baseline * (t.1 + 1) ^ (3 * q.fan + 1) ∧
        ∃ z : ℂ, ‖z‖ = 1 ∧ ‖z • ((emit q on t).map A).prod.val - V.val‖ < radius t.1 := by
  obtain ⟨m, q, g, A, on, hq, ha⟩ := install hs e
  obtain ⟨M, p, hp⟩ := run_budget hq.offset.pos on
  refine ⟨m, q, g, A, on, M, p, hq, ha, tape_inj _ _, word_inj _,
    compiler_polytime hq.offset.pos on, valid_for _ _ _, fun V t ht =>
      ⟨?_, ha.mem _, (clean_length _ _).trans (hq.machine_length _), ha.correct hq ht⟩⟩
  obtain ⟨U, μ, _, _, ht⟩ := ht
  exact hp t (packet_size ht)

end

end FTQCLean.AharonovBenOr.FinitePrecision
