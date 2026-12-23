/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.BitMachine.Timed
import FTQCLean.FT.AharonovBenOr.BitMachine.Obstruction
import FTQCLean.FT.AharonovBenOr.Hardware.Universal.TargetSynthesis

/-!
# Theorem 8 with finite descriptions and a four-stack Turing time bound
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

open Turing BitTime LevelReduction

-- All natural matrix registers use the binary encoding.
example (j : ℕ) : (binary (2 ^ j)).length = 4 * (j + 1) + 1 := by
  rw [binary_length, Nat.size_pow]

example (p : BitTime.Block) (i : p.bundle.K) : Fintype.card (p.bundle.Γ i) = 2 := by
  change Fintype.card Bool = 2
  decide

example (p : BitTime.Block) : Fintype.card p.bundle.K = 4 := by
  change Fintype.card Lane = 4
  decide +kernel

example (q : Data (Fin m) d) (hb : 1 ≤ q.b) (on : Fin m → Bool) :
    Nonempty (TM2ComputableInPolyTime (tape m d) (word m) (emit q on)) :=
  compiler_polytime hb on

example (t u : Tape m d) (h : tape m d t = tape m d u) : t = u := tape_inj _ _ h
example (t u : List (Fin m)) (h : word m t = word m u) : t = u := word_inj _ h

example (hq : Ready q g) (on : Fin m → Bool) :
    ∃ (P : BitTime.Block) (p : Polynomial ℕ), ∀ (U : SU) (t : Tape m d), Valid q g U t →
      Nonempty (TM2OutputsInTime P.bundle (tape m d t)
        (some (word m (emit q on t))) (p.eval t.1)) := by
  obtain ⟨P, p, hp⟩ := run_budget hq.offset.pos on
  exact ⟨P, p, fun _ _ h => hp _ (packet_size h)⟩

example [Nonempty E] (hs : Universal S) :
    ∃ (m : ℕ) (q : Data (Fin m) d) (g : Fin m → SU)
      (A : Fin m → Un) (on : Fin m → Bool) (M : BitTime.Block) (p : Polynomial ℕ),
      Ready q g ∧ Addresses S e g A on ∧
      ∀ (V : Un) (k : ℕ), ∃ t : Tape m d, t.1 = k ∧ ValidFor q e g V t ∧
        Nonempty (TM2OutputsInTime M.bundle (tape m d t)
          (some (word m (emit q on t))) (p.eval k)) ∧
        (∀ u ∈ (emit q on t).map A, u ∈ S) ∧
        (emit q on t).length ≤ q.baseline * (k + 1) ^ (3 * q.fan + 1) ∧
        ∃ z : ℂ, ‖z‖ = 1 ∧ ‖z • ((emit q on t).map A).prod.val - V.val‖ < radius k := by
  obtain ⟨m, q, g, A, on, M, p, hq, ha, _, _, _, hv, hc⟩ := theorem8_described hs e
  refine ⟨m, q, g, A, on, M, p, hq, ha, fun V k => ?_⟩
  obtain ⟨t, rfl, ht⟩ := hv V k
  exact ⟨t, rfl, ht, hc V t ht⟩

-- The circuit consumes exactly the addresses returned by the machine.
example [Nonempty E] {Q : Ports} {G : Alphabet Q} {L : Layout Q E} {w : ℕ}
    (B : Program.Builder G L S w) :
    ∃ (M : BitTime.Block) (p : Polynomial ℕ),
      ∀ (V : Un) (ε : ℝ), 0 < ε →
        ∃ t : Tape B.m B.d, t.1 = Program.request ε ∧ ValidFor B.q B.e B.g V t ∧
          Nonempty (TM2OutputsInTime M.bundle (tape B.m B.d t)
            (some (word B.m (emit B.q B.on t))) (p.eval (Program.request ε))) ∧
          (B.assemble (emit B.q B.on t)).Within w (Program.budget (w * B.charge) B.degree ε) ∧
          Diamond ((B.assemble (emit B.q B.on t)).channel.map -
            (KrausFamily.single V.val).map) ε := by
  obtain ⟨M, p, hp⟩ := B.timed_polytime
  refine ⟨M, p, fun V ε hε => ?_⟩
  obtain ⟨⟨t, ht, hv⟩, hc⟩ := hp V ε hε
  exact ⟨t, ht, hv, hc t ht hv⟩

-- Removing the description input is invalid even if the target permutation is fixed.
example :
    ∃ (n : ℕ) (H : Fin n → GateNames.Gates), (GateNames.library H).Valid ∧
      ∀ (m d : ℕ) (e : Fin d ≃ GateNames.States) (q : Data (Fin m) d)
        (g : Fin m → Matrix.specialUnitaryGroup (Fin d) ℂ)
        (A : Fin m → GateNames.Gates) (on : Fin m → Bool),
        Ready q g → Addresses (Set.range H) e g A on →
        ∀ u : ℕ → Tape m d, Computable u →
          ¬∀ k, (u k).1 = k ∧ ValidFor q e g GateNames.fixedSwap (u k) :=
  GateNames.no_computable_tapes

end

end FTQCLean.AharonovBenOr.FinitePrecision
