/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gates.Names.TheoremEight
import FTQCLean.FT.AharonovBenOr.Hardware.Universal.TargetSynthesis

/-!
# Finite-precision compiler controls and timed integration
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

open LevelReduction

-- These small simulations run the integer code. They make no density claim.
def quarter (s : ℕ) : Grid 1 := fun _ _ => ((0, 0), (2 ^ s, 0))
def halfTurn (s : ℕ) : Grid 1 := fun _ _ => ((0, 2 ^ s), (0, 0))
def samples : Input (Fin 1) 1 := fun s _ => quarter s

def sample : Data (Fin 1) 1 :=
  ⟨1, id, [[], [0], [0, 0], [0, 0, 0]], []⟩

example : Signed.close 7 (3, 6) (4, 0) = true := by decide +kernel
example : Signed.close 7 (3, 6) (5, 0) = false := by decide +kernel
example : evaluate samples 1 4 [0, 0] 0 0 = halfTurn 4 0 0 := by decide +kernel
example : Grid.close 0 (evaluate samples 1 4 [0, 0, 0, 0]) (Grid.diag 1 16) = true := by
  decide +kernel

-- Exercise the complete executable path, including the zero default on a short tape.
run_cmd do
  unless machine sample (packet samples halfTurn 4 11) == [0, 0] do
    throwError "failed to refine the quarter-turn word"
  unless emit sample (fun _ => false) (packet samples halfTurn 4 11) == [] do
    throwError "a masked address survived"
  unless machine sample (4, [], []) == [0] do
    throwError "a missing input record was interpreted as identity"

example : ∃ (m : ℕ) (H : Fin m → GateNames.Gates), (GateNames.library H).Valid ∧
    ∀ w : ℕ → List (Fin m), Computable w → ¬GateNames.Approximates H GateNames.fixedSwap w :=
  GateNames.theorem8_obstruction

example (q : Data (Fin m) d) : Computable (machine q) := Effective.machine_computable _

example (hq : Ready q g) : ∀ p : Tape m d,
    (machine q p).length ≤ q.baseline * (p.1 + 1) ^ (3 * q.fan + 1) :=
  hq.machine_length

example (hq : Ready q g) (V : SU) (p : Tape m d) (hp : Valid q g V p) :
    ‖(run g (machine q p)).val - V.val‖ < radius p.1 :=
  hq.machine_error hp

example (hq : Ready q g) (ha : Addresses S e g A on) (V : Un)
    (p : Tape m d) (hp : ValidFor q e g V p) :
    Primrec (emit q on) ∧ (∀ u ∈ (emit q on p).map A, u ∈ S) ∧
    ∃ z : ℂ, ‖z‖ = 1 ∧ ‖z • ((emit q on p).map A).prod.val - V.val‖ < radius p.1 :=
  ⟨emit_primrec _ _, ha.mem _, ha.correct hq hp⟩

example [Nonempty E] (h : Universal S) :
    ∃ (m : ℕ) (q : Data (Fin m) d) (g : Fin m → SU)
      (A : Fin m → Un) (on : Fin m → Bool),
      Ready q g ∧ Addresses S e g A on ∧ Primrec (emit q on) := by
  obtain ⟨m, q, g, A, on, hq, ha, he, _⟩ := projective_synthesis h e
  exact ⟨m, q, g, A, on, hq, ha, he⟩

example [Nonempty E] {Q : Ports} {G : Alphabet Q} {L : Layout Q E} {w : ℕ}
    (B : Program.Builder G L S w) (V : Un) (ε : ℝ) (hε : 0 < ε) :
    Primrec (emit B.q B.on) ∧
    ∃ p : Tape B.m B.d, p.1 = Program.request ε ∧ ValidFor B.q B.e B.g V p ∧
      (B.compile p).Within w (Program.budget (w * B.charge) B.degree ε) ∧
      Diamond ((B.compile p).channel.map - (KrausFamily.single V.val).map) ε := by
  obtain ⟨p, hk, hp⟩ := B.valid V ε
  exact ⟨B.addresses, p, hk, hp, B.correct hε hk hp⟩

example {Q : Ports} (T : Target.SetUp Q) (L : Layout Q E) (C : Ports)
    [Nonempty C] [Nonempty L.ports] (h : T.Valid) (u : L.ports ≃ T.arity ⊕ C) :
    Nonempty (Program.Builder (Target.alphabet T) L (Target.letters T L C)
      (Target.layerCost T L C)) :=
  Target.builder T L C h u

end

end FTQCLean.AharonovBenOr.FinitePrecision
