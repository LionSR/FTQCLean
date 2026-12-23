/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.Wiring.Audit
import FTQCLean.FT.AharonovBenOr.Printer.Wiring.Checks
import FTQCLean.FT.AharonovBenOr.Printer.Wiring.ComputableWitness

/-!
# Physical realization and negative controls for the emitted table
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr

noncomputable section

open LevelReduction CircuitCode FinitePrecision.BitTime

variable {Q A B X Y : Ports} {G : Alphabet Q} {I J : Type}

-- The same lone gate and pin counts are insufficient after a nontrivial reordering.
example {g : G.Symbol} {j : J} {x : G.input g → ℕ} {y : G.output g → ℕ}
    (h : x ≠ position (G.input g) ∨ y ≠ position (G.output g)) :
    ¬ FitsTable (Wiring.gate (G := G) g).table (.last (.gate j g) rfl) x y :=
  fun a => h.elim (fun e => e (single_orders a).1) (fun e => e (single_orders a).2)

-- None of the three resource counts is hidden in a typed witness.
example {u : Rows G J A B} {v : Rows G I X Y}
    {x : A → ℕ} {y : B → ℕ} {a : X → ℕ} {b : Y → ℕ} {t : PinTable G}
    (h : FitsTable t u x y) (k : FitsTable t v a b) :
    u.net.ticks = v.net.ticks ∧ u.net.events.length = v.net.events.length ∧
      u.net.space = v.net.space :=
  ⟨h.duration.symm.trans k.duration, h.locations.symm.trans k.locations,
    h.workspace.symm.trans k.workspace⟩

open TwoBlockSumBoundary.PolynomialFrame.Thirteen

variable {K W : Alphabet bit} {M : Printer K W} {L R : Processor} {C : Entrance.Budget}
    {u : Net K J A B} {n k r : ℕ} {l : List (Token W.Symbol)} {p : Wiring W} {q ε : ℝ}
    {v : Rows W I X Y} {a : X → ℕ} {b : Y → ℕ}

-- Duplicate labels cannot turn two draws into a single cheaper physical event.
example (h : Issued M L R C u n k r l p q ε) (bad : ¬ v.net.events.Nodup) :
    ¬ FitsTable p.table v a b :=
  fun e => bad (h.no_duplicates e).1

-- An independent installation uses its own register and event types.
example [DecidableEq I] (h : Issued M L R C u n k r l p q ε)
    (t : FitsTable p.table v a b) (x : LevelReduction.Wire A bit) :
    ∃ (w : LevelReduction.Wire X bit) (g : LevelReduction.Wire Y bit → LevelReduction.Wire B bit),
      L.Runs M.read (query u k) (logicalWord x) (symbols t.first w) ∧
      (∀ y, R.Runs M.read (query u k) (symbols t.last y) (logicalWord (g y))) ∧
      physicalAccuracy v w g (Entrance.expected u x id) q ε :=
  (h.every I X Y v a b t).distribution x

open GateNames

-- The nonalgebraic readout witness still reaches the native hardware printer.
example : Transcendental ℤ (Entrance.expected (toss parameterL) GateNames.high id GateNames.low) ∧
    ∃ q : ℝ, 0 < q ∧
    ∃ (M : Printer (Target.source exampleSource) CSSGates.alphabet)
      (L R : Processor) (C : Entrance.Budget) (c : ℕ),
    ∀ k : ℕ,
      let r := rounds c k (toss parameterL).events.length
      ∃ l p, Issued M L R C (toss parameterL) (Fintype.card wires) k r l p q
        (FinitePrecision.radius k) := by
  obtain ⟨q, hq, h⟩ := theorem14_css_file
  obtain ⟨hv, hf, hp, _⟩ := example_compiled
  obtain ⟨M, L, R, C, c, hc⟩ := h exampleSource hv hf hp
  exact ⟨measured_transcendental, q, hq, M, L, R, C, c,
    hc Unit wires wires (toss parameterL) (toss_timed parameterL)⟩

end

end FTQCLean.AharonovBenOr
