/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.File.Compiler

/-!
# End-to-end fabrication and negative controls for the protected files
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr

noncomputable section

open LevelReduction CircuitCode

variable {Q T A B X Y : Ports} {G : Alphabet Q} {W : Alphabet T}
    {I J : Type} {M : Printer G W} {u : Net G J A B} {z : Rows W I X Y}
    {x : X → ℕ} {y : Y → ℕ} {k : ℕ} {l : List (Token W.Symbol)}

-- Changing the precision or a source port count must change the input.
example {k' : ℕ} (h : k ≠ k') :
    input M.read (query u k) ≠ input M.read (query u k') :=
  fun he => h (congrArg (fun p => p.1.1) (M.request_unique he))

-- A second successful file cannot add a location even if its gate name is legal.
example (h : M.Halts (query u k) l) (g : W.Symbol) :
    ¬ M.Halts (query u k) (l ++ [.inl g]) := by
  intro he
  have hl := congrArg List.length (h.canonical he)
  simp at hl

-- Nor can we keep the claimed schedule and charge the new site to another gate.
example (h : Scheduled z x y l) (g : W.Symbol) :
    ¬ Scheduled z x y (l ++ [.inl g]) := by
  intro he
  have hh := he.occurrences
  rw [count_append, h.occurrences, show CircuitCode.count [Sum.inl (β := ℕ × List ℕ × List ℕ) g]
    = 1 from rfl] at hh
  omega

example (h : Scheduled z x y l) {i j : X} (he : x i = x j) : i = j :=
  h.numbered.1.inj he

-- The printed schedule fixes all the input edges, including those of waits.
example (h : M.Fabricates u k z x y) (hl : M.Halts (query u k) l)
    (ht : z.net.Timed) (hn : z.net.events.Nodup) :
    ∃ v : Net W I X Y, Spells v x y l ∧ v.Timed ∧ v.events.Nodup ∧
      CircuitCode.graph v = CircuitCode.graph z.net :=
  (h.output ht hn hl).2

example (v c k : ℕ) : reserve c k v ≤ FinitePrecision.radius k / 2 :=
  (Precision.dyadic k).local c v

example : rounds 0 0 1 = 6 ∧ localPrecision 0 0 1 = 33 := by decide

open TwoBlockSumBoundary.PolynomialFrame.Thirteen

-- No target synthesis hypothesis is present in the native instance.
example :
    ∃ (q : ℝ) (M : Printer CSSGates.alphabet CSSGates.alphabet)
      (C : Entrance.Budget) (c : ℕ), 0 < q ∧
    ∀ (J : Type) (A B : Ports) [Nonempty A] [Nonempty B]
      (u : Net CSSGates.alphabet J A B),
    u.Timed → ∀ k : ℕ,
      let r := rounds c k u.events.length
      ∃ (I : Ports) (z : Rows CSSGates.alphabet I (bundle r A) (bundle r B)),
        ProtectedFile M C u u.space k r z q (FinitePrecision.radius k) :=
  css_polytime

example (P : Target.SetUp bit) (hp : P.Valid) :
    ∃ q : ℝ, 0 < q ∧
    ∀ K : Target.SetUp bit, K.Valid → K.letters.Finite →
    FinitePrecision.AlgebraicSet K.letters →
    ∃ (M : Printer (Target.source K) (Target.alphabet P)) (C : Entrance.Budget) (c : ℕ),
    ∀ (J : Type) (A B : Ports) (u : Net (Target.source K) J A B),
    u.Timed → ∀ ε : ℝ, 0 < ε →
      let k := Program.request ε
      let r := rounds c k u.events.length
      (k : ℝ) ≤ 20 * Entrance.logSize u.events.length ε ∧
      ∃ (I : Ports) (z : Rows (Target.alphabet P) I (bundle r A) (bundle r B)),
        ProtectedFile M C u (Fintype.card A) k r z q ε :=
  theorem14_polytime P hp

end

end FTQCLean.AharonovBenOr
