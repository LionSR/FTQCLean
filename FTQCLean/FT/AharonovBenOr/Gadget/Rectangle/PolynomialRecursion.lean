/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Rectangle.PolynomialLibrary

/-!
# Recursive consequences for a completed polynomial library

The quantified one-level arguments are exactly one recovery and
the three outstanding gate recipes. A sparse path conclusion holds
for arbitrary open circuits. For a closed pure source circuit the
stochastic conclusion uses direct physical reports.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

open RecoveryFaultSets RecoveryLaneFault

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime] (f : PolynomialFrame I p)

local notation "W" => JointExtractionFault.Word I p
local notation "Q" => ZMod p
local notation "Pair" => WordPair I p
local notation "Log" => (ZMod p × ZMod p)
local notation "Op" => Matrix W Q ℂ
local notation "Rows" => Matrix Q W ℂ
local notation "Cols" => Matrix Pair Log ℂ
local notation "Both" => Matrix Pair Pair ℂ
local notation "Gate" => Matrix Log Log ℂ

open LevelReduction

local notation "Σp" => fieldPorts p
local notation "Γi" => positionsOf I
local notation "Ωb" => words Γi Σp

open PhysicalClock

namespace RecoveryCircuit

variable [Nonempty I] {f} {hp : 0 < f.degree} {hk : 0 < f.budget} {n m z : ℕ}
    (u : f.RecoveryCircuit hp (Extra.alphabet p) n)
    (e : Packing I n m) (d : f.Remaining hp hk m u.spanTime (u.spanSpace z))
    {J O : Type} {A B : Ports}

theorem sparse {r : ℕ} (v : Net (polynomialAlphabet p) J A B)
    (a : J → Labels m r) (w : LevelReduction.Hardware (polynomialAlphabet p) (sites m r J))
    (ha : ∀ j, Labels.Sparse 1 (a j))
    (i : ((u.library e d).decoded (f.polynomialCoding hp hk) r v a w).Index) :
    ((u.library e d).decoded (f.polynomialCoding hp hk) r v a w).op i ∈
      v.path (fun _ => false) :=
  Book.LocalRule.sparse_path (c := f.polynomialCoding hp hk) (u.rule e d) r v a w ha i

variable [Fintype J] [DecidableEq J] [Fintype O] [DecidableEq O]

theorem threshold (v : Net (polynomialAlphabet p) J LevelReduction.start B)
    (hv : v.Simple) (hn : v.Numbered) (ht : v.Timed)
    (read : LevelReduction.Wire B Σp → O) {ε : ℝ} (hε : 0 < ε) :
    let P := u.library e d
    let r := depth 1 v.events.length ε
    0 < cap m 1 ∧ P.Overhead u.spanTime (u.spanSpace z) 1 ε r v ∧
    Fintype.card (P.Occurrence r v) = (P.compile r v).events.length ∧
    P.Accurate (f.polynomialCoding hp hk) r v read (cap m 1) ε := by
  have htime : 1 ≤ u.spanTime := by unfold spanTime; omega
  have hsize : 1 ≤ u.spanSpace z :=
    (show 1 ≤ Fintype.card I from Fintype.card_pos).trans
      ((le_max_right _ _).trans (le_max_left _ _))
  have hslots : 1 ≤ m :=
    Nat.zero_lt_of_lt (e (.inr (Classical.arbitrary I))).isLt
  exact ⟨cap_pos _ _, Book.LocalRule.physical_threshold (c := f.polynomialCoding hp hk)
    (u.rule e d) (u.schedule e d) htime hsize hslots (by decide) v hv hn ht read hε⟩

/-- A family of classical inputs of uniform size uses the same level
and rate cap. The source devices that load those inputs have locations. -/
theorem uniform {X : Type}
    (v : X → Net (polynomialAlphabet p) J LevelReduction.start B)
    (hv : ∀ x, (v x).Simple) (hn : ∀ x, (v x).Numbered) (ht : ∀ x, (v x).Timed)
    (read : LevelReduction.Wire B Σp → O) {ε : ℝ} (hε : 0 < ε) :
    let P := u.library e d
    let r := depth 1 (Fintype.card J) ε
    ∀ x, P.Overhead u.spanTime (u.spanSpace z) 1 ε r (v x) ∧
      P.Accurate (f.polynomialCoding hp hk) r (v x) read (cap m 1) ε := by
  intro P r x
  have h := u.threshold e d (v x) (hv x) (hn x) (ht x) read hε
  dsimp only at h
  rw [(hn x).count] at h
  exact ⟨h.2.1, h.2.2.2⟩

end RecoveryCircuit

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
