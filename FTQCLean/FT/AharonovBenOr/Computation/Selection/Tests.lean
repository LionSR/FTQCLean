/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Selection.Strong

/-!
# Logical and readout tests for all positive spreads
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Seam

open PhysicalClock SupportedChannel

variable {W : Target.SetUp Q} {c : Code Q S} {v : Script H S S}
    {P : Book G S m} {R : Reader G S m}

open PhysicalClock SignedClock RecordChronology

variable [DecidableEq J] [Fintype J] [Nonempty S] [Nonempty B]
    {u : Net G J A B} {o : B ↪ J} {U : Finset J} {s : Chain m w r U}

def StrongTests (c : Code Q S) (v : Script H S S) (P : Book G S m) (R : Reader G S m)
    (u : Net G J A B) (o : B ↪ J) (w r : ℕ) :=
  ∃ (t : Chain m w r (univ : Finset J)) (U : Finset J) (s : Chain m w r U),
    Strong c v P u t ∧ Visible c v P R u o s

variable [Nonempty Q] {D : Companion G}

theorem standard_strong (hc : Corrects c q v) (hr : RecoveryRange c v) (hq : 2 ≤ q)
    (hp : P.LocalRule (cut c 1) 1) (hd : Consistent R c 1)
    (ha : P.Aligned D) (r : ℕ) (hu : Completed D u) (o : B ↪ J) :
    StrongTests c v P R u o 1 r := by
  obtain ⟨t, ht⟩ := ordinary m r J
  obtain ⟨_, _, y, hy, hx⟩ := hu
  refine ⟨t, univ, t, (ht.trimmed hc (by omega) hp y).strong hr hy hx ha (fun _ _ => rfl),
    fun _ hF _ _ f => ?_⟩
  exact sparse_observation hc hr hq hp hd u o f (ht.sparse hF)

theorem charged_strong (hc : Corrects c q v) (hr : RecoveryRange c v)
    (hl : 1 < ℓ) (hq : 2 * ℓ ≤ q) (hp : Holds P c ℓ) (hd : Consistent R c 1)
    (hw : Bounded G w) (h₂ : 2 ≤ w) (hs : P.Schedule d b) (ha : P.Aligned D)
    (r : ℕ) (hu : Completed D u) (hn : (Terminal.root G o).Paid u) :
    StrongTests c v P R u o w r := by
  obtain ⟨t, ht⟩ := strong_recursion hc hr hl (by omega) hp hw hs ha r hu hn
  obtain ⟨s, hg⟩ := read_recursion hc hr hl (by omega) hp hd hw h₂ hs r hn
  exact ⟨t, _, s, ht, fun _ hF _ _ f => hg.report hF f⟩

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
