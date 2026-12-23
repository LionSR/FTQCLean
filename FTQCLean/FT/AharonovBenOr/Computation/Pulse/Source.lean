/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Pulse.Entrance

/-!
# Counting exposed input sites at the paid boundary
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

variable {L : Reader G S m} {e : A ↪ J}

def source (L : Reader G S m) (j : J) (hw : 1 ≤ w) : Rule J m w where
  run a := decide (0 < L.body.fired (slot a j) ∨ 1 < tally (slot a j))
  rows := {j}
  bound := by simpa using hw
  localizes a b h := by rw [h j (by simp)]

theorem source_allowance (L : Reader G S m) (j : J) (hw : 1 ≤ w) (a : Record J m) :
    2 * ((source L j hw).run a).toNat + (L.damaged (slot a j)).card ≤
      2 * tally (slot a j) := by
  have := L.shared (slot a j)
  by_cases hn : 0 < L.body.fired (slot a j) ∨ 1 < tally (slot a j)
  · simp only [source, decide_eq_true hn, Bool.toNat_true]
    omega
  simp only [source, decide_eq_false hn, Bool.toNat_false]
  omega

variable [DecidableEq J] {p : J → Bool} {u : Net G J A B}

def frontRules (t : Watch P c ℓ w u p (fun _ => Rule.zero))
    (L : Reader G S m) (e : A ↪ J) (hw : 1 ≤ w) :=
  cover e (u.events.filter p).toFinset t.marks (fun i => source L (e i) hw)

theorem Careful.fit (hc : Careful L c) (t : Watch P c ℓ w u p (fun _ => Rule.zero))
    (hw : 1 ≤ w) (ha : ∀ i, p (e i)) (a : Record J m) :
    SourceFit L c 1 e (retain (child p) a) (flags (frontRules t L e hw) a ∘ e) := by
  intro i hi
  simp only [Function.comp_apply, flags, frontRules, cover_at, source,
    decide_eq_false_iff_not, not_or, not_lt] at hi
  rw [retain_on (ha i)]
  exact hc _ (Nat.eq_zero_of_le_zero hi.1) hi.2

theorem front_gain [Fintype J] (t : Watch P c ℓ w u p (fun _ => Rule.zero))
    (L : Reader G S m) (hw : 1 ≤ w) (he : ∀ i, e i ∉ u.events.filter p) :
    Gain (frontRules t L e hw) (gates e) (gates (L.below e)) := by
  refine gain_cover (f := fun _ => Rule.zero) (to_fresh he) ?_ ?_
  · intro a
    rw [heat_zero, add_zero]
    exact (Nat.le_add_right _ _).trans ((t.charge a).trans_eq (by rw [heat_zero, add_zero]))
  intro i a
  exact (source_allowance L (e i) hw a).trans (Nat.le_add_left _ _)

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
