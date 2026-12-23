/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Charge.Cover

/-!
# Paying for a noisy input or terminal row without spending a pulse twice
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Seam

open SignedClock PhysicalClock RecordChronology

variable {N : Type} {δ : ℝ}

variable [DecidableEq J] [Fintype J] {e : A ↪ J} {U : Finset J} {g : J → Rule J m w}
    {b : A → Rule J m w} {R : Reader G S m} {f : A → Rule J m 1}

theorem gain_cover (he : ∀ i, e i ∉ U)
    (hu : ∀ a, 2 * paid (flags g a) U + heat f a ≤ strikes a U)
    (hr : ∀ i a, 2 * ((b i).run a).toNat + (R.damaged (slot a (e i))).card ≤
      2 * ((f i).run a).toNat + 2 * tally (slot a (e i))) :
    Gain (cover e U g b) (gates e) (gates (R.below e)) := by
  intro F
  rw [mass_cover he]
  have hs := sum_le_sum (s := univ) (fun i _ => hr i (bits F))
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum] at hs
  have hh := (hu (bits F)).trans (strikes_mono (bits F) (gates_le he))
  unfold heat at hh
  have hm := mass_below e R F
  omega

def endpoint (j : J) (r : Rule J m 1) (hw : 2 ≤ w) :
    Rule J m w where
  run a := r.run a || decide (1 < tally (slot a j))
  rows := insert j r.rows
  bound := (card_insert_le _ _).trans ((Nat.add_le_add_right r.bound _).trans hw)
  localizes a b h := by
    rw [r.localizes a b (fun _ hc => h _ (mem_insert_of_mem hc)), h j (mem_insert_self _ _)]

omit [Fintype J] in
theorem endpoint_allowance (j : J) (r : Rule J m 1) (hw : 2 ≤ w) (a : Record J m)
    (R : Reader G S m) :
    2 * ((endpoint j r hw).run a).toNat + (R.damaged (slot a j)).card ≤
      2 * (r.run a).toNat + 2 * tally (slot a j) := by
  have := R.shared (slot a j)
  by_cases hn : 1 < tally (slot a j) <;> cases he : r.run a <;>
    simp [endpoint, he, hn] <;> omega

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
