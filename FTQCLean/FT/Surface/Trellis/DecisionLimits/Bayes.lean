/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Trellis.DecisionLimits.Symmetric
import FTQCLean.FT.Surface.Trellis.RowContrast.DecisionRule

/-!
# The best finite-distance binary decision rule

Compare both prefix likelihoods and break ties with an independent
fair bit. The explicit exchange symmetry gives identical success
probabilities on both logical inputs. The rule needs neither the
true parity nor the hidden physical marks.
-/

open Finset Matrix ZFrame SurfaceComputation
open LatticeSurgery.Seam.Persistent (shift)
open Toric.Extraction (sign_add)

namespace LatticeSurgery.Seam.Parallel.Merged.Deadline

open Memory.Extraction
open Noise (DataBits basis)

variable {m T : ℕ}

namespace Mixed
namespace Source

open ToggleLaw

variable {A : Type} [Fintype A] (M : Source A) {w : ℕ} (hw : w ≤ T + 1)

open Marked.Rule (accept)

noncomputable def advantage (m : ℕ) :=
  statDist (M.observed (m := m) hw 0) (M.observed hw 1)

noncomputable def chance (m : ℕ) := (1 + M.advantage hw m) / 2

theorem nonnegative (m : ℕ) : 0 ≤ M.chance hw m :=
  div_nonneg (add_nonneg zero_le_one (statDist_nonneg _ _)) (by norm_num)

noncomputable def test (z : Prefix m w) :=
  accept (M.observed hw 0 z) (M.observed hw 1 z)

theorem complement (z : Prefix m w) : M.test hw (perm z) = 1 - M.test hw z := by
  rw [test, M.swap, M.swap_back, Marked.Rule.flip, test]

noncomputable def best (m : ℕ) : Decision m T w where
  answer o y := if y = 0 then M.test hw (cut hw o) else 1 - M.test hw (cut hw o)
  prob o := by
    constructor
    · intro y
      have h : 0 ≤ M.test hw (cut hw o) ∧ M.test hw (cut hw o) ≤ 1 := Marked.Rule.interval _ _
      split
      · exact h.1
      exact sub_nonneg.mpr h.2
    rw [F2.sum_eq]
    simp
  past u v e := by rw [prefix_eq hw e]

theorem pair_sum (D : Decision m T w) : ∑ b, M.law D b b ≤ 2 * M.chance hw m := by
  have h (z : Prefix m w) :
      0 ≤ D.answer (pad z) 0 ∧ D.answer (pad z) 0 ≤ 1 := by
    have p := D.prob (pad z)
    refine ⟨p.nonneg _, ?_⟩
    exact (single_le_sum (fun i _ => p.nonneg i) (mem_univ 0)).trans p.sum_eq_one.le
  have le := Marked.Rule.bound (M.observed_prob (m := m) hw 0) (M.observed_prob hw 1) _ h
  rw [← factor, ← factor] at le
  have t := (M.law_prob D 1).sum_eq_one
  rw [F2.sum_eq] at t
  rw [F2.sum_eq, chance, advantage]
  linarith only [t, le]

theorem balance (m : ℕ) : M.law (M.best hw m) 1 1 = M.law (M.best hw m) 0 0 := by
  let e : Prefix m w ≃ Prefix m w := Function.Involutive.toPerm (f := perm) twice
  rw [M.factor hw, M.factor hw, ← e.sum_comp]
  refine sum_congr rfl fun z _ => ?_
  have close (v : Prefix m w) : cut hw (pad (T := T) v) = v := by
    funext i
    simp [cut, pad]
  change M.observed hw 1 (perm z) * (M.best hw m).answer (pad (perm z)) 1 = _
  simp [M.swap, best, close, M.complement]

theorem attains (b : F2) : M.law (M.best hw m) b b = M.chance hw m := by
  have e := Marked.Rule.best (M.observed_prob (m := m) hw 0) (M.observed_prob hw 1)
  have eq (a : F2) :
      M.law (M.best hw m) a 0 = ∑ z : Prefix m w, M.observed hw a z * M.test hw z := by
    rw [M.factor hw]
    have close (v : Prefix m w) : cut hw (pad (T := T) v) = v := by
      funext i
      simp [cut, pad]
    simp [best, close]
  have t := (M.law_prob (M.best hw m) 1).sum_eq_one
  rw [F2.sum_eq] at t
  have d := M.balance hw m
  have a := eq 0
  have c := eq 1
  unfold test at a c
  unfold chance advantage
  rcases F2.eq_zero_or_eq_one b with rfl|rfl <;> linarith only [t, d, a, c, e]

end Source
end Mixed

end LatticeSurgery.Seam.Parallel.Merged.Deadline
