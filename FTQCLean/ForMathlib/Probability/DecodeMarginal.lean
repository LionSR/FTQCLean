/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Basic

/-!
# Exact decoding from equality of retained finite marginals

The decoder need only be constant on the image fibers of the ideal
view. A nonnegative actual law cannot charge any other fibers if both
retained laws agree. This handles correlations between decoded symbols
or a reference outcome.
-/

open Finset
open scoped BigOperators

namespace FTQCLean

variable {A B V : Type} [Fintype A] [Fintype B] [DecidableEq B] [DecidableEq V]

/-- Recover an entire logical outcome law from equality of retained
marginals and a decoder that is correct on the reference fibers. -/
theorem decodedLaw_eq_of_marginal
    (decode : A → B) (observed : A → V) (reference : B → V)
    (w : A → ℝ) (p : B → ℝ) (hw : ∀ a, 0 ≤ w a)
    (hinj : Function.Injective reference)
    (hdecode : ∀ a b, observed a = reference b → decode a = b)
    (hmarginal : ∀ v, (∑ a with observed a = v, w a) =
      ∑ b with reference b = v, p b) (b : B) :
    (∑ a with decode a = b, w a) = p b := by
  classical
  have href : ∀ b' v, reference b' = v → ∀ a, observed a = v → decode a = b' :=
    fun b' _ hb' a ha => hdecode a b' (ha.trans hb'.symm)
  have hnonempty (a : A) (ha : w a ≠ 0) : ∃ c, reference c = observed a := by
    by_contra hn
    have lempty : (univ.filter (fun c : B => reference c = observed a)) = ∅ := by
      exact eq_empty_iff_forall_notMem.mpr (fun c hc => hn ⟨c, (mem_filter.mp hc).2⟩)
    have hnonzero : w a ≤ ∑ a' with observed a' = observed a, w a' := by
      exact single_le_sum (fun j _ => hw j) (by simp)
    rw [hmarginal] at hnonzero
    have hz : (∑ c with reference c = observed a, p c) = 0 := by
      rw [lempty, sum_empty]
    rw [hz] at hnonzero
    exact ha (le_antisymm hnonzero (hw a))
  have hunique (c : B) : reference c = reference b ↔ c = b := hinj.eq_iff
  calc
    _ = (∑ a with observed a = reference b, w a) := by
      simp only [sum_filter]
      apply sum_congr rfl
      intro a _
      by_cases h : w a = 0
      · simp [h]
      · obtain ⟨c, hc⟩ := hnonempty a h
        have hd : decode a = c := href c _ hc a rfl
        have he : decode a = b ↔ observed a = reference b := by
          refine ⟨fun hdb => hc.symm.trans (congrArg reference (hd.symm.trans hdb)), hdecode a b⟩
        simp [he]
    _ = (∑ c with reference c = reference b, p c) := hmarginal _
    _ = p b := by simp [hunique, sum_filter]

end FTQCLean
