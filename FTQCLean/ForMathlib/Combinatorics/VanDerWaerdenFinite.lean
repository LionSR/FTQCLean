/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Combinatorics.HalesJewett
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Group.Action.Defs

/-!
# The finitary van der Waerden theorem

`Mathlib.Combinatorics.HalesJewett` proves that every finite colouring of a commutative monoid
contains a monochromatic homothetic copy of each finite set, and lists as TODO the finitary
version of van der Waerden's theorem. We prove it directly from the Hales–Jewett theorem: the
dimension `ι` provided by Hales–Jewett for the alphabet `{0, …, k - 1}` depends only on `k` and
the colour set, and every point of the cube sums to at most `|ι| (k - 1)`.

## Main results

* `VanDerWaerden.exists_bound`: for all `k` and finite `κ` there is `N` such that every
  `κ`-colouring of `ℕ` has a monochromatic `k`-term arithmetic progression inside `[0, N)`.
* `VanDerWaerden.exists_fin`: the same for colourings of `Fin N`.
-/

open Finset

namespace VanDerWaerden

/-- The **finitary van der Waerden theorem**, on `ℕ`: there is `N` such that every `κ`-colouring
of `ℕ` admits a monochromatic arithmetic progression `b, b + a, …, b + (k - 1) a` with `a > 0`
lying in `[0, N)`. -/
theorem exists_bound (k : ℕ) (κ : Type*) [Finite κ] :
    ∃ N, ∀ C : ℕ → κ, ∃ a > 0, ∃ b c, b + a * (k - 1) < N ∧ ∀ i < k, C (b + a * i) = c := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ⟨1, fun C => ⟨1, one_pos, 0, C 0, by simp, fun i hi => absurd hi (Nat.not_lt_zero i)⟩⟩
  obtain ⟨ι, _inst, hι⟩ := Combinatorics.Line.exists_mono_in_high_dimension (range k) κ
  refine ⟨Fintype.card ι * (k - 1) + 1, fun C => ?_⟩
  obtain ⟨l, c, hl⟩ := hι fun v => C (∑ i, (v i : ℕ))
  set s : Finset ι := {i | l.idxFun i = none} with hs
  set b : ℕ := ∑ i ∈ sᶜ, ((l.idxFun i).map Subtype.val).getD 0 with hb
  have key : ∀ x : range k, ∑ i, (l x i : ℕ) = b + #s * x := by
    intro x
    rw [← Finset.sum_add_sum_compl s, add_comm]
    congr 1
    · apply Finset.sum_congr rfl
      intro i hi
      rw [hs, Finset.compl_filter, Finset.mem_filter] at hi
      obtain ⟨y, hy⟩ := Option.ne_none_iff_exists.mp hi.right
      simp [← hy, Option.map_some, Option.getD]
    · rw [← smul_eq_mul, ← Finset.sum_const]
      apply Finset.sum_congr rfl
      intro i hi
      rw [hs, Finset.mem_filter] at hi
      rw [l.apply_none _ _ hi.right]
  have hspos : 0 < #s := Finset.card_pos.mpr ⟨l.proper.choose, by
    rw [hs, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, l.proper.choose_spec⟩⟩
  refine ⟨#s, hspos, b, c, ?_, fun i hi => ?_⟩
  · have hmem : k - 1 ∈ range k := mem_range.2 (by omega)
    have h1 := key ⟨k - 1, hmem⟩
    have h2 : ∑ i, (l ⟨k - 1, hmem⟩ i : ℕ) ≤ ∑ _i : ι, (k - 1) := by
      apply Finset.sum_le_sum
      intro i _
      have := mem_range.1 (l ⟨k - 1, hmem⟩ i).property
      omega
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul] at h2
    dsimp only at h1
    omega
  · rw [← key ⟨i, mem_range.2 hi⟩]
    exact hl ⟨i, mem_range.2 hi⟩

/-- The **finitary van der Waerden theorem**: for every `k` and finite `κ` there is `N` such that
every `κ`-colouring of `Fin N` admits a monochromatic `k`-term arithmetic progression. -/
theorem exists_fin (k : ℕ) (κ : Type*) [Finite κ] :
    ∃ N, ∀ C : Fin N → κ, ∃ a > 0, ∃ b : ℕ, ∃ c, ∃ h : b + a * (k - 1) < N,
      ∀ i (hi : i < k), C ⟨b + a * i, lt_of_le_of_lt (by
        have : a * i ≤ a * (k - 1) := Nat.mul_le_mul_left a (by omega)
        omega) h⟩ = c := by
  classical
  obtain ⟨N, hN⟩ := exists_bound k κ
  refine ⟨N + 1, fun C => ?_⟩
  obtain ⟨a, ha, b, c, hlt, hmono⟩ :=
    hN fun n => if h : n < N + 1 then C ⟨n, h⟩ else C ⟨0, Nat.succ_pos N⟩
  refine ⟨a, ha, b, c, by omega, fun i hi => ?_⟩
  have := hmono i hi
  rwa [dite_eq_left] at this

end VanDerWaerden
