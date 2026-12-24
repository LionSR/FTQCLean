/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Combinatorics.SetFamily.KruskalKatona
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Data.Fintype.Powerset
import Mathlib.Order.Interval.Finset.Fin

/-!
# Kneser graphs

The *Kneser graph* `KG(n, k)` has the `k`-subsets of `{0, …, n - 1}` as vertices, two of them
adjacent when disjoint.

**Theorem** (`Kneser.colorable`; Kneser 1955). For `1 ≤ k` and `2 k ≤ n`, `KG(n, k)` is
`(n - 2k + 2)`-colourable: colour a set by its least element if this is at most `n - 2k`, and
the remaining sets, which lie in the last `2k - 1` elements and so pairwise intersect, by one
more colour. Lovász (1978) proved that this is optimal.

**Theorem** (`Kneser.le_mul_of_colorable`). Every proper colouring of `KG(n, k)` with `c` colours
has `n ≤ c k`: a colour class is an intersecting family, of size at most `C(n - 1, k - 1)` by the
Erdős–Ko–Rado theorem (`Finset.erdos_ko_rado`), while there are `C(n, k) = n C(n - 1, k - 1) / k`
vertices.

## References

* M. Kneser, *Aufgabe 360*, Jahresber. Deutsch. Math.-Verein. 58 (1955).
* L. Lovász, *Kneser's conjecture, chromatic number, and homotopy*, J. Combin. Theory Ser. A 25
  (1978).
-/

open Finset

namespace Kneser

/-- The `k`-subsets of `Fin n`. -/
abbrev KSet (n k : ℕ) := {S : Finset (Fin n) // #S = k}

/-- The Kneser graph: disjoint `k`-sets are adjacent. -/
def graph (n k : ℕ) : SimpleGraph (KSet n k) where
  Adj S T := S ≠ T ∧ Disjoint S.val T.val
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

variable {n k : ℕ}

/-- **Kneser.** `KG(n, k)` is `(n - 2k + 2)`-colourable. -/
theorem colorable (hk : 1 ≤ k) (hn : 2 * k ≤ n) : (graph n k).Colorable (n - 2 * k + 2) := by
  have hne : ∀ S : KSet n k, S.val.Nonempty := fun S => card_pos.1 (by rw [S.property]; omega)
  let col : KSet n k → ℕ := fun S => min (S.val.min' (hne S)).val (n - 2 * k + 1)
  refine (SimpleGraph.colorable_iff_exists_bdd_nat_coloring _).2
    ⟨SimpleGraph.Coloring.mk col ?_, fun S =>
      show col S < _ from lt_of_le_of_lt (min_le_right _ _) (by omega)⟩
  rintro S T ⟨-, hST⟩ hcol
  simp only [col] at hcol
  by_cases hS : (S.val.min' (hne S)).val < n - 2 * k + 1
  · by_cases hT : (T.val.min' (hne T)).val < n - 2 * k + 1
    · rw [min_eq_left hS.le, min_eq_left hT.le] at hcol
      have heq : S.val.min' (hne S) = T.val.min' (hne T) := Fin.ext hcol
      exact disjoint_left.1 hST (min'_mem _ _) (by rw [heq]; exact min'_mem _ _)
    · rw [min_eq_left hS.le, min_eq_right (not_lt.1 hT)] at hcol
      omega
  · -- both sets lie in the last `2k - 1` elements
    have hT : ¬ (T.val.min' (hne T)).val < n - 2 * k + 1 := by
      intro hT
      rw [min_eq_right (not_lt.1 hS), min_eq_left hT.le] at hcol
      omega
    have hlt : n - 2 * k + 1 < n := by omega
    set a : Fin n := ⟨n - 2 * k + 1, hlt⟩
    have hsub : ∀ U : KSet n k, ¬ (U.val.min' (hne U)).val < n - 2 * k + 1 → U.val ⊆ Ici a :=
      fun U hU x hx => mem_Ici.2 (Fin.le_iff_val_le_val.2
        ((not_lt.1 hU).trans (Fin.le_iff_val_le_val.1 (min'_le _ _ hx))))
    have hc := card_le_card (union_subset (hsub S hS) (hsub T hT))
    rw [card_union_of_disjoint hST, S.property, T.property, Fin.card_Ici] at hc
    simp only [a] at hc
    omega

/-- A colour class of `KG(n, k)` is at most `C(n - 1, k - 1)`, by Erdős–Ko–Rado. -/
theorem card_class_le (hk : 1 ≤ k) (hn : 2 * k ≤ n) {c : ℕ} (C : (graph n k).Coloring (Fin c))
    (j : Fin c) : #{S | C S = j} ≤ (n - 1).choose (k - 1) := by
  have hinj : Function.Injective (Subtype.val : KSet n k → Finset (Fin n)) := Subtype.val_injective
  rw [← card_map ⟨_, hinj⟩]
  refine erdos_ko_rado ?_ ?_ (by omega)
  · intro A hA B hB hAB
    simp only [coe_map, Set.mem_image, mem_coe, mem_filter, mem_univ, true_and,
      Function.Embedding.coeFn_mk] at hA hB
    obtain ⟨S, hS, rfl⟩ := hA
    obtain ⟨T, hT, rfl⟩ := hB
    by_cases hST : S = T
    · subst hST
      have : S.val.Nonempty := card_pos.1 (by rw [S.property]; omega)
      exact this.ne_empty (disjoint_self.1 hAB)
    · exact C.valid ⟨hST, hAB⟩ (hS.trans hT.symm)
  · intro A hA
    simp only [coe_map, Set.mem_image, mem_coe, mem_filter, mem_univ, true_and,
      Function.Embedding.coeFn_mk] at hA
    obtain ⟨S, -, rfl⟩ := hA
    exact S.property

/-- `C(n, k) ≤ c C(n - 1, k - 1)` for a proper `c`-colouring. -/
theorem choose_le_mul (hk : 1 ≤ k) (hn : 2 * k ≤ n) {c : ℕ} (h : (graph n k).Colorable c) :
    n.choose k ≤ c * (n - 1).choose (k - 1) := by
  obtain ⟨C⟩ := h
  have hcard : Fintype.card (KSet n k) = n.choose k := by
    rw [Fintype.card_finset_len, Fintype.card_fin]
  rw [← hcard, ← card_univ,
    card_eq_sum_card_fiberwise (f := C) (t := univ) (fun _ _ => mem_univ _)]
  calc ∑ j : Fin c, #{S | C S = j} ≤ ∑ _j : Fin c, (n - 1).choose (k - 1) :=
        sum_le_sum fun j _ => card_class_le hk hn C j
    _ = c * (n - 1).choose (k - 1) := by simp

/-- **The fractional bound.** A proper `c`-colouring of `KG(n, k)` has `n ≤ c k`. -/
theorem le_mul_of_colorable (hk : 1 ≤ k) (hn : 2 * k ≤ n) {c : ℕ} (h : (graph n k).Colorable c) :
    n ≤ c * k := by
  have h1 := choose_le_mul hk hn h
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at h1
  have h2 := Nat.add_one_mul_choose_eq n' k'
  have hpos : 0 < n'.choose k' := Nat.choose_pos (by omega)
  have : (n' + 1) * n'.choose k' ≤ c * (k' + 1) * n'.choose k' := by
    rw [h2]
    calc (n' + 1).choose (k' + 1) * (k' + 1) ≤ c * n'.choose k' * (k' + 1) :=
          Nat.mul_le_mul_right _ h1
      _ = c * (k' + 1) * n'.choose k' := Nat.mul_right_comm _ _ _
  exact Nat.le_of_mul_le_mul_right this hpos

end Kneser
