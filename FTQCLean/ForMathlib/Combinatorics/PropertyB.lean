/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Group.Nat.Defs

/-!
# Property B: Erdős's bound for 2-colouring hypergraphs

A hypergraph has **property B** if its vertices can be 2-coloured with no monochromatic edge.

* `card_const_on`: exactly `2^(n - #e)` colourings are constantly `b` on an edge `e`;
* `card_mono_le`: at most `2 · 2^(n - #e)` colourings make `e` monochromatic;
* `exists_two_coloring` (**Erdős 1963**): every `k`-uniform hypergraph (`k ≥ 1`) with fewer
  than `2^(k-1)` edges has property B. A uniformly random colouring makes a fixed edge
  monochromatic with probability `2^{1-k}`; the union bound over the edges is `< 1`.

The Lovász Local Lemma version, for bounded edge degrees rather than few edges, is
`LLL.exists_two_coloring` in `LovaszLocalLemmaApps`.

## References

* P. Erdős, *On a combinatorial problem*, Nordisk Mat. Tidskr. 11 (1963).
* N. Alon, J. Spencer, *The Probabilistic Method*, §1.3.
-/

open Finset

namespace PropertyB

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Colourings that are constantly `b` on `e`. -/
theorem card_const_on (e : Finset V) (b : Bool) :
    #(univ.filter fun c : V → Bool => ∀ v ∈ e, c v = b) = 2 ^ (Fintype.card V - #e) := by
  have h : (univ.filter fun c : V → Bool => ∀ v ∈ e, c v = b) =
      Fintype.piFinset fun v => if v ∈ e then {b} else univ := by
    ext c
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    refine ⟨fun hc v => ?_, fun hc v hv => ?_⟩
    · by_cases hv : v ∈ e
      · simp [hv, hc v hv]
      · simp [hv]
    · simpa [hv] using hc v
  rw [h, Fintype.card_piFinset]
  have : ∀ v, #(if v ∈ e then ({b} : Finset Bool) else univ) = if v ∈ e then 1 else 2 := by
    intro v; split_ifs <;> rfl
  simp only [this]
  rw [prod_ite, prod_const_one, one_mul, prod_const]
  congr 1
  rw [filter_not, card_sdiff_of_subset (filter_subset _ _), card_univ]
  congr 1
  rw [filter_mem_eq_inter, univ_inter]

/-- At most `2 · 2^(n - #e)` colourings make `e` monochromatic. -/
theorem card_mono_le (e : Finset V) :
    #(univ.filter fun c : V → Bool => ∃ b, ∀ v ∈ e, c v = b) ≤
      2 * 2 ^ (Fintype.card V - #e) := by
  have h : (univ.filter fun c : V → Bool => ∃ b, ∀ v ∈ e, c v = b) ⊆
      (univ.filter fun c : V → Bool => ∀ v ∈ e, c v = true) ∪
        (univ.filter fun c : V → Bool => ∀ v ∈ e, c v = false) := by
    intro c hc
    simp only [mem_filter, mem_univ, true_and] at hc
    obtain ⟨b, hb⟩ := hc
    cases b
    · exact mem_union_right _ (by simpa using hb)
    · exact mem_union_left _ (by simpa using hb)
  calc _ ≤ _ := card_le_card h
    _ ≤ _ := card_union_le _ _
    _ = _ := by rw [card_const_on, card_const_on]; ring

omit [Fintype V] [DecidableEq V] in
/-- **Erdős's Property B bound**. -/
theorem exists_two_coloring [Finite V] {k : ℕ} (hk : 1 ≤ k) (E : Finset (Finset V))
    (hE : ∀ e ∈ E, #e = k) (hm : #E < 2 ^ (k - 1)) :
    ∃ c : V → Bool, ∀ e ∈ E, ∃ u ∈ e, ∃ v ∈ e, c u ≠ c v := by
  classical
  have := Fintype.ofFinite V
  rcases E.eq_empty_or_nonempty with rfl | ⟨e₀, he₀⟩
  · exact ⟨fun _ => true, by simp⟩
  have hkn : k ≤ Fintype.card V := by
    rw [← hE e₀ he₀]; exact card_le_univ e₀
  set bad := E.biUnion fun e => univ.filter fun c : V → Bool => ∃ b, ∀ v ∈ e, c v = b
  have hbad : #bad < Fintype.card (V → Bool) := by
    calc #bad ≤ ∑ e ∈ E, #(univ.filter fun c : V → Bool => ∃ b, ∀ v ∈ e, c v = b) :=
          card_biUnion_le
      _ ≤ ∑ _e ∈ E, 2 * 2 ^ (Fintype.card V - k) :=
          sum_le_sum fun e he => (hE e he) ▸ card_mono_le e
      _ = #E * (2 * 2 ^ (Fintype.card V - k)) := by simp
      _ < 2 ^ (k - 1) * (2 * 2 ^ (Fintype.card V - k)) :=
          Nat.mul_lt_mul_of_pos_right hm (by positivity)
      _ = 2 ^ Fintype.card V := by
          rw [← mul_assoc, ← pow_succ, ← pow_add]; congr 1; omega
      _ = _ := by rw [Fintype.card_fun, Fintype.card_bool]
  obtain ⟨c, -, hc⟩ := exists_mem_notMem_of_card_lt_card (s := bad) (t := univ)
    (by rw [card_univ]; exact hbad)
  refine ⟨c, fun e he => ?_⟩
  by_contra hcon
  push Not at hcon
  apply hc
  rw [mem_biUnion]
  rcases (Finset.card_pos.mp (by rw [hE e he]; omega : 0 < #e)) with ⟨w, hw⟩
  exact ⟨e, he, mem_filter.mpr ⟨mem_univ _, c w, fun v hv => hcon v hv w hw⟩⟩

end PropertyB
