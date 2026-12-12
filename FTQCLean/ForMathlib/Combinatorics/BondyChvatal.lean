/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.Ore

/-!
# The Bondy–Chvátal closure lemma

**Theorem** (`BondyChvatal.isHamiltonian_sup_edge_iff`, Bondy–Chvátal 1976). Let `G` be a graph on
`n ≥ 3` vertices and let `u ≠ v` be non-adjacent with `deg u + deg v ≥ n`. Then `G` is Hamiltonian
if and only if `G + uv` is.

**Proof.** Take a Hamiltonian arrangement `c` of `G + uv`, read as a cyclic order of the vertices.
Every gap of `c` in `G` (a position `i` with `c i ≁ c (i+1)` in `G`) uses the new edge, so its
endpoints are `u` and `v`. Since `n ≥ 3` the pair `{u, v}` is consecutive at most once in the
cyclic order, so `c` has at most one gap in `G` (`BondyChvatal.card_gaps_le_one`). If there is a
gap, its endpoints have degree sum at least `n`, and the closing step from Ore's theorem
(`Ore.exists_card_gaps_lt`) gives an arrangement with no gap: a Hamiltonian cycle of `G`.

Iterating, `G` is Hamiltonian iff its closure is; Ore's theorem is the special case in which the
closure is complete.

## References

* J. A. Bondy, V. Chvátal, *A method in graph theory*, Discrete Math. 15 (1976), 111–135.
-/

open Finset SimpleGraph Ore

namespace BondyChvatal

variable {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] {m : ℕ}

/-- A gap of a Hamiltonian arrangement of `G ⊔ edge u v` lies on the new edge. -/
theorem eq_of_mem_gaps {u v : V} {c : Fin (m + 1) → V}
    (hc : ∀ i, (G ⊔ edge u v).Adj (c i) (c (i + 1))) {i : Fin (m + 1)} (hi : i ∈ gaps G c) :
    c i = u ∧ c (i + 1) = v ∨ c i = v ∧ c (i + 1) = u := by
  have h := hc i
  rw [sup_adj] at h
  rcases h with h | h
  · exact absurd h ((mem_gaps G).1 hi)
  · exact ((edge_adj _ _ _ _).1 h).1

/-- For `n ≥ 3`, a Hamiltonian arrangement of `G ⊔ edge u v` has at most one gap in `G`. -/
theorem card_gaps_le_one (hm : 2 ≤ m) {u v : V} (c : Fin (m + 1) ≃ V)
    (hc : ∀ i, (G ⊔ edge u v).Adj (c i) (c (i + 1))) : #(gaps G c) ≤ 1 := by
  refine card_le_one.2 fun i hi j hj => ?_
  have h2 : ∀ a b : Fin (m + 1), b = a + 1 → a = b + 1 → False := by
    intro a b hb ha
    rw [hb, add_assoc] at ha
    have := congrArg Fin.val ha
    rw [Fin.val_add, Fin.val_add, Fin.val_one'] at this
    rw [Nat.one_mod_eq_one.2 (by omega), Nat.mod_eq_of_lt (a := 1 + 1) (by omega)] at this
    have ha' := a.2
    rcases Nat.lt_or_ge (a.val + 2) (m + 1) with h | h
    · rw [Nat.mod_eq_of_lt h] at this; omega
    · rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)] at this; omega
  rcases eq_of_mem_gaps G hc hi with ⟨hi1, hi2⟩ | ⟨hi1, hi2⟩ <;>
    rcases eq_of_mem_gaps G hc hj with ⟨hj1, hj2⟩ | ⟨hj1, hj2⟩
  · exact c.injective (hi1.trans hj1.symm)
  · exact (h2 i j (c.injective (hj1.trans hi2.symm))
      (c.injective (hi1.trans hj2.symm))).elim
  · exact (h2 i j (c.injective (hj1.trans hi2.symm))
      (c.injective (hi1.trans hj2.symm))).elim
  · exact c.injective (hi1.trans hj1.symm)

variable [Fintype V]

/-- **Bondy–Chvátal, arrangement form.** A Hamiltonian arrangement of `G ⊔ edge u v` yields one of
`G` when `deg u + deg v ≥ n ≥ 3`. -/
theorem exists_cycle_of_sup (hm : Fintype.card V = m + 1) (h3 : 3 ≤ Fintype.card V) {u v : V}
    (hdeg : Fintype.card V ≤ G.degree u + G.degree v) (c : Fin (m + 1) ≃ V)
    (hc : ∀ i, (G ⊔ edge u v).Adj (c i) (c (i + 1))) :
    ∃ c : Fin (m + 1) ≃ V, ∀ i, G.Adj (c i) (c (i + 1)) := by
  by_cases hg : (gaps G c).Nonempty
  · obtain ⟨i, hi⟩ := hg
    have hO : Fintype.card V ≤ G.degree (c i) + G.degree (c (i + 1)) := by
      rcases eq_of_mem_gaps G hc hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]; exact hdeg
      · rw [h1, h2, add_comm]; exact hdeg
    obtain ⟨c', hc'⟩ := exists_card_gaps_lt G hm c hi hO
    have h1 := card_gaps_le_one G (by omega) c hc
    refine ⟨c', fun j => ?_⟩
    by_contra h
    have : 0 < #(gaps G c') := card_pos.2 ⟨j, (mem_gaps G).2 h⟩
    omega
  · refine ⟨c, fun i => ?_⟩
    by_contra h
    exact hg ⟨i, (mem_gaps G).2 h⟩

omit [DecidableRel G.Adj] in
/-- A Hamiltonian graph on `m + 1 ≥ 3` vertices has a cyclic arrangement of its vertices with
consecutive vertices adjacent. -/
theorem exists_cycle_of_isHamiltonian [DecidableEq V] (hm : Fintype.card V = m + 1)
    (h3 : 3 ≤ Fintype.card V) (hG : G.IsHamiltonian) :
    ∃ c : Fin (m + 1) ≃ V, ∀ i, G.Adj (c i) (c (i + 1)) := by
  obtain ⟨f⟩ := (isHamiltonian_iff_cycleGraph_isContained h3).1 hG
  rw [hm] at f
  have hbij : Function.Bijective f.toHom := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨f.injective, by rw [Fintype.card_fin, hm]⟩
  refine ⟨Equiv.ofBijective _ hbij, fun i => f.toHom.map_adj ?_⟩
  rw [cycleGraph_adj']
  right
  rw [add_sub_cancel_left, Fin.val_one']
  exact Nat.one_mod_eq_one.2 (by omega)

/-- **Bondy–Chvátal.** If `u ≠ v` are non-adjacent with `deg u + deg v ≥ n ≥ 3`, then `G` is
Hamiltonian if and only if `G ⊔ edge u v` is. -/
theorem isHamiltonian_sup_edge_iff [DecidableEq V] (h3 : 3 ≤ Fintype.card V) {u v : V}
    (hdeg : Fintype.card V ≤ G.degree u + G.degree v) :
    G.IsHamiltonian ↔ (G ⊔ edge u v).IsHamiltonian := by
  refine ⟨fun h => h.mono le_sup_left, fun h => ?_⟩
  obtain ⟨k, hk⟩ : ∃ k, Fintype.card V = k + 2 + 1 := ⟨Fintype.card V - 3, by omega⟩
  obtain ⟨c, hc⟩ := exists_cycle_of_isHamiltonian _ hk h3 h
  obtain ⟨c', hc'⟩ := exists_cycle_of_sup G hk h3 hdeg c hc
  exact isHamiltonian_of_arrangement G hk c' hc'

end BondyChvatal
