/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.Ore
import Mathlib.Combinatorics.SimpleGraph.Operations

/-!
# The Bondy–Chvátal closure lemma and Chvátal's theorem

**Lemma** (`Chvatal.isHamiltonian_of_sup_edge`, Bondy–Chvátal 1976). If `u, v` are distinct
vertices with `deg u + deg v ≥ n` and `G + uv` is Hamiltonian, so is `G`.

**Theorem** (`Chvatal.isHamiltonian_of_chvatal`, Chvátal 1972). Let `G` have `n ≥ 3` vertices
and degree sequence `d₁ ≤ d₂ ≤ ⋯ ≤ dₙ`. If for every `1 ≤ i < n/2`, `dᵢ ≤ i` implies
`d_{n-i} ≥ n - i`, then `G` is Hamiltonian. In counting form (`Chvatal.ChvatalCond`): whenever
at least `i` vertices have degree `≤ i`, fewer than `n - i` vertices have degree `< n - i`.

Chvátal's condition is monotone under adding edges, and it contains the conditions of Dirac,
Ore (`Ore.isHamiltonian_of_ore`) and Pósa. It is best possible among degree-sequence conditions:
every sequence violating it is dominated by the degree sequence of a non-Hamiltonian graph.

**Proof of the closure lemma.** A Hamiltonian cycle of `G + uv` is a cyclic arrangement of the
vertices whose only possible gap in `G` is the pair `{u, v}`; Palmer's reversal step
(`Ore.exists_card_gaps_lt`) closes it.

**Proof of Chvátal's theorem.** Otherwise take a maximal non-Hamiltonian graph `H ⊇ G`. Since
`K_n` is Hamiltonian, `H` has a non-adjacent pair, and by the closure lemma every such pair has
degree sum `< n` in `H`. Choose one, `u, v`, of maximal degree sum with `deg u ≤ deg v`, and let
`i = deg u`. Each of the `n - 1 - deg v ≥ i` non-neighbours `w ≠ v` of `v` satisfies
`deg w ≤ deg u = i`; and each of the `n - 1 - i` non-neighbours `w ≠ u` of `u`, as well as `u`
itself, has degree `≤ deg v < n - i`. As degrees in `G` are at most those in `H`, this violates
Chvátal's condition (for `i = 0` one uses `i = 1` instead).

## References

* V. Chvátal, *On Hamilton's ideals*, J. Combin. Theory Ser. B 12 (1972).
* J. A. Bondy and V. Chvátal, *A method in graph theory*, Discrete Math. 15 (1976).
-/

open Finset SimpleGraph Ore

namespace Chvatal

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A Hamiltonian cycle as a cyclic arrangement of the vertices. -/
theorem exists_arrangement {H : SimpleGraph V} {k : ℕ} (hk : Fintype.card V = k + 2 + 1)
    (hH : H.IsHamiltonian) : ∃ c : Fin (k + 2 + 1) ≃ V, ∀ i, H.Adj (c i) (c (i + 1)) := by
  have h := (isHamiltonian_iff_cycleGraph_isContained (by omega)).1 hH
  rw [hk] at h
  obtain ⟨f⟩ := h
  have hbij : Function.Bijective f.toHom :=
    (Fintype.bijective_iff_injective_and_card _).2 ⟨f.injective', by simp [hk]⟩
  refine ⟨Equiv.ofBijective _ hbij, fun i => ?_⟩
  simp only [Equiv.ofBijective_apply]
  apply f.toHom.map_adj
  rw [cycleGraph_adj']
  right
  rw [add_sub_cancel_left, Fin.val_one]

theorem one_add_one_ne_zero' (k : ℕ) : (1 : Fin (k + 2 + 1)) + 1 ≠ 0 := by
  have h : (1 : Fin (k + 2 + 1)) < Fin.last (k + 2) := by
    rw [Fin.lt_def, Fin.val_one, Fin.val_last]; omega
  rw [Ne, Fin.ext_iff, Fin.val_zero, Fin.val_add_one_of_lt h, Fin.val_one]
  omega

/-- **The Bondy–Chvátal closure lemma.** If `deg u + deg v ≥ n` and `G + uv` is Hamiltonian,
then `G` is Hamiltonian. -/
theorem isHamiltonian_of_sup_edge (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V}
    (h3 : 3 ≤ Fintype.card V) (hdeg : Fintype.card V ≤ G.degree u + G.degree v)
    (hH : (G ⊔ edge u v).IsHamiltonian) : G.IsHamiltonian := by
  obtain ⟨k, hk⟩ : ∃ k, Fintype.card V = k + 2 + 1 := ⟨Fintype.card V - 3, by omega⟩
  obtain ⟨c, hc⟩ := exists_arrangement hk hH
  have hgap : ∀ i ∈ gaps G c, (c i = u ∧ c (i + 1) = v) ∨ (c i = v ∧ c (i + 1) = u) := by
    intro i hi
    have h1 := hc i
    rw [sup_adj, edge_adj] at h1
    rcases h1 with h | ⟨h, -⟩
    · exact absurd h ((mem_gaps G).1 hi)
    · exact h
  have hcard : #(gaps G c) ≤ 1 := by
    rw [card_le_one]
    intro i hi j hj
    have key : ∀ a b : Fin (k + 2 + 1), b = a + 1 → a = b + 1 → False := fun a b h1 h2' => by
      apply one_add_one_ne_zero' k
      have : a + (1 + 1) = a + 0 := by
        rw [add_zero, ← add_assoc, ← h1]
        exact h2'.symm
      exact add_left_cancel this
    rcases hgap i hi with ⟨hi1, hi2⟩ | ⟨hi1, hi2⟩ <;>
      rcases hgap j hj with ⟨hj1, hj2⟩ | ⟨hj1, hj2⟩
    · exact c.injective (hi1.trans hj1.symm)
    · exact (key i j (c.injective (hj1.trans hi2.symm)) (c.injective (hi1.trans hj2.symm))).elim
    · exact (key i j (c.injective (hj1.trans hi2.symm)) (c.injective (hi1.trans hj2.symm))).elim
    · exact c.injective (hi1.trans hj1.symm)
  by_cases hg : (gaps G c).Nonempty
  · obtain ⟨i, hi⟩ := hg
    have hO : Fintype.card V ≤ G.degree (c i) + G.degree (c (i + 1)) := by
      rcases hgap i hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]; exact hdeg
      · rw [h1, h2]; omega
    obtain ⟨c', hc'⟩ := exists_card_gaps_lt G hk c hi hO
    have h0 : gaps G c' = ∅ := card_eq_zero.1 (by omega)
    refine isHamiltonian_of_arrangement G hk c' fun j => ?_
    by_contra h
    have : j ∈ gaps G c' := (mem_gaps G).2 h
    simp [h0] at this
  · refine isHamiltonian_of_arrangement G hk c fun j => ?_
    by_contra h
    exact hg ⟨j, (mem_gaps G).2 h⟩

/-- Chvátal's degree condition, in counting form: for `1 ≤ i < n / 2`, if at least `i` vertices
have degree `≤ i`, then fewer than `n - i` vertices have degree `< n - i`. -/
def ChvatalCond (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ i, 1 ≤ i → 2 * i < Fintype.card V → i ≤ #{v | G.degree v ≤ i} →
    #{v | G.degree v < Fintype.card V - i} < Fintype.card V - i

theorem isHamiltonian_top (h3 : 3 ≤ Fintype.card V) : (⊤ : SimpleGraph V).IsHamiltonian :=
  isHamiltonian_of_ore ⊤ h3 fun u v huv h => absurd ((top_adj u v).2 huv) h

/-- **Chvátal's theorem.** A graph on `n ≥ 3` vertices satisfying Chvátal's degree condition is
Hamiltonian. -/
theorem isHamiltonian_of_chvatal (G : SimpleGraph V) [DecidableRel G.Adj]
    (h3 : 3 ≤ Fintype.card V) (hC : ChvatalCond G) : G.IsHamiltonian := by
  classical
  set n := Fintype.card V with hn
  by_contra hG
  -- a maximal non-Hamiltonian supergraph
  obtain ⟨H, hH, hmax⟩ := exists_max_image
    ({H | G ≤ H ∧ ¬ H.IsHamiltonian} : Finset (SimpleGraph V))
    (fun H => #({p | H.Adj p.1 p.2} : Finset (V × V)))
    ⟨G, by simp [hG]⟩
  simp only [mem_filter, mem_univ, true_and] at hH hmax
  obtain ⟨hGH, hHn⟩ := hH
  have hdegGH : ∀ x, G.degree x ≤ H.degree x := fun x => degree_le_of_le hGH
  -- every non-adjacent pair of `H` has degree sum `< n`
  have hpair : ∀ u v, u ≠ v → ¬ H.Adj u v → H.degree u + H.degree v < n := by
    intro u v huv hnadj
    by_contra hge
    push Not at hge
    refine hHn (isHamiltonian_of_sup_edge H h3 hge ?_)
    by_contra hH'
    have h1 := hmax (H ⊔ edge u v) ⟨le_sup_of_le_left hGH, hH'⟩
    have hlt : H ≤ H ⊔ edge u v := le_sup_left
    have hss : ({p | H.Adj p.1 p.2} : Finset (V × V)) ⊂
        ({p | (H ⊔ edge u v).Adj p.1 p.2} : Finset (V × V)) := by
      refine Finset.ssubset_iff_subset_ne.2 ⟨fun p hp => ?_, fun h => ?_⟩
      · simp only [mem_filter, mem_univ, true_and] at hp ⊢
        exact hlt hp
      · have : (u, v) ∈ ({p | (H ⊔ edge u v).Adj p.1 p.2} : Finset (V × V)) := by
          simp [edge_adj, huv]
        rw [← h] at this
        simp only [mem_filter, mem_univ, true_and] at this
        exact hnadj this
    exact absurd h1 (not_le.2 (by convert card_lt_card hss))
  -- `H` is not complete
  obtain ⟨u₀, v₀, huv₀, hnadj₀⟩ : ∃ u v, u ≠ v ∧ ¬ H.Adj u v := by
    by_contra h
    push Not at h
    have : H = ⊤ := by
      ext u v
      simp only [top_adj]
      exact ⟨H.ne_of_adj, h u v⟩
    exact hHn (this ▸ isHamiltonian_top h3)
  -- a non-adjacent pair of maximal degree sum
  obtain ⟨⟨u₁, v₁⟩, hp, hpmax⟩ := exists_max_image
    ({p | p.1 ≠ p.2 ∧ ¬ H.Adj p.1 p.2} : Finset (V × V))
    (fun p => H.degree p.1 + H.degree p.2) ⟨(u₀, v₀), by simp [huv₀, hnadj₀]⟩
  simp only [mem_filter, mem_univ, true_and] at hp hpmax
  have key : ∀ u v, u ≠ v → ¬ H.Adj u v →
      (∀ x y, x ≠ y → ¬ H.Adj x y → H.degree x + H.degree y ≤ H.degree u + H.degree v) →
      H.degree u ≤ H.degree v → False := by
    intro u v huv hnadj hm hle
    have hs := hpair u v huv hnadj
    -- the non-neighbours of `v` have degree `≤ deg u`
    have hA : n - 1 - H.degree v ≤ #{x | G.degree x ≤ H.degree u} := by
      have hW : #(univ \ insert v (H.neighborFinset v)) = n - 1 - H.degree v := by
        rw [card_sdiff_of_subset (subset_univ _), card_insert_of_notMem (by simp),
          card_neighborFinset_eq_degree, card_univ]
        omega
      rw [← hW]
      refine card_le_card fun w hw => ?_
      simp only [mem_sdiff, mem_univ, mem_insert, mem_neighborFinset, true_and, not_or] at hw
      simp only [mem_filter, mem_univ, true_and]
      have := hm w v hw.1 (fun h => hw.2 h.symm)
      have := hdegGH w
      omega
    -- the non-neighbours of `u`, and `u`, have degree `< n - deg u`
    have hB : n - H.degree u ≤ #{x | G.degree x < n - H.degree u} := by
      have hX : #(univ \ H.neighborFinset u) = n - H.degree u := by
        rw [card_sdiff_of_subset (subset_univ _), card_neighborFinset_eq_degree, card_univ]
      rw [← hX]
      refine card_le_card fun w hw => ?_
      simp only [mem_sdiff, mem_univ, mem_neighborFinset, true_and] at hw
      simp only [mem_filter, mem_univ, true_and]
      have := hdegGH w
      by_cases hwu : w = u
      · subst hwu; omega
      · have := hm u w (Ne.symm hwu) hw
        omega
    rcases Nat.eq_zero_or_pos (H.degree u) with h0 | hpos
    · -- `u` is isolated in `H`: use `i = 1`
      have hv : H.degree v ≤ n - 2 := by
        have : insert u (insert v (H.neighborFinset v)) ⊆ univ := subset_univ _
        have h := card_le_card this
        rw [card_insert_of_notMem, card_insert_of_notMem (by simp),
          card_neighborFinset_eq_degree, card_univ] at h
        · omega
        · simp only [mem_insert, mem_neighborFinset, not_or]
          exact ⟨huv, fun h => hnadj h.symm⟩
      have h1 : 1 ≤ #{x | G.degree x ≤ 1} :=
        card_pos.2 ⟨u, by simp only [mem_filter, mem_univ, true_and]; have := hdegGH u; omega⟩
      have h2 : n - 1 ≤ #{x | G.degree x < n - 1} := by
        calc n - 1 ≤ #(univ : Finset V) := by rw [card_univ]; omega
          _ ≤ _ := card_le_card fun w _ => by
            simp only [mem_filter, mem_univ, true_and]
            have := hdegGH w
            by_cases hwu : w = u
            · subst hwu; omega
            · have hwadj : ¬ H.Adj u w := fun h => by
                have := H.degree_pos_iff_exists_adj u |>.2 ⟨w, h⟩
                omega
              have := hm u w (Ne.symm hwu) hwadj
              omega
      have := hC 1 le_rfl (by omega) h1
      rw [← hn] at this
      omega
    · have := hC (H.degree u) hpos (by omega) (by omega)
      rw [← hn] at this
      omega
  rcases le_total (H.degree u₁) (H.degree v₁) with hle | hle
  · exact key u₁ v₁ hp.1 hp.2 (fun x y hxy h => hpmax (x, y) ⟨hxy, h⟩) hle
  · exact key v₁ u₁ (Ne.symm hp.1) (fun h => hp.2 h.symm)
      (fun x y hxy h => by have := hpmax (x, y) ⟨hxy, h⟩; dsimp only at this; omega) hle

end Chvatal
