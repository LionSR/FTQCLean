/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Abel

/-!
# Ore's and Dirac's theorems on Hamiltonian cycles

**Theorem** (`Ore.isHamiltonian_of_ore`, Ore 1960). A graph on `n ≥ 3` vertices in which
`deg u + deg v ≥ n` for every pair of distinct non-adjacent vertices is Hamiltonian.

**Corollary** (`Ore.isHamiltonian_of_dirac`, Dirac 1952). A graph on `n ≥ 3` vertices of minimum
degree at least `n / 2` is Hamiltonian.

**Proof** (Palmer's gap-closing argument). Arrange the vertices in a cyclic order
`c 0, c 1, …, c n-1` and call a position `i` a *gap* if `c i` and `c (i+1)` are not adjacent. If
there is a gap, rotate it to the last position, so that `v = c (n-1)` and `w = c 0` are distinct
and non-adjacent. The sets `{j | v ∼ c j}` and `{j | w ∼ c (j+1)}` have sizes `deg v` and `deg w`,
summing to at least `n`, and both avoid `n - 1`; so they meet in some `j < n - 1`. Reversing the
segment `c 0, …, c j` replaces the pairs `(c (n-1), c 0)` and `(c j, c (j+1))` by the edges
`(c (n-1), c j)` and `(c 0, c (j+1))` and keeps the other pairs (up to orientation), so the
number of gaps drops (`Ore.card_gaps_rev`). By induction there is an arrangement without gaps:
a Hamiltonian cycle.

## References

* O. Ore, *Note on Hamilton circuits*, Amer. Math. Monthly 67 (1960).
* G. A. Dirac, *Some theorems on abstract graphs*, Proc. London Math. Soc. 2 (1952).
* E. M. Palmer, *The hidden algorithm of Ore's theorem on Hamiltonian cycles*, Comput. Math.
  Appl. 34 (1997).
-/

open Finset SimpleGraph

namespace Ore

variable {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] {m : ℕ}

/-- The gaps of a cyclic arrangement: positions `i` with `c i ≁ c (i + 1)`. -/
def gaps (c : Fin (m + 1) → V) : Finset (Fin (m + 1)) := {i | ¬ G.Adj (c i) (c (i + 1))}

theorem mem_gaps {c : Fin (m + 1) → V} {i : Fin (m + 1)} :
    i ∈ gaps G c ↔ ¬ G.Adj (c i) (c (i + 1)) := by
  simp [gaps]

/-- Rotation does not change the number of gaps. -/
theorem card_gaps_rotate (c : Fin (m + 1) → V) (k : Fin (m + 1)) :
    #(gaps G (fun i => c (i + k))) = #(gaps G c) := by
  refine card_bij' (fun i _ => i + k) (fun i _ => i - k) (fun i hi => ?_) (fun i hi => ?_)
    (fun i _ => by simp) (fun i _ => by simp)
  · rw [mem_gaps] at hi ⊢
    rwa [show i + 1 + k = i + k + 1 by abel] at hi
  · rw [mem_gaps] at hi ⊢
    rwa [sub_add_cancel, show i - k + 1 + k = i + 1 by abel]

/-- Reverse the initial segment `0, …, j`. -/
def rev (j i : Fin (m + 1)) : Fin (m + 1) := if i ≤ j then j - i else i

theorem val_rev_of_le {j i : Fin (m + 1)} (h : i ≤ j) : (rev j i).val = j.val - i.val := by
  simp only [rev, h, ↓reduceIte]
  exact Fin.coe_sub_iff_le.2 h

theorem rev_of_lt {j i : Fin (m + 1)} (h : j < i) : rev j i = i := by
  simp [rev, not_le.2 h]

theorem rev_rev (j i : Fin (m + 1)) : rev j (rev j i) = i := by
  by_cases h : i ≤ j
  · have h1 : rev j i ≤ j := by
      rw [Fin.le_iff_val_le_val, val_rev_of_le h]; omega
    rw [Fin.le_iff_val_le_val] at h
    ext; rw [val_rev_of_le h1, val_rev_of_le (Fin.le_iff_val_le_val.2 h)]; omega
  · rw [rev_of_lt (not_le.1 h), rev_of_lt (not_le.1 h)]

/-- The reversal as a permutation. -/
def revEquiv (j : Fin (m + 1)) : Fin (m + 1) ≃ Fin (m + 1) :=
  ⟨rev j, rev j, rev_rev j, rev_rev j⟩

theorem val_sub_succ {j i : Fin (m + 1)} (h : i < j) : (j - (i + 1)).val = j.val - i.val - 1 := by
  have hi : i < Fin.last m := lt_of_lt_of_le h (Fin.le_last j)
  have h1 : (i + 1).val = i.val + 1 := Fin.val_add_one_of_lt hi
  have h2 : i + 1 ≤ j := by rw [Fin.le_iff_val_le_val, h1]; exact h
  rw [Fin.coe_sub_iff_le.2 h2, h1]; omega

/-- **The reversal step.** If the last position is a gap, `c (n-1) ∼ c j` and `c 0 ∼ c (j+1)`
for some `j < n - 1`, then reversing `c 0, …, c j` strictly decreases the number of gaps. -/
theorem card_gaps_rev (c : Fin (m + 1) → V) (j : Fin (m + 1)) (hj : j < Fin.last m)
    (hlast : Fin.last m ∈ gaps G c)
    (h1 : G.Adj (c (Fin.last m)) (c j)) (h2 : G.Adj (c 0) (c (j + 1))) :
    #(gaps G (c ∘ rev j)) < #(gaps G c) := by
  have hjm : j.val < m := hj
  have hj1 : (j + 1).val = j.val + 1 := Fin.val_add_one_of_lt hj
  let φ : Fin (m + 1) → Fin (m + 1) := fun i => if i < j then j - (i + 1) else i
  have key : Set.MapsTo φ (gaps G (c ∘ rev j)) ((gaps G c).erase (Fin.last m)) := by
    intro i hi
    simp only [mem_coe, mem_gaps, Function.comp] at hi
    rw [mem_coe, mem_erase, mem_gaps]
    rcases lt_trichotomy i j with hij | rfl | hij
    · -- inside the reversed segment
      have hiv : i.val < j.val := hij
      have hφ : φ i = j - (i + 1) := by simp [φ, hij]
      rw [hφ]
      set t := j - (i + 1) with ht
      have htv : t.val = j.val - i.val - 1 := val_sub_succ hij
      have htl : t < Fin.last m := by
        rw [Fin.lt_def, htv, Fin.val_last]; omega
      have ht1 : (t + 1).val = t.val + 1 := Fin.val_add_one_of_lt htl
      have hi1 : (i + 1).val = i.val + 1 :=
        Fin.val_add_one_of_lt (lt_of_lt_of_le hij (Fin.le_last j))
      have e1 : rev j i = t + 1 := by
        ext; rw [val_rev_of_le hij.le, ht1, htv]; omega
      have e2 : rev j (i + 1) = t := by
        ext; rw [val_rev_of_le (by rw [Fin.le_iff_val_le_val, hi1]; omega), htv, hi1]; omega
      rw [e1, e2] at hi
      refine ⟨?_, fun h => hi h.symm⟩
      exact ne_of_lt htl
    · -- the junction `c 0, c (j+1)`
      exfalso
      have e1 : rev i i = 0 := by ext; rw [val_rev_of_le le_rfl]; simp
      have e2 : rev i (i + 1) = i + 1 := rev_of_lt (by rw [Fin.lt_def, hj1]; omega)
      rw [e1, e2] at hi
      exact hi h2
    · by_cases hil : i = Fin.last m
      · -- the junction `c (n-1), c j`
        exfalso
        subst hil
        have e1 : rev j (Fin.last m) = Fin.last m := rev_of_lt hij
        have e2 : rev j 0 = j := by ext; rw [val_rev_of_le (Fin.zero_le _)]; simp
        rw [e1, Fin.last_add_one, e2] at hi
        exact hi h1
      · -- outside the reversed segment
        have hφ : φ i = i := by simp [φ, not_lt.2 hij.le]
        have hil' : i < Fin.last m := lt_of_le_of_ne (Fin.le_last i) hil
        have hi1 : (i + 1).val = i.val + 1 := Fin.val_add_one_of_lt hil'
        have e2 : rev j (i + 1) = i + 1 := rev_of_lt (by
          rw [Fin.lt_def, hi1]; have : j.val < i.val := hij; omega)
        rw [rev_of_lt hij, e2] at hi
        rw [hφ]
        exact ⟨hil, hi⟩
  have inj : Set.InjOn φ (gaps G (c ∘ rev j)) := by
    intro i _ i' _ h
    simp only [φ] at h
    by_cases hi : i < j <;> by_cases hi' : i' < j <;> simp only [hi, hi', ↓reduceIte] at h
    · have := congrArg Fin.val h
      rw [val_sub_succ hi, val_sub_succ hi'] at this
      have : i.val < j.val := hi
      have : i'.val < j.val := hi'
      ext; omega
    · have := congrArg Fin.val h
      rw [val_sub_succ hi] at this
      have : j.val ≤ i'.val := not_lt.1 hi'
      omega
    · have := congrArg Fin.val h
      rw [val_sub_succ hi'] at this
      have : j.val ≤ i.val := not_lt.1 hi
      omega
    · exact h
  calc #(gaps G (c ∘ rev j)) ≤ #((gaps G c).erase (Fin.last m)) :=
        card_le_card_of_injOn φ key inj
    _ < #(gaps G c) := card_erase_lt_of_mem hlast

variable [Fintype V]

/-- **The degree step.** If the two vertices around the last position of a bijective arrangement
are non-adjacent (a gap) with degree sum at least `n`, there is `j < n - 1` with `c (n-1) ∼ c j` and
`c 0 ∼ c (j+1)`. -/
theorem exists_rev (hm : Fintype.card V = m + 1) (c : Fin (m + 1) ≃ V)
    (hO : Fintype.card V ≤ G.degree (c (Fin.last m)) + G.degree (c 0)) :
    ∃ j < Fin.last m, G.Adj (c (Fin.last m)) (c j) ∧ G.Adj (c 0) (c (j + 1)) := by
  classical
  set v := c (Fin.last m) with hv
  set w := c 0 with hw
  set N1 : Finset (Fin (m + 1)) := {i | G.Adj v (c i)} with hN1def
  set N2 : Finset (Fin (m + 1)) := {i | G.Adj w (c (i + 1))} with hN2def
  have hN1 : #N1 = G.degree v := by
    rw [← card_neighborFinset_eq_degree]
    refine card_bij (fun i _ => c i) (fun i hi => ?_) (fun a _ b _ h => c.injective h)
      (fun b hb => ⟨c.symm b, ?_, by simp⟩)
    · simpa [N1] using hi
    · simpa [N1] using hb
  have hN2 : #N2 = G.degree w := by
    rw [← card_neighborFinset_eq_degree]
    refine card_bij (fun i _ => c (i + 1)) (fun i hi => ?_)
      (fun a _ b _ h => add_right_cancel (c.injective h)) (fun b hb => ⟨c.symm b - 1, ?_, by simp⟩)
    · simpa [N2] using hi
    · simpa [N2] using hb
  have hsub : N1 ∪ N2 ⊆ univ.erase (Fin.last m) := by
    intro i hi
    simp only [mem_erase, mem_univ, and_true]
    rintro rfl
    rcases mem_union.1 hi with h | h
    · simp [N1, ← hv] at h
    · simp [N2, Fin.last_add_one, ← hw] at h
  have hcard := card_le_card hsub
  rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at hcard
  have hui := card_union_add_card_inter N1 N2
  obtain ⟨j, hj⟩ : (N1 ∩ N2).Nonempty := by rw [← card_pos]; omega
  rw [mem_inter] at hj
  have hjl : j ≠ Fin.last m := fun h => by
    have := hsub (mem_union_left _ hj.1)
    simp [h] at this
  exact ⟨j, lt_of_le_of_ne (Fin.le_last j) hjl, by simpa [N1] using hj.1,
    by simpa [N2] using hj.2⟩

/-- **One closing step.** If position `i` is a gap of a bijective arrangement and the two
vertices around it have degree sum at least `n`, some arrangement has fewer gaps. -/
theorem exists_card_gaps_lt (hm : Fintype.card V = m + 1) (c : Fin (m + 1) ≃ V)
    {i : Fin (m + 1)} (hi : i ∈ gaps G c)
    (hO : Fintype.card V ≤ G.degree (c i) + G.degree (c (i + 1))) :
    ∃ c' : Fin (m + 1) ≃ V, #(gaps G c') < #(gaps G c) := by
  let c₁ : Fin (m + 1) ≃ V := (Equiv.addRight (i + 1)).trans c
  have hc₁ : ∀ x, c₁ x = c (x + (i + 1)) := fun x => rfl
  have hli : Fin.last m + (i + 1) = i := by
    rw [show Fin.last m + (i + 1) = (Fin.last m + 1) + i by abel, Fin.last_add_one, zero_add]
  have hlast : Fin.last m ∈ gaps G c₁ := by
    rw [mem_gaps, hc₁, hc₁, Fin.last_add_one, zero_add, hli]
    exact (mem_gaps G).1 hi
  have hcard1 : #(gaps G c₁) = #(gaps G c) := card_gaps_rotate G c (i + 1)
  have hO₁ : Fintype.card V ≤ G.degree (c₁ (Fin.last m)) + G.degree (c₁ 0) := by
    rwa [hc₁, hc₁, hli, zero_add]
  obtain ⟨j, hj, h1, h2⟩ := exists_rev G hm c₁ hO₁
  refine ⟨(revEquiv j).trans c₁, ?_⟩
  rw [← hcard1]
  exact card_gaps_rev G c₁ j hj hlast h1 h2

omit [Fintype V] in
/-- An arrangement without gaps. -/
theorem exists_cycle_of_gaps
    (hstep : ∀ c : Fin (m + 1) ≃ V, (gaps G c).Nonempty →
      ∃ c' : Fin (m + 1) ≃ V, #(gaps G c') < #(gaps G c))
    (c₀ : Fin (m + 1) ≃ V) :
    ∃ c : Fin (m + 1) ≃ V, ∀ i, G.Adj (c i) (c (i + 1)) := by
  suffices H : ∀ k, ∀ c : Fin (m + 1) ≃ V, #(gaps G c) = k →
      ∃ c : Fin (m + 1) ≃ V, ∀ i, G.Adj (c i) (c (i + 1)) from H _ c₀ rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro c hk
  by_cases hg : (gaps G c).Nonempty
  · obtain ⟨c', hc'⟩ := hstep c hg
    exact ih _ (hk ▸ hc') c' rfl
  · refine ⟨c, fun i => ?_⟩
    by_contra h
    exact hg ⟨i, (mem_gaps G).2 h⟩

/-- **Ore's theorem, cyclic form.** Under the Ore condition the vertices admit a cyclic order in
which consecutive vertices are adjacent. -/
theorem exists_cycle
    (hOre : ∀ u v, u ≠ v → ¬ G.Adj u v → Fintype.card V ≤ G.degree u + G.degree v)
    (hm : Fintype.card V = m + 1) (hm1 : 1 ≤ m) :
    ∃ c : Fin (m + 1) ≃ V, ∀ i, G.Adj (c i) (c (i + 1)) := by
  refine exists_cycle_of_gaps G (fun c ⟨i, hi⟩ => ?_) (Fintype.equivFinOfCardEq hm).symm
  refine exists_card_gaps_lt G hm c hi (hOre _ _ ?_ ((mem_gaps G).1 hi))
  refine c.injective.ne fun h => ?_
  have := congrArg Fin.val h
  rw [Fin.val_add_one] at this
  split_ifs at this with h
  · rw [h, Fin.val_last] at this; omega
  · omega

omit [DecidableRel G.Adj] in
/-- A cyclic arrangement of all vertices with consecutive vertices adjacent is a Hamiltonian
cycle. -/
theorem isHamiltonian_of_arrangement [DecidableEq V] {k : ℕ}
    (hk : Fintype.card V = k + 2 + 1) (c : Fin (k + 2 + 1) ≃ V)
    (hc : ∀ i, G.Adj (c i) (c (i + 1))) : G.IsHamiltonian := by
  rw [isHamiltonian_iff_cycleGraph_isContained (by omega), hk]
  refine ⟨⟨c, fun {a b} hab => ?_⟩, c.injective⟩
  rcases cycleGraph_adj'.1 hab with h | h
  · have : a = b + 1 := by
      have : a - b = 1 := Fin.ext (by rw [h, Fin.val_one])
      rw [← this]
      exact (add_sub_cancel b a).symm
    rw [this]
    exact (hc b).symm
  · have : b = a + 1 := by
      have : b - a = 1 := Fin.ext (by rw [h, Fin.val_one])
      rw [← this]
      exact (add_sub_cancel a b).symm
    rw [this]
    exact hc a

/-- **Ore's theorem.** A graph on `n ≥ 3` vertices with `deg u + deg v ≥ n` for all distinct
non-adjacent `u, v` is Hamiltonian. -/
theorem isHamiltonian_of_ore [DecidableEq V] (h3 : 3 ≤ Fintype.card V)
    (hOre : ∀ u v, u ≠ v → ¬ G.Adj u v → Fintype.card V ≤ G.degree u + G.degree v) :
    G.IsHamiltonian := by
  obtain ⟨k, hk⟩ : ∃ k, Fintype.card V = k + 2 + 1 := ⟨Fintype.card V - 3, by omega⟩
  obtain ⟨c, hc⟩ := exists_cycle G hOre hk (by omega)
  exact isHamiltonian_of_arrangement G hk c hc

/-- **Dirac's theorem.** A graph on `n ≥ 3` vertices of minimum degree at least `n / 2` is
Hamiltonian. -/
theorem isHamiltonian_of_dirac [DecidableEq V] (h3 : 3 ≤ Fintype.card V)
    (hδ : ∀ v, Fintype.card V ≤ 2 * G.degree v) : G.IsHamiltonian :=
  isHamiltonian_of_ore G h3 fun u v _ _ => by
    have := hδ u
    have := hδ v
    omega

end Ore
