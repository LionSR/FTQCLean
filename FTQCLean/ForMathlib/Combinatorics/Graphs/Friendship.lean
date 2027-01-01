/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.Graphs.SRGIntegrality

/-!
# The friendship theorem

**Theorem** (`Friendship.exists_politician`, Erdős–Rényi–Sós). In a finite nonempty graph in
which every two distinct vertices have exactly one common neighbour, some vertex is adjacent to
all others. (The graph is then a windmill: triangles sharing a common vertex.)

**Proof.**

* *Non-adjacent vertices have equal degree* (`Friendship.degree_le_of_not_adj`): for
  `u ≁ v`, sending a neighbour `w` of `u` to the common neighbour of `w` and `v` is injective,
  since two neighbours of `u` with the same image would have two common neighbours.
* *Without a universal vertex the graph is regular* (`Friendship.degree_eq`): if
  `deg u ≠ deg v`, every other vertex is adjacent to `u` or `v`; with `w` the common neighbour of
  `u` and `v`, one of `u`, `v` differs in degree from `w`, and this forces it to be universal.
* *Regular friendship graphs are triangles.* A `k`-regular friendship graph is strongly regular
  with parameters `(n, k, 1, 1)`, so `n = k² - k + 1`. By the integrality condition
  (`SRGIntegrality.exists_sq_eq_and_dvd`), `4 (k - 1) = s²` with `s ∣ 2k`. Then `s ∣ 4`, so
  `k = 2` and `n = 3`: a triangle, which has a universal vertex after all.

## References

* P. Erdős, A. Rényi and V. T. Sós, *On a problem of graph theory*, Studia Sci. Math. Hungar. 1
  (1966).
* M. Aigner and G. M. Ziegler, *Proofs from THE BOOK*, Ch. 44.
-/

open Finset SimpleGraph

namespace Friendship

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The friendship condition. -/
def IsFriendship : Prop :=
  ∀ u v, u ≠ v → #(G.neighborFinset u ∩ G.neighborFinset v) = 1

variable {G}

theorem two_le_of_mem {u v a b : V} (hab : a ≠ b) (ha : a ∈ G.neighborFinset u ∩ G.neighborFinset v)
    (hb : b ∈ G.neighborFinset u ∩ G.neighborFinset v) :
    2 ≤ #(G.neighborFinset u ∩ G.neighborFinset v) := by
  have : ({a, b} : Finset V) ⊆ G.neighborFinset u ∩ G.neighborFinset v := by
    intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
  have h := card_le_card this
  rwa [card_pair hab] at h

/-- **Non-adjacent vertices: `deg u ≤ deg v`.** -/
theorem degree_le_of_not_adj (hG : IsFriendship G) {u v : V} (hn : ¬ G.Adj u v) :
    G.degree u ≤ G.degree v := by
  have hwv : ∀ w ∈ G.neighborFinset u, w ≠ v := fun w hw h => by
    rw [mem_neighborFinset, h] at hw; exact hn hw
  have hz : ∀ w ∈ G.neighborFinset u, ∃ z, G.neighborFinset w ∩ G.neighborFinset v = {z} :=
    fun w hw => card_eq_one.1 (hG w v (hwv w hw))
  classical
  let f : V → V := fun w => if h : w ∈ G.neighborFinset u then (hz w h).choose else w
  have hf : ∀ w (h : w ∈ G.neighborFinset u),
      G.neighborFinset w ∩ G.neighborFinset v = {f w} := fun w h => by
    simp only [f, h, ↓reduceDIte]; exact (hz w h).choose_spec
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  refine card_le_card_of_injOn f (fun w hw => ?_) fun w₁ hw₁ w₂ hw₂ heq => ?_
  · have := (hf w hw).symm ▸ mem_singleton_self (f w)
    exact (mem_inter.1 this).2
  · by_contra hne
    have h1 : f w₁ ∈ G.neighborFinset w₁ ∩ G.neighborFinset v := by
      rw [hf w₁ hw₁]; exact mem_singleton_self _
    have h2 : f w₂ ∈ G.neighborFinset w₂ ∩ G.neighborFinset v := by
      rw [hf w₂ hw₂]; exact mem_singleton_self _
    rw [← heq] at h2
    have hz1 : f w₁ ∈ G.neighborFinset w₁ ∩ G.neighborFinset w₂ :=
      mem_inter.2 ⟨(mem_inter.1 h1).1, (mem_inter.1 h2).1⟩
    have a1 : G.Adj u w₁ := (mem_neighborFinset _ _ _).1 hw₁
    have a2 : G.Adj u w₂ := (mem_neighborFinset _ _ _).1 hw₂
    have hu : u ∈ G.neighborFinset w₁ ∩ G.neighborFinset w₂ := by
      rw [mem_inter, mem_neighborFinset, mem_neighborFinset]
      exact ⟨a1.symm, a2.symm⟩
    have hzu : f w₁ ≠ u := fun h => by
      have := (mem_inter.1 h1).2
      rw [h, mem_neighborFinset] at this
      exact hn this.symm
    have := two_le_of_mem hzu hz1 hu
    rw [hG w₁ w₂ hne] at this
    omega

theorem degree_eq_of_not_adj (hG : IsFriendship G) {u v : V} (hn : ¬ G.Adj u v) :
    G.degree u = G.degree v :=
  le_antisymm (degree_le_of_not_adj hG hn) (degree_le_of_not_adj hG fun h => hn h.symm)

theorem adj_or_adj (hG : IsFriendship G) {u v : V} (hd : G.degree u ≠ G.degree v) (x : V) :
    G.Adj x u ∨ G.Adj x v := by
  by_contra h
  push Not at h
  exact hd ((degree_eq_of_not_adj hG h.1).symm.trans (degree_eq_of_not_adj hG h.2))

theorem adj_of_degree_ne (hG : IsFriendship G) {u v : V} (hd : G.degree u ≠ G.degree v) :
    G.Adj u v := by
  by_contra h
  exact hd (degree_eq_of_not_adj hG h)

/-- The key configuration: `u` is universal. -/
theorem universal_of (hG : IsFriendship G) {u v w : V} (hd : G.degree u ≠ G.degree v)
    (hw : G.neighborFinset u ∩ G.neighborFinset v = {w}) (hdw : G.degree w ≠ G.degree u) :
    ∀ x, x ≠ u → G.Adj u x := by
  have hwmem : w ∈ G.neighborFinset u ∩ G.neighborFinset v := hw ▸ mem_singleton_self w
  have hwu : G.Adj u w := by simpa using (mem_inter.1 hwmem).1
  have hwv : G.Adj v w := by simpa using (mem_inter.1 hwmem).2
  have huv : G.Adj u v := adj_of_degree_ne hG hd
  intro x hxu
  by_cases hxv : x = v
  · rw [hxv]; exact huv
  by_cases hxw : x = w
  · rw [hxw]; exact hwu
  rcases adj_or_adj hG hd x with h | h
  · exact h.symm
  · by_contra hnu
    have hxw' : G.Adj x w := by
      rcases adj_or_adj hG hdw.symm x with h' | h'
      · exact absurd h'.symm hnu
      · exact h'
    have hvw : v ≠ w := fun h => G.irrefl (h ▸ hwv)
    have h1 : u ∈ G.neighborFinset v ∩ G.neighborFinset w := by
      simp only [mem_inter, mem_neighborFinset]; exact ⟨huv.symm, hwu.symm⟩
    have h2 : x ∈ G.neighborFinset v ∩ G.neighborFinset w := by
      simp only [mem_inter, mem_neighborFinset]; exact ⟨h.symm, hxw'.symm⟩
    have := two_le_of_mem (Ne.symm hxu) h1 h2
    rw [hG v w hvw] at this
    omega

/-- **Without a universal vertex, a friendship graph is regular.** -/
theorem degree_eq (hG : IsFriendship G) (hno : ∀ v, ∃ w, w ≠ v ∧ ¬ G.Adj v w) (u v : V) :
    G.degree u = G.degree v := by
  by_contra hd
  have huv : u ≠ v := fun h => hd (h ▸ rfl)
  obtain ⟨w, hw⟩ := card_eq_one.1 (hG u v huv)
  by_cases hdw : G.degree w = G.degree u
  · have hdw' : G.degree w ≠ G.degree v := fun h => hd (hdw.symm.trans h)
    rw [inter_comm] at hw
    obtain ⟨x, hxv, hx⟩ := hno v
    exact hx (universal_of hG (Ne.symm hd) hw hdw' x hxv)
  · obtain ⟨x, hxu, hx⟩ := hno u
    exact hx (universal_of hG hd hw hdw x hxu)

omit [DecidableEq V] in
/-- A vertex of degree `n - 1` is universal. -/
theorem universal_of_degree (v : V) (hv : G.degree v + 1 = Fintype.card V) :
    ∀ w, w ≠ v → G.Adj v w := by
  classical
  have hsub : G.neighborFinset v ⊆ univ.erase v := fun w hw =>
    mem_erase.2 ⟨fun h => by rw [h] at hw; simp at hw, mem_univ _⟩
  have heq := eq_of_subset_of_card_le hsub (by
    rw [card_erase_of_mem (mem_univ _), card_univ, card_neighborFinset_eq_degree]; omega)
  intro w hw
  have : w ∈ G.neighborFinset v := heq ▸ mem_erase.2 ⟨hw, mem_univ _⟩
  simpa using this

/-- A `k`-regular friendship graph is strongly regular with parameters `(n, k, 1, 1)`. -/
theorem isSRGWith (hG : IsFriendship G) {k : ℕ} (hreg : G.IsRegularOfDegree k) :
    G.IsSRGWith (Fintype.card V) k 1 1 := by
  have h : ∀ u v, u ≠ v → Fintype.card (G.commonNeighbors u v) = 1 := fun u v huv => by
    rw [SRGIntegrality.card_commonNeighbors_eq, hG u v huv]
  exact ⟨rfl, hreg, fun u v huv => h u v huv.ne, fun u v huv _ => h u v huv⟩

/-- **The friendship theorem.** -/
theorem exists_politician [Nonempty V] (hG : IsFriendship G) : ∃ v, ∀ w, w ≠ v → G.Adj v w := by
  by_contra hno
  push Not at hno
  have hno' : ∀ v, ∃ w, w ≠ v ∧ ¬ G.Adj v w := hno
  obtain ⟨v₀⟩ := ‹Nonempty V›
  set k := G.degree v₀
  have hsrg := isSRGWith hG (k := k) fun v => degree_eq hG hno' v v₀
  have hn : (Fintype.card V : ℤ) = (k : ℤ) ^ 2 - k + 1 := by
    have h := SRGIntegrality.param hsrg
    have : ((Fintype.card V : ℤ) : ℝ) = ((k : ℤ) ^ 2 - k + 1 : ℤ) := by
      push_cast at h ⊢; linarith
    exact_mod_cast this
  obtain ⟨w, hw, hnw⟩ := hno' v₀
  -- small degrees: a single vertex, which is universal
  have hk2 : 2 ≤ k := by
    by_contra hk
    have hcard : Fintype.card V = 1 := by interval_cases k <;> simp at hn <;> omega
    exact hw (Fintype.card_le_one_iff.1 hcard.le w v₀)
  obtain ⟨s, hs, hsk⟩ := SRGIntegrality.exists_sq_eq_and_dvd hsrg (by push_cast; omega)
    (by push_cast; omega)
  push_cast at hs hsk
  have hs4 : s ∣ 4 := by
    have h1 : (s : ℤ) ∣ 2 * (2 * (k : ℤ)) - s ^ 2 :=
      dvd_sub (Dvd.dvd.mul_left (by simpa using hsk) 2) (Dvd.intro_left _ (sq (s : ℤ)).symm)
    have h2 : 2 * (2 * (k : ℤ)) - s ^ 2 = 4 := by linarith
    rw [h2] at h1
    exact_mod_cast h1
  have hdiv : s = 1 ∨ s = 2 ∨ s = 4 := by
    have := Nat.le_of_dvd (by norm_num) hs4
    interval_cases s <;> omega
  -- `s² = 4 (k - 1)` with `s ∣ 2k` leaves `s = 2`: a triangle, where every vertex is universal
  have hk_eq : k = 2 := by rcases hdiv with rfl | rfl | rfl <;> push_cast at hs hsk <;> omega
  have hdeg : G.degree v₀ = 2 := hk_eq
  rw [hk_eq] at hn
  exact hnw (universal_of_degree v₀ (by rw [hdeg]; push_cast at hn; omega) w hw)

end Friendship
