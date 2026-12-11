/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.TannerCodes

/-!
# Spectral gap implies edge expansion

For a `d`-regular `λ`-spectral expander on `n` vertices (`ExpanderMixing.IsSpectralExpander`,
adjacency form bounded by `λ` on vectors orthogonal to the all-ones vector):

* **Edge boundary** (`ExpanderMixing.card_boundary_ge`, the easy direction of Cheeger's
  inequality, Dodziuk and Alon–Milman). Every vertex set `S` has at least
  `(d - λ) |S| |Sᶜ| / n` edges leaving it. Apply the form to `x = 1_S - |S|/n`: then
  `‖x‖² = |S| |Sᶜ| / n` and `B(x, x) = B(1_S, 1_S) - d |S|² / n`, while `B(1_S, 1_S) + e(S, Sᶜ)
  = d |S|`.
* **Edge expansion** (`ExpanderMixing.card_boundary_ge_half`). If `|S| ≤ n / 2`, at least
  `(d - λ) |S| / 2` edges leave `S`: the edge expansion is at least `(d - λ)/2`.
* **Vertex expansion** (`ExpanderMixing.card_neighbors_ge`). If `|S| ≤ n / 2`, then `S` has at
  least `(d - λ) |S| / (2 d)` neighbours outside it.

## References

* J. Dodziuk, *Difference equations, isoperimetric inequality and transience of certain random
  walks*, Trans. Amer. Math. Soc. 284 (1984).
* N. Alon and V. D. Milman, *λ₁, isoperimetric inequalities for graphs, and superconcentrators*,
  J. Combin. Theory Ser. B 38 (1985).
* S. Hoory, N. Linial and A. Wigderson, *Expander graphs and their applications*, Bull. Amer.
  Math. Soc. 43 (2006), §4.
-/

open Finset

namespace ExpanderMixing

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ}

/-- Edges inside `S` plus edges leaving `S` give `d |S|`. -/
theorem bil_ind_add_compl (hd : G.IsRegularOfDegree d) (S : Finset V) :
    bil G (ind S) (ind S) + bil G (ind S) (ind Sᶜ) = d * #S := by
  rw [bil_ind, bil_ind, ← sum_add_distrib]
  rw [show (d : ℝ) * #S = ∑ _u ∈ S, (d : ℝ) by rw [sum_const, nsmul_eq_mul, mul_comm]]
  refine sum_congr rfl fun u _ => ?_
  have h := card_inter_add_card_sdiff (G.neighborFinset u) S
  rw [SimpleGraph.card_neighborFinset_eq_degree, hd.degree_eq] at h
  rw [← sdiff_eq_inter_compl]
  exact_mod_cast h

/-- **Spectral gap implies edge expansion:** `n · e(S, Sᶜ) ≥ (d - λ) |S| |Sᶜ|`. -/
theorem card_boundary_ge (hd : G.IsRegularOfDegree d) {lam : ℝ} (hlam : 0 ≤ lam)
    (hG : IsSpectralExpander G lam) (S : Finset V) :
    (d - lam) * #S * #Sᶜ ≤ Fintype.card V * bil G (ind S) (ind Sᶜ) := by
  rcases isEmpty_or_nonempty V with hV | hV
  · have : S = ∅ := Finset.eq_empty_of_isEmpty S
    simp [this]
  set n : ℝ := (Fintype.card V : ℝ) with hn
  have hn0 : 0 < n := by rw [hn]; exact_mod_cast Fintype.card_pos
  have hc : (#Sᶜ : ℝ) = n - #S := by
    rw [card_compl, Nat.cast_sub (card_le_univ S)]
  set a : ℝ := #S / n
  set x : V → ℝ := fun v => ind S v + -a
  have hsx : ∑ v, x v = 0 := by
    simp only [x, sum_add_distrib, sum_ind, sum_const, card_univ, nsmul_eq_mul, a]
    field_simp
    ring
  have hxx : ∑ v, x v ^ 2 = #S * #Sᶜ / n := by
    have hexp : ∑ v, x v ^ 2 = ∑ v, ind S v ^ 2 - 2 * a * ∑ v, ind S v + n * a ^ 2 := by
      simp only [x, add_sq, sum_add_distrib, ← sum_mul, sum_const, card_univ, nsmul_eq_mul, hn]
      rw [← mul_sum]
      ring
    rw [hexp, sum_ind_sq, sum_ind, hc]
    simp only [a]
    field_simp
    ring
  have hB : bil G x x = bil G (ind S) (ind S) - d * #S * #S / n := by
    have := bil_add_const hd (ind S) (ind S) (-a) (-a)
    simp only [x]
    rw [this, sum_ind]
    simp only [a]
    field_simp
    ring
  -- the spectral bound for `x`
  have hsp := hG x x hsx hsx
  have hx0 : 0 ≤ ∑ v, x v ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hle : bil G x x ≤ lam * ∑ v, x v ^ 2 := by
    have h' : bil G x x ^ 2 ≤ (lam * ∑ v, x v ^ 2) ^ 2 := by
      calc bil G x x ^ 2 ≤ lam ^ 2 * (∑ v, x v ^ 2) * ∑ v, x v ^ 2 := hsp
        _ = (lam * ∑ v, x v ^ 2) ^ 2 := by ring
    exact (abs_le_of_sq_le_sq' h' (mul_nonneg hlam hx0)).2
  have hsum := bil_ind_add_compl hd S
  rw [hB, hxx] at hle
  -- rearrange
  have key : (d - lam) * #S * #Sᶜ / n ≤ bil G (ind S) (ind Sᶜ) := by
    have : (d - lam) * #S * #Sᶜ / n = d * #S - d * #S * #S / n - lam * (#S * #Sᶜ / n) := by
      rw [hc]
      field_simp
    rw [this]
    linarith
  rw [div_le_iff₀ hn0] at key
  linarith

/-- **Edge expansion:** a set with at most half the vertices has at least `(d - λ) |S| / 2`
edges leaving it. -/
theorem card_boundary_ge_half (hd : G.IsRegularOfDegree d) {lam : ℝ} (hlam : 0 ≤ lam)
    (hlamd : lam ≤ d) (hG : IsSpectralExpander G lam) {S : Finset V}
    (hS : 2 * #S ≤ Fintype.card V) :
    (d - lam) * #S / 2 ≤ bil G (ind S) (ind Sᶜ) := by
  rcases isEmpty_or_nonempty V with hV | hV
  · have : S = ∅ := Finset.eq_empty_of_isEmpty S
    simp [this, bil]
  have h := card_boundary_ge hd hlam hG S
  have hn0 : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hc : (#Sᶜ : ℝ) = Fintype.card V - #S := by
    rw [card_compl, Nat.cast_sub (card_le_univ S)]
  have hS' : (2 : ℝ) * #S ≤ Fintype.card V := by exact_mod_cast hS
  have hdl : 0 ≤ (d - lam) * #S := mul_nonneg (by linarith) (Nat.cast_nonneg _)
  -- `|Sᶜ| ≥ n / 2`
  have : (d - lam) * #S * (Fintype.card V / 2) ≤ Fintype.card V * bil G (ind S) (ind Sᶜ) := by
    calc (d - lam) * #S * (Fintype.card V / 2) ≤ (d - lam) * #S * #Sᶜ := by
          apply mul_le_mul_of_nonneg_left _ hdl
          rw [hc]
          linarith
      _ ≤ _ := h
  have : Fintype.card V * ((d - lam) * #S / 2) ≤ Fintype.card V * bil G (ind S) (ind Sᶜ) := by
    linarith
  exact le_of_mul_le_mul_left this hn0

/-- **Vertex expansion:** a set with at most half the vertices has at least `(d - λ) |S| / (2 d)`
neighbours outside it. Each outside neighbour absorbs at most `d` boundary edges. -/
theorem card_neighbors_ge (hd : G.IsRegularOfDegree d) {lam : ℝ} (hlam : 0 ≤ lam)
    (hlamd : lam ≤ d) (hG : IsSpectralExpander G lam) {S : Finset V}
    (hS : 2 * #S ≤ Fintype.card V) :
    (d - lam) * #S / 2 ≤ d * #(Sᶜ.filter fun w => ∃ u ∈ S, G.Adj u w) := by
  have h := card_boundary_ge_half hd hlam hlamd hG hS
  set N := Sᶜ.filter fun w => ∃ u ∈ S, G.Adj u w
  have hup : bil G (ind S) (ind Sᶜ) ≤ d * #N := by
    rw [bil_ind]
    -- `∑_{u ∈ S} |N(u) ∩ Sᶜ| = ∑_{w ∈ N} |N(w) ∩ S| ≤ d |N|`
    have hdc : ∑ u ∈ S, (#(G.neighborFinset u ∩ Sᶜ) : ℝ) =
        ∑ w ∈ N, (#(G.neighborFinset w ∩ S) : ℝ) := by
      have h1 : ∀ u ∈ S, (#(G.neighborFinset u ∩ Sᶜ) : ℝ) =
          ∑ w ∈ N, if G.Adj u w then 1 else 0 := by
        intro u hu
        rw [sum_boole]
        congr 1
        congr 1
        ext w
        simp only [mem_inter, SimpleGraph.mem_neighborFinset, mem_filter, N]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨⟨h2, u, hu, h1⟩, h1⟩
        · rintro ⟨⟨h2, -⟩, h1⟩
          exact ⟨h1, h2⟩
      have h2 : ∀ w ∈ N, (#(G.neighborFinset w ∩ S) : ℝ) =
          ∑ u ∈ S, if G.Adj u w then 1 else 0 := by
        intro w _
        rw [sum_boole]
        congr 1
        congr 1
        ext u
        simp only [mem_inter, SimpleGraph.mem_neighborFinset, mem_filter]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨h2, G.adj_symm h1⟩
        · rintro ⟨h2, h1⟩
          exact ⟨G.adj_symm h1, h2⟩
      rw [sum_congr rfl h1, sum_congr rfl h2, sum_comm]
    rw [hdc]
    calc ∑ w ∈ N, (#(G.neighborFinset w ∩ S) : ℝ) ≤ ∑ _w ∈ N, (d : ℝ) := by
          refine sum_le_sum fun w _ => ?_
          have := card_le_card (inter_subset_left (s₁ := G.neighborFinset w) (s₂ := S))
          rw [SimpleGraph.card_neighborFinset_eq_degree, hd.degree_eq] at this
          exact_mod_cast this
      _ = d * #N := by rw [sum_const, nsmul_eq_mul, mul_comm]
  linarith

end ExpanderMixing
