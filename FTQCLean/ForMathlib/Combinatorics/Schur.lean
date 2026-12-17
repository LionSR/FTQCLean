/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Combinatorics.Pigeonhole

/-!
# Multicolour Ramsey numbers for triangles and Schur's theorem

**Theorems.**

* `Schur.exists_mono_triangle`. Colour the edges of a complete graph on at least `R k` vertices
  with `k` colours; some triangle is monochromatic. Here `R 0 = 2` and
  `R (k + 1) = (k + 1) (R k - 1) + 2`, so `R k ≤ e k! + 1`.
* `Schur.exists_schur_triple`. **Schur's theorem.** For every colouring of `1, …, N` with `k`
  colours, where `N + 1 ≥ R k`, there are `x, y ≥ 1` with `x + y ≤ N` such that `x`, `y` and
  `x + y` have the same colour. So the equation `x + y = z` is partition regular; this is the
  first result of arithmetic Ramsey theory, and was found by Schur on the way to Fermat's last
  theorem modulo `p`.

**Proof.** For triangles, take a vertex `v`: among its at least `(k + 1)(R k - 1) + 1` neighbours
some colour class `κ` has at least `R k` vertices. An edge of colour `κ` inside it closes a
triangle with `v`; otherwise it is coloured with the `k` remaining colours. For Schur's theorem
colour the edge `{a, b}` of the complete graph on `0, …, N` by the colour of `|a - b|`; a
monochromatic triangle `p < q < s` gives `x = q - p`, `y = s - q`, `x + y = s - p`.

## References

* I. Schur, *Über die Kongruenz xᵐ + yᵐ ≡ zᵐ (mod p)*, Jahresber. Deutsch. Math.-Verein. 25
  (1916).
* R. Graham, B. Rothschild and J. Spencer, *Ramsey Theory*, §3.1.
-/

open Finset

namespace Schur

/-- An upper bound for the `k`-colour Ramsey number of the triangle. -/
def R : ℕ → ℕ
  | 0 => 2
  | k + 1 => (k + 1) * (R k - 1) + 2

theorem two_le_R (k : ℕ) : 2 ≤ R k := by
  cases k <;> simp [R]

variable {α : Type*}

/-- **Multicolour Ramsey for triangles.** A colouring `c` of the pairs of a set `V` of at
least `R #K` elements with colours in `K` has a monochromatic triangle. -/
theorem exists_mono_triangle (c : α → α → ℕ) :
    ∀ (K : Finset ℕ) (V : Finset α), R #K ≤ #V → (∀ a ∈ V, ∀ b ∈ V, a ≠ b → c a b ∈ K) →
      ∃ a ∈ V, ∃ b ∈ V, ∃ d ∈ V, a ≠ b ∧ a ≠ d ∧ b ≠ d ∧ c a b = c a d ∧ c a b = c b d := by
  classical
  intro K
  induction K using Finset.strongInduction with
  | H K ih =>
  intro V hV hcol
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · -- no colours: two vertices give a contradiction
    simp only [card_empty, R] at hV
    obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.1 (by omega : 1 < #V)
    exact absurd (hcol a ha b hb hab) (notMem_empty _)
  obtain ⟨v, hv⟩ : V.Nonempty := card_pos.1 (by have := two_le_R #K; omega)
  set W := V.erase v
  have hW : #W = #V - 1 := card_erase_of_mem hv
  -- pigeonhole: a colour class of size at least `R (#K - 1)`
  set k := #K - 1
  have hK : #K = k + 1 := by have := card_pos.2 hKne; omega
  have hWbig : #K * (R k - 1) < #W := by
    rw [hW]; rw [hK, R] at hV; rw [hK]; omega
  obtain ⟨κ, hκ, hbig⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := W) (t := K) (f := fun w => c v w)
    (fun w hw => hcol v hv w (mem_of_mem_erase hw) (ne_of_mem_erase hw).symm) hWbig
  set U := W.filter fun w => c v w = κ
  have hUV : U ⊆ V := fun u hu => mem_of_mem_erase (mem_filter.1 hu).1
  by_cases hin : ∃ a ∈ U, ∃ b ∈ U, a ≠ b ∧ c a b = κ
  · obtain ⟨a, ha, b, hb, hab, habκ⟩ := hin
    have ha' := mem_filter.1 ha
    have hb' := mem_filter.1 hb
    refine ⟨v, hv, a, hUV ha, b, hUV hb, (ne_of_mem_erase ha'.1).symm,
      (ne_of_mem_erase hb'.1).symm, hab, ?_, ?_⟩
    · rw [ha'.2, hb'.2]
    · rw [ha'.2, habκ]
  · push Not at hin
    have hsub : K.erase κ ⊂ K := erase_ssubset hκ
    have hU : R #(K.erase κ) ≤ #U := by
      rw [card_erase_of_mem hκ]; change R k ≤ #U; have := two_le_R k; omega
    obtain ⟨a, ha, b, hb, d, hd, h⟩ := ih _ hsub U hU fun a ha b hb hab =>
      mem_erase.2 ⟨hin a ha b hb hab, hcol a (hUV ha) b (hUV hb) hab⟩
    exact ⟨a, hUV ha, b, hUV hb, d, hUV hd, h⟩

/-- Sorting a triangle: a symmetric relation holding on three distinct naturals holds on them in
increasing order. -/
theorem sort3 {P : ℕ → ℕ → Prop} (hP : ∀ u v, P u v → P v u) {a b d : ℕ} (hab : a ≠ b)
    (had : a ≠ d) (hbd : b ≠ d) (h1 : P a b) (h2 : P a d) (h3 : P b d) :
    ∃ p q s, p < q ∧ q < s ∧ P p q ∧ P q s ∧ P p s := by
  rcases lt_or_gt_of_ne hab with hab | hab <;> rcases lt_or_gt_of_ne had with had | had <;>
    rcases lt_or_gt_of_ne hbd with hbd | hbd
  · exact ⟨a, b, d, hab, hbd, h1, h3, h2⟩
  · exact ⟨a, d, b, had, hbd, h2, hP _ _ h3, h1⟩
  · omega
  · exact ⟨d, a, b, had, hab, hP _ _ h2, h1, hP _ _ h3⟩
  · exact ⟨b, a, d, hab, had, hP _ _ h1, h2, h3⟩
  · omega
  · exact ⟨b, d, a, hbd, had, h3, hP _ _ h2, hP _ _ h1⟩
  · exact ⟨d, b, a, hbd, hab, hP _ _ h3, hP _ _ h1, hP _ _ h2⟩

/-- **Schur's theorem.** Colour `1, …, N` with colours in `K`, where `R #K ≤ N + 1`. Then some
`x, y ≥ 1` with `x + y ≤ N` have `x`, `y`, `x + y` all of the same colour. -/
theorem exists_schur_triple (χ : ℕ → ℕ) (K : Finset ℕ) {N : ℕ} (hN : R #K ≤ N + 1)
    (hχ : ∀ x, 1 ≤ x → x ≤ N → χ x ∈ K) :
    ∃ x y, 1 ≤ x ∧ 1 ≤ y ∧ x + y ≤ N ∧ χ x = χ y ∧ χ x = χ (x + y) := by
  set c : ℕ → ℕ → ℕ := fun a b => χ (a - b + (b - a))
  have hc : ∀ a b, c a b = c b a := fun a b => by simp only [c, add_comm]
  obtain ⟨a, ha, b, hb, d, hd, hab, had, hbd, h1, h2⟩ :=
    exists_mono_triangle c K (range (N + 1)) (by rwa [card_range]) fun a ha b hb hab => by
      simp only [mem_range] at ha hb
      exact hχ _ (by omega) (by omega)
  set κ := c a b
  simp only [mem_range] at ha hb hd
  obtain ⟨p, q, s, hpq, hqs, hP1, hP2, hP3⟩ :=
    sort3 (P := fun u v => c u v = κ ∧ u ≤ N ∧ v ≤ N)
      (fun u v h => ⟨by rw [hc]; exact h.1, h.2.2, h.2.1⟩) hab had hbd
      ⟨rfl, by omega, by omega⟩ ⟨h1.symm, by omega, by omega⟩ ⟨h2.symm, by omega, by omega⟩
  have e1 : p - q + (q - p) = q - p := by omega
  have e2 : q - s + (s - q) = s - q := by omega
  have e3 : p - s + (s - p) = (q - p) + (s - q) := by omega
  simp only [c, e1, e2, e3] at hP1 hP2 hP3
  exact ⟨q - p, s - q, by omega, by omega, by omega, hP1.1.trans hP2.1.symm,
    hP1.1.trans hP3.1.symm⟩

end Schur
