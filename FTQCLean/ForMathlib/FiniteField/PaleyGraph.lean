/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.FiniteField.ConsecutiveResidues
import Mathlib.Combinatorics.SimpleGraph.StronglyRegular
import Mathlib.Combinatorics.SimpleGraph.Clique

/-!
# Paley graphs are strongly regular

Let `F` be a finite field with `q ≡ 1 (mod 4)` elements, so that `-1` is a square, and `χ` its
quadratic character. The **Paley graph** has vertex set `F`, with `a ∼ b` iff `a - b` is a nonzero
square, i.e. `χ(a - b) = 1`.

* `four_mul_card_signs`: for signs `ε, δ ∈ {±1}`,
  `4 · #{n | χ(n) = ε, χ(n + 1) = δ} = q - 2 - ε χ(-1) - δ - ε δ`;
* `two_mul_card_squares`: `2 · #{a | χ(a) = 1} = q - 1`;
* `isSRGWith`: the Paley graph is strongly regular with parameters
  `(q, (q - 1)/2, (q - 5)/4, (q - 1)/4)`;
* `complIso`: the Paley graph is self-complementary, via multiplication by a nonsquare;
* `card_sq_le_of_isClique`, `card_sq_le_of_isClique_compl`: cliques and independent sets have
  at most `√q` vertices (the map `(a, b) ↦ a + n b`, `n` a nonsquare, is injective on `K × K`).

## References
* R. E. A. C. Paley, *On orthogonal matrices*, J. Math. Phys. 12 (1933).
-/

open Finset

namespace Paley

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- **Sign patterns of consecutive elements**. -/
theorem four_mul_card_signs (hF : ringChar F ≠ 2) {ε δ : ℤ} (hε : ε = 1 ∨ ε = -1)
    (hδ : δ = 1 ∨ δ = -1) :
    4 * (#(univ.filter fun n : F => quadraticChar F n = ε ∧ quadraticChar F (n + 1) = δ) : ℤ) =
      Fintype.card F - 2 - ε * quadraticChar F (-1) - δ - ε * δ := by
  set χ := quadraticChar F
  set T := (univ.erase (0 : F)).erase (-1)
  have hε0 : ε ≠ 0 := by rcases hε with h | h <;> simp [h]
  have hδ0 : δ ≠ 0 := by rcases hδ with h | h <;> simp [h]
  have hsub : (univ.filter fun n : F => χ n = ε ∧ χ (n + 1) = δ) =
      T.filter fun n => χ n = ε ∧ χ (n + 1) = δ := by
    ext n
    simp only [mem_filter, mem_univ, true_and, T, mem_erase]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨⟨fun h => ?_, fun h => ?_, trivial⟩, h1, h2⟩
      · rw [h, neg_add_cancel, quadraticChar_zero] at h2; exact hδ0 h2.symm
      · rw [h, quadraticChar_zero] at h1; exact hε0 h1.symm
    · exact fun h => h.2
  have hval : ∀ n ∈ T, (1 + ε * χ n) * (1 + δ * χ (n + 1)) =
      if χ n = ε ∧ χ (n + 1) = δ then 4 else 0 := by
    intro n hn
    have hn0 : n ≠ 0 := (mem_erase.mp (mem_erase.mp hn).2).1
    have hn1 : n + 1 ≠ 0 := fun h => (mem_erase.mp hn).1 (eq_neg_of_add_eq_zero_left h)
    simp only [χ]
    rcases quadraticChar_dichotomy hn0 with h1 | h1 <;>
      rcases quadraticChar_dichotomy hn1 with h2 | h2 <;>
      rcases hε with rfl | rfl <;> rcases hδ with rfl | rfl <;> simp [h1, h2]
  have hcount : 4 * (#(T.filter fun n => χ n = ε ∧ χ (n + 1) = δ) : ℤ) =
      ∑ n ∈ T, (1 + ε * χ n) * (1 + δ * χ (n + 1)) := by
    rw [sum_congr rfl hval, ← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  have hexp : ∀ n, (1 + ε * χ n) * (1 + δ * χ (n + 1)) =
      1 + ε * χ n + δ * χ (n + 1) + ε * δ * χ (n * (n + 1)) := by
    intro n; rw [map_mul]; ring
  simp only [hexp, sum_add_distrib, ← mul_sum] at hcount
  rw [hsub, hcount]
  rw [ConsecutiveResidues.sum_T, ConsecutiveResidues.sum_T, ConsecutiveResidues.sum_T,
    ConsecutiveResidues.sum_T]
  have hs1 : ∑ n : F, χ n = 0 := quadraticChar_sum_zero hF
  have hs2 : ∑ n : F, χ (n + 1) = 0 := by
    rw [show (∑ n : F, χ (n + 1)) = ∑ n : F, χ n from
      Equiv.sum_comp (Equiv.addRight (1 : F)) (fun m => χ m)]
    exact hs1
  have h3 : ∑ n, χ (n * (n + 1)) = -1 := ConsecutiveResidues.sum_quadraticChar_mul_succ hF
  have h0 : χ 0 = 0 := quadraticChar_zero
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one, hs1, hs2, h3, zero_add,
    neg_add_cancel, mul_zero, map_one, h0]
  ring

/-- **Number of nonzero squares**: `2 · #{a | χ(a) = 1} = q - 1`. -/
theorem two_mul_card_squares (hF : ringChar F ≠ 2) :
    2 * (#(univ.filter fun a : F => quadraticChar F a = 1) : ℤ) = Fintype.card F - 1 := by
  have hpt : ∀ a : F, quadraticChar F a * quadraticChar F a + quadraticChar F a =
      if quadraticChar F a = 1 then 2 else 0 := by
    intro a
    by_cases ha : a = 0
    · simp [ha]
    · rcases quadraticChar_dichotomy ha with h | h <;> simp [h]
  have h1 : ∑ a : F, quadraticChar F a * quadraticChar F a = Fintype.card F - 1 := by
    have : ∀ a : F, quadraticChar F a * quadraticChar F a = if a = 0 then 0 else 1 := by
      intro a
      by_cases ha : a = 0
      · simp [ha]
      · rcases quadraticChar_dichotomy ha with h | h <;> simp [h, ha]
    rw [sum_congr rfl fun a _ => this a, sum_ite, sum_const_zero, zero_add, sum_const,
      nsmul_eq_mul, mul_one, filter_ne' univ (0 : F), card_erase_of_mem (mem_univ _),
      card_univ, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  have h2 : ∑ a : F, quadraticChar F a = 0 := quadraticChar_sum_zero hF
  have hsum := sum_congr rfl fun a (_ : a ∈ (univ : Finset F)) => hpt a
  rw [sum_add_distrib, h1, h2, ← sum_filter, sum_const, nsmul_eq_mul] at hsum
  linarith

variable (F) in
/-- The **Paley graph** on a finite field in which `-1` is a square. -/
def graph (h : quadraticChar F (-1) = 1) : SimpleGraph F where
  Adj a b := quadraticChar F (a - b) = 1
  symm := ⟨fun a b hab => by
    rw [← neg_sub, ← neg_one_mul, map_mul, h, one_mul]; exact hab⟩
  loopless := ⟨fun a h0 => by simp at h0⟩

instance (h : quadraticChar F (-1) = 1) : DecidableRel (graph F h).Adj :=
  fun a b => inferInstanceAs (Decidable (quadraticChar F (a - b) = 1))

theorem graph_adj (h : quadraticChar F (-1) = 1) (a b : F) :
    (graph F h).Adj a b ↔ quadraticChar F (a - b) = 1 := Iff.rfl

/-- Common neighbours of `v ≠ w` correspond to sign patterns `(χ(v - w), χ(v - w))`. -/
theorem card_common (v w : F) (hvw : v ≠ w) :
    #(univ.filter fun x => quadraticChar F (v - x) = 1 ∧ quadraticChar F (w - x) = 1) =
      #(univ.filter fun n => quadraticChar F n = quadraticChar F (v - w) ∧
        quadraticChar F (n + 1) = quadraticChar F (v - w)) := by
  set e := v - w with he
  have he0 : e ≠ 0 := sub_ne_zero.mpr hvw
  have key : ∀ n : F, (quadraticChar F (e * (n + 1)) = 1 ∧ quadraticChar F (e * n) = 1) ↔
      (quadraticChar F n = quadraticChar F e ∧ quadraticChar F (n + 1) = quadraticChar F e) := by
    intro n
    rw [map_mul, map_mul]
    rcases quadraticChar_dichotomy he0 with hc | hc <;> rw [hc]
    · simp only [one_mul]; exact And.comm
    · constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  refine card_nbij' (fun x => (w - x) / e) (fun n => w - e * n) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx ⊢
    rw [← key]
    have h1 : e * ((w - x) / e + 1) = v - x := by field_simp; rw [he]; ring
    have h2 : e * ((w - x) / e) = w - x := by field_simp
    rw [h1, h2]; exact hx
  · intro n hn
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hn ⊢
    rw [← key] at hn
    have h1 : v - (w - e * n) = e * (n + 1) := by rw [he]; ring
    have h2 : w - (w - e * n) = e * n := by ring
    rw [h1, h2]; exact hn
  · intro x _
    simp only
    field_simp
    ring
  · intro n _
    simp only
    field_simp
    ring

theorem card_commonNeighbors (hF : ringChar F ≠ 2) (h : quadraticChar F (-1) = 1) (v w : F)
    (hvw : v ≠ w) :
    4 * (Fintype.card ((graph F h).commonNeighbors v w) : ℤ) =
      Fintype.card F - 3 - 2 * quadraticChar F (v - w) := by
  have hc : Fintype.card ((graph F h).commonNeighbors v w) =
      #(univ.filter fun x => quadraticChar F (v - x) = 1 ∧ quadraticChar F (w - x) = 1) := by
    rw [← Set.toFinset_card]
    congr 1
    ext x
    simp only [Set.mem_toFinset, SimpleGraph.mem_commonNeighbors, graph_adj, mem_filter,
      mem_univ, true_and]
  have he0 : v - w ≠ 0 := sub_ne_zero.mpr hvw
  have hpm := quadraticChar_dichotomy he0
  rw [hc, card_common v w hvw, four_mul_card_signs hF hpm hpm, h]
  rcases hpm with h' | h' <;> rw [h'] <;> ring

theorem degree (hF : ringChar F ≠ 2) (h : quadraticChar F (-1) = 1) (v : F) :
    2 * ((graph F h).degree v : ℤ) = Fintype.card F - 1 := by
  rw [← two_mul_card_squares hF, ← SimpleGraph.card_neighborFinset_eq_degree]
  congr 2
  refine card_nbij' (fun x => v - x) (fun a => v - a) ?_ ?_ ?_ ?_ <;>
    intro x hx <;>
    simp_all [graph_adj]

/-- **Paley graphs are strongly regular** with parameters `(q, (q-1)/2, (q-5)/4, (q-1)/4)`. -/
theorem isSRGWith (hF : ringChar F ≠ 2) (h : quadraticChar F (-1) = 1) :
    (graph F h).IsSRGWith (Fintype.card F) ((Fintype.card F - 1) / 2)
      ((Fintype.card F - 5) / 4) ((Fintype.card F - 1) / 4) where
  card := rfl
  regular v := by
    have := degree hF h v
    omega
  of_adj v w hvw := by
    have := card_commonNeighbors hF h v w hvw.ne
    rw [(graph_adj h v w).mp hvw] at this
    omega
  of_not_adj v w hne hvw := by
    have := card_commonNeighbors hF h v w hne
    rw [graph_adj] at hvw
    rcases quadraticChar_dichotomy (sub_ne_zero.mpr hne) with h' | h'
    · exact absurd h' hvw
    · rw [h'] at this
      omega

/-- Multiplication by an element `g` with `χ(g) = -1` maps the complement of the Paley graph
isomorphically onto the Paley graph. -/
def complIsoOf (h : quadraticChar F (-1) = 1) (g : F) (hg : quadraticChar F g = -1) :
    (graph F h)ᶜ ≃g graph F h where
  toEquiv := Equiv.mulLeft₀ g (fun h0 => by simp [h0] at hg)
  map_rel_iff' {a b} := by
    have hg0 : g ≠ 0 := fun h0 => by simp [h0] at hg
    simp only [SimpleGraph.compl_adj, graph_adj]
    change quadraticChar F (g * a - g * b) = 1 ↔ _
    rw [← mul_sub, map_mul, hg]
    by_cases hab : a = b
    · simp [hab]
    · rcases quadraticChar_dichotomy (sub_ne_zero.mpr hab) with h' | h' <;> simp [h', hab]

/-- **The Paley graph is self-complementary.** -/
theorem nonempty_complIso (hF : ringChar F ≠ 2) (h : quadraticChar F (-1) = 1) :
    Nonempty ((graph F h)ᶜ ≃g graph F h) := by
  obtain ⟨g, hg⟩ := FiniteField.exists_nonsquare hF
  have hg0 : g ≠ 0 := fun h0 => hg (h0 ▸ ⟨0, by ring⟩)
  refine ⟨complIsoOf h g ?_⟩
  rcases quadraticChar_dichotomy hg0 with h' | h'
  · exact absurd ((quadraticChar_one_iff_isSquare hg0).mp h') hg
  · exact h'

/-- If all differences of distinct elements of `s` have the same character `ε = ±1`, then
`#s² ≤ q`: for a nonsquare `n`, the map `(a, b) ↦ a + n b` is injective on `s × s`. -/
theorem card_sq_le_of_char_eq (hF : ringChar F ≠ 2) {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (s : Finset F) (hs : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → quadraticChar F (a - b) = ε) :
    #s ^ 2 ≤ Fintype.card F := by
  obtain ⟨n, hn⟩ := quadraticChar_exists_neg_one hF
  have hn0 : n ≠ 0 := fun h0 => by simp [h0] at hn
  have hinj : Set.InjOn (fun p : F × F => p.1 + n * p.2) (s ×ˢ s : Finset (F × F)) := by
    rintro ⟨a, b⟩ hab ⟨a', b'⟩ hab' heq
    simp only [coe_product, Set.mem_prod, mem_coe] at hab hab'
    simp only at heq
    by_cases hb : b = b'
    · subst hb
      simp only [Prod.mk.injEq, and_true]
      exact add_right_cancel heq
    · exfalso
      have hd : a - a' = n * (b' - b) := by linear_combination heq
      have hχ : quadraticChar F (n * (b' - b)) = -ε := by
        rw [map_mul, hn, hs b' hab'.2 b hab.2 (Ne.symm hb)]
        ring
      by_cases ha : a = a'
      · rw [ha, sub_self] at hd
        exact mul_ne_zero hn0 (sub_ne_zero.mpr (Ne.symm hb)) hd.symm
      · rw [← hd, hs a hab.1 a' hab'.1 ha] at hχ
        rcases hε with rfl | rfl <;> norm_num at hχ
  have := card_le_card_of_injOn _ (fun _ _ => mem_univ _) hinj
  rw [card_product, card_univ] at this
  rw [sq]
  exact this

/-- **Cliques of the Paley graph have at most `√q` vertices.** -/
theorem card_sq_le_of_isClique (hF : ringChar F ≠ 2) (h : quadraticChar F (-1) = 1)
    (s : Finset F) (hs : (graph F h).IsClique (s : Set F)) : #s ^ 2 ≤ Fintype.card F :=
  card_sq_le_of_char_eq hF (Or.inl rfl) s fun _ ha _ hb hab => hs ha hb hab

/-- **Independent sets of the Paley graph have at most `√q` vertices.** -/
theorem card_sq_le_of_isClique_compl (hF : ringChar F ≠ 2) (h : quadraticChar F (-1) = 1)
    (s : Finset F) (hs : (graph F h)ᶜ.IsClique (s : Set F)) : #s ^ 2 ≤ Fintype.card F := by
  refine card_sq_le_of_char_eq hF (Or.inr rfl) s fun a ha b hb hab => ?_
  have hadj := hs ha hb hab
  rw [SimpleGraph.compl_adj, graph_adj] at hadj
  rcases quadraticChar_dichotomy (sub_ne_zero.mpr hab) with h' | h'
  · exact absurd h' hadj.2
  · exact h'

end Paley
