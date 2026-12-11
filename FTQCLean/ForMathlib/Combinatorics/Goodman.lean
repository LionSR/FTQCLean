/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Goodman's bound on monochromatic triangles

Colour the edges of the complete graph `K_n` red and blue, the red edges forming a graph `G`.
By Ramsey's theorem `R(3, 3) = 6`, for `n ≥ 6` some triangle is monochromatic; Goodman's theorem
says how many.

**Theorem** (`Goodman.four_mul_card_mono_ge`, Goodman 1959). The number `M` of ordered triples of
distinct vertices spanning a monochromatic triangle satisfies `4 M ≥ n (n - 1) (n - 5)`;
equivalently there are at least `n (n - 1) (n - 5) / 24` monochromatic triangles. The bound is
asymptotically attained by random colourings, and exactly by suitable regular graphs: the
*triangle density of the two colours together is at least `1/4`*.

**Proof.** Call a vertex `a` of a triple *bichromatic* if its two edges in the triple have
different colours. A monochromatic triple has no bichromatic vertex and any other triple has
exactly two (`Goodman.two_mul_mono_add`). Summing over ordered triples, and using the symmetry of
the three positions, `2 #triples = 2 M + 3 S` where `S` counts ordered triples whose first vertex
is bichromatic. Since a vertex of red degree `d` has `2 d (n - 1 - d) ≤ (n - 1)² / 2` ordered
bichromatic pairs, `S ≤ n (n - 1)² / 2` and `M ≥ n (n - 1)(n - 2) - 3 n (n - 1)² / 4`.

## References

* A. W. Goodman, *On sets of acquaintances and strangers at any party*, Amer. Math. Monthly 66
  (1959).
-/

open Finset SimpleGraph

namespace Goodman

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The ordered triples of distinct vertices. -/
def T : Finset (V × V × V) := {t | t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2}

/-- A triple is monochromatic. -/
def IsMono (t : V × V × V) : Prop :=
  (G.Adj t.1 t.2.1 ↔ G.Adj t.2.1 t.2.2) ∧ (G.Adj t.1 t.2.1 ↔ G.Adj t.1 t.2.2)

instance : DecidablePred (IsMono G) := fun t => by unfold IsMono; infer_instance

/-- The first vertex of a triple is bichromatic. -/
def bi (t : V × V × V) : ℕ := if ¬ (G.Adj t.1 t.2.1 ↔ G.Adj t.1 t.2.2) then 1 else 0

/-- The monochromatic ordered triples. -/
def mono : Finset (V × V × V) := {t ∈ T | IsMono G t}

omit [Fintype V] [DecidableEq V] in
/-- **The local identity.** A triple has no bichromatic vertex if monochromatic and exactly two
otherwise. -/
theorem two_mul_mono_add (a b c : V) :
    2 * (if IsMono G (a, b, c) then 1 else 0) + bi G (a, b, c) + bi G (b, a, c) +
      bi G (c, a, b) = 2 := by
  simp only [IsMono, bi, G.adj_comm b a, G.adj_comm c a, G.adj_comm c b]
  by_cases h1 : G.Adj a b <;> by_cases h2 : G.Adj b c <;> by_cases h3 : G.Adj a c <;>
    simp [h1, h2, h3]

theorem sum_T (f : V × V × V → ℕ) :
    ∑ t ∈ T, f t = ∑ a, ∑ p ∈ (univ.erase a).offDiag, f (a, p) := by
  rw [sum_finset_product T univ (fun a => (univ.erase a).offDiag)]
  rintro ⟨a, b, c⟩
  simp only [T, mem_filter, mem_univ, true_and, mem_offDiag, mem_erase, ne_eq]
  tauto

theorem card_T : #(T : Finset (V × V × V)) =
    Fintype.card V * ((Fintype.card V - 1) * (Fintype.card V - 1) - (Fintype.card V - 1)) := by
  have := sum_T (V := V) (fun _ => 1)
  simp only [sum_const, smul_eq_mul, mul_one] at this
  rw [this]
  simp [offDiag_card, card_erase_of_mem]

theorem sum_bi_swap : ∑ t ∈ T, bi G (t.2.1, t.1, t.2.2) = ∑ t ∈ T, bi G t := by
  refine sum_nbij' (fun t => (t.2.1, t.1, t.2.2)) (fun t => (t.2.1, t.1, t.2.2)) ?_ ?_
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  · rintro ⟨a, b, c⟩ h
    simp only [T, mem_filter, mem_univ, true_and] at h ⊢
    exact ⟨Ne.symm h.1, h.2.2, h.2.1⟩
  · rintro ⟨a, b, c⟩ h
    simp only [T, mem_filter, mem_univ, true_and] at h ⊢
    exact ⟨Ne.symm h.1, h.2.2, h.2.1⟩

theorem sum_bi_rot : ∑ t ∈ T, bi G (t.2.2, t.1, t.2.1) = ∑ t ∈ T, bi G t := by
  refine sum_nbij' (fun t => (t.2.2, t.1, t.2.1)) (fun t => (t.2.1, t.2.2, t.1)) ?_ ?_
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  · rintro ⟨a, b, c⟩ h
    simp only [T, mem_filter, mem_univ, true_and] at h ⊢
    exact ⟨Ne.symm h.2.2, h.1, Ne.symm h.2.1⟩
  · rintro ⟨a, b, c⟩ h
    simp only [T, mem_filter, mem_univ, true_and] at h ⊢
    exact ⟨h.2.1, Ne.symm h.2.2, Ne.symm h.1⟩

/-- **The global identity.** `2 #triples = 2 M + 3 S`. -/
theorem two_mul_card_T : 2 * #(T : Finset (V × V × V)) = 2 * #(mono G) + 3 * ∑ t ∈ T, bi G t := by
  have h : ∀ t ∈ (T : Finset (V × V × V)), 2 * (if IsMono G t then 1 else 0) + bi G t +
      bi G (t.2.1, t.1, t.2.2) + bi G (t.2.2, t.1, t.2.1) = 2 :=
    fun ⟨a, b, c⟩ _ => two_mul_mono_add G a b c
  have hs := sum_congr rfl h
  simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, sum_bi_swap, sum_bi_rot] at hs
  rw [mono, card_filter]
  omega

/-- The bichromatic ordered pairs at a vertex of degree `d` number `2 d (n - 1 - d)`. -/
theorem card_bi_at (a : V) :
    #{p ∈ (univ.erase a).offDiag | ¬ (G.Adj a p.1 ↔ G.Adj a p.2)} =
      2 * (G.degree a * (Fintype.card V - 1 - G.degree a)) := by
  set N := G.neighborFinset a
  set M := (univ.erase a) \ N
  have hNsub : N ⊆ univ.erase a := fun b hb =>
    mem_erase.2 ⟨(G.ne_of_adj ((G.mem_neighborFinset a b).1 hb)).symm, mem_univ _⟩
  have hM : #M = Fintype.card V - 1 - G.degree a := by
    rw [card_sdiff_of_subset hNsub, card_erase_of_mem (mem_univ _), card_univ,
      card_neighborFinset_eq_degree]
  have hset : ({p ∈ (univ.erase a).offDiag | ¬ (G.Adj a p.1 ↔ G.Adj a p.2)} :
      Finset (V × V)) = N ×ˢ M ∪ M ×ˢ N := by
    ext ⟨b, c⟩
    simp only [N, M, mem_filter, mem_offDiag, mem_erase, mem_univ, and_true, mem_union,
      mem_product, mem_sdiff, SimpleGraph.mem_neighborFinset, ne_eq]
    constructor
    · rintro ⟨⟨hb, hc, hbc⟩, h⟩
      by_cases hab : G.Adj a b
      · exact Or.inl ⟨hab, hc, fun hac => h ⟨fun _ => hac, fun _ => hab⟩⟩
      · exact Or.inr ⟨⟨hb, hab⟩, by tauto⟩
    · rintro (⟨hab, hc, hac⟩ | ⟨⟨hb, hab⟩, hac⟩)
      · exact ⟨⟨(G.ne_of_adj hab).symm, hc, fun h => hac (h ▸ hab)⟩, fun h => hac (h.1 hab)⟩
      · exact ⟨⟨hb, (G.ne_of_adj hac).symm, fun h => hab (h ▸ hac)⟩, fun h => hab (h.2 hac)⟩
  have hdisj : Disjoint (N ×ˢ M) (M ×ˢ N) := by
    rw [Finset.disjoint_left]
    rintro ⟨b, c⟩ h1 h2
    simp only [mem_product] at h1 h2
    exact (mem_sdiff.1 h2.1).2 h1.1
  rw [hset, card_union_of_disjoint hdisj, card_product, card_product, hM,
    card_neighborFinset_eq_degree]
  ring

theorem sum_bi : ∑ t ∈ T, bi G t =
    ∑ a, 2 * (G.degree a * (Fintype.card V - 1 - G.degree a)) := by
  rw [sum_T]
  refine sum_congr rfl fun a _ => ?_
  rw [← card_bi_at, card_filter]
  rfl

/-- **Goodman's bound.** The number `M` of monochromatic ordered triples satisfies
`4 M ≥ n (n - 1) (n - 5)`. -/
theorem four_mul_card_mono_ge :
    (Fintype.card V : ℤ) * (Fintype.card V - 1) * (Fintype.card V - 5) ≤ 4 * #(mono G) := by
  set n := Fintype.card V with hn
  have h1 := two_mul_card_T G
  rw [card_T, sum_bi, ← hn] at h1
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · rw [h0]; simp
  have hloc : ∀ a : V, 4 * ((G.degree a : ℤ) * ((n : ℤ) - 1 - G.degree a)) ≤ ((n : ℤ) - 1) ^ 2 :=
    fun a => by nlinarith [sq_nonneg ((n : ℤ) - 1 - 2 * G.degree a)]
  have hcast : ∀ a : V, ((G.degree a * (n - 1 - G.degree a) : ℕ) : ℤ) =
      (G.degree a : ℤ) * ((n : ℤ) - 1 - G.degree a) := fun a => by
    have : G.degree a ≤ n - 1 := by
      have := G.degree_lt_card_verts a
      omega
    push_cast [Nat.sub_sub, Nat.cast_sub (by omega : 1 + G.degree a ≤ n)]
    ring
  have hS : 4 * ((∑ a, 2 * (G.degree a * (n - 1 - G.degree a)) : ℕ) : ℤ) ≤
      2 * n * ((n : ℤ) - 1) ^ 2 := by
    push_cast
    rw [mul_sum]
    calc ∑ a : V, 4 * (2 * ((G.degree a * (n - 1 - G.degree a) : ℕ) : ℤ))
        ≤ ∑ _a : V, 2 * ((n : ℤ) - 1) ^ 2 := sum_le_sum fun a _ => by
          rw [hcast]; linarith [hloc a]
      _ = 2 * n * ((n : ℤ) - 1) ^ 2 := by rw [sum_const, card_univ, ← hn]; simp; ring
  have hn1 : 1 ≤ n := hpos
  have e : ((n * ((n - 1) * (n - 1) - (n - 1)) : ℕ) : ℤ) =
      (n : ℤ) * (((n : ℤ) - 1) * ((n : ℤ) - 1) - ((n : ℤ) - 1)) := by
    rw [Nat.cast_mul, Nat.cast_sub (Nat.le_mul_self _), Nat.cast_mul, Nat.cast_sub hn1]
    push_cast
    ring
  have h1' := congrArg (fun k : ℕ => (k : ℤ)) h1
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat] at h1'
  rw [← Nat.cast_mul, e] at h1'
  linarith

end Goodman
