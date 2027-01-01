/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Limits.CodeBounds.SeparatorBound
import FTQCLean.ForMathlib.Fintype.Enumeration

/-!
# Distance bounds from level functions on the connectivity graph

Fix a generating set `G` of a stabilizer code. A *level function* `f : ι → ℕ` changes by at most
`1` across every generator: `f p ≤ f q + 1` whenever a generator acts on both `p` and `q`. The
distance from a fixed qubit in the connectivity graph is an example.

**Theorem** (`StabCode.exists_level_card_ge`). If the code encodes a qubit and has distance at least
`d`, some level `f⁻¹(i)` has at least `d` qubits. The even levels are pairwise unlinked, and so are
the odd ones. If every level had fewer than `d` qubits, both unions would be correctable, and they
are complementary.

**Corollary** (`StabCode.sq_le_of_level_growth`). If the level sizes grow by at most `C` per step
from a level `0` of at most `C` qubits, then `d² ≤ 2 C n + C²`. So a code whose connectivity graph
has linear growth of spheres around some qubit has `d = O(√n)`.

This is the argument behind the Bravyi–Terhal and Baspin–Krishna bounds, in the form needed for the
conjecture of Wei, Han, He, Li and Liu (arXiv:2601.19848, Section "Distance limitations at low
weight") that every code with generators of weight at most `4` has `d = O(√n)`. The conjecture is
not proved here: the growth hypothesis is assumed, not derived from the weight.
-/

namespace StabCode

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {S : StabCode ι} {G : Set (Pauli ι)}

/-- `f` changes by at most `1` across every generator of `G`. -/
def IsLevelFunction (G : Set (Pauli ι)) (f : ι → ℕ) : Prop :=
  ∀ g ∈ G, ∀ p ∈ g.support, ∀ q ∈ g.support, f p ≤ f q + 1

omit [DecidableEq ι] in
theorem unlinked_level {f : ι → ℕ} (hf : IsLevelFunction G f) {i j : ℕ} (hij : i + 2 ≤ j ∨
    j + 2 ≤ i) : Unlinked G (Fintype.fiber f i) (Fintype.fiber f j) := by
  intro p hp q hq
  simp only [Fintype.fiber, mem_filter, mem_univ, true_and] at hp hq
  refine ⟨fun h => by subst h; omega, fun g hg ⟨hpg, hqg⟩ => ?_⟩
  have h1 := hf g hg p hpg q hqg
  have h2 := hf g hg q hqg p hpg
  omega

/-- The union of the levels of a given parity. -/
def parityLevels (f : ι → ℕ) (b : Bool) : Finset ι := univ.filter fun p => (f p % 2 == 1) = b

theorem parityLevels_eq_biUnion (f : ι → ℕ) (b : Bool) :
    parityLevels f b =
      ((univ.image f).filter fun i => (i % 2 == 1) = b).biUnion (Fintype.fiber f) := by
  ext p
  simp only [parityLevels, Fintype.fiber, mem_filter, mem_univ, true_and, mem_biUnion, mem_image]
  constructor
  · intro h
    exact ⟨f p, ⟨⟨p, rfl⟩, h⟩, rfl⟩
  · rintro ⟨i, ⟨-, hi⟩, rfl⟩
    exact hi

omit [DecidableEq ι] in
theorem correctsErasure_parityLevels (hG : Subgroup.closure G = S.toSubgroup) {d : ℕ}
    (hd : S.DistGE d) {f : ι → ℕ} (hf : IsLevelFunction G f)
    (hsmall : ∀ i, (Fintype.fiber f i).card < d) (b : Bool) : S.CorrectsErasure (parityLevels f b)
        := by
  classical
  rw [parityLevels_eq_biUnion]
  refine correctsErasure_biUnion_of_unlinked hG _ _
    (fun i _ => correctsErasure_of_card_lt hd (hsmall i)) fun i hi j hj hij => ?_
  simp only [mem_filter] at hi hj
  refine unlinked_level hf ?_
  have := hi.2.trans hj.2.symm
  by_cases h : i < j
  · left
    cases hi2 : i % 2 == 1 <;> cases hj2 : j % 2 == 1 <;> simp_all <;> omega
  · right
    cases hi2 : i % 2 == 1 <;> cases hj2 : j % 2 == 1 <;> simp_all <;> omega

omit [DecidableEq ι] in
/-- **A large level.** For a code encoding a qubit with distance at least `d`, every level function
has a level with at least `d` qubits. -/
theorem exists_level_card_ge (hG : Subgroup.closure G = S.toSubgroup) {d : ℕ} (hd : S.DistGE d)
    (hk : 0 < S.numLogical) {f : ι → ℕ} (hf : IsLevelFunction G f) :
    ∃ i, d ≤ (Fintype.fiber f i).card := by
  classical
  by_contra h
  push Not at h
  have hc : (parityLevels f false)ᶜ = parityLevels f true := by
    ext p
    simp [parityLevels]
  have := S.numLogical_eq_zero_of_correctsErasure_compl
    (correctsErasure_parityLevels hG hd hf h false)
    (hc ▸ correctsErasure_parityLevels hG hd hf h true)
  omega

/-- The arithmetic of linear growth: if `a 0 ≤ C`, `a (i + 1) ≤ a i + C` and `x ≤ a j`, then
`x² - C² ≤ 2 C ∑_{i ≤ j} a i`. -/
theorem sq_sub_le_of_growth {C : ℝ} (hC : 0 ≤ C) {a : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i) (h0 : a 0 ≤ C)
    (hstep : ∀ i, a (i + 1) ≤ a i + C) :
    ∀ (j : ℕ) (x : ℝ), 0 ≤ x → x ≤ a j → x ^ 2 - C ^ 2 ≤ 2 * C * ∑ i ∈ range (j + 1), a i
  | 0, x, hx0, hx => by
    simp only [zero_add, range_one, sum_singleton]
    nlinarith [ha 0]
  | j + 1, x, hx0, hx => by
    rw [sum_range_succ]
    rcases le_or_gt x C with hxC | hxC
    · have : 0 ≤ 2 * C * (∑ i ∈ range (j + 1), a i + a (j + 1)) := by
        have := sum_nonneg fun i (_ : i ∈ range (j + 1)) => ha i
        nlinarith [ha (j + 1)]
      nlinarith [sq_nonneg x]
    · have ih := sq_sub_le_of_growth hC ha h0 hstep j (x - C) (by linarith)
        (by linarith [hstep j])
      nlinarith

omit [DecidableEq ι] in
/-- **Linear growth of levels gives `d = O(√n)`.** If the level `0` has at most `C` qubits and each
level has at most `C` more qubits than the previous one, a code encoding a qubit with distance at
least `d` has `d² ≤ 2 C n + C²`. -/
theorem sq_le_of_level_growth (hG : Subgroup.closure G = S.toSubgroup) {d : ℕ} (hd : S.DistGE d)
    (hk : 0 < S.numLogical) {f : ι → ℕ} (hf : IsLevelFunction G f) {C : ℕ}
    (h0 : (Fintype.fiber f 0).card ≤ C) (hstep : ∀ i, (Fintype.fiber f (i + 1)).card
        ≤ (Fintype.fiber f i).card + C) :
    (d : ℝ) ^ 2 ≤ 2 * C * Fintype.card ι + C ^ 2 := by
  classical
  obtain ⟨j, hj⟩ := exists_level_card_ge hG hd hk hf
  have h := sq_sub_le_of_growth (C := C) (by positivity) (a := fun i => ((Fintype.fiber f i).card
      : ℝ))
    (fun i => by positivity) (by exact_mod_cast h0) (fun i => by exact_mod_cast hstep i) j d
    (by positivity) (by exact_mod_cast hj)
  have hsum : ∑ i ∈ range (j + 1), ((Fintype.fiber f i).card : ℝ) ≤ Fintype.card ι := by
    have hdisj : (range (j + 1) : Set ℕ).PairwiseDisjoint (Fintype.fiber f) := by
      intro i _ i' _ hii'
      refine disjoint_left.2 fun p hp hp' => hii' ?_
      simp only [Fintype.fiber, mem_filter] at hp hp'
      rw [← hp.2, ← hp'.2]
    rw [← Nat.cast_sum, ← card_biUnion hdisj, ← card_univ]
    exact_mod_cast card_le_card (subset_univ _)
  have hC : (0 : ℝ) ≤ C := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 2 * C)]

end StabCode
