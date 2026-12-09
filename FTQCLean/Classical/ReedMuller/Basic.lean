/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.Linear
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic

/-!
# Reed-Muller codes: definition and dimension

The binary Reed-Muller code `R(r, m)` has length `2 ^ m`. Its coordinates are indexed here by
the points `x : Fin m → ZMod 2` themselves, and a word is a function of the point. The code is
spanned by the monomials `x ↦ ∏ i ∈ S, x i` in at most `r` distinct variables; in the book's
notation the variable `x i` is the vector `v_i` and a monomial is a product of distinct `v_i`.
Indexing by points instead of by the numbers `0, …, 2 ^ m - 1` removes the choice of a bit
order: the book's coordinate `j` is the point whose entries are the binary digits of `j`.

Source: Gottesman, Section 4.2.3 (Definitions 4.9 and 4.10, Theorem 4.7, and the dimension
in Theorem 4.8).

## Main definitions

* `reedMullerMonomial S`: the product of the variables in `S`, as a word of length `2 ^ m`.
* `reedMuller r m`: the Reed-Muller code `R(r, m)`.

## Main statements

* `hammingNorm_reedMullerMonomial`, `linearIndependent_reedMullerMonomial`: the monomials have
  weight `2 ^ (m - #S)` and are linearly independent.
* `finrank_reedMuller`: the dimension in Theorem 4.8.
* `finrank_reedMuller_one`, `two_mul_hammingNorm_of_mem_reedMuller_one`: Theorem 4.7.
-/

open Finset Function Module

variable {m : ℕ}

/-- The monomial `x ↦ ∏ i ∈ S, x i` in the variables `S`, as a binary word indexed by the
points `x : Fin m → ZMod 2`. In the book's notation it is the product of the vectors `v_i`,
`i ∈ S` (Gottesman, Definitions 4.9 and 4.10, pp. 66-67). -/
def reedMullerMonomial (S : Finset (Fin m)) : (Fin m → ZMod 2) → ZMod 2 :=
  fun x => ∏ i ∈ S, x i

@[simp]
theorem reedMullerMonomial_apply (S : Finset (Fin m)) (x : Fin m → ZMod 2) :
    reedMullerMonomial S x = ∏ i ∈ S, x i :=
  rfl

@[simp]
theorem reedMullerMonomial_empty : reedMullerMonomial (∅ : Finset (Fin m)) = 1 := by
  ext x
  simp

@[simp]
theorem reedMullerMonomial_singleton (i : Fin m) :
    reedMullerMonomial {i} = fun x : Fin m → ZMod 2 => x i := by
  ext x
  simp

/-- The Reed-Muller code `R(r, m)`: the binary code of length `2 ^ m` spanned by the monomials
in at most `r` distinct variables (Gottesman, Definition 4.9, p. 66, for `r = 1`, and
Definition 4.10, p. 67).

**Book ambiguity:** the book takes all products of up to `r` of the vectors `v_i` without
saying whether a factor may be repeated. Since `v_i * v_i = v_i` the span is the same either
way; the definition here uses distinct factors. For `r > m` the code is all of the space, as
for `r = m`.

Error Correction Zoo: <https://errorcorrectionzoo.org/c/reed_muller> -/
def reedMuller (r m : ℕ) : LinearCode (ZMod 2) (Fin m → ZMod 2) :=
  Submodule.span (ZMod 2) (reedMullerMonomial '' {S : Finset (Fin m) | #S ≤ r})

theorem reedMullerMonomial_mem_reedMuller {r : ℕ} {S : Finset (Fin m)} (hS : #S ≤ r) :
    reedMullerMonomial S ∈ reedMuller r m :=
  Submodule.subset_span ⟨S, hS, rfl⟩

theorem one_mem_reedMuller (r m : ℕ) : (1 : (Fin m → ZMod 2) → ZMod 2) ∈ reedMuller r m := by
  rw [← reedMullerMonomial_empty]
  exact reedMullerMonomial_mem_reedMuller (by simp)

/-- The Reed-Muller codes of a given length increase with the order. -/
theorem reedMuller_mono {r r' : ℕ} (h : r ≤ r') (m : ℕ) : reedMuller r m ≤ reedMuller r' m :=
  Submodule.span_mono (Set.image_mono fun _ hS => le_trans hS h)

/-- The first-order Reed-Muller code is spanned by the all-ones word and the `m` coordinate
functions (Gottesman, Definition 4.9, p. 66). -/
theorem reedMuller_one (m : ℕ) :
    reedMuller 1 m = Submodule.span (ZMod 2)
      (insert 1 (Set.range fun (i : Fin m) (x : Fin m → ZMod 2) => x i)) := by
  rw [reedMuller]
  congr 1
  ext f
  simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_range]
  constructor
  · rintro ⟨S, hS, rfl⟩
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hS with h | h
    · left
      rw [card_eq_zero.1 h, reedMullerMonomial_empty]
    · obtain ⟨i, rfl⟩ := card_eq_one.1 h
      exact Or.inr ⟨i, (reedMullerMonomial_singleton i).symm⟩
  · rintro (rfl | ⟨i, rfl⟩)
    · exact ⟨∅, by simp, reedMullerMonomial_empty⟩
    · exact ⟨{i}, by simp, reedMullerMonomial_singleton i⟩

/-! ### Weights and independence of the monomials -/

/-- A binary digit is nonzero exactly when it is `1`. -/
theorem ZMod.two_ne_zero_iff_eq_one (a : ZMod 2) : a ≠ 0 ↔ a = 1 := by
  revert a
  decide

/-- A monomial in `s` distinct variables has weight `2 ^ (m - s)`
(Gottesman, proof of Theorem 4.8, p. 67). -/
theorem hammingNorm_reedMullerMonomial (S : Finset (Fin m)) :
    hammingNorm (reedMullerMonomial S) * 2 ^ #S = 2 ^ m := by
  classical
  have h : ({x | reedMullerMonomial S x ≠ 0} : Finset (Fin m → ZMod 2)) =
      Fintype.piFinset fun i => if i ∈ S then {1} else univ := by
    ext x
    simp only [mem_filter, mem_univ, true_and, reedMullerMonomial_apply, prod_ne_zero_iff,
      Fintype.mem_piFinset, ZMod.two_ne_zero_iff_eq_one]
    refine ⟨fun hx i => ?_, fun hx i hi => by simpa [hi] using hx i⟩
    by_cases hi : i ∈ S <;> simp [hi, hx]
  rw [hammingNorm, h, Fintype.card_piFinset]
  simp only [apply_ite, card_singleton, card_univ, ZMod.card]
  rw [prod_ite, prod_const_one, one_mul, prod_const, ← pow_add, filter_not, card_sdiff]
  simp only [filter_mem_eq_inter, univ_inter, inter_univ, card_univ, Fintype.card_fin]
  rw [Nat.sub_add_cancel ((card_le_univ S).trans_eq (Fintype.card_fin m))]

/-- A monomial evaluated at the indicator of `S` is `1` if its variables lie in `S`, and `0`
otherwise. -/
theorem reedMullerMonomial_indicator (S T : Finset (Fin m)) :
    reedMullerMonomial T (fun i => if i ∈ S then 1 else 0) = if T ⊆ S then 1 else 0 := by
  simp [prod_boole, subset_iff]

/-- The monomials in distinct variables are linearly independent
(Gottesman, proof of Theorem 4.8, p. 67).

**Book erratum:** the proof of Theorem 4.8 uses that every Boolean function is a sum of
monomials (the algebraic normal form) without an argument. -/
theorem linearIndependent_reedMullerMonomial (m : ℕ) :
    LinearIndependent (ZMod 2) (reedMullerMonomial : Finset (Fin m) → _) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg S
  induction S using Finset.strongInduction with
  | H S ih =>
    have h := congr_fun hg fun i => if i ∈ S then 1 else 0
    simp only [Finset.sum_apply, Pi.smul_apply, reedMullerMonomial_indicator, smul_eq_mul,
      mul_ite, mul_one, mul_zero, Pi.zero_apply] at h
    have hpow : ({T | T ⊆ S} : Finset (Finset (Fin m))) = S.powerset := by
      ext T
      simp
    rw [← sum_filter, hpow, ← sum_erase_add _ _ (mem_powerset_self S),
      sum_eq_zero fun T hT => ih T ?_, zero_add] at h
    · exact h
    · obtain ⟨hTS, hT⟩ := mem_erase.1 hT
      exact Finset.ssubset_iff_subset_ne.2 ⟨mem_powerset.1 hT, hTS⟩

/-- The Reed-Muller code of order at least `m` is the whole space
(Gottesman, proof of Theorem 4.8, p. 67). -/
theorem reedMuller_eq_top {r m : ℕ} (h : m ≤ r) : reedMuller r m = ⊤ := by
  refine eq_top_iff.2 ?_
  rw [← (linearIndependent_reedMullerMonomial m).span_eq_top_of_card_eq_finrank']
  · exact Submodule.span_le.2 (Set.range_subset_iff.2 fun S =>
      reedMullerMonomial_mem_reedMuller ((card_le_univ S).trans (by simpa using h)))
  · simp [Module.finrank_fintype_fun_eq_card]

/-! ### Parameters -/

/-- The number of subsets of `Fin m` with at most `r` elements is `∑ i ≤ r, (m choose i)`. -/
theorem card_finset_card_le (r m : ℕ) :
    #({S | #S ≤ r} : Finset (Finset (Fin m))) = ∑ i ∈ range (r + 1), m.choose i := by
  rw [card_eq_sum_card_fiberwise (f := card) (t := range (r + 1))
    fun S hS => mem_range.2 (Nat.lt_succ_of_le (mem_filter.1 hS).2)]
  refine sum_congr rfl fun i hi => ?_
  have h := card_powersetCard i (univ : Finset (Fin m))
  rw [card_univ, Fintype.card_fin] at h
  rw [← h]
  congr 1
  ext S
  simp only [mem_filter, mem_univ, true_and, mem_powersetCard_univ]
  exact ⟨fun h => h.2, fun h => ⟨h ▸ Nat.lt_succ_iff.1 (mem_range.1 hi), h⟩⟩

/-- The dimension of `R(r, m)` is `∑ i ≤ r, (m choose i)`
(Gottesman, Theorem 4.8 and equation (4.12), p. 67). -/
theorem finrank_reedMuller (r m : ℕ) :
    finrank (ZMod 2) (reedMuller r m) = ∑ i ∈ range (r + 1), m.choose i := by
  classical
  have hli := (linearIndependent_reedMullerMonomial m).comp
    (Subtype.val : {S : Finset (Fin m) // #S ≤ r} → _) Subtype.val_injective
  have hspan : reedMuller r m = Submodule.span (ZMod 2)
      (Set.range (reedMullerMonomial ∘ (Subtype.val : {S : Finset (Fin m) // #S ≤ r} → _))) := by
    rw [reedMuller, Set.range_comp, Subtype.range_coe_subtype]
  rw [hspan, finrank_span_eq_card hli, Fintype.card_subtype, card_finset_card_le]

/-- The dimension of `R(1, m)` is `m + 1` (Gottesman, Theorem 4.7, p. 66). -/
theorem finrank_reedMuller_one (m : ℕ) : finrank (ZMod 2) (reedMuller 1 m) = m + 1 := by
  rw [finrank_reedMuller]
  simp [Finset.sum_range_succ, add_comm]

/-- A binary function that a permutation of its domain turns into its complement takes the value
`1` on exactly half of the domain. -/
theorem two_mul_hammingNorm_of_apply_equiv {α : Type*} [Fintype α] (f : α → ZMod 2) (e : α ≃ α)
    (he : ∀ p, f (e p) = f p + 1) : 2 * hammingNorm f = Fintype.card α := by
  classical
  have h : #({p | ¬f p ≠ 0} : Finset α) = hammingNorm f := by
    refine card_equiv e fun p => ?_
    simp only [mem_filter, mem_univ, true_and, he, ZMod.two_ne_zero_iff_eq_one, add_eq_right]
    rw [← ZMod.two_ne_zero_iff_eq_one, not_not]
  rw [two_mul]
  nth_rw 2 [← h]
  exact card_filter_add_card_filter_not _

/-- Every word of `R(1, m)` other than the zero word and the all-ones word has weight
`2 ^ (m - 1)` (Gottesman, Theorem 4.7, p. 66). -/
theorem two_mul_hammingNorm_of_mem_reedMuller_one {x : (Fin m → ZMod 2) → ZMod 2}
    (hx : x ∈ reedMuller 1 m) (h0 : x ≠ 0) (h1 : x ≠ 1) : 2 * hammingNorm x = 2 ^ m := by
  rw [reedMuller_one, Submodule.mem_span_insert] at hx
  obtain ⟨a, z, hz, rfl⟩ := hx
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hz
  by_cases hc : ∃ j, c j ≠ 0
  · obtain ⟨j, hj⟩ := hc
    rw [ZMod.two_ne_zero_iff_eq_one] at hj
    have hcard : Fintype.card (Fin m → ZMod 2) = 2 ^ m := by simp
    rw [← hcard]
    refine two_mul_hammingNorm_of_apply_equiv _ (Equiv.addRight (Pi.single j 1)) fun p => ?_
    simp [Finset.sum_apply, mul_add, sum_add_distrib, Pi.single_apply, hj]
    ring
  · simp only [not_exists, not_not] at hc
    simp only [hc, zero_smul, sum_const_zero, add_zero] at h0 h1
    by_cases ha : a = 0
    · simp [ha] at h0
    · simp [(ZMod.two_ne_zero_iff_eq_one a).1 ha] at h1
