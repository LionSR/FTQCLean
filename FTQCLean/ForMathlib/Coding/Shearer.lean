/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Coding.EntropyCalculus
import Mathlib.Order.Interval.Finset.Fin

/-!
# Shearer's lemma and Han's inequality

Let `X = (X₀, …, X_{n-1})` be a random vector and `H(A)` the entropy of the sub-vector `X_A`.
`H` is monotone and submodular with `H(∅) = 0`. **Shearer's lemma**: if every coordinate lies
in at least `k` of the sets `F_j`, then `k · H(X) ≤ ∑_j H(X_{F_j})`. Taking all `(n-1)`-subsets
gives **Han's inequality**.

The counting form: a family `𝓕 ⊆ αⁿ` satisfies `|𝓕|^k ≤ ∏_j |π_{F_j}(𝓕)|`, where `π_F` is
the coordinate projection. It contains the Loomis–Whitney inequality.

## Main results

* `DiscreteEntropy.shearer_setFunction`: Shearer for monotone submodular set functions.
* `DiscreteEntropy.shearer`: Shearer's lemma for entropy.
* `DiscreteEntropy.han`: Han's inequality `(n-1) H(X) ≤ ∑_i H(X_{[n]∖i})`.
* `DiscreteEntropy.card_pow_le_prod_card_image`: the counting form.
* `DiscreteEntropy.card_pow_le_prod_card_image_erase`: discrete Loomis–Whitney.
-/

open Finset Real

namespace DiscreteEntropy

section SetFunction

variable {n : ℕ} (h : Finset (Fin n) → ℝ)

/-- Increment of `h` at `i` along the initial segment `{0, …, i-1}`. -/
def incr (i : Fin n) : ℝ := h (insert i (Iio i)) - h (Iio i)

variable {h}

theorem sum_incr_le (hsub : ∀ A B, h (A ∪ B) + h (A ∩ B) ≤ h A + h B) (h0 : h ∅ = 0)
    (F : Finset (Fin n)) : ∑ i ∈ F, incr h i ≤ h F := by
  induction F using Finset.induction_on_max with
  | empty => simp [h0]
  | insert a s ha ih =>
    rw [sum_insert (fun has => lt_irrefl a (ha a has))]
    have key := hsub (insert a s) (Iio a)
    have hu : insert a s ∪ Iio a = insert a (Iio a) := by
      ext x
      simp only [mem_union, mem_insert, mem_Iio]
      constructor
      · rintro ((rfl | hx) | hx)
        exacts [Or.inl rfl, Or.inr (ha x hx), Or.inr hx]
      · rintro (rfl | hx)
        exacts [Or.inl (Or.inl rfl), Or.inr hx]
    have hi : insert a s ∩ Iio a = s := by
      ext x
      simp only [mem_inter, mem_insert, mem_Iio]
      constructor
      · rintro ⟨rfl | hx, hlt⟩
        · exact absurd hlt (lt_irrefl _)
        · exact hx
      · intro hx
        exact ⟨Or.inr hx, ha x hx⟩
    rw [hu, hi] at key
    have : incr h a ≤ h (insert a s) - h s := by
      unfold incr
      linarith
    linarith

theorem sum_incr (h0 : h ∅ = 0) : ∑ i, incr h i = h univ := by
  set g : ℕ → ℝ := fun m => h (univ.filter fun x : Fin n => x.val < m) with hg
  have hstep : ∀ i : Fin n, incr h i = g (i + 1) - g i := by
    intro i
    have e1 : insert i (Iio i) = univ.filter fun x : Fin n => x.val < i + 1 := by
      ext x
      simp only [mem_insert, mem_Iio, mem_filter, mem_univ, true_and, Fin.lt_def, Fin.ext_iff]
      omega
    have e2 : Iio i = univ.filter fun x : Fin n => x.val < i := by
      ext x
      simp only [mem_Iio, mem_filter, mem_univ, true_and, Fin.lt_def]
    rw [incr, e1, e2]
  rw [sum_congr rfl fun i _ => hstep i, Fin.sum_univ_eq_sum_range (fun i => g (i + 1) - g i),
    sum_range_sub]
  simp [hg, h0]

/-- **Shearer's lemma for set functions.** If `h` is monotone and submodular with `h ∅ = 0`
and every element lies in at least `k` of the sets `F j` (`j ∈ s`), then
`k · h univ ≤ ∑_{j ∈ s} h (F j)`. -/
theorem shearer_setFunction (hmono : ∀ A B, A ⊆ B → h A ≤ h B)
    (hsub : ∀ A B, h (A ∪ B) + h (A ∩ B) ≤ h A + h B) (h0 : h ∅ = 0) {J : Type*}
    (F : J → Finset (Fin n)) (s : Finset J) (k : ℕ)
    (hcov : ∀ i, k ≤ #(s.filter fun j => i ∈ F j)) :
    k * h univ ≤ ∑ j ∈ s, h (F j) := by
  classical
  have hinc : ∀ i, 0 ≤ incr h i := fun i =>
    sub_nonneg.2 (hmono _ _ (subset_insert _ _))
  calc (k : ℝ) * h univ = ∑ i, (k : ℝ) * incr h i := by rw [← mul_sum, sum_incr h0]
    _ ≤ ∑ i, (#(s.filter fun j => i ∈ F j) : ℝ) * incr h i :=
        sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (by exact_mod_cast hcov i) (hinc i)
    _ = ∑ j ∈ s, ∑ i ∈ F j, incr h i := by
        have : ∀ j ∈ s, ∑ i ∈ F j, incr h i = ∑ i, if i ∈ F j then incr h i else 0 := by
          intro j _
          rw [sum_ite_mem, univ_inter]
        rw [sum_congr rfl this, sum_comm]
        refine sum_congr rfl fun i _ => ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul]
    _ ≤ ∑ j ∈ s, h (F j) := sum_le_sum fun j _ => sum_incr_le hsub h0 (F j)

end SetFunction

section Entropy

variable {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}

/-- Restriction of a vector to the coordinates in `A`. -/
def res (A : Finset (Fin n)) (x : Fin n → α) : A → α := fun i => x i

variable {p : (Fin n → α) → ℝ}

/-- The entropy `H(X_A)` of the sub-vector on `A`. -/
noncomputable def hent (p : (Fin n → α) → ℝ) (A : Finset (Fin n)) : ℝ := ent p (res A)

theorem hent_mono (hp0 : ∀ x, 0 ≤ p x) {A B : Finset (Fin n)} (hAB : A ⊆ B) :
    hent p A ≤ hent p B :=
  ent_le_of_factor hp0 (fun y i => y ⟨i, hAB i.2⟩) fun _ => rfl

theorem hent_empty (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1) : hent p ∅ = 0 := by
  have : Subsingleton ((∅ : Finset (Fin n)) → α) :=
    ⟨fun f g => funext fun i => (notMem_empty _ i.2).elim⟩
  exact ent_subsingleton hp0 hp1 _

theorem hent_submod (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1) (A B : Finset (Fin n)) :
    hent p (A ∪ B) + hent p (A ∩ B) ≤ hent p A + hent p B := by
  have hW : hent p (A ∪ B) = ent p (fun x => (res (A ∩ B) x, res A x, res B x)) := by
    refine ent_eq_of_factor hp0
      (fun t i => if hi : i.1 ∈ A then t.2.1 ⟨i, hi⟩
        else t.2.2 ⟨i, (mem_union.1 i.2).resolve_left hi⟩)
      (fun y => (fun i => y ⟨i, inter_subset_union i.2⟩,
        fun i => y ⟨i, subset_union_left i.2⟩, fun i => y ⟨i, subset_union_right i.2⟩))
      (fun x => ?_) fun _ => rfl
    funext i
    simp only
    split <;> rfl
  have hA : hent p A = ent p (fun x => (res (A ∩ B) x, res A x)) :=
    ent_eq_of_factor hp0 (fun t => t.2) (fun y => (fun i => y ⟨i, inter_subset_left i.2⟩, y))
      (fun _ => rfl) fun _ => rfl
  have hB : hent p B = ent p (fun x => (res (A ∩ B) x, res B x)) :=
    ent_eq_of_factor hp0 (fun t => t.2) (fun y => (fun i => y ⟨i, inter_subset_right i.2⟩, y))
      (fun _ => rfl) fun _ => rfl
  rw [hW, hA, hB]
  exact ent_submod hp0 hp1 _ _ _

theorem hent_univ (hp0 : ∀ x, 0 ≤ p x) : hent p univ = ent p id :=
  ent_eq_of_factor hp0 (fun x i => x i) (fun y i => y ⟨i, mem_univ i⟩) (fun _ => rfl)
    fun _ => rfl

/-- **Shearer's lemma.** If every coordinate lies in at least `k` of the sets `F j`,
`j ∈ s`, then `k · H(X) ≤ ∑_j H(X_{F j})`. -/
theorem shearer (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1) {J : Type*}
    (F : J → Finset (Fin n)) (s : Finset J) (k : ℕ)
    (hcov : ∀ i, k ≤ #(s.filter fun j => i ∈ F j)) :
    k * ent p id ≤ ∑ j ∈ s, ent p (res (F j)) := by
  rw [← hent_univ hp0]
  exact shearer_setFunction (fun _ _ => hent_mono hp0) (hent_submod hp0 hp1)
    (hent_empty hp0 hp1) F s k hcov

/-- **Han's inequality.** `(n - 1) · H(X) ≤ ∑_i H(X_{[n] ∖ {i}})`. -/
theorem han (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1) :
    ((n - 1 : ℕ) : ℝ) * ent p id ≤ ∑ i, ent p (res (univ.erase i)) := by
  refine shearer hp0 hp1 (fun i => univ.erase i) univ (n - 1) fun i => ?_
  have : (univ.filter fun j : Fin n => i ∈ univ.erase j) = univ.erase i := by
    ext j
    simp [eq_comm]
  rw [this, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]

end Entropy

section Counting

variable {ι : Type*} [Fintype ι]

/-- Entropy is at most the log of the support size. -/
theorem H_le_log_card_of_support {q : ι → ℝ} (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∑ i, q i = 1)
    {t : Finset ι} (ht : t.Nonempty) (hsupp : ∀ i ∉ t, q i = 0) :
    H q ≤ log #t := by
  classical
  have hT : (0 : ℝ) < #t := by exact_mod_cast ht.card_pos
  have key := gibbs (q := fun i => if i ∈ t then 1 / (#t : ℝ) else 0) hq0 hq1
    (fun i => by split_ifs <;> positivity)
    (le_of_eq (by rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul,
      mul_one_div_cancel hT.ne']))
    (fun i hi => by
      have : i ∈ t := by
        by_contra hni
        rw [hsupp i hni] at hi
        exact lt_irrefl _ hi
      simp only [this, ↓reduceIte]
      positivity)
  have : ∀ i, q i * log (if i ∈ t then 1 / (#t : ℝ) else 0) = q i * -log #t := by
    intro i
    by_cases hi : i ∈ t
    · simp [hi, log_inv]
    · simp [hi, hsupp i hi]
  simp_rw [this] at key
  rw [← sum_mul, hq1] at key
  linarith

variable {α : Type*} [DecidableEq α] {n : ℕ}

/-- **Shearer's lemma, counting form.** If every coordinate lies in at least `k` of the sets
`F j`, `j ∈ s`, then a nonempty `𝓕` has `|𝓕|^k ≤ ∏_j |π_{F j}(𝓕)|`. -/
theorem card_pow_le_prod_card_image [Finite α] {𝓕 : Finset (Fin n → α)} (hne : 𝓕.Nonempty)
    {J : Type*} (F : J → Finset (Fin n)) (s : Finset J) (k : ℕ)
    (hcov : ∀ i, k ≤ #(s.filter fun j => i ∈ F j)) :
    #𝓕 ^ k ≤ ∏ j ∈ s, #(𝓕.image (res (F j))) := by
  have := Fintype.ofFinite α
  set N : ℝ := (#𝓕 : ℝ) with hN
  have hN0 : (0 : ℝ) < N := by rw [hN]; exact_mod_cast hne.card_pos
  let p : (Fin n → α) → ℝ := fun x => if x ∈ 𝓕 then 1 / N else 0
  have hp0 : ∀ x, 0 ≤ p x := fun x => by simp only [p]; split_ifs <;> positivity
  have hp1 : ∑ x, p x = 1 := by
    simp only [p]
    rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, ← hN, mul_one_div_cancel hN0.ne']
  have hlawid : law p id = p := by
    funext x
    simp [law, filter_eq']
  have hentid : ent p id = log N := by
    rw [ent, hlawid]
    have : ∀ x, negMulLog (p x) = if x ∈ 𝓕 then 1 / N * log N else 0 := by
      intro x
      simp only [p]
      split_ifs
      · rw [negMulLog, one_div, log_inv]
        ring
      · simp
    rw [H]
    simp_rw [this]
    rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, ← hN, ← mul_assoc,
      mul_one_div_cancel hN0.ne', one_mul]
  have hproj : ∀ j, ent p (res (F j)) ≤ log #(𝓕.image (res (F j))) := by
    intro j
    refine H_le_log_card_of_support (law_nonneg hp0 _) (by rw [sum_law, hp1])
      (hne.image _) fun y hy => ?_
    refine sum_eq_zero fun x hx => ?_
    have hxF : x ∉ 𝓕 := fun hxF => hy (mem_image.2 ⟨x, hxF, (mem_filter.1 hx).2⟩)
    simp [p, hxF]
  have key := (shearer hp0 hp1 F s k hcov).trans (sum_le_sum fun j _ => hproj j)
  rw [hentid, ← log_pow, ← log_prod (fun j _ => by
    exact_mod_cast ((hne.image (res (F j))).card_pos).ne')] at key
  have hpos : (0 : ℝ) < ∏ j ∈ s, (#(𝓕.image (res (F j))) : ℝ) :=
    prod_pos fun j _ => by exact_mod_cast (hne.image (res (F j))).card_pos
  have := (log_le_log_iff (by positivity) hpos).1 key
  rw [hN] at this
  exact_mod_cast this

/-- **Discrete Loomis–Whitney inequality** (from Han): `|𝓕|^(n-1) ≤ ∏_i |π_{[n]∖i}(𝓕)|`. -/
theorem card_pow_le_prod_card_image_erase [Finite α] {𝓕 : Finset (Fin n → α)}
    (hne : 𝓕.Nonempty) :
    #𝓕 ^ (n - 1) ≤ ∏ i, #(𝓕.image (res (univ.erase i))) := by
  refine card_pow_le_prod_card_image hne (fun i => univ.erase i) univ (n - 1) fun i => ?_
  have : (univ.filter fun j : Fin n => i ∈ univ.erase j) = univ.erase i := by
    ext j
    simp [eq_comm]
  rw [this, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]

end Counting

end DiscreteEntropy
