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

/-- **Shearer's lemma for set functions** on any finite index type. -/
theorem shearer_setFunction' {ι : Type*} [Fintype ι] [DecidableEq ι] {h : Finset ι → ℝ}
    (hmono : ∀ A B, A ⊆ B → h A ≤ h B)
    (hsub : ∀ A B, h (A ∪ B) + h (A ∩ B) ≤ h A + h B) (h0 : h ∅ = 0) {J : Type*}
    (F : J → Finset ι) (s : Finset J) (k : ℕ)
    (hcov : ∀ i, k ≤ #(s.filter fun j => i ∈ F j)) :
    k * h univ ≤ ∑ j ∈ s, h (F j) := by
  let e := Fintype.equivFin ι
  let g : Finset (Fin (Fintype.card ι)) → ℝ := fun S => h (S.map e.symm.toEmbedding)
  have hcov' : ∀ i, k ≤ #(s.filter fun j => i ∈ (F j).map e.toEmbedding) := fun i => by
    have : (s.filter fun j => i ∈ (F j).map e.toEmbedding) = s.filter fun j => e.symm i ∈ F j := by
      ext j
      simp [mem_map_equiv]
    rw [this]
    exact hcov _
  have key := shearer_setFunction (h := g)
    (fun A B hAB => hmono _ _ (map_subset_map.2 hAB))
    (fun A B => by simp only [g, map_union, map_inter]; exact hsub _ _)
    (by simp [g, h0]) (fun j => (F j).map e.toEmbedding) s k hcov'
  have hu : g univ = h univ := by simp [g]
  have hF : ∀ j, g ((F j).map e.toEmbedding) = h (F j) := fun j => by
    simp only [g, map_map]
    congr 1
    ext x
    simp
  rw [hu] at key
  simpa only [hF] using key

end SetFunction

section Entropy

variable {Ω : Type*} [Fintype Ω] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {α : Type*} [Fintype α] [DecidableEq α]

/-- Restriction of a vector to the coordinates in `A`. -/
def res (A : Finset ι) (x : ι → α) : A → α := fun i => x i

variable {r : Ω → ℝ}

/-- The entropy `H(X_A)` of the sub-vector of `X` on `A`. -/
noncomputable def hent (r : Ω → ℝ) (X : Ω → ι → α) (A : Finset ι) : ℝ :=
  ent r fun ω => res A (X ω)

omit [Fintype ι] in
theorem hent_mono (hr : ∀ ω, 0 ≤ r ω) (X : Ω → ι → α) {A B : Finset ι} (hAB : A ⊆ B) :
    hent r X A ≤ hent r X B :=
  ent_le_of_factor hr (fun y i => y ⟨i, hAB i.property⟩) fun _ => rfl

omit [Fintype ι] in
theorem hent_empty (hr : ∀ ω, 0 ≤ r ω) (hr1 : ∑ ω, r ω = 1) (X : Ω → ι → α) :
    hent r X ∅ = 0 := by
  have : Subsingleton ((∅ : Finset ι) → α) :=
    ⟨fun f g => funext fun i => (notMem_empty _ i.property).elim⟩
  exact ent_subsingleton hr hr1 _

omit [Fintype ι] in
theorem hent_submod (hr : ∀ ω, 0 ≤ r ω) (hr1 : ∑ ω, r ω = 1) (X : Ω → ι → α)
    (A B : Finset ι) :
    hent r X (A ∪ B) + hent r X (A ∩ B) ≤ hent r X A + hent r X B := by
  have hW : hent r X (A ∪ B) =
      ent r (fun ω => (res (A ∩ B) (X ω), res A (X ω), res B (X ω))) := by
    refine ent_eq_of_factor hr
      (fun t i => if hi : i.val ∈ A then t.2.1 ⟨i, hi⟩
        else t.2.2 ⟨i, (mem_union.1 i.property).resolve_left hi⟩)
      (fun y => (fun i => y ⟨i, inter_subset_union i.property⟩,
        fun i => y ⟨i, subset_union_left i.property⟩,
        fun i => y ⟨i, subset_union_right i.property⟩))
      (fun x => ?_) fun _ => rfl
    funext i
    simp only
    split <;> rfl
  have hA : hent r X A = ent r (fun ω => (res (A ∩ B) (X ω), res A (X ω))) :=
    ent_eq_of_factor hr (fun t => t.2) (fun y => (fun i => y ⟨i, inter_subset_left i.property⟩, y))
      (fun _ => rfl) fun _ => rfl
  have hB : hent r X B = ent r (fun ω => (res (A ∩ B) (X ω), res B (X ω))) :=
    ent_eq_of_factor hr (fun t => t.2) (fun y => (fun i => y ⟨i, inter_subset_right i.property⟩, y))
      (fun _ => rfl) fun _ => rfl
  rw [hW, hA, hB]
  exact ent_submod hr hr1 _ _ _

theorem hent_univ (hr : ∀ ω, 0 ≤ r ω) (X : Ω → ι → α) : hent r X univ = ent r X :=
  ent_eq_of_factor hr (fun x i => x i) (fun y i => y ⟨i, mem_univ i⟩) (fun _ => rfl)
    fun _ => rfl

/-- **Shearer's lemma.** If every coordinate lies in at least `k` of the sets `F j`,
`j ∈ s`, then `k · H(X) ≤ ∑_j H(X_{F j})`. -/
theorem shearer (hr : ∀ ω, 0 ≤ r ω) (hr1 : ∑ ω, r ω = 1) (X : Ω → ι → α) {J : Type*}
    (F : J → Finset ι) (s : Finset J) (k : ℕ)
    (hcov : ∀ i, k ≤ #(s.filter fun j => i ∈ F j)) :
    k * ent r X ≤ ∑ j ∈ s, ent r (fun ω => res (F j) (X ω)) := by
  rw [← hent_univ hr]
  exact shearer_setFunction' (fun _ _ => hent_mono hr X) (hent_submod hr hr1 X)
    (hent_empty hr hr1 X) F s k hcov

theorem card_filter_mem_erase (i : ι) :
    #(univ.filter fun j : ι => i ∈ univ.erase j) = Fintype.card ι - 1 := by
  have : (univ.filter fun j : ι => i ∈ univ.erase j) = univ.erase i := by
    ext j
    simp [eq_comm]
  rw [this, card_erase_of_mem (mem_univ _), card_univ]

/-- **Han's inequality.** `(n - 1) · H(X) ≤ ∑_i H(X_{[n] ∖ {i}})`. -/
theorem han (hr : ∀ ω, 0 ≤ r ω) (hr1 : ∑ ω, r ω = 1) (X : Ω → ι → α) :
    ((Fintype.card ι - 1 : ℕ) : ℝ) * ent r X ≤ ∑ i, ent r (fun ω => res (univ.erase i) (X ω)) :=
  shearer hr hr1 X (fun i => univ.erase i) univ _ fun i => (card_filter_mem_erase i).ge

end Entropy

section Counting

variable {Ω : Type*} [Fintype Ω]

/-- Entropy is at most the log of the support size. -/
theorem H_le_log_card_of_support {q : Ω → ℝ} (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∑ i, q i = 1)
    {t : Finset Ω} (ht : t.Nonempty) (hsupp : ∀ i ∉ t, q i = 0) :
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

variable [DecidableEq Ω]

/-- The uniform distribution on a finite set. -/
noncomputable def unif (𝓕 : Finset Ω) (ω : Ω) : ℝ := if ω ∈ 𝓕 then 1 / (#𝓕 : ℝ) else 0

omit [Fintype Ω] in
theorem unif_nonneg (𝓕 : Finset Ω) (ω : Ω) : 0 ≤ unif 𝓕 ω := by
  unfold unif
  split_ifs <;> positivity

theorem sum_unif {𝓕 : Finset Ω} (hne : 𝓕.Nonempty) : ∑ ω, unif 𝓕 ω = 1 := by
  have hN0 : (0 : ℝ) < #𝓕 := by exact_mod_cast hne.card_pos
  unfold unif
  rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_one_div_cancel hN0.ne']

omit [Fintype Ω] in
theorem unif_eq_zero {𝓕 : Finset Ω} {ω : Ω} (h : ω ∉ 𝓕) : unif 𝓕 ω = 0 := by
  simp [unif, h]

/-- The uniform distribution on `𝓕` has entropy `log |𝓕|`. -/
theorem ent_unif {𝓕 : Finset Ω} (hne : 𝓕.Nonempty) :
    ent (unif 𝓕) (fun ω => ω) = log #𝓕 := by
  have hN0 : (0 : ℝ) < #𝓕 := by exact_mod_cast hne.card_pos
  have hlaw : law (unif 𝓕) (fun ω => ω) = unif 𝓕 := by
    funext x
    simp [law, filter_eq']
  rw [ent, hlaw, H]
  have : ∀ x, negMulLog (unif 𝓕 x) = if x ∈ 𝓕 then 1 / (#𝓕 : ℝ) * log #𝓕 else 0 := by
    intro x
    unfold unif
    split_ifs
    · rw [negMulLog, one_div, log_inv]
      ring
    · simp
  simp_rw [this]
  rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, ← mul_assoc,
    mul_one_div_cancel hN0.ne', one_mul]

/-- Under the uniform distribution on `𝓕`, `H(F) ≤ log |F(𝓕)|`. -/
theorem ent_unif_le {T : Type*} [Fintype T] [DecidableEq T]
    {𝓕 : Finset Ω} (hne : 𝓕.Nonempty) (F : Ω → T) :
    ent (unif 𝓕) F ≤ log #(𝓕.image F) := by
  refine H_le_log_card_of_support (law_nonneg (unif_nonneg 𝓕) _)
    (by rw [sum_law, sum_unif hne]) (hne.image _) fun y hy => ?_
  refine sum_eq_zero fun x hx => ?_
  have hxF : x ∉ 𝓕 := fun hxF => hy (mem_image.2 ⟨x, hxF, (mem_filter.1 hx).2⟩)
  exact unif_eq_zero hxF

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : Type*} [DecidableEq α]

omit [Fintype ι] in
/-- **Shearer's lemma, counting form.** If every coordinate lies in at least `k` of the sets
`F j`, `j ∈ s`, then a nonempty `𝓕` has `|𝓕|^k ≤ ∏_j |π_{F j}(𝓕)|`. -/
theorem card_pow_le_prod_card_image [Finite ι] [Finite α] {𝓕 : Finset (ι → α)} (hne : 𝓕.Nonempty)
    {J : Type*} (F : J → Finset ι) (s : Finset J) (k : ℕ)
    (hcov : ∀ i, k ≤ #(s.filter fun j => i ∈ F j)) :
    #𝓕 ^ k ≤ ∏ j ∈ s, #(𝓕.image (res (F j))) := by
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite α
  have key := (shearer (unif_nonneg 𝓕) (sum_unif hne) (fun x => x) F s k hcov).trans
    (sum_le_sum fun j _ => ent_unif_le hne (res (F j)))
  rw [ent_unif hne, ← log_pow, ← log_prod (fun j _ => by
    exact_mod_cast ((hne.image (res (F j))).card_pos).ne')] at key
  have hpos : (0 : ℝ) < ∏ j ∈ s, (#(𝓕.image (res (F j))) : ℝ) :=
    prod_pos fun j _ => by exact_mod_cast (hne.image (res (F j))).card_pos
  have hN0 : (0 : ℝ) < #𝓕 := by exact_mod_cast hne.card_pos
  have := (log_le_log_iff (by positivity) hpos).1 key
  exact_mod_cast this

/-- **Discrete Loomis–Whitney inequality** (from Han): `|𝓕|^(n-1) ≤ ∏_i |π_{[n]∖i}(𝓕)|`. -/
theorem card_pow_le_prod_card_image_erase [Finite α] {𝓕 : Finset (ι → α)}
    (hne : 𝓕.Nonempty) :
    #𝓕 ^ (Fintype.card ι - 1) ≤ ∏ i, #(𝓕.image (res (univ.erase i))) :=
  card_pow_le_prod_card_image hne (fun i => univ.erase i) univ _ fun i =>
    (card_filter_mem_erase i).ge

end Counting

end DiscreteEntropy
