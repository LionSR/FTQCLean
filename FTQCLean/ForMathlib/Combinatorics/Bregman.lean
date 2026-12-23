/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.KahnIndependent
import Mathlib.Data.Fintype.Perm
import Mathlib.Order.Interval.Finset.Nat

/-!
# Brégman's theorem (Minc's conjecture)

The permanent of an `n × n` zero-one matrix with row sums `r₁, …, rₙ` is at most
`∏ᵢ (rᵢ!)^(1/rᵢ)`. We encode the matrix by its row supports `A i ⊆ [n]`; the permanent is the
number of permutations `σ` with `σ i ∈ A i` for all `i`.

The proof is Radhakrishnan's entropy argument. Let `σ` be a uniform random perfect matching.
Reveal `σ` row by row in the order given by a permutation `τ`. When row `i` is revealed, `σ i`
is among the `Nᵢ(σ, τ)` columns of `A i` not yet used, so the chain rule gives
`log perm(A) = H(σ) ≤ ∑ᵢ E[log Nᵢ(σ, τ)]`. Averaging over all `τ`, `Nᵢ(σ, τ)` is uniform on
`{1, …, rᵢ}` for each fixed `σ`, which gives `∑ᵢ log(rᵢ!) / rᵢ`.

## Main results

* `Bregman.sum_up`: the rank of a fixed element of a set `R` under a uniform random ordering
  is uniform on `{1, …, |R|}`.
* `Bregman.card_perfect_le`: **Brégman's theorem**.
-/

open Finset Real DiscreteEntropy

namespace Bregman

variable {n : ℕ}

section Rank

/-- The number of elements of `R` placed at or after `j` by the ordering `τ`. -/
def up (R : Finset (Fin n)) (τ : Equiv.Perm (Fin n)) (j : Fin n) : ℕ :=
  #(R.filter fun l => τ j ≤ τ l)

theorem swap_mem_iff {R : Finset (Fin n)} {i j : Fin n} (hi : i ∈ R) (hj : j ∈ R) (l : Fin n) :
    Equiv.swap i j l ∈ R ↔ l ∈ R := by
  rw [Equiv.swap_apply_def]
  split_ifs with h1 h2
  · subst h1
    exact ⟨fun _ => hi, fun _ => hj⟩
  · subst h2
    exact ⟨fun _ => hj, fun _ => hi⟩
  · rfl

theorem up_mul_swap {R : Finset (Fin n)} {i j : Fin n} (hi : i ∈ R) (hj : j ∈ R)
    (τ : Equiv.Perm (Fin n)) : up R (τ * Equiv.swap i j) i = up R τ j := by
  unfold up
  have : (R.filter fun l => (τ * Equiv.swap i j) i ≤ (τ * Equiv.swap i j) l) =
      (R.filter fun l => τ j ≤ τ l).map (Equiv.swap i j).toEmbedding := by
    ext l
    simp only [mem_filter, mem_map_equiv, Equiv.Perm.mul_apply, Equiv.swap_apply_left,
      Equiv.symm_swap, swap_mem_iff hi hj]
  rw [this, card_map]

theorem sum_up_eq {R : Finset (Fin n)} {i j : Fin n} (hi : i ∈ R) (hj : j ∈ R) (g : ℕ → ℝ) :
    ∑ τ, g (up R τ j) = ∑ τ, g (up R τ i) := by
  rw [← Equiv.sum_comp (Equiv.mulRight (Equiv.swap i j)) (fun τ => g (up R τ i))]
  refine sum_congr rfl fun τ _ => ?_
  rw [Equiv.coe_mulRight, up_mul_swap hi hj]

theorem one_le_up {R : Finset (Fin n)} {j : Fin n} (hj : j ∈ R) (τ : Equiv.Perm (Fin n)) :
    1 ≤ up R τ j :=
  card_pos.2 ⟨j, mem_filter.2 ⟨hj, le_rfl⟩⟩

theorem up_le (R : Finset (Fin n)) (τ : Equiv.Perm (Fin n)) (j : Fin n) : up R τ j ≤ #R :=
  card_le_card (filter_subset _ _)

theorem up_injOn (R : Finset (Fin n)) (τ : Equiv.Perm (Fin n)) : Set.InjOn (up R τ) R := by
  intro j hj j' hj' h
  by_contra hne
  have hlt : ∀ a b, a ∈ R → b ∈ R → τ a < τ b → up R τ b < up R τ a := by
    intro a b ha hb hab
    refine card_lt_card ⟨fun l hl => ?_, fun hsub => ?_⟩
    · obtain ⟨hl1, hl2⟩ := mem_filter.1 hl
      exact mem_filter.2 ⟨hl1, hab.le.trans hl2⟩
    · have := (mem_filter.1 (hsub (mem_filter.2 ⟨ha, le_rfl⟩))).2
      exact absurd hab (not_lt.2 this)
  rcases lt_or_gt_of_ne (τ.injective.ne hne) with hlt' | hlt'
  · exact absurd h (hlt j j' hj hj' hlt').ne'
  · exact absurd h (hlt j' j hj' hj hlt').ne

theorem image_up (R : Finset (Fin n)) (τ : Equiv.Perm (Fin n)) :
    R.image (up R τ) = Icc 1 #R := by
  refine eq_of_subset_of_card_le (fun k hk => ?_) ?_
  · obtain ⟨j, hj, rfl⟩ := mem_image.1 hk
    exact mem_Icc.2 ⟨one_le_up hj τ, up_le R τ j⟩
  · rw [card_image_of_injOn (up_injOn R τ), Nat.card_Icc, Nat.add_sub_cancel]

/-- **Rank uniformity.** For `i ∈ R`, summing `g` of the rank of `i` over all orderings gives
`(n! / |R|) ∑_{k=1}^{|R|} g k`. -/
theorem sum_up {R : Finset (Fin n)} {i : Fin n} (hi : i ∈ R) (g : ℕ → ℝ) :
    #R * ∑ τ, g (up R τ i) = n.factorial * ∑ k ∈ Icc 1 #R, g k := by
  calc (#R : ℝ) * ∑ τ, g (up R τ i) = ∑ j ∈ R, ∑ τ, g (up R τ j) := by
        rw [sum_congr rfl fun j hj => sum_up_eq hi hj g, sum_const, nsmul_eq_mul]
    _ = ∑ τ : Equiv.Perm (Fin n), ∑ j ∈ R, g (up R τ j) := sum_comm
    _ = ∑ _τ : Equiv.Perm (Fin n), ∑ k ∈ Icc 1 #R, g k := by
        refine sum_congr rfl fun τ _ => ?_
        rw [← image_up R τ, sum_image (up_injOn R τ)]
    _ = n.factorial * ∑ k ∈ Icc 1 #R, g k := by
        rw [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

theorem sum_Icc_log (m : ℕ) : ∑ k ∈ Icc 1 m, log (k : ℝ) = log (m.factorial : ℝ) := by
  rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, Nat.add_sub_cancel,
    ← log_prod (fun k _ => by positivity)]
  congr 1
  rw [← prod_range_add_one_eq_factorial]
  push_cast
  exact prod_congr rfl fun k _ => by ring

end Rank

section Chain

variable (A : Fin n → Finset (Fin n))

/-- Perfect matchings: permutations `σ` with `σ i ∈ A i` for every row `i`. -/
def perfect : Finset (Equiv.Perm (Fin n)) := univ.filter fun σ => ∀ i, σ i ∈ A i

/-- The rows revealed before step `t` by the ordering `τ`. -/
def before (τ : Equiv.Perm (Fin n)) (t : ℕ) : Finset (Fin n) :=
  univ.filter fun j => (τ j : ℕ) < t

/-- The columns of row `i` not used by rows revealed before `i`. -/
def avail (σ τ : Equiv.Perm (Fin n)) (i : Fin n) : ℕ :=
  #(A i \ (univ.filter fun j => τ j < τ i).image σ)

variable {A}

theorem mem_perfect_of_pos {σ : Equiv.Perm (Fin n)} (h : 0 < unif (perfect A) σ) :
    σ ∈ perfect A := by
  by_contra hσ
  rw [unif_eq_zero hσ] at h
  exact lt_irrefl _ h

/-- The chain rule along the ordering `τ`, up to step `t`. -/
theorem chain (hne : (perfect A).Nonempty) (τ : Equiv.Perm (Fin n)) (t : ℕ) (ht : t ≤ n) :
    ent (unif (perfect A)) (fun σ => res (before τ t) ⇑σ) ≤
      ∑ j ∈ before τ t, ∑ σ, unif (perfect A) σ * log (avail A σ τ j) := by
  set r := unif (perfect A) with hrdef
  have hr : ∀ σ, 0 ≤ r σ := unif_nonneg _
  have hr1 : ∑ σ, r σ = 1 := sum_unif hne
  induction t with
  | zero =>
    have : Subsingleton (↥(before τ 0) → Fin n) :=
      ⟨fun f g => funext fun k => absurd (mem_filter.1 k.property).2 (Nat.not_lt_zero _)⟩
    rw [ent_subsingleton hr hr1]
    exact (sum_eq_zero fun j hj => absurd (mem_filter.1 hj).2 (Nat.not_lt_zero _)).symm.le
  | succ t ih =>
    have htn : t < n := by omega
    set i := τ.symm ⟨t, htn⟩ with hidef
    have hi : τ i = ⟨t, htn⟩ := τ.apply_symm_apply _
    have hmem : ∀ k, k ∈ before τ (t + 1) ↔ k = i ∨ k ∈ before τ t := by
      intro k
      simp only [before, mem_filter, mem_univ, true_and, hidef, Equiv.eq_symm_apply,
        Fin.ext_iff]
      omega
    have hiE : i ∉ before τ t := by
      simp [before, hi]
    have hfac : ent r (fun σ => res (before τ (t + 1)) ⇑σ) =
        ent r (fun σ => (res (before τ t) ⇑σ, σ i)) := by
      refine ent_eq_of_factor hr
        (fun p k => if h : k.val = i then p.2
          else p.1 ⟨k, ((hmem k).1 k.property).resolve_left h⟩)
        (fun y => (fun k => y ⟨k, (hmem k).2 (Or.inr k.property)⟩, y ⟨i, (hmem i).2 (Or.inl rfl)⟩))
        (fun σ => funext fun k => ?_) fun _ => rfl
      simp only
      split
      · rename_i h
        exact congrArg σ h
      · rfl
    have hT : ∀ σ, 0 < r σ → σ i ∈ A i \ univ.image (res (before τ t) ⇑σ) := by
      intro σ hσ
      have hσ' := mem_perfect_of_pos hσ
      refine mem_sdiff.2 ⟨(mem_filter.1 hσ').2 i, fun hin => ?_⟩
      obtain ⟨k, -, hk⟩ := mem_image.1 hin
      have : k.val = i := σ.injective hk
      exact hiE (this ▸ k.property)
    have hcard : ∀ σ : Equiv.Perm (Fin n),
        #(A i \ univ.image (res (before τ t) ⇑σ)) = avail A σ τ i := by
      intro σ
      unfold avail
      congr 2
      ext c
      simp only [mem_image, mem_univ, true_and, res, mem_filter, before, hi, Fin.lt_def]
      exact ⟨fun ⟨k, hk⟩ => ⟨k, (mem_filter.1 k.property).2, hk.2⟩,
        fun ⟨k, hk, hk'⟩ => ⟨⟨k, mem_filter.2 ⟨mem_univ _, hk⟩⟩, mem_univ _, hk'⟩⟩
    have key := ent_pair_le_of_mem hr hr1 (fun σ => res (before τ t) ⇑σ)
      (fun σ => σ i) (fun z => A i \ univ.image z) hT
    simp_rw [hcard] at key
    have hb : before τ (t + 1) = insert i (before τ t) := by
      ext k
      rw [mem_insert]
      exact hmem k
    have hR : ∑ j ∈ before τ (t + 1), ∑ σ, r σ * log (avail A σ τ j) =
        ∑ j ∈ before τ t, ∑ σ, r σ * log (avail A σ τ j) + ∑ σ, r σ * log (avail A σ τ i) := by
      rw [hb, sum_insert hiE, add_comm]
    rw [hfac, hR]
    linarith [ih htn.le]

/-- For a fixed ordering `τ`: `log perm(A) ≤ ∑ᵢ E[log Nᵢ(σ, τ)]`. -/
theorem log_card_le (hne : (perfect A).Nonempty) (τ : Equiv.Perm (Fin n)) :
    log #(perfect A) ≤ ∑ i, ∑ σ, unif (perfect A) σ * log (avail A σ τ i) := by
  have hb : before τ n = univ :=
    eq_univ_of_forall fun j => mem_filter.2 ⟨mem_univ _, (τ j).isLt⟩
  have hc := chain hne τ n le_rfl
  have hent : ent (unif (perfect A)) (fun σ => res (before τ n) ⇑σ) = log #(perfect A) := by
    rw [← ent_unif hne]
    refine ent_eq_of_factor (unif_nonneg _) (fun σ k => σ k)
      (fun y => if h : Function.Bijective (fun k : Fin n => y ⟨k, by rw [hb]; exact mem_univ k⟩)
        then Equiv.ofBijective _ h else 1)
      (fun _ => rfl) fun σ => ?_
    split
    · ext k
      rfl
    · rename_i h
      exact absurd σ.bijective h
  rw [hent] at hc
  have hR : ∑ j ∈ before τ n, ∑ σ, unif (perfect A) σ * log (avail A σ τ j) =
      ∑ j, ∑ σ, unif (perfect A) σ * log (avail A σ τ j) := by
    rw [hb]
  linarith

theorem avail_eq {σ : Equiv.Perm (Fin n)} (τ : Equiv.Perm (Fin n)) (i : Fin n) :
    avail A σ τ i = up (univ.filter fun j => σ j ∈ A i) τ i := by
  unfold avail up
  conv_rhs => rw [← card_image_of_injective _ σ.injective]
  congr 1
  ext c
  simp only [mem_sdiff, mem_image, mem_filter, mem_univ, true_and, not_exists, not_and]
  constructor
  · rintro ⟨hc, hnot⟩
    refine ⟨σ.symm c, ⟨by simpa using hc, ?_⟩, by simp⟩
    by_contra hlt
    exact hnot (σ.symm c) (lt_of_not_ge hlt) (by simp)
  · rintro ⟨j, ⟨hj, hle⟩, rfl⟩
    refine ⟨hj, fun j' hlt heq => ?_⟩
    rw [σ.injective heq] at hlt
    exact absurd hle (not_le.2 hlt)

theorem card_rowSet (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    #(univ.filter fun j => σ j ∈ A i) = #(A i) := by
  have : (univ.filter fun j => σ j ∈ A i) = (A i).map σ.symm.toEmbedding := by
    ext j
    simp [mem_map_equiv]
  rw [this, card_map]

end Chain

/-- **Brégman's theorem (Minc's conjecture).** The permanent of a zero-one matrix with row
supports `A i` is at most `∏ᵢ (rᵢ!)^(1/rᵢ)`, where `rᵢ = |A i|`. -/
theorem card_perfect_le (A : Fin n → Finset (Fin n)) :
    (#(perfect A) : ℝ) ≤ ∏ i, ((#(A i)).factorial : ℝ) ^ (1 / (#(A i) : ℝ)) := by
  rcases (perfect A).eq_empty_or_nonempty with he | hne
  · rw [he, card_empty, Nat.cast_zero]
    exact prod_nonneg fun i _ => by positivity
  set r := unif (perfect A) with hrdef
  obtain ⟨σ₀, hσ₀⟩ := id hne
  have hrow : ∀ i, 1 ≤ #(A i) := fun i => card_pos.2 ⟨σ₀ i, (mem_filter.1 hσ₀).2 i⟩
  have havg : ∀ σ ∈ perfect A, ∀ i, ∑ τ, log (avail A σ τ i : ℝ) =
      n.factorial / #(A i) * log ((#(A i)).factorial) := by
    intro σ hσ i
    have hiR : i ∈ univ.filter fun j => σ j ∈ A i :=
      mem_filter.2 ⟨mem_univ _, (mem_filter.1 hσ).2 i⟩
    have h := sum_up hiR (fun k => log (k : ℝ))
    rw [card_rowSet, sum_Icc_log] at h
    simp_rw [avail_eq]
    have hpos : (0 : ℝ) < #(A i) := by exact_mod_cast hrow i
    rw [div_mul_eq_mul_div, eq_div_iff hpos.ne', mul_comm]
    exact h
  have hfact : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  have hsum : (n.factorial : ℝ) * log #(perfect A) ≤
      n.factorial * ∑ i, log ((#(A i)).factorial) / #(A i) := by
    calc (n.factorial : ℝ) * log #(perfect A) = ∑ _τ : Equiv.Perm (Fin n), log #(perfect A) := by
          rw [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ τ, ∑ i, ∑ σ, r σ * log (avail A σ τ i) := sum_le_sum fun τ _ => log_card_le hne τ
      _ = ∑ i, ∑ σ, r σ * ∑ τ, log (avail A σ τ i) := by
          rw [sum_comm]
          refine sum_congr rfl fun i _ => ?_
          rw [sum_comm]
          simp_rw [mul_sum]
      _ = ∑ i, ∑ σ, r σ * (n.factorial / #(A i) * log ((#(A i)).factorial)) := by
          refine sum_congr rfl fun i _ => sum_congr rfl fun σ _ => ?_
          by_cases hσ : σ ∈ perfect A
          · rw [havg σ hσ i]
          · rw [hrdef, unif_eq_zero hσ, zero_mul, zero_mul]
      _ = ∑ i, n.factorial / #(A i) * log ((#(A i)).factorial) := by
          have hr1 : ∑ σ, r σ = 1 := sum_unif hne
          refine sum_congr rfl fun i _ => ?_
          rw [← sum_mul, hr1, one_mul]
      _ = n.factorial * ∑ i, log ((#(A i)).factorial) / #(A i) := by
          rw [mul_sum]
          exact sum_congr rfl fun i _ => by ring
  have hlog := le_of_mul_le_mul_left hsum hfact
  have hpos : (0 : ℝ) < #(perfect A) := by exact_mod_cast hne.card_pos
  calc (#(perfect A) : ℝ) = exp (log #(perfect A)) := (exp_log hpos).symm
    _ ≤ exp (∑ i, log ((#(A i)).factorial) / #(A i)) := exp_le_exp.2 hlog
    _ = ∏ i, ((#(A i)).factorial : ℝ) ^ (1 / (#(A i) : ℝ)) := by
        rw [exp_sum]
        refine prod_congr rfl fun i _ => ?_
        rw [rpow_def_of_pos (by exact_mod_cast (#(A i)).factorial_pos), div_eq_mul_one_div]

end Bregman
