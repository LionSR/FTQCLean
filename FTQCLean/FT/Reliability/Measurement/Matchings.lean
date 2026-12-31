/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.ForMathlib.Combinatorics.PermCount
import FTQCLean.FT.Reliability.Measurement.Incidences
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Tactic.NormNum
import Mathlib.Data.Fintype.BigOperators

/-!
# Sending checks across blocks by a union of matchings

There are n blocks on either side. Each block on the left sends its
contributions to the right using a prescribed list of permutations.
Parallel edges are allowed. The finite first moment test permits a
different required number of neighbours at each cardinality.

We need a range of expansion inverse in the degree, uniformly as the
degree increases. A range exponentially small in the degree does not
suffice for the tail estimate on errors concentrated in a few blocks.
We use the permutation count of FTQCLean.
-/

open Finset

namespace Reliability.Matchings

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {a : ℕ}

/-- The endpoint of an incidence. -/
def endpoint (π : Fin a → Equiv.Perm ι) (e : ι × Fin a) : ι := π e.2 e.1

/-- All distinct endpoints reached by the indicated set. -/
def neighbours (π : Fin a → Equiv.Perm ι) (s : Finset ι) : Finset ι :=
  (s ×ˢ univ).image (endpoint π)

/-- Families sending all incidences of s into t. -/
def into (a : ℕ) (s t : Finset ι) : Finset (Fin a → Equiv.Perm ι) :=
  Fintype.piFinset fun _ ↦ {σ : Equiv.Perm ι | ∀ i ∈ s, σ i ∈ t}

theorem mem_into {π : Fin a → Equiv.Perm ι} {s t : Finset ι} :
    π ∈ into a s t ↔ neighbours π s ⊆ t := by
  simp only [into, Fintype.mem_piFinset, mem_filter, mem_univ, true_and]
  constructor
  · intro h x hx
    obtain ⟨⟨i, j⟩, hij, rfl⟩ := mem_image.mp hx
    exact h j i (mem_product.mp hij).1
  · intro h j i hi
    exact h (mem_image.mpr ⟨(i, j), mem_product.mpr ⟨hi, mem_univ _⟩, rfl⟩)

theorem into_bound (a : ℕ) (s t : Finset ι) :
    (#(into a s t) : ℝ) ≤
      Fintype.card (Fin a → Equiv.Perm ι) * ((#t : ℝ) / Fintype.card ι) ^ (a * #s) := by
  rw [into, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fun,
    Fintype.card_perm, Fintype.card_fin, Nat.mul_comm a, pow_mul]
  push_cast
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (Equiv.Perm.card_mapsTo_le s t) _

/-- Upper bound on the chance that some s-set reaches at most k neighbours. -/
def term (n a s k : ℕ) : ℝ :=
  (n.choose s : ℝ) * n.choose k * ((k : ℝ) / n) ^ (a * s)

variable (ι) in
theorem exists_matchings (a : ℕ) (sizes : Finset ℕ) (k : ℕ → ℕ)
    (hk : ∀ s ∈ sizes, k s ≤ Fintype.card ι)
    (h : ∑ s ∈ sizes, term (Fintype.card ι) a s (k s) < 1) :
    ∃ π : Fin a → Equiv.Perm ι, ∀ S : Finset ι, #S ∈ sizes → k #S < #(neighbours π S) := by
  let V := (univ : Finset ι)
  let U := sizes.biUnion fun s ↦ (V.powersetCard s).biUnion fun S ↦
    (V.powersetCard (k s)).biUnion fun T ↦ into a S T
  have hc : #U ≤ ∑ s ∈ sizes, ∑ S ∈ V.powersetCard s,
      ∑ T ∈ V.powersetCard (k s), #(into a S T) :=
    card_biUnion_le.trans <| sum_le_sum fun _ _ ↦ card_biUnion_le.trans <|
      sum_le_sum fun _ _ ↦ card_biUnion_le
  let N := (Fintype.card (Fin a → Equiv.Perm ι) : ℝ)
  let n := Fintype.card ι
  have hb : (#U : ℝ) < N := by
    calc
      _ ≤ ∑ s ∈ sizes, ∑ S ∈ V.powersetCard s,
          ∑ T ∈ V.powersetCard (k s), (#(into a S T) : ℝ) := by exact_mod_cast hc
      _ ≤ ∑ s ∈ sizes, N * term n a s (k s) := by
        refine sum_le_sum fun s _ ↦ ?_
        calc
          _ ≤ ∑ _S ∈ V.powersetCard s, ∑ _T ∈ V.powersetCard (k s),
              N * ((k s : ℝ) / n) ^ (a * s) := by
            refine sum_le_sum fun S hS ↦ sum_le_sum fun T hT ↦ ?_
            have hx := into_bound a S T
            rw [(mem_powersetCard.mp hS).2, (mem_powersetCard.mp hT).2] at hx
            exact hx
          _ = _ := by
            simp only [V, n, term, sum_const, card_powersetCard, card_univ, nsmul_eq_mul]
            ring
      _ < N := by
        rw [← mul_sum]
        exact mul_lt_of_lt_one_right (by unfold N; positivity) h
  obtain ⟨π, hπ⟩ : ∃ π, π ∉ U := by
    by_contra! hmem
    rw [eq_univ_of_forall hmem, card_univ] at hb
    exact lt_irrefl N hb
  refine ⟨π, fun S hS ↦ ?_⟩
  by_contra! hsmall
  have hsize : k #S ≤ #V := by simpa only [V, card_univ] using hk #S hS
  obtain ⟨T, ht, htv, htcard⟩ :=
    exists_subsuperset_card_eq (subset_univ (neighbours π S)) hsmall hsize
  exact hπ (mem_biUnion.mpr ⟨#S, hS, mem_biUnion.mpr
    ⟨S, mem_powersetCard.mpr ⟨subset_univ _, rfl⟩, mem_biUnion.mpr
      ⟨T, mem_powersetCard.mpr ⟨htv, htcard⟩, mem_into.mpr ht⟩⟩⟩)

private theorem fraction_power {x : ℝ} {v : ℕ} (hx : 0 ≤ x)
    (h : x * v + 1 ≤ (v : ℝ)) : x ^ v ≤ 1 / 2 := by
  have hv : (0 : ℝ) < v := by
    linarith only [h, mul_nonneg hx (Nat.cast_nonneg (α := ℝ) v)]
  have he : x * (1 + 1 / v) ≤ 1 := by
    have hl : x ≤ 1 := by
      apply le_of_mul_le_mul_right _ hv
      linarith only [h]
    field_simp
    linarith only [h, hl]
  have hu : 2 ≤ (1 + 1 / (v : ℝ)) ^ v := by
    apply le_trans _ (one_add_mul_le_pow (by linarith [show 0 ≤ 1 / (v : ℝ) by positivity]) v)
    rw [mul_one_div, div_self hv.ne']
    norm_num
  rw [le_div_iff₀ (by norm_num)]
  calc
    _ ≤ x ^ v * (1 + 1 / (v : ℝ)) ^ v :=
      mul_le_mul_of_nonneg_left hu (by positivity)
    _ = _ := (mul_pow _ _ _).symm
    _ ≤ 1 := pow_le_one₀ (by positivity) he

variable (ι) in
/-- Each set containing at least 1/u of the blocks reaches more than
k distinct recipients, where k may be as large as (1 - 1/v) n. -/
theorem exists_cover [Nonempty ι] (u v k : ℕ) (hk : k * v + Fintype.card ι ≤
    Fintype.card ι * v) :
    ∃ π : Fin (3 * u * v) → Equiv.Perm ι, ∀ S : Finset ι, Fintype.card ι ≤ #S * u →
      k < #(neighbours π S) := by
  let n := Fintype.card ι
  have hn : 0 < n := Fintype.card_pos
  change k * v + n ≤ n * v at hk
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hkn : k ≤ n := by
    by_contra! h
    have ha := Nat.mul_le_mul_right v h.le
    omega
  have hx : (k : ℝ) / n * v + 1 ≤ v := by
    have hr : (k : ℝ) * v + n ≤ n * (v : ℝ) := by exact_mod_cast hk
    field_simp
    linarith only [hr]
  have hp := fraction_power (by positivity) hx
  by_cases hu : u = 0
  · exact ⟨fun _ ↦ Equiv.refl _, fun _ h ↦ by simp [hu] at h⟩
  have hw : ∃ t, n ≤ t * u := ⟨n, Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hu)⟩
  let s := Nat.find hw
  have hs : n ≤ s * u := Nat.find_spec hw
  have hc : term n (3 * u * v) s k < 1 := by
    have hf : (n.choose s : ℝ) * n.choose k ≤ 4 ^ n := by
      have hh := Nat.mul_le_mul (Nat.choose_le_two_pow n s) (Nat.choose_le_two_pow n k)
      rw [← mul_pow] at hh
      exact_mod_cast hh
    have he : ((k : ℝ) / n) ^ (3 * u * v * s) ≤ (1 / 2) ^ (3 * n) := by
      rw [show 3 * u * v * s = v * (3 * (s * u)) by ring, pow_mul]
      exact (pow_le_pow_left₀ (by positivity) hp _).trans
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.mul_le_mul_left 3 hs))
    unfold term
    apply lt_of_le_of_lt (mul_le_mul hf he (by positivity) (by positivity))
    rw [pow_mul, ← mul_pow]
    exact pow_lt_one₀ (by norm_num) (by norm_num) hn.ne'
  obtain ⟨π, hπ⟩ := exists_matchings ι (3 * u * v) {s} (fun _ ↦ k)
    (fun _ _ ↦ hkn) (by simpa only [sum_singleton] using hc)
  refine ⟨π, fun S hS ↦ ?_⟩
  have hle : s ≤ #S := Nat.find_min' hw hS
  obtain ⟨T, hT, ht⟩ := exists_subset_card_eq hle
  exact (hπ T (mem_singleton.mpr ht)).trans_le <| card_le_card <|
    image_mono (endpoint π) <| product_subset_product hT (Subset.refl _)

private theorem weight_choose {n : ℕ} (hn : 0 < n) (r : ℕ) :
    (n.choose r : ℝ) * ((r : ℝ) / n) ^ r ≤ 3 ^ r := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  calc
    _ ≤ (n : ℝ) ^ r / r.factorial * ((r : ℝ) / n) ^ r :=
      mul_le_mul_of_nonneg_right (Nat.choose_le_pow_div _ _) (by positivity)
    _ = (r : ℝ) ^ r / r.factorial := by rw [div_pow]; field_simp
    _ ≤ Real.exp r := Real.pow_div_factorial_le_exp _ (Nat.cast_nonneg _) r
    _ = Real.exp 1 ^ r := by rw [← Real.exp_natCast_mul, mul_one]
    _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _

private theorem powers {d : ℕ} (h : 2 ≤ d) :
    4 * (7 * d * 3 ^ (7 * d + 1)) ≤ 1073741824 ^ (d - 1) := by
  induction d, h using Nat.le_induction with
  | base => norm_num
  | succ d hd ih =>
    rw [show 7 * (d + 1) + 1 = (7 * d + 1) + 7 by omega, pow_add,
      show d + 1 - 1 = (d - 1) + 1 by omega, pow_succ 1073741824]
    have he := Nat.mul_le_mul_right (3 ^ (7 * d + 1)) hd
    linarith only [ih, he, Nat.zero_le (3 ^ (7 * d + 1))]

/-- First moment term at degree 8d, for inverse-degree density.
The constant is uniform in d. -/
theorem term_sparse {n d s : ℕ} (hd : 2 ≤ d) (hs : 0 < s)
    (hsmall : 1073741824 * (7 * d * s) ≤ n) :
    term n (8 * d) s (7 * d * s) ≤ (1 / 4) ^ s := by
  have hn : 0 < n := lt_of_lt_of_le (by positivity) hsmall
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  let k := 7 * d * s
  let x := (k : ℝ) / n
  have hx : 0 ≤ x := by unfold x; positivity
  have hratio : x ≤ 1 / 1073741824 := by
    have hc : (1073741824 : ℝ) * k ≤ n := by exact_mod_cast hsmall
    unfold x
    rw [div_le_div_iff₀ hn' (by norm_num)]
    linarith
  have hp : (7 * (d : ℝ) * 3 ^ (7 * d + 1)) * x ^ (d - 1) ≤ 1 / 4 := by
    have hc : (4 : ℝ) * (7 * d * 3 ^ (7 * d + 1)) ≤ 1073741824 ^ (d - 1) := by
      exact_mod_cast powers hd
    refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hratio (d - 1))
      (show 0 ≤ 7 * (d : ℝ) * 3 ^ (7 * d + 1) by positivity)) ?_
    rw [div_pow, one_pow, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [hc]
  have hx' : x = (s : ℝ) / n * (7 * (d : ℝ)) := by unfold x k; push_cast; ring
  have he : 8 * d * s = k + s + (d - 1) * s := by
    rw [add_assoc, ← one_add_mul, Nat.add_sub_cancel' (by omega : 1 ≤ d)]
    unfold k
    ring
  calc
    term n (8 * d) s k =
        ((n.choose s : ℝ) * ((s : ℝ) / n) ^ s) *
        ((n.choose k : ℝ) * x ^ k) * (7 * (d : ℝ)) ^ s * x ^ ((d - 1) * s) := by
      change (n.choose s : ℝ) * n.choose k * x ^ (8 * d * s) = _
      rw [he, pow_add, pow_add, show x ^ s = ((s : ℝ) / n) ^ s *
        (7 * (d : ℝ)) ^ s from by rw [hx', mul_pow]]
      ring
    _ ≤ 3 ^ s * 3 ^ k * (7 * (d : ℝ)) ^ s * x ^ ((d - 1) * s) := by
      gcongr
      · exact weight_choose hn s
      · exact weight_choose hn k
    _ = (7 * (d : ℝ) * 3 ^ (7 * d + 1) * x ^ (d - 1)) ^ s := by
      rw [mul_pow _ (x ^ (d - 1)), mul_pow (7 * (d : ℝ)) _ s,
        ← pow_mul, ← pow_mul, add_mul, one_mul, pow_add]
      unfold k
      ring
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hp _

variable (ι) in
/-- Uniform lossless expansion on sets up to m. For 8d matchings, the
sufficient upper bound on m is a fixed positive multiple of n/d. -/
theorem exists_sparse {d m : ℕ} (hd : 2 ≤ d)
    (hm : 1073741824 * (7 * d * m) ≤ Fintype.card ι) :
    ∃ π : Fin (8 * d) → Equiv.Perm ι, ∀ S : Finset ι, #S ≤ m →
      7 * d * #S ≤ #(neighbours π S) := by
  let sizes := Ico 1 (m + 1)
  have hc : ∀ s ∈ sizes, 1073741824 * (7 * d * s) ≤ Fintype.card ι := by
    intro s hs
    have hu := Nat.le_of_lt_succ (mem_Ico.mp hs).2
    exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hu)).trans hm
  have hk : ∀ s ∈ sizes, 7 * d * s ≤ Fintype.card ι := fun s hs ↦
    (Nat.le_mul_of_pos_left _ (by norm_num)).trans (hc s hs)
  have h : ∑ s ∈ sizes, term (Fintype.card ι) (8 * d) s (7 * d * s) < 1 := by
    calc
      _ ≤ ∑ s ∈ sizes, (1 / 4 : ℝ) ^ s := sum_le_sum fun s hs ↦
        term_sparse hd (mem_Ico.mp hs).1 (hc s hs)
      _ ≤ (1 / 4 : ℝ) ^ 1 / (1 - 1 / 4) :=
        geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num)
      _ < 1 := by norm_num
  obtain ⟨π, hπ⟩ := exists_matchings ι (8 * d) sizes (fun s ↦ 7 * d * s) hk h
  refine ⟨π, fun S hS ↦ ?_⟩
  rcases Nat.eq_zero_or_pos #S with hz | hp
  · rw [hz, Nat.mul_zero]
    exact Nat.zero_le _
  exact (hπ S (mem_Ico.mpr ⟨hp, Nat.lt_succ_of_le hS⟩)).le

variable (ι) in
/-- The incidence property needed for every set of disagreements of
size at most m. The family of matchings is chosen simultaneously for
all supports and all choices of the exceptional vertices. -/
theorem exists_isolating {d m : ℕ} (hd : 2 ≤ d)
    (hm : 1073741824 * (7 * d * m) ≤ Fintype.card ι) :
    ∃ π : Fin (8 * d) → Equiv.Perm ι, ∀ s bad : Finset ι, #s ≤ m → bad ⊆ s →
      (∀ i ∈ s, i ∉ bad → 8 * d ≤ 2 * Incidences.load s univ (endpoint π) i) →
        #s ≤ 2 * #bad := by
  obtain ⟨π, hπ⟩ := exists_sparse ι hd hm
  refine ⟨π, fun s bad hs hb h ↦ ?_⟩
  have hex : 7 * (#s * #(univ : Finset (Fin (8 * d)))) ≤
      8 * #((s ×ˢ univ).image (endpoint π)) := by
    rw [card_univ, Fintype.card_fin]
    change _ ≤ 8 * #(neighbours π s)
    linarith only [hπ s hs]
  apply Incidences.density _ hex hb
  · simpa only [card_univ, Fintype.card_fin] using h
  rw [card_univ, Fintype.card_fin]
  omega

end

end Reliability.Matchings
