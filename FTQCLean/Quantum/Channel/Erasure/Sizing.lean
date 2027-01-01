/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Channel.Erasure.Margin
import FTQCLean.Quantum.Channel.Erasure.FiniteConverse
import FTQCLean.FT.Noise.Reports.Sizing
import FTQCLean.FT.Noise.Models.FaultWeightMarginal

/-!
# Integer sizing tests for quantum erasure correction

For erasure probability `u/v` and tolerance `2⁻ˡ`, both the sufficient
and the necessary tests use truncated sums of binomial coefficients.
The sufficient test retains the actual error estimate at every small
weight. The necessary test on `m` sites excludes *all* lengths between
`m` and `k+2t-1` at once. No rounding of probabilities enters either test.
-/

open Finset SparseReports

namespace Capacity.ErasureSizing

variable {n m k u v t l : ℕ} {p : ℝ}

/-- Numerator for the first `t` layers with integer weights `a,b`. -/
def layers (n a b : ℕ) : ℕ → ℕ
  | 0 => 0
  | t+1 => layers n a b t + Nat.chooseFast n t * a ^ t * b ^ (n-t)

theorem layers_eq (n a b t : ℕ) :
    layers n a b t = ∑ j ∈ range t, n.choose j * a ^ j * b ^ (n-j) := by
  induction t with
  | zero => simp [layers]
  | succ t ih => rw [layers,ih,Nat.chooseFast_eq,sum_range_succ]

/-- The small-weight sum, including the multiplicity `a^j`. -/
theorem layers_sum (hu : u ≤ v) (hv : 0 < v) (n a t : ℕ) :
    ∑ S : Finset (Fin n) with ¬ t < S.card, (a : ℝ) ^ S.card *
      erasureWeight ((u : ℝ) / v) S =
      layers n (a*u) (v-u) (t+1) / (v : ℝ) ^ n := by
  have hv' : 0 < (v : ℝ) := by positivity
  have hmap : ∀ S ∈ univ.filter (fun S : Finset (Fin n) => ¬ t < S.card),
      S.card ∈ range (t+1) := by simp
  rw [← sum_fiberwise_of_maps_to hmap,layers_eq,Nat.cast_sum,sum_div]
  refine sum_congr rfl fun j hj => ?_
  have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
  have hset : {S ∈ univ.filter (fun S : Finset (Fin n) => ¬ t < S.card) | S.card = j} =
      powersetCard j univ := by
    ext S
    simp only [mem_filter,mem_univ,true_and,mem_powersetCard,subset_univ,not_lt]
    exact and_iff_right_of_imp fun h => h.symm ▸ hj'
  rw [hset]
  by_cases hjn : j ≤ n
  · have h : ∀ S ∈ powersetCard j (univ : Finset (Fin n)),
        (a : ℝ) ^ S.card * erasureWeight ((u : ℝ) / v) S =
        (a : ℝ) ^ j * ((u / (v : ℝ)) ^ j * (1-u/v) ^ (n-j)) := by
      intro S hS
      rw [erasureWeight_eq,Fintype.card_fin,(mem_powersetCard.mp hS).2]
    rw [sum_congr rfl h,sum_const,nsmul_eq_mul,card_powersetCard,card_univ,Fintype.card_fin,
      show 1 - (u : ℝ) / v = (v-u : ℝ) / v by field_simp,
      div_pow,div_pow,div_mul_div_comm,← pow_add,Nat.add_sub_of_le hjn]
    simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_sub hu,mul_pow]
    ring
  · have he : powersetCard j (univ : Finset (Fin n)) = ∅ := by
      rw [← card_eq_zero,card_powersetCard,card_univ,Fintype.card_fin]
      exact Nat.choose_eq_zero_of_lt (not_le.mp hjn)
    simp [he,Nat.choose_eq_zero_of_lt (not_le.mp hjn)]

theorem cdf (hu : u ≤ v) (hv : 0 < v) (n t : ℕ) :
    ∑ S : Finset (Fin n) with t < S.card, erasureWeight ((u : ℝ) / v) S =
      1 - layers n u (v-u) (t+1) / (v : ℝ) ^ n := by
  have h := layers_sum hu hv n 1 t
  simp only [Nat.cast_one,one_pow,one_mul] at h
  have he := sum_filter_add_sum_filter_not univ (fun S : Finset (Fin n) => t < S.card)
    (erasureWeight ((u : ℝ) / v))
  rw [h,sum_erasureWeight] at he
  exact eq_sub_of_add_eq he

/-- Sufficient condition for `n` physical qubits, `k` logical qubits
and infidelity at most `2⁻ˡ` at erasure probability `u/v`. -/
def Fits (u v n k l t : ℕ) : Prop :=
  2 ^ l * 2 ^ n * v ^ n + 2 ^ l * 2 ^ k * layers n (4*u) (v-u) (t+1) ≤
    2 ^ l * 2 ^ n * layers n u (v-u) (t+1) + 2 ^ n * v ^ n

instance : Decidable (Fits u v n k l t) := by unfold Fits; infer_instance

theorem Fits.exists_code (h : Fits u v n k l t) (hu : u ≤ v) (hv : 0 < v) (hk : k ≤ n) :
    ∃ C : CapacityCode (erasureChannel F2 ((u : ℝ) / v)) n (2 ^ k),
      1 - C.fidelity ≤ 1 / 2 ^ l := by
  have hp : (u : ℝ) / v ≤ 1 := (div_le_one (by positivity)).2 (by exact_mod_cast hu)
  obtain ⟨C,hC⟩ := exists_capacityCode_erasureChannel_weighted (by positivity) hp hk t
  have hw :
      ∑ T ∈ univ.filter (fun T : Finset (Fin n) => ¬ t < T.card),
        (4 ^ T.card * 2 ^ k / 2 ^ n) * erasureWeight ((u : ℝ) / v) T =
        2 ^ k / 2 ^ n * (layers n (4*u) (v-u) (t+1) / (v : ℝ) ^ n) := by
    rw [← layers_sum hu hv,mul_sum]
    refine sum_congr rfl fun T _ => ?_
    rw [Nat.cast_ofNat]
    ring
  rw [cdf hu hv,hw] at hC
  refine ⟨C,le_trans (sub_le_sub_left hC 1) ?_⟩
  have h' : (2 : ℝ) ^ l * 2 ^ n * v ^ n + 2 ^ l * 2 ^ k * layers n (4*u) (v-u) (t+1) ≤
      2 ^ l * 2 ^ n * layers n u (v-u) (t+1) + 2 ^ n * v ^ n := by
    unfold Fits at h
    exact_mod_cast h
  field_simp
  linarith only [h']

/-- Discarding sites can only decrease the probability of exceeding a cutoff. -/
theorem tail_mono (hp : 0 ≤ p) (hp' : p ≤ 1) (hm : m ≤ n) (t : ℕ) :
    ∑ S : Finset (Fin m) with t < S.card, erasureWeight p S ≤
      ∑ S : Finset (Fin n) with t < S.card, erasureWeight p S := by
  let f := Fin.castLEEmb hm
  let g (S : Finset (Fin m)) : ℝ := if t < S.card then 1 else 0
  have hf := sum_faultWeight_comp f (fun _ => p) g
  change _ = ∑ S : Finset (Fin m), faultWeight (fun _ => p) S * g S at hf
  have e : ∑ S : Finset (Fin m), faultWeight (fun _ => p) S * g S =
      ∑ S : Finset (Fin m) with t < S.card, erasureWeight p S := by
    simp [g,mul_ite,← erasureWeight_eq_faultWeight, sum_filter]
  rw [← e,← hf,sum_filter,erasureWeight_eq_faultWeight]
  apply sum_le_sum
  intro S _
  have hn := faultWeight_nonneg (p := fun _ => p) (fun _ => hp) (fun _ => hp') S
  have hc : (univ.filter fun i => f i ∈ S).card ≤ S.card :=
    card_le_card_of_injOn f (fun _ hi => (mem_filter.mp hi).2) f.injective.injOn
  unfold g
  split_ifs <;> first | omega | simp [hn]

/-- Integer test for excluding a range of block lengths. -/
def Excludes (u v m l t : ℕ) : Prop :=
  2 ^ l * layers m u (v-u) (t+1) + 4 * v ^ m < 2 ^ l * v ^ m

instance : Decidable (Excludes u v m l t) := by unfold Excludes; infer_instance

/-- All lengths from `m` through `k + 2t + 1` are ruled out at once. -/
theorem Excludes.lower (h : Excludes u v m l t) (hu : u ≤ v) (hv : 0 < v) (hk : 1 ≤ k)
    (C : CapacityCode (erasureChannel F2 ((u : ℝ) / v)) n (2 ^ k))
    (hC : 1 - C.fidelity ≤ 1 / 2 ^ l) (hm : m ≤ n) : k + 2 * (t+1) ≤ n := by
  have hp : (u : ℝ) / v ≤ 1 := (div_le_one (by positivity)).2 (by exact_mod_cast hu)
  by_contra! hn
  have he : ∑ S : Finset (Fin m) with t < S.card, erasureWeight ((u : ℝ) / v) S ≤
      4 * (1 / 2 ^ l) := by
    refine (tail_mono (by positivity) hp hm t).trans ?_
    refine le_trans ?_ ((C.erasure_tail_le (by positivity) hp hk).trans
      (mul_le_mul_of_nonneg_left hC (by norm_num)))
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun S _ _ =>
      erasureWeight_nonneg (by positivity) hp S)
    exact fun S hS => mem_filter.mpr ⟨mem_univ _,by have := (mem_filter.mp hS).2; omega⟩
  rw [cdf hu hv] at he
  have h' : (2 : ℝ) ^ l * layers m u (v-u) (t+1) + 4 * v ^ m < 2 ^ l * v ^ m := by
    unfold Excludes at h
    exact_mod_cast h
  field_simp at he
  linarith only [h',he]

/-- Below half infidelity there must be at least as many physical as logical qubits. -/
theorem logical_le (hp : 0 ≤ p) (hp' : p ≤ 1) (C : CapacityCode (erasureChannel F2 p) n (2 ^ k))
    (hC : 1 - C.fidelity < 1 / 2) : k ≤ n := by
  by_contra! hn
  have hh := C.fidelity_le_input (isTP_erasureChannel F2 hp hp')
  rw [show Fintype.card F2 = 2 from ZMod.card _, Nat.cast_ofNat,Nat.cast_pow,Nat.cast_ofNat] at hh
  have : (2 : ℝ) ^ n / 2 ^ k ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,← pow_succ]
    exact pow_le_pow_right₀ (by norm_num) hn
  linarith

end Capacity.ErasureSizing
