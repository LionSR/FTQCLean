/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.SharpAlternatives

/-!
# Disjoint copies of a uniform weight layer

A single local-stochastic law tests a whole layer on one unknown copy.
It uses the full sharp tail up to saturation, regardless of what
fraction of this layer a decoder can handle. A simple lower bound
retains the factor `n/t` in the exponential base.
-/

open Finset

namespace IsLocalStochastic.Count

open DisjointExperiments

variable {I Y J : Type*} [Fintype I] [Fintype Y] [DecidableEq Y]
  [Fintype J] {n t : ℕ} {p a : ℝ}

/-- A prescribed lower bound for the base, insensitive to all
rounding in the optimal moment order. -/
theorem pow_le_of_mean (ht : t ≤ n) (hp : 0 ≤ p) (hp' : p ≤ 1) (ha : 0 ≤ a)
    (ha' : a ≤ 1) (hm : t * a ≤ n * p) : a ^ t ≤ sharp n t p := by
  rcases le_total a p with h|h
  · exact (pow_le_pow_left₀ ha h t).trans (pow_le_sharp ht hp hp')
  have hj := order_le ht hp hp'
  refine (pow_le_pow_of_le_one ha ha' hj).trans ?_
  unfold sharp
  generalize order n t p = j at *
  induction j with
  | zero => simp [bound]
  | succ j ih =>
    have hj' : (j : ℝ) < t := by exact_mod_cast (show j < t from hj)
    apply le_of_mul_le_mul_right _ (sub_pos.mpr hj')
    rw [step ht hj,pow_succ,mul_assoc]
    have hh := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) j)
    refine mul_le_mul (ih (by omega)) ?_ (mul_nonneg ha (sub_pos.mpr hj').le)
      (bound_nonneg hp)
    linarith

/-- A layer on one of many disjoint copies. The lower bound holds
for every event whose complement contains at most half a layer per copy. -/
theorem exists_layer_law [Nonempty J] (hp : 0 ≤ p) (hp' : p ≤ 1)
    (place : J × I → Y) (hi : Function.Injective place) (ht : t ≤ Fintype.card I) :
    let T := (univ : Finset I).powersetCard t
    ∃ w, IsLocalStochastic w (fun _ : Y => p) ∧ ∀ (P : Finset Y → Prop) [DecidablePred P],
      (∀ j, 2 * (univ.filter fun z : T => ¬ P (z.val.image fun i => place (j,i))).card ≤
        (Fintype.card I).choose t) →
      min 1 (Fintype.card J * sharp (Fintype.card I) t p) / 2 ≤ ∑ S with P S, w S := by
  classical
  intro T
  let Ω := ↥T
  let A (z : Ω) := z.val
  have hc : Fintype.card Ω = (Fintype.card I).choose t := by simp [Ω,T]
  have hh : 0 < Fintype.card (J × Ω) := by
    rw [Fintype.card_prod,hc]
    exact Nat.mul_pos Fintype.card_pos (Nat.choose_pos ht)
  let r := sharp (Fintype.card I) t p
  let α := min 1 (Fintype.card J * r)
  have hr : 0 ≤ r := bound_nonneg hp
  have ha : 0 ≤ α := le_min zero_le_one (by positivity)
  have ha' : α ≤ 1 := min_le_left _ _
  refine ⟨_,law_local (fun _ => hp) place hi A hh ha ha' (min_le_right _ _) ?_,?_⟩
  · intro j R
    rw [prod_const]
    exact sharp_cover ht le_rfl hp hp' A Subtype.val_injective
      (fun z => (mem_powersetCard.mp z.property).2) hc R
  intro P _ hP
  let F (z : J × Ω) := P (placed place A z)
  have c (j : J) : Fintype.card Ω ≤ 2 * (univ.filter fun z => F (j,z)).card := by
    have he := card_filter_add_card_filter_not (s := univ) (fun z => F (j,z))
    rw [card_univ] at he
    have hu : 2 * (univ.filter fun z => ¬ F (j,z)).card ≤ Fintype.card Ω := hc.ge.trans'
      (hP j)
    omega
  have htot : Fintype.card (J × Ω) ≤ 2 * (univ.filter F).card := by
    rw [Fintype.card_prod,card_filter,Fintype.sum_prod_type,mul_sum]
    simpa only [sum_const,card_univ,smul_eq_mul,card_filter] using sum_le_sum
      (fun j (_ : j ∈ univ) => c j)
  have hh' : (Fintype.card (J × Ω) : ℝ) ≤ 2 * (univ.filter F).card := by exact_mod_cast htot
  have hl := mul_le_mul_of_nonneg_right hh'
    (by positivity : 0 ≤ α / Fintype.card (J × Ω))
  rw [mul_div_cancel₀ _ (by positivity),mul_assoc] at hl
  rw [law_event]
  refine (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr ?_
  change α ≤ ((if P ∅ then 1 - α else 0) + (univ.filter F).card * (α / _)) * 2
  split_ifs <;> linarith

end IsLocalStochastic.Count
