/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Symplectic.SyndromeFlags

/-!
# Low-weight tests for the joint kernel of parity and flags

Testing three extra sites at a time forces the response on each
slot to be additive. Subtract the corresponding linear combination
of flags. It then suffices to test two data sites, with at most one
extra site per slot to cancel their flag syndrome.
-/

open Finset

namespace Symp

variable {ι μ κ : Type*} [Fintype ι]

namespace Repetition

variable [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
    {L : μ × κ → Symp ι F2} {v : Symp (Site ι (Index μ κ)) F2} {r : ℕ}

private def Tests (L : μ × κ → Symp ι F2) (r : ℕ)
    (v : Symp (Site ι (Index μ κ)) F2) : Prop :=
  ∀ u, parity u = 0 → (∀ j, form u (flag L j) = 0) → weight u ≤ r → form u v = 0

variable [DecidableEq ι]

private theorem aux_add (hr : 3 ≤ r) (h : Tests L r v) (m : μ) (a b : κ → F2) :
    form (aux (m, a + b)) v = form (aux (m, a)) v + form (aux (m, b)) v := by
  let x := fun s : κ → F2 => aux (ι := ι) (m, s)
  have hw (s) : weight (x s) ≤ 1 := weight_aux _
  have hz : form (x (a + b) - (x a + x b)) v = 0 := by
    apply h
    · simp [x]
    · intro j
      rw [map_sub, LinearMap.sub_apply, map_add, LinearMap.add_apply]
      by_cases hj : m = j.1 <;> simp [x, bit, hj]
    · rw [sub_eq_add_neg]
      apply (weight_add_le _ _).trans
      rw [weight_neg]
      exact (Nat.add_le_add (hw _) ((weight_add_le _ _).trans
        (Nat.add_le_add (hw _) (hw _)))).trans hr
  rwa [map_sub, LinearMap.sub_apply, sub_eq_zero, map_add, LinearMap.add_apply] at hz

private theorem aux_zero (hr : 3 ≤ r) (h : Tests L r v)
    (hz : ∀ j : μ × κ, form (aux (j.1, Pi.single j.2 1)) v = 0)
    (m : μ) (s : κ → F2) : form (aux (m, s)) v = 0 := by
  let b := AddMonoidHom.mk' (fun a => form (aux (m, a)) v) (aux_add hr h m)
  change b s = 0
  rw [← univ_sum_single s, map_sum]
  apply sum_eq_zero
  intro i _
  rcases F2.eq_zero_or_eq_one (s i) with he | he
  · simp [he]
  · rw [he]
    exact hz (m, i)

private theorem exists_lift_of_aux_zero (hr : 3 ≤ r) (hm : Fintype.card μ + 2 ≤ r)
    (h : Tests L r v) (hz : ∀ j : μ × κ, form (aux (j.1, Pi.single j.2 1)) v = 0) :
    ∃ w, lift (Index μ κ) w = v := by
  apply exists_lift_of_kernel
  intro u hu hw
  let p : μ → Symp (Site ι (Index μ κ)) F2 :=
    fun m => aux (m, fun i => form u (flag L (m, i)))
  have ha : form (u - ∑ m, p m) v = 0 := by
    apply h
    · simp [hu, p]
    · intro j
      rw [map_sub, LinearMap.sub_apply, LinearMap.map_sum₂]
      simp [p, bit]
    · rw [sub_eq_add_neg]
      apply (weight_add_le _ _).trans
      rw [weight_neg, add_comm]
      have he : ∑ m, weight (p m) ≤ Fintype.card μ := by
        simpa using sum_le_card_nsmul univ (fun m => weight (p m)) 1
          (fun m _ => weight_aux (ι := ι) (m, fun i => form u (flag L (m, i))))
      exact (Nat.add_le_add ((weight_sum_le _ p).trans he) hw).trans hm
  rw [map_sub, LinearMap.sub_apply, LinearMap.map_sum₂, sub_eq_zero] at ha
  exact ha.trans (sum_eq_zero fun m _ => aux_zero hr h hz m _)

omit [DecidableEq ι] in
/-- The joint kernel is detected at weight at most the number of
slots plus two, provided the tests include weight three. -/
theorem exists_lift_add_flags (hr : 3 ≤ r) (hm : Fintype.card μ + 2 ≤ r)
    (h : ∀ u, parity u = 0 → (∀ j, form u (flag L j) = 0) → weight u ≤ r → form u v = 0) :
    ∃ w, ∃ g ∈ Submodule.span F2 (Set.range (flag L)), lift (Index μ κ) w + g = v := by
  classical
  let c := fun j : μ × κ => form (aux (j.1, Pi.single j.2 1)) v
  let g := ∑ j, c j • flag L j
  have hg : g ∈ Submodule.span F2 (Set.range (flag L)) :=
    Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
      (Submodule.subset_span (Set.mem_range_self _))
  have ht : Tests L r (v - g) := by
    intro u hu hf hw
    rw [map_sub, h u hu hf hw]
    simp [g, hf]
  have hz (j : μ × κ) : form (aux (j.1, Pi.single j.2 1)) (v - g) = 0 := by
    rw [map_sub, sub_eq_zero]
    simp [g, Fintype.sum_prod_type, bit, Pi.single_apply, c]
  obtain ⟨w, hw⟩ := exists_lift_of_aux_zero hr hm ht hz
  exact ⟨w, g, hg, by rw [hw, sub_add_cancel]⟩

end Repetition

end Symp
