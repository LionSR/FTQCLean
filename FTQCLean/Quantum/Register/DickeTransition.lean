/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Register.Dicke
import Mathlib.Algebra.Polynomial.Roots

/-!
# Exact degree of a local Dicke transition

A rank-one matrix unit on a set of sites, tensored with the identity
outside, can attain the maximal degree at every permitted shell offset.
The top input shells have too few zeros to contribute. This supplies
all the roots needed to certify the degree.
-/

open Finset Matrix Polynomial

namespace Dicke

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def unitOn (S : Finset ι) (b : ι → F2) : Matrix (ι → F2) (ι → F2) ℂ :=
  Matrix.of fun x y =>
    if (∀ i ∈ S, x i = 0) ∧ (∀ i ∈ S, y i = b i) ∧ ∀ i ∉ S, x i = y i then 1 else 0

private theorem unitOn_supported (S : Finset ι) (b : ι → F2) :
    (unitOn S b).IsSupportedOn S := by
  constructor
  · rintro x y ⟨i, hi, hne⟩
    exact ite_eq_right (fun h => hne (h.2.2 i hi))
  · intro x y z w hx hy hxy hzw
    have he (u v f : ι → F2) (h : ∀ i ∈ S, u i = v i) :
        (∀ i ∈ S, u i = f i) ↔ (∀ i ∈ S, v i = f i) :=
      ⟨fun hu i hi => (h i hi).symm.trans (hu i hi),
        fun hv i hi => (h i hi).trans (hv i hi)⟩
    simp only [unitOn, Matrix.of_apply, iff_of_true hxy hzw,
      he x z (fun _ => 0) hx, he y w b hy]

private theorem eval_zero {g : ℕ} {p : ℂ[X]} {S : Finset ι} {b : ι → F2}
    (ep : Transition g (unitOn S b) p) (hb : b ∈ shell ι g) (hout : ∀ i ∉ S, b i = 0) :
    p.eval 0 = 1 := by
  have hs : shell ι 0 = {0} := by ext; simp
  have hu (y : ι → F2) : unitOn S b 0 y = if y = b then 1 else 0 := by
    by_cases h : y = b
    · subst y
      rw [ite_eq_left rfl]
      exact ite_eq_left ⟨fun _ _ => rfl, fun _ _ => rfl, fun i hi => (hout i hi).symm⟩
    · rw [ite_eq_right h]
      refine ite_eq_right fun he => h (funext fun i => ?_)
      by_cases hi : i ∈ S
      · exact he.2.1 i hi
      · rw [hout i hi]
        exact (he.2.2 i hi).symm
  have h := ep 0
  rw [hs, sum_singleton, Nat.zero_add, sum_congr rfl (fun y _ => hu y)] at h
  simpa [hb] using h.symm

private theorem eval_top_zero {g : ℕ} {p : ℂ[X]} {S : Finset ι} {b : ι → F2}
    (ep : Transition g (unitOn S b) p) {k : ℕ}
    (hk : Fintype.card ι - S.card < k) (hk' : k ≤ Fintype.card ι) :
    p.eval (k : ℂ) = 0 := by
  have h : ((shell ι k).card : ℂ) ≠ 0 := by
    rw [card_shell]
    exact Nat.cast_ne_zero.mpr (Nat.choose_pos hk').ne'
  apply (mul_eq_zero.mp (show ((shell ι k).card : ℂ) * p.eval (k : ℂ) = 0 from
    (ep k).symm.trans ?_)).resolve_left h
  refine sum_eq_zero fun x hx => sum_eq_zero fun y _ => ?_
  refine ite_eq_right fun he => ?_
  have hl : hammingNorm x ≤ Sᶜ.card := by
    refine card_le_card fun i hi => mem_compl.mpr fun hi' => ?_
    exact (mem_filter.mp hi).2 (he.1 i hi')
  rw [mem_shell.mp hx, card_compl] at hl
  exact hk.not_ge hl

/-- Every offset up to the support size occurs with full degree.
In particular the top coefficient is nonzero for some supported error. -/
theorem exists_transition_full_degree (S : Finset ι) {g : ℕ} (hg : g ≤ S.card) :
    ∃ (E : Matrix (ι → F2) (ι → F2) ℂ) (p : ℂ[X]),
      E.IsSupportedOn S ∧ Transition g E p ∧ p.natDegree = S.card ∧ p.coeff S.card ≠ 0 := by
  obtain ⟨T, ht, hT⟩ := exists_subset_card_eq hg
  let b : ι → F2 := fun i => if i ∈ T then 1 else 0
  have hb : b ∈ shell ι g := by
    have he : univ.filter (fun i => b i ≠ 0) = T := by ext; simp [b]
    rw [mem_shell, hammingNorm, he, hT]
  have hout (i : ι) (hi : i ∉ S) : b i = 0 := ite_eq_right (mt (@ht i) hi)
  have hs := unitOn_supported S b
  obtain ⟨p, hp, ep⟩ := exists_transition_polynomial g hs
  have hne : p ≠ 0 := by
    have := eval_zero ep hb hout
    rintro rfl
    simp at this
  let f (i : Fin S.card) := ((Fintype.card ι - i.val : ℕ) : ℂ)
  have hcard := card_le_univ S
  have hf : Function.Injective f := by
    intro i j h
    have he : Fintype.card ι - i.val = Fintype.card ι - j.val := Nat.cast_injective h
    exact Fin.ext (by omega)
  have he : p.natDegree = S.card := by
    by_contra h
    exact hne (eq_zero_of_natDegree_lt_card_of_eval_eq_zero p hf
      (fun i => eval_top_zero ep (k := Fintype.card ι - i.val) (by omega) (by omega))
      (by rw [Fintype.card_fin]; omega))
  refine ⟨_, _, hs, ep, he, ?_⟩
  rw [← he]
  exact leadingCoeff_ne_zero.mpr hne

end Dicke
