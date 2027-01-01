/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.Models.DisjointExperiments
import FTQCLean.FT.Noise.TailBounds.SharpCount
import FTQCLean.ForMathlib.Fintype.Enumeration

/-!
# Complementary fault patterns at the sharp count scale

A uniform random split of a fixed set into two nearly equal parts gives
two hypotheses. Both admit the full sharp local-stochastic count budget
of the larger layer. This turns a logical operator into a lower bound
valid for every syndrome decoder, with an amplification factor for
disjoint copies in space or time.
-/

open Finset

namespace IsLocalStochastic.Count

variable {n t j u : ℕ} {p : ℝ}

/-- The sharp count budget dominates the mass of a single pattern. -/
theorem pow_le_sharp (ht : t ≤ n) (hp : 0 ≤ p) (hp' : p ≤ 1) : p ^ t ≤ sharp n t p := by
  let j := order n t p
  have hj : j ≤ t := order_le ht hp hp'
  have hd : 0 < (t.choose j : ℝ) := by exact_mod_cast Nat.choose_pos hj
  apply (pow_le_pow_of_le_one hp hp' hj).trans
  rw [sharp, bound, le_div_iff₀ hd, mul_comm]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_choose j ht)
    (pow_nonneg hp _)

/-- At sufficiently low noise every pattern on the critical layer
can be charged its full single-pattern budget. -/
theorem sharp_eq_choose (ht : t ≤ n) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hl : p * (n - (t : ℝ) + 1) < 1) :
    sharp n t p = n.choose t * p ^ t := by
  have he : order n t p = t := by
    refine (order_le ht hp hp').antisymm ?_
    by_contra! h
    have hu := (order_le_iff ht hp' (j := t - 1)).mp (by omega)
    rw [Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one] at hu
    linarith
  simp [sharp, he, bound]

/-- A uniform smaller layer obeys all the same factorial moment
bounds as the larger layer, for the mass budget of the latter. -/
theorem sharp_mul_layer (ht : t ≤ n) (hu : u ≤ t) (hj : j ≤ u)
    (hp : 0 ≤ p) (hp' : p ≤ 1) :
    sharp n t p * (n - j).choose (u - j) ≤ n.choose u * p ^ j := by
  have hjt := hj.trans hu
  have h0 : (0 : ℝ) < t.choose j := by exact_mod_cast Nat.choose_pos hjt
  have he : (n.choose u : ℝ) * u.choose j =
      n.choose j * ((n-j).choose (u-j) : ℝ) := by exact_mod_cast Nat.choose_mul hj
  have ha := minimum ht hp hp' j hjt
  change sharp n t p ≤ n.choose j * p ^ j / (t.choose j : ℝ) at ha
  rw [le_div_iff₀ h0] at ha
  have h1 : sharp n t p * u.choose j ≤ n.choose j * p ^ j :=
    (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.choose_le_choose j hu)
      (show 0 ≤ sharp n t p from bound_nonneg hp)).trans ha
  have hd : (0 : ℝ) < n.choose j := by exact_mod_cast Nat.choose_pos (hjt.trans ht)
  apply le_of_mul_le_mul_left _ hd
  rw [← mul_assoc, mul_comm _ (sharp n t p), mul_assoc, ← he]
  linarith only [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (n.choose u))]

variable {I Ω J Y : Type*} [Fintype I] [DecidableEq I] [Fintype Ω]
  [Fintype J] [Fintype Y] [DecidableEq Y]

/-- Count requests covered by an injective enumeration of a layer. -/
theorem sharp_cover (ht : t ≤ Fintype.card I) (hu : u ≤ t)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (A : Ω → Finset I) (hi : Function.Injective A)
    (hw : ∀ z, (A z).card = u) (hc : Fintype.card Ω = (Fintype.card I).choose u)
    (R : Finset I) :
    sharp (Fintype.card I) t p * ((univ.filter fun z => R ⊆ A z).card : ℝ) ≤
      Fintype.card Ω * p ^ R.card := by
  rw [hc]
  by_cases hj : R.card ≤ u
  · have hf : (univ.filter fun z => R ⊆ A z).card ≤
        ((univ.powersetCard u).filter fun S => R ⊆ S).card := by
      refine card_le_card_of_injOn A (fun z hz => ?_) hi.injOn
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hw z⟩,(mem_filter.mp hz).2⟩
    rw [card_filter_powersetCard_subset _ _ _ (subset_univ _) hj, card_univ] at hf
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hf) (bound_nonneg hp)).trans
      (sharp_mul_layer ht hu hj hp hp')
  have hf : (univ.filter fun z => R ⊆ A z) = ∅ :=
    filter_eq_empty_iff.mpr fun z _ h => hj ((card_le_card h).trans_eq (hw z))
  rw [hf, card_empty, Nat.cast_zero, mul_zero]
  positivity

/-- **Balanced ambiguity.** A single law works for every event hitting
at least one member of every complementary pair. It suffices to check
the pairs of sizes `t` and `n-t` on one copy at a time. -/
theorem exists_pair_law [Nonempty J] (hp : 0 ≤ p) (hp' : p ≤ 1)
    (place : J × I → Y) (hi : Function.Injective place)
    (ht : t ≤ Fintype.card I) (hu : Fintype.card I - t ≤ t) :
    ∃ w, IsLocalStochastic w (fun _ : Y => p) ∧ ∀ (P : Finset Y → Prop) [DecidablePred P],
      (∀ (j : J) (U : Finset I), U.card = t →
        P (U.image fun i => place (j,i)) ∨ P (Uᶜ.image fun i => place (j,i))) →
      min 1 (Fintype.card J * sharp (Fintype.card I) t p) / 2 ≤ ∑ S with P S, w S := by
  classical
  let Ω := ↥((univ : Finset I).powersetCard t)
  let A (b : Bool) (z : Ω) := bif b then z.valᶜ else z.val
  have hc : Fintype.card Ω = (Fintype.card I).choose t := by
    simp [Ω]
  have hw (z : Ω) : z.val.card = t := (mem_powersetCard.mp z.property).2
  have hΩ : 0 < Fintype.card (J × Ω) := by
    rw [Fintype.card_prod, hc]
    exact Nat.mul_pos Fintype.card_pos (Nat.choose_pos ht)
  have hcount (b : Bool) (_j : J) (R : Finset I) :
      sharp (Fintype.card I) t p * ((univ.filter fun z => R ⊆ A b z).card : ℝ) ≤
        Fintype.card Ω * ∏ _i ∈ R, p := by
    rw [prod_const]
    cases b
    · exact sharp_cover ht le_rfl hp hp' _ Subtype.val_injective hw hc R
    · exact sharp_cover ht hu hp hp' _ (compl_injective.comp Subtype.val_injective)
        (fun z => by simp [card_compl, hw]) (hc.trans (Nat.choose_symm ht).symm) R
  obtain ⟨w, hw', h⟩ := DisjointExperiments.exists_law (p := fun _ => p)
    (fun _ => hp) place hi A hΩ (bound_nonneg hp) hcount
  exact ⟨w,hw',fun P _ hit => h P (fun z => hit z.1 z.2.val (hw z.2))⟩

theorem slice_local {w : Finset Y → ℝ} (hw : IsLocalStochastic w (fun _ => p))
    (f : I → Y) (hf : Function.Injective f) :
    IsLocalStochastic (fiberWeight (Fintype.preimage f) w) (fun _ => p) where
  nonneg _ := sum_nonneg fun _ _ => hw.nonneg _
  sum_eq_one := by rw [sum_fiberWeight, hw.sum_eq_one]
  sum_superset_le T := by
    have he (S : Finset Y) : T ⊆ Fintype.preimage f S ↔ T.image f ⊆ S := by
      simp [Fintype.preimage, subset_iff]
    rw [sum_fiberWeight_filter, prod_const]
    simp only [he]
    simpa [card_image_of_injective _ hf] using hw.sum_superset_le (T.image f)

omit [DecidableEq I] in
/-- A matching count upper bound, with the same factorial moment
optimization. The copies need not be disjoint for the upper bound. -/
theorem sum_slices_le {w : Finset Y → ℝ} (hw : IsLocalStochastic w (fun _ => p))
    (hp : 0 ≤ p) (hp' : p ≤ 1) (ht : t ≤ Fintype.card I)
    (f : J → I → Y) (hf : ∀ j, Function.Injective (f j))
    (P : Finset Y → Prop) [DecidablePred P] (hP : ∀ S, P S → ∃ j,
        t ≤ (Fintype.preimage (f j) S).card) :
    ∑ S with P S, w S ≤ Fintype.card J * sharp (Fintype.card I) t p := by
  classical
  let bad (j : J) := univ.filter fun S => t ≤ (Fintype.preimage (f j) S).card
  have hsub : univ.filter P ⊆ univ.biUnion bad := by
    intro S hS
    obtain ⟨j,hj⟩ := hP S (mem_filter.mp hS).2
    exact mem_biUnion.mpr ⟨j,mem_univ _, mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  refine (sum_le_sum_of_subset_of_nonneg hsub fun S _ _ => hw.nonneg S).trans ?_
  refine (sum_biUnion_le_sum_of_nonneg univ bad w hw.nonneg).trans ?_
  rw [← nsmul_eq_mul, ← card_univ, ← sum_const]
  refine sum_le_sum fun j _ => ?_
  have h := tail_le (slice_local hw _ (hf j)) (order_le ht hp hp')
  rw [sum_fiberWeight_filter] at h
  exact h

end IsLocalStochastic.Count
