/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Erasure.Pattern.SurvivorOrder
import FTQCLean.ForMathlib.Probability.EfronStein
import Mathlib.InformationTheory.Hamming

/-!
# Common survivors on a set of probability at least one half

A dual budget b bounds the *mean* number of common survivors in an
optimal pairing. Restricting both inputs to any set of mass at least
one half still permits a pair at cost b plus one standard deviation
bound. The proof extends a constant dual test off that set and applies
Efron–Stein to the extension. It uses no explicit pairing.
-/

open Finset EfronStein Function

namespace PatternLoss

variable {Ω ι : Type*} {n : ℕ} [DecidableEq ι] {X : (Fin n → Ω) → Finset ι}
  {c : Fin n → ℝ}

/-- Resampling coordinate i adds at most c i losses. The removed
losses obey the same bound by interchanging the two inputs. -/
def BoundedChanges (X : (Fin n → Ω) → Finset ι) (c : Fin n → ℝ) : Prop :=
  ∀ i x a b, (#(X (update x i a) \ X (update x i b)) : ℝ) ≤ c i

/-- Telescoping a one-coordinate loss bound over an arbitrary set of changes. -/
theorem BoundedChanges.diff_le (hc : BoundedChanges X c) (x y : Fin n → Ω)
    (s : Finset (Fin n)) (h : ∀ i ∉ s, x i = y i) :
    (#(X x \ X y) : ℝ) ≤ ∑ i ∈ s, c i := by
  induction s using Finset.induction_on generalizing x with
  | empty =>
    have : x = y := funext fun i => h i (notMem_empty _)
    simp [this]
  | @insert i s hi ih =>
    let v := update x i (y i)
    have hv : ∀ j ∉ s, v j = y j := by
      intro j hj
      by_cases he : j = i
      · simp [v, he]
      simpa [v, he] using h j (by simp [he, hj])
    have hs : X x \ X y ⊆ (X x \ X v) ∪ (X v \ X y) := by
      intro a ha
      simp only [mem_sdiff, mem_union] at ha ⊢
      tauto
    have hb : (#(X x \ X v) : ℝ) ≤ c i := by
      simpa only [update_eq_self] using hc i x (x i) (y i)
    rw [sum_insert hi]
    refine le_trans ?_ (add_le_add hb (ih v hv))
    exact_mod_cast (card_le_card hs).trans (card_union_le _ _)

variable [Fintype Ω] {r : Ω → ℝ} {s : Finset (Fin n → Ω)}

private theorem half_le (hr : ∀ a, 0 ≤ r a) (h1 : ∑ a, r a = 1)
    (hs : 1 / 2 ≤ ∑ x ∈ s, ∏ i, r (x i)) {f : (Fin n → Ω) → ℝ} {L V : ℝ}
    (hf : ∀ x ∈ s, L ≤ f x) (hV : 0 ≤ V) (hv : Var r f ≤ V ^ 2) :
    L ≤ E r f + V := by
  let a := L - E r f
  rcases le_total L (E r f) with h | h
  · exact h.trans (le_add_of_nonneg_right hV)
  have ha : 0 ≤ a := sub_nonneg.2 h
  let g (x) := (f x - E r f + a) ^ 2
  have he : E r g = Var r f + a ^ 2 := by
    have hg (x) : g x = f x ^ 2 + 2 * (a - E r f) * f x + (a - E r f) ^ 2 := by
      unfold g
      ring
    rw [funext hg, E_add, E_add, E_smul, E_const h1, Var]
    ring
  have hm : 1 / 2 * (2 * a) ^ 2 ≤ E r g := by
    refine (mul_le_mul_of_nonneg_right hs (sq_nonneg _)).trans ?_
    rw [sum_mul]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ s)
      (f := fun x => (∏ i, r (x i)) * g x)
      (fun x _ _ => mul_nonneg (prod_nonneg fun i _ => hr _) (sq_nonneg _)))
    refine sum_le_sum fun x hx => mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun i _ => hr _)
    apply pow_le_pow_left₀ (by positivity)
    unfold a
    linarith only [hf x hx]
  rw [he] at hm
  have : a ≤ V := le_of_sq_le_sq (by linarith only [hm, hv]) hV
  exact sub_le_iff_le_add'.1 this

private theorem change_le {g : Finset ι → ℝ} (ha : Antitone g)
    (hm : Monotone (fun E => g E + 2 * E.card * 1)) (E F : Finset ι) :
    g E - g F ≤ 2 * #(F \ E) := by
  have h := hm (inter_subset_right (s₁ := E) (s₂ := F))
  have hi : (#(F \ E) : ℝ) + #(E ∩ F) = F.card := by
    rw [inter_comm]
    exact_mod_cast card_sdiff_add_card_inter F E
  dsimp only at h
  linarith only [h, hi, ha (inter_subset_left (s₁ := E) (s₂ := F))]

variable [Fintype ι]

/-- **Pair extraction from a mean budget.** Within any event of mass
at least one half there are two outcomes whose total number of common
survivors is at most b + ‖c‖₂. -/
theorem CommonBound.exists_pair {b V : ℝ}
    (hb : CommonBound X (fun x => ∏ i, r (x i)) b)
    (hr : ∀ a, 0 ≤ r a) (h1 : ∑ a, r a = 1) (hc : BoundedChanges X c)
    (hV : 0 ≤ V) (hv : ∑ i, c i ^ 2 ≤ V ^ 2)
    (hs : 1 / 2 ≤ ∑ x ∈ s, ∏ i, r (x i)) :
    ∃ x ∈ s, ∃ y ∈ s, (#(X x ∪ X y)ᶜ : ℝ) ≤ b + V := by
  classical
  have hs' : s.Nonempty := by
    by_contra! he
    norm_num [he] at hs
  let _ := hs'.to_subtype
  let cost (p : s × s) := (#(X p.1 ∪ X p.2)ᶜ : ℝ)
  obtain ⟨p, _, hp⟩ := exists_min_image univ cost univ_nonempty
  have hf (x y : s) : cost p + cost p ≤ 2 * #(X x ∪ X y)ᶜ * (1 : ℝ) := by
    simpa only [two_mul, mul_one] using add_le_add (hp (x, y) (mem_univ _))
      (hp (x, y) (mem_univ _))
  obtain ⟨g, hg, ha, hm, hg'⟩ := envelope (fun x : s => X x) zero_le_one hf
  have hev : E r (fun x => g (X x)) ≤ b := by
    simpa only [E, mul_one] using hb g 1 zero_le_one hg'
  refine ⟨p.1, p.1.property, p.2, p.2.property, le_trans ?_ (add_le_add_left hev V)⟩
  refine half_le hr h1 hs (fun x hx => hg ⟨x, hx⟩) hV ?_
  refine (var_le_bounded_differences hr h1 _ (fun i => 2 * c i) ?_).trans ?_
  · intro i x a b
    exact abs_sub_le_iff.2 ⟨(change_le ha hm _ _).trans
      (mul_le_mul_of_nonneg_left (hc i x b a) (by norm_num)), (change_le ha hm _ _).trans
      (mul_le_mul_of_nonneg_left (hc i x a b) (by norm_num))⟩
  simpa only [show ∀ a : ℝ, (2 * a) ^ 2 / 4 = a ^ 2 from fun _ => by ring] using hv

end PatternLoss
