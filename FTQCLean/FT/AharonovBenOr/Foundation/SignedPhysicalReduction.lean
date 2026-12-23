/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Foundation.PhysicalClock
import FTQCLean.FT.Location.RecordChronology
import FTQCLean.ForMathlib.Probability.BooleanMoebius

/-!
# Signed inclusive bounds on a shared physical clock

Aharonov–Ben-Or, SIAM §8. The fields below are finite group-valued
weights, never probabilities. To push an event through a shared address
map one needs an *equality* of physical events. To push through a
rectangle flag one needs inclusion–exclusion on its restricted clock.
The estimate deliberately sacrifices the numerical constant.
-/

open Finset

namespace FTQCLean.AharonovBenOr.SignedClock

open RecordChronology PhysicalClock

variable {A B V : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [AddCommGroup V]

/-- Every inclusive sum has a bound relative to the same input gauge.
Individual exclusive weights need not be small or positive. -/
def Bounded (g : Gauge V) (W : Finset A → V) (b q : ℝ) : Prop :=
  ∀ S : Finset A, g.size (∑ F with S ⊆ F, W F) ≤ q ^ S.card * b

def push (mark : Finset A → Finset B) (W : Finset A → V) (S : Finset B) : V :=
  ∑ F with mark F = S, W F

omit [DecidableEq A] in
theorem push_sum (mark : Finset A → Finset B) (W : Finset A → V)
    (P : Finset B → Prop) [DecidablePred P] :
    (∑ S with P S, push mark W S) = ∑ F with P (mark F), W F := by
  unfold push
  rw [sum_fiberwise_eq_sum_filter]
  congr 1
  ext F
  simp

variable {g : Gauge V} {W : Finset A → V} {b q : ℝ}

/-- If a request includes no padding, the event is exactly that all
requested *physical* occurrences were marked. The stochastic subset
bound alone would be unsound for signed weights. -/
theorem Bounded.pull (wire : B → Option A) {μ : ℕ} (hm : ReuseLE wire μ)
    (hb : 0 ≤ b) (hq : 0 ≤ q) (hq1 : q ≤ 1) (h : Bounded g W b (q ^ μ)) :
    Bounded g (push (PhysicalClock.pull wire) W) b q := by
  intro S
  rw [push_sum]
  by_cases hs : ∃ F, S ⊆ PhysicalClock.pull wire F
  · obtain ⟨G, hG⟩ := hs
    have he (F : Finset A) : S ⊆ PhysicalClock.pull wire F ↔ requests wire S ⊆ F := by
      refine ⟨requests_subset wire, fun hr i hi => ?_⟩
      obtain ⟨a, _, hw⟩ := (mem_pull _ _ _).mp (hG hi)
      exact (mem_pull _ _ _).mpr ⟨a, hr ((mem_requests _ _ _).mpr ⟨i, hi, hw⟩), hw⟩
    simp_rw [he]
    apply (h _).trans
    rw [← pow_mul]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one hq hq1 (card_le_requests wire hm hG)) hb
  · have he (F : Finset A) : ¬ S ⊆ PhysicalClock.pull wire F := fun hf => hs ⟨F, hf⟩
    simpa [he] using mul_nonneg (pow_nonneg hq S.card) hb

/-- Boolean Möbius inversion, valid for a trace gauge even when it is
not the default norm of the matrix type. -/
theorem Bounded.exact_trace (h : Bounded g W b q) (C X : Finset A) :
    g.size (∑ F with F ∩ C = X, W F) ≤ ∑ Y ∈ Icc X C, q ^ Y.card * b := by
  rw [sum_inter_eq_eq_sum_Icc]
  refine (g.sum_le _ _).trans (sum_le_sum fun Y _ => ?_)
  refine (g.zsmul_le _ _).trans ?_
  simpa using h Y

/-- A local event depending only on the intersection with C and
requiring at least t occurrences. The factor 4^|C| counts possible
exact intersections and their inclusion–exclusion supersets. -/
theorem Bounded.restricted (h : Bounded g W b q) (hb : 0 ≤ b) (hq : 0 ≤ q)
    (hq1 : q ≤ 1) (C : Finset A) (t : ℕ) (P : Finset A → Prop) [DecidablePred P]
    (hP : ∀ F, P F ↔ P (F ∩ C)) (ht : ∀ F, P F → t ≤ F.card) :
    g.size (∑ F with P F, W F) ≤ 4 ^ C.card * q ^ t * b := by
  have he : (∑ X ∈ C.powerset with P X, ∑ F with F ∩ C = X, W F) =
      ∑ F with P F, W F := by
    rw [sum_fiberwise_eq_sum_filter]
    congr 1
    ext F
    simp [← hP F]
  have hc : ((C.powerset.filter P).card : ℝ) ≤ (2 : ℝ) ^ C.card := by
    exact_mod_cast (card_filter_le C.powerset P).trans (card_powerset C).le
  rw [← he]
  refine (g.sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _X ∈ C.powerset with P _X, 2 ^ C.card * (q ^ t * b) := by
      apply sum_le_sum
      intro X hx
      apply (h.exact_trace C X).trans
      have hY : ((Icc X C).card : ℝ) ≤ (2 : ℝ) ^ C.card := by
        have hsub : Icc X C ⊆ C.powerset := fun Y hy => mem_powerset.mpr (mem_Icc.mp hy).2
        exact_mod_cast (card_le_card hsub).trans (card_powerset C).le
      calc
        _ ≤ ∑ _Y ∈ Icc X C, q ^ t * b := sum_le_sum fun Y hy =>
          mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hq hq1
            ((ht X (mem_filter.mp hx).2).trans (card_le_card (mem_Icc.mp hy).1))) hb
        _ ≤ _ := by
          rw [sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right hY (by positivity)
    _ ≤ (2 : ℝ) ^ C.card * (2 ^ C.card * (q ^ t * b)) := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by rw [← mul_assoc, ← mul_pow]; norm_num; ring

/-- Inclusion–exclusion over the failed top-level rectangles. -/
theorem Bounded.nonempty (h : Bounded g W b q) :
    g.size (∑ F with F.Nonempty, W F) ≤ ((1 + q) ^ Fintype.card A - 1) * b := by
  let z (S : Finset A) := (-1 : ℤ) ^ S.card • ∑ F with S ⊆ F, W F
  have hempty : univ.filter (fun S : Finset A => ¬ S.Nonempty) = {∅} := by
    ext S
    simp [not_nonempty_iff_eq_empty]
  have split (f : Finset A → V) : (∑ S with S.Nonempty, f S) + f ∅ = ∑ S, f S := by
    simpa only [hempty, sum_singleton] using
      sum_filter_add_sum_filter_not univ (fun S : Finset A => S.Nonempty) f
  have hid : W ∅ = ∑ S, z S := by
    simpa [z] using eq_sum_superset_neg_one_pow_smul W ∅
  have he : (∑ S with S.Nonempty, W S) = (-1 : ℤ) • (∑ S with S.Nonempty, z S) := by
    have hs := split z
    have hz : z ∅ = ∑ S, W S := by simp [z]
    rw [hz, ← hid, ← split W] at hs
    rw [neg_smul, one_smul]
    have hh : (∑ S with S.Nonempty, W S) + (∑ S with S.Nonempty, z S) + W ∅ =
        0 + W ∅ := by
      rw [add_comm (∑ S with S.Nonempty, W S), add_assoc, hs, zero_add]
    exact eq_neg_of_add_eq_zero_left (add_right_cancel hh)
  have hc : (∑ S : Finset A with S.Nonempty, q ^ S.card) = (1 + q) ^ Fintype.card A - 1 := by
    have hall : (∑ S : Finset A, q ^ S.card) = (1 + q) ^ Fintype.card A := by
      have hprod := prod_add (s := (univ : Finset A)) (fun _ => q) (fun _ => (1 : ℝ))
      simpa [add_comm, prod_const] using hprod.symm
    have ht := sum_filter_add_sum_filter_not univ (fun S : Finset A => S.Nonempty)
      (fun S => q ^ S.card)
    rw [hempty, sum_singleton, hall, card_empty, pow_zero] at ht
    exact eq_sub_of_add_eq ht
  rw [he, ← hc, sum_mul]
  refine (g.zsmul_le _ _).trans ?_
  simp only [Int.natAbs_neg, Int.natAbs_one, Nat.cast_one, one_mul]
  refine (g.sum_le _ _).trans (sum_le_sum fun S _ => ?_)
  unfold z
  exact (g.zsmul_le _ _).trans (by simpa using h S)

end FTQCLean.AharonovBenOr.SignedClock
