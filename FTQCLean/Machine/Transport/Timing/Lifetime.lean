/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Dephasing.CutClocks

/-!
# Integrating a coherence constraint over a schedule

Every site contributes one interval at the start, and one more at
each specified event. An interval of length `t` and contribution
`w t` per unit time can supply at most `sup_t t * w t` in total.
A potential proof counts intervals intersecting an arbitrary window,
including those that cross its endpoints.
-/

open Finset

namespace AtomArray.Transport

variable {A : Type} [DecidableEq A] {D K : ℝ}

/-- Number of specified (layer, atom) events. -/
def countEvents (B : Op A → Finset A) (σ : List (Op A)) : ℕ := (σ.map fun o => (B o).card).sum

/-- The boundary sites together with all sites involved in events in `l`. -/
def touched (B : Op A → Finset A) (X : Finset A) (l : List (Op A)) : Finset A :=
  l.foldr (fun o Y => B o ∪ Y) X

@[simp] theorem touched_nil (B : Op A → Finset A) (X : Finset A) :
    touched B X [] = X := rfl

theorem touched_cons (B : Op A → Finset A) (X : Finset A) (l : List (Op A)) (o : Op A) :
    touched B X (o :: l) = B o ∪ touched B X l := rfl

theorem touched_append (B : Op A → Finset A) (X : Finset A) (l r : List (Op A)) :
    touched B X (l ++ r) = touched B (touched B X l) r := by
  induction l with
  | nil => rfl
  | cons o l ih =>
    rw [List.cons_append, touched_cons, ih, touched_cons]
    clear ih
    generalize touched B X l = T
    induction r with
    | nil => rfl
    | cons p r ih => rw [touched_cons, touched_cons, ← ih, union_left_comm]

@[simp] theorem touched_univ [Fintype A] (B : Op A → Finset A) (l : List (Op A)) :
    touched B univ l = univ := by
  induction l with
  | nil => rfl
  | cons o r ih => simp [touched_cons, ih]

private noncomputable def reserve (w : ℕ → ℝ) (X Y : Finset A) (u v : A → ℕ) : ℝ :=
  ∑ i ∈ X ∩ Y, (u i : ℝ) * w (u i + v i)

private theorem reserve_step [Finite A]
    (w : ℕ → ℝ) (hcap : ∀ t : ℕ, t * w t ≤ K)
    (X Y : Finset A) (u v : A → ℕ) (B : Finset A) (t : ℕ) :
    reserve w X (B ∪ Y) u (carry B ((fun _ => t) + v)) +
        t * ∑ i ∈ (B ∪ X) ∩ Y, w ((carry B u + (fun _ => t) : A → ℕ) i + v i) ≤
      (B ∩ X).card * K + reserve w (B ∪ X) Y (carry B u + (fun _ => t)) v := by
  let _ : Fintype A := Fintype.ofFinite A
  have hs (S : Finset A) (f : A → ℝ) :
      ∑ i ∈ S, f i = ∑ i, if i ∈ S then f i else 0 := by
    rw [← sum_filter, filter_mem_eq_inter, univ_inter]
  have he : ((B ∩ X).card : ℝ) * K = ∑ _i ∈ B ∩ X, K := by rw [sum_const, nsmul_eq_mul]
  rw [reserve, reserve, he, hs, hs ((B ∪ X) ∩ Y), hs (B ∩ X), hs ((B ∪ X) ∩ Y), mul_sum,
    ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  by_cases hi : i ∈ B
  · simp only [mem_inter, mem_union, hi, true_or, and_true, true_and, carry, ↓reduceIte,
      Pi.add_apply, add_zero, zero_add, mul_ite, mul_zero]
    apply add_le_add _ le_rfl
    split
    · exact hcap (u i)
    exact le_rfl
  simp only [mem_inter, mem_union, hi, false_or, false_and, ↓reduceIte, carry, Pi.add_apply,
    Nat.cast_add, Nat.add_assoc, zero_add]
  split <;> simp [add_mul]

private theorem accumulate [Finite A] (B : Op A → Finset A) (τ : Op A → ℕ)
    (w : ℕ → ℝ) (hw : ∀ t, 0 ≤ w t) (hcap : ∀ t : ℕ, t * w t ≤ K)
    (X Y : Finset A) (l σ r : List (Op A))
    (h : ∀ u v, l ++ σ ++ r = u ++ v → D ≤
      ∑ i ∈ touched B X u ∩ touched B Y v, w (elapsed B τ u i + remaining B τ v i)) :
    reserve w (touched B X l) (touched B Y (σ ++ r))
        (elapsed B τ l) (remaining B τ (σ ++ r)) + ((σ.map τ).sum : ℝ) * D +
        (touched B X (l ++ σ) ∪ touched B Y r).card * K ≤
      ((touched B X l).card + (touched B Y r).card + (countEvents B σ : ℝ)) * K := by
  have hc (U V : Finset A) : ((U ∪ V).card : ℝ) * K + (U ∩ V).card * K =
      (U.card + (V.card : ℝ)) * K := by
    rw [← add_mul, ← Nat.cast_add, card_union_add_card_inter, Nat.cast_add]
  induction σ generalizing l with
  | nil =>
    simp only [List.append_nil, List.nil_append, countEvents, List.map_nil, List.sum_nil,
      Nat.cast_zero, zero_mul, add_zero, reserve]
    rw [← hc, add_comm ((↑(touched B X l ∪ touched B Y r).card : ℝ) * K)]
    refine add_le_add ?_ le_rfl
    refine (sum_le_sum (g := fun _ => K) (fun i _ => ?_)).trans_eq ?_
    · exact le_trans (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (Nat.le_add_right _ _)) (hw _)) (hcap _)
    rw [sum_const, nsmul_eq_mul]
  | cons o σ ih =>
    have hd := h (l ++ [o]) (σ ++ r) (by simp)
    have ha := ih (l ++ [o]) (fun u v he => h u v (by simpa using he))
    rw [show l ++ [o] ++ σ = l ++ o :: σ by simp] at ha
    rw [elapsed_snoc, touched_append B X l [o], touched_cons, touched_nil] at hd ha
    rw [List.cons_append, touched_cons, remaining_cons, List.map_cons, List.sum_cons, Nat.cast_add,
      show countEvents B (o :: σ) = (B o).card + countEvents B σ by simp [countEvents],
      Nat.cast_add]
    have hb := reserve_step w hcap (touched B X l) (touched B Y (σ ++ r))
      (elapsed B τ l) (remaining B τ (σ ++ r)) (B o) (τ o)
    linarith only [ha, hb, hc (B o) (touched B X l),
      mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (τ o))]

/-- Count only intervals with an endpoint at both ends. In a full
schedule each participating site consumes one of the start, end or
intervention tokens before its first interval can begin. -/
theorem active_budget [Finite A] (B : Op A → Finset A) (τ : Op A → ℕ) (w : ℕ → ℝ)
    (hcap : ∀ t : ℕ, t * w t ≤ K) (X Y : Finset A) (l σ r : List (Op A))
    (h : ∀ u v, l ++ σ ++ r = u ++ v → D ≤
      ∑ i ∈ touched B X u ∩ touched B Y v, w (elapsed B τ u i + remaining B τ v i)) :
    ((σ.map τ).sum : ℝ) * D + (touched B X (l ++ σ) ∪ touched B Y r).card * K ≤
      ((touched B X l).card + (touched B Y r).card + (countEvents B σ : ℝ)) * K := by
  let f := fun t => max 0 (w t)
  have hf (t : ℕ) : 0 ≤ f t := le_max_left _ _
  have hk (t : ℕ) : t * f t ≤ K := by
    dsimp [f]
    rw [mul_max_of_nonneg _ _ (Nat.cast_nonneg t), mul_zero]
    exact max_le (by simpa using hcap 0) (hcap t)
  refine le_trans (add_le_add (le_add_of_nonneg_left ?_) le_rfl)
    (accumulate B τ f hf hk X Y l σ r ?_)
  · exact sum_nonneg fun _ _ => mul_nonneg (by positivity) (hf _)
  exact fun u v he => (h u v he).trans (sum_le_sum fun _ _ => le_max_right _ _)

variable [Fintype A]

/-- Integral of any additive cut constraint. This counts the site events
inside the specified window only. Weights may be shifted by a constant,
allowing an affine upper bound on the contribution of an interval. -/
theorem event_budget (B : Op A → Finset A) (τ : Op A → ℕ) (w : ℕ → ℝ) (hcap : ∀ t : ℕ, t * w t ≤ K)
    (l σ r : List (Op A))
    (h : ∀ u v, l ++ σ ++ r = u ++ v → D ≤ ∑ i, w (elapsed B τ u i + remaining B τ v i)) :
    ((σ.map τ).sum : ℝ) * D ≤ (Fintype.card A + (countEvents B σ : ℝ)) * K := by
  have h' := active_budget B τ w hcap univ univ l σ r (D := D) (by simpa using h)
  simp only [touched_univ, show (univ : Finset A) ∪ univ = univ by simp, card_univ] at h'
  linarith only [h']

/-- Integrated bound in units of the physical coherence time. The
function `w` and its affine upper bound need only hold on nonnegative
normalized durations. This works for either basis changes or couplings. -/
theorem event_time (B : Op A → Finset A) (τ : Op A → ℕ) {T₂ b : ℝ}
    (hT : 0 < T₂) (w : ℝ → ℝ) (l σ r : List (Op A))
    (hcap : ∀ x : ℝ, 0 ≤ x → x * w x ≤ K + x * b)
    (hcut : ∀ u v, l ++ σ ++ r = u ++ v →
      D ≤ ∑ i, w ((elapsed B τ u i + remaining B τ v i : ℕ) / T₂)) :
    ((σ.map τ).sum : ℝ) * (D - Fintype.card A * b) ≤
      (Fintype.card A + (countEvents B σ : ℝ)) * (T₂ * K) := by
  refine event_budget B τ (fun t => w (t / T₂) - b) ?_ l σ r ?_
  · intro t
    have ht := mul_le_mul_of_nonneg_left (hcap (t / T₂) (by positivity)) hT.le
    have he : T₂ * (t / T₂) = t := mul_div_cancel₀ _ hT.ne'
    rw [mul_add, ← mul_assoc, he, ← mul_assoc, he] at ht
    linarith only [ht]
  intro u v he
  rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
  exact sub_le_sub (hcut u v he) le_rfl

/-- Number of (layer, atom) pairs undergoing a basis change.
By `mem_changes`, these are the individual Hadamards on a legal array. -/
def basisChanges (σ : List (Op A)) : ℕ := countEvents changes σ

/-- Integral of any additive cut constraint. This counts the basis changes
inside the specified window only. Weights may be shifted by a constant,
allowing an affine upper bound on the contribution of an interval. -/
theorem basis_budget (τ : Op A → ℕ) (w : ℕ → ℝ) (hcap : ∀ t : ℕ, t * w t ≤ K)
    (l σ r : List (Op A))
    (h : ∀ u v, l ++ σ ++ r = u ++ v → D ≤ ∑ i, w (past τ u i + future τ v i)) :
    ((σ.map τ).sum : ℝ) * D ≤ (Fintype.card A + (basisChanges σ : ℝ)) * K :=
  event_budget changes τ w hcap l σ r h

end AtomArray.Transport
