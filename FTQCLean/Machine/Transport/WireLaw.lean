/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.WireCut
import FTQCLean.Machine.Transport.WireCount
import FTQCLean.Machine.Transport.MaskSample

/-!
# Product law for uninterrupted wires

After revealing dephasing masks at every step, the intact wires at
any fixed time cut are independent Bernoulli variables. Their success
probabilities depend on their individual interaction intervals. The
intervals at *different* time cuts need not be independent.
-/

open Finset Real KrausFamily AtomArray.Transport.MaskedLayer

namespace AtomArray.Transport.PhaseNoise

variable {A : Type} [Fintype A] [DecidableEq A]

private theorem mask_prod (T₂ : ℝ) (t : ℕ) (f : A → F2 → ℝ) :
    ∑ j, maskLaw A T₂ t j * ∏ i, f i (j i) =
      ∏ i, (exp (-(t / T₂)) * f i 0 + (1 - exp (-(t / T₂))) * f i 1) := by
  let g (i : A) (x : F2) :=
    (if x = 0 then 1 - (1 - exp (-(t / T₂))) else 1 - exp (-(t / T₂))) * f i x
  simp only [maskLaw, phaseLaw, ← prod_mul_distrib]
  erw [← Fintype.prod_sum g]
  refine prod_congr rfl fun i _ => ?_
  rw [show ∑ x, g i x = g i 0 + g i 1 from Fin.sum_univ_two _]
  simp [g]

private noncomputable def coinAvg (p : ℝ) (f : Prop → ℝ) :=
  p * f True + (1 - p) * f False

variable (ν : PhaseNoise A) (params : Params) (c : Conf A) (T₂ : ℝ) (τ : Op A → ℕ)

private theorem past_prod (l : List (Op A)) (f : A → Prop → ℝ) :
    ν.sample params c T₂ τ l (fun L => ∏ i, f i (intactPast L i)) =
      ∏ i, coinAvg (exp (-(elapsed coupled τ l i / T₂))) (f i) := by
  induction l using List.reverseRecOn generalizing f with
  | nil => simp [sample, intactPast, coinAvg, elapsed]
  | append_singleton l o ih =>
    rw [sample_append, sample, sample]
    have he (j : A → F2) (L : List (MaskedLayer A)) (i : A) :
        intactPast (L ++ [ν.conditioned params c τ o j]) i =
          (j i = 0 ∧ (i ∈ coupled o ∨ intactPast L i)) := by
      rw [propext (intactPast_snoc ..)]
      rw [← interactions_emit params c o]
      rfl
    have hstep (j : A → F2) := ih (fun i p => f i (j i = 0 ∧ (i ∈ coupled o ∨ p)))
    simp_rw [he, hstep]
    rw [mask_prod T₂ (τ o) (fun i b =>
      coinAvg (exp (-(elapsed coupled τ l i / T₂))) (fun p => f i (b = 0 ∧
        (i ∈ coupled o ∨ p))))]
    refine prod_congr rfl fun i _ => ?_
    rw [elapsed_snoc, Pi.add_apply, Nat.cast_add, add_div, neg_add, exp_add]
    by_cases hi : i ∈ coupled o <;> simp [hi, carry, coinAvg] <;> ring

private theorem future_prod (r : List (Op A)) (f : A → Prop → ℝ) :
    ν.sample params c T₂ τ r (fun R => ∏ i, f i (intactFuture R i)) =
      ∏ i, coinAvg (exp (-(remaining coupled τ r i / T₂))) (f i) := by
  induction r generalizing f with
  | nil => simp [sample, intactFuture, coinAvg, remaining]
  | cons o r ih =>
    rw [sample, sample_sum]
    have he (j : A → F2) (R : List (MaskedLayer A)) (i : A) :
        intactFuture (ν.conditioned params c τ o j :: R) i =
          (i ∈ coupled o ∨ j i = 0 ∧ intactFuture R i) := by
      rw [propext (intactFuture_cons ..)]
      rw [← interactions_emit params c o]
      rfl
    have hstep (j : A → F2) := ih (fun i p => f i (i ∈ coupled o ∨ j i = 0 ∧ p))
    simp_rw [he, hstep]
    rw [mask_prod T₂ (τ o) (fun i b =>
      coinAvg (exp (-(remaining coupled τ r i / T₂))) (fun p =>
        f i (i ∈ coupled o ∨ b = 0 ∧ p)))]
    refine prod_congr rfl fun i _ => ?_
    rw [remaining_cons]
    by_cases hi : i ∈ coupled o <;>
      simp [hi, carry, coinAvg, add_div, exp_add] <;> ring

/-- Generating function of the number of wires surviving a time cut. -/
theorem wire_moment (l r : List (Op A)) (b : ℝ) :
    ν.sample params c T₂ τ r (fun R => ν.sample params c T₂ τ l
      (fun L => b ^ (intact L R).card)) =
      ∏ i, (1 + (b - 1) * exp (-((elapsed coupled τ l i + remaining coupled τ r i : ℕ) /
        T₂))) := by
  classical
  have he (L R : List (MaskedLayer A)) :
      b ^ (intact L R).card =
        ∏ i, if intactPast L i ∧ intactFuture R i then b else 1 := by
    rw [← prod_filter, prod_const]
    rfl
  have hp (R : List (MaskedLayer A)) := past_prod ν params c T₂ τ l
    (fun i p => if p ∧ intactFuture R i then b else 1)
  simp_rw [he, hp]
  rw [future_prod ν params c T₂ τ r (fun i p =>
    coinAvg (exp (-(elapsed coupled τ l i / T₂))) (fun q => if q ∧ p then b else 1))]
  refine prod_congr rfl fun i _ => ?_
  rw [Nat.cast_add, add_div, neg_add, exp_add]
  simp [coinAvg]
  ring

end AtomArray.Transport.PhaseNoise
