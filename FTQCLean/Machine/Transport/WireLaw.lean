/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.NetworkLaw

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
  have hu (c' : Conf A) : networkProduct params c' T₂ τ (fun _ => 1) r = 1 := by
    induction r generalizing c' with
    | nil => rfl
    | cons o r ih =>
      simpa [networkProduct, linkFactor] using ih ((Machine params A).next c' o)
  simpa [hu] using network_with_future ν params c T₂ τ c (fun _ => 1) (fun _ => rfl) r f

/-- Joint generating function for any subset of wires. -/
theorem wire_marginal (l r : List (Op A)) (b : ℝ) (S : Finset A) :
    ν.sample params c T₂ τ r (fun R => ν.sample params c T₂ τ l
      (fun L => b ^ (intact L R ∩ S).card)) =
      ∏ i ∈ S, (1 + (b - 1) * exp (-((elapsed coupled τ l i + remaining coupled τ r i : ℕ) /
        T₂))) := by
  classical
  have he (L R : List (MaskedLayer A)) :
      b ^ (intact L R ∩ S).card =
        ∏ i, if i ∈ S ∧ intactPast L i ∧ intactFuture R i then b else 1 := by
    rw [← prod_filter, prod_const]
    congr 2
    ext i
    simp [and_comm]
  have hp (R : List (MaskedLayer A)) := past_prod ν params c T₂ τ l
    (fun i p => if i ∈ S ∧ p ∧ intactFuture R i then b else 1)
  simp_rw [he, hp]
  rw [future_prod ν params c T₂ τ r (fun i p =>
    coinAvg (exp (-(elapsed coupled τ l i / T₂))) (fun q => if i ∈ S ∧ q ∧ p then b else 1))]
  conv_rhs => rw [← show (univ.filter fun i => i ∈ S) = S by simp, prod_filter]
  refine prod_congr rfl fun i _ => ?_
  rw [Nat.cast_add, add_div, neg_add, exp_add]
  by_cases hi : i ∈ S <;> simp [hi, coinAvg]
  ring

/-- Generating function of the number of wires surviving a time cut. -/
theorem wire_moment (l r : List (Op A)) (b : ℝ) :
    ν.sample params c T₂ τ r (fun R => ν.sample params c T₂ τ l
      (fun L => b ^ (intact L R).card)) =
      ∏ i, (1 + (b - 1) * exp (-((elapsed coupled τ l i + remaining coupled τ r i : ℕ) /
        T₂))) := by
  simpa using ν.wire_marginal params c T₂ τ l r b univ

end AtomArray.Transport.PhaseNoise
