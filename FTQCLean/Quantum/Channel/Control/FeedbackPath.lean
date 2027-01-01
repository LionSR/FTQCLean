/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import QICLean.Channel.PartialTrace.PartialTraceDomination
import QICLean.Analysis.Order.FiniteKroneckerOrder
import FTQCLean.Quantum.Channel.Control.PreparationTest

/-!
# Fixing the answers of an external controller

Follow one sequence of classical commands. The first operator is
the unnormalized state of the device on that branch. The second
is the reference obtained by fixing the commands in advance and
replacing incoming quantum systems by maximally mixed states.

The controller can retain arbitrary quantum memory. Sending it
systems is free. Selecting a classical answer can only decrease
the device marginal in positive semidefinite order. Returning a
quantum register of dimension `b` costs at most a factor `b²` by
the partial trace inequality. We allow any positive linear map
common to the two evolutions, including any device channel.
-/

open Finset
open scoped MatrixOrder ComplexOrder Kronecker

namespace Matrix

universe u

/-- One classical response history, including any final acceptance
filter. The index is the product of incoming quantum dimensions.
No bound is placed on the number of commands or outgoing systems.
A physical protocol must in addition normalize its total output. -/
inductive FeedbackPath : {A : Type u} → [Fintype A] → [DecidableEq A] →
    Matrix A A ℂ → Matrix A A ℂ → ℕ → Prop
  | start {A : Type u} [Fintype A] [DecidableEq A]
      {ρ : Matrix A A ℂ} (hρ : ρ.PosSemidef) : FeedbackPath ρ ρ 1
  | device {A B : Type u} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
      {τ σ : Matrix A A ℂ} {d : ℕ} (h : FeedbackPath τ σ d)
      (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) (hΦ : Monotone Φ) :
      FeedbackPath (Φ τ) (Φ σ) d
  | select {A : Type u} [Fintype A] [DecidableEq A]
      {τ σ τ' : Matrix A A ℂ} {d : ℕ} (h : FeedbackPath τ σ d)
      (ht : τ'.PosSemidef) (hle : τ' ≤ τ) : FeedbackPath τ' σ d
  | receive {A B : Type u} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
      [Nonempty B] {τ σ : Matrix A A ℂ} {d : ℕ} (h : FeedbackPath τ σ d)
      {τ' : Matrix (B × A) (B × A) ℂ} (ht : τ'.PosSemidef) (hle : partialTraceLeft τ' ≤ τ) :
      FeedbackPath τ' ((Fintype.card B : ℝ)⁻¹ • ((1 : Matrix B B ℂ) ⊗ₖ σ))
        (Fintype.card B * d)
  | randomize {A I : Type u} [Fintype A] [DecidableEq A] [Fintype I] [Nonempty I]
      {τ σ : I → Matrix A A ℂ} {d : ℕ} (h : ∀ i, FeedbackPath (τ i) (σ i) d)
      {p : I → ℝ} (hp : ∀ i, 0 ≤ p i) (hn : ∑ i, p i = 1) :
      FeedbackPath (∑ i, p i • τ i) (∑ i, p i • σ i) d

namespace FeedbackPath

variable {A B : Type u} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {τ σ : Matrix A A ℂ} {d : ℕ}

omit [DecidableEq A] [Fintype A] in
private theorem receive_le [Finite A] [Nonempty B] {τ' : Matrix (B × A) (B × A) ℂ}
    (ht : τ'.PosSemidef) (h : partialTraceLeft τ' ≤ (d : ℝ) ^ 2 • σ) :
    τ' ≤ (↑(Fintype.card B * d) : ℝ) ^ 2 •
      ((Fintype.card B : ℝ)⁻¹ • ((1 : Matrix B B ℂ) ⊗ₖ σ)) := by
  have := Fintype.ofFinite A
  have hc : 0 < (Fintype.card B : ℝ) := by positivity
  have hk := kronecker_mono_of_posSemidef (le_refl (1 : Matrix B B ℂ)) h
    PosSemidef.one ht.partialTraceLeft
  have hd : τ' ≤ (Fintype.card B : ℝ) • ((1 : Matrix B B ℂ) ⊗ₖ partialTraceLeft τ') := by
    simpa only [← Complex.ofReal_natCast, Complex.coe_smul] using
      ht.le_card_smul_one_kronecker_partialTraceLeft
  refine (hd.trans (smul_le_smul_of_nonneg_left hk hc.le)).trans_eq ?_
  rw [kronecker, kronecker_smul, smul_smul, smul_smul, Nat.cast_mul]
  congr 1
  field_simp

/-- **Feedback domination.** Classical conditioning is free along
a fixed path. Only incoming quantum dimensions multiply the bound. -/
theorem domination (h : FeedbackPath τ σ d) :
    0 < d ∧ τ.PosSemidef ∧ τ ≤ (d : ℝ) ^ 2 • σ := by
  induction h with
  | start hρ => exact ⟨one_pos, hρ, by simp⟩
  | device _ Φ hΦ ih =>
    refine ⟨ih.1, nonneg_iff_posSemidef.mp ?_, ?_⟩
    · simpa only [map_zero] using hΦ ih.2.1.nonneg
    · simpa only [Φ.map_smul_of_tower] using hΦ ih.2.2
  | select _ ht hle ih => exact ⟨ih.1, ht, hle.trans ih.2.2⟩
  | receive _ ht hle ih =>
    exact ⟨Nat.mul_pos Fintype.card_pos ih.1, ht, receive_le ht (hle.trans ih.2.2)⟩
  | randomize _ hp _ ih =>
    obtain ⟨i⟩ := ‹Nonempty _›
    refine ⟨(ih i).1, nonneg_iff_posSemidef.mp (sum_nonneg fun j _ =>
      smul_nonneg (hp j) (ih j).2.1.nonneg), ?_⟩
    rw [smul_sum]
    refine sum_le_sum fun j _ => ?_
    rw [smul_comm]
    exact smul_le_smul_of_nonneg_left (ih j).2.2 (hp j)

end FeedbackPath

end Matrix
