/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Channel.FidelityProcessing
import FTQCLean.Quantum.Channel.BellFeedback

/-!
# Exact fidelity duality for a prescribed menu of corrections

For a fixed data marginal `ω`, optimizing the fidelity to a target
`ρ` over all controlled unitary corrections is equivalent to
decomposing **the target** into positive parts, undoing the
corrections and maximizing the fidelity of the resulting marginal
to `ω`. The equivalence holds at every threshold, including the
endpoint. No closure property of the unitary menu is required.

The proof uses Uhlmann's theorem with the columns of a purification
grouped by the correction label. It gives a feasible output for
each trial decomposition of the target.
-/

open Matrix Finset
open scoped MatrixOrder ComplexOrder

namespace BellPair

variable {A Ω : Type} [Fintype A] [DecidableEq A] [Fintype Ω]
    {U τ : Ω → Matrix A A ℂ} {ρ σ ω : Matrix A A ℂ}

/-- The data marginal `ρ` can be split into a positive ensemble
whose unitary corrections give `σ`. -/
def Transfer (U : Ω → Matrix A A ℂ) (ρ σ : Matrix A A ℂ) : Prop :=
  (∀ i, U i ∈ unitaryGroup A ℂ) ∧
    ∃ ξ : Ω → Matrix A A ℂ, (∀ i, (ξ i).PosSemidef) ∧ ∑ i, ξ i = ρ ∧
      ∑ i, U i * ξ i * (U i)ᴴ = σ

namespace Transfer

theorem trace_eq (h : Transfer U ρ σ) : ρ.trace = σ.trace := by
  obtain ⟨hu, ξ, _, rfl, rfl⟩ := h
  rw [trace_sum, trace_sum]
  apply sum_congr rfl
  intro i _
  rw [trace_mul_cycle, show (U i)ᴴ * U i = 1 from (hu i).1, Matrix.one_mul]

theorem posSemidef (h : Transfer U ρ σ) : ρ.PosSemidef ∧ σ.PosSemidef := by
  obtain ⟨_, ξ, hp, rfl, rfl⟩ := h
  exact ⟨posSemidef_sum _ fun i _ => hp i,
    posSemidef_sum _ fun i _ => (hp i).mul_mul_conjTranspose_same _⟩

theorem symm (h : Transfer U ρ σ) : Transfer (fun i => (U i)ᴴ) σ ρ := by
  obtain ⟨hu, ξ, hp, rfl, rfl⟩ := h
  refine ⟨fun i => ?_, fun i => U i * ξ i * (U i)ᴴ,
    fun i => (hp i).mul_mul_conjTranspose_same _, rfl, sum_congr rfl fun i _ => ?_⟩
  · rw [mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, conjTranspose_conjTranspose]
    exact (hu i).1
  · have he : (U i)ᴴ * U i = 1 := (hu i).1
    rw [conjTranspose_conjTranspose, ← Matrix.mul_assoc, ← Matrix.mul_assoc, he,
      Matrix.one_mul, Matrix.mul_assoc, he, Matrix.mul_one]

/-- A transfer of one state can be lifted to a transfer of another
without decreasing their fidelity. The ensemble is allowed to
change while the menu stays fixed. -/
theorem lift [Nonempty Ω] (h : Transfer U ρ σ) (hω : ω.PosSemidef) :
    ∃ σ', Transfer U ω σ' ∧ rootFidelity ρ ω ≤ rootFidelity σ σ' := by
  obtain ⟨hu, ξ, hp, rfl, rfl⟩ := h
  have hd : Fintype.card A ≤ Fintype.card (Ω × A) := by
    rw [Fintype.card_prod]
    exact Nat.le_mul_of_pos_left _ Fintype.card_pos
  let X i := CFC.sqrt (ξ i)
  have hx (i) : X i * (X i)ᴴ = ξ i := (hp i).sqrt_gram
  have hX : ∑ i, X i * (X i)ᴴ = ∑ i, ξ i := by simp only [hx]
  obtain ⟨Y, hZ, he⟩ := exists_purification_family hX hω hd
  refine ⟨_, ⟨hu, fun i => Y i * (Y i)ᴴ, fun i => posSemidef_self_mul_conjTranspose _,
    hZ, rfl⟩, ?_⟩
  let V i := U i * X i
  let W i := U i * Y i
  have hV : ∑ i, V i * (V i)ᴴ = ∑ i, U i * ξ i * (U i)ᴴ := by
    simp only [V, conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc (U _) (X _)
      ((X _)ᴴ), hx]
  have hW : ∑ i, W i * (W i)ᴴ = ∑ i, U i * (Y i * (Y i)ᴴ) * (U i)ᴴ := by
    simp only [W, conjTranspose_mul, Matrix.mul_assoc]
  have hT := re_trace_sum_le_rootFidelity hV hW
  have he' : (∑ i, V i * (W i)ᴴ).trace = (rootFidelity (∑ i, ξ i) ω : ℂ) := by
    rw [← he, trace_sum, trace_sum]
    apply sum_congr rfl
    intro i _
    unfold V W
    rw [conjTranspose_mul, ← Matrix.mul_assoc, trace_mul_cycle, ← Matrix.mul_assoc,
      show (U i)ᴴ * U i = 1 from (hu i).1, Matrix.one_mul]
  rwa [he', Complex.ofReal_re] at hT

/-- **Fidelity duality.** One may move all the optimization from
the successful output to a decomposition of the specified target.
This statement is symmetric in the resource and target, with the
corrections reversed. -/
theorem fidelity_iff [Nonempty Ω] (U : Ω → Matrix A A ℂ)
    (hω : ω.PosSemidef) (hρ : ρ.PosSemidef) (f : ℝ) :
    (∃ σ, Transfer U ω σ ∧ f ≤ rootFidelity ρ σ) ↔
      ∃ η, Transfer U η ρ ∧ f ≤ rootFidelity η ω := by
  constructor
  · rintro ⟨σ, h, hf⟩
    obtain ⟨η, hη, hl⟩ := h.symm.lift hρ
    rw [rootFidelity_comm h.posSemidef.2 hρ,
      rootFidelity_comm hω hη.posSemidef.2] at hl
    exact ⟨η, by simpa only [conjTranspose_conjTranspose] using hη.symm, hf.trans hl⟩
  · rintro ⟨η, h, hf⟩
    obtain ⟨σ, hσ, hl⟩ := h.lift hω
    exact ⟨σ, hσ, hf.trans hl⟩

end Transfer

theorem uniform_trace (A : Type) [Fintype A] [DecidableEq A] [Nonempty A] :
    ((Fintype.card A : ℝ)⁻¹ • (1 : Matrix A A ℂ)).trace = 1 := by
  rw [trace_smul, trace_one, ← Complex.coe_smul, smul_eq_mul, Complex.ofReal_inv,
    Complex.ofReal_natCast, inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero)]

/-- For a normalized output the Bell marginal is exhausted. -/
theorem canPrepare_iff_transfer [Nonempty A] (ht : σ.trace = 1) :
    CanPrepare U σ ↔ Transfer U ((Fintype.card A : ℝ)⁻¹ • (1 : Matrix A A ℂ)) σ := by
  constructor
  · rintro ⟨τ, h, rfl⟩
    let ξ := fun i => (U i)ᴴ * τ i * U i
    have ht' : (∑ i, ξ i).trace = 1 := by
      rw [← ht, trace_sum, trace_sum]
      apply sum_congr rfl
      intro i _
      unfold ξ
      rw [trace_mul_cycle, show U i * (U i)ᴴ = 1 from (h.unitary i).2, Matrix.one_mul]
    refine ⟨h.unitary, ξ, fun i => (h.positive i).conjTranspose_mul_mul_same _, ?_,
      sum_congr rfl fun i _ => ?_⟩
    · apply Eq.symm
      apply sub_eq_zero.mp
      apply (Matrix.le_iff.mp h.marginal).trace_eq_zero_iff.mp
      change (((Fintype.card A : ℝ)⁻¹ • (1 : Matrix A A ℂ)) - ∑ i, ξ i).trace = 0
      rw [trace_sub, uniform_trace, ht', sub_self]
    · have hu : U i * (U i)ᴴ = 1 := (h.unitary i).2
      unfold ξ
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hu, Matrix.one_mul,
        Matrix.mul_assoc, hu, Matrix.mul_one]
  · intro h
    obtain ⟨_, ξ, hp, he, hm⟩ := h.symm
    refine ⟨ξ, ⟨h.1, hp, ?_⟩, he⟩
    simpa only [conjTranspose_conjTranspose] using hm.le

/-- **Exact Bell optimization.** For any prescribed corrections, a
deterministic protocol reaches a given root fidelity if and only
if some decomposition of the target can be pulled back above
that fidelity to the uniform state. -/
theorem canPrepare_fidelity_iff [Nonempty A] [Nonempty Ω] (U : Ω → Matrix A A ℂ)
    (hρ : ρ.PosSemidef) (f : ℝ) :
    (∃ σ, CanPrepare U σ ∧ σ.trace = 1 ∧ f ≤ rootFidelity ρ σ) ↔
      ∃ η, Transfer U η ρ ∧
        f ≤ rootFidelity η ((Fintype.card A : ℝ)⁻¹ • (1 : Matrix A A ℂ)) := by
  rw [← Transfer.fidelity_iff U (PosSemidef.one.smul (by positivity)) hρ f]
  constructor
  · rintro ⟨σ, h, hs, hf⟩
    exact ⟨σ, (canPrepare_iff_transfer hs).mp h, hf⟩
  · rintro ⟨σ, h, hf⟩
    have hs := h.trace_eq.symm.trans (uniform_trace A)
    exact ⟨σ, (canPrepare_iff_transfer hs).mpr h, hs, hf⟩

end BellPair
