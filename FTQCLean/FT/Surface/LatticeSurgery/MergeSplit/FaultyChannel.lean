/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.LatticeSurgery.MergeSplit.EncoderExists

/-!
# Operations that are ideal except with a small probability

A noisy operation `N` is `ε`-faulty for the ideal operation `M` if `N = (1 - ε) M + L`, where `L` is
completely positive and multiplies the trace by `ε`: with probability `1 - ε` the operation is
ideal, and otherwise it is an arbitrary quantum channel.

* `IsFaulty.comp`: **the composition lemma**: the composition of an `ε₁`-faulty and an `ε₂`-faulty
  operation is `(1 - (1 - ε₁) (1 - ε₂))`-faulty for the composition of the ideal operations.
* `IsFaulty.blockExtLin`: a faulty operation on one part of a system is faulty on the whole system.
* `IsFaulty.exists_remainder`: on a state the output is `(1 - ε)` times the ideal output plus a
  positive remainder of trace `ε`.
* `FowlerCircuit.isFaulty_logicalMeasurement`: **merge and split under circuit-level noise is faulty
  for the ideal measurement of `Z₁ Z₂`**, with the logical failure probability.
-/

open Finset Matrix IndependentNoise
open scoped ComplexOrder

namespace FaultyOperation

/-- **Complete positivity**: the map is positive with every finite reference system. -/
def IsCP {k l : Type} (Φ : Matrix k k ℂ →ₗ[ℂ] Matrix l l ℂ) : Prop :=
  ∀ (R : Type) [Fintype R] (Y : Matrix (k × R) (k × R) ℂ), Y.PosSemidef →
    (blockExt Φ R Y).PosSemidef

section CP

variable {k l n : Type}

theorem isCP_map [Fintype k] [Finite l] (K : KrausFamily k l) : IsCP K.map :=
  fun _ _ _ hY => posSemidef_blockExt K hY

theorem IsCP.add {Φ Ψ : Matrix k k ℂ →ₗ[ℂ] Matrix l l ℂ} (h : IsCP Φ) (h' : IsCP Ψ) :
    IsCP (Φ + Ψ) := fun R _ Y hY => by
  rw [blockExt_add]
  exact (h R Y hY).add (h' R Y hY)

theorem IsCP.smul {Φ : Matrix k k ℂ →ₗ[ℂ] Matrix l l ℂ} (h : IsCP Φ) {c : ℝ} (hc : 0 ≤ c) :
    IsCP ((c : ℂ) • Φ) := fun R _ Y hY => by
  rw [blockExt_smul_map]
  exact (h R Y hY).smul (by exact_mod_cast hc)

theorem IsCP.zero : IsCP (0 : Matrix k k ℂ →ₗ[ℂ] Matrix l l ℂ) := fun R _ Y _ => by
  rw [blockExt_zero_map]
  exact PosSemidef.zero

theorem IsCP.sum {κ : Type*} (s : Finset κ) {Φ : κ → Matrix k k ℂ →ₗ[ℂ] Matrix l l ℂ}
    (h : ∀ i ∈ s, IsCP (Φ i)) : IsCP (∑ i ∈ s, Φ i) :=
  sum_induction _ IsCP (fun _ _ => IsCP.add) IsCP.zero h

theorem IsCP.comp {Φ : Matrix l l ℂ →ₗ[ℂ] Matrix n n ℂ} {Ψ : Matrix k k ℂ →ₗ[ℂ] Matrix l l ℂ}
    (h : IsCP Φ) (h' : IsCP Ψ) : IsCP (Φ ∘ₗ Ψ) := fun R _ Y hY => by
  rw [blockExt_comp]
  exact h R _ (h' R Y hY)

/-- A completely positive map is positive. -/
theorem IsCP.posSemidef {Φ : Matrix k k ℂ →ₗ[ℂ] Matrix l l ℂ} (h : IsCP Φ) {X : Matrix k k ℂ}
    (hX : X.PosSemidef) : (Φ X).PosSemidef :=
  (h Unit (X.submatrix Prod.fst Prod.fst) (hX.submatrix _)).submatrix fun i => (i, ())

theorem IsCP.blockExtLin {Φ : Matrix k k ℂ →ₗ[ℂ] Matrix l l ℂ} (h : IsCP Φ) (S : Type)
    [Finite S] : IsCP (IndependentNoise.blockExtLin Φ S) := fun R _ Y hY => by
  cases nonempty_fintype S
  rw [blockExt_blockExtLin, reindex_apply, reindex_apply]
  exact (h (S × R) _ (hY.submatrix _)).submatrix _

end CP

/-- **The operation `N` is ideal except with probability `ε`**: it is `(1 - ε) M + L`, where `L` is
completely positive and multiplies the trace by `ε`. -/
def IsFaulty {k l : Type} [Fintype k] [Fintype l] (ε : ℝ)
    (N M : Matrix k k ℂ →ₗ[ℂ] Matrix l l ℂ) : Prop :=
  ∃ L : Matrix k k ℂ →ₗ[ℂ] Matrix l l ℂ, IsCP L ∧ (∀ X, (L X).trace = ε * X.trace) ∧
    N = ((1 - ε : ℝ) : ℂ) • M + L

section Faulty

variable {k l n : Type} [Fintype k] [Fintype l] [Fintype n] {ε ε₁ ε₂ : ℝ}

theorem isFaulty_zero (M : Matrix k k ℂ →ₗ[ℂ] Matrix l l ℂ) : IsFaulty 0 M M :=
  ⟨0, IsCP.zero, fun X => by simp, by simp⟩

/-- **The composition lemma for faulty operations.** -/
theorem IsFaulty.comp {N₂ M₂ : Matrix l l ℂ →ₗ[ℂ] Matrix n n ℂ}
    {N₁ M₁ : Matrix k k ℂ →ₗ[ℂ] Matrix l l ℂ} (h₂ : IsFaulty ε₂ N₂ M₂) (h₁ : IsFaulty ε₁ N₁ M₁)
    (hε₁ : ε₁ ≤ 1) (hε₂ : ε₂ ≤ 1) (hM₂ : IsCP M₂) (ht₂ : ∀ X, (M₂ X).trace = X.trace)
    (hM₁ : IsCP M₁) (ht₁ : ∀ X, (M₁ X).trace = X.trace) :
    IsFaulty (1 - (1 - ε₁) * (1 - ε₂)) (N₂ ∘ₗ N₁) (M₂ ∘ₗ M₁) := by
  obtain ⟨L₂, hL₂, hs₂, rfl⟩ := h₂
  obtain ⟨L₁, hL₁, hs₁, rfl⟩ := h₁
  refine ⟨((1 - ε₂ : ℝ) : ℂ) • (M₂ ∘ₗ L₁) + L₂ ∘ₗ (((1 - ε₁ : ℝ) : ℂ) • M₁ + L₁),
    ((hM₂.comp hL₁).smul (by linarith)).add (hL₂.comp ((hM₁.smul (by linarith)).add hL₁)),
    fun X => ?_, LinearMap.ext fun X => ?_⟩
  · simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply, trace_add,
      trace_smul, ht₂, hs₁, hs₂, ht₁, smul_eq_mul]
    push_cast
    ring
  · simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply, map_add, map_smul,
      smul_add, smul_smul]
    rw [show ((1 - (1 - (1 - ε₁) * (1 - ε₂)) : ℝ) : ℂ) =
      ((1 - ε₂ : ℝ) : ℂ) * ((1 - ε₁ : ℝ) : ℂ) by push_cast; ring]
    rw [mul_comm ((1 - ε₂ : ℝ) : ℂ)]
    simp only [add_assoc]
    exact congrArg _ (add_left_comm _ _ _)

/-- A faulty operation on one part of a system is faulty on the whole system. -/
theorem IsFaulty.blockExtLin {N M : Matrix k k ℂ →ₗ[ℂ] Matrix l l ℂ} (h : IsFaulty ε N M)
    (S : Type) [Fintype S] :
    IsFaulty ε (IndependentNoise.blockExtLin N S) (IndependentNoise.blockExtLin M S) := by
  obtain ⟨L, hL, hs, rfl⟩ := h
  refine ⟨IndependentNoise.blockExtLin L S, hL.blockExtLin S, fun X => ?_,
    LinearMap.ext fun X => ?_⟩
  · rw [blockExtLin_apply, trace_blockExt, sum_congr rfl fun r _ => hs _, ← mul_sum,
      ← trace_eq_sum_blk]
  · rw [LinearMap.add_apply, LinearMap.smul_apply, blockExtLin_apply, blockExtLin_apply,
      blockExtLin_apply, blockExt_add, blockExt_smul_map]

/-- **The output of a faulty operation**: `(1 - ε)` times the ideal output, plus a positive
remainder of trace `ε`. -/
theorem IsFaulty.exists_remainder {N M : Matrix k k ℂ →ₗ[ℂ] Matrix l l ℂ} (h : IsFaulty ε N M)
    {ρ : Matrix k k ℂ} (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1) :
    ∃ τ : Matrix l l ℂ, τ.PosSemidef ∧ τ.trace = ε ∧ N ρ = ((1 - ε : ℝ) : ℂ) • M ρ + τ := by
  obtain ⟨L, hL, hs, rfl⟩ := h
  exact ⟨L ρ, hL.posSemidef hρ, by rw [hs, hρ1, mul_one], rfl⟩

end Faulty

end FaultyOperation

namespace FowlerCircuit

open FaultyOperation LogicalQubits ComposableFT

variable {m T : ℕ} {b : CheckBasis} {k : ℕ}

/-- **The logical failure probability of merge and split**: some logical flip remains after the
correction. -/
noncomputable def jointFail (p : ℝ) {hk : k < m} (dec : Decoder (surgeryProblem b.other m T k))
    (dec' : Decoder (pairProblem b m T hk)) : ℝ :=
  eventProb (openWeight m T p) fun E => ¬ (surgeryRest dec E = 0 ∧ pairRest dec' E = 0)

theorem jointFail_mem {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {hk : k < m}
    (dec : Decoder (surgeryProblem b.other m T k)) (dec' : Decoder (pairProblem b m T hk)) :
    0 ≤ jointFail p dec dec' ∧ jointFail p dec dec' ≤ 1 := by
  classical
  have hw := isLocalStochastic_openWeight (m := m) (T := T) hp0 hp1
  unfold jointFail
  rw [← sum_filter_eq_eventProb]
  refine ⟨sum_nonneg fun E _ => hw.nonneg E, ?_⟩
  rw [← hw.sum_eq_one]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun E _ _ => hw.nonneg E

theorem isCP_measureZZ : IsCP measureZZ := isCP_map _

theorem isCP_flipMap (a b c d : F2) : IsCP (flipMap a b c d) := by
  rw [flipMap_eq]
  exact isCP_map _

theorem trace_flipMap (a b c d : F2) (X : Matrix (F2 × F2 × F2) (F2 × F2 × F2) ℂ) :
    (flipMap a b c d X).trace = X.trace := by
  rw [flipMap_eq]
  exact KrausFamily.trace_map (isTP_flipOp a b c d) X

/-- **Merge and split under circuit-level noise is a faulty ideal measurement of `Z₁ Z₂`**: with
probability `1 - jointFail` it is the ideal measurement, and otherwise it is the ideal measurement
followed by logical flips. -/
theorem isFaulty_logicalMeasurement {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {hk : k < m}
    (dec : Decoder (surgeryProblem b.other m T k)) (dec' : Decoder (pairProblem b m T hk))
    {V : Matrix (Qubit m T → F2) (F2 × F2) ℂ} (hV : IsEncoder b m T k V) :
    IsFaulty (jointFail p dec dec') (logicalMeasurement p dec dec' V) measureZZ := by
  classical
  have hw := isLocalStochastic_openWeight (m := m) (T := T) hp0 hp1
  set bad : Finset (openCircuit m T).Mech → Prop := fun E =>
    ¬ (surgeryRest dec E = 0 ∧ pairRest dec' E = 0) with hbad
  set Φ : Finset (openCircuit m T).Mech → Matrix (F2 × F2) (F2 × F2) ℂ →ₗ[ℂ]
    Matrix (F2 × F2 × F2) (F2 × F2 × F2) ℂ := fun E => flipMap (surgeryRest dec E 0)
      (surgeryRest dec E 1) (pairRest dec' E) (surgeryRest dec E 2) ∘ₗ measureZZ with hΦ
  have hP : jointFail p dec dec' = ∑ E with bad E, openWeight m T p E :=
    (sum_filter_eq_eventProb _ _).symm
  refine ⟨∑ E with bad E, (openWeight m T p E : ℂ) • Φ E,
    IsCP.sum _ fun E _ => ((isCP_flipMap _ _ _ _).comp isCP_measureZZ).smul (hw.nonneg E),
    fun X => ?_, ?_⟩
  · rw [LinearMap.sum_apply, trace_sum, hP, Complex.ofReal_sum, sum_mul]
    refine sum_congr rfl fun E _ => ?_
    rw [LinearMap.smul_apply, trace_smul, smul_eq_mul, hΦ, LinearMap.comp_apply, trace_flipMap,
      trace_measureZZ]
  · rw [logicalMeasurement_eq hp0 hp1 dec dec' hV, sum_smul_comp,
      ← sum_filter_add_sum_filter_not univ bad, add_comm]
    refine congrArg (· + _) ?_
    have h1 : ∀ E ∈ univ.filter fun E => ¬ bad E, (openWeight m T p E : ℂ) • Φ E =
        (openWeight m T p E : ℂ) • measureZZ := by
      intro E hE
      obtain ⟨h2, h3⟩ := not_not.1 (mem_filter.1 hE).2
      rw [hΦ]
      simp only [h2, h3]
      exact congrArg _ (by rw [Pi.zero_apply, Pi.zero_apply, Pi.zero_apply, flipMap_zero,
        LinearMap.id_comp])
    rw [sum_congr rfl h1, ← sum_smul, ← Complex.ofReal_sum]
    refine congrArg (fun c : ℝ => (c : ℂ) • measureZZ) ?_
    rw [hP, ← hw.sum_eq_one, ← sum_filter_add_sum_filter_not univ bad, add_sub_cancel_left]

end FowlerCircuit
