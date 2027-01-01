/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Erasure.Pattern.BadBlocks

/-!
# Exact worst-case error of stabilizer erasure recovery

Fix any isometry onto a stabilizer space. The same decoder works for
all laws of the flags. It realizes the optimum entanglement fidelity
as an exact identity component on the logical channel. Consequently
the minimum diamond norm error equals twice the mean of 1 − 2⁻ᵍ,
where g counts independent logical Pauli bits on the lost sites.
-/

open Matrix Finset Capacity IndependentNoise KrausFamily

namespace Capacity

variable {k Ω : Type} [Fintype k] [Fintype Ω] {u p : Ω → ℝ}

/-- Identity components in a mixture add with their classical weights. -/
theorem IdentityBranch.mix {Φ : Ω → Matrix k k ℂ →ₗ[ℂ] Matrix k k ℂ}
    (hp : ∀ a, 0 ≤ u a) (h : ∀ a, IdentityBranch (Φ a) (p a)) :
    IdentityBranch (∑ a, (u a : ℂ) • Φ a) (∑ a, u a * p a) := by
  choose N hn using h
  refine ⟨randomChoice N u, ?_⟩
  simp only [hn, smul_add, sum_add_distrib, smul_smul, ← Finset.sum_smul,
    Complex.ofReal_sum, Complex.ofReal_mul, randomChoice_map N hp]

end Capacity

namespace PatternLoss

variable {ι Ω k α : Type} [Fintype ι] [DecidableEq ι] [Fintype Ω]
  [Fintype k] [DecidableEq k] [Fintype α] [DecidableEq α]
  (X : Ω → Finset ι) {u : Ω → ℝ} {S : StabCode ι}

/-- Unnormalized worst-case error after decoding, including a reference. -/
noncomputable def diamondError (u : Ω → ℝ) (U : KrausFamily k (ι → α))
    (D : KrausFamily (ι → Option α) k) : ℝ :=
  diamondNorm (LinearMap.id - D.map ∘ₗ (channel X u).map ∘ₗ U.map)

private theorem encoder_tp (U : Encoder S.codeSpace k) :
    (KrausFamily.single U.toMatrix).IsTP := by
  rw [isTP_iff_effect_eq_one, effect_single, U.isometry]

private theorem decoded (U : Encoder S.codeSpace k) (D : KrausFamily (ι → Option F2) k) :
    D.map ∘ₗ (channel X u).map ∘ₗ (KrausFamily.single U.toMatrix).map =
      (D.comp ((channel X u).comp (KrausFamily.single U.toMatrix))).map := by
  refine LinearMap.ext fun ρ => ?_
  rw [map_comp, map_comp]
  rfl

private theorem nonempty_logical (U : Encoder S.codeSpace k) : Nonempty k := by
  apply Fintype.card_pos_iff.mp
  rw [← U.finrank_eq, S.finrank_codeSpace]
  positivity

/-- The maximally entangled input lower bound for a decoded array. -/
theorem twice_infidelity_le_diamondError (hp : ∀ a, 0 ≤ u a) (hu : ∑ a, u a = 1)
    (U : Encoder S.codeSpace k) {D : KrausFamily (ι → Option F2) k} (hd : D.IsTP) :
    2 * (1 - fidelity X u (KrausFamily.single U.toMatrix) D) ≤
      diamondError X u (KrausFamily.single U.toMatrix) D := by
  let _ := nonempty_logical U
  rw [fidelity, diamondError, decoded X U D]
  exact twice_infidelity_le_diamondNorm (hd.comp ((channel_isTP X hp hu).comp (encoder_tp U)))

/-- Converse for any decoder, including one tailored to the law. -/
theorem diamondError_lower (hp : ∀ a, 0 ≤ u a) (hu : ∑ a, u a = 1)
    (U : Encoder S.codeSpace k) {D : KrausFamily (ι → Option F2) k} (hd : D.IsTP) :
    2 * (1 - inverseClasses X S u) ≤ diamondError X u (KrausFamily.single U.toMatrix) D := by
  have hf : fidelity X u (KrausFamily.single U.toMatrix) D ≤ inverseClasses X S u :=
    fidelity_le X hp U hd
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_left hf 1) zero_le_two).trans
    (twice_infidelity_le_diamondError X hp hu U hd)

/-- **One decoder for every law.** The decoder is selected before the
outcome space, the loss rule, or its distribution. -/
theorem exists_simultaneous_decoder (U : Encoder S.codeSpace k) :
    ∃ D : KrausFamily (ι → Option F2) k, D.IsTP ∧
      ∀ {Ω : Type} [Fintype Ω] (X : Ω → Finset ι) (u : Ω → ℝ),
        (∀ a, 0 ≤ u a) → ∑ a, u a = 1 →
        fidelity X u (KrausFamily.single U.toMatrix) D = inverseClasses X S u ∧
        diamondError X u (KrausFamily.single U.toMatrix) D = 2 * (1 - inverseClasses X S u) := by
  let _ := nonempty_logical U
  obtain ⟨D, hd, hf⟩ := StabCode.exists_identity_flagDecoder U
  refine ⟨D, hd, ?_⟩
  intro Ω _ X u hp hu
  refine ⟨?_, le_antisymm ?_ (diamondError_lower X hp hu U hd)⟩
  · rw [fidelity_eq X hp]
    exact sum_congr rfl fun a _ => congrArg (u a * ·) (hf (X a)).1
  have he : D.map ∘ₗ (channel X u).map ∘ₗ (KrausFamily.single U.toMatrix).map =
      ∑ a, (u a : ℂ) • (D.map ∘ₗ (flaggedErasure (X a)).map ∘ₗ
        (KrausFamily.single U.toMatrix).map) := by
    refine LinearMap.ext fun ρ => ?_
    rw [channel_map X hp]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply, map_sum, map_smul]
  have hi : IdentityBranch (D.map ∘ₗ (channel X u).map ∘ₗ (KrausFamily.single U.toMatrix).map)
      (inverseClasses X S u) := by
    rw [he, inverseClasses]
    exact IdentityBranch.mix hp fun a => (hf (X a)).2
  unfold diamondError
  rw [decoded X U D] at hi ⊢
  exact hi.diamond_le (hd.comp ((channel_isTP X hp hu).comp (encoder_tp U)))

/-- **Minimum diamond error.** The input isometry and stabilizer code
are fixed. The decoder ranges over all quantum channels. -/
theorem optimal_diamondError (hp : ∀ a, 0 ≤ u a) (hu : ∑ a, u a = 1)
    (U : Encoder S.codeSpace k) :
    IsLeast {x : ℝ | ∃ D : KrausFamily (ι → Option F2) k, D.IsTP ∧
      diamondError X u (KrausFamily.single U.toMatrix) D = x}
      (2 * (1 - inverseClasses X S u)) := by
  obtain ⟨D, hd, hh⟩ := exists_simultaneous_decoder U
  refine ⟨⟨D, hd, (hh X u hp hu).2⟩, ?_⟩
  rintro _ ⟨_, hd', rfl⟩
  exact diamondError_lower X hp hu U hd'

theorem exists_diamond_of_failure (S : StabCode ι)
    (hp : ∀ a, 0 ≤ u a) (hu : ∑ a, u a = 1) :
    ∃ (U : Encoder S.codeSpace (Fin (2 ^ S.numLogical)))
      (D : KrausFamily (ι → Option F2) (Fin (2 ^ S.numLogical))), D.IsTP ∧
        diamondError X u (KrausFamily.single U.toMatrix) D ≤ 2 * erasureFailure X S u := by
  obtain ⟨U⟩ := QCode.nonempty_encoder S.codeSpace
  rw [S.finrank_codeSpace] at U
  obtain ⟨D, hd, he⟩ := (optimal_diamondError X hp hu U).1
  exact ⟨U, D, hd, he.trans_le (mul_le_mul_of_nonneg_left (failure_bounds X S hp hu).1 zero_le_two)⟩

end PatternLoss
