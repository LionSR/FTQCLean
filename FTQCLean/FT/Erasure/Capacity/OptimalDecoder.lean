/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Erasure.GroupLoss.Channel
import FTQCLean.FT.Erasure.GroupLoss.LogicalMoment
import FTQCLean.Quantum.Channel.Recovery.FlatRecovery
import FTQCLean.Stabilizer.ErrorStructure.Erasure.FlatReduction

/-!
# Exact optimal entanglement fidelity for flagged stabilizer erasures

For a fixed stabilizer encoder, one decoder attains the optimum for *every* erasure
pattern at once. This proves the qubit optimal fidelity formula of Mao and Fang,
arXiv:2611.24054, Lemmas 2.1 and 2.2, for any isometry onto the stabilizer space.
Here the decoder uses the scaled adjoint on each flag sector. We do not formalize their
syndrome circuit or assert that every syndrome decoder works.

Consequently the expectation of the reciprocal number of logical error classes is the
maximum fidelity also for arbitrarily sized groups with nonidentical erasure rates.
-/

open Finset Matrix Capacity KrausFamily

namespace StabCode

variable {ι k : Type} [Fintype ι] [DecidableEq ι] [Fintype k] [DecidableEq k]
  {S : StabCode ι}

/-- Ratio of the two marginal scales in terms of erased logical Pauli classes. -/
theorem marginalScale_ratio (U : Encoder S.codeSpace k) (E : Finset ι) :
    S.marginalScale E / (S.marginalScale Eᶜ * Fintype.card k) =
      ((2 : ℝ) ^ S.logicalCount E)⁻¹ := by
  have h := S.logicalCount_add_rank_add_stabilizerCount E
  have hc := card_add_card_compl E
  have hk := S.rank_add_numLogical
  rw [← U.finrank_eq, S.finrank_codeSpace, Nat.cast_pow, Nat.cast_ofNat,
    marginalScale, marginalScale, compl_compl]
  field_simp
  simp only [← pow_add]
  congr 1
  omega

private theorem exists_traceOut_identity (U : Encoder S.codeSpace k) (E : Finset ι) :
    ∃ D : KrausFamily ({i // i ∉ E} → F2) k, D.IsTP ∧
      entFidelity (D.map ∘ₗ (traceOut (X := fun _ : ι => F2) E).map ∘ₗ
        (KrausFamily.single U.toMatrix).map) = ((2 : ℝ) ^ S.logicalCount E)⁻¹ ∧
      IdentityBranch (D.map ∘ₗ (traceOut (X := fun _ : ι => F2) E).map ∘ₗ
        (KrausFamily.single U.toMatrix).map) ((2 : ℝ) ^ S.logicalCount E)⁻¹ := by
  let T := traceOut (X := fun _ : ι => F2) E
  let K := T.precomp U.toMatrix
  have hK : K.IsTP := (isTP_traceOut E).precomp U.isometry
  have hk : 0 < Fintype.card k := by
    rw [← U.finrank_eq, S.finrank_codeSpace]
    positivity
  let _ : Nonempty k := Fintype.card_pos_iff.1 hk
  have hb : K.map 1 * K.map 1 = (S.marginalScale Eᶜ : ℂ) • K.map 1 := by
    unfold K
    rw [map_precomp, Matrix.mul_one, ← U.projMatrix_eq, ← S.projector_eq_projMatrix]
    exact traceOut_mul_self_of_reducedOn E S.projector (S.reducedOn_projector_mul_self Eᶜ)
  have he : K.complementary 1 * K.complementary 1 =
      (S.marginalScale E : ℂ) • K.complementary 1 := by
    unfold K T
    rw [complementary_precomp, Matrix.mul_one, ← U.projMatrix_eq, ← S.projector_eq_projMatrix,
      complementary_traceOut]
    exact S.reducedOn_projector_mul_self E
  have ho := recoveryOptimum_of_flat hK (S.marginalScale_pos Eᶜ) (S.marginalScale_pos E) hb he
  obtain ⟨D, hd, hi, hf, _⟩ := ho.simultaneous
  have hm : K.map = T.map ∘ₗ (KrausFamily.single U.toMatrix).map :=
    LinearMap.ext fun ρ => by
      rw [LinearMap.comp_apply, KrausFamily.map_single]
      exact map_precomp _ _ _
  rw [hm, marginalScale_ratio U E] at hf hi
  exact ⟨D, hd, hf, hi⟩

/-- For one known erasure pattern, the transpose recovery attains the converse. -/
theorem exists_entFidelity_traceOut_eq (U : Encoder S.codeSpace k) (E : Finset ι) :
    ∃ D : KrausFamily ({i // i ∉ E} → F2) k, D.IsTP ∧
      entFidelity (D.map ∘ₗ (traceOut (X := fun _ : ι => F2) E).map ∘ₗ
        (KrausFamily.single U.toMatrix).map) = ((2 : ℝ) ^ S.logicalCount E)⁻¹ := by
  obtain ⟨D, hd, hf, _⟩ := exists_traceOut_identity U E
  exact ⟨D, hd, hf⟩

/-- The same flag decoder realizes the exact optimal fidelity as
the weight of a completely positive identity component, simultaneously
for every erasure set. -/
theorem exists_identity_flagDecoder (U : Encoder S.codeSpace k) :
    ∃ D : KrausFamily (ι → Option F2) k, D.IsTP ∧ ∀ E : Finset ι,
      let Φ := D.map ∘ₗ (flaggedErasure E).map ∘ₗ (KrausFamily.single U.toMatrix).map
      entFidelity Φ = ((2 : ℝ) ^ S.logicalCount E)⁻¹ ∧
        IdentityBranch Φ ((2 : ℝ) ^ S.logicalCount E)⁻¹ := by
  choose D hd hf using exists_traceOut_identity U
  refine ⟨flagDecoder D, isTP_flagDecoder hd, fun E => ?_⟩
  have hm : (flagDecoder D).map ∘ₗ (flaggedErasure E).map =
      (D E).map ∘ₗ (traceOut (X := fun _ : ι => F2) E).map :=
    LinearMap.ext fun ρ => map_flagDecoder_flaggedErasure D E ρ
  dsimp only
  rw [← LinearMap.comp_assoc, hm, LinearMap.comp_assoc]
  exact hf E

/-- **Universal optimal erasure decoder.** The decoder depends only on the encoder.
The same decoder is optimal for every distribution of flagged erasure sets. -/
theorem exists_optimal_flagDecoder (U : Encoder S.codeSpace k) :
    ∃ D : KrausFamily (ι → Option F2) k, D.IsTP ∧ ∀ E : Finset ι,
      entFidelity (D.map ∘ₗ (flaggedErasure E).map ∘ₗ (KrausFamily.single U.toMatrix).map) =
        ((2 : ℝ) ^ S.logicalCount E)⁻¹ := by
  obtain ⟨D, hd, hf⟩ := exists_identity_flagDecoder U
  exact ⟨D, hd, fun E => (hf E).1⟩

end StabCode

namespace PatternLoss

variable {ι Ω k : Type} [Fintype ι] [DecidableEq ι] [Fintype Ω] [Fintype k] [DecidableEq k]
  (loss : Ω → Finset ι) {S : StabCode ι}

/-- The optimal entanglement fidelity for arbitrary patterns, even when
different outcomes give the same erasure flags. -/
theorem optimal_fidelity {w : Ω → ℝ} (hw : ∀ a, 0 ≤ w a) (U : Encoder S.codeSpace k) :
    IsGreatest {x : ℝ | ∃ D : KrausFamily (ι → Option F2) k,
      D.IsTP ∧ fidelity loss w (KrausFamily.single U.toMatrix) D = x}
        (inverseClasses loss S w) := by
  obtain ⟨D, hd, hf⟩ := StabCode.exists_optimal_flagDecoder U
  refine ⟨⟨D, hd, ?_⟩, ?_⟩
  · rw [fidelity_eq loss hw]
    exact sum_congr rfl fun a _ => by rw [hf]
  · rintro _ ⟨D', hd', rfl⟩
    exact fidelity_le loss hw U hd'

end PatternLoss

namespace GroupLoss

variable {ι β k : Type} [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β]
  [Fintype k] [DecidableEq k] (b : ι → β) {S : StabCode ι}

/-- **Exact optimum.** All trace-preserving quantum decoders are admitted. -/
theorem optimal_fidelity {r : β → ℝ} (hr : ∀ j, 0 ≤ r j) (hr' : ∀ j, r j ≤ 1)
    (U : Encoder S.codeSpace k) :
    IsGreatest {x : ℝ | ∃ D : KrausFamily (ι → Option F2) k,
      D.IsTP ∧ fidelity b r U D = x} (inverseClasses b S r) :=
  PatternLoss.optimal_fidelity (Fintype.preimage b) (faultWeight_nonneg hr hr') U

end GroupLoss
