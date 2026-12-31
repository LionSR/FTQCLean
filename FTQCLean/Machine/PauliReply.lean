/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.BellPulse
import FTQCLean.Quantum.Channel.StabilizerCapacity
import FTQCLean.Quantum.Channel.PauliPreparation

/-!
# Pauli replies after an array Bell pulse

We separate operations on the retained atoms from operations on
the controller's half. There is one entangling pulse to produce
the resource and a local layer for the response. An arbitrary
joint measurement on the other half is explicit in the model.
No bound on its implementation depth is assumed.
-/

open Finset Matrix BellPair Pauli
open scoped ComplexOrder MatrixOrder Kronecker

namespace AtomArray

variable {ι Ω : Type} [Fintype ι] [DecidableEq ι] [Fintype Ω]
    {cfg : RydbergConfig (ι ⊕ ι)} {L : Ω → Symp ι F2}
    {ρ σ : Matrix (ι → F2) (ι → F2) ℂ}

/-- The single-qubit rotations used for the reply. -/
noncomputable def replyGates (v : Symp ι F2) (i : ι) : Matrix F2 F2 ℂ :=
  Capacity.qubitKraus (v (.inl i), v (.inr i))

omit [Fintype ι] [DecidableEq ι] in
theorem replyGates_unitary (v : Symp ι F2) (i : ι) :
    replyGates v i ∈ unitaryGroup F2 ℂ := by
  rw [mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext x y
  simp only [replyGates, Matrix.mul_apply, conjTranspose_apply, Capacity.qubitKraus_apply,
    apply_ite star, star_zero, ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true,
    add_left_inj, Matrix.one_apply]
  by_cases h : x = y
  · subst y
    simp only [ite_true, star_pow, star_neg, star_one, ← mul_pow, neg_mul_neg, one_mul, one_pow]
  · simp [h]

/-- The device needs no further entangling pulse for any reply. -/
theorem preparation_reply (v : Symp ι F2) :
    Preparation 0 (FT.transversal1 (replyGates v)) := by
  simpa only [Matrix.mul_one] using
    (Preparation.init (ι := ι)).localLayer (replyGates_unitary v)

/-- The actual output for one controller outcome. Start in the
all-zero computational column, group the two blocks into factors,
apply the response rotations and the controller operator, then
discard the controller. -/
noncomputable def pulseReply (cfg : RydbergConfig (ι ⊕ ι)) (v : Symp ι F2)
    (K : Matrix (ι → F2) (ι → F2) ℂ) : Matrix (ι → F2) (ι → F2) ℂ :=
  let ψ := fun p : (ι → F2) × (ι → F2) => bellPulse cfg (Sum.elim p.1 p.2) 0
  let φ := (FT.transversal1 (replyGates v) ⊗ₖ K) *ᵥ ψ
  partialTraceRight (vecMulVec φ (star φ))

theorem pulseReply_eq (hc : cfg.pairs = alignedPairs ι) (v : Symp ι F2)
    (K : Matrix (ι → F2) (ι → F2) ℂ) :
    pulseReply cfg v K = branch ((hermBasis ι).op v) K := by
  have hp : pulseReply cfg v K = branch (FT.transversal1 (replyGates v)) K := by
    unfold pulseReply branch
    simp only [bellPulse_apply hc]
  rw [hp, branch_eq, branch_eq, hermBasis_op, toMatrix_herm, phaseChar_apply,
    Capacity.toMatrix_ofSymp_eq_piKron, conjTranspose_smul, Matrix.smul_mul,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm, Complex.star_I_pow_mul_self, one_smul]
  rfl

/-- A complete measurement on the controller register with one
outcome per reply. Zero effects are allowed. -/
def PulseFeedback (cfg : RydbergConfig (ι ⊕ ι)) (L : Ω → Symp ι F2)
    (σ : Matrix (ι → F2) (ι → F2) ℂ) : Prop :=
  ∃ K : Ω → Matrix (ι → F2) (ι → F2) ℂ,
    ∑ i, (K i)ᴴ * K i = 1 ∧ ∑ i, pulseReply cfg (L i) (K i) = σ

/-- Exact implementation and converse for the fixed reply menu. -/
theorem pulseFeedback_iff (hc : cfg.pairs = alignedPairs ι) (hs : σ.trace = 1) :
    PulseFeedback cfg L σ ↔ CanPrepare (pauliMenu L) σ := by
  constructor
  · rintro ⟨K, hk, rfl⟩
    refine ⟨_, ensemble_iff.mpr ⟨pauliMenu_unitary L, K, hk.le, ?_⟩, rfl⟩
    intro i
    exact (pulseReply_eq hc (L i) (K i)).symm
  · intro h
    obtain ⟨K, hk, he⟩ := h.realize hs
    exact ⟨K, hk, by simpa only [pulseReply_eq hc, pauliMenu] using he⟩

/-- **One array pulse followed by external readout and linear
Pauli replies.** The layout is independent of the target. -/
theorem pulseFeedback_with_bits [Nonempty ι] (hc : cfg.pairs = alignedPairs ι)
    {b : ℕ} (hb : b ≤ 2 * Fintype.card ι) (hp : ρ.PosSemidef) (ht : ρ.trace = 1)
    {r : ℝ} (hr : 1 ≤ r) :
    ∃ L : (Fin b → F2) →ₗ[F2] Symp ι F2, Function.Injective L ∧
      ∃ σ, PulseFeedback cfg L σ ∧ σ.trace = 1 ∧
        traceDistance ρ σ ≤ overflow ρ (r / Fintype.card (ι → F2)) +
          Real.sqrt ((r - 1) / 2 ^ b) := by
  obtain ⟨L, hL, σ, hσ, hs, he⟩ := prepare_with_bits hb hp ht hr
  exact ⟨L, hL, σ, (pulseFeedback_iff hc hs).mpr hσ, hs, he⟩

end AtomArray
