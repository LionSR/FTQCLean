/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Probability.LocalLowerTail
import FTQCLean.Quantum.Code.ConditionalOverlap
import FTQCLean.Stabilizer.Hilbert.SpreadEnergy
import FTQCLean.Stabilizer.Hilbert.Workspace

/-!
# A low-energy preparation converse with arbitrary workspace

Write `D = 1 + sδ(tw−1)` for the input conflict bound and
`M = 1 + tw(sδ−1)` for the reverse bound. For `6D ≤ 2^p` and
`8M ≤ 2^u`, a code of distance above the forward spread satisfies

* `2^k P(y)^(3 D p) ≤ 1` for every syndrome,
* `k ≤ 6 D p u E` for the mean number of violations of any target, and
* `P(≤ b) ≤ 2^(-r)` when `9 D p u (M r + b) ≤ k`.

Only the original generators on data qubits are measured. Auxiliary
output qubits are completely unconstrained. Neither the number of
auxiliaries nor the rate enters the constants.
-/

open Finset Matrix Pauli

variable {ι η κ : Type*} [Fintype ι] [DecidableEq ι] {G : κ → Pauli ι}

/-- A nonempty syndrome sector of a possibly redundant generating family
is itself a stabilizer code with precisely the same symplectic data. -/
theorem StabCode.IsGeneratedBy.exists_sector_code {S : StabCode ι}
    (hG : S.IsGeneratedBy G) (z : κ → F2) (hn : syndromeSpace G z ≠ ⊥) :
    ∃ T : StabCode ι, T.IsGeneratedBy (fun j => signed (z j) (G j)) ∧
      T.codeSpace = syndromeSpace G z ∧ T.hat = S.hat := by
  let B (j : κ) := signed (z j) (G j)
  have he : fixedSpace (Set.range B) = syndromeSpace G z := by
    ext v
    rw [mem_fixedSpace, Set.forall_mem_range, mem_syndromeSpace]
    refine forall_congr' fun j => ?_
    unfold B
    rw [toMatrix_signed, Matrix.smul_mulVec]
    constructor
    · intro hv
      nth_rw 2 [← hv]
      rw [smul_smul, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_smul]
    · intro hv
      rw [hv, smul_smul, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_smul]
  have hneg : (-1 : Pauli ι) ∉ Subgroup.closure (Set.range B) := by
    intro h
    apply hn
    rw [← he, ← fixedSpace_closure]
    exact fixedSpace_eq_bot_of_neg_one_mem h
  have ht := StabCode.ofChecks_isGeneratedBy B hneg
  exact ⟨_, ht, ht.codeSpace_eq.trans he, by rw [ht.hat_eq, hG.hat_eq]; rfl⟩

namespace StabCode

variable [Fintype η] [DecidableEq η] [Fintype κ] {S : StabCode ι}
    {s t w δ p u : ℕ} {U : Matrix (ι ⊕ η → F2) (ι ⊕ η → F2) ℂ}

private theorem p_pos (s t w δ : ℕ) (hp : 6 * (1 + s * δ * (t * w - 1)) ≤ 2 ^ p) :
    0 < p := by
  by_contra! hn
  rw [Nat.eq_zero_of_le_zero hn, pow_zero] at hp
  omega

/-- **No workspace loss for an individual syndrome.** The stabilizer
only acts on the original register, and no independence or consistency
is required of the prescribed signs. -/
theorem IsGeneratedBy.mul_data_syndromeMass_pow_le (hG : S.IsGeneratedBy G)
    (hw : ∀ j, (G j).weight ≤ w) (hδ : ∀ i, #{j | i ∈ (G j).support} ≤ δ)
    (h : QCode.Spread U s t) (hd : S.DistGE (s + 1))
    (hp : 6 * (1 + s * δ * (t * w - 1)) ≤ 2 ^ p) (x : ι ⊕ η → F2) (z : κ → F2) :
    let D := 1 + s * δ * (t * w - 1)
    2 ^ S.numLogical * syndromeMass (fun j => GenPauli.inl (G j))
      (QCode.prepared U x) z ^ (3 * D * p) ≤ 1 := by
  rw [syndromeMass_inl]
  by_cases hn : syndromeSpace G z = ⊥
  · have hp' := p_pos s t w δ hp
    have hz : dataOp η (0 : Matrix (ι → F2) (ι → F2) ℂ) = 0 := by
      ext i j
      simp [dataOp_apply]
    simp [hn, Submodule.projMatrix_bot, hz, hp'.ne']
  obtain ⟨T, ht, hcode, hhat⟩ := hG.exists_sector_code z hn
  have hd' : T.DistGE (s + 1) := by
    rwa [distGE_iff_symp, hhat, ← distGE_iff_symp]
  have hs (j : κ) : (measProj (signed (z j) (G j)) 0).IsSupportedOn (G j).support := by
    exact isSupportedOn_measProj (signed (z j) (G j)) 0
  have hle := ht.checkedBy.finrank_mul_prepared_dataOp_pow_le (fun j => (G j).support)
    hs hw hδ h (distGE_codeSpace_iff.2 hd') (q := 2) le_rfl le_rfl (p := p) (by linarith) x
  have he : T.numLogical = S.numLogical := by rw [numLogical, numLogical, rank, rank, hhat]
  rw [finrank_codeSpace, he, Nat.cast_pow, Nat.cast_ofNat, hcode] at hle
  exact hle

/-- **Expected energy and exponential low-energy tail, including
discarded workspace.** The radius costs one unit per violation. Only
the success exponent is multiplied by the reverse neighborhood bound. -/
theorem IsGeneratedBy.data_energy_converse [DecidableEq κ] (hG : S.IsGeneratedBy G)
    (hw : ∀ j, (G j).weight ≤ w) (hδ : ∀ i, #{j | i ∈ (G j).support} ≤ δ)
    (h : QCode.Spread U s t) (hd : S.DistGE (s + 1))
    (hp : 6 * (1 + s * δ * (t * w - 1)) ≤ 2 ^ p)
    (hu : 8 * (1 + t * w * (s * δ - 1)) ≤ 2 ^ u)
    (x : ι ⊕ η → F2) (z : κ → F2) :
    let D := 1 + s * δ * (t * w - 1)
    let M := 1 + t * w * (s * δ - 1)
    let B := fun j => (GenPauli.inl (G j) : Pauli (ι ⊕ η))
    (S.numLogical : ℝ) ≤ 6 * D * p * u * checkEnergy B (QCode.prepared U x) z ∧
      ∀ r b : ℕ, 9 * D * p * u * (M * r + b) ≤ S.numLogical →
        2 ^ r * syndromeBallMass B (QCode.prepared U x) z b ≤ 1 := by
  intro D M B
  have hB : (S.withWorkspace η).IsGeneratedBy B := hG.withWorkspace
  have hw' (j : κ) : (B j).weight ≤ w := by
    change (GenPauli.inl (G j) : Pauli (ι ⊕ η)).support.card ≤ _
    rw [support_inl]
    exact card_image_le.trans (hw j)
  have hδ' (i : ι ⊕ η) : #{j | i ∈ (B j).support} ≤ δ := by
    cases i with
    | inl i => simpa [B, support_inl] using hδ i
    | inr j => simp [B, support_inl]
  obtain ⟨N, hi, hn, f, hf⟩ := hB.syndrome_localAvoidance hw' hδ' h x z
  have h0 := sum_syndromeMass hB.isHermitian hB.commute (QCode.prepared U x)
  rw [QCode.norm_prepared h.unitary, one_pow] at h0
  have hmax := hG.mul_data_syndromeMass_pow_le hw hδ h hd hp x
  have hp' := p_pos s t w δ hp
  have hd' : 0 < M := by unfold M; omega
  constructor
  · refine (hf.bits_le_mean le_rfl (syndromeMass_nonneg _ _) h0 hd' hn hmax hu).trans_eq ?_
    unfold checkEnergy D
    push_cast
    ring
  · intro r b hk
    refine hf.mul_hammingBall_le_of_bits le_rfl (syndromeMass_nonneg _ _) h0 hd' hn hi
      (by positivity) hmax hu r b ?_
    exact le_trans (le_of_eq (by unfold D M; ring)) hk

end StabCode
