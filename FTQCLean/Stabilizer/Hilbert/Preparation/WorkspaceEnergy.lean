/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Probability.LocalLowerTail
import FTQCLean.Quantum.Code.Locality.LocalDistanceConverse
import FTQCLean.Quantum.Code.Preparation.LocalBallConverse
import FTQCLean.Stabilizer.Hilbert.Recovery.SyndromeCollision
import FTQCLean.Stabilizer.Hilbert.Preparation.Workspace

/-!
# A low-energy preparation converse with arbitrary workspace

Let `D = 1 + sδ(tw−1)` for forward and backward spreads `s,t`, check
degree `δ` and weight `w`. For `6D ≤ 2^p` and distance above `s`, the
original check outcomes on the data register satisfy

* `2^k P(y)^(3 D p) ≤ 1` for every syndrome,
* `k log 2 ≤ 6 p t w E` for the mean number of violations of any target,
* `P(≤ b) ≤ 2^(-r)` when `3 p (D r + 3 t w b) ≤ k`.

The collision estimate controls the entire distribution, counting a
site only once even if many differing checks disturb it. Every auxiliary
output is unconstrained. Neither the number of auxiliaries nor the code
rate enters the constants.
-/

open Finset Matrix Pauli

variable {ι η κ : Type*} [Fintype ι] [DecidableEq ι] {G : κ → Pauli ι}

namespace StabCode

variable [Fintype η] [DecidableEq η] [Fintype κ] {S : StabCode ι}
    {s t w δ p : ℕ} {U : Matrix (ι ⊕ η → F2) (ι ⊕ η → F2) ℂ}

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
    simp [hn, Submodule.projMatrix_bot, hp'.ne']
  obtain ⟨hm, hd'⟩ := hG.sector_parameters hd z hn
  have hs (j : κ) : (measProj (G j) (z j)).IsSupportedOn (G j).support :=
    isSupportedOn_measProj _ _
  have hle := (hG.syndrome_checkedBy z).finrank_mul_prepared_dataOp_pow_le
    (fun j => (G j).support) hs hw hδ h hd' (q := 2) le_rfl le_rfl (p := p) (by linarith) x
  rw [hm, Nat.cast_pow, Nat.cast_ofNat] at hle
  exact hle

/-- **Distance exponent on each sector with discarded workspace.**
This alternative to the dimension exponent only requires one encoded
qubit. The distance can grow independently of the rate. -/
theorem IsGeneratedBy.exp_mul_data_syndromeMass_le (hG : S.IsGeneratedBy G)
    (hw : ∀ j, (G j).weight ≤ w) (hδ : ∀ i, #{j | i ∈ (G j).support} ≤ δ)
    (h : QCode.Spread U s t) {ℓ : ℕ} (hd : S.DistGE (s * ℓ + 1))
    (hk : 0 < S.numLogical) (x : ι ⊕ η → F2) (z : κ → F2) :
    let D := 1 + s * δ * (t * w - 1)
    Real.exp ((ℓ : ℝ) / (80 * D)) * syndromeMass (fun j => GenPauli.inl (G j))
      (QCode.prepared U x) z ≤ 1 := by
  rw [syndromeMass_inl]
  by_cases hn : syndromeSpace G z = ⊥
  · simp [hn, Submodule.projMatrix_bot]
  obtain ⟨hm, hd'⟩ := hG.sector_parameters hd z hn
  have hs (j : κ) : (measProj (G j) (z j)).IsSupportedOn (G j).support :=
    isSupportedOn_measProj _ _
  refine (hG.syndrome_checkedBy z).exp_mul_prepared_dataOp_le
    (fun j => (G j).support) hs hw hδ h hd' ?_ x
  rw [hm]
  exact Nat.le_self_pow (by omega) _

/-- **Coherent input errors.** Every basis amplitude may vary arbitrarily
inside a radius-`R` ball, including on the auxiliary inputs. -/
theorem IsGeneratedBy.exp_mul_ball_data_syndromeMass_le (hG : S.IsGeneratedBy G)
    (hw : ∀ j, (G j).weight ≤ w) (hδ : ∀ i, #{j | i ∈ (G j).support} ≤ δ)
    (h : QCode.Spread U s t) {ℓ R : ℕ} (hd : S.DistGE (s * ℓ + 1))
    (hk : 0 < S.numLogical) (x : ι ⊕ η → F2) (z : κ → F2)
    (ψ : EuclideanSpace ℂ (ι ⊕ η → F2)) (hψ : ∀ y, ψ y ≠ 0 → hammingDist x y ≤ R) :
    let D := 1 + s * δ * (t * w - 1)
    Real.exp ((ℓ : ℝ) / (640 * D)) * syndromeMass (fun j => GenPauli.inl (G j))
      (toEuclideanLin U ψ) z ≤ 2 ^ (3 * R) * ‖ψ‖ ^ 2 := by
  rw [syndromeMass_inl]
  by_cases hn : syndromeSpace G z = ⊥
  · simp [hn, Submodule.projMatrix_bot]
  obtain ⟨hm, hd'⟩ := hG.sector_parameters hd z hn
  have hs (j : κ) : (measProj (G j) (z j)).IsSupportedOn (G j).support :=
    isSupportedOn_measProj _ _
  refine (hG.syndrome_checkedBy z).exp_mul_ball_dataOp_le
    (fun j => (G j).support) hs hw hδ h hd' ?_ x ψ hψ
  rw [hm]
  exact Nat.le_self_pow (by omega) _

private theorem inl_sparsity (η : Type*) [Fintype η] [DecidableEq η]
    (hw : ∀ j, (G j).weight ≤ w) (hδ : ∀ i, #{j | i ∈ (G j).support} ≤ δ) :
    let B := fun j => (GenPauli.inl (G j) : Pauli (ι ⊕ η))
    (∀ j, (B j).weight ≤ w) ∧ (∀ i, #{j | i ∈ (B j).support} ≤ δ) := by
  intro B
  constructor
  · intro j
    change (GenPauli.inl (G j) : Pauli (ι ⊕ η)).support.card ≤ _
    rw [support_inl]
    exact card_image_le.trans (hw j)
  · intro i
    cases i with
    | inl i => simpa [B, support_inl] using hδ i
    | inr j => simp [B, support_inl]

variable [DecidableEq κ]

/-- **Full collision kernel with discarded workspace.** Individual
outcomes may be inconsistent with redundant checks. Only the nonempty
sectors must carry the full protected dimension. -/
theorem IsGeneratedBy.data_syndrome_collision (hG : S.IsGeneratedBy G)
    (hw : ∀ j, (G j).weight ≤ w) (hδ : ∀ i, #{j | i ∈ (G j).support} ≤ δ)
    (h : QCode.Spread U s t) (hd : S.DistGE (s + 1))
    (hp : 6 * (1 + s * δ * (t * w - 1)) ≤ 2 ^ p) (x : ι ⊕ η → F2) :
    let D := 1 + s * δ * (t * w - 1)
    let B := fun j => (GenPauli.inl (G j) : Pauli (ι ⊕ η))
    let F j := disturbingInputs h.unitary (B j)
    (∀ j, (F j).card ≤ t * w) ∧
      CollisionBound (syndromeMass B (QCode.prepared U x))
        (fun y z => ((diffSites F y z).card : ℝ) / D) (2 ^ S.numLogical) (3 * D * p) := by
  intro D B F
  have hB : (S.withWorkspace η).IsGeneratedBy B := hG.withWorkspace
  obtain ⟨hw', hδ'⟩ := inl_sparsity η hw hδ
  rw [← Nat.cast_ofNat (R := ℝ) (n := 2), ← Nat.cast_pow]
  refine hB.syndrome_collision_of_logicalDimensionGE hw' hδ' h ?_ hp x
  intro y hy
  unfold B at hy ⊢
  rw [syndromeSpace_inl] at hy ⊢
  have hn : syndromeSpace G y ≠ ⊥ := by
    intro he
    apply hy
    refine eq_bot_iff.2 fun v hv => (Submodule.mem_bot ℂ).2 ?_
    funext z
    have hs := hv (fun j => z (.inr j))
    rw [he, Submodule.mem_bot] at hs
    have hz : Sum.elim (fun i => z (.inl i)) (fun j => z (.inr j)) = z := by
      funext a
      cases a <;> rfl
    simpa only [hz, Pi.zero_apply] using congrFun hs (fun i => z (.inl i))
  obtain ⟨hm, hd'⟩ := hG.sector_parameters hd y hn
  rw [← hm]
  exact ⟨_, (syndromeSpace G y).logicalDimensionGE_withWorkspace, hd'.commute_withWorkspace⟩

/-- **Mean and exponential low-energy tail including arbitrary workspace.**
Only a factor logarithmic in the forward spread enters the energy cost. -/
theorem IsGeneratedBy.data_energy_converse (hG : S.IsGeneratedBy G)
    (hw : ∀ j, (G j).weight ≤ w) (hδ : ∀ i, #{j | i ∈ (G j).support} ≤ δ)
    (h : QCode.Spread U s t) (hd : S.DistGE (s + 1))
    (hp : 6 * (1 + s * δ * (t * w - 1)) ≤ 2 ^ p)
    (x : ι ⊕ η → F2) (z : κ → F2) :
    let D := 1 + s * δ * (t * w - 1)
    let B := fun j => (GenPauli.inl (G j) : Pauli (ι ⊕ η))
    S.numLogical * Real.log 2 ≤ 6 * (p : ℝ) * (t * w : ℕ) *
      checkEnergy B (QCode.prepared U x) z ∧
      ∀ r b : ℕ, 3 * p * (D * r + 3 * (t * w) * b) ≤ S.numLogical →
        2 ^ r * syndromeBallMass B (QCode.prepared U x) z b ≤ 1 := by
  intro D B
  obtain ⟨hf, hk⟩ := hG.data_syndrome_collision hw hδ h hd hp x
  have hB : (S.withWorkspace η).IsGeneratedBy B := hG.withWorkspace
  have h1 := sum_syndromeMass hB.isHermitian hB.commute (QCode.prepared U x)
  rw [QCode.norm_prepared h.unitary, one_pow] at h1
  exact hk.hamming (syndromeMass_nonneg _ _) h1 (by omega) (p_pos s t w δ hp) hf z

/-- **Distance forces energy even for a single logical qubit.**
The two overlap graphs have respective closed neighborhood sizes `D`
on input observations and `M` on checks. Only a logarithm of `M`
enters the mean and the admissible radius of the tail. -/
theorem IsGeneratedBy.data_distance_energy (hG : S.IsGeneratedBy G)
    (hw : ∀ j, (G j).weight ≤ w) (hδ : ∀ i, #{j | i ∈ (G j).support} ≤ δ)
    (h : QCode.Spread U s t) {ℓ : ℕ} (hd : S.DistGE (s * ℓ + 1))
    (hk : 0 < S.numLogical) (hp : 8 * (1 + t * w * (s * δ - 1)) ≤ 2 ^ p)
    (x : ι ⊕ η → F2) (z : κ → F2) :
    let D := 1 + s * δ * (t * w - 1)
    let M := 1 + t * w * (s * δ - 1)
    let B := fun j => (GenPauli.inl (G j) : Pauli (ι ⊕ η))
    let φ := QCode.prepared U x
    (ℓ : ℝ) ≤ 112 * (D : ℝ) * p * checkEnergy B φ z ∧
      ∀ r b : ℕ, 168 * D * p * (M * r + b) ≤ ℓ →
        2 ^ r * syndromeBallMass B φ z b ≤ 1 := by
  intro D M B φ
  have hD : 0 < D := by unfold D; omega
  have hM : 0 < M := by unfold M; omega
  have hB : (S.withWorkspace η).IsGeneratedBy B := hG.withWorkspace
  obtain ⟨hw', hδ'⟩ := inl_sparsity η hw hδ
  obtain ⟨N, hi, hn, _, ha⟩ := hB.syndrome_localAvoidance hw' hδ' h x z
  have h0 : ∑ y, syndromeMass B φ y = 1 := by
    rw [sum_syndromeMass hB.isHermitian hB.commute, QCode.norm_prepared h.unitary, one_pow]
  have hmax (y : κ → F2) : 2 ^ ℓ * syndromeMass B φ y ^ (56 * D) ≤ 1 := by
    have he := hG.exp_mul_data_syndromeMass_le hw hδ h hd hk x y
    have hb := pow_le_one₀ (mul_nonneg (Real.exp_pos _).le (syndromeMass_nonneg _ _ _))
      he (n := 56 * D)
    rw [mul_pow, ← Real.exp_natCast_mul] at hb
    refine le_trans ?_ hb
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (syndromeMass_nonneg _ _ _) _)
    rw [show (2 : ℝ) ^ ℓ = Real.exp (ℓ * Real.log 2) by
      rw [Real.exp_natCast_mul, Real.exp_log (by norm_num)], Real.exp_le_exp]
    change _ ≤ ((56 * D : ℕ) : ℝ) * ((ℓ : ℝ) / (80 * D))
    push_cast
    field_simp
    linarith [mul_le_mul_of_nonneg_right Real.log_two_lt_d9.le (Nat.cast_nonneg (α := ℝ) ℓ)]
  have hcard : Fintype.card F2 ≤ 2 := by simp [F2, ZMod.card]
  constructor
  · have he := ha.bits_le_mean hcard (syndromeMass_nonneg _ _) h0 hM hn hmax hp
    unfold checkEnergy
    push_cast at he
    linarith
  · intro r b hr
    exact ha.mul_hammingBall_le_of_bits hcard (syndromeMass_nonneg _ _) h0 hM hn hi
      (by positivity : 0 < 56 * D) hmax hp r b (by rwa [← mul_assoc 3 56])

end StabCode
