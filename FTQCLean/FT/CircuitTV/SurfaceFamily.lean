/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.CircuitTV.GenericFamily
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The rotated surface-code family has a circuit-level threshold

For the `(T + 1)`-round `Z`-memory of the distance-`d` rotated surface code, the circuit distance
is `d` and the number of fault mechanisms is at most `140 (T + 1) (d + 1)^2`. With polynomially many
rounds `T d + 1 ≤ C (d + 1)^k`, the cluster bound `|faults| (2 e Δ)^d p^⌈d/2⌉` tends to zero as
`d → ∞` below the threshold `(2 e Δ)⁻²`, on every code input.

## Main results

* `TVChain.memory_uniform`: one reference syndrome for all `p` below threshold.
* `TVChain.memory_family`: the decoded error tends to zero along the family.
* `TVChain.memory_lifetime`: the memory survives a number of rounds of order `p^(-⌈d/2⌉)`.
* `TVChain.chain_uniform`, `TVChain.chain_family`: the same for lattice surgery with merge windows
  of at least `d` rounds.
* `TVChain.surface_threshold_ge`: the threshold `(2 e Δ)⁻²` with `Δ = 141078` exceeds `10⁻¹²`, so
  `TVChain.memory_family_explicit` and `TVChain.chain_family_explicit` hold for every
  `p ≤ 10⁻¹²`.
-/

open Finset Matrix FlatCircuit ComposableFT CSSExtraction TVExtraction RotRect TVRowCut
open MinWeightConverse FTQCLean.Semantics Filter Topology

namespace TVChain

/-- **One reference syndrome for every noise strength.** For the `(T + 1)`-round `Z`-memory of the
distance-`d` rotated surface code there is one reference syndrome `d₀` for which, on every code
input and for every `p` below threshold, minimum-weight decoding under location-wise depolarizing
noise is within the cluster bound of the Born law. -/
theorem memory_uniform (d T : ℕ) (hd : 1 ≤ d) :
    ∃ d₀ : Fin (T + 2) × Fin (rectSched (chainR d 0) d).nZ → F2,
      ∀ {ψ : (Qb (RQ (chainR d 0) d) (rectSched (chainR d 0) d) T → F2) → ℂ},
        ψ ∈ (patchCode d 0 T).codeSpace → star ψ ⬝ᵥ ψ = 1 →
        ∀ {p : ℝ}, 0 ≤ p → p < ((2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ 2)⁻¹ →
          tvDist (mixedDecodedOutLaw (circT (memSch d T))
              (detectorsTM (memSch d T) (memEs d T) (memWs d T))
              (faultModelT (memSch d T))
              (memDemTM (memSch d T) (memEs d T) (memWs d T)).minWeightDecoder d₀
              (vecMulVec ψ (star ψ)) (depolWeight (rectSched (chainR d 0) d) T p))
            (liftIdeal (zBornLaw (fun o => dataZ (S := rectSched (chainR d 0) d) (T := T)
              (chainLog d 0 o)) ψ)) ≤
            (Fintype.card (Mech (RQ (chainR d 0) d) (rectSched (chainR d 0) d).nX
                (rectSched (chainR d 0) d).nZ 4 T) : ℝ) /
                (Real.exp 1 * (memDelta 4 4 4 : ℝ)) *
              (2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ d * p ^ ((d + 1) / 2) *
                (1 + 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) /
              (1 - 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p) := by
  have hM : Windows 0 T (fun _ => 0) (fun _ => 0) d := fun _ h1 h2 => absurd h2 (by omega)
  have hW := chainW_detCond hd hM ⊥ (fun _ _ _ => mem_dual_bot_chain _)
    (fun _ _ => mem_dual_bot_chain _)
  have hdist := distGE_chainJoint hd hM
  rw [min_self] at hdist
  have e : (fun o => dataZ (S := rectSched (chainR d 0) d) (T := T)
      (dReg (S := memSch d T) (memWs d T o) 0)) =
      fun o => dataZ (chainLog d 0 o) :=
    funext fun o => by rw [dReg_chainW_zero hd hM]
  have hdet : ∀ c ∉ memEs d T, DetCond (S := memSch d T) (patchZ d 0).dual (detRow c) :=
    cut_detCond (patchZ d 0).dual fun b hb _ => by
      rw [LinearCode.dual_dual]; exact Submodule.subset_span ⟨b, hb, rfl⟩
  obtain ⟨d₀, hup, -⟩ := tvR_threshold_depol_rounds (patchZ d 0) (patchZ_le_dual_bot d 0)
    cut_isSub (memEs d T) cut_constAt hdet _
    (fun o => (hW o).1) (fun o => (hW o).2.2) card_sX_le card_sZ_le hd hdist
    (DistProblem.isMinWeight_minWeightDecoder _)
  refine ⟨d₀, fun {ψ} hψ hnorm {p} hp0 hp => ?_⟩
  have hp1 : p ≤ 1 := hp.le.trans RotatedMemory.threshold_le_one
  have h := hup hψ hnorm (isLocalStochastic_depolWeight (S := rectSched (chainR d 0) d) (T := T)
    hp0 hp1) hp0 hp
  rwa [e] at h

/-- **The rotated surface-code family has a circuit-level threshold.** For the distance-`d` rotated
surface codes with `T d + 1 ≤ C (d + 1)^k` rounds, there are reference syndromes `d₀ d` such that
for every `p` below the threshold `(2 e Δ)⁻²` and every `ε > 0`, for all large `d`, minimum-weight
decoding under location-wise depolarizing noise of strength `p` reaches the Born law within `ε` on
every code input. -/
theorem memory_family (T : ℕ → ℕ) {C : ℝ} {k : ℕ}
    (hT : ∀ d, (T d : ℝ) + 1 ≤ C * ((d : ℝ) + 1) ^ k) :
    ∃ d₀ : ∀ d, Fin (T d + 2) × Fin (rectSched (chainR d 0) d).nZ → F2,
      ∀ {p : ℝ}, 0 ≤ p → p < ((2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ 2)⁻¹ →
        ∀ ε > 0, ∀ᶠ d in atTop,
          ∀ {ψ : (Qb (RQ (chainR d 0) d) (rectSched (chainR d 0) d) (T d) → F2) → ℂ},
            ψ ∈ (patchCode d 0 (T d)).codeSpace → star ψ ⬝ᵥ ψ = 1 →
            tvDist (mixedDecodedOutLaw (circT (memSch d (T d)))
                (detectorsTM (memSch d (T d)) (memEs d (T d)) (memWs d (T d)))
                (faultModelT (memSch d (T d)))
                (memDemTM (memSch d (T d)) (memEs d (T d)) (memWs d (T d))).minWeightDecoder
                  (d₀ d)
                (vecMulVec ψ (star ψ)) (depolWeight (rectSched (chainR d 0) d) (T d) p))
              (liftIdeal (zBornLaw (fun o => dataZ (S := rectSched (chainR d 0) d) (T := T d)
                (chainLog d 0 o)) ψ)) ≤ ε := by
  classical
  refine ⟨fun d => if h : 1 ≤ d then (memory_uniform d (T d) h).choose else 0,
    fun {p} hp0 hp ε hε => ?_⟩
  have hΔ : (0 : ℝ) < memDelta 4 4 4 := by exact_mod_cast one_le_memDelta 4 4 4
  have h1r := one_sub_two_e_delta_sqrt_pos hp0 hp
  have hp1 : p ≤ 1 := hp.le.trans RotatedMemory.threshold_le_one
  set A : ℝ := 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) with hA
  have hA0 : 0 < A := by positivity
  set ρ : ℝ := A * Real.sqrt p with hρ
  have hρ0 : 0 ≤ ρ := mul_nonneg hA0.le (Real.sqrt_nonneg p)
  have hρ1 : ρ < 1 := by linarith
  set K : ℝ := (1 + A) / (Real.exp 1 * (memDelta 4 4 4 : ℝ) * (1 - ρ)) with hK
  have hK0 : 0 ≤ K := by positivity
  have hC : 1 ≤ C := by
    have h := hT 0
    have : (0 : ℝ) ≤ (T 0 : ℝ) := Nat.cast_nonneg _
    simp only [Nat.cast_zero, zero_add, one_pow, mul_one] at h
    linarith
  have hlim := (tendsto_pow_const_mul_const_pow_of_abs_lt_one (k + 2)
    (abs_lt.2 ⟨by linarith, hρ1⟩)).const_mul (K * (140 * C * 2 ^ (k + 2)))
  rw [mul_zero] at hlim
  filter_upwards [eventually_ge_atTop 1, (tendsto_order.1 hlim).2 ε hε] with d hd1 hd
  intro ψ hψ hnorm
  simp only [hd1, ↓reduceDIte]
  have h := (memory_uniform d (T d) hd1).choose_spec hψ hnorm hp0 hp
  refine h.trans (le_trans ?_ hd.le)
  set M : ℝ := (Fintype.card (Mech (RQ (chainR d 0) d) (rectSched (chainR d 0) d).nX
    (rectSched (chainR d 0) d).nZ 4 (T d)) : ℝ) with hM
  have hM0 : 0 ≤ M := Nat.cast_nonneg _
  have hMle : M ≤ 140 * ((T d : ℝ) + 1) * ((d : ℝ) + 1) ^ 2 := card_mech_mem_le d (T d)
  have hpow : A ^ d * p ^ ((d + 1) / 2) ≤ ρ ^ d :=
    calc A ^ d * p ^ ((d + 1) / 2) ≤ A ^ d * Real.sqrt p ^ d :=
          mul_le_mul_of_nonneg_left (pow_ceil_half_le_sqrt_pow hp0 hp1 _) (by positivity)
      _ = ρ ^ d := (mul_pow A _ _).symm
  have hd2 : (d : ℝ) + 1 ≤ 2 * d := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd1
    linarith
  have hbound : M * (A ^ d * p ^ ((d + 1) / 2)) ≤
      140 * C * 2 ^ (k + 2) * ((d : ℝ) ^ (k + 2) * ρ ^ d) :=
    calc M * (A ^ d * p ^ ((d + 1) / 2))
        ≤ 140 * ((T d : ℝ) + 1) * ((d : ℝ) + 1) ^ 2 * ρ ^ d :=
          mul_le_mul hMle hpow (by positivity) (by positivity)
      _ ≤ 140 * (C * ((d : ℝ) + 1) ^ k) * ((d : ℝ) + 1) ^ 2 * ρ ^ d := by
          gcongr
          exact hT d
      _ = 140 * C * (((d : ℝ) + 1) ^ (k + 2) * ρ ^ d) := by ring
      _ ≤ 140 * C * ((2 * (d : ℝ)) ^ (k + 2) * ρ ^ d) := by gcongr
      _ = 140 * C * 2 ^ (k + 2) * ((d : ℝ) ^ (k + 2) * ρ ^ d) := by ring
  have heq : M / (Real.exp 1 * (memDelta 4 4 4 : ℝ)) * A ^ d * p ^ ((d + 1) / 2) *
      (1 + A) / (1 - ρ) = K * (M * (A ^ d * p ^ ((d + 1) / 2))) := by
    rw [hK]
    field_simp
  rw [heq, mul_assoc K]
  exact mul_le_mul_of_nonneg_left hbound hK0

/-- **The memory lifetime of the surface code.** For the distance-`d` rotated surface-code
`Z`-memory below threshold and a target error `δ ∈ (0, 1/2)`: with
`K = 140 (d + 1)^2 (2 e Δ)^d (1 + 2 e Δ) / (e Δ (1 - 2 e Δ √p))`, if `(T + 1) K p^⌈d/2⌉ ≤ δ` then
minimum-weight decoding is within `δ` of the Born law on every code input; with
`a = C(d, k) (p/16)^k (1 - p)^k`, `d ≤ 2k ≤ 2d`, if `(T + 1) a ≥ 2δ / (1 - 2δ)` then no decoder is
within `δ` on the logical `|0⟩` input. So the number of rounds the memory survives is of order
`p^(-⌈d/2⌉)`. -/
theorem memory_lifetime (d T : ℕ) (hd : 1 ≤ d) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p < ((2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ 2)⁻¹) {δ : ℝ} (hδ1 : δ < 1 / 2) :
    ∃ d₀ : Fin (T + 2) × Fin (rectSched (chainR d 0) d).nZ → F2,
      (((T : ℝ) + 1) * (140 * ((d : ℝ) + 1) ^ 2 * (2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ d *
          (1 + 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) / (Real.exp 1 * (memDelta 4 4 4 : ℝ) *
            (1 - 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p))) * p ^ ((d + 1) / 2) ≤ δ →
        ∀ {ψ : (Qb (RQ (chainR d 0) d) (rectSched (chainR d 0) d) T → F2) → ℂ},
          ψ ∈ (patchCode d 0 T).codeSpace → star ψ ⬝ᵥ ψ = 1 →
          tvDist (mixedDecodedOutLaw (circT (memSch d T))
              (detectorsTM (memSch d T) (memEs d T) (memWs d T))
              (faultModelT (memSch d T))
              (memDemTM (memSch d T) (memEs d T) (memWs d T)).minWeightDecoder d₀
              (vecMulVec ψ (star ψ)) (depolWeight (rectSched (chainR d 0) d) T p))
            (liftIdeal (zBornLaw (fun o => dataZ (S := rectSched (chainR d 0) d) (T := T)
              (chainLog d 0 o)) ψ)) ≤ δ) ∧
      ∀ {k : ℕ}, d ≤ 2 * k → k ≤ d →
        2 * δ / (1 - 2 * δ) ≤
          ((T + 1 : ℕ) : ℝ) * ((d.choose k : ℝ) * ((p / 16) ^ k * (1 - p) ^ k)) →
        ∀ dec : Decoder (memDemTM (memSch d T) (memEs d T) (memWs d T)),
          δ ≤ tvDist (mixedDecodedOutLaw (circT (memSch d T))
              (detectorsTM (memSch d T) (memEs d T) (memWs d T))
              (faultModelT (memSch d T)) dec d₀
              (vecMulVec (zeroInput (S := rectSched (chainR d 0) d) (T := T) (patchZ d 0)
                  (patchZ_le_dual_bot d 0))
                (star (zeroInput (S := rectSched (chainR d 0) d) (T := T) (patchZ d 0)
                  (patchZ_le_dual_bot d 0))))
              (depolWeight (rectSched (chainR d 0) d) T p))
            (liftIdeal (zBornLaw (fun o => dataZ (S := rectSched (chainR d 0) d) (T := T)
              (chainLog d 0 o)) (zeroInput (S := rectSched (chainR d 0) d) (T := T)
                (patchZ d 0) (patchZ_le_dual_bot d 0)))) := by
  have hp1 : p ≤ 1 := hp.le.trans RotatedMemory.threshold_le_one
  have hΔ : (0 : ℝ) < memDelta 4 4 4 := by exact_mod_cast one_le_memDelta 4 4 4
  have h1r := one_sub_two_e_delta_sqrt_pos hp0 hp
  obtain ⟨d₀, hup, hlow⟩ := memory_rounds_linear d T hd hp0 hp1
  refine ⟨d₀, fun hT ψ hψ hnorm => (hup hψ hnorm hp).trans ?_,
    fun {k} hk hkd hx dec => le_trans ?_ (hlow dec hk hkd)⟩
  · refine le_trans ?_ hT
    calc (Fintype.card (Mech (RQ (chainR d 0) d) (rectSched (chainR d 0) d).nX
            (rectSched (chainR d 0) d).nZ 4 T) : ℝ) / (Real.exp 1 * (memDelta 4 4 4 : ℝ)) *
          (2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ d * p ^ ((d + 1) / 2) *
            (1 + 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) /
          (1 - 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p)
        ≤ 140 * ((T : ℝ) + 1) * ((d : ℝ) + 1) ^ 2 / (Real.exp 1 * (memDelta 4 4 4 : ℝ)) *
          (2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ d * p ^ ((d + 1) / 2) *
            (1 + 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) /
          (1 - 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p) := by
          gcongr
          exact card_mech_mem_le d T
      _ = _ := by field_simp
  · have h12 : 0 < 1 - 2 * δ := by linarith
    have hx' := (div_le_iff₀ h12).1 hx
    have ha0 : 0 ≤ ((T + 1 : ℕ) : ℝ) * ((d.choose k : ℝ) * ((p / 16) ^ k * (1 - p) ^ k)) :=
      mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _)
        (mul_nonneg (by positivity) (pow_nonneg (by linarith) k)))
    rw [le_div_iff₀ (by positivity)]
    nlinarith

/-! ### Lattice surgery -/

/-- **One reference syndrome for every noise strength, for lattice surgery.** For the chain
surgery of `k + 1 ≥ 2` distance-`d` rotated surface-code patches with merge windows of at least
`M ≥ 1` rounds there is one reference syndrome `d₀` for which, on every code input and for every
`p` below threshold, minimum-weight decoding is within the cluster bound of the Born law. -/
theorem chain_uniform (d k T : ℕ) (m0 m1 : ℕ → ℕ) (M : ℕ) (hd : 1 ≤ d)
    (hM : Windows k T m0 m1 M) (hM1 : 1 ≤ M) :
    ∃ d₀ : Fin (T + 2) × Fin (rectSched (chainR d k) d).nZ → F2,
      ∀ {ψ : (Qb (RQ (chainR d k) d) (rectSched (chainR d k) d) T → F2) → ℂ},
        ψ ∈ (patchCode d k T).codeSpace → star ψ ⬝ᵥ ψ = 1 →
        ∀ {p : ℝ}, 0 ≤ p → p < ((2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ 2)⁻¹ →
          tvDist (mixedDecodedOutLaw (circT (chainSched d k T m0 m1))
              (detectorsTM (chainSched d k T m0 m1) (chainE d k T m0 m1) (chainW d k T m0 m1))
              (faultModelT (chainSched d k T m0 m1))
              (memDemTM (chainSched d k T m0 m1) (chainE d k T m0 m1)
                (chainW d k T m0 m1)).minWeightDecoder d₀
              (vecMulVec ψ (star ψ)) (depolWeight (rectSched (chainR d k) d) T p))
            (liftIdeal (zBornLaw (fun o => dataZ (S := rectSched (chainR d k) d) (T := T)
              (chainLog d k o)) ψ)) ≤
            (Fintype.card (Mech (RQ (chainR d k) d) (rectSched (chainR d k) d).nX
                (rectSched (chainR d k) d).nZ 4 T) : ℝ) /
                (Real.exp 1 * (memDelta 4 4 4 : ℝ)) *
              (2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ min d M * p ^ ((min d M + 1) / 2) *
                (1 + 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) /
              (1 - 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p) := by
  have hW := chainW_detCond hd hM ⊥ (fun _ _ _ => mem_dual_bot_chain _)
    (fun _ _ => mem_dual_bot_chain _)
  have hdist := distGE_chainJoint hd hM
  have e : (fun o => dataZ (S := rectSched (chainR d k) d) (T := T)
      (dReg (S := chainSched d k T m0 m1) (chainW d k T m0 m1 o) 0)) =
      fun o => dataZ (chainLog d k o) :=
    funext fun o => by rw [dReg_chainW_zero hd hM]
  have hdet : ∀ c ∉ chainE d k T m0 m1, DetCond (S := chainSched d k T m0 m1)
      (patchZ d k).dual (detRow c) :=
    cut_detCond (patchZ d k).dual fun b hb _ => by
      rw [LinearCode.dual_dual]; exact Submodule.subset_span ⟨b, hb, rfl⟩
  obtain ⟨d₀, hup, -⟩ := tvR_threshold_depol_rounds_on (patchZ d k) (patchZ_le_dual_bot d k)
    cut_isSub (chainE d k T m0 m1) cut_constAt hdet _
    (fun o => (hW o).1) (fun o => (hW o).2.2) card_sX_le card_sZ_le (le_min hd hM1) hdist
    (DistProblem.isMinWeight_minWeightDecoder _)
  refine ⟨d₀, fun {ψ} hψ hnorm {p} hp0 hp => ?_⟩
  have hp1 : p ≤ 1 := hp.le.trans RotatedMemory.threshold_le_one
  have h := hup hψ hnorm (isLocalStochastic_depolWeight (S := rectSched (chainR d k) d) (T := T)
    hp0 hp1) hp0 hp
  rwa [e] at h

/-- **Lattice surgery has a circuit-level threshold along the distance family.** For the chain
surgery of `k + 1 ≥ 2` distance-`d` rotated surface-code patches with `T d + 1 ≤ C (d + 1)^j`
rounds and merge windows of at least `M d ≥ d` rounds, there are reference syndromes `d₀ d` such
that for every `p` below the threshold `(2 e Δ)⁻²` and every `ε > 0`, for all large `d`,
minimum-weight decoding under location-wise depolarizing noise of strength `p` reaches the Born law
of the merged and final observables within `ε` on every code input. -/
theorem chain_family (k : ℕ) (T : ℕ → ℕ) (m0 m1 : ℕ → ℕ → ℕ) (M : ℕ → ℕ)
    (hM : ∀ d, Windows k (T d) (m0 d) (m1 d) (M d)) (hMd : ∀ d, d ≤ M d) {C : ℝ} {j : ℕ}
    (hT : ∀ d, (T d : ℝ) + 1 ≤ C * ((d : ℝ) + 1) ^ j) :
    ∃ d₀ : ∀ d, Fin (T d + 2) × Fin (rectSched (chainR d k) d).nZ → F2,
      ∀ {p : ℝ}, 0 ≤ p → p < ((2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ 2)⁻¹ →
        ∀ ε > 0, ∀ᶠ d in atTop,
          ∀ {ψ : (Qb (RQ (chainR d k) d) (rectSched (chainR d k) d) (T d) → F2) → ℂ},
            ψ ∈ (patchCode d k (T d)).codeSpace → star ψ ⬝ᵥ ψ = 1 →
            tvDist (mixedDecodedOutLaw (circT (chainSched d k (T d) (m0 d) (m1 d)))
                (detectorsTM (chainSched d k (T d) (m0 d) (m1 d)) (chainE d k (T d) (m0 d) (m1 d))
                  (chainW d k (T d) (m0 d) (m1 d)))
                (faultModelT (chainSched d k (T d) (m0 d) (m1 d)))
                (memDemTM (chainSched d k (T d) (m0 d) (m1 d)) (chainE d k (T d) (m0 d) (m1 d))
                  (chainW d k (T d) (m0 d) (m1 d))).minWeightDecoder (d₀ d)
                (vecMulVec ψ (star ψ)) (depolWeight (rectSched (chainR d k) d) (T d) p))
              (liftIdeal (zBornLaw (fun o => dataZ (S := rectSched (chainR d k) d) (T := T d)
                (chainLog d k o)) ψ)) ≤ ε := by
  classical
  refine ⟨fun d => if h : 1 ≤ d then (chain_uniform d k (T d) (m0 d) (m1 d) (M d) h (hM d)
    (h.trans (hMd d))).choose else 0, fun {p} hp0 hp ε hε => ?_⟩
  have hΔ : (0 : ℝ) < memDelta 4 4 4 := by exact_mod_cast one_le_memDelta 4 4 4
  have h1r := one_sub_two_e_delta_sqrt_pos hp0 hp
  have hp1 : p ≤ 1 := hp.le.trans RotatedMemory.threshold_le_one
  set A : ℝ := 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) with hA
  have hA0 : 0 < A := by positivity
  set ρ : ℝ := A * Real.sqrt p with hρ
  have hρ0 : 0 ≤ ρ := mul_nonneg hA0.le (Real.sqrt_nonneg p)
  have hρ1 : ρ < 1 := by linarith
  set K : ℝ := (1 + A) / (Real.exp 1 * (memDelta 4 4 4 : ℝ) * (1 - ρ)) with hK
  have hK0 : 0 ≤ K := by positivity
  have hC : 1 ≤ C := by
    have h := hT 0
    have : (0 : ℝ) ≤ (T 0 : ℝ) := Nat.cast_nonneg _
    simp only [Nat.cast_zero, zero_add, one_pow, mul_one] at h
    linarith
  have hlim := (tendsto_pow_const_mul_const_pow_of_abs_lt_one (j + 2)
    (abs_lt.2 ⟨by linarith, hρ1⟩)).const_mul (K * (140 * ((k : ℝ) + 1) * C * 2 ^ (j + 2)))
  rw [mul_zero] at hlim
  filter_upwards [eventually_ge_atTop 1, (tendsto_order.1 hlim).2 ε hε] with d hd1 hd
  intro ψ hψ hnorm
  simp only [hd1, ↓reduceDIte]
  have h := (chain_uniform d k (T d) (m0 d) (m1 d) (M d) hd1 (hM d)
    (hd1.trans (hMd d))).choose_spec hψ hnorm hp0 hp
  generalize (chain_uniform d k (T d) (m0 d) (m1 d) (M d) hd1 (hM d)
    (hd1.trans (hMd d))).choose = d₀' at h ⊢
  rw [min_eq_left (hMd d)] at h
  refine h.trans (le_trans ?_ hd.le)
  set N : ℝ := (Fintype.card (Mech (RQ (chainR d k) d) (rectSched (chainR d k) d).nX
    (rectSched (chainR d k) d).nZ 4 (T d)) : ℝ) with hN
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  have hNle : N ≤ 140 * ((k : ℝ) + 1) * ((T d : ℝ) + 1) * ((d : ℝ) + 1) ^ 2 :=
    card_mech_chainT_le d k (T d)
  have hpow : A ^ d * p ^ ((d + 1) / 2) ≤ ρ ^ d :=
    calc A ^ d * p ^ ((d + 1) / 2) ≤ A ^ d * Real.sqrt p ^ d :=
          mul_le_mul_of_nonneg_left (pow_ceil_half_le_sqrt_pow hp0 hp1 _) (by positivity)
      _ = ρ ^ d := (mul_pow A _ _).symm
  have hd2 : (d : ℝ) + 1 ≤ 2 * d := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd1
    linarith
  have hbound : N * (A ^ d * p ^ ((d + 1) / 2)) ≤
      140 * ((k : ℝ) + 1) * C * 2 ^ (j + 2) * ((d : ℝ) ^ (j + 2) * ρ ^ d) :=
    calc N * (A ^ d * p ^ ((d + 1) / 2))
        ≤ 140 * ((k : ℝ) + 1) * ((T d : ℝ) + 1) * ((d : ℝ) + 1) ^ 2 * ρ ^ d :=
          mul_le_mul hNle hpow (by positivity) (by positivity)
      _ ≤ 140 * ((k : ℝ) + 1) * (C * ((d : ℝ) + 1) ^ j) * ((d : ℝ) + 1) ^ 2 * ρ ^ d := by
          gcongr
          exact hT d
      _ = 140 * ((k : ℝ) + 1) * C * (((d : ℝ) + 1) ^ (j + 2) * ρ ^ d) := by ring
      _ ≤ 140 * ((k : ℝ) + 1) * C * ((2 * (d : ℝ)) ^ (j + 2) * ρ ^ d) := by gcongr
      _ = 140 * ((k : ℝ) + 1) * C * 2 ^ (j + 2) * ((d : ℝ) ^ (j + 2) * ρ ^ d) := by ring
  have heq : N / (Real.exp 1 * (memDelta 4 4 4 : ℝ)) * A ^ d * p ^ ((d + 1) / 2) *
      (1 + A) / (1 - ρ) = K * (N * (A ^ d * p ^ ((d + 1) / 2))) := by
    rw [hK]
    field_simp
  rw [heq, mul_assoc K]
  exact mul_le_mul_of_nonneg_left hbound hK0


/-! ### An explicit threshold -/

/-- **The circuit threshold of the rotated surface code exceeds `10⁻¹²`.** With `Δ = 141078`,
`(2 e Δ)² < 10¹²`. -/
theorem surface_threshold_ge {p : ℝ} (hp : p ≤ 1 / 10 ^ 12) :
    p < ((2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ 2)⁻¹ := by
  have he := Real.exp_one_lt_d9
  have he0 : 0 < Real.exp 1 := Real.exp_pos 1
  rw [SurfaceMemory.memDelta_four]
  have h1 : (2 * Real.exp 1 * ((141078 : ℕ) : ℝ)) ^ 2 < 10 ^ 12 := by
    push_cast
    nlinarith
  refine hp.trans_lt ?_
  rw [one_div]
  exact (inv_lt_inv₀ (by norm_num) (by positivity)).2 h1

/-- **The rotated surface-code family tolerates `p ≤ 10⁻¹²`.** `memory_family` with the explicit
threshold of `surface_threshold_ge`. -/
theorem memory_family_explicit (T : ℕ → ℕ) {C : ℝ} {k : ℕ}
    (hT : ∀ d, (T d : ℝ) + 1 ≤ C * ((d : ℝ) + 1) ^ k) :
    ∃ d₀ : ∀ d, Fin (T d + 2) × Fin (rectSched (chainR d 0) d).nZ → F2,
      ∀ {p : ℝ}, 0 ≤ p → p ≤ 1 / 10 ^ 12 →
        ∀ ε > 0, ∀ᶠ d in atTop,
          ∀ {ψ : (Qb (RQ (chainR d 0) d) (rectSched (chainR d 0) d) (T d) → F2) → ℂ},
            ψ ∈ (patchCode d 0 (T d)).codeSpace → star ψ ⬝ᵥ ψ = 1 →
            tvDist (mixedDecodedOutLaw (circT (memSch d (T d)))
                (detectorsTM (memSch d (T d)) (memEs d (T d)) (memWs d (T d)))
                (faultModelT (memSch d (T d)))
                (memDemTM (memSch d (T d)) (memEs d (T d)) (memWs d (T d))).minWeightDecoder
                  (d₀ d)
                (vecMulVec ψ (star ψ)) (depolWeight (rectSched (chainR d 0) d) (T d) p))
              (liftIdeal (zBornLaw (fun o => dataZ (S := rectSched (chainR d 0) d) (T := T d)
                (chainLog d 0 o)) ψ)) ≤ ε := by
  obtain ⟨d₀, h⟩ := memory_family T hT
  exact ⟨d₀, fun hp0 hp => h hp0 (surface_threshold_ge hp)⟩

/-- **Lattice surgery tolerates `p ≤ 10⁻¹²` along the distance family.** `chain_family` with the
explicit threshold of `surface_threshold_ge`. -/
theorem chain_family_explicit (k : ℕ) (T : ℕ → ℕ) (m0 m1 : ℕ → ℕ → ℕ) (M : ℕ → ℕ)
    (hM : ∀ d, Windows k (T d) (m0 d) (m1 d) (M d)) (hMd : ∀ d, d ≤ M d) {C : ℝ} {j : ℕ}
    (hT : ∀ d, (T d : ℝ) + 1 ≤ C * ((d : ℝ) + 1) ^ j) :
    ∃ d₀ : ∀ d, Fin (T d + 2) × Fin (rectSched (chainR d k) d).nZ → F2,
      ∀ {p : ℝ}, 0 ≤ p → p ≤ 1 / 10 ^ 12 →
        ∀ ε > 0, ∀ᶠ d in atTop,
          ∀ {ψ : (Qb (RQ (chainR d k) d) (rectSched (chainR d k) d) (T d) → F2) → ℂ},
            ψ ∈ (patchCode d k (T d)).codeSpace → star ψ ⬝ᵥ ψ = 1 →
            tvDist (mixedDecodedOutLaw (circT (chainSched d k (T d) (m0 d) (m1 d)))
                (detectorsTM (chainSched d k (T d) (m0 d) (m1 d)) (chainE d k (T d) (m0 d) (m1 d))
                  (chainW d k (T d) (m0 d) (m1 d)))
                (faultModelT (chainSched d k (T d) (m0 d) (m1 d)))
                (memDemTM (chainSched d k (T d) (m0 d) (m1 d)) (chainE d k (T d) (m0 d) (m1 d))
                  (chainW d k (T d) (m0 d) (m1 d))).minWeightDecoder (d₀ d)
                (vecMulVec ψ (star ψ)) (depolWeight (rectSched (chainR d k) d) (T d) p))
              (liftIdeal (zBornLaw (fun o => dataZ (S := rectSched (chainR d k) d) (T := T d)
                (chainLog d k o)) ψ)) ≤ ε := by
  obtain ⟨d₀, h⟩ := chain_family k T m0 m1 M hM hMd hT
  exact ⟨d₀, fun hp0 hp => h hp0 (surface_threshold_ge hp)⟩

end TVChain
