/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.CircuitTV.GenericTheta

/-!
# A circuit-level threshold for every LDPC code family

Let `sh m` be a family of fixed check schedules of CSS codes with the same number `W` of slots per
check, every qubit in at most `cX` `X`-check slots and `cZ` `Z`-check slots, and distances
`D m ≥ 1`. If the number of fault mechanisms of the `(T m + 1)`-round memory is subexponential in
the distance, that is `|faults m| σ^(D m) → 0` for every `σ < 1`, then below the uniform threshold
`(2 e Δ)⁻²` the minimum-weight decoder reaches the Born law on every code input up to an error that
tends to zero along the family.

The proof takes `N = ⌊(D - 1)/c⌋ + 1` with `c = max(1, ⌊W/2⌋)` in the generic threshold
(`ofSched_threshold`), bounds `(2 e Δ)^N p^⌈N/2⌉` by `(2 e Δ √p)^N`, and uses `D ≤ c N` to compare
with `σ^D` for `σ = (2 e Δ √p)^(1/c)`.

## Main results

* `TVExtraction.ofSched_family_threshold`, `TVExtraction.ofSchedX_family_threshold`.
* `TVExtraction.ofSched_forgets`: conversely, at fixed distance and `0 < p < 1`, the decoded error
  of every decoder tends to `1/2` as the number of rounds grows.
-/

open Finset Matrix FlatCircuit ComposableFT CSSExtraction Filter Topology

namespace TVExtraction

/-- `p^⌈N/2⌉ ≤ (√p)^N` for `0 ≤ p ≤ 1`. -/
theorem pow_ceil_half_le_sqrt_pow {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (N : ℕ) :
    p ^ ((N + 1) / 2) ≤ Real.sqrt p ^ N := by
  have hs0 : 0 ≤ Real.sqrt p := Real.sqrt_nonneg p
  have hs1 : Real.sqrt p ≤ 1 := Real.sqrt_le_one.2 hp1
  calc p ^ ((N + 1) / 2) = Real.sqrt p ^ (2 * ((N + 1) / 2)) := by
        rw [pow_mul, Real.sq_sqrt hp0]
    _ ≤ Real.sqrt p ^ N := pow_le_pow_of_le_one hs0 hs1 (by omega)

/-- `D ≤ c (⌊(D - 1)/c⌋ + 1)` for `c ≥ 1`. -/
theorem le_mul_div_succ {D c : ℕ} (hc : 1 ≤ c) : D ≤ c * ((D - 1) / c + 1) := by
  have h := Nat.lt_div_mul_add (a := D - 1) (b := c) (by omega)
  rw [Nat.mul_comm, Nat.add_mul, Nat.one_mul]
  omega

/-- `(⌊(D - 1)/c⌋ + 1 - 1) c < D` for `D ≥ 1`. -/
theorem div_succ_sub_mul_lt {D c : ℕ} (hD : 1 ≤ D) : ((D - 1) / c + 1 - 1) * c < D := by
  rw [Nat.add_sub_cancel]
  exact (Nat.div_mul_le_self _ _).trans_lt (by omega)

/-- `ρ^N ≤ σ^D` for `σ = ρ^(1/c)`, `0 ≤ ρ ≤ 1` and `D ≤ c N`. -/
theorem pow_le_rpow_pow {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) {c N D : ℕ} (hc : 1 ≤ c)
    (hD : D ≤ c * N) : ρ ^ N ≤ (ρ ^ ((c : ℝ)⁻¹)) ^ D := by
  have hσ0 : 0 ≤ ρ ^ ((c : ℝ)⁻¹) := Real.rpow_nonneg hρ0 _
  have hσ1 : ρ ^ ((c : ℝ)⁻¹) ≤ 1 := Real.rpow_le_one hρ0 hρ1 (by positivity)
  calc ρ ^ N = ((ρ ^ ((c : ℝ)⁻¹)) ^ c) ^ N := by
        rw [Real.rpow_inv_natCast_pow hρ0 (by omega)]
    _ = (ρ ^ ((c : ℝ)⁻¹)) ^ (c * N) := by rw [pow_mul]
    _ ≤ (ρ ^ ((c : ℝ)⁻¹)) ^ D := pow_le_pow_of_le_one hσ0 hσ1 hD

/-- **A circuit-level threshold for every LDPC code family.** Let `sh m` be a family of fixed check
schedules with orthogonal checks, `W` slots per check and every qubit in at most `cX` `X`-check
slots and `cZ` `Z`-check slots, and let `zL m` be a `Z`-logical commuting with the `X`-checks such
that every `x` commuting with the `Z`-checks and with odd overlap with `zL m` has weight at least
`D m ≥ 1`. If the number of fault mechanisms of the `(T m + 1)`-round `Z`-memory times `σ^(D m)`
tends to zero for every `σ ∈ [0, 1)`, then there are reference syndromes `d₀ m` such that for every
`p` below the threshold `(2 e Δ)⁻²` and every `ε > 0`, for all large `m`, the minimum-weight decoder
reaches the Born law within `ε` on every input stabilized by the `Z`-checks under every
local-stochastic noise of strength `p`. -/
theorem ofSched_family_threshold {V : ℕ → Type} [∀ m, DecidableEq (V m)] [∀ m, Fintype (V m)]
    (sh : ∀ m, Sched (V m)) (T : ℕ → ℕ) (zL : ∀ m, V m → F2)
    (horth : ∀ m a b, (sh m).hX a ⬝ᵥ (sh m).hZ b = 0) (hzL : ∀ m a, (sh m).hX a ⬝ᵥ zL m = 0)
    (D : ℕ → ℕ) (hD1 : ∀ m, 1 ≤ D m)
    (hD : ∀ m, ∀ x : V m → F2, (∀ b, (sh m).hZ b ⬝ᵥ x = 0) → zL m ⬝ᵥ x ≠ 0 →
      D m ≤ hammingNorm x)
    {W cX cZ : ℕ} (hW : ∀ m, (sh m).W = W)
    (hX : ∀ m q, (Finset.univ.filter fun p : Fin (sh m).nX × Fin (sh m).W =>
      (sh m).sX p.1 p.2 = some q).card ≤ cX)
    (hZ : ∀ m q, (Finset.univ.filter fun p : Fin (sh m).nZ × Fin (sh m).W =>
      (sh m).sZ p.1 p.2 = some q).card ≤ cZ)
    (hgrowth : ∀ σ : ℝ, 0 ≤ σ → σ < 1 → Tendsto (fun m =>
      (Fintype.card (Mech (V m) (sh m).nX (sh m).nZ (sh m).W (T m)) : ℝ) * σ ^ D m)
      atTop (𝓝 0)) :
    ∃ d₀ : ∀ m, Fin (T m + 2) × Fin (sh m).nZ → F2,
      ∀ {p : ℝ}, 0 ≤ p → p < ((2 * Real.exp 1 * (memDelta W cX cZ : ℝ)) ^ 2)⁻¹ →
        ∀ ε > 0, ∀ᶠ m in atTop,
          ∀ {ψ : (Qb (V m) (sh m) (T m) → F2) → ℂ},
            ψ ∈ (stateCodeB (S := sh m) (T := T m) ⊥ (zSpan (sh m))
              (zSpan_le_dual_bot (sh m))).codeSpace →
            star ψ ⬝ᵥ ψ = 1 →
            ∀ {wt : Finset (Mech (V m) (sh m).nX (sh m).nZ (sh m).W (T m)) → ℝ},
              IsLocalStochastic wt (fun _ => p) →
              tvDist (mixedDecodedOutLaw (circT (TSched.ofSched (sh m) (T m)))
                  (detectorsTM (TSched.ofSched (sh m) (T m)) ∅ fun _ : Unit => obsRow (zL m))
                  (faultModelT (TSched.ofSched (sh m) (T m)))
                  (memDemTM (TSched.ofSched (sh m) (T m)) ∅
                    fun _ : Unit => obsRow (zL m)).minWeightDecoder (d₀ m)
                  (vecMulVec ψ (star ψ)) wt)
                (liftIdeal (zBornLaw (fun _ : Unit => dataZ (S := sh m) (T := T m) (zL m)) ψ)) ≤
                ε := by
  set c : ℕ := max 1 (W / 2) with hc
  have hc1 : 1 ≤ c := le_max_left _ _
  set N : ℕ → ℕ := fun m => (D m - 1) / c + 1 with hNdef
  have hN : ∀ m, (N m - 1) * max 1 ((sh m).W / 2) < D m := by
    intro m
    rw [hW m]
    exact div_succ_sub_mul_lt (hD1 m)
  have hthr := fun m => ofSched_threshold (sh m) (T m) (zL m) (horth m) (hzL m) (hD m) (hX m)
    (hZ m) (N := N m) (Nat.le_add_left 1 _) (hN m)
  choose d₀ hd₀ using hthr
  refine ⟨d₀, fun {p} hp0 hp ε hε => ?_⟩
  have hp1 : p ≤ 1 := hp.le.trans (threshold_le_one_memDelta _ _ _)
  have hΔ : (0 : ℝ) < memDelta W cX cZ := by exact_mod_cast one_le_memDelta W cX cZ
  have h1r := one_sub_sqrt_pos_memDelta hp0 hp
  set A : ℝ := 2 * Real.exp 1 * (memDelta W cX cZ : ℝ) with hA
  have hA0 : 0 < A := by positivity
  set ρ : ℝ := A * Real.sqrt p with hρ
  have hρ0 : 0 ≤ ρ := mul_nonneg hA0.le (Real.sqrt_nonneg p)
  have hρ1 : ρ < 1 := by linarith
  set σ : ℝ := ρ ^ ((c : ℝ)⁻¹) with hσ
  have hσ0 : 0 ≤ σ := Real.rpow_nonneg hρ0 _
  have hσ1 : σ < 1 := Real.rpow_lt_one hρ0 hρ1 (by positivity)
  set K : ℝ := (1 + A) / (Real.exp 1 * (memDelta W cX cZ : ℝ) * (1 - ρ)) with hK
  have hK0 : 0 ≤ K := by positivity
  have hlim := (hgrowth σ hσ0 hσ1).const_mul K
  rw [mul_zero] at hlim
  filter_upwards [(tendsto_order.1 hlim).2 ε hε] with m hm
  intro ψ hψ hnorm wt hw
  have hpm : p < ((2 * Real.exp 1 * (memDelta (sh m).W cX cZ : ℝ)) ^ 2)⁻¹ := by
    rw [hW m]; exact hp
  have h := hd₀ m hψ hnorm hw hp0 hpm
  have e : memDelta (sh m).W cX cZ = memDelta W cX cZ := by rw [hW m]
  rw [e] at h
  refine h.trans (le_trans ?_ hm.le)
  set M : ℝ := (Fintype.card (Mech (V m) (sh m).nX (sh m).nZ (sh m).W (T m)) : ℝ) with hM
  have hM0 : 0 ≤ M := Nat.cast_nonneg _
  have hpow : A ^ N m * p ^ ((N m + 1) / 2) ≤ σ ^ D m :=
    calc A ^ N m * p ^ ((N m + 1) / 2) ≤ A ^ N m * Real.sqrt p ^ N m :=
          mul_le_mul_of_nonneg_left (pow_ceil_half_le_sqrt_pow hp0 hp1 _) (by positivity)
      _ = ρ ^ N m := (mul_pow A _ _).symm
      _ ≤ σ ^ D m := pow_le_rpow_pow hρ0 hρ1.le hc1 (le_mul_div_succ hc1)
  have heq : M / (Real.exp 1 * (memDelta W cX cZ : ℝ)) * A ^ N m * p ^ ((N m + 1) / 2) *
      (1 + A) / (1 - ρ) = K * (M * (A ^ N m * p ^ ((N m + 1) / 2))) := by
    rw [hK]
    field_simp
  rw [heq]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow hM0) hK0

/-- **The `X`-basis threshold for every LDPC code family.** The Hadamard dual of
`ofSched_family_threshold`. Let `sh m` be a family of fixed check schedules with orthogonal checks,
`W` slots per check and every qubit in at most `cX` `X`-check slots and `cZ` `Z`-check slots, and
let `zL m` be a `Z`-logical commuting with the `X`-checks such that every `x` commuting with the
`Z`-checks and with odd overlap with `zL m` has weight at least `D m ≥ 1`. If the number of fault
mechanisms of the `(T m + 1)`-round `X`-memory times `σ^(D m)` tends to zero for every `σ ∈ [0, 1)`,
then there are reference syndromes `d₀ m` such that for every `p` below the threshold `(2 e Δ)⁻²`
and every `ε > 0`, for all large `m`, the minimum-weight decoder reaches the Born law within `ε` on
every input stabilized by the conjugated checks under every local-stochastic noise of strength `p`.
-/
theorem ofSchedX_family_threshold {V : ℕ → Type} [∀ m, DecidableEq (V m)] [∀ m, Fintype (V m)]
    (sh : ∀ m, Sched (V m)) (T : ℕ → ℕ) (zL : ∀ m, V m → F2)
    (horth : ∀ m a b, (sh m).hX a ⬝ᵥ (sh m).hZ b = 0) (hzL : ∀ m a, (sh m).hX a ⬝ᵥ zL m = 0)
    (D : ℕ → ℕ) (hD1 : ∀ m, 1 ≤ D m)
    (hD : ∀ m, ∀ x : V m → F2, (∀ b, (sh m).hZ b ⬝ᵥ x = 0) → zL m ⬝ᵥ x ≠ 0 →
      D m ≤ hammingNorm x)
    {W cX cZ : ℕ} (hW : ∀ m, (sh m).W = W)
    (hX : ∀ m q, (Finset.univ.filter fun p : Fin (sh m).nX × Fin (sh m).W =>
      (sh m).sX p.1 p.2 = some q).card ≤ cX)
    (hZ : ∀ m q, (Finset.univ.filter fun p : Fin (sh m).nZ × Fin (sh m).W =>
      (sh m).sZ p.1 p.2 = some q).card ≤ cZ)
    (hgrowth : ∀ σ : ℝ, 0 ≤ σ → σ < 1 → Tendsto (fun m =>
      (Fintype.card (Mech (V m) (sh m).nX (sh m).nZ (sh m).W (T m)) : ℝ) * σ ^ D m)
      atTop (𝓝 0)) :
    ∃ d₀ : ∀ m, Fin (T m + 2) × Fin (sh m).nZ → F2,
      ∀ {p : ℝ}, 0 ≤ p → p < ((2 * Real.exp 1 * (memDelta W cX cZ : ℝ)) ^ 2)⁻¹ →
        ∀ ε > 0, ∀ᶠ m in atTop,
          ∀ {ψ : (Qb (V m) (sh m) (T m) → F2) → ℂ},
            ψ ∈ (stateHCodeB (S := sh m) (T := T m) ⊥ (zSpan (sh m))
              (zSpan_le_dual_bot (sh m))).codeSpace →
            star ψ ⬝ᵥ ψ = 1 →
            ∀ {wt : Finset (Mech (V m) (sh m).nX (sh m).nZ (sh m).W (T m)) → ℝ},
              IsLocalStochastic wt (fun _ => p) →
              tvDist (mixedDecodedOutLaw (circHT (TSched.ofSched (sh m) (T m)))
                  (detectorsHTM (TSched.ofSched (sh m) (T m)) ∅ fun _ : Unit => obsRow (zL m))
                  (faultModelHT (TSched.ofSched (sh m) (T m)))
                  (dem (circHT (TSched.ofSched (sh m) (T m)))
                    (detectorsHTM (TSched.ofSched (sh m) (T m)) ∅ fun _ : Unit => obsRow (zL m))
                    (faultModelHT (TSched.ofSched (sh m) (T m)))).minWeightDecoder (d₀ m)
                  (vecMulVec ψ (star ψ)) wt)
                (liftIdeal (xBornLaw (fun _ : Unit => dataZ (S := sh m) (T := T m) (zL m)) ψ)) ≤
                ε := by
  set c : ℕ := max 1 (W / 2) with hc
  have hc1 : 1 ≤ c := le_max_left _ _
  set N : ℕ → ℕ := fun m => (D m - 1) / c + 1 with hNdef
  have hN : ∀ m, (N m - 1) * max 1 ((sh m).W / 2) < D m := by
    intro m
    rw [hW m]
    exact div_succ_sub_mul_lt (hD1 m)
  have hthr := fun m => ofSchedX_threshold (sh m) (T m) (zL m) (horth m) (hzL m) (hD m) (hX m)
    (hZ m) (N := N m) (Nat.le_add_left 1 _) (hN m) (DistProblem.isMinWeight_minWeightDecoder _)
  choose d₀ hd₀ using hthr
  refine ⟨d₀, fun {p} hp0 hp ε hε => ?_⟩
  have hp1 : p ≤ 1 := hp.le.trans (threshold_le_one_memDelta _ _ _)
  have hΔ : (0 : ℝ) < memDelta W cX cZ := by exact_mod_cast one_le_memDelta W cX cZ
  have h1r := one_sub_sqrt_pos_memDelta hp0 hp
  set A : ℝ := 2 * Real.exp 1 * (memDelta W cX cZ : ℝ) with hA
  have hA0 : 0 < A := by positivity
  set ρ : ℝ := A * Real.sqrt p with hρ
  have hρ0 : 0 ≤ ρ := mul_nonneg hA0.le (Real.sqrt_nonneg p)
  have hρ1 : ρ < 1 := by linarith
  set σ : ℝ := ρ ^ ((c : ℝ)⁻¹) with hσ
  have hσ0 : 0 ≤ σ := Real.rpow_nonneg hρ0 _
  have hσ1 : σ < 1 := Real.rpow_lt_one hρ0 hρ1 (by positivity)
  set K : ℝ := (1 + A) / (Real.exp 1 * (memDelta W cX cZ : ℝ) * (1 - ρ)) with hK
  have hK0 : 0 ≤ K := by positivity
  have hlim := (hgrowth σ hσ0 hσ1).const_mul K
  rw [mul_zero] at hlim
  filter_upwards [(tendsto_order.1 hlim).2 ε hε] with m hm
  intro ψ hψ hnorm wt hw
  have hpm : p < ((2 * Real.exp 1 * (memDelta (sh m).W cX cZ : ℝ)) ^ 2)⁻¹ := by
    rw [hW m]; exact hp
  have h := hd₀ m hψ hnorm hw hp0 hpm
  have e : memDelta (sh m).W cX cZ = memDelta W cX cZ := by rw [hW m]
  rw [e] at h
  refine h.trans (le_trans ?_ hm.le)
  set M : ℝ := (Fintype.card (Mech (V m) (sh m).nX (sh m).nZ (sh m).W (T m)) : ℝ) with hM
  have hM0 : 0 ≤ M := Nat.cast_nonneg _
  have hpow : A ^ N m * p ^ ((N m + 1) / 2) ≤ σ ^ D m :=
    calc A ^ N m * p ^ ((N m + 1) / 2) ≤ A ^ N m * Real.sqrt p ^ N m :=
          mul_le_mul_of_nonneg_left (pow_ceil_half_le_sqrt_pow hp0 hp1 _) (by positivity)
      _ = ρ ^ N m := (mul_pow A _ _).symm
      _ ≤ σ ^ D m := pow_le_rpow_pow hρ0 hρ1.le hc1 (le_mul_div_succ hc1)
  have heq : M / (Real.exp 1 * (memDelta W cX cZ : ℝ)) * A ^ N m * p ^ ((N m + 1) / 2) *
      (1 + A) / (1 - ρ) = K * (M * (A ^ N m * p ^ ((N m + 1) / 2))) := by
    rw [hK]
    field_simp
  rw [heq]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow hM0) hK0

/-- **A fixed code forgets.** For every CSS code with a fixed check schedule and every noise
strength `0 < p < 1`, if `X` commutes with the `Z`-checks and has odd overlap with the `Z`-logical
`zL`, then for every `ε > 0` and all large numbers of rounds `T`, no decoder of the
`(T + 1)`-round `Z`-memory is closer than `1/2 - ε` to the Born law on the logical `|0⟩` input under
location-wise depolarizing noise: idle faults on `X` flip the logical in some round with probability
tending to one, and the decoded outcome becomes a fair coin. -/
theorem ofSched_forgets {V : Type} [DecidableEq V] [Fintype V] (sh : Sched V) (zL : V → F2)
    (horth : ∀ a b, sh.hX a ⬝ᵥ sh.hZ b = 0) (hzL : ∀ a, sh.hX a ⬝ᵥ zL = 0) {X : Finset V}
    (hXZ : ∀ b, sh.hZ b ⬝ᵥ F2.indicator X = 0) (hXo : zL ⬝ᵥ F2.indicator X ≠ 0) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) :
    ∀ ε > 0, ∀ᶠ T in atTop, ∃ d₀ : Fin (T + 2) × Fin sh.nZ → F2,
      ∀ dec : Decoder (memDemTM (TSched.ofSched sh T) ∅ fun _ : Unit => obsRow zL),
        1 / 2 - ε ≤
          tvDist (mixedDecodedOutLaw (circT (TSched.ofSched sh T))
              (detectorsTM (TSched.ofSched sh T) ∅ fun _ : Unit => obsRow zL)
              (faultModelT (TSched.ofSched sh T)) dec d₀
              (vecMulVec (zeroInput (S := sh) (T := T) (zSpan sh) (zSpan_le_dual_bot sh))
                (star (zeroInput (S := sh) (T := T) (zSpan sh) (zSpan_le_dual_bot sh))))
              (depolWeight sh T p))
            (liftIdeal (zBornLaw (fun _ : Unit => dataZ (S := sh) (T := T) zL)
              (zeroInput (S := sh) (T := T) (zSpan sh) (zSpan_le_dual_bot sh)))) := by
  intro ε hε
  have hX1 : 1 ≤ X.card := by
    rcases Nat.eq_zero_or_pos X.card with h | h
    · refine absurd (show zL ⬝ᵥ F2.indicator X = 0 from ?_) hXo
      have e : F2.indicator (∅ : Finset V) = 0 := funext fun i => by simp
      rw [card_eq_zero.1 h, e, dotProduct_zero]
    · exact h
  set a : ℝ := (X.card.choose X.card : ℝ) * ((p / 16) ^ X.card * (1 - p) ^ X.card) with ha
  have ha0 : 0 < a := by
    rw [ha, Nat.choose_self, Nat.cast_one, one_mul]
    exact mul_pos (pow_pos (by linarith) _) (pow_pos (by linarith) _)
  have ha1 : a ≤ 1 := TVChain.choose_mul_depol_le_one (by omega) hp0.le hp1.le
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one (r := 1 - a) (by linarith) (by linarith)
  filter_upwards [(tendsto_order.1 hlim).2 (2 * ε) (by linarith)] with T hT
  have hD : ∀ x : V → F2, (∀ b, sh.hZ b ⬝ᵥ x = 0) → zL ⬝ᵥ x ≠ 0 → 1 ≤ hammingNorm x := by
    intro x _ hx
    refine Nat.one_le_iff_ne_zero.2 fun h0 => hx ?_
    rw [hammingNorm_eq_zero.1 h0, dotProduct_zero]
  obtain ⟨d₀, -, hlow⟩ := ofSched_rounds sh T zL horth hzL hD
    (fun _ => Finset.card_filter_le _ _) (fun _ => Finset.card_filter_le _ _) (N := 1) le_rfl
    (by simp)
    (DistProblem.isMinWeight_minWeightDecoder _)
  refine ⟨d₀, fun dec => le_trans ?_ (hlow dec hXZ hXo (k := X.card) (by omega) le_rfl
    hp0.le hp1.le)⟩
  have hpow : (1 - a) ^ (T + 1) ≤ (1 - a) ^ T := pow_le_pow_of_le_one (by linarith) (by linarith)
    (Nat.le_succ T)
  rw [← ha]
  linarith

end TVExtraction
