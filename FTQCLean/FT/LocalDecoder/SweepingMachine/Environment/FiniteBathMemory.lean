/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalDecoder.SweepingMachine.Environment.NoncommutingBathMemory

/-!
# The memory with a bath whose couplings do not commute, as a time-ordered circuit

The bath is a finite-dimensional system `ℂ^d` in the state `Ω`. After the system part of the
noise period `(t, k)` (Ising phases and the kick of a classical Gaussian field `x`), the bath
undergoes the unitary `ρ(t, k, τ(b))`, controlled by the signs `τ(b)` of the basis state `b` of
the qubits at the slots of the period (`finitePeriod`). The state of the data qubits is that of
the time-ordered circuit, with the records and the bath traced out (`periodState`), averaged over
the field (`finiteBathState`).

The bath reproduces the vacuum correlations of couplings `f_l` on the words of the circuit
(`RealizesVacuum`): `⟨ρ(w')Ω, ρ(w)Ω⟩` is the vacuum kernel of `f` for every pair of words `w, w'`.
The Weyl operators of the Fock vacuum have these correlations. Such a bath exists for every `f`
(`exists_realizesVacuum`), so the hypothesis is not vacuous. With the field in addition, the
correlations are those of the quasi-free state with `T = 1 + (T − 1)` whose excess `T − 1` has the
covariance of the field (`ncBathState_eq_mean`). For every such bath, `finite_bath_memory` bounds
the trace distance of the decoded state to the encoded state
(`docs/research/baths/noncommuting_bath_proof.md`, with the constant `160` in condition (Q)).

The bath is a finite-dimensional unitary realization of the vacuum (zero-temperature, Gaussian)
correlations, with dephasing couplings only; no bath Hamiltonian is modelled, and a temperature
enters only through the classical field. The couplings are bounded by (Q): `‖f_l‖ ≤ q_v / √160`.

**Scale.** `boxRatio = 128^20` and `boxConst τ` contains `exp(4 (1 + boxRatio³))`, with
`boxRatio³ = 2^420`. So the condition `4 · 2^308 · boxConst τ ≤ e^{A/2}` forces
`A ≳ 2^423 ≈ 10^127`, and then `(1 + P)^(boxRatio³) − 1 ≤ e^{−A}` forces
`q, q_v ≲ e^{−A} / 2^420`: the noise strengths are of order `exp(−10^127)`. The theorem asserts
that a threshold exists; it gives no physical value of it (compare `KickMemory.lean`).
-/

open Finset Matrix MeasureTheory Complex HistoryState WeylDephasing SignedNoise
  BathAmplitudes BathFamilies PeriodAmplitudes
open scoped InnerProductSpace

namespace LocalDecoder.Sweep.Circuit

open Torus Memory Memory.Invariant
open Toric.Extraction (Anc Bits Slot)

variable {L T : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- **A finite-dimensional bath reproducing the vacuum correlations of the couplings `f`** on the
words of the circuit: unitary letters `ρ` on `ℂ^d` and a unit vector `Ω`. -/
def RealizesVacuum (f : Fin T × Slot L → H) {d : ℕ} (ρ : Letter L T → Matrix (Fin d) (Fin d) ℂ)
    (Ω : Fin d → ℂ) : Prop :=
  (∀ a, ρ a ∈ unitary (Matrix (Fin d) (Fin d) ℂ)) ∧ star Ω ⬝ᵥ Ω = 1 ∧
    ∀ w w', IsCanon w → IsCanon w' → vacKernel (letterCoupling f) w w' =
      star (letterEv ρ (MonoidAlgebra.of ℂ _ w') *ᵥ Ω) ⬝ᵥ (letterEv ρ (MonoidAlgebra.of ℂ _ w) *ᵥ Ω)

/-- **Every couplings have a finite-dimensional bath reproducing their vacuum correlations.** -/
theorem exists_realizesVacuum (f : Fin T × Slot L → H) :
    ∃ (d : ℕ) (ρ : Letter L T → Matrix (Fin d) (Fin d) ℂ) (Ω : Fin d → ℂ),
      RealizesVacuum f ρ Ω := by
  obtain ⟨d, ρ, Ω, h1, h2, h3⟩ := exists_realization (letterCoupling f)
  exact ⟨d, ρ, Ω, h1, h2, h3⟩

theorem liftE_one {E n : Type} [DecidableEq E] [DecidableEq n] :
    (liftE (1 : Matrix (n × Unit) (n × Unit) ℂ) : Matrix (n × E) (n × E) ℂ) = 1 := by
  ext ⟨a, e⟩ ⟨b, e'⟩
  unfold liftE
  rw [Matrix.one_apply, Matrix.one_apply, Matrix.one_apply]
  by_cases h : a = b <;> by_cases h' : e = e' <;> simp [h, h']

theorem flat_histU_map {E : Type} [Fintype E] [DecidableEq E]
    (U : Fin T → ℕ → Matrix (Bits L × Unit) (Bits L × Unit) ℂ) (ρ : Letter L T → Matrix E E ℂ)
    (t : Fin T) (k : ℕ) :
    flat ((histU U t k).map (letterEv ρ)) = liftE (U t k) * dressing k fun τ => ρ (t, k, τ) := by
  have hc : ⇑(letterEv ρ) ∘ ⇑(algebraMap ℂ (Hist (Letter L T))) = algebraMap ℂ (Matrix E E ℂ) :=
    funext fun c => AlgHom.commutes _ c
  rw [histU, map_mul_hom, flat_mul, flat_letterMat, Matrix.map_map, hc, flat_map_algebraMap]

variable [NeZero L]

/-- **The state with the vacuum kernel is the state of the time-ordered circuit** with a bath that
reproduces the vacuum correlations. -/
theorem vacState_eq_periodState {B : Type} (M : InvariantMachine 2 B) (ℓ : ℕ) {p : ℝ}
    {F G : Fin T → Finset (Slot L)} (N : (t : Fin T) → InsPeriodNoise L Unit p (F t) (G t))
    (f : Fin T × Slot L → H) (ψ : (Toric.Edge L → F2) → ℂ) {d : ℕ}
    {ρ : Letter L T → Matrix (Fin d) (Fin d) ℂ} {Ω : Fin d → ℂ} (hρ : RealizesVacuum f ρ Ω) :
    vacState M ℓ N f ψ = periodState M ℓ (fun t k => liftE ((N t).U k) *
      dressing k fun τ => ρ (t, k, τ)) (fun t => liftE (N t).D) ψ Ω := by
  have hc : ⇑(letterEv ρ) ∘ ⇑(algebraMap ℂ (Hist (Letter L T))) =
      algebraMap ℂ (Matrix (Fin d) (Fin d) ℂ) := funext fun c => AlgHom.commutes _ c
  have hs : ∀ rs, MSupp letterPer (canon fun t : Fin T => t)
      (symKraus M ℓ (histU fun t => (N t).U) (fun t => (N t).D.map (algebraMap ℂ _)) rs) :=
    fun rs => msupp_symKraus M ℓ (fun t k => msupp_histU _ t k)
      (fun t _ _ => supp_algebraMap _) rs
  rw [vacState, pairHist_congr hs hs fun w w' hw hw' => hρ.2.2 w w' hw hw', pairHist_realized₂]
  have hK : ∀ rs, flat ((symKraus M ℓ (histU fun t => (N t).U)
      (fun t => (N t).D.map (algebraMap ℂ _)) rs).map (letterEv ρ)) =
      periodKraus M ℓ (fun t k => liftE ((N t).U k) * dressing k fun τ => ρ (t, k, τ))
        (fun t => liftE (N t).D) rs := by
    intro rs
    rw [map_symKraus_hom, flat_symKraus]
    congr 1
    · funext t k
      exact flat_histU_map _ ρ t k
    · funext t
      rw [Matrix.map_map, hc, flat_map_algebraMap]
  ext y y'
  simp only [red, periodState, Matrix.sum_apply, vecMulVec_apply, Pi.star_apply]
  refine sum_congr rfl fun q _ => ?_
  rw [realVec_eq, realVec_eq, hK]

variable {J : ℕ}

/-- **The noise period of the finite bath at the field `x`**: the Ising phases and the kick of the
field on the qubits, then the unitary `ρ(t, k, τ(b))` of the bath, controlled by the signs `τ(b)`
of the qubits at the slots of the period. -/
noncomputable def finitePeriod (Jc : Fin T → Slot L → Slot L → ℝ) (K : ScaleWeights L T J)
    (lam δ : ℝ) (x : Var L T J → ℝ) {d : ℕ} (ρ : Letter L T → Matrix (Fin d) (Fin d) ℂ)
    (t : Fin T) (k : ℕ) : Matrix (Bits L × Fin d) (Bits L × Fin d) ℂ :=
  liftE ((dephasingSym (Jc t) t k).map (toField (scaleWeight K lam δ) x)) *
    dressing k fun τ => ρ (t, k, τ)

/-- **The state of the data qubits with the finite bath**: the time-ordered circuit from `ψ ⊗ Ω`,
with the records and the bath traced out, averaged over the field of `gaussian_memory`. -/
noncomputable def finiteBathState {B : Type} (M : InvariantMachine 2 B) (ℓ : ℕ)
    (Jc : Fin T → Slot L → Slot L → ℝ) (K : ScaleWeights L T J) (lam δ : ℝ) {d : ℕ}
    (ρ : Letter L T → Matrix (Fin d) (Fin d) ℂ) (ψ : (Toric.Edge L → F2) → ℂ) (Ω : Fin d → ℂ) :
    Matrix (Toric.Edge L → F2) (Toric.Edge L → F2) ℂ :=
  meanMatrix (fieldLaw L T J) fun x =>
    periodState M ℓ (finitePeriod Jc K lam δ x ρ) (fun _ => 1) ψ Ω

open ScaleWeights in
/-- **The memory with a bath whose couplings do not commute, as a time-ordered circuit**
(`docs/research/baths/noncommuting_bath_proof.md`, Theorem (paper), with `160` in place of `96`).

For every `L ≥ 5000 · 128^19` there is one machine (`planeSweeper m` for the scale `m` of
`exists_scale`, as in `field_kick_memory_scaled`, with at most `2 (log₂ L)²` bits for every site
and latency at most `L`) such that the following holds for every number `T` of rounds.

The noise period `k < 6` of the round `t` acts on the qubits by the Ising phases with couplings
`Jc` and the kick of the field `x` of `gaussian_memory`, then on a bath `ℂ^d` by the unitary
`ρ(t, k, τ(b))`, controlled by the signs of the qubits at the slots of the period
(`finitePeriod`). The bath starts in `Ω`, and `(ρ, Ω)` reproduces the vacuum correlations of
couplings `f_l` (any vectors subject to (Q), hence `‖f_l‖ ≤ q_v / √160`) on the words of the
circuit (`RealizesVacuum`; such a bath exists for
every `f`, `exists_realizesVacuum`). The couplings need not commute: `Im⟨f_l, f_m⟩` is arbitrary.
Assume

* (Q) `160 ∑_m |⟨f_l, f_m⟩| ≤ q_v²` for every location `l`, the sum over all locations;
* (J) `∑_s (|Jc_ls| + |Jc_sl|) + 2η ≤ q²`;
* the conditions of `field_kick_memory` on the constants, with the rate
  `P = (1 + q_v e^{q_v²}) (1 + q)² − 1` in place of `q`: `(1 + P)^(boxRatio³) − 1 ≤ e^{−A}`.

Then the state of the data qubits of the time-ordered circuit, with the records and the bath traced
out and averaged over the field (`finiteBathState`), has trace distance at most
`(#locations + 18 (T + 1) L²) exp(-(A / (2 β^19)) (L / (5000 · 128^20))^κ)`, `κ = log₁₂₈ β`, to
the encoded state.

The field and the vacuum together are the quasi-free bath with `T = 1 + (T − 1)`, the excess
`T − 1` having the covariance of the field (`ncBathState_eq_mean`, `noncommuting_bath_memory`).
Not covered: baths violating (Q); a thermal excess not of the scale form of the field; noise in the
idle period of the data; couplings other than pure dephasing; a bath Hamiltonian.

**Scale.** `boxRatio = 128^20` and `boxConst τ` contains `exp(4 (1 + boxRatio³))`, with
`boxRatio³ = 2^420`. So the condition `4 · 2^308 · boxConst τ ≤ e^{A/2}` forces
`A ≳ 2^423 ≈ 10^127`, and then `(1 + P)^(boxRatio³) − 1 ≤ e^{−A}` forces
`q, q_v ≲ e^{−A} / 2^420`: the noise strengths are of order `exp(−10^127)`. The theorem asserts
that a threshold exists; it gives no physical value of it (compare `KickMemory.lean`). -/
theorem finite_bath_memory {L : ℕ} [NeZero L] (hL : 5000 * 128 ^ 19 ≤ L) :
    ∃ (B : Type) (_ : Fintype B) (M : InvariantMachine 2 B) (ℓ : ℕ),
      Fintype.card B ≤ 2 ^ (2 * Nat.log 2 L ^ 2) ∧ ℓ ≤ L ∧
      ∀ (T J : ℕ) (K : ScaleWeights L T J) {lam lam₀ δ θ R η A β τ q qv : ℝ},
        θ ^ 2 = (128 : ℝ) ^ (-δ) → 0 < θ → θ < 1 → 0 ≤ lam → lam ≤ lam₀ → 0 ≤ R →
        lam₀ * R / (1 - θ) ≤ η → 0 ≤ A → 1 < β → β ^ 20 ≤ 2 → β * θ ^ 2 ≤ 1 →
        2 * (A + 92 + 42 / (β - 1)) ≤ R ^ 2 → 0 < τ → τ ≤ 1 → 0 ≤ q → 0 ≤ qv →
        ((1 + qv * Real.exp (qv ^ 2)) * (1 + q) ^ 2) ^ (boxRatio ^ 3) - 1 ≤ Real.exp (-A) →
        4 * 2 ^ 308 * boxConst τ ≤ Real.exp (A / 2) →
        ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (f : Fin T × Slot L → H),
        (∀ l, 160 * ∑ m, ‖⟪f l, f m⟫_ℂ‖ ≤ qv ^ 2) →
        ∀ (Jc : Fin T → Slot L → Slot L → ℝ),
        (∀ t l, ∑ s, (|Jc t l s| + |Jc t s l|) + 2 * η ≤ q ^ 2) →
        ∀ {d : ℕ} (ρ : Letter L T → Matrix (Fin d) (Fin d) ℂ) (Ω : Fin d → ℂ),
        RealizesVacuum f ρ Ω →
        ∀ ψ ∈ (toricCode L (le_trans (by norm_num) hL)).toStabCode.codeSpace,
        star ψ ⬝ᵥ ψ = 1 →
        traceDistance (vecMulVec ψ (star ψ)) (finiteBathState M ℓ Jc K lam δ ρ ψ Ω) ≤
          (Fintype.card (Fin T × Slot L) + 18 * ((T + 1) * (L : ℝ) ^ 2)) *
            Real.exp (-(A / (2 * β ^ 19)) *
              ((L : ℝ) / (5000 * 128 ^ 20)) ^ Real.logb 128 β) := by
  obtain ⟨Kt, m, hm, h5000, hK, hX⟩ := exists_scale hL
  refine ⟨PlaneState m, inferInstance, planeSweeper m, 2000 * 128 ^ m + 30,
    card_planeState_le h5000, by have := Nat.one_le_pow m 128 (by norm_num); omega,
    fun T J K lam lam₀ δ θ R η A β τ q qv hθ hθ0 hθ1 hlam hlam₀ hR0 hη hA hβ hβ20 hθβ hR hτ0 hτ1
      hq hqv0 hqA hC H _ _ f hf Jc hJ d ρ Ω hρ ψ hψ hψ1 => ?_⟩
  unfold finiteBathState
  have h2 : 2 ≤ L := le_trans (by norm_num) hL
  have hr : qv ≤ qv * Real.exp (qv ^ 2) :=
    le_mul_of_one_le_right hqv0 (Real.one_le_exp (sq_nonneg _))
  have hr0 : 0 ≤ qv * Real.exp (qv ^ 2) := mul_nonneg hqv0 (Real.exp_pos _).le
  have hPq := rate_ge hq hr hr0
  have hP0 : 0 ≤ (1 + qv * Real.exp (qv ^ 2)) * (1 + q) * (1 + q) - 1 := hq.trans hPq.1
  have hPA : (1 + ((1 + qv * Real.exp (qv ^ 2)) * (1 + q) * (1 + q) - 1)) ^ (boxRatio ^ 3) - 1 ≤
      Real.exp (-A) := by
    rw [show 1 + ((1 + qv * Real.exp (qv ^ 2)) * (1 + q) * (1 + q) - 1) =
      (1 + qv * Real.exp (qv ^ 2)) * (1 + q) ^ 2 by ring]
    exact hqA
  have hP1 : (1 + qv * Real.exp (qv ^ 2)) * (1 + q) * (1 + q) - 1 ≤ 1 :=
    le_one_of_pow_le (pow_ne_zero _ (pow_ne_zero _ (by norm_num))) hP0 hA hPA
  have hq1 : q ≤ 1 := hPq.1.trans hP1
  have hqv1 : qv ≤ 1 := hPq.2.trans hP1
  have hη0 : 0 ≤ η := (div_nonneg (mul_nonneg (hlam.trans hlam₀) hR0) (by linarith)).trans hη
  have hN : ∀ x t, ∃ N : ForcedPeriodNoise L Unit q (K.forcedSlots lam δ η x t),
      N.U = (dephasingRound (fun s => K.field lam δ (t, s) x) (Jc t)
        (K.forcedSlots lam δ η x t)).U ∧
      N.D = (dephasingRound (fun s => K.field lam δ (t, s) x) (Jc t)
        (K.forcedSlots lam δ η x t)).D := fun x t =>
    KickPairRound.exists_forcedPeriodNoise _ (fun s s' => by
      unfold isingBound; split_ifs <;> simp [abs_nonneg]) hq hq1 fun l =>
      (sum_isingBound_le hη0 (fun s hs => not_lt.1 fun h => hs (by simp [forcedSlots, h])) l).trans
        (hJ t l)
  choose N hNU hND using hN
  have hU : ∀ x t k, ((N x t).toIns).U k =
      (dephasingSym (Jc t) t k).map (toField (scaleWeight K lam δ) x) := fun x t k => by
    change (N x t).U k = _
    rw [hNU, dephasingU_eq, map_dephasingSym]
    simp only [field_scaleWeight]
  have hD : ∀ x t, ((N x t).toIns).D = 1 := fun x t => by
    change (N x t).D = 1
    rw [hND, dephasingD_eq]
  have he : ∀ x, periodState (planeSweeper m) (2000 * 128 ^ m + 30)
      (finitePeriod Jc K lam δ x ρ) (fun _ => 1) ψ Ω =
      vacState (planeSweeper m) (2000 * 128 ^ m + 30) (fun t => (N x t).toIns) f ψ := fun x => by
    have hU' : (fun t k => liftE (((N x t).toIns).U k) * dressing k fun τ => ρ (t, k, τ)) =
        finitePeriod Jc K lam δ x ρ := funext fun t => funext fun k => by
      rw [finitePeriod, hU x t k]
    have hD' : (fun t => (liftE ((N x t).toIns).D :
        Matrix ((Toric.Edge L → F2) × Fin d) ((Toric.Edge L → F2) × Fin d) ℂ)) = fun _ => 1 :=
      funext fun t => by rw [hD x t, liftE_one]
    rw [vacState_eq_periodState _ _ _ f ψ hρ, hU', hD']
  have hmeas : ∀ i j, Measurable fun x => periodState (planeSweeper m) (2000 * 128 ^ m + 30)
      (finitePeriod Jc K lam δ x ρ) (fun _ => 1) ψ Ω i j := fun i j => by
    have e : (fun x => periodState (planeSweeper m) (2000 * 128 ^ m + 30)
        (finitePeriod Jc K lam δ x ρ) (fun _ => 1) ψ Ω i j) =
        fun x => kickedVacState (planeSweeper m) (2000 * 128 ^ m + 30) f Jc K lam δ ψ x i j :=
      funext fun x => by
        rw [he x, kickedVacState_eq _ _ f Jc K lam δ ψ x _ (hU x) (hD x)]
    rw [e]
    exact measurable_kickedVacState _ _ f Jc K lam δ ψ i j
  have hmean := field_state_memory_mean K (Kt := Kt) hθ hθ0 hθ1 hlam hlam₀ hR0 hη hA hβ hβ20
    hθβ hR hτ0 hτ1 hP0 hPA hC hψ1
    (fun x => periodState (planeSweeper m) (2000 * 128 ^ m + 30)
      (finitePeriod Jc K lam δ x ρ) (fun _ => 1) ψ Ω)
    (fun x => by
      obtain ⟨d', u, hu, hn⟩ := vacState_pairs (planeSweeper m) (2000 * 128 ^ m + 30)
        (fun t => (N x t).toIns) f ψ hψ1
      exact ⟨_, inferInstance, u, (he x).trans hu, hn⟩)
    (fun x D hF => by
      rw [he x]
      exact traceDistance_vacState_le h2 hm h5000 hK hq D hF (N x) f hqv0 hqv1 hf hψ hψ1)
    (fun i j => (hmeas i j).aestronglyMeasurable)
  exact hmean.trans (bound_arith (Nat.cast_nonneg _) (by positivity) hA hβ
    (pow_scale_ge hβ (by positivity) hX))

end LocalDecoder.Sweep.Circuit
