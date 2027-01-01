/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalDecoder.SweepingMachine.Environment.FixedFieldBath
import FTQCLean.FT.LocalDecoder.SweepingMachine.Environment.BathMean
import FTQCLean.FT.LocalDecoder.SweepingMachine.Environment.DephasingBathMemory

/-!
# The memory with a Gaussian bath whose couplings do not commute

The noise period `k < 6` of the round `t` acts on the basis state `b` of the qubits as
`e^{-iθ(b)} W(∑_s z_s(b) f_(t,s))` (`ncPeriod`), with the Weyl operators `W` of a Weyl system and
the Ising phases `θ` of `dephasingSym`; the couplings `f_l` are any vectors subject to (Q), so the
Weyl operators of different periods need not commute. The bath has a quasi-free functional with
the operator `T ⪰ 1`; the excess `T − 1` must have the covariance of the scale field
(condition (T)), so the temperature is not arbitrary. The state of the data qubits with the bath
traced out (`ncBathState`) is the mean over a classical Gaussian field of the states with the
vacuum kernel and coherent kicks of the field (`ncBathState_eq_mean`), by the split
`T = 1 + (T − 1)` (`ThermalSplit.lean`).

This is `docs/research/baths/noncommuting_bath_proof.md`, Theorem (paper), with the constant `160`
in place of `96` in condition (Q). The constants force noise strengths of order `exp(−10^127)`
(see the docstring of `noncommuting_bath_memory`), and no Weyl system with `H ≠ 0` is constructed
in the library.
-/

open Finset Matrix MeasureTheory Complex HistoryState WeylDephasing SignedNoise
  BathAmplitudes BathFamilies PeriodAmplitudes
open scoped InnerProductSpace

namespace LocalDecoder.Sweep.Circuit

open Torus Memory Memory.Invariant
open Toric.Extraction (Anc Bits Slot)

variable {L T : ℕ}

theorem pat_patBits (t : Fin T) (k : ℕ) (b : Bits L) :
    pat (t, k, patBits k b) = dephasingCoeff t k b := by
  funext l
  unfold pat dephasingCoeff
  by_cases h : l.1 = t ∧ stepOf l.2 = k ∧ k < 6
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true h)]
    have hz := abs_zsign l.2 b
    rcases abs_eq (zero_le_one) |>.1 hz with h1 | h1 <;> simp [patBits, h.2.1, h1]
  · rw [ite_eq_right_iff.2 fun h' => absurd h' h, ite_eq_right_iff.2 fun h' => absurd h' h]

/-- The Ising phases of the period `k`, without the field. -/
noncomputable def isingU (Jc : Fin T → Slot L → Slot L → ℝ) (t : Fin T) (k : ℕ) :
    Matrix (Bits L × Unit) (Bits L × Unit) ℂ :=
  diagonal fun q => cexp (-((dephasingPhase (fun _ => 0) (Jc t) k q.1 : ℝ) : ℂ) * I)

section Bath

variable {𝒜 H : Type*} [Ring 𝒜] [Algebra ℂ 𝒜] [StarRing 𝒜] [StarModule ℂ 𝒜]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- **The noise period of a bath with couplings that need not commute**: on the basis state `b`,
the Ising phase `e^{-iθ(b)}` times the Weyl operator of `∑_s z_s(b) f_(t,s)` over the slots of
the period. -/
noncomputable def ncPeriod (S : WeylSystem 𝒜 H) (f : Fin T × Slot L → H)
    (Jc : Fin T → Slot L → Slot L → ℝ) (t : Fin T) (k : ℕ) :
    Matrix (Bits L × Unit) (Bits L × Unit) 𝒜 :=
  diagonal fun q => cexp (-((dephasingPhase (fun _ => 0) (Jc t) k q.1 : ℝ) : ℂ) * I) •
    S.W (comb f (dephasingCoeff t k q.1))

/-- **The state of the data qubits with a bath whose couplings need not commute traced out**,
summed over the records: the circuit `symKraus M ℓ` with the noise periods `ncPeriod` and the
idle period of the data noiseless, applied to `ψ`, with the quasi-free functional `Q` of the
bath. -/
noncomputable def ncBathState {S : WeylSystem 𝒜 H} (Q : QuasiFree S) (f : Fin T × Slot L → H)
    (Jc : Fin T → Slot L → Slot L → ℝ) {B : Type} [NeZero L] (M : InvariantMachine 2 B)
    (ℓ : ℕ) (ψ : (Toric.Edge L → F2) → ℂ) : Matrix (Toric.Edge L → F2) (Toric.Edge L → F2) ℂ :=
  red (WeylDephasing.bathState Q (fun rs => symKraus M ℓ (ncPeriod S f Jc) (fun _ => 1) rs)
    (withBath ψ fun _ => 1))

theorem wordPhase_single (g : Letter L T → H) (a : Letter L T) : wordPhase g [a] = 1 := by
  simp [wordPhase]

omit [StarModule ℂ 𝒜] in
/-- The noise periods of the circuit of histories, evaluated in the bath, are `ncPeriod`. -/
theorem map_histU_weylEv (S : WeylSystem 𝒜 H) (f : Fin T × Slot L → H)
    (Jc : Fin T → Slot L → Slot L → ℝ) (t : Fin T) (k : ℕ) :
    (histU (isingU Jc) t k).map (weylEv S (letterCoupling f)) = ncPeriod S f Jc t k := by
  have hc : ⇑(weylEv S (letterCoupling f)) ∘ ⇑(algebraMap ℂ (Hist (Letter L T))) =
      algebraMap ℂ 𝒜 := funext fun c => AlgHom.commutes _ c
  rw [histU, map_mul_hom, Matrix.map_map, hc, isingU, letterMat,
    diagonal_map (map_zero _), diagonal_map (map_zero _), diagonal_mul_diagonal, ncPeriod]
  congr 1
  funext q
  rw [weylEv_of, FreeMonoid.toList_of, wordPhase_single, one_smul, ← Algebra.smul_def]
  congr 2
  simp [wordSum, letterCoupling, pat_patBits]

end Bath

theorem twist_of {α : Type*} (χ : FreeMonoid α →* ℂ) (w : FreeMonoid α) :
    twist χ (MonoidAlgebra.of ℂ _ w) = χ w • MonoidAlgebra.of ℂ _ w := by
  rw [twist, MonoidAlgebra.lift_of]
  rfl

/-- **The kicks of the field are the twist of the letters**: twisting the circuit of histories by
the character of the field `x` gives the periods `dephasingSym` evaluated at `x`. -/
theorem map_histU_twist {κ : Type*} [Fintype κ] (Jc : Fin T → Slot L → Slot L → ℝ)
    (wt : Fin T × Slot L → κ → ℝ) (x : κ → ℝ) (t : Fin T) (k : ℕ) :
    (histU (isingU Jc) t k).map (twist ((fieldChar wt x).comp signs)) =
      histU (fun t k => (dephasingSym (Jc t) t k).map (toField wt x)) t k := by
  have hc : ⇑(twist ((fieldChar wt x).comp signs)) ∘ ⇑(algebraMap ℂ (Hist (Letter L T))) =
      algebraMap ℂ (Hist (Letter L T)) := funext fun c => AlgHom.commutes _ c
  rw [histU, histU, map_mul_hom, Matrix.map_map, hc, isingU, letterMat, dephasingSym,
    diagonal_map (map_zero _), diagonal_map (map_zero _), diagonal_map (map_zero _),
    diagonal_map (map_zero _), diagonal_mul_diagonal, diagonal_mul_diagonal]
  congr 1
  funext q
  simp only [Function.comp, twist_of, MonoidHom.coe_comp, toField,
    AddMonoidAlgebra.lift_single, smul_eq_mul, signs, FreeMonoid.lift_eval_of, pat_patBits,
    Algebra.smul_def, map_mul, mul_assoc]

section Mean

variable {J : ℕ} [NeZero L] {𝒜 H : Type*} [Ring 𝒜] [Algebra ℂ 𝒜] [StarRing 𝒜]
  [StarModule ℂ 𝒜] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- **The thermal excess of the bath gives the field of `gaussian_memory`** (condition (T) of
`docs/research/baths/noncommuting_bath_proof.md`):
`Re⟨f_l, (T − 1) f_m⟩ / 2 = ∑_{i,c} lam² 128^(-2δi) w_{ilc} w_{imc}`, the covariances of the field
`K.field lam δ`. This is `CouplesAsScaleField` with `T − 1` in place of `T`; the vacuum part `T = 1`
is not a classical field. -/
def ExcessAsScaleField {S : WeylSystem 𝒜 H} (Q : QuasiFree S) (f : Fin T × Slot L → H)
    (K : ScaleWeights L T J) (lam δ : ℝ) : Prop :=
  ∀ l m, ∑ v, scaleWeight K lam δ l v * scaleWeight K lam δ m v =
    (⟪f l, (Q.T - LinearMap.id : H →ₗ[ℂ] H) (f m)⟫_ℂ).re / 2

/-- The state with the vacuum kernel at the field `x`, with the kicks of the field. -/
noncomputable def kickedVacState {B : Type} (M : InvariantMachine 2 B) (ℓ : ℕ)
    (f : Fin T × Slot L → H) (Jc : Fin T → Slot L → Slot L → ℝ) (K : ScaleWeights L T J)
    (lam δ : ℝ) (ψ : (Toric.Edge L → F2) → ℂ) (x : Var L T J → ℝ) :
    Matrix (Toric.Edge L → F2) (Toric.Edge L → F2) ℂ :=
  red (pairHist (vacKernel (letterCoupling f))
    (fun rs => (symKraus M ℓ (histU (isingU Jc)) (fun _ => 1) rs).map
      (twist ((fieldChar (scaleWeight K lam δ) x).comp signs)))
    (fun rs => (symKraus M ℓ (histU (isingU Jc)) (fun _ => 1) rs).map
      (twist ((fieldChar (scaleWeight K lam δ) x).comp signs))) (withBath ψ fun _ => 1))

/-- **The state with the bath traced out is the mean over the field of the states with the
vacuum kernel and the kicks of the field** (`docs/research/baths/noncommuting_bath_proof.md`,
Lemma 2). -/
theorem ncBathState_eq_mean {S : WeylSystem 𝒜 H} (Q : QuasiFree S) (f : Fin T × Slot L → H)
    (Jc : Fin T → Slot L → Slot L → ℝ) {B : Type} (M : InvariantMachine 2 B) (ℓ : ℕ)
    (ψ : (Toric.Edge L → F2) → ℂ) (K : ScaleWeights L T J) {lam δ : ℝ}
    (hT : ExcessAsScaleField Q f K lam δ) :
    ncBathState Q f Jc M ℓ ψ = meanMatrix (fieldLaw L T J)
      (kickedVacState M ℓ f Jc K lam δ ψ) := by
  have hA : (fun rs => symKraus M ℓ (ncPeriod S f Jc) (fun _ => (1 : Matrix _ _ 𝒜)) rs) =
      fun rs => (symKraus M ℓ (histU (isingU Jc)) (fun _ => 1) rs).map
        (weylEv S (letterCoupling f)) := by
    funext rs
    rw [map_symKraus_hom]
    congr 1
    · funext t k
      exact (map_histU_weylEv S f Jc t k).symm
    · funext t
      exact (Matrix.map_one _ (map_zero _) (map_one _)).symm
  rw [ncBathState, hA, bathState_eq_mean Q (letterCoupling f) f signs (wordSum_eq f)
    (scaleWeight K lam δ) hT (gaussianWhereUsed_scaleWeight K lam δ)]
  rfl

/-- The state with the vacuum kernel and the kicks of the field is the state of the noise
`dephasingSym` evaluated at the field. -/
theorem kickedVacState_eq {B : Type} (M : InvariantMachine 2 B) (ℓ : ℕ) (f : Fin T × Slot L → H)
    (Jc : Fin T → Slot L → Slot L → ℝ) (K : ScaleWeights L T J) (lam δ : ℝ)
    (ψ : (Toric.Edge L → F2) → ℂ) (x : Var L T J → ℝ) {p : ℝ}
    {F G : Fin T → Finset (Slot L)} (N : (t : Fin T) → InsPeriodNoise L Unit p (F t) (G t))
    (hU : ∀ t k, (N t).U k = (dephasingSym (Jc t) t k).map (toField (scaleWeight K lam δ) x))
    (hD : ∀ t, (N t).D = 1) :
    kickedVacState M ℓ f Jc K lam δ ψ x = vacState M ℓ N f ψ := by
  have h : ∀ rs, (symKraus M ℓ (histU (isingU Jc)) (fun _ => 1) rs).map
      (twist ((fieldChar (scaleWeight K lam δ) x).comp signs)) =
      symKraus M ℓ (histU fun t => (N t).U) (fun t => (N t).D.map (algebraMap ℂ _)) rs := by
    intro rs
    rw [map_symKraus_hom]
    congr 1
    · funext t k
      rw [map_histU_twist]
      congr 1
      funext t k
      rw [hU]
    · funext t
      rw [hD, Matrix.map_one _ (map_zero _) (map_one _), Matrix.map_one _ (map_zero _) (map_one _)]
  simp only [kickedVacState, h, vacState]

theorem pairHist_twist {α : Type*} {K' N' M' : Type*} [Fintype K'] [Fintype M']
    (Γ : FreeMonoid α → FreeMonoid α → ℂ) (χ : FreeMonoid α →* ℂ)
    (A A' : K' → Matrix N' M' (Hist α)) (v : M' → ℂ) :
    pairHist Γ (fun k => (A k).map (twist χ)) (fun k => (A' k).map (twist χ)) v =
      pairHist (fun w w' => star (χ w') * χ w * Γ w w') A A' v := by
  unfold pairHist
  refine sum_congr rfl fun k _ => ?_
  ext y y'
  simp only [of_apply, map_apply, gammaForm_twist]

theorem measurable_gammaForm {α X : Type*} [MeasurableSpace X]
    (F : X → FreeMonoid α → FreeMonoid α → ℂ) (hF : ∀ w w', Measurable fun x => F x w w')
    (a' a : Hist α) : Measurable fun x => gammaForm (F x) a' a := by
  unfold gammaForm Finsupp.sum
  exact Finset.measurable_sum _ fun w' _ => Finset.measurable_sum _ fun w _ =>
    (hF w w').const_mul _

theorem continuous_fieldChar {κ Loc : Type*} [Fintype κ] [Fintype Loc] (wt : Loc → κ → ℝ)
    (a : Multiplicative (Loc → ℝ)) : Continuous fun x : κ → ℝ => fieldChar wt x a := by
  change Continuous fun x => cexp (-((∑ l, Multiplicative.toAdd a l * kickField wt x l : ℝ) : ℂ) *
    I)
  unfold kickField
  fun_prop

theorem measurable_pairHist {α X : Type*} [MeasurableSpace X] {K' N' M' : Type*} [Fintype K']
    [Fintype M'] (F : X → FreeMonoid α → FreeMonoid α → ℂ)
    (hF : ∀ w w', Measurable fun x => F x w w') (A A' : K' → Matrix N' M' (Hist α)) (v : M' → ℂ)
    (y y' : N') : Measurable fun x => pairHist (F x) A A' v y y' := by
  simp only [pairHist, Matrix.sum_apply, of_apply]
  exact Finset.measurable_sum _ fun k _ => Finset.measurable_sum _ fun z _ =>
    Finset.measurable_sum _ fun z' _ => (measurable_gammaForm F hF _ _).const_mul _

/-- **The entries of the states at the field `x` are measurable in `x`.** -/
theorem measurable_kickedVacState {B : Type} (M : InvariantMachine 2 B) (ℓ : ℕ)
    (f : Fin T × Slot L → H) (Jc : Fin T → Slot L → Slot L → ℝ) (K : ScaleWeights L T J)
    (lam δ : ℝ) (ψ : (Toric.Edge L → F2) → ℂ) (i j : Toric.Edge L → F2) :
    Measurable fun x => kickedVacState M ℓ f Jc K lam δ ψ x i j := by
  set A := fun rs => symKraus M ℓ (histU (isingU Jc)) (fun _ => 1) rs
  have e : ∀ x, kickedVacState M ℓ f Jc K lam δ ψ x i j = pairHist
      (fun w w' => star ((fieldChar (scaleWeight K lam δ) x).comp signs w') *
        (fieldChar (scaleWeight K lam δ) x).comp signs w * vacKernel (letterCoupling f) w w')
      A A (withBath ψ fun _ => 1) (i, ()) (j, ()) := fun x => by
    rw [← pairHist_twist]
    rfl
  simp only [e]
  refine measurable_pairHist _ (fun w w' => Continuous.measurable ?_) A A _ _ _
  have h1 := continuous_fieldChar (scaleWeight K lam δ) (signs w)
  have h2 := continuous_fieldChar (scaleWeight K lam δ) (signs w')
  simp only [MonoidHom.coe_comp, Function.comp_apply]
  exact ((continuous_star.comp h2).mul h1).mul continuous_const

end Mean

theorem rate_ge {q qv r : ℝ} (hq : 0 ≤ q) (h1 : qv ≤ r) (h2 : 0 ≤ r) :
    q ≤ (1 + r) * (1 + q) * (1 + q) - 1 ∧ qv ≤ (1 + r) * (1 + q) * (1 + q) - 1 :=
  ⟨by nlinarith [mul_nonneg h2 hq, mul_nonneg hq hq, mul_nonneg (mul_nonneg h2 hq) hq],
    by nlinarith [mul_nonneg h2 hq, mul_nonneg hq hq, mul_nonneg (mul_nonneg h2 hq) hq]⟩

open ScaleWeights in
/-- **The memory with a Gaussian bath whose couplings need not commute, with a thermal excess of
the scale-field form (T)**
(`docs/research/baths/noncommuting_bath_proof.md`, Theorem (paper), with `160` in place of `96`).

For every `L ≥ 5000 · 128^19` there is one machine (`planeSweeper m` for the scale `m` of
`exists_scale`, as in `field_kick_memory_scaled`, with at most `2 (log₂ L)²` bits for every site
and latency at most `L`) such that the following
holds for every number `T` of rounds. The noise period `k < 6` of the round `t` acts on the basis
state `b` as `e^{-iθ(b)} W(∑_s z_s(b) f_(t,s))` (`ncPeriod`): Ising phases `θ` with couplings `Jc`
and the Weyl operators of any Weyl system, with arbitrary couplings `f_l`, so that the Weyl
operators of different periods need not commute. The bath has any quasi-free functional `Q` with
operator `T`. Assume

* (T) the thermal excess `T − 1` has the covariance of the field of `gaussian_memory`:
  `Re⟨f_l, (T − 1) f_m⟩ / 2 = ∑_v w_lv w_mv` (`ExcessAsScaleField`);
* (Q) `160 ∑_m |⟨f_l, f_m⟩| ≤ q_v²` for every location `l`, the sum over all locations;
* (J) `∑_s (|Jc_ls| + |Jc_sl|) + 2η ≤ q²`;
* the conditions of `field_kick_memory` on the constants, with the rate
  `P = (1 + q_v e^{q_v²}) (1 + q)² − 1` in place of `q`: `(1 + P)^(boxRatio³) − 1 ≤ e^{−A}`.

Then the state of the data qubits with the bath traced out (`ncBathState`) has trace distance
at most `(#locations + 18 (T + 1) L²) exp(-(A / (2 β^19)) (L / (5000 · 128^20))^κ)`,
`κ = log₁₂₈ β`, to the encoded state.

This form holds for every Weyl system and quasi-free functional. No Weyl system with `H ≠ 0` (in
particular none whose Weyl operators do not commute) is constructed in the library, so every
instance of this theorem available in Lean has `f = 0`; Weyl relations with `H ≠ 0` need an
infinite-dimensional, noncommutative algebra (a Fock-space CCR system would do). The same bound
for a bath that exists, a time-ordered circuit with a finite-dimensional bath, is
`finite_bath_memory`.

Nothing is assumed about `Im⟨f_l, f_m⟩` beyond (Q). The vacuum part of the bath is not a classical
field: its influence is expanded in pairs of locations, and the decoupled bath is realized by
unitaries on a finite-dimensional space (`VacuumRealization.lean`), not assumed. Not covered:
baths violating (Q); a thermal excess not of the scale form of (T); noise in the idle period of
the data; couplings other than pure dephasing. By (Q), `‖f_l‖ ≤ q_v / √160`.

**Scale.** `boxRatio = 128^20` and `boxConst τ` contains `exp(4 (1 + boxRatio³))`, with
`boxRatio³ = 2^420`. So the condition `4 · 2^308 · boxConst τ ≤ e^{A/2}` forces
`A ≳ 2^423 ≈ 10^127`, and then `(1 + P)^(boxRatio³) − 1 ≤ e^{−A}` forces
`q, q_v ≲ e^{−A} / 2^420`: the noise strengths are of order `exp(−10^127)`. The theorem asserts
that a threshold exists; it gives no physical value of it (compare `KickMemory.lean`). The excess
`T − 1` of (T) is then astronomically small as well. -/
theorem noncommuting_bath_memory {L : ℕ} [NeZero L] (hL : 5000 * 128 ^ 19 ≤ L) :
    ∃ (B : Type) (_ : Fintype B) (M : InvariantMachine 2 B) (ℓ : ℕ),
      Fintype.card B ≤ 2 ^ (2 * Nat.log 2 L ^ 2) ∧ ℓ ≤ L ∧
      ∀ (T J : ℕ) (K : ScaleWeights L T J) {lam lam₀ δ θ R η A β τ q qv : ℝ},
        θ ^ 2 = (128 : ℝ) ^ (-δ) → 0 < θ → θ < 1 → 0 ≤ lam → lam ≤ lam₀ → 0 ≤ R →
        lam₀ * R / (1 - θ) ≤ η → 0 ≤ A → 1 < β → β ^ 20 ≤ 2 → β * θ ^ 2 ≤ 1 →
        2 * (A + 92 + 42 / (β - 1)) ≤ R ^ 2 → 0 < τ → τ ≤ 1 → 0 ≤ q → 0 ≤ qv →
        ((1 + qv * Real.exp (qv ^ 2)) * (1 + q) ^ 2) ^ (boxRatio ^ 3) - 1 ≤ Real.exp (-A) →
        4 * 2 ^ 308 * boxConst τ ≤ Real.exp (A / 2) →
        ∀ {𝒜 H : Type*} [Ring 𝒜] [Algebra ℂ 𝒜] [StarRing 𝒜] [StarModule ℂ 𝒜]
          [NormedAddCommGroup H] [InnerProductSpace ℂ H] {S : WeylSystem 𝒜 H} (Q : QuasiFree S)
          (f : Fin T × Slot L → H),
        ExcessAsScaleField Q f K lam δ →
        (∀ l, 160 * ∑ m, ‖⟪f l, f m⟫_ℂ‖ ≤ qv ^ 2) →
        ∀ (Jc : Fin T → Slot L → Slot L → ℝ),
        (∀ t l, ∑ s, (|Jc t l s| + |Jc t s l|) + 2 * η ≤ q ^ 2) →
        ∀ ψ ∈ (toricCode L (le_trans (by norm_num) hL)).toStabCode.codeSpace,
        star ψ ⬝ᵥ ψ = 1 →
        traceDistance (vecMulVec ψ (star ψ)) (ncBathState Q f Jc M ℓ ψ) ≤
          (Fintype.card (Fin T × Slot L) + 18 * ((T + 1) * (L : ℝ) ^ 2)) *
            Real.exp (-(A / (2 * β ^ 19)) *
              ((L : ℝ) / (5000 * 128 ^ 20)) ^ Real.logb 128 β) := by
  obtain ⟨Kt, m, hm, h5000, hK, hX⟩ := exists_scale hL
  refine ⟨PlaneState m, inferInstance, planeSweeper m, 2000 * 128 ^ m + 30,
    card_planeState_le h5000, by have := Nat.one_le_pow m 128 (by norm_num); omega,
    fun T J K lam lam₀ δ θ R η A β τ q qv hθ hθ0 hθ1 hlam hlam₀ hR0 hη hA hβ hβ20 hθβ hR hτ0 hτ1
      hq hqv0 hqA hC 𝒜 H _ _ _ _ _ _ S Q f hT hf Jc hJ ψ hψ hψ1 => ?_⟩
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
  have he : ∀ x, kickedVacState (planeSweeper m) (2000 * 128 ^ m + 30) f Jc K lam δ ψ x =
      vacState (planeSweeper m) (2000 * 128 ^ m + 30) (fun t => (N x t).toIns) f ψ :=
    fun x => kickedVacState_eq _ _ f Jc K lam δ ψ x _ (hU x) (hD x)
  rw [ncBathState_eq_mean Q f Jc (planeSweeper m) (2000 * 128 ^ m + 30) ψ K hT]
  have hmean := field_state_memory_mean K (Kt := Kt) hθ hθ0 hθ1 hlam hlam₀ hR0 hη hA hβ hβ20
    hθβ hR hτ0 hτ1 hP0 hPA hC hψ1
    (kickedVacState (planeSweeper m) (2000 * 128 ^ m + 30) f Jc K lam δ ψ)
    (fun x => by
      obtain ⟨d, u, hu, hn⟩ := vacState_pairs (planeSweeper m) (2000 * 128 ^ m + 30)
        (fun t => (N x t).toIns) f ψ hψ1
      exact ⟨_, inferInstance, u, (he x).trans hu, hn⟩)
    (fun x D hF => by
      rw [he x]
      exact traceDistance_vacState_le h2 hm h5000 hK hq D hF (N x) f hqv0 hqv1 hf hψ hψ1)
    (fun i j => (measurable_kickedVacState _ _ f Jc K lam δ ψ i j).aestronglyMeasurable)
  exact hmean.trans (bound_arith (Nat.cast_nonneg _) (by positivity) hA hβ
    (pow_scale_ge hβ (by positivity) hX))

end LocalDecoder.Sweep.Circuit
