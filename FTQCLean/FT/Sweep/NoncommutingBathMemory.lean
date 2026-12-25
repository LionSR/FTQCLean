/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Sweep.FixedFieldBath
import FTQCLean.FT.Sweep.BathMean
import FTQCLean.FT.Sweep.DephasingBathMemory

/-!
# The memory with a Gaussian bath whose couplings do not commute

The noise period `k < 6` of the round `t` acts on the basis state `b` of the qubits as
`e^{-iθ(b)} W(∑_s z_s(b) f_(t,s))` (`ncPeriod`), with the Weyl operators `W` of a Weyl system and
the Ising phases `θ` of `dephasingSym`; the couplings `f_l` are arbitrary vectors, so the Weyl
operators of different periods need not commute. The bath is in a quasi-free state with the
operator `T ⪰ 1`. The state of the data qubits with the bath traced out (`ncBathState`) is the
mean over a classical Gaussian field of the states with the vacuum kernel and coherent kicks of
the field (`ncBathState_eq_mean`), by the split `T = 1 + (T − 1)` (`ThermalSplit.lean`).

This is `docs/research/noncommuting_bath_proof.md`, Theorem (paper), with the constant `160` in
place of `96` in condition (Q).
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
idle period of the data noiseless, applied to `ψ`, with the quasi-free state `Q` of the bath. -/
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
`docs/research/noncommuting_bath_proof.md`): `Re⟨f_l, (T − 1) f_m⟩ / 2 = ∑_{i,c} lam² 128^(-2δi)
w_{ilc} w_{imc}`, the covariances of the field `K.field lam δ`. This is `CouplesAsScaleField` with
`T − 1` in place of `T`; the vacuum part `T = 1` is not a classical field. -/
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
vacuum kernel and the kicks of the field** (`docs/research/noncommuting_bath_proof.md`,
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
  change Continuous fun x => cexp (-((∑ l, Multiplicative.toAdd a l * field wt x l : ℝ) : ℂ) * I)
  unfold field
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

end LocalDecoder.Sweep.Circuit
