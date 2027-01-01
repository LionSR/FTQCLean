/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.FreshAncillas.NonUnitalPreparation

/-!
# A register that is cooled again and again (Section 15.4.3)

Gottesman, Section 15.4.3: the used ancillas "sit for a while" until they are near the fixed state
of the non-unital noise, and algorithmic cooling extracts cold ancillas for the next use; the
"remaining ancilla qubits heat up in the process, but we can once more let them sit". The register
therefore stays in the computer, and an estimate for the qubit that is extracted must keep the other
qubits of the register.

Let `C` be the channel of one cycle of the register, `k` steps of waiting and the cooling circuit
under the noise, and let `R` be the reset of the root of the cooling circuit to `|0⟩`. Then `C` and
`R C` are close in diamond norm: a computation in which the root is reset to `|0⟩` after every cycle
differs from the computation without resets by this distance for every cycle.

## Main definitions

* `NonUnitalQubit.resetRoot`: the reset of the root of the cooling circuit.

## Main statements

* `NonUnitalQubit.diamondNorm_cycle_sub_reset_le`: the distance of a cycle from a cycle with a reset
  of the root.
* `NonUnitalQubit.exists_cycle_close`: **the distance is as small as desired** for every weak
  non-unital noise whose fixed states have a bias at least `r`, with channels that may differ from
  qubit to qubit.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 15.4.3.
-/

open Matrix Finset FreshAncilla IndependentNoise NonUnital WaitingAncillas
open scoped ComplexOrder

namespace NonUnitalQubit

variable {L : ℕ}

/-- **The reset of the root of the cooling circuit to `|0⟩`.** -/
def resetRoot (L : ℕ) : KrausFamily (Bits L) (Bits L) :=
  ⟨ZMod 2, fun a => Matrix.of fun y x =>
    if y = Function.update x (root L) 0 ∧ x (root L) = a then 1 else 0⟩

theorem resetRoot_isTP : (resetRoot L).IsTP := by
  change ∑ a : ZMod 2, _ = _
  ext x x'
  rw [Matrix.sum_apply]
  have h : ∀ a : ZMod 2, (((resetRoot L).op a)ᴴ * (resetRoot L).op a) x x' =
      if x (root L) = a then (if x = x' then 1 else 0) else 0 := by
    intro a
    simp only [resetRoot, Matrix.mul_apply, conjTranspose_apply, of_apply,
        KrausFamily.star_ite_one_zero]
    by_cases hx : x (root L) = a
    · rw [ite_eq_left hx, sum_eq_single (Function.update x (root L) 0)
        (fun y _ hy => by rw [ite_eq_right fun h => hy h.1, zero_mul])
        fun h => absurd (mem_univ _) h, ite_eq_left ⟨rfl, hx⟩, one_mul]
      refine if_congr ⟨fun h => ?_, fun h => h ▸ ⟨rfl, hx⟩⟩ rfl rfl
      funext i
      by_cases hi : i = root L
      · rw [hi, hx, h.2]
      · have h1 := congrFun h.1 i
        rwa [Function.update_of_ne hi, Function.update_of_ne hi] at h1
    · rw [ite_eq_right hx]
      exact sum_eq_zero fun y _ => by rw [ite_eq_right fun h => hx h.2, zero_mul]
  refine (sum_congr rfl fun a _ => h a).trans ?_
  rw [sum_ite_eq univ, ite_eq_left (mem_univ _), Matrix.one_apply]

/-- The reset of a basis state. -/
theorem map_resetRoot_single (z : Bits L) : (resetRoot L).map (single z z 1) =
    single (Function.update z (root L) 0) (Function.update z (root L) 0) 1 := by
  rw [KrausFamily.map_apply]
  have h : ∀ a : ZMod 2, ((resetRoot L).op a * single z z 1 * ((resetRoot L).op a)ᴴ :
      QubitOp (CIdx L)) =
      if z (root L) = a then single (Function.update z (root L) 0)
        (Function.update z (root L) 0) 1 else 0 := by
    intro a
    ext p q
    have h1 : ((resetRoot L).op a * single z z 1 * ((resetRoot L).op a)ᴴ : QubitOp (CIdx L)) p q =
        (resetRoot L).op a p z * star ((resetRoot L).op a q z) := by
      rw [Matrix.mul_apply, sum_eq_single z (fun x _ hx => by
        rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hx, zero_mul]) fun h => absurd (mem_univ _) h,
        Matrix.mul_single_apply_same, mul_one, conjTranspose_apply]
    rw [h1]
    simp only [resetRoot, of_apply, KrausFamily.star_ite_one_zero]
    by_cases hz : z (root L) = a
    · simp only [hz, and_true, ite_true, single_apply, mul_ite, mul_one, mul_zero]
      by_cases hp : p = Function.update z (root L) 0 <;>
        by_cases hq : q = Function.update z (root L) 0 <;> simp [hp, hq, eq_comm]
    · simp [hz]
  refine (sum_congr rfl fun (a : ZMod 2) _ => h a).trans ?_
  change ∑ a : ZMod 2, _ = _
  rw [sum_ite_eq univ, ite_eq_left (mem_univ _)]

/-- The preparation of a basis state, in terms of a matrix unit. -/
theorem map_discardPrep_single {α l : Type} [Fintype α] [DecidableEq α] [DecidableEq l] (z : l)
    (X : Matrix α α ℂ) :
    (discardPrep α (Pi.single z 1 : l → ℂ)).map X = X.trace • single z z 1 := by
  rw [map_discardPrep]
  congr 1
  ext p q
  rw [vecMulVec_apply, Pi.star_apply, single_apply, Pi.single_apply, Pi.single_apply]
  by_cases hp : p = z <;> by_cases hq : q = z <;> simp [hp, hq, Ne.symm]

/-- **The root of the cooled register is near `|0⟩`**: for a register in the fixed state, the reset
of the root after the cooling circuit changes the state by at most `1 - b_L`. -/
theorem diamondNorm_cooled_sub_reset_le {b : CIdx L → ℝ} (hb0 : ∀ i, 0 ≤ b i) (hb1 : ∀ i, b i ≤ 1)
    {Φ : QubitOp (CIdx L) →ₗ[ℂ] QubitOp (CIdx L)}
    (hΦ : ∀ X, Φ X = X.trace • (circU L 0 * inState b * (circU L 0)ᴴ)) :
    diamondNorm (Φ - (resetRoot L).map ∘ₗ Φ) ≤ 1 - treeBias 0 b := by
  set q : Bits L → ℝ := fun z => ∑ x, if runC (gates L) 0 x = z then wIn b x else 0 with hq
  have hq0 : ∀ z, 0 ≤ q z := fun z => sum_nonneg fun x _ => by
    split_ifs
    · exact prod_nonneg fun i _ => by
        unfold prR
        split_ifs <;> linarith [hb0 i, hb1 i]
    · exact le_rfl
  have hdiag : ∀ z z', (circU L 0 * inState b * (circU L 0)ᴴ) z z' =
      if z = z' then (q z : ℂ) else 0 := by
    intro z z'
    rw [inState, circU_conj_diagonal_apply]
    by_cases h : z = z'
    · subst h
      rw [ite_eq_left rfl, hq, Complex.ofReal_sum]
      refine sum_congr rfl fun x _ => ?_
      by_cases hx : runC (gates L) 0 x = z
      · rw [ite_eq_left ⟨hx, hx⟩, ite_eq_left hx, wIn, Complex.ofReal_prod]
        exact prod_congr rfl fun i _ => pr_eq_prR (b i) (x i)
      · rw [ite_eq_right fun h => hx h.1, ite_eq_right hx, Complex.ofReal_zero]
    · rw [ite_eq_right h]
      exact sum_eq_zero fun x _ => ite_eq_right fun hx => h (hx.1.symm.trans hx.2)
  have hσ : circU L 0 * inState b * (circU L 0)ᴴ = ∑ z, (q z : ℂ) • single z z 1 := by
    ext z z'
    rw [hdiag, Matrix.sum_apply, sum_eq_single z (fun y _ hy => by
      rw [Matrix.smul_apply, single_apply, ite_eq_right fun h => hy h.1, smul_zero])
      fun h => absurd (mem_univ _) h, Matrix.smul_apply, single_apply, smul_eq_mul]
    by_cases h : z = z' <;> simp [h]
  -- the sum of the weights with a root in `|1⟩`
  have hroot : 2 * ∑ z, (if z (root L) = 1 then q z else 0) = 1 - treeBias 0 b := by
    have h1 := congrFun (congrFun (margRoot_cool b) 1) 1
    have h2 : margRoot (circU L 0 * inState b * (circU L 0)ᴴ) 1 1 =
        ((∑ z, if z (root L) = 1 then q z else 0 : ℝ) : ℂ) := by
      rw [margRoot, Complex.ofReal_sum]
      refine sum_congr rfl fun z _ => ?_
      by_cases hz : z (root L) = 1
      · rw [ite_eq_left hz, ite_eq_left hz, hdiag, ite_eq_left]
        rw [← hz, Function.update_eq_self]
      · rw [ite_eq_right hz, ite_eq_right hz, Complex.ofReal_zero]
    rw [h2, biasState, diagonal_apply_eq, pr, ite_eq_right one_ne_zero, Complex.ofReal_inj] at h1
    linarith
  have hsum : Φ - (resetRoot L).map ∘ₗ Φ = ∑ z, (q z : ℂ) •
      ((discardPrep (Bits L) (Pi.single z 1 : Bits L → ℂ)).map -
        (discardPrep (Bits L) (Pi.single (Function.update z (root L) 0) 1 : Bits L → ℂ)).map) := by
    refine LinearMap.ext fun X => ?_
    rw [LinearMap.sub_apply, LinearMap.comp_apply, hΦ, hσ, map_smul, map_sum, ← smul_sub,
      ← sum_sub_distrib, LinearMap.sum_apply, smul_sum]
    refine sum_congr rfl fun z _ => ?_
    rw [LinearMap.smul_apply, LinearMap.sub_apply, map_discardPrep_single, map_discardPrep_single,
      map_smul, map_resetRoot_single, ← smul_sub, ← smul_sub, smul_comm]
  rw [hsum, ← hroot, mul_sum]
  refine (diamondNorm_sum_le _ _).trans (sum_le_sum fun z _ => ?_)
  have hTP : ∀ y : Bits L, (discardPrep (Bits L) (Pi.single y 1 : Bits L → ℂ)).IsTP := fun y =>
    discardPrep_isTP (by
      rw [sum_eq_single y (fun x _ hx => by rw [Pi.single_eq_of_ne hx, zero_mul])
        fun h => absurd (mem_univ _) h, Pi.single_eq_same, star_one, one_mul])
  by_cases hz : z (root L) = 1
  · rw [ite_eq_left hz, diamondNorm_smul, Complex.norm_real, Real.norm_of_nonneg (hq0 z),
      mul_comm 2]
    exact mul_le_mul_of_nonneg_left (diamondNorm_map_sub_map_le_two (hTP _) (hTP _)) (hq0 z)
  · have hz0 : z (root L) = 0 := (F2.eq_zero_or_eq_one (z (root L))).resolve_right hz
    rw [ite_eq_right hz, mul_zero, ← hz0, Function.update_eq_self, sub_self, smul_zero,
      diamondNorm_zero]

variable {K : CIdx L → KrausFamily (ZMod 2) (ZMod 2)} {W ρ : CIdx L → QubitMat}

/-- **A cycle of the register, and a cycle with a reset of the root** (Gottesman, Section 15.4.3):
they differ by twice the errors of the waiting and of the noise in the cooling circuit and by the
entropy left in the root. -/
theorem diamondNorm_cycle_sub_reset_le (hK : ∀ i, (K i).IsTP) {δ μ : ℝ}
    (hδ : ∀ i, diamondNorm ((K i).map - LinearMap.id) ≤ δ) (hμ : ∀ i, factor (K i).map ≤ μ)
    (hμ1 : μ < 1) (hρ : ∀ i, (ρ i).PosSemidef) (hρ1 : ∀ i, (ρ i).trace = 1)
    (hρK : ∀ i, (K i).map (ρ i) = ρ i) (hW : ∀ i, (W i)ᴴ * W i = 1) {b : CIdx L → ℝ}
    (hb0 : ∀ i, 0 ≤ b i) (hb1 : ∀ i, b i ≤ 1) (hb : ∀ i, W i * ρ i * (W i)ᴴ = biasState (b i))
    (k : ℕ) :
    diamondNorm ((noisyRun K (List.replicate k 1 ++ coolSteps W)).map -
        (resetRoot L).map ∘ₗ (noisyRun K (List.replicate k 1 ++ coolSteps W)).map) ≤
      2 * (((gates L).length + 1) * (3 ^ L * δ) + 3 ^ L * (32 * √μ ^ k)) +
        (1 - treeBias 0 b) := by
  have h1 := diamondNorm_wait_cool_sub_le hK hδ hμ hμ1 hρ hρ1 hρK hW k
  have h2 := diamondNorm_cooled_sub_reset_le hb0 hb1
    (Φ := (KrausFamily.single (runOp (coolSteps W))).map ∘ₗ piMap fun i => prepMap (ρ i))
    fun X => map_cool_prepMap hb X
  set C := (noisyRun K (List.replicate k 1 ++ coolSteps W)).map
  set C₀ := (KrausFamily.single (runOp (coolSteps W))).map ∘ₗ piMap fun i => prepMap (ρ i)
  have hR : diamondNorm (resetRoot L).map ≤ 1 := diamondNorm_map_le_one resetRoot_isTP
  have h3 : C - (resetRoot L).map ∘ₗ C = ((C - C₀) - (resetRoot L).map ∘ₗ (C - C₀)) +
      (C₀ - (resetRoot L).map ∘ₗ C₀) := by
    rw [LinearMap.comp_sub]
    abel
  rw [h3]
  refine (diamondNorm_add_le _ _).trans (add_le_add ?_ h2)
  refine (diamondNorm_sub_le _ _).trans ?_
  have h4 := (diamondNorm_comp_le (resetRoot L).map (C - C₀)).trans
    (mul_le_of_le_one_left (diamondNorm_nonneg _) hR)
  linarith

/-- **A cycle prepares the root as well as desired** (Gottesman, Section 15.4.3): for every bias
`r > 0` and every error `η > 0` there are a number `L` of levels of cooling and a strength `δ₀ > 0`
of the noise, and for every `s > 0` a number `k` of steps of waiting, such that a cycle of a
register is within `η` of the cycle followed by a reset of the root, whenever the qubits `i` of the
register have channels `K i` within `δ₀` of the identity in diamond norm that move the maximally
mixed state by at least `s` in the squared Hilbert-Schmidt norm and fix states with a bias at least
`r`. The rotations `W i` before the cooling depend on the channels, the number of time steps does
not. -/
theorem exists_cycle_close {r η : ℝ} (hr : 0 < r) (hη : 0 < η) :
    ∃ (L : ℕ) (δ₀ : ℝ), 0 < δ₀ ∧ ∀ s : ℝ, 0 < s → ∃ k : ℕ,
      ∀ K : CIdx L → KrausFamily (ZMod 2) (ZMod 2), (∀ i, (K i).IsTP) →
        (∀ i, diamondNorm ((K i).map - LinearMap.id) ≤ δ₀) →
        (∀ i, s ≤ hsNormSq ((K i).map half - half)) →
        (∀ i, ∃ ρ : QubitMat, ρ.trace = 1 ∧ (K i).map ρ = ρ ∧ r ^ 2 ≤ 2 * hsNormSq (ρ - half)) →
        ∃ W : CIdx L → QubitMat, (∀ i, (W i)ᴴ * W i = 1) ∧
          diamondNorm ((noisyRun K (List.replicate k 1 ++ coolSteps W)).map -
            (resetRoot L).map ∘ₗ (noisyRun K (List.replicate k 1 ++ coolSteps W)).map) ≤ η := by
  obtain ⟨L, δ₀, hδ₀, h⟩ := exists_cool_error_le hr (half_pos hη)
  refine ⟨L, δ₀, hδ₀, fun s hs => ?_⟩
  obtain ⟨k, μ, hμ1, h⟩ := h s hs
  refine ⟨k, fun K hK hδ hKs hKr => ?_⟩
  choose ρ hρ1 hρK hrρ using hKr
  obtain ⟨hμ, hρ, W, b, hW, hb0, hb1, hb, hk⟩ := h K hK hKs ρ hρ1 hρK hrρ
  refine ⟨W, hW, (diamondNorm_cycle_sub_reset_le hK hδ hμ hμ1 hρ hρ1 hρK hW hb0 hb1 hb k).trans ?_⟩
  linarith [hk k le_rfl, (coolBias_iterate_le_treeBias le_rfl hb0 hb1).2.2]

end NonUnitalQubit
