/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Channel.Diamond.DiamondNorm
import QICLean.Analysis.Isometry.FramePerturbation
import QICLean.Channel.Choi.OperatorNormFrobenius

/-!
# The distance of physical noise from the identity

Threshold theorems for general local noise assume a bound for `‖E - I‖_◇` at every location. This
file gives the bound for the usual sources of noise.

* An error that happens with probability `p`, for any channel as the error: `2 p`
  (`diamondNorm_mix_sub_id_le`). Pauli channels, dephasing and depolarizing noise are of this kind.
* A systematic error, a contraction `B` in place of `A`: `2 ‖A - B‖`
  (`diamondNorm_single_sub_single_le`).
* An interaction `U` with an environment in a pure state: `2 ‖U - 1‖` (`environment`,
  `diamondNorm_environment_sub_id_le`). An environment in a mixed state is a part of a larger one in
  a pure state.
* Amplitude damping with decay probability `p`: `3 p` (`diamondNorm_amplitudeDamping_sub_id_le`).
* Independent noise on the sites of a register: the sum of the distances at the sites
  (`diamondNorm_pi_sub_id_le`).

Source: D. Aharonov, M. Ben-Or, *Fault-tolerant quantum computation with constant error rate*,
arXiv:quant-ph/9906129, Section 2 ("Connection to Specific Noise Processes").
-/

open Matrix
open scoped Matrix.Norms.L2Operator

namespace IndependentNoise

/-! ### Errors with a probability -/

section Mixture

variable {k : Type} [Fintype k] [DecidableEq k]

/-- An error `L` that happens with probability `p` is at distance at most `2 p` from the
identity. -/
theorem diamondNorm_mix_sub_id_le {p : ℝ} (hp : 0 ≤ p) {L : KrausFamily k k} (hL : L.IsTP)
    {E : Matrix k k ℂ →ₗ[ℂ] Matrix k k ℂ}
    (hE : E = ((1 - p : ℝ) : ℂ) • LinearMap.id + (p : ℂ) • L.map) :
    diamondNorm (E - LinearMap.id) ≤ 2 * p := by
  have h : E - LinearMap.id = (p : ℂ) • (L.map - LinearMap.id) := by
    rw [hE, smul_sub, Complex.ofReal_sub, sub_smul, Complex.ofReal_one, one_smul]
    abel
  rw [h, diamondNorm_smul, Complex.norm_real, Real.norm_of_nonneg hp, mul_comm]
  refine mul_le_mul_of_nonneg_right ((diamondNorm_sub_le _ _).trans ?_) hp
  linarith [diamondNorm_map_le_one hL, diamondNorm_id_le (k := k)]

/-- A mixture of operators in which `1` has weight `1 - p` is at distance at most `2 p` from the
identity. -/
theorem diamondNorm_mixture_sub_id_le {κ : Type} [Fintype κ] {w : κ → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hw₁ : ∑ i, w i = 1) {U : κ → Matrix k k ℂ} (hU : ∀ i, ‖U i‖ ≤ 1)
    {a : κ} (ha : U a = 1) :
    diamondNorm ((KrausFamily.mixture w U).map - LinearMap.id) ≤ 2 * (1 - w a) := by
  classical
  have hs : ∑ i ∈ Finset.univ.erase a, w i = 1 - w a := by
    rw [← hw₁, ← Finset.add_sum_erase _ _ (Finset.mem_univ a), add_sub_cancel_left]
  have h : (KrausFamily.mixture w U).map - LinearMap.id =
      ∑ i ∈ Finset.univ.erase a, (w i : ℂ) • (sandwich (U i) (U i) - LinearMap.id) := by
    refine LinearMap.ext fun ρ => ?_
    simp only [LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply, sandwich_apply,
      LinearMap.id_apply, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
    rw [KrausFamily.map_mixture hw, ← Finset.add_sum_erase _ _ (Finset.mem_univ a), ha,
      Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one, ← Complex.ofReal_sum, hs,
      Complex.ofReal_sub, sub_smul, Complex.ofReal_one, one_smul]
    abel
  rw [h, ← hs, Finset.mul_sum]
  refine (diamondNorm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [diamondNorm_smul, Complex.norm_real, Real.norm_of_nonneg (hw i), mul_comm]
  refine mul_le_mul_of_nonneg_right ((diamondNorm_sub_le _ _).trans ?_) (hw i)
  have := (diamondNorm_sandwich_le (U i) (U i)).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (hU i)).trans (hU i))
  linarith [diamondNorm_id_le (k := k)]

end Mixture

/-! ### Systematic errors and environments -/

section Unitary

variable {k l : Type} [Fintype k] [DecidableEq k] [Fintype l] [DecidableEq l]

/-- The operator `B` in place of `A`. -/
theorem diamondNorm_single_sub_single_le {A B : Matrix l k ℂ} (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) :
    diamondNorm ((KrausFamily.single A).map - (KrausFamily.single B).map) ≤ 2 * ‖A - B‖ := by
  have h : (KrausFamily.single A).map - (KrausFamily.single B).map =
      sandwich (A - B) A + sandwich B (A - B) := by
    refine LinearMap.ext fun M => ?_
    simp only [LinearMap.sub_apply, LinearMap.add_apply, KrausFamily.map_single,
      sandwich_apply, Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub]
    abel
  rw [h, two_mul]
  exact (diamondNorm_add_le _ _).trans (add_le_add
    ((diamondNorm_sandwich_le (A - B) A).trans (mul_le_of_le_one_right (norm_nonneg _) hA))
    ((diamondNorm_sandwich_le B (A - B)).trans (mul_le_of_le_one_left (norm_nonneg _) hB)))

theorem map_single_one : (KrausFamily.single (1 : Matrix k k ℂ)).map = LinearMap.id :=
  LinearMap.ext fun M => by
    rw [KrausFamily.map_single, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one,
      LinearMap.id_apply]

/-- A systematic error: the contraction `A` in place of the identity. -/
theorem diamondNorm_single_sub_id_le {A : Matrix k k ℂ} (hA : ‖A‖ ≤ 1) :
    diamondNorm ((KrausFamily.single A).map - LinearMap.id) ≤ 2 * ‖A - 1‖ := by
  rw [← map_single_one]
  exact diamondNorm_single_sub_single_le hA (l2_opNorm_unitary_le_one (one_mem _))

variable {F : Type} [Fintype F] [DecidableEq F]

/-- The isometry that adds an environment in the state `v`. -/
def adjoinMatrix (k : Type) [DecidableEq k] (v : F → ℂ) : Matrix (k × F) k ℂ :=
  Matrix.of fun x j => if x.1 = j then v x.2 else 0

/-- The amplitude at the state `f` of the environment. -/
def environmentRow (k : Type) [DecidableEq k] (f : F) : Matrix k (k × F) ℂ :=
  Matrix.of fun i x => if x = (i, f) then 1 else 0

/-- Add an environment in the state `v`. -/
def adjoin (k : Type) [DecidableEq k] (v : F → ℂ) : KrausFamily k (k × F) :=
  KrausFamily.single (adjoinMatrix k v)

/-- Discard the environment. -/
def discardRight (k F : Type) [DecidableEq k] [Fintype F] [DecidableEq F] : KrausFamily (k × F) k :=
  ⟨F, environmentRow k⟩

omit [DecidableEq F] in
theorem isTP_adjoin {v : F → ℂ} (hv : ∑ f, star (v f) * v f = 1) : (adjoin k v).IsTP := by
  change (KrausFamily.single _).effect = 1
  rw [KrausFamily.effect_single]
  ext i j
  simp only [adjoinMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    Fintype.sum_prod_type, Matrix.one_apply]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun x _ hx => by simp [hx]]
  by_cases h : i = j
  · simpa [h] using hv
  simp [h]

theorem isTP_discardRight : (discardRight k F).IsTP := by
  change ∑ f : F, (environmentRow k f)ᴴ * environmentRow k f = 1
  ext ⟨i, f⟩ y
  simp only [environmentRow, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single_of_mem f (Finset.mem_univ f) fun g _ hg =>
    Finset.sum_eq_zero fun j _ => by simp [Ne.symm hg],
    Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun j _ hj => by simp [Ne.symm hj]]
  by_cases h : (i, f) = y
  · simp [h]
  simp [h, Ne.symm h]

theorem environmentRow_mul (v : F → ℂ) (f : F) :
    environmentRow k f * adjoinMatrix k v = v f • 1 := by
  ext i j
  simp only [environmentRow, adjoinMatrix, Matrix.mul_apply, Matrix.of_apply, ite_mul, one_mul,
    zero_mul, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single_of_mem (i, f) (Finset.mem_univ _) fun x _ hx => by simp [hx]]
  simp

theorem map_discardRight_adjoin {v : F → ℂ} (hv : ∑ f, star (v f) * v f = 1) :
    (discardRight k F).map ∘ₗ (adjoin k v).map = LinearMap.id := by
  refine LinearMap.ext fun ρ => ?_
  rw [LinearMap.comp_apply, adjoin, KrausFamily.map_single, KrausFamily.map_apply]
  change ∑ f : F, environmentRow k f * (adjoinMatrix k v * ρ * (adjoinMatrix k v)ᴴ) *
    (environmentRow k f)ᴴ = ρ
  have h (f : F) : environmentRow k f * (adjoinMatrix k v * ρ * (adjoinMatrix k v)ᴴ) *
      (environmentRow k f)ᴴ = (star (v f) * v f) • ρ := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.conjTranspose_mul,
      ← Matrix.mul_assoc, environmentRow_mul, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, mul_comm]
  rw [Finset.sum_congr rfl fun f _ => h f, ← Finset.sum_smul, hv, one_smul]

/-- The noise on a system that interacts by `U` with an environment in the state `v`, which is then
discarded. -/
def environment (U : Matrix (k × F) (k × F) ℂ) (v : F → ℂ) : KrausFamily k k :=
  (discardRight k F).comp ((KrausFamily.single U).comp (adjoin k v))

/-- An interaction with an environment is as close to the identity as the interaction is. -/
theorem diamondNorm_environment_sub_id_le {U : Matrix (k × F) (k × F) ℂ} (hU : ‖U‖ ≤ 1)
    {v : F → ℂ} (hv : ∑ f, star (v f) * v f = 1) :
    diamondNorm ((environment U v).map - LinearMap.id) ≤ 2 * ‖U - 1‖ := by
  have h : (environment U v).map - LinearMap.id =
      (discardRight k F).map ∘ₗ (((KrausFamily.single U).map - LinearMap.id) ∘ₗ
        (adjoin k v).map) := by
    rw [← map_discardRight_adjoin hv, LinearMap.sub_comp, LinearMap.comp_sub, LinearMap.id_comp]
    congr 1
    refine LinearMap.ext fun ρ => ?_
    simp only [environment, KrausFamily.map_comp, LinearMap.comp_apply]
  rw [h]
  refine (diamondNorm_comp_le _ _).trans ((mul_le_of_le_one_left (diamondNorm_nonneg _)
    (diamondNorm_map_le_one isTP_discardRight)).trans ?_)
  refine (diamondNorm_comp_le _ _).trans ((mul_le_of_le_one_right (diamondNorm_nonneg _)
    (diamondNorm_map_le_one (isTP_adjoin hv))).trans ?_)
  exact diamondNorm_single_sub_id_le hU

end Unitary

/-! ### The channels of one qubit -/

section Qubit

theorem norm_pauli_le_one (a : Fin 4) :
    ‖(![1, pauliX, pauliY, pauliZ] : Fin 4 → Matrix (ZMod 2) (ZMod 2) ℂ) a‖ ≤ 1 := by
  refine l2_opNorm_le_one_of_conjTranspose_mul_self_eq_one ?_
  fin_cases a
  · simp
  · exact pauliX_conjTranspose_mul_self
  · exact pauliY_conjTranspose_mul_self
  · exact pauliZ_conjTranspose_mul_self

/-- A Pauli channel is at distance at most twice its error probability from the identity. -/
theorem diamondNorm_pauliChannel_sub_id_le {p : Fin 4 → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hp₁ : ∑ i, p i = 1) :
    diamondNorm ((pauliChannel p).map - LinearMap.id) ≤ 2 * (1 - p 0) :=
  diamondNorm_mixture_sub_id_le hp hp₁ norm_pauli_le_one rfl

theorem diamondNorm_depolarizingChannel_sub_id_le {p : ℝ} (hp : 0 ≤ p) (hp₁ : p ≤ 1) :
    diamondNorm ((depolarizingChannel p).map - LinearMap.id) ≤ 2 * p := by
  refine (diamondNorm_pauliChannel_sub_id_le (fun i => ?_) ?_).trans ?_
  · fin_cases i <;> simp <;> linarith
  · simp [Fin.sum_univ_four]
    ring
  simp

theorem diamondNorm_dephasingChannel_sub_id_le {p : ℝ} (hp : 0 ≤ p) (hp₁ : p ≤ 1) :
    diamondNorm ((dephasingChannel p).map - LinearMap.id) ≤ 2 * p := by
  refine (diamondNorm_mixture_sub_id_le (a := 0) (fun i => ?_) ?_ (fun i => ?_) rfl).trans ?_
  · fin_cases i <;> simp <;> linarith
  · simp
  · fin_cases i
    · exact norm_pauli_le_one 0
    exact norm_pauli_le_one 3
  simp

/-- Amplitude damping with decay probability `p` is at distance at most `3 p` from the identity. -/
theorem diamondNorm_amplitudeDamping_sub_id_le {p : ℝ} (hp : 0 ≤ p) (hp₁ : p ≤ 1) :
    diamondNorm ((amplitudeDampingChannel p).map - LinearMap.id) ≤ 3 * p := by
  set A : Matrix (ZMod 2) (ZMod 2) ℂ :=
    Matrix.diagonal fun a ↦ if a = 0 then 1 else ((√(1 - p) : ℝ) : ℂ) with hA
  set B : Matrix (ZMod 2) (ZMod 2) ℂ := ((√p : ℝ) : ℂ) • Matrix.single 0 1 1 with hB
  have hs₀ := Real.sqrt_nonneg (1 - p)
  have hs₁ : √(1 - p) ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  have hs : 1 - p ≤ √(1 - p) := by
    nlinarith [Real.mul_self_sqrt (show 0 ≤ 1 - p by linarith)]
  have h₁ : ‖A‖ ≤ 1 := by
    rw [hA, l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun a => ?_
    split_ifs
    · simp
    rwa [Complex.norm_real, Real.norm_of_nonneg hs₀]
  have h₂ : ‖A - 1‖ ≤ p := by
    rw [hA, ← Matrix.diagonal_one, Matrix.diagonal_sub, l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg hp).mpr fun a => ?_
    split_ifs
    · simpa using hp
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_le]
    constructor <;> linarith
  have h₃ : ‖B‖ * ‖B‖ ≤ p := by
    have : ‖B‖ ≤ √p := by
      rw [hB, norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg p)]
      refine mul_le_of_le_one_right (Real.sqrt_nonneg p) ?_
      exact (l2_opNorm_single_one _ _).le
    exact (mul_le_mul this this (norm_nonneg _) (Real.sqrt_nonneg p)).trans
      (Real.mul_self_sqrt hp).le
  have h : (amplitudeDampingChannel p).map - LinearMap.id =
      ((KrausFamily.single A).map - LinearMap.id) + sandwich B B := by
    rw [map_eq_sum_sandwich, map_eq_sum_sandwich]
    change ∑ i : Fin 2, _ - _ = ∑ _ : Unit, _ - _ + _
    rw [Fin.sum_univ_two, Fintype.sum_unique]
    change sandwich A A + sandwich B B - _ = sandwich A A - _ + _
    abel
  rw [h]
  refine (diamondNorm_add_le _ _).trans ?_
  linarith [diamondNorm_single_sub_id_le h₁, diamondNorm_sandwich_le B B]

end Qubit

/-! ### Independent noise on a register -/

section Register

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type} [∀ i, Fintype (X i)]
  [∀ i, DecidableEq (X i)]

theorem piMap_insert (Φ : ∀ i, Matrix (X i) (X i) ℂ →ₗ[ℂ] Matrix (X i) (X i) ℂ) {a : ι}
    {S : Finset ι} (ha : a ∉ S) :
    piMap (fun i => if i ∈ insert a S then Φ i else LinearMap.id) =
      piMap (Function.update (fun _ => LinearMap.id) a (Φ a)) ∘ₗ
        piMap (fun i => if i ∈ S then Φ i else LinearMap.id) := by
  rw [piMap_comp]
  refine congrArg piMap (funext fun i => ?_)
  by_cases hi : i = a
  · subst hi
    simp [ha]
  simp [hi]

theorem piMap_update_sub_id (a : ι) (φ : Matrix (X a) (X a) ℂ →ₗ[ℂ] Matrix (X a) (X a) ℂ) :
    piMap (Function.update (fun _ => LinearMap.id) a φ) - LinearMap.id =
      piMap (Function.update (fun _ => LinearMap.id) a (φ - LinearMap.id)) := by
  have h := (piMapMultilinear (X := X)).map_update_sub (fun _ => LinearMap.id) a φ LinearMap.id
  rw [show Function.update (fun i => (LinearMap.id : Matrix (X i) (X i) ℂ →ₗ[ℂ] _)) a
    LinearMap.id = fun _ => LinearMap.id from Function.update_eq_self a _] at h
  simp only [piMapMultilinear_apply] at h
  rw [h, piMap_id]

/-- Independent noise is as far from the identity as the noises of its sites together. -/
theorem diamondNorm_pi_sub_id_le {K : ∀ i, KrausFamily (X i) (X i)} (hK : ∀ i, (K i).IsTP) :
    diamondNorm ((KrausFamily.pi K).map - LinearMap.id) ≤
      ∑ i, diamondNorm ((K i).map - LinearMap.id) := by
  suffices h : ∀ S : Finset ι,
      diamondNorm (piMap (fun i => if i ∈ S then (K i).map else LinearMap.id) - LinearMap.id) ≤
        ∑ i ∈ S, diamondNorm ((K i).map - LinearMap.id) by
    have := h Finset.univ
    simpa only [Finset.mem_univ, ite_true, ← map_pi_eq_piMap] using this
  intro S
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, ite_false, piMap_id, sub_self, diamondNorm_zero,
      Finset.sum_empty, le_refl]
  | insert a S ha ih =>
    have h₄ : diamondNorm (piMap fun i => if i ∈ S then (K i).map else LinearMap.id) ≤ 1 :=
      (diamondNorm_piMap_ite_le _ _).trans
        (Finset.prod_le_one₀ (fun i _ => diamondNorm_nonneg _)
          fun i _ => diamondNorm_map_le_one (hK i))
    rw [piMap_insert _ ha, Finset.sum_insert ha, ← sub_add_sub_cancel _
      (piMap fun i => if i ∈ S then (K i).map else LinearMap.id) LinearMap.id]
    refine (diamondNorm_add_le _ _).trans (add_le_add ?_ ih)
    have h₃ := LinearMap.sub_comp (piMap fun i => if i ∈ S then (K i).map else LinearMap.id)
      (piMap (Function.update (fun _ => LinearMap.id) a (K a).map)) LinearMap.id
    rw [LinearMap.id_comp] at h₃
    rw [← h₃, piMap_update_sub_id]
    exact (diamondNorm_comp_le _ _).trans ((mul_le_of_le_one_right (diamondNorm_nonneg _) h₄).trans
      (diamondNorm_piMap_update_id_le a _))

end Register

end IndependentNoise
