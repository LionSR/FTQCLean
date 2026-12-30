/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.LinearAlgebra.Matrix.IsDiag
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Topology.Instances.Matrix

/-!
# Bias-preserving unitaries and continuous no-go theorem for arbitrary-dimension qudits

Guillaud and Mirrahimi (arXiv:1904.09474, Appendix A, Definition 1, Lemma 1 and Theorem 1)
proved that for two qubits, the bias-preserving unitaries form a group whose identity component
consists of diagonal unitaries, so no continuous bias-preserving evolution from `I` implements
`CNOT`. They assert the same for the Toffoli gate and for qudits without proof. Roy, Kolhe,
Lalitha and Kashyap (arXiv:2510.07532, Theorem 2.1) characterize the bias-preserving unitaries
on `n` qubits as the monomial unitary group (a permutation matrix times a diagonal unitary).

`FTQCLean.FT.Assumptions.BiasPreservingNoGo` proved the `n`-qubit no-go direction. This file
extends the entire framework to **arbitrary mixed-dimension qudit registers**
`Config d := ∀ j : ι, ZMod (d j)` (`d j ≥ 1`, arbitrary finite `ι`) and establishes the exact
characterizations in both directions:

* **Exact monomial-group classification** (`isBiasPreserving_iff_perm_mul_diag`): a unitary
  `V ∈ U(Config d)` conjugates every clock operator `Z_j = diag(χ(x_j))` to a diagonal matrix
  if and only if `V = permMatrix π * diagonal φ` for a permutation `π : Equiv.Perm (Config d)`
  and a phase vector `φ` (`∀ x, ‖φ x‖ = 1`), generalizing Roy–Kolhe–Lalitha–Kashyap
  (arXiv:2510.07532, Theorem 2.1) to arbitrary mixed-dimension qudits.
* **Subgroup structure and propagated-error equivalence** (`isBiasPreserving_one`,
  `isBiasPreserving_mul`, `isBiasPreserving_star`, `isBiasPreserving_propagated_iff`): the
  bias-preserving unitaries form a subgroup of `unitaryGroup (Config d) ℂ` (Guillaud–Mirrahimi,
  Appendix A, Lemma 1, for qudits), so preserving `Z`-bias along `U t` is equivalent to
  preserving `Z`-bias for the propagated-error evolution `U 1 * (U t)†`.
* **Exact identity component** (`isDiag_of_path`, `exists_path_of_isDiag`,
  `exists_biasPreserving_path_iff_isDiag`): a unitary `W ∈ U(Config d)` is reachable from `1`
  by a continuous bias-preserving path if and only if `W` is diagonal (Guillaud–Mirrahimi,
  Appendix A, Theorem 1, both directions, for arbitrary mixed-dimension qudits).
* **Concrete qudit gates** (`not_path_quditSUM`, `not_path_quditSwap`,
  `not_path_quditToffoli`, `exists_path_quditCZ`): for every dimension `m ≥ 2`, no continuous
  bias-preserving evolution implements the qudit `SUM` (`|a, b⟩ ↦ |a, b + a⟩`), qudit `SWAP`,
  or qudit Toffoli (`|a, b, c⟩ ↦ |a, b, c + a b⟩`), whereas the qudit `CZ` gate is continuously
  reachable via a bias-preserving path.
-/

open Matrix

namespace BiasNoGoQudit

section General

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℕ) [∀ j, NeZero (d j)]

/-- The computational basis of a mixed-dimension qudit register with local dimensions `d j`. -/
abbrev Config : Type _ := ∀ j : ι, ZMod (d j)

/-- The clock eigenvalue `exp(2π i x_j / d_j)` of qudit `j` on basis state `x`. -/
noncomputable def clockVal (j : ι) (x : Config d) : ℂ := ZMod.stdAddChar (x j)

/-- The clock operator `Z_j = diag(χ(x_j))` on qudit `j`. -/
noncomputable def Zop (j : ι) : Matrix (Config d) (Config d) ℂ := diagonal (clockVal d j)

/-- A unitary `V` is bias-preserving when `V Z_j V†` is diagonal for every qudit `j`. -/
def IsBiasPreserving (V : Matrix (Config d) (Config d) ℂ) : Prop :=
  V ∈ unitaryGroup (Config d) ℂ ∧ ∀ j : ι, (V * Zop d j * star V).IsDiag

/-- The permutation matrix `(P_π)_{a, x} = δ_{x, π a}` acting as `|π a⟩ ↦ |a⟩`. -/
def permMatrix (π : Equiv.Perm (Config d)) : Matrix (Config d) (Config d) ℂ :=
  Matrix.of fun a x => if x = π a then 1 else 0

variable {d}

omit [Fintype ι] [DecidableEq ι] in
theorem clockVal_inj {x y : Config d} (h : ∀ j, clockVal d j x = clockVal d j y) : x = y := by
  funext j
  exact ZMod.injective_stdAddChar (h j)

/-- Each row of a bias-preserving unitary has at most one nonzero entry. -/
theorem eq_of_entry_ne_zero {V : Matrix (Config d) (Config d) ℂ}
    (hV : IsBiasPreserving d V) {a x y : Config d} (hx : V a x ≠ 0) (hy : V a y ≠ 0) :
    x = y := by
  have hVV : star V * V = 1 := (mem_unitaryGroup_iff').mp hV.1
  refine clockVal_inj fun j => ?_
  set D := V * Zop d j * star V
  have hDV : D * V = V * Zop d j := by
    simp only [D, Matrix.mul_assoc, hVV, Matrix.mul_one]
  have key : ∀ w, V a w * clockVal d j w = D a a * V a w := by
    intro w
    have := congrFun (congrFun hDV a) w
    rw [Matrix.mul_apply, Matrix.mul_apply] at this
    rw [Finset.sum_eq_single a (fun b _ hb => by
      rw [show D a b = 0 from hV.2 j (Ne.symm hb), zero_mul]) (by simp)] at this
    rw [Finset.sum_eq_single w (fun b _ hb => by simp [Zop, diagonal_apply_ne _ hb])
      (by simp)] at this
    simpa [Zop] using this.symm
  have h1 := key x
  have h2 := key y
  rw [mul_comm (D a a)] at h1 h2
  rw [mul_left_cancel₀ hx h1, mul_left_cancel₀ hy h2]

/-- Every entry of a bias-preserving unitary has modulus `0` or `1`. -/
theorem norm_entry_eq_zero_or_one {V : Matrix (Config d) (Config d) ℂ}
    (hV : IsBiasPreserving d V) (a x : Config d) : ‖V a x‖ = 0 ∨ ‖V a x‖ = 1 := by
  by_cases hx : V a x = 0
  · left; simp [hx]
  right
  have hrow : ∑ y, V a y * star (V a y) = 1 := by
    have := congrFun (congrFun ((mem_unitaryGroup_iff).mp hV.1) a) a
    simpa [Matrix.mul_apply] using this
  rw [Finset.sum_eq_single x (fun y _ hy => by
    by_contra hne
    have hy0 : V a y ≠ 0 := fun h0 => hne (by simp [h0])
    exact hy (eq_of_entry_ne_zero hV hy0 hx)) (by simp)] at hrow
  rw [Complex.star_def, Complex.mul_conj'] at hrow
  have h2 : ‖V a x‖ ^ 2 = 1 := by exact_mod_cast hrow
  have h0 : 0 ≤ ‖V a x‖ := norm_nonneg _
  nlinarith [sq_nonneg (‖V a x‖ - 1), sq_nonneg (‖V a x‖ + 1)]

/-- Each column of a bias-preserving unitary has at most one nonzero entry. -/
theorem row_eq_of_entry_ne_zero {V : Matrix (Config d) (Config d) ℂ}
    (hV : IsBiasPreserving d V) {a b x : Config d} (ha : V a x ≠ 0) (hb : V b x ≠ 0) :
    a = b := by
  by_contra hab
  have hcol : ∑ c, star (V c x) * V c x = 1 := by
    have := congrFun (congrFun ((mem_unitaryGroup_iff').mp hV.1) x) x
    simpa [Matrix.mul_apply, conjTranspose_apply] using this
  have hnorm : ∀ c, star (V c x) * V c x = ((‖V c x‖ ^ 2 : ℝ) : ℂ) := fun c => by
    rw [Complex.star_def, mul_comm, Complex.mul_conj']; push_cast; rfl
  simp only [hnorm, ← Complex.ofReal_sum] at hcol
  have hsum : ∑ c : Config d, ‖V c x‖ ^ 2 = 1 := by exact_mod_cast hcol
  have ha1 : ‖V a x‖ = 1 :=
    (norm_entry_eq_zero_or_one hV a x).resolve_left (by simpa using ha)
  have hb1 : ‖V b x‖ = 1 :=
    (norm_entry_eq_zero_or_one hV b x).resolve_left (by simpa using hb)
  have hpair : ‖V a x‖ ^ 2 + ‖V b x‖ ^ 2 ≤ ∑ c : Config d, ‖V c x‖ ^ 2 := by
    have hsub : ({a, b} : Finset (Config d)) ⊆ Finset.univ := Finset.subset_univ _
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun c _ _ => sq_nonneg ‖V c x‖)
    rwa [Finset.sum_pair hab] at hle
  rw [ha1, hb1, hsum] at hpair
  norm_num at hpair

theorem permMatrix_mul_diagonal (π : Equiv.Perm (Config d)) (φ : Config d → ℂ) (a x : Config d) :
    (permMatrix d π * diagonal φ) a x = if x = π a then φ (π a) else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single x]
  · by_cases h : x = π a
    · subst h; simp [permMatrix]
    · simp [permMatrix, h]
  · intro y _ hy; simp [diagonal_apply_ne _ hy]
  · simp

theorem permMatrix_mul_diagonal_mem_unitary (π : Equiv.Perm (Config d)) {φ : Config d → ℂ}
    (hφ : ∀ x, ‖φ x‖ = 1) :
    permMatrix d π * diagonal φ ∈ unitaryGroup (Config d) ℂ := by
  have hstar : ∀ x, φ x * star (φ x) = 1 := fun x => by
    rw [Complex.star_def, Complex.mul_conj', hφ x]; norm_num
  set M := permMatrix d π * diagonal φ with hMdef
  have hM : ∀ a x, M a x = if x = π a then φ (π a) else 0 := permMatrix_mul_diagonal π φ
  rw [mem_unitaryGroup_iff]
  ext a b
  rw [Matrix.mul_apply, Finset.sum_eq_single (π a)]
  · simp only [star_eq_conjTranspose, conjTranspose_apply, hM, ↓reduceIte]
    by_cases hab : a = b
    · subst hab; rw [ite_eq_left rfl, hstar, Matrix.one_apply_eq]
    · have hne : π a ≠ π b := fun h => hab (π.injective h)
      simp [hab, hne]
  · intro x _ hx; rw [hM a x, ite_eq_right hx, zero_mul]
  · simp

/-- **Exact monomial-group classification of bias-preserving qudit unitaries** (generalizing
Roy–Kolhe–Lalitha–Kashyap, arXiv:2510.07532, Theorem 2.1, from qubits to arbitrary
mixed-dimension qudits): `V` is bias-preserving if and only if `V = P_π * D` for a permutation
matrix `P_π` and a diagonal unitary `D`. -/
theorem isBiasPreserving_iff_perm_mul_diag {V : Matrix (Config d) (Config d) ℂ} :
    IsBiasPreserving d V ↔
      ∃ (π : Equiv.Perm (Config d)) (φ : Config d → ℂ),
        (∀ x, ‖φ x‖ = 1) ∧ V = permMatrix d π * diagonal φ := by
  constructor
  · intro hV
    have hex : ∀ a : Config d, ∃ x : Config d, V a x ≠ 0 := by
      intro a
      by_contra h
      push Not at h
      have hrow : ∑ y, V a y * star (V a y) = 1 := by
        have := congrFun (congrFun ((mem_unitaryGroup_iff).mp hV.1) a) a
        simpa [Matrix.mul_apply] using this
      simp [h] at hrow
    choose f hf using hex
    have hinj : Function.Injective f := fun a b hab =>
      row_eq_of_entry_ne_zero hV (hf a) (hab ▸ hf b)
    let π : Equiv.Perm (Config d) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)
    let φ : Config d → ℂ := fun x => V (π.symm x) x
    refine ⟨π, φ, fun x => ?_, ?_⟩
    · have hne : V (π.symm x) x ≠ 0 := by
        have := hf (π.symm x)
        have hπ : f (π.symm x) = x := π.apply_symm_apply x
        rwa [hπ] at this
      exact (norm_entry_eq_zero_or_one hV (π.symm x) x).resolve_left (by simpa using hne)
    · ext a x
      rw [permMatrix_mul_diagonal]
      by_cases hx : x = π a
      · subst hx; simp [φ]
      · simp only [hx, ↓reduceIte]
        by_contra hne
        exact hx (eq_of_entry_ne_zero hV hne (hf a))
  · rintro ⟨π, φ, hφ, rfl⟩
    refine ⟨permMatrix_mul_diagonal_mem_unitary π hφ, fun j a b hab => ?_⟩
    set M := permMatrix d π * diagonal φ
    have hM : ∀ r c, M r c = if c = π r then φ (π r) else 0 := permMatrix_mul_diagonal π φ
    rw [Matrix.mul_apply, Finset.sum_eq_single (π b)]
    · rw [Matrix.mul_apply, Finset.sum_eq_single (π b)]
      · have hne : π b ≠ π a := fun h => hab (π.injective h.symm)
        rw [hM a (π b), ite_eq_right hne, zero_mul, zero_mul]
      · intro y _ hy
        simp only [Zop, diagonal_apply_ne _ hy, mul_zero]
      · simp
    · intro x _ hx
      rw [star_eq_conjTranspose, conjTranspose_apply, hM b x, ite_eq_right hx, star_zero, mul_zero]
    · simp

/-! ### Subgroup structure and propagated-error equivalence -/

theorem isBiasPreserving_one : IsBiasPreserving d (1 : Matrix (Config d) (Config d) ℂ) := by
  rw [isBiasPreserving_iff_perm_mul_diag]
  refine ⟨Equiv.refl _, fun _ => 1, fun _ => by simp, ?_⟩
  ext a x
  rw [permMatrix_mul_diagonal, Matrix.one_apply]
  by_cases h : a = x <;> simp [h, eq_comm]

theorem isBiasPreserving_mul {U V : Matrix (Config d) (Config d) ℂ}
    (hU : IsBiasPreserving d U) (hV : IsBiasPreserving d V) :
    IsBiasPreserving d (U * V) := by
  rw [isBiasPreserving_iff_perm_mul_diag] at hU hV ⊢
  obtain ⟨π₁, φ₁, hφ₁, rfl⟩ := hU
  obtain ⟨π₂, φ₂, hφ₂, rfl⟩ := hV
  refine ⟨π₁.trans π₂, fun x => φ₁ (π₂.symm x) * φ₂ x, fun x => by
    rw [norm_mul, hφ₁, hφ₂, mul_one], ?_⟩
  set M₁ := permMatrix d π₁ * diagonal φ₁
  set M₂ := permMatrix d π₂ * diagonal φ₂
  have hM₁ : ∀ r c, M₁ r c = if c = π₁ r then φ₁ (π₁ r) else 0 := permMatrix_mul_diagonal π₁ φ₁
  have hM₂ : ∀ r c, M₂ r c = if c = π₂ r then φ₂ (π₂ r) else 0 := permMatrix_mul_diagonal π₂ φ₂
  ext a x
  rw [Matrix.mul_apply, permMatrix_mul_diagonal, Finset.sum_eq_single (π₁ a)]
  · rw [hM₁, hM₂]
    by_cases hx : x = π₂ (π₁ a)
    · subst hx; simp
    · simp [hx]
  · intro y _ hy; rw [hM₁ a y, ite_eq_right hy, zero_mul]
  · simp

theorem isBiasPreserving_star {V : Matrix (Config d) (Config d) ℂ}
    (hV : IsBiasPreserving d V) : IsBiasPreserving d (star V) := by
  rw [isBiasPreserving_iff_perm_mul_diag] at hV ⊢
  obtain ⟨π, φ, hφ, rfl⟩ := hV
  refine ⟨π.symm, fun x => star (φ (π x)), fun x => by rw [norm_star, hφ], ?_⟩
  ext a x
  rw [star_eq_conjTranspose, conjTranspose_apply, permMatrix_mul_diagonal, permMatrix_mul_diagonal]
  have hiff : a = π x ↔ x = π.symm a :=
    ⟨fun h => by rw [h, Equiv.symm_apply_apply], fun h => by rw [h, Equiv.apply_symm_apply]⟩
  by_cases h : x = π.symm a
  · rw [ite_eq_left (hiff.2 h), ite_eq_left h, h, Equiv.apply_symm_apply]
  · rw [ite_eq_right (mt hiff.1 h), ite_eq_right h, star_zero]

/-- **Equivalence of forward-path and propagated-error bias preservation** (Guillaud–Mirrahimi,
arXiv:1904.09474, Appendix A, Lemma 1): for a unitary evolution `U : [0, 1] → U(Config d)` with
`U 0 = 1`, `U t` is bias-preserving for all `t` if and only if the propagated-error unitary
`U 1 * (U t)†` is bias-preserving for all `t`. -/
theorem isBiasPreserving_propagated_iff (U : unitInterval → Matrix (Config d) (Config d) ℂ)
    (hunit : ∀ t, U t ∈ unitaryGroup (Config d) ℂ) (h0 : U 0 = 1) :
    (∀ t, IsBiasPreserving d (U t)) ↔ ∀ t, IsBiasPreserving d (U 1 * star (U t)) := by
  constructor
  · intro h t
    exact isBiasPreserving_mul (h 1) (isBiasPreserving_star (h t))
  · intro h t
    have h1 : IsBiasPreserving d (U 1) := by
      have := h 0
      rwa [h0, star_one, Matrix.mul_one] at this
    have heq : U t = star (star (U 1) * (U 1 * star (U t))) := by
      have hUU : star (U 1) * U 1 = 1 := (mem_unitaryGroup_iff').mp (hunit 1)
      rw [← Matrix.mul_assoc, hUU, Matrix.one_mul, star_star]
    rw [heq]
    exact isBiasPreserving_star (isBiasPreserving_mul (isBiasPreserving_star h1) (h t))

/-! ### Exact characterization of the identity component -/

/-- **No bias-preserving continuous evolution of arbitrary-dimension qudits leaves the diagonal
unitaries** (Guillaud–Mirrahimi, arXiv:1904.09474, Appendix A, Theorem 1, generalized to
arbitrary mixed-dimension qudits). -/
theorem isDiag_of_path (U : unitInterval → Matrix (Config d) (Config d) ℂ) (hU : Continuous U)
    (h0 : U 0 = 1) (hbp : ∀ t, IsBiasPreserving d (U t)) (t : unitInterval) :
    (U t).IsDiag := by
  intro a x hax
  have hf : Continuous fun s => ‖U s a x‖ :=
    continuous_norm.comp ((continuous_apply x).comp ((continuous_apply a).comp hU))
  by_contra hne
  have h1 : ‖U t a x‖ = 1 :=
    (norm_entry_eq_zero_or_one (hbp t) a x).resolve_left (by simpa using hne)
  have hzero : ‖U 0 a x‖ = 0 := by rw [h0]; simp [one_apply_ne hax]
  obtain ⟨s, hs⟩ := intermediate_value_univ 0 t hf
    (show (1 / 2 : ℝ) ∈ Set.Icc ‖U 0 a x‖ ‖U t a x‖ by rw [hzero, h1]; constructor <;> norm_num)
  rcases norm_entry_eq_zero_or_one (hbp s) a x with h | h <;>
    · simp only at hs; rw [h] at hs; norm_num at hs

/-- Propagated-error form of `isDiag_of_path`: if `U 1 * (U t)†` preserves `Z`-bias for all `t`,
then every `U t` (and in particular `U 1`) is diagonal. -/
theorem isDiag_of_propagated_path (U : unitInterval → Matrix (Config d) (Config d) ℂ)
    (hU : Continuous U) (hunit : ∀ t, U t ∈ unitaryGroup (Config d) ℂ) (h0 : U 0 = 1)
    (hprop : ∀ t, IsBiasPreserving d (U 1 * star (U t))) (t : unitInterval) :
    (U t).IsDiag :=
  isDiag_of_path U hU h0 ((isBiasPreserving_propagated_iff U hunit h0).2 hprop) t

/-- Every diagonal unitary is bias-preserving. -/
theorem isBiasPreserving_of_isDiag {W : Matrix (Config d) (Config d) ℂ}
    (hW : W ∈ unitaryGroup (Config d) ℂ) (hd : W.IsDiag) : IsBiasPreserving d W := by
  refine ⟨hW, fun j a b hab => ?_⟩
  simp only [Matrix.mul_apply, star_eq_conjTranspose, conjTranspose_apply, Zop]
  rw [Finset.sum_eq_single b]
  · rw [Finset.sum_eq_single b]
    · rw [hd hab, zero_mul, zero_mul]
    · intro y _ hy; simp only [diagonal_apply_ne _ hy, mul_zero]
    · simp
  · intro x _ hx; rw [hd (Ne.symm hx), star_zero, mul_zero]
  · simp

/-- **Converse**: every diagonal unitary is reachable from `1` by a continuous bias-preserving
path (via diagonal phase interpolation `t ↦ diag(exp(i t arg(W_{xx})))`). -/
theorem exists_path_of_isDiag {W : Matrix (Config d) (Config d) ℂ}
    (hW : W ∈ unitaryGroup (Config d) ℂ) (hd : W.IsDiag) :
    ∃ U : unitInterval → Matrix (Config d) (Config d) ℂ,
      Continuous U ∧ U 0 = 1 ∧ U 1 = W ∧ ∀ t, IsBiasPreserving d (U t) := by
  let U : unitInterval → Matrix (Config d) (Config d) ℂ :=
    fun t => diagonal fun x => Complex.exp (((t : ℝ) * Complex.arg (W x x) : ℝ) * Complex.I)
  have hnormW : ∀ x, ‖W x x‖ = 1 := by
    intro x
    have hrow : ∑ y, W x y * star (W x y) = 1 := by
      have := congrFun (congrFun ((mem_unitaryGroup_iff).mp hW) x) x
      simpa [Matrix.mul_apply] using this
    rw [Finset.sum_eq_single x (fun y _ hy => by rw [hd (Ne.symm hy), zero_mul]) (by simp),
      Complex.star_def, Complex.mul_conj'] at hrow
    have h2 : ‖W x x‖ ^ 2 = 1 := by exact_mod_cast hrow
    have h0 : 0 ≤ ‖W x x‖ := norm_nonneg _
    nlinarith [sq_nonneg (‖W x x‖ - 1), sq_nonneg (‖W x x‖ + 1)]
  have hU_unit : ∀ t, U t ∈ unitaryGroup (Config d) ℂ := by
    intro t
    have hnorm : ∀ x, ‖Complex.exp (((t : ℝ) * Complex.arg (W x x) : ℝ) * Complex.I)‖ = 1 :=
      fun x => Complex.norm_exp_ofReal_mul_I _
    have heq : U t = permMatrix d (Equiv.refl _) *
        diagonal (fun x => Complex.exp (((t : ℝ) * Complex.arg (W x x) : ℝ) * Complex.I)) := by
      ext a x
      rw [permMatrix_mul_diagonal]
      by_cases h : a = x
      · subst h; simp [U]
      · simp [U, diagonal_apply_ne _ h, Ne.symm h]
    rw [heq]
    exact permMatrix_mul_diagonal_mem_unitary (Equiv.refl _) hnorm
  refine ⟨U, ?_, ?_, ?_, fun t => isBiasPreserving_of_isDiag (hU_unit t) (isDiag_diagonal _)⟩
  · refine continuous_pi fun a => continuous_pi fun x => ?_
    by_cases h : a = x
    · subst h
      simp only [U, diagonal_apply_eq]
      exact Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_subtypeVal.mul continuous_const)).mul
          continuous_const)
    · simp only [U, diagonal_apply_ne _ h]
      exact continuous_const
  · ext a x
    by_cases h : a = x
    · subst h; simp [U]
    · simp [U, diagonal_apply_ne _ h, Matrix.one_apply_ne h]
  · ext a x
    by_cases h : a = x
    · subst h
      simp only [U, diagonal_apply_eq, Set.Icc.coe_one, one_mul]
      have harg := Complex.norm_mul_exp_arg_mul_I (W a a)
      rwa [hnormW a, Complex.ofReal_one, one_mul] at harg
    · simp [U, diagonal_apply_ne _ h, hd h]

/-- **Exact characterization of the identity component of bias-preserving qudit unitaries**
(Guillaud–Mirrahimi, arXiv:1904.09474, Appendix A, Theorem 1, both directions, for arbitrary
mixed-dimension qudits): a unitary `W ∈ U(Config d)` is reachable from `1` by a continuous
bias-preserving path if and only if `W` is diagonal. -/
theorem exists_biasPreserving_path_iff_isDiag {W : Matrix (Config d) (Config d) ℂ}
    (hW : W ∈ unitaryGroup (Config d) ℂ) :
    (∃ U : unitInterval → Matrix (Config d) (Config d) ℂ,
      Continuous U ∧ U 0 = 1 ∧ U 1 = W ∧ ∀ t, IsBiasPreserving d (U t)) ↔ W.IsDiag :=
  ⟨fun ⟨U, hU, h0, h1, hbp⟩ => h1 ▸ isDiag_of_path U hU h0 hbp 1,
   exists_path_of_isDiag hW⟩

end General

/-! ### Concrete homogeneous `m`-dimensional qudit gates -/

section ConcreteQudit

/-- Equal-dimension register of `n` qudits of dimension `m`. -/
abbrev UniformDim (n m : ℕ) : Fin n → ℕ := fun _ => m

/-- The two-qudit `SUM` gate (`|a, b⟩ ↦ |a, b + a⟩`) in dimension `m`. -/
def quditSUM (m : ℕ) [NeZero m] :
    Matrix (Config (UniformDim 2 m)) (Config (UniformDim 2 m)) ℂ :=
  Matrix.of fun a x => if a = ![x 0, x 1 + x 0] then 1 else 0

/-- The two-qudit `SWAP` gate (`|a, b⟩ ↦ |b, a⟩`) in dimension `m`. -/
def quditSwap (m : ℕ) [NeZero m] :
    Matrix (Config (UniformDim 2 m)) (Config (UniformDim 2 m)) ℂ :=
  Matrix.of fun a x => if a = ![x 1, x 0] then 1 else 0

/-- The three-qudit Toffoli gate (`|a, b, c⟩ ↦ |a, b, c + a * b⟩`) in dimension `m`. -/
def quditToffoli (m : ℕ) [NeZero m] :
    Matrix (Config (UniformDim 3 m)) (Config (UniformDim 3 m)) ℂ :=
  Matrix.of fun a x => if a = ![x 0, x 1, x 2 + x 0 * x 1] then 1 else 0

/-- The two-qudit controlled-`Z` gate `diag(χ(x_0 * x_1))` in dimension `m`. -/
noncomputable def quditCZ (m : ℕ) [NeZero m] :
    Matrix (Config (UniformDim 2 m)) (Config (UniformDim 2 m)) ℂ :=
  diagonal fun x => ZMod.stdAddChar (x 0 * x 1)

theorem one_ne_zero_zmod {m : ℕ} (hm : 2 ≤ m) : (1 : ZMod m) ≠ 0 := by
  have : NeZero m := ⟨by omega⟩
  intro h
  have hdvd : m ∣ 1 := (ZMod.natCast_eq_zero_iff 1 m).1 (by simpa using h)
  have hle : m ≤ 1 := Nat.le_of_dvd Nat.one_pos hdvd
  omega

theorem not_isDiag_quditSUM {m : ℕ} [NeZero m] (hm : 2 ≤ m) : ¬ (quditSUM m).IsDiag := by
  intro h
  have h10 : (1 : ZMod m) ≠ 0 := one_ne_zero_zmod hm
  have hne : (![(1 : ZMod m), 1] : Config (UniformDim 2 m)) ≠ ![1, 0] := fun hEq =>
    h10 (by simpa using congrFun hEq 1)
  have hzero := h hne
  have heq : (![(1 : ZMod m), 1] : Config (UniformDim 2 m)) =
      ![(![(1 : ZMod m), 0] : Config (UniformDim 2 m)) 0,
        (![(1 : ZMod m), 0] : Config (UniformDim 2 m)) 1 +
        (![(1 : ZMod m), 0] : Config (UniformDim 2 m)) 0] := by
    funext i; fin_cases i <;> simp
  simp [quditSUM, heq] at hzero

theorem not_isDiag_quditSwap {m : ℕ} [NeZero m] (hm : 2 ≤ m) : ¬ (quditSwap m).IsDiag := by
  intro h
  have h10 : (1 : ZMod m) ≠ 0 := one_ne_zero_zmod hm
  have hne : (![(0 : ZMod m), 1] : Config (UniformDim 2 m)) ≠ ![1, 0] := fun hEq =>
    h10 (by simpa using (congrFun hEq 0).symm)
  have hzero := h hne
  have heq : (![(0 : ZMod m), 1] : Config (UniformDim 2 m)) =
      ![(![(1 : ZMod m), 0] : Config (UniformDim 2 m)) 1,
        (![(1 : ZMod m), 0] : Config (UniformDim 2 m)) 0] := by
    funext i; fin_cases i <;> simp
  simp [quditSwap, heq] at hzero

theorem not_isDiag_quditToffoli {m : ℕ} [NeZero m] (hm : 2 ≤ m) :
    ¬ (quditToffoli m).IsDiag := by
  intro h
  have h10 : (1 : ZMod m) ≠ 0 := one_ne_zero_zmod hm
  have hne : (![(1 : ZMod m), 1, 1] : Config (UniformDim 3 m)) ≠ ![1, 1, 0] := fun hEq =>
    h10 (by simpa using congrFun hEq 2)
  have hzero := h hne
  have heq : (![(1 : ZMod m), 1, 1] : Config (UniformDim 3 m)) =
      ![(![(1 : ZMod m), 1, 0] : Config (UniformDim 3 m)) 0,
        (![(1 : ZMod m), 1, 0] : Config (UniformDim 3 m)) 1,
        (![(1 : ZMod m), 1, 0] : Config (UniformDim 3 m)) 2 +
        (![(1 : ZMod m), 1, 0] : Config (UniformDim 3 m)) 0 *
        (![(1 : ZMod m), 1, 0] : Config (UniformDim 3 m)) 1] := by
    funext i; fin_cases i <;> simp
  simp [quditToffoli, heq] at hzero

/-- **No bias-preserving continuous evolution implements the qudit `SUM` gate** for any
dimension `m ≥ 2` (asserted without proof by Guillaud–Mirrahimi, arXiv:1904.09474, Appendix A). -/
theorem not_path_quditSUM {m : ℕ} [NeZero m] (hm : 2 ≤ m)
    (U : unitInterval → Matrix (Config (UniformDim 2 m)) (Config (UniformDim 2 m)) ℂ)
    (hU : Continuous U) (h0 : U 0 = 1) (hbp : ∀ t, IsBiasPreserving (UniformDim 2 m) (U t)) :
    U 1 ≠ quditSUM m := fun h1 =>
  not_isDiag_quditSUM hm (h1 ▸ isDiag_of_path U hU h0 hbp 1)

/-- **No bias-preserving continuous evolution implements the qudit `SWAP` gate** for any
dimension `m ≥ 2`. -/
theorem not_path_quditSwap {m : ℕ} [NeZero m] (hm : 2 ≤ m)
    (U : unitInterval → Matrix (Config (UniformDim 2 m)) (Config (UniformDim 2 m)) ℂ)
    (hU : Continuous U) (h0 : U 0 = 1) (hbp : ∀ t, IsBiasPreserving (UniformDim 2 m) (U t)) :
    U 1 ≠ quditSwap m := fun h1 =>
  not_isDiag_quditSwap hm (h1 ▸ isDiag_of_path U hU h0 hbp 1)

/-- **No bias-preserving continuous evolution implements the qudit Toffoli gate** for any
dimension `m ≥ 2` (asserted without proof by Guillaud–Mirrahimi, arXiv:1904.09474, Section I
and Appendix A). -/
theorem not_path_quditToffoli {m : ℕ} [NeZero m] (hm : 2 ≤ m)
    (U : unitInterval → Matrix (Config (UniformDim 3 m)) (Config (UniformDim 3 m)) ℂ)
    (hU : Continuous U) (h0 : U 0 = 1) (hbp : ∀ t, IsBiasPreserving (UniformDim 3 m) (U t)) :
    U 1 ≠ quditToffoli m := fun h1 =>
  not_isDiag_quditToffoli hm (h1 ▸ isDiag_of_path U hU h0 hbp 1)

/-- **Positive counterpart**: the qudit `CZ` gate IS continuously reachable from `1` by a
bias-preserving evolution in every dimension `m ≥ 1`. -/
theorem exists_path_quditCZ (m : ℕ) [NeZero m] :
    ∃ U : unitInterval → Matrix (Config (UniformDim 2 m)) (Config (UniformDim 2 m)) ℂ,
      Continuous U ∧ U 0 = 1 ∧ U 1 = quditCZ m ∧
      ∀ t, IsBiasPreserving (UniformDim 2 m) (U t) := by
  have hnorm : ∀ x : Config (UniformDim 2 m), ‖(ZMod.stdAddChar (x 0 * x 1) : ℂ)‖ = 1 := fun x =>
    Complex.norm_eq_one_of_pow_eq_one (by
      rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul,
        AddChar.map_zero_eq_one]) (NeZero.ne m)
  have hCZ_unit : quditCZ m ∈ unitaryGroup (Config (UniformDim 2 m)) ℂ := by
    have heq : quditCZ m = permMatrix (UniformDim 2 m) (Equiv.refl _) *
        diagonal (fun x => ZMod.stdAddChar (x 0 * x 1)) := by
      ext a x
      rw [permMatrix_mul_diagonal]
      by_cases h : a = x
      · subst h; simp [quditCZ]
      · simp [quditCZ, diagonal_apply_ne _ h, Ne.symm h]
    rw [heq]
    exact permMatrix_mul_diagonal_mem_unitary (Equiv.refl _) hnorm
  exact exists_path_of_isDiag hCZ_unit (isDiag_diagonal _)

end ConcreteQudit

end BiasNoGoQudit
