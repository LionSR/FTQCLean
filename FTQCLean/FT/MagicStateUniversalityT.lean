/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MagicStateUniversality
import FTQCLean.FT.BravyiKitaevRandomWalk
import FTQCLean.FT.BravyiKitaevAngles
import FTQCLean.FT.UniversalityGeneral

/-!
# Universality from distilled `T`-type magic states

Bravyi–Kitaev (quant-ph/0403025v2, Theorem 1 and §3) conclude from the convergence of the
five-to-one distillation that Clifford operations together with copies of a noisy `T`-type state
`ρ` simulate universal quantum computation. Their §3 builds the non-Clifford gate in two steps:
two `T`-type states are converted into the state `|A_{-π/6}⟩ = (|0⟩ + e^{-iπ/6}|1⟩)/√2` by a
`Z ⊗ Z` measurement with outcome `+1`, a `XOR` and a Hadamard gate; each use of this state in the
gadget `θ` applies `Λ(e^{∓iπ/6})` with probability `1/2` each, a random walk on `ℤ_12` repeated
until the target power is reached. This file composes these steps with the distilled states.

* `walkMap j τ k x`: the walk on qubit `j` with resource `τ`, started at the residue `x` that is
  still to be applied, with at most `k` further uses (the walk stops at the target and aborts at
  the budget); `walkMap_ideal`: with the ideal resource it applies `Λ^{1-x}` with probability
  `succProb k x = 1 - avoidCount 1 k x / 2^k`; `one_sub_pow_le_succProb`: the abort probability
  decays exponentially in the budget (`BKRandomWalk.prob_avoid_zmod_le`).
* `lam_notMem_clifford`: `Λ(e^{-iπ/6})` is not a Clifford gate, so with the Clifford group it
  generates a dense subgroup (`dense_wordGroup`, from
  `Universality.dense_unitary_of_clifford_le_of_onSite`).
* `runW τ K gs`: a word `gs` of Clifford gates and walk steps, each walk run with budget `K`;
  `exists_runW_approx`: if the resources `τ_r` tend to `|A_{-π/6}⟩⟨A_{-π/6}|/2`, then for every
  unitary `U` and `δ > 0` some word and budget give `‖runW (τ_r) K gs X - U X U†‖ ≤ δ ‖X‖` for
  every `X` and all large `r` (operator norm of matrices).
* `projRPlus_eq_ketBra`, `resource_projRPlus`: the normalized conversion `resource` of two copies
  of the ideal `T`-type state is `|A_{-π/6}⟩⟨A_{-π/6}|/2`; `tendsto_resource`: it is continuous
  there.
* `bk_theorem1_universal`: **Bravyi–Kitaev Theorem 1**: for `F_T(ρ)² > (1 + √(3/7))/2`, every
  level of the five-to-one protocol on `ρ^{⊗5^r}` accepts with positive probability, and the
  channel implemented with the converted normalized accepted outputs approximates every unitary to
  any accuracy for `r` large.

The conversion keeps the outcome `+1` of the `Z ⊗ Z` measurement and is normalized by its
probability, as in §3, where a failed attempt is repeated with a fresh pair. The walk is not
post-selected: an aborted walk contributes nothing, and its weight is bounded by the budget.
The conversion holds up to the global phase `e^{iπ/12}` (`hadamard_gammaKet`), which does not
change the state; this is recorded in `docs/paper-gaps/bk05_t_gadget_phase.tex`.

Source: S. Bravyi, A. Kitaev, *Universal quantum computation with ideal Clifford gates and noisy
ancillas*, quant-ph/0403025v2, Theorem 1 and §3 (the conversion of `T`-type states to
`|A_{-π/6}⟩` and the gadget `θ` with its random walk on `ℤ_12`).
-/

open Matrix Filter Topology
open scoped Kronecker

namespace MagicUniversality

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

section Walk

variable {q : ℕ} [NeZero q] (ω : ℂ)

/-- The character `n ↦ ω^{n}` of `ℤ_q`, for `ω^q = 1`. -/
noncomputable def chi (n : ZMod q) : ℂ := ω ^ n.val

variable {ω}

theorem chi_add (hω : ω ^ q = 1) (a b : ZMod q) : chi ω (a + b) = chi ω a * chi ω b := by
  rw [chi, chi, chi, ZMod.val_add, ← pow_add]
  conv_rhs => rw [← Nat.mod_add_div (a.val + b.val) q, pow_add, pow_mul, hω, one_pow, mul_one]

omit [NeZero q] in
theorem chi_zero : chi ω (0 : ZMod q) = 1 := by simp [chi]

theorem chi_neg_mul_self (hω : ω ^ q = 1) (a : ZMod q) : chi ω (-a) * chi ω a = 1 := by
  rw [← chi_add hω, neg_add_cancel, chi_zero]

variable (ω) in
/-- The phase gate `Λ(ω^n) = diag(1, ω^n)` on qubit `j`. -/
noncomputable def lamPow (j : ι) (n : ZMod q) : Matrix (ι → F2) (ι → F2) ℂ :=
  Matrix.diagonal fun x ↦ chi ω n ^ (x j).val

theorem lamPow_add (hω : ω ^ q = 1) (j : ι) (a b : ZMod q) :
    lamPow ω j (a + b) = lamPow ω j a * lamPow ω j b := by
  rw [lamPow, lamPow, lamPow, Matrix.diagonal_mul_diagonal]
  congr 1
  funext x
  rw [chi_add hω, mul_pow]

omit [DecidableEq ι] [NeZero q] in
theorem lamPow_zero (j : ι) : lamPow ω j (0 : ZMod q) = 1 := by
  simp [lamPow, chi_zero]

/-- The outcome `b` of the `θ`-gadget moves the walk by `+1` (`b = 0`) or `-1` (`b = 1`). -/
def stepZ (b : F2) : ZMod q := if b = 0 then 1 else -1

variable (ω) in
/-- The resource state `|0⟩ + ω|1⟩` (unnormalized). -/
def aSt : F2 → ℂ := fun c ↦ ω ^ c.val

theorem twist_aSt [Fact (1 < q)] (hω : ω ^ q = 1) (hω' : star ω * ω = 1) (j : ι) (b : F2)
    (ρ : Matrix (ι → F2) (ι → F2) ℂ) :
    twist j b ((1 / 2 : ℂ) • MagicTwirl.ketBra (aSt ω)) ρ =
      (1 / 2 : ℂ) • (lamPow ω j (stepZ b : ZMod q) * ρ * (lamPow ω j (stepZ b : ZMod q))ᴴ) := by
  have h1 : chi ω (1 : ZMod q) = ω := by simp [chi, ZMod.val_one]
  have hm1 : chi ω (-1 : ZMod q) = star ω := by
    have h := chi_neg_mul_self hω (1 : ZMod q)
    rw [h1] at h
    have hω0 : ω ≠ 0 := by rintro rfl; simp at hω'
    calc chi ω (-1) = chi ω (-1) * ω * star ω := by
          rw [mul_assoc, mul_comm ω, hω', mul_one]
      _ = star ω := by rw [h, one_mul]
  have hω'' : ω * star ω = 1 := by rw [mul_comm]; exact hω'
  ext x y
  simp only [twist, Matrix.of_apply, Matrix.smul_apply, MagicTwirl.ketBra, Matrix.vecMulVec_apply,
    aSt, Pi.star_apply, smul_eq_mul, lamPow, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.diagonal_conjTranspose, Pi.star_apply, stepZ, star_pow]
  rcases F2.eq_zero_or_eq_one b with rfl | rfl
  · simp only [↓reduceIte, zero_add, h1]
    ring
  · simp only [show (1 : F2) ≠ 0 by decide, ↓reduceIte, hm1, star_star]
    rcases F2.eq_zero_or_eq_one (x j) with hx | hx <;>
      rcases F2.eq_zero_or_eq_one (y j) with hy | hy <;>
      simp only [hx, hy, show (1 : F2) + 1 = 0 by decide, add_zero,
        show (0 : F2).val = 0 from rfl, show (1 : F2).val = 1 from rfl, pow_zero, pow_one] <;>
      first
      | ring1
      | linear_combination (1 / 2 : ℂ) * ρ x y * hω'
      | linear_combination (-1 / 2 : ℂ) * ρ x y * hω'

/-- The uncorrected branch `b` of the gadget as a bilinear map of the ancilla `τ` and the data
`ρ`: by `trAnc_meas` it is `CNOT` from qubit `j` to the ancilla, the outcome `b` of the ancilla
`Z` measurement, and discarding the ancilla. -/
noncomputable def twistBil (j : ι) (b : F2) :
    Matrix F2 F2 ℂ →ₗ[ℂ] Matrix (ι → F2) (ι → F2) ℂ →ₗ[ℂ] Matrix (ι → F2) (ι → F2) ℂ :=
  LinearMap.mk₂ ℂ (twist j b) (twist_add_left j b) (twist_smul_left j b) (twist_add_right j b)
    (twist_smul_right j b)

theorem twistBil_apply (j : ι) (b : F2) (τ : Matrix F2 F2 ℂ) (ρ : Matrix (ι → F2) (ι → F2) ℂ) :
    twistBil j b τ ρ =
      trAnc (ancProjZ b * couple j * (ρ ⊗ₖ τ) * (ancProjZ b * couple j)ᴴ) :=
  (trAnc_meas j b τ ρ).symm

variable (q) in
/-- **The random walk of the `θ`-gadget with a budget of `k` steps** (Bravyi–Kitaev, §3), from the
position `x ∈ ℤ_q` (the exponent of `Λ(ω)` applied so far): stop when `x = 1`; otherwise, if
steps remain, run the gadget with a fresh ancilla `τ` and continue from `x ± 1` according to the
outcome; with no steps left, abort (the zero map). -/
noncomputable def walkMap (j : ι) (τ : Matrix F2 F2 ℂ) :
    ℕ → ZMod q → Matrix (ι → F2) (ι → F2) ℂ →ₗ[ℂ] Matrix (ι → F2) (ι → F2) ℂ
  | 0, x => if x = 1 then LinearMap.id else 0
  | k + 1, x => if x = 1 then LinearMap.id else
      ∑ b : F2, walkMap j τ k (x + stepZ b) ∘ₗ twistBil j b τ

/-- The success probability `1 - #(avoiding outcome sequences)/2^k` of the walk. -/
noncomputable def succProb (k : ℕ) (x : ZMod q) : ℝ :=
  1 - (BKRandomWalk.avoidCount (1 : ZMod q) k x : ℝ) / 2 ^ k

/-- **The walk with ideal resource states**: it applies `Λ(ω)^{1 - x}`, weighted by its success
probability. -/
theorem walkMap_ideal [Fact (1 < q)] (hω : ω ^ q = 1) (hω' : star ω * ω = 1) (j : ι) :
    ∀ (k : ℕ) (x : ZMod q) (ρ : Matrix (ι → F2) (ι → F2) ℂ),
      walkMap q j ((1 / 2 : ℂ) • MagicTwirl.ketBra (aSt ω)) k x ρ =
        (succProb k x : ℂ) • (lamPow ω j (1 - x) * ρ * (lamPow ω j (1 - x))ᴴ)
  | 0, x, ρ => by
    by_cases hx : x = 1
    · subst hx; simp [walkMap, succProb, BKRandomWalk.avoidCount, lamPow_zero]
    · simp [walkMap, succProb, BKRandomWalk.avoidCount, hx]
  | k + 1, x, ρ => by
    by_cases hx : x = 1
    · subst hx; simp [walkMap, succProb, BKRandomWalk.avoidCount, lamPow_zero]
    · have hstep : ∀ b : F2, walkMap q j ((1 / 2 : ℂ) • MagicTwirl.ketBra (aSt ω)) k
          (x + stepZ b) (twistBil j b ((1 / 2 : ℂ) • MagicTwirl.ketBra (aSt ω)) ρ) =
          ((1 / 2 : ℂ) * succProb k (x + stepZ b)) •
            (lamPow ω j (1 - x) * ρ * (lamPow ω j (1 - x))ᴴ) := by
        intro b
        change walkMap q j _ k _ (twist j b _ ρ) = _
        rw [twist_aSt hω hω', LinearMap.map_smul, walkMap_ideal hω hω' j k, smul_smul]
        apply congrArg (((1 / 2 : ℂ) * succProb k (x + stepZ b)) • ·)
        have hsplit : (1 : ZMod q) - x = (1 - (x + stepZ b)) + stepZ b := by ring
        rw [hsplit, lamPow_add hω, Matrix.conjTranspose_mul]
        simp only [Matrix.mul_assoc]
      simp only [walkMap, hx, ↓reduceIte]
      rw [LinearMap.sum_apply]
      simp only [LinearMap.comp_apply, hstep, ← Finset.sum_smul]
      apply congrArg (· • (lamPow ω j (1 - x) * ρ * (lamPow ω j (1 - x))ᴴ))
      rw [F2.sum_eq]
      simp only [succProb, BKRandomWalk.avoidCount, hx, ↓reduceIte, stepZ,
        show (1 : F2) ≠ 0 by decide, sub_eq_add_neg]
      push_cast
      ring

omit [NeZero q] in
theorem succProb_le_one (k : ℕ) (x : ZMod q) : succProb k x ≤ 1 := by
  rw [succProb]
  have : (0 : ℝ) ≤ (BKRandomWalk.avoidCount (1 : ZMod q) k x : ℝ) / 2 ^ k := by positivity
  linarith

omit [NeZero q] in
theorem succProb_nonneg (k : ℕ) (x : ZMod q) : 0 ≤ succProb k x := by
  rw [succProb, sub_nonneg, div_le_one (by positivity)]
  have h := BKRandomWalk.avoidCount_le_pow (t := (1 : ZMod q)) (N := 0) (B := 1)
    (fun y ↦ by simp only [BKRandomWalk.avoidCount]; split_ifs <;> simp) k x
  simp only [zero_add, mul_one] at h
  exact_mod_cast h

/-- **Exponential tail** (Bravyi–Kitaev, §3, the walk on `ℤ_q`): after `m (q - 1)` steps from
any `x` the walk has reached `1` with probability at least `1 - (1 - 2^{-(q-1)})^m`. -/
theorem one_sub_pow_le_succProb (m : ℕ) (x : ZMod q) :
    1 - (1 - ((2 : ℝ) ^ (q - 1))⁻¹) ^ m ≤ succProb (m * (q - 1)) x := by
  have h := BKRandomWalk.prob_avoid_zmod_le (q := q) m 0 x
  rw [BKRandomWalk.card_avoid_eq, add_zero] at h
  rw [succProb]
  linarith

open scoped Matrix.Norms.L2Operator

set_option linter.unusedFintypeInType false in
omit [DecidableEq ι] in
theorem continuous_twistBil (j : ι) (b : F2) :
    Continuous fun τ : Matrix F2 F2 ℂ ↦ LinearMap.toContinuousLinearMap (twistBil j b τ) :=
  LinearMap.continuous_of_finiteDimensional
    ((LinearMap.toContinuousLinearMap : _ ≃ₗ[ℂ] _).toLinearMap ∘ₗ twistBil j b)

set_option linter.unusedFintypeInType false in
set_option linter.unusedDecidableInType false in
omit [NeZero q] in
/-- The walk depends continuously on the resource state. -/
theorem continuous_walkMap (j : ι) : ∀ (k : ℕ) (x : ZMod q),
    Continuous fun τ : Matrix F2 F2 ℂ ↦ LinearMap.toContinuousLinearMap (walkMap q j τ k x)
  | 0, x => continuous_const (y := LinearMap.toContinuousLinearMap
      (if x = 1 then LinearMap.id else 0))
  | k + 1, x => by
    by_cases hx : x = 1
    · have h : ∀ τ : Matrix F2 F2 ℂ, walkMap q j τ (k + 1) x = LinearMap.id := fun τ ↦ by
        simp [walkMap, hx]
      simp only [h]
      exact continuous_const (y := LinearMap.toContinuousLinearMap LinearMap.id)
    · have h : ∀ τ : Matrix F2 F2 ℂ, LinearMap.toContinuousLinearMap (walkMap q j τ (k + 1) x) =
          ∑ b : F2, (LinearMap.toContinuousLinearMap (walkMap q j τ k (x + stepZ b))).comp
            (LinearMap.toContinuousLinearMap (twistBil j b τ)) := fun τ ↦ by
        simp only [walkMap, hx, ↓reduceIte, map_sum]
        rfl
      simp only [h]
      exact continuous_finsetSum _ fun b _ ↦
        (continuous_walkMap j k _).clm_comp (continuous_twistBil j b)

end Walk


/-! ### The phase `ω = e^{-iπ/6}` of the `T`-type gadget -/

section Omega

/-- `ω = e^{-iπ/6}`, the phase of the gate `Λ(e^{-iπ/6})` realized from `T`-type states
(Bravyi–Kitaev, §3). -/
noncomputable def ω12 : ℂ := Complex.exp (((-(Real.pi / 6) : ℝ) : ℂ) * Complex.I)

theorem ω12_pow : ω12 ^ 12 = 1 := by
  rw [ω12, ← Complex.exp_natCast_mul, Complex.exp_eq_one_iff]
  exact ⟨-1, by push_cast; ring⟩

theorem star_ω12_mul : star ω12 * ω12 = 1 := by
  rw [ω12, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add, map_mul, Complex.conj_ofReal,
    Complex.conj_I, mul_neg, neg_add_cancel, Complex.exp_zero]

theorem ω12_sq_ne : ω12 ^ 2 ≠ 1 ∧ ω12 ^ 2 ≠ -1 := by
  have h4 : ω12 ^ 4 ≠ 1 := by
    rw [ω12, ← Complex.exp_natCast_mul, Ne, Complex.exp_eq_one_iff]
    rintro ⟨n, hn⟩
    have h : ((-(1 : ℝ) / 3 : ℝ) : ℂ) = (n : ℝ) := by
      have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      have := hn
      push_cast at this ⊢
      have hI : Complex.I ≠ 0 := Complex.I_ne_zero
      apply mul_right_cancel₀ (mul_ne_zero hpi hI)
      linear_combination this / 2
    have h' : (-(1 : ℝ) / 3) = n := by exact_mod_cast h
    have h1 : (n : ℝ) < 0 := by rw [← h']; norm_num
    have h2 : (-1 : ℝ) < n := by rw [← h']; norm_num
    have h1' : n < 0 := by exact_mod_cast h1
    have h2' : -1 < n := by exact_mod_cast h2
    omega
  refine ⟨fun h ↦ h4 ?_, fun h ↦ h4 ?_⟩
  · rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, h, one_pow]
  · rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, h]; norm_num

scoped instance fact_one_lt_twelve : Fact (1 < 12) := ⟨by norm_num⟩

end Omega


theorem onSite_diagonal (j : ι) (k : F2 → ℂ) :
    Qubit.onSite j (Matrix.diagonal k) = Matrix.diagonal fun x : ι → F2 ↦ k (x j) := by
  ext t s
  rw [Qubit.onSite_apply, Matrix.diagonal_apply, Matrix.diagonal_apply]
  by_cases hts : t = s
  · subst hts; simp
  · by_cases h : ∀ i ≠ j, t i = s i
    · have htj : t j ≠ s j := fun h' ↦ hts (funext fun i ↦ by
        by_cases hi : i = j
        · subst hi; exact h'
        · exact h i hi)
      simp [htj, hts]
    · simp [h, hts]

/-- The gate `Λ(e^{-iπ/6}) = diag(1, ω)` as a one-qubit unitary. -/
noncomputable def lamV : Matrix.unitaryGroup F2 ℂ :=
  ⟨Matrix.diagonal (aSt ω12), by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext c
    simp only [Pi.star_apply, aSt, star_pow, ← mul_pow, star_ω12_mul, one_pow]⟩

theorem lamPow_one (j : ι) : lamPow ω12 j (1 : ZMod 12) = Qubit.onSite j lamV.val := by
  rw [lamV, onSite_diagonal, lamPow]
  congr 1
  funext x
  simp [chi, aSt, ZMod.val_one]

/-- `Λ(e^{-iπ/6})` on qubit `j` is not a Clifford unitary: it conjugates `X_j` to `M` with
`M X_j M† = ω² X_j ≠ ±X_j` on the matrix entry `(e_j, 0)`. -/
theorem lam_notMem_clifford (j : ι) :
    (⟨Qubit.onSite j lamV.val, Universality.onSite_mem_unitaryGroup j lamV.property⟩ :
      Matrix.unitaryGroup (ι → F2) ℂ) ∉ Clifford ι := by
  intro hC
  set e : ι → F2 := Pi.single j 1
  set U : Matrix.unitaryGroup (ι → F2) ℂ :=
    ⟨Qubit.onSite j lamV.val, Universality.onSite_mem_unitaryGroup j lamV.property⟩
  set E := Pauli.toMatrix (Pauli.X j : Pauli ι)
  have hE : ∀ v : (ι → F2) → ℂ, E *ᵥ v = fun t ↦ v (t + e) := by
    intro v
    funext t
    simp only [E, Matrix.mulVec, dotProduct, Pauli.toMatrix_X_apply]
    rw [Finset.sum_eq_single (t + e)]
    · simp [e, add_assoc, F2.vec_add_self]
    · intro s _ hs
      have : t ≠ s + e := fun h ↦ hs (by rw [h, add_assoc, F2.vec_add_self, add_zero])
      simp [e, this]
    · simp
  have hEH : Eᴴ = E := by
    rw [Pauli.conjTranspose_toMatrix]
    congr 1
    rw [inv_eq_of_mul_eq_one_right (Pauli.X_mul_X j)]
  set d : (ι → F2) → ℂ := fun x ↦ aSt ω12 (x j)
  have hL : (U : Matrix (ι → F2) (ι → F2) ℂ) = Matrix.diagonal d := by
    change Qubit.onSite j (Matrix.diagonal (aSt ω12)) = _
    rw [onSite_diagonal]
  have hd0 : d 0 = 1 := by simp [d, aSt]
  have hde : d e = ω12 := by simp [d, e, aSt, show (1 : F2).val = 1 from rfl]
  have h1 := (Clifford.mem_hierarchy_two_iff.mpr hC) (Pauli.X j)
  have hcoe : ((U * Pauli.toUnitary (Pauli.X j) * U⁻¹ : Matrix.unitaryGroup (ι → F2) ℂ) :
      Matrix (ι → F2) (ι → F2) ℂ) = (U : Matrix (ι → F2) (ι → F2) ℂ) * E *
        (U : Matrix (ι → F2) (ι → F2) ℂ)ᴴ := by
    rw [← Matrix.star_eq_conjTranspose]
    rfl
  have h2 := Clifford.mem_hierarchy_one_iff_conj_eq_or_neg.mp h1 (Pauli.X j)
  rw [hcoe, hL] at h2
  have key : ((Matrix.diagonal d * E * (Matrix.diagonal d)ᴴ * E *
      (Matrix.diagonal d * E * (Matrix.diagonal d)ᴴ)ᴴ) *ᵥ Pi.single 0 1) e = ω12 ^ 2 := by
    simp only [Matrix.conjTranspose_mul, hEH, Matrix.diagonal_conjTranspose,
      ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal, hE]
    simp [e, hd0, hde, F2.vec_add_self, Pi.star_apply, sq]
  have hEv : (E *ᵥ Pi.single 0 1) e = 1 := by
    rw [hE]
    simp [e, F2.vec_add_self]
  rcases h2 with h | h
  · rw [h, hEv] at key
    exact ω12_sq_ne.1 key.symm
  · rw [h, Matrix.neg_mulVec, Pi.neg_apply, hEv] at key
    exact ω12_sq_ne.2 (by rw [← key])


/-! ### Circuits of Clifford gates and walk gadgets -/

section Words

variable (ι) in
/-- A gate of the `T`-type scheme: an ideal Clifford unitary, or the walk of the `θ`-gadget on
qubit `j` started at `x`, which realizes `Λ(ω)^{1 - x}`. -/
abbrev GateW := (Clifford ι) ⊕ (ι × ZMod 12)

/-- The unitary of a gate. -/
noncomputable def opW : GateW ι → Matrix (ι → F2) (ι → F2) ℂ
  | .inl C => ((C : Matrix.unitaryGroup (ι → F2) ℂ) : Matrix (ι → F2) (ι → F2) ℂ)
  | .inr (j, x) => lamPow ω12 j (1 - x)

/-- The unitary of a gate list (gates applied from head to tail). -/
noncomputable def opListW : List (GateW ι) → Matrix (ι → F2) (ι → F2) ℂ
  | [] => 1
  | g :: gs => opListW gs * opW g

theorem opListW_append (a b : List (GateW ι)) : opListW (a ++ b) = opListW b * opListW a := by
  induction a with
  | nil => simp [opListW]
  | cons g a ih => simp [opListW, ih, Matrix.mul_assoc]

/-- The inverse gate. -/
noncomputable def invW : GateW ι → GateW ι
  | .inl C => .inl C⁻¹
  | .inr (j, x) => .inr (j, 2 - x)

theorem star_chi (a : ZMod 12) : star (chi ω12 a) = chi ω12 (-a) := by
  have h1 : star (chi ω12 a) * chi ω12 a = 1 := by
    rw [chi, star_pow, ← mul_pow, star_ω12_mul, one_pow]
  have h2 := chi_neg_mul_self ω12_pow a
  have h0 : chi ω12 a ≠ 0 := by rintro h; rw [h, mul_zero] at h1; exact zero_ne_one h1
  exact mul_right_cancel₀ h0 (h1.trans h2.symm)

theorem opW_invW (g : GateW ι) : opW (invW g) = (opW g)ᴴ := by
  rcases g with C | ⟨j, x⟩
  · change ((C⁻¹ : Clifford ι) : Matrix.unitaryGroup (ι → F2) ℂ).val = _
    rw [← Matrix.star_eq_conjTranspose]
    rfl
  · simp only [opW, invW, lamPow, Matrix.diagonal_conjTranspose]
    congr 1
    funext y
    simp only [Pi.star_apply, star_pow, star_chi]
    congr 2
    ring

theorem opListW_inv (gs : List (GateW ι)) :
    opListW (gs.reverse.map invW) = (opListW gs)ᴴ := by
  induction gs with
  | nil => simp [opListW]
  | cons g gs ih =>
    rw [List.reverse_cons, List.map_append, opListW_append, ih]
    simp [opListW, opW_invW, Matrix.conjTranspose_mul]

theorem opW_mem (g : GateW ι) : opW g ∈ Matrix.unitaryGroup (ι → F2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, ← opW_invW]
  rcases g with C | ⟨j, x⟩
  · change ((C⁻¹ : Clifford ι) : Matrix.unitaryGroup (ι → F2) ℂ).val * C.val.val = 1
    rw [← Submonoid.coe_mul, Subgroup.coe_inv, inv_mul_cancel]
    rfl
  · simp only [opW, invW, ← lamPow_add ω12_pow]
    rw [show (1 : ZMod 12) - (2 - x) + (1 - x) = 0 by ring, lamPow_zero]

theorem opListW_mem (gs : List (GateW ι)) : opListW gs ∈ Matrix.unitaryGroup (ι → F2) ℂ := by
  induction gs with
  | nil => exact one_mem _
  | cons g gs ih => exact mul_mem ih (opW_mem g)

/-- The unitaries realized by gate lists form a subgroup. -/
noncomputable def wordGroup : Subgroup (Matrix.unitaryGroup (ι → F2) ℂ) where
  carrier := {W | ∃ gs : List (GateW ι), opListW gs = W.val}
  mul_mem' := by
    rintro V W ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨b ++ a, by rw [opListW_append, ha, hb]; rfl⟩
  one_mem' := ⟨[], rfl⟩
  inv_mem' := by
    rintro V ⟨a, ha⟩
    refine ⟨a.reverse.map invW, ?_⟩
    rw [opListW_inv, ha, ← Matrix.star_eq_conjTranspose]
    rfl

theorem dense_wordGroup : Dense (wordGroup (ι := ι) : Set (Matrix.unitaryGroup (ι → F2) ℂ)) := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨j⟩⟩
  · intro U
    refine subset_closure ⟨[.inl ⟨U, ?_⟩], by simp [opListW, opW]⟩
    refine Universality.phase_mem_clifford (μ := (U : Matrix (ι → F2) (ι → F2) ℂ) 0 0) ?_
    ext x y
    have hx : x = 0 := Subsingleton.elim _ _
    have hy : y = 0 := Subsingleton.elim _ _
    subst hx hy
    simp
  · refine Universality.dense_unitary_of_clifford_le_of_onSite (j := j) (V := lamV) ?_
      (lam_notMem_clifford j) ⟨[.inr (j, 0)], ?_⟩
    · intro C hC
      exact ⟨[.inl ⟨C, hC⟩], by simp [opListW, opW]⟩
    · simp [opListW, opW, lamPow_one]

end Words


/-! ### The channel of a circuit with walk gadgets -/

section RunW

/-- One gate: a Clifford unitary is applied ideally; `Λ(ω)^{1-x}` on qubit `j` is realized by
the walk of the gadget with budget `K`, each step consuming a fresh resource state `τ`. -/
noncomputable def stepW (τ : Matrix F2 F2 ℂ) (K : ℕ) :
    GateW ι → Matrix (ι → F2) (ι → F2) ℂ →ₗ[ℂ] Matrix (ι → F2) (ι → F2) ℂ
  | .inl C => conjLM ((C : Matrix.unitaryGroup (ι → F2) ℂ) : Matrix (ι → F2) (ι → F2) ℂ)
  | .inr (j, x) => walkMap 12 j τ K x

/-- A circuit of Clifford gates and walk gadgets (gates applied from head to tail). -/
noncomputable def runW (τ : Matrix F2 F2 ℂ) (K : ℕ) :
    List (GateW ι) → Matrix (ι → F2) (ι → F2) ℂ →ₗ[ℂ] Matrix (ι → F2) (ι → F2) ℂ
  | [] => LinearMap.id
  | g :: gs => runW τ K gs ∘ₗ stepW τ K g

/-- The success weight of a gate: `1` for a Clifford gate, the success probability of the walk
for a gadget. -/
noncomputable def wt (K : ℕ) : GateW ι → ℝ
  | .inl _ => 1
  | .inr (_, x) => succProb K x

/-- The product of the success weights of the gates of a list. -/
noncomputable def weightW (K : ℕ) : List (GateW ι) → ℝ
  | [] => 1
  | g :: gs => weightW K gs * wt K g

/-- The ideal resource state `|A_θ⟩⟨A_θ|`, `|A_θ⟩ = (|0⟩ + ω|1⟩)/√2`, `ω = e^{-iπ/6}`. -/
noncomputable def tauIdeal : Matrix F2 F2 ℂ := (1 / 2 : ℂ) • MagicTwirl.ketBra (aSt ω12)

theorem stepW_ideal (K : ℕ) (g : GateW ι) (ρ : Matrix (ι → F2) (ι → F2) ℂ) :
    stepW tauIdeal K g ρ = (wt K g : ℂ) • (opW g * ρ * (opW g)ᴴ) := by
  rcases g with C | ⟨j, x⟩
  · simp [stepW, wt, opW, conjLM]
  · exact walkMap_ideal ω12_pow star_ω12_mul j K x ρ

/-- With ideal resource states the circuit applies its unitary, weighted by the product of the
success probabilities of its walks. -/
theorem runW_ideal (K : ℕ) (gs : List (GateW ι)) (ρ : Matrix (ι → F2) (ι → F2) ℂ) :
    runW tauIdeal K gs ρ = (weightW K gs : ℂ) • (opListW gs * ρ * (opListW gs)ᴴ) := by
  induction gs generalizing ρ with
  | nil => simp [runW, weightW, opListW]
  | cons g gs ih =>
    rw [runW, LinearMap.comp_apply, stepW_ideal, LinearMap.map_smul, ih, smul_smul, weightW,
      opListW]
    push_cast
    rw [mul_comm (wt K g : ℂ)]
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

theorem wt_mem (K : ℕ) (g : GateW ι) : 0 ≤ wt K g ∧ wt K g ≤ 1 := by
  rcases g with C | ⟨j, x⟩
  · simp [wt]
  · exact ⟨succProb_nonneg K x, succProb_le_one K x⟩

theorem weightW_bound (K : ℕ) {η : ℝ} (hη : ∀ x : ZMod 12, 1 - η ≤ succProb K x) :
    ∀ gs : List (GateW ι), 0 ≤ weightW K gs ∧ weightW K gs ≤ 1 ∧
      1 - weightW K gs ≤ gs.length * η
  | [] => by simp [weightW]
  | g :: gs => by
    obtain ⟨h0, h1, h2⟩ := weightW_bound K hη gs
    obtain ⟨w0, w1⟩ := wt_mem K g
    have hw : 1 - wt K g ≤ η := by
      rcases g with C | ⟨j, x⟩
      · have := hη 0
        have := succProb_le_one K (0 : ZMod 12)
        simp only [wt]; linarith
      · simp only [wt]; linarith [hη x]
    refine ⟨mul_nonneg h0 w0, by simp only [weightW]; nlinarith, ?_⟩
    simp only [weightW, List.length_cons]
    push_cast
    nlinarith

open scoped Matrix.Norms.L2Operator

theorem continuous_stepW (K : ℕ) (g : GateW ι) :
    Continuous fun τ : Matrix F2 F2 ℂ ↦ LinearMap.toContinuousLinearMap (stepW τ K g) := by
  rcases g with C | ⟨j, x⟩
  · exact continuous_const (y := LinearMap.toContinuousLinearMap
      (conjLM ((C : Matrix.unitaryGroup (ι → F2) ℂ) : Matrix (ι → F2) (ι → F2) ℂ)))
  · exact continuous_walkMap j K x

theorem continuous_runW (K : ℕ) (gs : List (GateW ι)) :
    Continuous fun τ : Matrix F2 F2 ℂ ↦ LinearMap.toContinuousLinearMap (runW τ K gs) := by
  induction gs with
  | nil => exact continuous_const (y := LinearMap.toContinuousLinearMap LinearMap.id)
  | cons g gs ih =>
    have h : ∀ τ : Matrix F2 F2 ℂ, LinearMap.toContinuousLinearMap (runW τ K (g :: gs)) =
        (LinearMap.toContinuousLinearMap (runW τ K gs)).comp
          (LinearMap.toContinuousLinearMap (stepW τ K g)) := fun τ ↦ rfl
    simp only [h]
    exact ih.clm_comp (continuous_stepW K g)

theorem norm_conj_le {W : Matrix (ι → F2) (ι → F2) ℂ} (hW : W ∈ Matrix.unitaryGroup (ι → F2) ℂ)
    (X : Matrix (ι → F2) (ι → F2) ℂ) : ‖W * X * Wᴴ‖ ≤ ‖X‖ := by
  have h1 : ‖W‖ = 1 := CStarRing.norm_of_mem_unitary hW
  have h2 : ‖Wᴴ‖ = 1 := by rw [Matrix.l2_opNorm_conjTranspose, h1]
  calc ‖W * X * Wᴴ‖ ≤ ‖W * X‖ * ‖Wᴴ‖ := norm_mul_le _ _
    _ ≤ ‖W‖ * ‖X‖ * ‖Wᴴ‖ := by gcongr; exact norm_mul_le _ _
    _ = ‖X‖ := by rw [h1, h2]; ring

theorem norm_conj_sub_le' {W U : Matrix (ι → F2) (ι → F2) ℂ}
    (hW : W ∈ Matrix.unitaryGroup (ι → F2) ℂ) (hU : U ∈ Matrix.unitaryGroup (ι → F2) ℂ)
    (X : Matrix (ι → F2) (ι → F2) ℂ) : ‖W * X * Wᴴ - U * X * Uᴴ‖ ≤ 2 * ‖W - U‖ * ‖X‖ := by
  have h1 : ‖Wᴴ‖ = 1 := by
    rw [Matrix.l2_opNorm_conjTranspose]; exact CStarRing.norm_of_mem_unitary hW
  have h2 : ‖U‖ = 1 := CStarRing.norm_of_mem_unitary hU
  have heq : W * X * Wᴴ - U * X * Uᴴ = (W - U) * X * Wᴴ + U * X * (W - U)ᴴ := by
    rw [Matrix.conjTranspose_sub]; noncomm_ring
  rw [heq]
  calc ‖(W - U) * X * Wᴴ + U * X * (W - U)ᴴ‖
      ≤ ‖(W - U) * X * Wᴴ‖ + ‖U * X * (W - U)ᴴ‖ := norm_add_le _ _
    _ ≤ ‖W - U‖ * ‖X‖ * ‖Wᴴ‖ + ‖U‖ * ‖X‖ * ‖(W - U)ᴴ‖ := by
        gcongr
        · exact (norm_mul_le _ _).trans (by gcongr; exact norm_mul_le _ _)
        · exact (norm_mul_le _ _).trans (by gcongr; exact norm_mul_le _ _)
    _ = 2 * ‖W - U‖ * ‖X‖ := by rw [h1, h2, Matrix.l2_opNorm_conjTranspose]; ring

end RunW


open scoped Matrix.Norms.L2Operator in
/-- **Universality with approximate `A_{-π/6}` resource states.** If the resource states `τ_r`
tend to `|A_{-π/6}⟩⟨A_{-π/6}|`, then for every unitary `U` on the register `ι` and every
`δ > 0` there are a list `gs` of ideal Clifford gates and walk gadgets, a budget `K` of the
walks, and `R` such that for all `r ≥ R` the channel with resource states `τ_r` satisfies
`‖Φ_r(X) - U X U†‖ ≤ δ ‖X‖` for every `X` (the aborted walks are dropped, not post-selected). -/
theorem exists_runW_approx {τ : ℕ → Matrix F2 F2 ℂ} (hτ : Tendsto τ atTop (𝓝 tauIdeal))
    (U : Matrix.unitaryGroup (ι → F2) ℂ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (gs : List (GateW ι)) (K R : ℕ), ∀ r ≥ R, ∀ X : Matrix (ι → F2) (ι → F2) ℂ,
      ‖runW (τ r) K gs X - U.val * X * U.valᴴ‖ ≤ δ * ‖X‖ := by
  have hmem := dense_wordGroup U
  rw [Metric.mem_closure_iff] at hmem
  obtain ⟨W, ⟨gs, hgs⟩, hdist⟩ := hmem (δ / 6) (by positivity)
  have hWU : ‖opListW gs - U.val‖ < δ / 6 := by
    rw [hgs]
    simpa [Subtype.dist_eq, dist_eq_norm, norm_sub_rev] using hdist
  set c : ℝ := 1 - ((2 : ℝ) ^ (12 - 1))⁻¹ with hc
  have hc0 : 0 ≤ c := by rw [hc]; norm_num
  have hc1 : c < 1 := by rw [hc]; norm_num
  have hlim : Tendsto (fun m : ℕ ↦ (gs.length : ℝ) * c ^ m) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hc1).const_mul (gs.length : ℝ)
  obtain ⟨m, hm⟩ := (hlim.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < δ / 3))).exists
  set K := m * (12 - 1)
  obtain ⟨hw0, hw1, hw2⟩ := weightW_bound K (η := c ^ m)
    (fun x ↦ by rw [hc]; exact one_sub_pow_le_succProb (q := 12) m x) gs
  have ht := ((continuous_runW K gs).tendsto _).comp hτ
  obtain ⟨R, hR⟩ := Metric.tendsto_atTop.1 ht (δ / 3) (by positivity)
  refine ⟨gs, K, R, fun r hr X ↦ ?_⟩
  have hWmem := opListW_mem gs
  have e1 : ‖runW (τ r) K gs X - runW tauIdeal K gs X‖ ≤ δ / 3 * ‖X‖ := by
    have hd := hR r hr
    rw [Function.comp_apply, dist_eq_norm] at hd
    have h := (LinearMap.toContinuousLinearMap (runW (τ r) K gs) -
      LinearMap.toContinuousLinearMap (runW tauIdeal K gs)).le_opNorm X
    refine h.trans ?_
    gcongr
  have e2 : ‖runW tauIdeal K gs X - opListW gs * X * (opListW gs)ᴴ‖ ≤ δ / 3 * ‖X‖ := by
    rw [runW_ideal]
    have hsub : (weightW K gs : ℂ) • (opListW gs * X * (opListW gs)ᴴ) -
        opListW gs * X * (opListW gs)ᴴ =
          ((weightW K gs - 1 : ℝ) : ℂ) • (opListW gs * X * (opListW gs)ᴴ) := by
      push_cast; rw [sub_smul, one_smul]
    rw [hsub, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    have hlt : 1 - weightW K gs < δ / 3 := lt_of_le_of_lt hw2 hm
    have hn := norm_conj_le hWmem X
    have hX := norm_nonneg X
    have hA := norm_nonneg (opListW gs * X * (opListW gs)ᴴ)
    nlinarith
  have e3 : ‖opListW gs * X * (opListW gs)ᴴ - U.val * X * U.valᴴ‖ ≤ δ / 3 * ‖X‖ := by
    refine (norm_conj_sub_le' hWmem U.property X).trans ?_
    have := norm_nonneg X
    nlinarith
  calc ‖runW (τ r) K gs X - U.val * X * U.valᴴ‖
      ≤ ‖runW (τ r) K gs X - runW tauIdeal K gs X‖ +
        ‖runW tauIdeal K gs X - opListW gs * X * (opListW gs)ᴴ‖ +
        ‖opListW gs * X * (opListW gs)ᴴ - U.val * X * U.valᴴ‖ := by
        refine (norm_sub_le_norm_sub_add_norm_sub _ (runW tauIdeal K gs X) _).trans ?_
        rw [add_assoc]
        gcongr
        exact norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ δ / 3 * ‖X‖ + δ / 3 * ‖X‖ + δ / 3 * ‖X‖ := by gcongr
    _ = δ * ‖X‖ := by ring


/-! ### From two `T`-type states to the resource state `|A_{-π/6}⟩` -/

section Conversion

open BravyiKitaevAngles

/-- The projector onto the `+1` eigenspace of `Z ⊗ Z` on two qubits. -/
def zzProj : Matrix (F2 × F2) (F2 × F2) ℂ := Matrix.diagonal fun x ↦ if x.1 = x.2 then 1 else 0

/-- `XOR` of the first qubit into the second, `|a, b⟩ ↦ |a, a + b⟩`. -/
def xorMat : Matrix (F2 × F2) (F2 × F2) ℂ :=
  Matrix.of fun x y ↦ if y = (x.1, x.1 + x.2) then 1 else 0

/-- The partial trace over the second qubit. -/
def trSnd (M : Matrix (F2 × F2) (F2 × F2) ℂ) : Matrix F2 F2 ℂ :=
  Matrix.of fun a a' ↦ ∑ b, M (a, b) (a', b)

/-- **The `T`-type conversion** (Bravyi–Kitaev, §3): on two qubits in the state `σ₂`, keep the
outcome `+1` of the `Z ⊗ Z` measurement, `XOR` the first qubit into the second, discard the
second, apply `H` (unnormalized: its trace is the probability of the outcome `+1`). -/
noncomputable def convMap : Matrix (F2 × F2) (F2 × F2) ℂ →ₗ[ℂ] Matrix F2 F2 ℂ where
  toFun σ := Qubit.hadamard * trSnd (xorMat * zzProj * σ * (xorMat * zzProj)ᴴ) * Qubit.hadamardᴴ
  map_add' σ τ := by
    have h : ∀ M N : Matrix (F2 × F2) (F2 × F2) ℂ, trSnd (M + N) = trSnd M + trSnd N := by
      intro M N; ext a a'; simp [trSnd, Finset.sum_add_distrib]
    simp only [Matrix.mul_add, Matrix.add_mul, h]
  map_smul' c σ := by
    have h : ∀ M : Matrix (F2 × F2) (F2 × F2) ℂ, trSnd (c • M) = c • trSnd M := by
      intro M; ext a a'; simp [trSnd, Finset.mul_sum]
    simp only [Matrix.mul_smul, Matrix.smul_mul, h, RingHom.id_apply]

/-- The normalized output of the conversion on two copies of `σ`. -/
noncomputable def resource (σ : Matrix F2 F2 ℂ) : Matrix F2 F2 ℂ :=
  (convMap (σ ⊗ₖ σ)).trace⁻¹ • convMap (σ ⊗ₖ σ)

theorem conj_ketBra {m n : Type} [Fintype n] (A : Matrix m n ℂ) (v : n → ℂ) :
    A * MagicTwirl.ketBra v * Aᴴ = MagicTwirl.ketBra (A *ᵥ v) := by
  rw [MagicTwirl.ketBra, MagicTwirl.ketBra, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul,
    ← Matrix.star_mulVec]

theorem ketBra_smul {n : Type} (c : ℂ) (v : n → ℂ) :
    MagicTwirl.ketBra (c • v) = (c * star c) • MagicTwirl.ketBra v := by
  ext x y
  simp [MagicTwirl.ketBra, Matrix.vecMulVec_apply]
  ring

theorem kronecker_ketBra (u v : F2 → ℂ) :
    MagicTwirl.ketBra u ⊗ₖ MagicTwirl.ketBra v = MagicTwirl.ketBra (OperatorQEC.tensorVec u v) := by
  ext x y
  simp [MagicTwirl.ketBra, Matrix.vecMulVec_apply, OperatorQEC.tensorVec]
  ring

theorem xorMat_zzProj_mulVec (v : F2 × F2 → ℂ) :
    (xorMat * zzProj) *ᵥ v = xor12 (zzPlus v) := by
  have hx : ∀ w : F2 × F2 → ℂ, xorMat *ᵥ w = xor12 w := by
    intro w
    funext x
    simp only [xorMat, Matrix.mulVec, dotProduct, Matrix.of_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, xor12]
  have hz : zzProj *ᵥ v = zzPlus v := by
    funext x
    rw [zzProj, Matrix.mulVec_diagonal, zzPlus]
    split_ifs <;> simp
  rw [← Matrix.mulVec_mulVec, hz, hx]

theorem trSnd_ketBra (g : F2 → ℂ) :
    trSnd (MagicTwirl.ketBra (OperatorQEC.tensorVec g fun b ↦ if b = 0 then 1 else 0)) =
      MagicTwirl.ketBra g := by
  ext a a'
  simp [trSnd, MagicTwirl.ketBra, Matrix.vecMulVec_apply, OperatorQEC.tensorVec]

end Conversion


section Projector

open BravyiKitaevAngles

theorem cos_beta_mul_sin_beta : Real.cos beta * Real.sin beta = (√6)⁻¹ := by
  have hb0 : 0 ≤ beta := by rw [beta]; have := Real.arccos_nonneg (√3)⁻¹; linarith
  have hb1 : beta ≤ Real.pi / 2 := by rw [beta]; have := Real.arccos_le_pi (√3)⁻¹; linarith
  have hc : 0 ≤ Real.cos beta := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) hb1
  have hs : 0 ≤ Real.sin beta := Real.sin_nonneg_of_nonneg_of_le_pi hb0 (by linarith)
  have h3 : ((√3 : ℝ)⁻¹) ^ 2 = 1 / 3 := by rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have h6 : ((√6 : ℝ)⁻¹) ^ 2 = 1 / 6 := by rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  refine (pow_left_inj₀ (mul_nonneg hc hs) (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, cos_beta_sq, sin_beta_sq, h6]
  nlinarith [h3]

theorem projRPlus_eq_ketBra : MagicTwirl.projRPlus = MagicTwirl.ketBra tKet := by
  have hc := congrArg (fun x : ℝ ↦ (x : ℂ)) cos_beta_sq
  have hs := congrArg (fun x : ℝ ↦ (x : ℂ)) sin_beta_sq
  have hcs := congrArg (fun x : ℝ ↦ (x : ℂ)) cos_beta_mul_sin_beta
  simp only [Complex.ofReal_pow, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_one, Complex.ofReal_inv, Complex.ofReal_ofNat, Complex.ofReal_mul] at hc hs hcs
  have hexp : Complex.exp ((Real.pi : ℂ) / 4 * Complex.I) =
      ((√2 : ℝ) : ℂ) / 2 * (1 + Complex.I) := by
    have := Complex.exp_mul_I ((Real.pi / 4 : ℝ) : ℂ)
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four,
      Real.sin_pi_div_four] at this
    push_cast at this; rw [this]; ring
  have h6 : ((√6 : ℝ) : ℂ) = ((√2 : ℝ) : ℂ) * ((√3 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.sqrt_mul (by norm_num)]; norm_num
  have h2 : ((√2 : ℝ) : ℂ) * ((√2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have h2' : ((√2 : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]; positivity
  have h3' : ((√3 : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]; positivity
  have hcs' : ((Real.cos beta : ℝ) : ℂ) * ((Real.sin beta : ℝ) : ℂ) * ((√2 : ℝ) : ℂ) =
      ((√3 : ℝ) : ℂ)⁻¹ := by
    rw [hcs, h6]; field_simp
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have h11 : (1 : F2) + 1 = 0 := by decide
  have hv : ZMod.val (1 : F2) = 1 := rfl
  ext a b
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;> rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
    simp [MagicTwirl.projRPlus, MagicTwirl.faceState, MagicTwirl.sigmaSum, MagicTwirl.sigmaX,
      MagicTwirl.sigmaY, MagicTwirl.sigmaZ, MagicTwirl.xzMat_apply, MagicTwirl.ketBra,
      Matrix.vecMulVec_apply, tKet, MagicTwirl.invSqrt3, -Complex.ofReal_cos,
      -Complex.ofReal_sin, hexp, h11, hv, Complex.conj_ofReal, Complex.conj_I]
  · linear_combination -hc
  · linear_combination (-(1 - Complex.I) / 2) * hcs'
  · linear_combination (-(1 + Complex.I) / 2) * hcs'
  · linear_combination (((√2 : ℝ) : ℂ) ^ 2 * ((Real.sin beta : ℝ) : ℂ) ^ 2 / 4) * hI -
      (((Real.sin beta : ℝ) : ℂ) ^ 2 / 2) * h2 - hs

theorem convMap_ideal : ∃ c : ℂ, c ≠ 0 ∧
    convMap (MagicTwirl.ketBra tKet ⊗ₖ MagicTwirl.ketBra tKet) =
      c • MagicTwirl.ketBra (aSt ω12) := by
  refine ⟨((√(2 / 3) : ℝ) * Complex.exp (((Real.pi / 12 : ℝ) : ℂ) * Complex.I) *
        ((√2 : ℝ) : ℂ)⁻¹) * star ((√(2 / 3) : ℝ) *
        Complex.exp (((Real.pi / 12 : ℝ) : ℂ) * Complex.I) * ((√2 : ℝ) : ℂ)⁻¹), ?_, ?_⟩
  · have h1 : ((√(2 / 3) : ℝ) : ℂ) ≠ 0 := by rw [Complex.ofReal_ne_zero]; positivity
    have h2 : ((√2 : ℝ) : ℂ) ≠ 0 := by rw [Complex.ofReal_ne_zero]; positivity
    have hk : ((√(2 / 3) : ℝ) * Complex.exp (((Real.pi / 12 : ℝ) : ℂ) * Complex.I) *
        ((√2 : ℝ) : ℂ)⁻¹) ≠ 0 :=
      mul_ne_zero (mul_ne_zero h1 (Complex.exp_ne_zero _)) (inv_ne_zero h2)
    exact mul_ne_zero hk (star_ne_zero.2 hk)
  · simp only [convMap, LinearMap.coe_mk, AddHom.coe_mk]
    rw [kronecker_ketBra, conj_ketBra, xorMat_zzProj_mulVec, xor_zzPlus_tKet, trSnd_ketBra,
      conj_ketBra, hadamard_gammaKet, ketBra_smul]
    rfl

theorem trace_ketBra_aSt : (MagicTwirl.ketBra (aSt ω12)).trace = 2 := by
  have hv : ZMod.val (1 : F2) = 1 := rfl
  have h := star_ω12_mul
  rw [mul_comm, Complex.star_def] at h
  simp [Matrix.trace, F2.sum_eq, MagicTwirl.ketBra, Matrix.vecMulVec_apply, aSt, hv, h]
  norm_num

theorem resource_projRPlus : resource MagicTwirl.projRPlus = tauIdeal := by
  obtain ⟨c, hc, h⟩ := convMap_ideal
  rw [resource, projRPlus_eq_ketBra, h, Matrix.trace_smul, trace_ketBra_aSt, smul_smul, tauIdeal,
    smul_eq_mul]
  congr 1
  field_simp

end Projector


section TType

open RecursiveDistillation MagicTwirl FaceDistillation FiveQubit513 BravyiKitaevThresholds
open scoped Matrix.Norms.L2Operator

theorem tendsto_resource {σ : ℕ → Matrix F2 F2 ℂ} (h : Tendsto σ atTop (𝓝 projRPlus)) :
    Tendsto (fun r ↦ resource (σ r)) atTop (𝓝 tauIdeal) := by
  have hk : Continuous fun σ : Matrix F2 F2 ℂ ↦ σ ⊗ₖ σ := by
    refine continuous_matrix fun x y ↦ ?_
    simp only [Matrix.kroneckerMap_apply]
    exact (continuous_id.matrix_elem _ _).mul (continuous_id.matrix_elem _ _)
  have hf : Continuous fun σ : Matrix F2 F2 ℂ ↦ convMap (σ ⊗ₖ σ) :=
    (LinearMap.continuous_of_finiteDimensional convMap).comp hk
  have hlim := (hf.tendsto projRPlus).comp h
  obtain ⟨c, hc, hconv⟩ := convMap_ideal
  have htr : (convMap (projRPlus ⊗ₖ projRPlus)).trace ≠ 0 := by
    rw [projRPlus_eq_ketBra, hconv, Matrix.trace_smul, trace_ketBra_aSt, smul_eq_mul]
    exact mul_ne_zero hc two_ne_zero
  have := ((continuous_id.matrix_trace.tendsto _).comp hlim).inv₀ htr |>.smul hlim
  rw [← resource_projRPlus]
  exact this

/-- The normalized accepted output of `r` levels of the five-to-one protocol on `ρ^{⊗5^r}`. -/
noncomputable def distilledT (z : cyclicTransversalFrame.ZeroState) (ρ : Matrix F2 F2 ℂ)
    (r : ℕ) : Matrix F2 F2 ℂ :=
  (protocol (roundT z) r (inputPow ρ r)).trace⁻¹ • protocol (roundT z) r (inputPow ρ r)

theorem bk_theorem1_universal {ι : Type} [Fintype ι] [DecidableEq ι]
    (z : cyclicTransversalFrame.ZeroState) {ρ : Matrix F2 F2 ℂ}
    (hρ : ρ.trace = 1) {ε : ℝ} (hε : (projRPlus * ρ).trace = 1 - ε) (h0 : 0 ≤ ε)
    (hF : (1 + Real.sqrt (3 / 7)) / 2 < 1 - ε) (U : Matrix.unitaryGroup (ι → F2) ℂ) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ (gs : List (GateW ι)) (K R : ℕ), ∀ r ≥ R,
      (∃ a : ℝ, 0 < a ∧ (protocol (roundT z) r (inputPow ρ r)).trace = a) ∧
      ∀ X : Matrix (ι → F2) (ι → F2) ℂ,
        ‖runW (resource (distilledT z ρ r)) K gs X - U.val * X * U.valᴴ‖ ≤ δ * ‖X‖ := by
  obtain ⟨hacc, hlim⟩ := bk_theorem1_protocol z hρ hε h0 hF
  obtain ⟨gs, K, R, hR⟩ := exists_runW_approx (tendsto_resource hlim) U hδ
  exact ⟨gs, K, R, fun r hr ↦ ⟨hacc r, hR r hr⟩⟩

end TType

end MagicUniversality
