/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Channel.KrausFamily
import QICLean.Channel.KrausMap.KrausFamilyComp
import QICLean.Channel.KrausMap.KrausFamilyMixture
import QICLean.ManyBody.Sites.Product.ProductFamily
import FTQCLean.FT.GateTeleportation

/-!
# Twirling of magic states

Magic-state distillation is analysed in a stochastic error model: each noisy magic state is the
perfect state with probability `1 - ε` and a definite "error" state with probability `ε`. This file
proves that a twirl by Clifford operations that fix the magic state produces exactly such a model
from an arbitrary noisy state, without changing its fidelity (Gottesman, Section 13.5.2,
Theorem 13.6).

1. **Theorem 13.6 (twirling to a diagonal mixture).** If unitaries `U a` share a complete family
   of orthogonal spectral projectors `P i` with eigenvalues `λ a i`, `λ a i ^ m a = 1`, and the
   eigenvalue vectors `(λ a i)ₐ` are pairwise distinct, then applying each `U a` to a uniformly
   random power `r_a ∈ {0, …, m a - 1}` maps every `ρ` to `∑ i, P i ρ P i`; for an orthonormal
   eigenbasis `ψ i` this is the book's `ρ' = ∑ i, ⟨ψ i|ρ|ψ i⟩ |ψ i⟩⟨ψ i|`. The weights
   `tr (P i ρ)` are preserved, the twirl preserves the trace, and each averaging step is the
   uniform mixture channel `KrausFamily.mixture` of `QICLean.Channel.KrausMap.KrausFamilyMixture`.
2. **The `T`-type twirl** (Section 13.5.2, p. 241). The magic state `|T⟩ = R_{π/8} |+⟩` is the
   `+1` eigenstate of `U = X R_{π/4}†` and `Z|T⟩ = R_{π/8} |-⟩` the `-1` eigenstate; applying `U`
   with probability `1/2` maps a state of fidelity `1 - ε` with `|T⟩` to
   `(1 - ε) |T⟩⟨T| + ε Z|T⟩⟨T|Z`, the independent `Z`-error model of 15-to-1 distillation.
3. **The face Clifford `R` and the face states `|R±⟩`** (Section 13.5.3, eqs. (13.31)–(13.33),
   Fig. 13.8). `R = ½ (1 + i (X + Y + Z))` equals the book's matrix (13.32), is unitary, maps
   `X ↦ Z ↦ Y ↦ X` under conjugation, satisfies `R³ = -1`, and has spectral decomposition
   `R = e^{iπ/3} |R+⟩⟨R+| + e^{-iπ/3} |R-⟩⟨R-|` with `|R±⟩⟨R±| = ½ (1 ± (X + Y + Z)/√3)`.
4. **The face twirl** (Protocol 13.5, step 2). Applying `1`, `R`, `R²` with probability `1/3`
   each maps a state of fidelity `1 - ε` with `|R+⟩` to `(1 - ε) |R+⟩⟨R+| + ε |R-⟩⟨R-|`, the
   state with Bloch vector `((1 - 2ε)/√3) (1, 1, 1)`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft),
Section 13.5.2 (Theorem 13.6 and its proof, eqs. (13.27)–(13.30), p. 241) and Section 13.5.3
(eqs. (13.31)–(13.33), Fig. 13.8, pp. 242–243); S. Bravyi and A. Kitaev, PRA 71, 022316 (2005).

## Main definitions

* `MagicTwirl.IsSpectralFamily`: a complete family of orthogonal Hermitian projectors.
* `MagicTwirl.powAvg`, `MagicTwirl.twirlList`: averaging over the powers of one unitary, and over
  a list of unitaries.
* `MagicTwirl.ketBra`: the rank-one operator `|ψ⟩⟨ψ|`.
* `MagicTwirl.xzMat`, `MagicTwirl.sigmaX`, `MagicTwirl.sigmaY`, `MagicTwirl.sigmaZ`,
  `MagicTwirl.sigmaSum`: single-qubit Pauli matrices on `F2 → ℂ`.
* `MagicTwirl.faceState`, `MagicTwirl.projRPlus`, `MagicTwirl.projRMinus`: the states
  `½ (1 + c (X + Y + Z))` and the face magic states `|R±⟩⟨R±|`.
* `MagicTwirl.rGate`, `MagicTwirl.twirlR`: the face Clifford `R` and the twirl `{1, R, R²}`.
* `MagicTwirl.uT`, `MagicTwirl.magicStateTPerp`, `MagicTwirl.twirlT`: the Clifford
  `U = X R_{π/4}†`, the state `Z|T⟩`, and the twirl `{1, U}`.

## Main statements

* `MagicTwirl.IsSpectralFamily.twirlList_eq_pinch`: Theorem 13.6, projector form.
* `MagicTwirl.twirlList_eq_sum_ketBra`: Theorem 13.6, orthonormal-basis form (the book's
  statement).
* `MagicTwirl.IsSpectralFamily.trace_mul_twirlList`: the diagonal weights are preserved.
* `MagicTwirl.powAvg_eq_map_mixture`, `MagicTwirl.isTP_powAvg_mixture`,
  `MagicTwirl.trace_twirlList`: the twirl is a quantum channel.
* `MagicTwirl.rGate_eq_book`, `MagicTwirl.rGate_eq_spectral`, `MagicTwirl.rGate_pow_three`,
  `MagicTwirl.rGate_conjTranspose_mul_self`, `MagicTwirl.rGate_conj_sigmaX`,
  `MagicTwirl.rGate_conj_sigmaZ`, `MagicTwirl.rGate_conj_sigmaY`: the face Clifford.
* `MagicTwirl.twirlR_eq_pinch`, `MagicTwirl.twirlR_eq_mixture`,
  `MagicTwirl.trace_projRPlus_mul_twirlR`, `MagicTwirl.twirlR_eq_faceState`: the face twirl.
* `MagicTwirl.uT_mulVec_magicStateT`, `MagicTwirl.uT_mulVec_magicStateTPerp`, `MagicTwirl.uT_sq`,
  `MagicTwirl.twirlT_eq`, `MagicTwirl.twirlT_eq_zError`, `MagicTwirl.fidelity_twirlT`: the
  `T`-type twirl.
-/

open Matrix Finset

namespace MagicTwirl

/-! ### Part 1: Twirling by powers of commuting unitaries (Theorem 13.6) -/

section General

variable {n ι A : Type} [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι]

/-- A complete family of pairwise orthogonal Hermitian projectors `P i` on `n → ℂ`: the
spectral projectors of a family of commuting normal operators. -/
structure IsSpectralFamily (P : ι → Matrix n n ℂ) : Prop where
  /-- The projectors are idempotent and pairwise orthogonal. -/
  mul_eq : ∀ i j, P i * P j = if i = j then P i else 0
  /-- The projectors are Hermitian. -/
  conjTranspose_eq : ∀ i, (P i)ᴴ = P i
  /-- The projectors sum to the identity. -/
  sum_eq_one : ∑ i, P i = 1

/-- Conjugation by `U ^ r` averaged uniformly over `r ∈ {0, …, m - 1}`: the effect of applying
`U ^ r` for a uniformly random `r` (Gottesman, Theorem 13.6). -/
noncomputable def powAvg (U : Matrix n n ℂ) (m : ℕ) (ρ : Matrix n n ℂ) : Matrix n n ℂ :=
  (m : ℂ)⁻¹ • ∑ r ∈ range m, U ^ r * ρ * (U ^ r)ᴴ

/-- Twirling by a list of unitaries `U a`, each applied with a uniformly random power
`r_a ∈ {0, …, m a - 1}` (Gottesman, Theorem 13.6). The last unitary of the list is applied
first. -/
noncomputable def twirlList (U : A → Matrix n n ℂ) (m : A → ℕ) :
    List A → Matrix n n ℂ → Matrix n n ℂ
  | [], ρ => ρ
  | a :: as, ρ => powAvg (U a) (m a) (twirlList U m as ρ)

@[simp] theorem twirlList_nil (U : A → Matrix n n ℂ) (m : A → ℕ) (ρ : Matrix n n ℂ) :
    twirlList U m [] ρ = ρ := rfl

@[simp] theorem twirlList_cons (U : A → Matrix n n ℂ) (m : A → ℕ) (a : A) (as : List A)
    (ρ : Matrix n n ℂ) :
    twirlList U m (a :: as) ρ = powAvg (U a) (m a) (twirlList U m as ρ) := rfl

/-- The averaged conjugation is the map of the uniform mixture of the unitaries
`U ^ 0, …, U ^ (m - 1)` (`KrausFamily.mixture`). -/
theorem powAvg_eq_map_mixture (U : Matrix n n ℂ) (m : ℕ) (ρ : Matrix n n ℂ) :
    powAvg U m ρ =
      (KrausFamily.mixture (fun _ : Fin m => ((m : ℝ)⁻¹)) fun r => U ^ (r : ℕ)).map ρ := by
  rw [KrausFamily.map_mixture (fun _ => by positivity), powAvg, Finset.smul_sum,
    Finset.sum_range]
  refine Finset.sum_congr rfl fun r _ => ?_
  push_cast
  rfl

/-- For a unitary `U` and `m ≥ 1` the averaged conjugation is a quantum channel. -/
theorem isTP_powAvg_mixture {U : Matrix n n ℂ} (hU : Uᴴ * U = 1) {m : ℕ} (hm : 0 < m) :
    (KrausFamily.mixture (fun _ : Fin m => ((m : ℝ)⁻¹)) fun r => U ^ (r : ℕ)).IsTP := by
  refine KrausFamily.isTP_mixture (fun _ => by positivity) ?_ fun r => ?_
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  · rw [conjTranspose_pow]
    induction (r : ℕ) with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, pow_succ', Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, hU, Matrix.one_mul,
        ih]

/-- The averaged conjugation by a unitary preserves the trace. -/
theorem trace_powAvg {U : Matrix n n ℂ} (hU : Uᴴ * U = 1) {m : ℕ} (hm : 0 < m)
    (ρ : Matrix n n ℂ) : (powAvg U m ρ).trace = ρ.trace := by
  rw [powAvg_eq_map_mixture]
  exact KrausFamily.trace_map (isTP_powAvg_mixture hU hm) ρ

/-- Twirling by a list of unitaries preserves the trace. -/
theorem trace_twirlList {U : A → Matrix n n ℂ} {m : A → ℕ} (hU : ∀ a, (U a)ᴴ * U a = 1)
    (hm : ∀ a, 0 < m a) (as : List A) (ρ : Matrix n n ℂ) :
    (twirlList U m as ρ).trace = ρ.trace := by
  induction as with
  | nil => rfl
  | cons a as ih => rw [twirlList_cons, trace_powAvg (hU a) (hm a), ih]

/-- Averaging over the `m`-th roots of unity: for `λ ^ m = μ ^ m = 1` with `m ≥ 1`,
`∑_{r < m} (λ μ̄) ^ r` is `m` if `λ = μ` and `0` otherwise (Gottesman, eqs. (13.29)-(13.30)). -/
theorem sum_range_pow_mul_conj {l μ : ℂ} {m : ℕ} (hm : 0 < m) (hl : l ^ m = 1)
    (hμ : μ ^ m = 1) :
    ∑ r ∈ range m, (l * starRingEnd ℂ μ) ^ r = if l = μ then (m : ℂ) else 0 := by
  have hnorm : ‖μ‖ = 1 := by
    have h := congrArg norm hμ
    rw [norm_pow, norm_one] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hm.ne').1 h
  have hμμ : μ * starRingEnd ℂ μ = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]
    simp
  split_ifs with h
  · subst h
    rw [hμμ]
    simp
  · have hne : l * starRingEnd ℂ μ ≠ 1 := by
      intro h1
      apply h
      calc l = l * (starRingEnd ℂ μ * μ) := by rw [mul_comm (starRingEnd ℂ μ), hμμ, mul_one]
        _ = (l * starRingEnd ℂ μ) * μ := by ring
        _ = μ := by rw [h1, one_mul]
    rw [geom_sum_eq hne, mul_pow, ← map_pow, hl, hμ, map_one, mul_one, sub_self, zero_div]

variable {P : ι → Matrix n n ℂ}

theorem IsSpectralFamily.mul_self (hP : IsSpectralFamily P) (i : ι) : P i * P i = P i := by
  simp [hP.mul_eq]

theorem IsSpectralFamily.mul_of_ne (hP : IsSpectralFamily P) {i j : ι} (h : i ≠ j) :
    P i * P j = 0 := by
  simp [hP.mul_eq, h]

/-- The powers of `U = ∑ λ i • P i` are `∑ λ i ^ r • P i`. -/
theorem IsSpectralFamily.pow_eq (hP : IsSpectralFamily P) (l : ι → ℂ) (r : ℕ) :
    (∑ i, l i • P i) ^ r = ∑ i, l i ^ r • P i := by
  induction r with
  | zero => simp [hP.sum_eq_one]
  | succ r ih =>
    rw [pow_succ, ih, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · rw [smul_mul_smul_comm, hP.mul_self, pow_succ]
    · intro j _ hji
      rw [smul_mul_smul_comm, hP.mul_of_ne hji.symm, smul_zero]
    · simp

/-- The adjoint of `∑ c i • P i` is `∑ c̄ i • P i`. -/
theorem IsSpectralFamily.conjTranspose_sum (hP : IsSpectralFamily P) (c : ι → ℂ) :
    (∑ i, c i • P i)ᴴ = ∑ i, starRingEnd ℂ (c i) • P i := by
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [conjTranspose_smul, hP.conjTranspose_eq]
  rfl

/-- Compressing a pinched operator `∑ i j, [C i j] P i ρ P j` by `P k` and `P l`. -/
theorem IsSpectralFamily.mul_sum_ite_mul (hP : IsSpectralFamily P) (C : ι → ι → Prop)
    [DecidableRel C] (ρ : Matrix n n ℂ) (k l : ι) :
    P k * (∑ i, ∑ j, if C i j then P i * ρ * P j else 0) * P l =
      if C k l then P k * ρ * P l else 0 := by
  rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_eq_single k]
  · rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_eq_single l]
    · split_ifs
      · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hP.mul_self, Matrix.mul_assoc,
          hP.mul_self]
      · simp
    · intro j _ hjl
      split_ifs
      · rw [Matrix.mul_assoc, Matrix.mul_assoc, hP.mul_of_ne hjl]
        simp
      · simp
    · simp
  · intro i _ hik
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_eq_zero fun j _ => ?_
    split_ifs
    · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hP.mul_of_ne hik.symm]
      simp
    · simp
  · simp

/-- The pinching by a complete family of projectors with the trivial condition is the identity. -/
theorem IsSpectralFamily.sum_sum_mul (hP : IsSpectralFamily P) (ρ : Matrix n n ℂ) :
    ∑ i, ∑ j, P i * ρ * P j = ρ := by
  calc ∑ i, ∑ j, P i * ρ * P j = ∑ i, P i * ρ * ∑ j, P j := by simp only [Finset.mul_sum]
    _ = (∑ i, P i) * ρ * ∑ j, P j := by simp only [Finset.sum_mul]
    _ = ρ := by rw [hP.sum_eq_one, Matrix.one_mul, Matrix.mul_one]

/-- **Averaging over powers of one unitary** (Gottesman, proof of Theorem 13.6, eq. (13.28)):
for `U = ∑ i, λ i • P i` with `λ i ^ m = 1` and `m ≥ 1`, the averaged conjugation keeps exactly
the blocks `P i ρ P j` with equal eigenvalues `λ i = λ j`. -/
theorem IsSpectralFamily.powAvg_eq (hP : IsSpectralFamily P) {l : ι → ℂ} {m : ℕ} (hm : 0 < m)
    (hl : ∀ i, l i ^ m = 1) (ρ : Matrix n n ℂ) :
    powAvg (∑ i, l i • P i) m ρ = ∑ i, ∑ j, if l i = l j then P i * ρ * P j else 0 := by
  have hterm : ∀ r : ℕ, (∑ i, l i • P i) ^ r * ρ * ((∑ i, l i • P i) ^ r)ᴴ =
      ∑ i, ∑ j, (l i * starRingEnd ℂ (l j)) ^ r • (P i * ρ * P j) := by
    intro r
    rw [hP.pow_eq, hP.conjTranspose_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_pow, mul_pow, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [powAvg, Finset.sum_congr rfl fun r _ => hterm r, Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_smul, sum_range_pow_mul_conj hm (hl i) (hl j), smul_smul]
  split_ifs
  · rw [inv_mul_cancel₀ (by exact_mod_cast hm.ne'), one_smul]
  · rw [mul_zero, zero_smul]

/-- **Twirling by a list of commuting unitaries** (Gottesman, proof of Theorem 13.6): if every
`U a` has spectral decomposition `∑ i, λ a i • P i` with `λ a i ^ m a = 1` and `m a ≥ 1`, then
twirling by the list `as` keeps exactly the blocks `P i ρ P j` whose eigenvalue vectors agree on
`as`. -/
theorem IsSpectralFamily.twirlList_eq (hP : IsSpectralFamily P) {U : A → Matrix n n ℂ}
    {m : A → ℕ} {l : A → ι → ℂ} (hU : ∀ a, U a = ∑ i, l a i • P i) (hm : ∀ a, 0 < m a)
    (hl : ∀ a i, l a i ^ m a = 1) (as : List A) (ρ : Matrix n n ℂ) :
    twirlList U m as ρ =
      ∑ i, ∑ j, if ∀ a ∈ as, l a i = l a j then P i * ρ * P j else 0 := by
  induction as with
  | nil => simpa using (hP.sum_sum_mul ρ).symm
  | cons a as ih =>
    rw [twirlList_cons, ih, hU a, hP.powAvg_eq (hm a) (hl a)]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hc := hP.mul_sum_ite_mul (fun i j => ∀ b ∈ as, l b i = l b j) ρ i j
    simp only [List.forall_mem_cons]
    by_cases h1 : l a i = l a j
    · simp only [h1, true_and, ↓reduceIte]
      rw [hc]
    · simp [h1]

/-- **Gottesman, Theorem 13.6 (twirling to a diagonal mixture), projector form.** Let the
unitaries `U a = ∑ i, λ a i • P i` share the complete family of orthogonal projectors `P i`,
let `λ a i ^ m a = 1` (`U a ^ m a = 1`), and let the eigenvalue vectors `(λ a i)_a` be pairwise
distinct. Applying each `U a` to a uniformly random power converts `ρ` into the block-diagonal
operator `∑ i, P i ρ P i`. -/
theorem IsSpectralFamily.twirlList_eq_pinch (hP : IsSpectralFamily P) {U : A → Matrix n n ℂ}
    {m : A → ℕ} {l : A → ι → ℂ} (hU : ∀ a, U a = ∑ i, l a i • P i) (hm : ∀ a, 0 < m a)
    (hl : ∀ a i, l a i ^ m a = 1) {as : List A}
    (hdist : ∀ i j, (∀ a ∈ as, l a i = l a j) → i = j) (ρ : Matrix n n ℂ) :
    twirlList U m as ρ = ∑ i, P i * ρ * P i := by
  rw [hP.twirlList_eq hU hm hl]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    have h : ¬ ∀ a ∈ as, l a i = l a j := fun h => hji (hdist i j h).symm
    simp only [h, ↓reduceIte]
  · simp

/-- Twirling preserves the weight `tr (P i ρ)` of every block (Gottesman, Theorem 13.6:
`ρ'_{ii} = ρ_{ii}`). -/
theorem IsSpectralFamily.trace_mul_twirlList (hP : IsSpectralFamily P) {U : A → Matrix n n ℂ}
    {m : A → ℕ} {l : A → ι → ℂ} (hU : ∀ a, U a = ∑ i, l a i • P i) (hm : ∀ a, 0 < m a)
    (hl : ∀ a i, l a i ^ m a = 1) {as : List A}
    (hdist : ∀ i j, (∀ a ∈ as, l a i = l a j) → i = j) (ρ : Matrix n n ℂ) (k : ι) :
    (P k * twirlList U m as ρ).trace = (P k * ρ).trace := by
  rw [hP.twirlList_eq_pinch hU hm hl hdist, Finset.mul_sum, Finset.sum_eq_single k]
  · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hP.mul_self, Matrix.trace_mul_comm,
      ← Matrix.mul_assoc, hP.mul_self]
  · intro j _ hjk
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hP.mul_of_ne hjk.symm]
    simp
  · simp

/-- The rank-one operator `|ψ⟩⟨ψ|`. -/
def ketBra (ψ : n → ℂ) : Matrix n n ℂ := vecMulVec ψ (star ψ)

omit [DecidableEq n] in
theorem ketBra_mul_ketBra (ψ φ : n → ℂ) :
    ketBra ψ * ketBra φ = (star ψ ⬝ᵥ φ) • vecMulVec ψ (star φ) := by
  rw [ketBra, ketBra, vecMulVec_mul_vecMulVec, vecMulVec_smul]

omit [DecidableEq n] in
/-- Compressing by `|ψ⟩⟨ψ|` multiplies it by the expectation value:
`|ψ⟩⟨ψ| ρ |ψ⟩⟨ψ| = ⟨ψ|ρ|ψ⟩ |ψ⟩⟨ψ|`. -/
theorem ketBra_mul_mul_ketBra (ψ : n → ℂ) (ρ : Matrix n n ℂ) :
    ketBra ψ * ρ * ketBra ψ = (star ψ ⬝ᵥ (ρ *ᵥ ψ)) • ketBra ψ := by
  rw [ketBra, vecMulVec_mul, vecMulVec_mul_vecMulVec, ← Matrix.dotProduct_mulVec,
    vecMulVec_smul]

/-- The projectors onto the vectors of an orthonormal basis form a complete family of
orthogonal projectors. -/
theorem isSpectralFamily_ketBra {ψ : ι → n → ℂ}
    (horth : ∀ i j, star (ψ i) ⬝ᵥ ψ j = if i = j then 1 else 0)
    (hcomp : ∑ i, ketBra (ψ i) = 1) : IsSpectralFamily fun i => ketBra (ψ i) where
  mul_eq i j := by
    rw [ketBra_mul_ketBra, horth]
    split_ifs with h
    · subst h
      rw [one_smul, ketBra]
    · rw [zero_smul]
  conjTranspose_eq i := by
    rw [ketBra, conjTranspose_vecMulVec, star_star]
  sum_eq_one := hcomp

/-- **Gottesman, Theorem 13.6 (twirling to a diagonal mixture).** Let `ψ i` be an orthonormal
basis, and let the unitaries `U a` satisfy `U a ψ i = λ a i ψ i` and `U a ^ m a = 1` with
`m a ≥ 1`. If the eigenvalue vectors `(λ a i)_a` are pairwise distinct, then applying each
`U a` to a uniformly random power converts any `ρ` into the mixture
`ρ' = ∑ i, ⟨ψ i|ρ|ψ i⟩ |ψ i⟩⟨ψ i|`. -/
theorem twirlList_eq_sum_ketBra {ψ : ι → n → ℂ}
    (horth : ∀ i j, star (ψ i) ⬝ᵥ ψ j = if i = j then 1 else 0)
    (hcomp : ∑ i, ketBra (ψ i) = 1) {U : A → Matrix n n ℂ} {m : A → ℕ} {l : A → ι → ℂ}
    (hU : ∀ a i, U a *ᵥ ψ i = l a i • ψ i) (hpow : ∀ a, U a ^ m a = 1) (hm : ∀ a, 0 < m a)
    {as : List A} (hdist : ∀ i j, (∀ a ∈ as, l a i = l a j) → i = j) (ρ : Matrix n n ℂ) :
    twirlList U m as ρ = ∑ i, (star (ψ i) ⬝ᵥ (ρ *ᵥ ψ i)) • ketBra (ψ i) := by
  have hP := isSpectralFamily_ketBra horth hcomp
  have hdecomp : ∀ a, U a = ∑ i, l a i • ketBra (ψ i) := by
    intro a
    calc U a = U a * ∑ i, ketBra (ψ i) := by rw [hcomp, Matrix.mul_one]
      _ = ∑ i, l a i • ketBra (ψ i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [ketBra, mul_vecMulVec, hU, smul_vecMulVec]
  have hroot : ∀ a i, l a i ^ m a = 1 := by
    intro a i
    have hpowvec : ∀ k : ℕ, U a ^ k *ᵥ ψ i = l a i ^ k • ψ i := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, ← Matrix.mulVec_mulVec, hU, Matrix.mulVec_smul, ih, smul_smul, pow_succ,
          mul_comm]
    have h1 := hpowvec (m a)
    rw [hpow, Matrix.one_mulVec] at h1
    have hne : ψ i ≠ 0 := by
      intro h0
      have := horth i i
      simp [h0] at this
    have h2 : (l a i ^ m a - 1) • ψ i = 0 := by rw [sub_smul, ← h1, one_smul, sub_self]
    exact sub_eq_zero.1 ((smul_eq_zero.1 h2).resolve_right hne)
  rw [hP.twirlList_eq_pinch hdecomp hm hroot hdist]
  exact Finset.sum_congr rfl fun i _ => ketBra_mul_mul_ketBra (ψ i) ρ

/-- The averaged conjugation does not see a global phase of the unitary. -/
theorem powAvg_smul {c : ℂ} (hc : starRingEnd ℂ c * c = 1) (U : Matrix n n ℂ) (m : ℕ)
    (ρ : Matrix n n ℂ) : powAvg (c • U) m ρ = powAvg U m ρ := by
  unfold powAvg
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  have hcr : star (c ^ r) * c ^ r = 1 := by
    rw [star_pow, ← mul_pow]
    exact (congrArg (· ^ r) hc).trans (one_pow r)
  rw [smul_pow, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
    smul_smul, hcr, one_smul]

end General

/-! ### Part 2: Single-qubit Pauli algebra and the face magic states `|R±⟩` -/

section Qubit

theorem sum_F2 {M : Type*} [AddCommMonoid M] (f : F2 → M) : ∑ x : F2, f x = f 0 + f 1 := by
  rw [show (Finset.univ : Finset F2) = {0, 1} from rfl, Finset.sum_pair (by decide)]

/-- The single-qubit operator `X^x Z^z`, sending `|s⟩` to `(-1)^(z s) |s + x⟩`. -/
def xzMat (x z : F2) : Matrix F2 F2 ℂ :=
  Matrix.of fun t s => if t = s + x then (-1) ^ (z * s).val else 0

/-- The Pauli matrix `X`. -/
def sigmaX : Matrix F2 F2 ℂ := xzMat 1 0

/-- The Pauli matrix `Z`. -/
def sigmaZ : Matrix F2 F2 ℂ := xzMat 0 1

/-- The Pauli matrix `Y = i X Z`. -/
noncomputable def sigmaY : Matrix F2 F2 ℂ := Complex.I • xzMat 1 1

/-- The operator `X + Y + Z`, whose `±1` eigenstates are the face magic states `|R±⟩`. -/
noncomputable def sigmaSum : Matrix F2 F2 ℂ := sigmaX + sigmaY + sigmaZ

theorem xzMat_apply (x z t s : F2) :
    xzMat x z t s = if t = s + x then (-1) ^ (z * s).val else 0 := rfl

/-- Explicit entries of the single-qubit matrices, for case analysis on `F2`. -/
theorem F2_cases (a : F2) : a = 0 ∨ a = 1 := F2.eq_zero_or_eq_one a

theorem F2_one_add_one : (1 : F2) + 1 = 0 := rfl
theorem F2_val_one : (1 : F2).val = 1 := rfl
theorem F2_one_ne_zero : (1 : F2) ≠ 0 := by decide
theorem F2_zero_ne_one : (0 : F2) ≠ 1 := by decide

attribute [local simp] F2_one_add_one F2_val_one F2_one_ne_zero F2_zero_ne_one

/-- `(X + Y + Z) ^ 2 = 3`: the three Pauli matrices anticommute pairwise and square to `1`. -/
theorem sigmaSum_mul_self : sigmaSum * sigmaSum = (3 : ℂ) • 1 := by
  ext a b
  simp only [sigmaSum, sigmaX, sigmaY, sigmaZ, Matrix.mul_apply, sum_F2, Matrix.add_apply,
    Matrix.smul_apply, xzMat_apply, Matrix.one_apply, smul_eq_mul]
  rcases F2_cases a with rfl | rfl <;> rcases F2_cases b with rfl | rfl <;>
    simp <;> ring_nf <;> simp [Complex.I_sq] <;> ring

theorem sigmaSum_conjTranspose : sigmaSumᴴ = sigmaSum := by
  ext a b
  simp only [sigmaSum, sigmaX, sigmaY, sigmaZ, Matrix.conjTranspose_apply, Matrix.add_apply,
    Matrix.smul_apply, xzMat_apply, smul_eq_mul]
  rcases F2_cases a with rfl | rfl <;> rcases F2_cases b with rfl | rfl <;> simp

/-- The single-qubit operator `½ (1 + c (X + Y + Z))`. For real `c` with `|c| ≤ 1/√3` it is the
density matrix with Bloch vector `c (1, 1, 1)`; `c = ±1/√3` gives the face magic states
`|R±⟩⟨R±|` (Gottesman, eq. (13.33)). -/
noncomputable def faceState (c : ℂ) : Matrix F2 F2 ℂ := (2 : ℂ)⁻¹ • (1 + c • sigmaSum)

/-- The product rule `(1 + c σ)(1 + c' σ) = (1 + 3 c c') + (c + c') σ` with `σ = X + Y + Z`. -/
theorem faceState_mul_faceState (c c' : ℂ) :
    faceState c * faceState c' =
      (2 : ℂ)⁻¹ •
        ((2 : ℂ)⁻¹ • ((1 + 3 * c * c') • (1 : Matrix F2 F2 ℂ) + (c + c') • sigmaSum)) := by
  simp only [faceState, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
    Matrix.one_mul, Matrix.mul_one, sigmaSum_mul_self, smul_smul, smul_add, add_smul]
  module

theorem faceState_conjTranspose (c : ℝ) : (faceState c)ᴴ = faceState c := by
  simp [faceState, Matrix.conjTranspose_smul, sigmaSum_conjTranspose]

theorem trace_sigmaSum : sigmaSum.trace = 0 := by
  simp [Matrix.trace, sum_F2, sigmaSum, sigmaX, sigmaY, sigmaZ, xzMat_apply]

theorem trace_faceState (c : ℂ) : (faceState c).trace = 1 := by
  simp only [faceState, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_one, Matrix.trace_smul,
    trace_sigmaSum, smul_zero, add_zero]
  norm_num [show Fintype.card F2 = 2 from rfl]

/-- The value `1/√3` of the Bloch coefficient of the face magic state `|R+⟩`. -/
noncomputable def invSqrt3 : ℂ := ((Real.sqrt 3 : ℝ) : ℂ)⁻¹

theorem invSqrt3_sq : invSqrt3 ^ 2 = 3⁻¹ := by
  rw [invSqrt3, inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  push_cast
  rfl

theorem three_mul_invSqrt3_sq : 3 * invSqrt3 * invSqrt3 = 1 := by
  rw [mul_assoc, ← sq, invSqrt3_sq]
  norm_num

/-- The projector `|R+⟩⟨R+| = ½ (1 + (X + Y + Z)/√3)` onto the face magic state
(Gottesman, eq. (13.33)). -/
noncomputable def projRPlus : Matrix F2 F2 ℂ := faceState invSqrt3

/-- The projector `|R-⟩⟨R-| = ½ (1 - (X + Y + Z)/√3)` onto the antipodal face state
(Gottesman, eq. (13.33)). -/
noncomputable def projRMinus : Matrix F2 F2 ℂ := faceState (-invSqrt3)

theorem projRPlus_mul_self : projRPlus * projRPlus = projRPlus := by
  rw [projRPlus, faceState_mul_faceState, three_mul_invSqrt3_sq, faceState]
  congr 1
  rw [show (1 + 1 : ℂ) = 2 by norm_num, show invSqrt3 + invSqrt3 = 2 * invSqrt3 by ring,
    smul_add, smul_smul, smul_smul]
  congr 2
  · norm_num
  · ring

theorem projRMinus_mul_self : projRMinus * projRMinus = projRMinus := by
  rw [projRMinus, faceState_mul_faceState, show 3 * -invSqrt3 * -invSqrt3 =
    3 * invSqrt3 * invSqrt3 by ring, three_mul_invSqrt3_sq, faceState]
  congr 1
  rw [show (1 + 1 : ℂ) = 2 by norm_num, show -invSqrt3 + -invSqrt3 = 2 * -invSqrt3 by ring,
    smul_add, smul_smul, smul_smul]
  congr 2
  · norm_num
  · ring

theorem projRPlus_mul_projRMinus : projRPlus * projRMinus = 0 := by
  rw [projRPlus, projRMinus, faceState_mul_faceState, show 3 * invSqrt3 * -invSqrt3 =
    -(3 * invSqrt3 * invSqrt3) by ring, three_mul_invSqrt3_sq]
  simp

theorem projRMinus_mul_projRPlus : projRMinus * projRPlus = 0 := by
  rw [projRPlus, projRMinus, faceState_mul_faceState, show 3 * -invSqrt3 * invSqrt3 =
    -(3 * invSqrt3 * invSqrt3) by ring, three_mul_invSqrt3_sq]
  simp

theorem projRPlus_add_projRMinus : projRPlus + projRMinus = 1 := by
  rw [projRPlus, projRMinus, faceState, faceState, ← smul_add, neg_smul]
  rw [show (1 + invSqrt3 • sigmaSum + (1 + -(invSqrt3 • sigmaSum)) : Matrix F2 F2 ℂ) =
    (2 : ℂ) • 1 by rw [two_smul]; abel, smul_smul]
  norm_num

/-- The face projectors indexed by `Bool` (`false ↦ |R+⟩⟨R+|`, `true ↦ |R-⟩⟨R-|`). -/
noncomputable def projR : Bool → Matrix F2 F2 ℂ
  | false => projRPlus
  | true => projRMinus

theorem isSpectralFamily_projR : IsSpectralFamily projR where
  mul_eq i j := by
    cases i <;> cases j <;> simp [projR, projRPlus_mul_self, projRMinus_mul_self,
      projRPlus_mul_projRMinus, projRMinus_mul_projRPlus]
  conjTranspose_eq i := by
    have h : ((invSqrt3 : ℂ)) = ((Real.sqrt 3)⁻¹ : ℝ) := by simp [invSqrt3]
    cases i
    · simpa [projR, projRPlus, h] using faceState_conjTranspose (Real.sqrt 3)⁻¹
    · simpa [projR, projRMinus, h] using faceState_conjTranspose (-(Real.sqrt 3)⁻¹)
  sum_eq_one := by
    rw [Fintype.sum_bool]
    simpa [projR, add_comm] using projRPlus_add_projRMinus

/-- A rank-one projector on a qubit compresses every operator to a multiple of itself:
`P * P = P` and `tr P = 1` give `P A P = tr (P A) P`. -/
theorem mul_mul_eq_trace_smul (P A : Matrix F2 F2 ℂ) (hP : P * P = P) (htr : P.trace = 1) :
    P * A * P = (P * A).trace • P := by
  have h1 : P 0 0 * P 0 0 + P 0 1 * P 1 0 = P 0 0 := by
    simpa [Matrix.mul_apply, sum_F2] using congrFun (congrFun hP 0) 0
  have h5 : P 0 0 + P 1 1 = 1 := by simpa [Matrix.trace, sum_F2] using htr
  ext i j
  rcases F2_cases i with rfl | rfl <;> rcases F2_cases j with rfl | rfl <;>
    simp only [Matrix.mul_apply, sum_F2, Matrix.trace, Matrix.diag_apply, Matrix.smul_apply,
      smul_eq_mul]
  · linear_combination A 1 1 * (h1 - P 0 0 * h5)
  · linear_combination -(A 0 1 * (h1 - P 0 0 * h5))
  · linear_combination -(A 1 0 * (h1 - P 0 0 * h5))
  · linear_combination A 0 0 * (h1 - P 0 0 * h5)

theorem trace_projRPlus : projRPlus.trace = 1 := trace_faceState _

theorem trace_projRMinus : projRMinus.trace = 1 := trace_faceState _

/-- `√3` as a complex number. -/
noncomputable def sqrt3 : ℂ := ((Real.sqrt 3 : ℝ) : ℂ)

theorem sqrt3_mul_self : sqrt3 * sqrt3 = 3 := by
  rw [sqrt3, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  push_cast
  rfl

theorem sqrt3_ne_zero : sqrt3 ≠ 0 := by
  intro h
  have := sqrt3_mul_self
  rw [h, zero_mul] at this
  norm_num at this

theorem invSqrt3_eq : invSqrt3 = sqrt3⁻¹ := rfl

/-- The eigenvalue `e^{iπ/3} = (1 + i√3)/2` of the face Clifford `R` on `|R+⟩`
(Gottesman, eq. (13.31)). -/
noncomputable def zeta6 : ℂ := (1 + sqrt3 * Complex.I) / 2

/-- The eigenvalue `e^{-iπ/3} = (1 - i√3)/2` of the face Clifford `R` on `|R-⟩`
(Gottesman, eq. (13.31)). -/
noncomputable def zeta6bar : ℂ := (1 - sqrt3 * Complex.I) / 2

theorem zeta6_eq_exp : zeta6 = Complex.exp ((Real.pi / 3 : ℝ) * Complex.I) := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_three,
    Real.sin_pi_div_three, zeta6, sqrt3]
  push_cast
  ring

theorem zeta6bar_eq_exp : zeta6bar = Complex.exp ((-(Real.pi / 3) : ℝ) * Complex.I) := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg,
    Real.sin_neg, Real.cos_pi_div_three, Real.sin_pi_div_three, zeta6bar, sqrt3]
  push_cast
  ring

theorem star_zeta6 : starRingEnd ℂ zeta6 = zeta6bar := by
  rw [zeta6, zeta6bar, map_div₀, map_add, map_one, map_mul, Complex.conj_I, sqrt3,
    Complex.conj_ofReal, map_ofNat]
  ring

theorem zeta6bar_mul_zeta6 : zeta6bar * zeta6 = 1 := by
  rw [zeta6, zeta6bar]
  linear_combination (-Complex.I ^ 2 / 4) * sqrt3_mul_self + (-3 / 4 : ℂ) * Complex.I_sq

theorem zeta6_mul_zeta6bar : zeta6 * zeta6bar = 1 := by rw [mul_comm, zeta6bar_mul_zeta6]

theorem zeta6_add_zeta6bar : zeta6 + zeta6bar = 1 := by
  rw [zeta6, zeta6bar]
  ring

theorem zeta6_sq : zeta6 ^ 2 = zeta6 - 1 := by
  rw [zeta6]
  linear_combination (Complex.I ^ 2 / 4) * sqrt3_mul_self + (3 / 4 : ℂ) * Complex.I_sq

theorem zeta6_pow_three : zeta6 ^ 3 = -1 := by
  linear_combination (zeta6 + 1) * zeta6_sq

theorem zeta6bar_pow_three : zeta6bar ^ 3 = -1 := by
  have h := congrArg (starRingEnd ℂ) zeta6_pow_three
  rwa [map_pow, star_zeta6, map_neg, map_one] at h

/-- The face Clifford `R = ½ (1 + i (X + Y + Z))`, which maps `X ↦ Z ↦ Y ↦ X` under
conjugation; with the global phase of Gottesman, eq. (13.32), its eigenvalues are `e^{± iπ/3}`
on `|R±⟩`. -/
noncomputable def rGate : Matrix F2 F2 ℂ := (2 : ℂ)⁻¹ • (1 + Complex.I • sigmaSum)

/-- **Spectral decomposition of `R`** (Gottesman, eq. (13.31)):
`R = e^{iπ/3} |R+⟩⟨R+| + e^{-iπ/3} |R-⟩⟨R-|`. -/
theorem rGate_eq_spectral : rGate = zeta6 • projRPlus + zeta6bar • projRMinus := by
  have h1 : (zeta6 - zeta6bar) * invSqrt3 = Complex.I := by
    rw [invSqrt3_eq, zeta6, zeta6bar]
    field_simp [sqrt3_ne_zero]
    ring
  have h2 : zeta6 • projRPlus + zeta6bar • projRMinus =
      (2 : ℂ)⁻¹ • ((zeta6 + zeta6bar) • (1 : Matrix F2 F2 ℂ) +
        ((zeta6 - zeta6bar) * invSqrt3) • sigmaSum) := by
    simp only [projRPlus, projRMinus, faceState]
    module
  rw [h2, h1, zeta6_add_zeta6bar, one_smul, rGate]

/-- The eigenvalues of `R` on `|R+⟩` (`false`) and `|R-⟩` (`true`). -/
noncomputable def rEig : Bool → ℂ
  | false => zeta6
  | true => zeta6bar

theorem rGate_eq_sum : rGate = ∑ b, rEig b • projR b := by
  rw [Fintype.sum_bool, rGate_eq_spectral]
  simp [projR, rEig, add_comm]

theorem star_rEig_mul_rEig (b : Bool) : starRingEnd ℂ (rEig b) * rEig b = 1 := by
  cases b
  · rw [rEig, star_zeta6, zeta6bar_mul_zeta6]
  · rw [rEig, ← star_zeta6, Complex.conj_conj, star_zeta6, zeta6_mul_zeta6bar]

/-- The book's matrix for `R` (Gottesman, eq. (13.32)): `R = (e^{iπ/4}/√2) [[1, 1], [i, -i]]`. -/
theorem rGate_eq_book :
    rGate = (Complex.exp ((Real.pi / 4 : ℝ) * Complex.I) / ((Real.sqrt 2 : ℝ) : ℂ)) •
      Matrix.of fun a b : F2 => if a = 0 then (1 : ℂ) else Complex.I * (-1) ^ b.val := by
  have hexp : Complex.exp ((Real.pi / 4 : ℝ) * Complex.I) / ((Real.sqrt 2 : ℝ) : ℂ) =
      (1 + Complex.I) / 2 := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four,
      Real.sin_pi_div_four]
    have hs : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'
    field_simp
    push_cast
    ring
  rw [hexp]
  ext a b
  simp only [rGate, sigmaSum, sigmaX, sigmaY, sigmaZ, Matrix.smul_apply, Matrix.add_apply,
    Matrix.one_apply, xzMat_apply, Matrix.of_apply, smul_eq_mul]
  rcases F2_cases a with rfl | rfl <;> rcases F2_cases b with rfl | rfl <;> simp <;> ring_nf <;>
    simp [Complex.I_sq] <;> ring

theorem rGate_conjTranspose : rGateᴴ = (2 : ℂ)⁻¹ • (1 - Complex.I • sigmaSum) := by
  rw [rGate, Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
    Matrix.conjTranspose_smul, sigmaSum_conjTranspose]
  simp [sub_eq_add_neg]

/-- `R` is unitary. -/
theorem rGate_conjTranspose_mul_self : rGateᴴ * rGate = 1 := by
  rw [rGate_eq_sum, isSpectralFamily_projR.conjTranspose_sum, Finset.sum_mul_sum]
  rw [← isSpectralFamily_projR.sum_eq_one]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · rw [smul_mul_smul_comm, isSpectralFamily_projR.mul_self, star_rEig_mul_rEig, one_smul]
  · intro j _ hji
    rw [smul_mul_smul_comm, isSpectralFamily_projR.mul_of_ne hji.symm, smul_zero]
  · simp

/-- `R ^ 3 = -1`: the face Clifford has order `3` up to the phase `-1`. -/
theorem rGate_pow_three : rGate ^ 3 = -1 := by
  rw [rGate_eq_sum, isSpectralFamily_projR.pow_eq, Fintype.sum_bool]
  simp only [rEig, zeta6_pow_three, zeta6bar_pow_three, neg_smul, one_smul]
  rw [← neg_add, ← Fintype.sum_bool projR, isSpectralFamily_projR.sum_eq_one]

/-- `R` conjugates `X` to `Z` (Gottesman, Section 13.5.3: `R : X ↦ Z ↦ Y ↦ X`). -/
theorem rGate_conj_sigmaX : rGate * sigmaX * rGateᴴ = sigmaZ := by
  rw [rGate_conjTranspose]
  ext a b
  simp only [rGate, sigmaSum, sigmaX, sigmaY, sigmaZ, Matrix.mul_apply, sum_F2,
    Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply, xzMat_apply,
    smul_eq_mul]
  rcases F2_cases a with rfl | rfl <;> rcases F2_cases b with rfl | rfl <;> simp <;> ring_nf <;>
    simp [Complex.I_sq, Complex.I_pow_four] <;> ring

/-- `R` conjugates `Z` to `Y`. -/
theorem rGate_conj_sigmaZ : rGate * sigmaZ * rGateᴴ = sigmaY := by
  rw [rGate_conjTranspose]
  ext a b
  simp only [rGate, sigmaSum, sigmaX, sigmaY, sigmaZ, Matrix.mul_apply, sum_F2,
    Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply, xzMat_apply,
    smul_eq_mul]
  rcases F2_cases a with rfl | rfl <;> rcases F2_cases b with rfl | rfl <;> simp <;> ring_nf <;>
    simp [Complex.I_pow_four] <;> ring

/-- `R` conjugates `Y` to `X`. -/
theorem rGate_conj_sigmaY : rGate * sigmaY * rGateᴴ = sigmaX := by
  rw [rGate_conjTranspose]
  ext a b
  simp only [rGate, sigmaSum, sigmaX, sigmaY, sigmaZ, Matrix.mul_apply, sum_F2,
    Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply, xzMat_apply,
    smul_eq_mul]
  rcases F2_cases a with rfl | rfl <;> rcases F2_cases b with rfl | rfl <;> simp <;> ring_nf <;>
    simp [Complex.I_pow_four] <;> ring

/-! ### Part 3: The face-state twirl `{1, R, R²}` (Protocol 13.5, step 2) -/

/-- The twirl of Protocol 13.5, step 2: apply `1`, `R`, or `R²`, each with probability `1/3`
(Gottesman, Section 13.5.3). -/
noncomputable def twirlR (ρ : Matrix F2 F2 ℂ) : Matrix F2 F2 ℂ := powAvg rGate 3 ρ

/-- The twirl by `R` is a quantum channel (a uniform mixture of the unitaries `1, R, R²`). -/
theorem twirlR_eq_map_mixture (ρ : Matrix F2 F2 ℂ) :
    twirlR ρ = (KrausFamily.mixture (fun _ : Fin 3 => ((3 : ℝ)⁻¹))
      fun r => rGate ^ (r : ℕ)).map ρ := by
  rw [twirlR, powAvg_eq_map_mixture]
  norm_num

theorem isTP_twirlR :
    (KrausFamily.mixture (fun _ : Fin 3 => ((3 : ℕ) : ℝ)⁻¹) fun r => rGate ^ (r : ℕ)).IsTP :=
  isTP_powAvg_mixture rGate_conjTranspose_mul_self (by norm_num)

theorem zeta6bar_sq : zeta6bar ^ 2 = zeta6bar - 1 := by
  have h := congrArg (starRingEnd ℂ) zeta6_sq
  rwa [map_pow, map_sub, map_one, star_zeta6] at h

/-- **Gottesman, Theorem 13.6 for the face twirl:** twirling by `{1, R, R²}` maps any single-qubit
operator to its block-diagonal part in the eigenbasis `|R±⟩` of `R`. -/
theorem twirlR_eq_pinch (ρ : Matrix F2 F2 ℂ) :
    twirlR ρ = projRPlus * ρ * projRPlus + projRMinus * ρ * projRMinus := by
  let l : Bool → ℂ := fun b => if b then zeta6bar ^ 2 else 1
  have hU : zeta6bar • rGate = ∑ b, l b • projR b := by
    rw [rGate_eq_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [smul_smul]
    cases b
    · simp [l, rEig, zeta6bar_mul_zeta6]
    · simp [l, rEig, sq]
  have hc : starRingEnd ℂ zeta6bar * zeta6bar = 1 := by
    rw [← star_zeta6, Complex.conj_conj, star_zeta6, zeta6_mul_zeta6bar]
  have hl : ∀ b, l b ^ 3 = 1 := by
    intro b
    cases b
    · simp [l]
    · simp only [l, ↓reduceIte]
      rw [← pow_mul, show 2 * 3 = 3 * 2 from rfl, pow_mul, zeta6bar_pow_three]
      norm_num
  have hne : l true ≠ l false := by
    simp only [l, Bool.false_eq_true, ↓reduceIte, ne_eq]
    intro h
    rw [zeta6bar_sq] at h
    have h2 : zeta6bar = 2 := by linear_combination h
    have h3 : zeta6 = -1 := by linear_combination zeta6_add_zeta6bar - h2
    have h4 := zeta6_mul_zeta6bar
    rw [h2, h3] at h4
    norm_num at h4
  rw [twirlR, ← powAvg_smul hc, hU, isSpectralFamily_projR.powAvg_eq (by norm_num) hl,
    Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
  simp only [hne, hne.symm, ↓reduceIte, add_zero, zero_add, projR]
  rw [add_comm]

/-- The twirled state is a mixture of `|R+⟩⟨R+|` and `|R-⟩⟨R-|` with the original weights
`⟨R±|ρ|R±⟩ = tr (|R±⟩⟨R±| ρ)` (Gottesman, Theorem 13.6). -/
theorem twirlR_eq_mixture (ρ : Matrix F2 F2 ℂ) :
    twirlR ρ = (projRPlus * ρ).trace • projRPlus + (projRMinus * ρ).trace • projRMinus := by
  rw [twirlR_eq_pinch, mul_mul_eq_trace_smul _ _ projRPlus_mul_self trace_projRPlus,
    mul_mul_eq_trace_smul _ _ projRMinus_mul_self trace_projRMinus]

/-- The twirl preserves the fidelity `⟨R+|ρ|R+⟩` with the face magic state. -/
theorem trace_projRPlus_mul_twirlR (ρ : Matrix F2 F2 ℂ) :
    (projRPlus * twirlR ρ).trace = (projRPlus * ρ).trace := by
  rw [twirlR_eq_pinch, Matrix.mul_add, Matrix.trace_add, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, projRPlus_mul_self, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    projRPlus_mul_projRMinus, Matrix.zero_mul, Matrix.zero_mul, Matrix.trace_zero, add_zero,
    Matrix.trace_mul_comm, ← Matrix.mul_assoc, projRPlus_mul_self]

/-- The mixture `(1 - ε) |R+⟩⟨R+| + ε |R-⟩⟨R-|` is the state with Bloch vector
`((1 - 2ε)/√3) (1, 1, 1)`. -/
theorem faceState_eq_mix (ε : ℂ) :
    faceState ((1 - 2 * ε) * invSqrt3) = (1 - ε) • projRPlus + ε • projRMinus := by
  simp only [projRPlus, projRMinus, faceState]
  module

/-- **The face twirl produces the stochastic face-error model** (Gottesman, Section 13.5.3):
for any single-qubit density operator `ρ` (trace `1`) with infidelity
`ε = 1 - ⟨R+|ρ|R+⟩`, the twirled state is `(1 - ε) |R+⟩⟨R+| + ε |R-⟩⟨R-|`, the state with
Bloch vector `((1 - 2ε)/√3) (1, 1, 1)`. -/
theorem twirlR_eq_faceState {ρ : Matrix F2 F2 ℂ} (hρ : ρ.trace = 1) :
    twirlR ρ = faceState ((1 - 2 * (1 - (projRPlus * ρ).trace)) * invSqrt3) := by
  have hminus : (projRMinus * ρ).trace = 1 - (projRPlus * ρ).trace := by
    have h : projRMinus = 1 - projRPlus := by rw [← projRPlus_add_projRMinus]; abel
    rw [h, Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, hρ]
  rw [twirlR_eq_mixture, faceState_eq_mix, hminus, sub_sub_cancel]

/-! ### Part 4: The `T`-type twirl `{1, X R_{π/4}†}` (Section 13.5.2) -/

open GateTeleportation

/-- The phase `e^{iπ/8}`. -/
noncomputable def tPhase : ℂ := Complex.exp ((Real.pi / 8 : ℝ) * Complex.I)

/-- The normalization `1/√2`. -/
noncomputable def invSqrt2 : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹

theorem tPhase_ne_zero : tPhase ≠ 0 := Complex.exp_ne_zero _

theorem star_tPhase : starRingEnd ℂ tPhase = tPhase⁻¹ := by
  rw [tPhase, ← Complex.exp_conj, ← Complex.exp_neg]
  congr 1
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
  ring

theorem star_invSqrt2 : starRingEnd ℂ invSqrt2 = invSqrt2 := by
  simp [invSqrt2, Complex.conj_ofReal]

theorem invSqrt2_mul_self : invSqrt2 * invSqrt2 = 2⁻¹ := by
  rw [invSqrt2, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  push_cast
  rfl

theorem invSqrt2_sq : invSqrt2 ^ 2 = 2⁻¹ := by rw [sq, invSqrt2_mul_self]

theorem magicStateT_zero : magicStateT 0 = tPhase⁻¹ * invSqrt2 := by
  rw [magicStateT_apply, tPhase, invSqrt2, ← Complex.exp_neg]
  congr 2
  simp

theorem magicStateT_one : magicStateT 1 = tPhase * invSqrt2 := by
  rw [magicStateT_apply, tPhase, invSqrt2]
  congr 2
  simp [show (1 : F2).val = 1 from rfl]

/-- `R_{π/4} = diag(e^{-iπ/4}, e^{iπ/4}) = diag(e^{-2iπ/8}, e^{2iπ/8})`. -/
theorem rot_pi_div_four_apply (a b : F2) :
    Qubit.rot (Real.pi / 4) a b = if a = b then (if a = 0 then tPhase⁻¹ ^ 2 else tPhase ^ 2)
      else 0 := by
  rw [Qubit.rot, Matrix.diagonal_apply]
  split_ifs with h1 h2
  · subst h2
    rw [tPhase, ← Complex.exp_neg, ← Complex.exp_natCast_mul]
    congr 1
    push_cast
    simp
    ring
  · rcases F2_cases a with rfl | rfl
    · exact absurd rfl h2
    · rw [tPhase, ← Complex.exp_natCast_mul]
      congr 1
      push_cast
      simp [show (1 : F2).val = 1 from rfl]
      ring
  · rfl

/-- The twirling Clifford `U = X R_{π/4}†` of Section 13.5.2, which fixes `|T⟩ = R_{π/8} |+⟩`
(Gottesman, p. 241). -/
noncomputable def uT : Matrix F2 F2 ℂ := sigmaX * (Qubit.rot (Real.pi / 4))ᴴ

theorem uT_apply (a b : F2) :
    uT a b = if a = b then 0 else if a = 0 then tPhase⁻¹ ^ 2 else tPhase ^ 2 := by
  rw [uT, Matrix.mul_apply, sum_F2]
  simp only [sigmaX, xzMat_apply, Matrix.conjTranspose_apply, rot_pi_div_four_apply]
  rcases F2_cases a with rfl | rfl <;> rcases F2_cases b with rfl | rfl <;>
    simp [star_tPhase]

/-- The orthogonal state `Z|T⟩ = R_{π/8} |-⟩`. -/
noncomputable def magicStateTPerp : F2 → ℂ := sigmaZ *ᵥ magicStateT

theorem magicStateTPerp_zero : magicStateTPerp 0 = tPhase⁻¹ * invSqrt2 := by
  simp [magicStateTPerp, Matrix.mulVec, dotProduct, sigmaZ, xzMat_apply, magicStateT_zero]

theorem magicStateTPerp_one : magicStateTPerp 1 = -(tPhase * invSqrt2) := by
  simp [magicStateTPerp, Matrix.mulVec, dotProduct, sigmaZ, xzMat_apply, magicStateT_one]

/-- `U |T⟩ = |T⟩` (Gottesman, p. 241). -/
theorem uT_mulVec_magicStateT : uT *ᵥ magicStateT = magicStateT := by
  funext a
  simp only [Matrix.mulVec, dotProduct, sum_F2, uT_apply]
  rcases F2_cases a with rfl | rfl <;> simp [magicStateT_zero, magicStateT_one] <;>
    field_simp [tPhase_ne_zero]

/-- `U Z|T⟩ = -Z|T⟩`. -/
theorem uT_mulVec_magicStateTPerp : uT *ᵥ magicStateTPerp = -magicStateTPerp := by
  funext a
  simp only [Matrix.mulVec, dotProduct, sum_F2, uT_apply, Pi.neg_apply]
  rcases F2_cases a with rfl | rfl <;> simp [magicStateTPerp_zero, magicStateTPerp_one] <;>
    field_simp [tPhase_ne_zero]

/-- `U ^ 2 = 1`. -/
theorem uT_sq : uT ^ 2 = 1 := by
  rw [sq]
  ext a b
  simp only [Matrix.mul_apply, sum_F2, uT_apply, Matrix.one_apply]
  rcases F2_cases a with rfl | rfl <;> rcases F2_cases b with rfl | rfl <;> simp <;>
    field_simp [tPhase_ne_zero]

/-- The basis `|T⟩, Z|T⟩` indexed by `Bool`. -/
noncomputable def tBasis : Bool → F2 → ℂ
  | false => magicStateT
  | true => magicStateTPerp

theorem tPhase_mul_star : tPhase * starRingEnd ℂ tPhase = 1 := by
  rw [star_tPhase, mul_inv_cancel₀ tPhase_ne_zero]

theorem tBasis_orthonormal (i j : Bool) :
    star (tBasis i) ⬝ᵥ tBasis j = if i = j then 1 else 0 := by
  cases i <;> cases j <;>
    simp only [tBasis, dotProduct, sum_F2, Pi.star_apply, magicStateT_zero, magicStateT_one,
      magicStateTPerp_zero, magicStateTPerp_one, RCLike.star_def, map_mul, map_neg, map_inv₀,
      star_tPhase, star_invSqrt2, inv_inv] <;> simp <;>
    field_simp [tPhase_ne_zero] <;> norm_num [invSqrt2_sq]

theorem tBasis_complete : ∑ i, ketBra (tBasis i) = 1 := by
  rw [Fintype.sum_bool]
  ext a b
  simp only [Matrix.add_apply, ketBra, vecMulVec_apply, tBasis, Pi.star_apply,
    Matrix.one_apply, RCLike.star_def]
  rcases F2_cases a with rfl | rfl <;> rcases F2_cases b with rfl | rfl <;>
    simp only [magicStateT_zero, magicStateT_one, magicStateTPerp_zero, magicStateTPerp_one,
      map_mul, map_neg, map_inv₀, star_tPhase, star_invSqrt2, inv_inv] <;> simp <;>
    field_simp [tPhase_ne_zero] <;> norm_num [invSqrt2_sq]

/-- The twirl of Section 13.5.2: apply `U = X R_{π/4}†` with probability `1/2`. -/
noncomputable def twirlT (ρ : Matrix F2 F2 ℂ) : Matrix F2 F2 ℂ := powAvg uT 2 ρ

/-- **Gottesman, Theorem 13.6 for the `T`-type twirl** (Section 13.5.2): applying
`U = X R_{π/4}†` with probability `1/2` converts any single-qubit operator into the mixture
`⟨T|ρ|T⟩ |T⟩⟨T| + ⟨T|ZρZ|T⟩ Z|T⟩⟨T|Z` of the `±1` eigenstates `R_{π/8} |±⟩` of `U`. -/
theorem twirlT_eq (ρ : Matrix F2 F2 ℂ) :
    twirlT ρ = (star magicStateT ⬝ᵥ (ρ *ᵥ magicStateT)) • ketBra magicStateT +
      (star magicStateTPerp ⬝ᵥ (ρ *ᵥ magicStateTPerp)) • ketBra magicStateTPerp := by
  have h := twirlList_eq_sum_ketBra (A := Unit) tBasis_orthonormal tBasis_complete
    (U := fun _ => uT) (m := fun _ => 2) (l := fun _ b => if b then -1 else 1)
    (fun _ b => by cases b <;> simp [tBasis, uT_mulVec_magicStateT, uT_mulVec_magicStateTPerp])
    (fun _ => uT_sq) (fun _ => by norm_num) (as := [()])
    (fun i j h => by
      have := h () (List.mem_singleton_self _)
      revert this
      cases i <;> cases j <;> norm_num) ρ
  rw [Fintype.sum_bool] at h
  rw [twirlT, show powAvg uT 2 ρ = twirlList (fun _ : Unit => uT) (fun _ => 2) [()] ρ from rfl, h]
  simp only [tBasis]
  rw [add_comm]

/-- `Z|T⟩⟨T|Z = |Z T⟩⟨Z T|`. -/
theorem ketBra_magicStateTPerp : ketBra magicStateTPerp = sigmaZ * ketBra magicStateT * sigmaZ := by
  ext a b
  simp only [ketBra, vecMulVec_apply, Matrix.mul_apply, sum_F2, Pi.star_apply, sigmaZ,
    xzMat_apply]
  rcases F2_cases a with rfl | rfl <;> rcases F2_cases b with rfl | rfl <;>
    simp [magicStateTPerp_zero, magicStateTPerp_one, magicStateT_zero, magicStateT_one]

/-- **The `T`-type twirl produces the stochastic `Z`-error model** (Gottesman, Section 13.5.2):
for any single-qubit density operator `ρ` (trace `1`) with infidelity `ε = 1 - ⟨T|ρ|T⟩`,
`twirlT ρ = (1 - ε) |T⟩⟨T| + ε Z|T⟩⟨T|Z`: with probability `ε` a `Z` error on a perfect magic
state. This is the input model of 15-to-1 distillation (`QRM15.logicalZErrProb`). -/
theorem twirlT_eq_zError {ρ : Matrix F2 F2 ℂ} (hρ : ρ.trace = 1) :
    twirlT ρ = (1 - (1 - star magicStateT ⬝ᵥ (ρ *ᵥ magicStateT))) • ketBra magicStateT +
      (1 - star magicStateT ⬝ᵥ (ρ *ᵥ magicStateT)) •
        (sigmaZ * ketBra magicStateT * sigmaZ) := by
  have htr : ρ.trace = ∑ i, star (tBasis i) ⬝ᵥ (ρ *ᵥ tBasis i) := by
    calc ρ.trace = (ρ * ∑ i, ketBra (tBasis i)).trace := by rw [tBasis_complete, Matrix.mul_one]
      _ = ∑ i, star (tBasis i) ⬝ᵥ (ρ *ᵥ tBasis i) := by
        rw [Matrix.mul_sum, Matrix.trace_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [ketBra, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm]
  rw [Fintype.sum_bool, hρ] at htr
  simp only [tBasis] at htr
  rw [twirlT_eq, ← ketBra_magicStateTPerp, sub_sub_cancel]
  congr 2
  linear_combination -htr

/-- `tr (|ψ⟩⟨ψ| M) = ⟨ψ|M|ψ⟩`. -/
theorem trace_ketBra_mul (ψ : F2 → ℂ) (M : Matrix F2 F2 ℂ) :
    (ketBra ψ * M).trace = star ψ ⬝ᵥ (M *ᵥ ψ) := by
  rw [ketBra, vecMulVec_mul, trace_vecMulVec, dotProduct_comm, ← Matrix.dotProduct_mulVec]

/-- The `T`-type twirl preserves the fidelity `⟨T|ρ|T⟩` (Gottesman, Theorem 13.6). -/
theorem fidelity_twirlT (ρ : Matrix F2 F2 ℂ) :
    (ketBra magicStateT * twirlT ρ).trace = (ketBra magicStateT * ρ).trace := by
  have hP := isSpectralFamily_ketBra tBasis_orthonormal tBasis_complete
  have e0 : ketBra magicStateT * ketBra magicStateT = ketBra magicStateT := hP.mul_self false
  have e1 : ketBra magicStateT * ketBra magicStateTPerp = 0 :=
    hP.mul_of_ne (i := false) (j := true) (by decide)
  have htr : (ketBra magicStateT).trace = 1 := by
    rw [ketBra, trace_vecMulVec, dotProduct_comm, star_magicStateT_dotProduct]
  rw [twirlT_eq, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, e0, e1, smul_zero, add_zero,
    Matrix.trace_smul, htr, smul_eq_mul, mul_one, trace_ketBra_mul]

end Qubit

end MagicTwirl
