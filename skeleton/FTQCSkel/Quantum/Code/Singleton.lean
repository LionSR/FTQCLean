/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.Quantum.Code.Erasure
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# The quantum Singleton bound

A code of dimension at least two and distance `d` on `n` sites has `n > 2 (d - 1)`: otherwise
the sites split into two sets, each of which could be erased and restored from the other, and
the encoded state would be cloned. The quantum Singleton bound sharpens this to
`K q^(2 (d - 1)) ≤ q^n` for sites of dimension `q`.

Source: Gottesman, Section 7.2, Theorem 7.3 and Lemma 7.4 (p. 112).

## Main statements

* `QCode.two_mul_add_one_le_card_of_distGE`: Lemma 7.4, for any register and any dimension at
  least two of the code.
* `QCode.singleton_bound`: Theorem 7.3.
* `QCode.singleton_bound_pow`: the same for `K = q^k`: `k + 2 δ ≤ n`.
-/

open Matrix

namespace QCode

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : Type*} [Fintype α] [DecidableEq α]

section NoCloning

variable {X : ι → Type*} [∀ i, Fintype (X i)]

/-- The sesquilinear form `⟨ψ, A φ⟩` is the trace of `A |φ⟩⟨ψ|`. -/
theorem star_dotProduct_mulVec_eq_trace_vecMulVec (A : Matrix (∀ i, X i) (∀ i, X i) ℂ)
    (ψ φ : (∀ i, X i) → ℂ) : star ψ ⬝ᵥ (A *ᵥ φ) = (A * vecMulVec φ (star ψ)).trace := by
  rw [mul_vecMulVec, trace_vecMulVec, dotProduct_comm]

/-- If a code detects every operator supported on `S`, then for all codewords `ψ`, `φ` the
partial trace of `|φ⟩⟨ψ|` over the sites outside `S` is `⟨ψ, φ⟩` times a fixed operator. In
particular it vanishes for orthogonal codewords. -/
theorem exists_reducedOn_vecMulVec_eq [∀ i, DecidableEq (X i)] {Q : QCode (∀ i, X i)}
    {S : Finset ι} (h : Detects Q (supportedOperators X S)) :
    ∃ ρ₀ : Matrix (∀ i : {i // i ∈ S}, X i) (∀ i : {i // i ∈ S}, X i) ℂ, ∀ ψ ∈ Q, ∀ φ ∈ Q,
      reducedOn S (vecMulVec φ (star ψ)) = (star ψ ⬝ᵥ φ) • ρ₀ := by
  choose c hc using fun a b : ∀ i : {i // i ∈ S}, X i ↦
    h (isSupportedOn_placeOn S (Matrix.single b a 1))
  refine ⟨Matrix.of c, fun ψ hψ φ hφ ↦ ?_⟩
  ext a b
  rw [Matrix.smul_apply, of_apply, smul_eq_mul, mul_comm, ← hc a b ψ hψ φ hφ,
    star_dotProduct_mulVec_eq_trace_vecMulVec, trace_placeOn_mul, trace_single_mul, one_smul]

omit [Fintype ι] [∀ i, Fintype (X i)] in
/-- The configuration equal to `(a, y)` on `S` and to `(b, z)` off `S` is `(a, z)`. -/
theorem piecewise_cut_symm (S : Finset ι) (a b : ∀ i : {i // i ∈ S}, X i)
    (y z : ∀ i : {i // i ∉ S}, X i) :
    S.piecewise ((Register.cut X S).symm (a, y)) ((Register.cut X S).symm (b, z)) =
      (Register.cut X S).symm (a, z) := by
  funext i
  by_cases hi : i ∈ S
  · simp [Finset.piecewise, hi, Register.cut_symm_apply_of_mem]
  · simp [Finset.piecewise, hi, Register.cut_symm_apply_of_notMem]

/-- A sum of products of four vectors, in which two of the configurations are exchanged on the
sites of `S`, is the trace of a product of two partial traces over the sites outside `S`. -/
theorem sum_piecewise_eq_trace (S : Finset ι) (φ₁ ψ₁ φ₂ ψ₂ : (∀ i, X i) → ℂ) :
    ∑ σ, ∑ τ, φ₁ σ * star (ψ₁ (S.piecewise τ σ)) * (φ₂ τ * star (ψ₂ (S.piecewise σ τ))) =
      (reducedOn S (vecMulVec φ₁ (star ψ₁)) * reducedOn S (vecMulVec φ₂ (star ψ₂))).trace := by
  simp only [trace, diag_apply, mul_apply, reducedOn_apply, vecMulVec_apply, Pi.star_apply,
    Finset.sum_mul_sum, Register.sum_cut S, piecewise_cut_symm]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm

open scoped ComplexOrder in
/-- The algebraic core of the no-cloning bound: if the partial trace of `|φ⟩⟨ψ|` over the
sites outside `S` vanishes and `φ`, `ψ` have the same reduced state on the complement of `S`,
then `φ = 0`. -/
theorem eq_zero_of_reducedOn_eq (S : Finset ι) {φ ψ : (∀ i, X i) → ℂ}
    (h₁ : reducedOn S (vecMulVec φ (star ψ)) = 0)
    (h₂ : reducedOn Sᶜ (vecMulVec φ (star φ)) = reducedOn Sᶜ (vecMulVec ψ (star ψ))) :
    φ = 0 := by
  set G := reducedOn Sᶜ (vecMulVec φ (star φ)) with hGdef
  have hG : Gᴴ = G := by rw [hGdef, reducedOn_conjTranspose, conjTranspose_vecMulVec, star_star]
  have key : (Gᴴ * G).trace = 0 := by
    conv_lhs => rw [hG]; arg 1; arg 2; rw [h₂]
    rw [hGdef, ← sum_piecewise_eq_trace]
    have h0 := sum_piecewise_eq_trace S φ ψ ψ φ
    rw [h₁, Matrix.zero_mul, trace_zero] at h0
    rw [← h0]
    refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [Finset.piecewise_compl, Finset.piecewise_compl]
    ring
  rw [trace_conjTranspose_mul_self_eq_zero_iff] at key
  have htr := congrArg Matrix.trace key
  rw [hGdef, trace_reducedOn, trace_vecMulVec, trace_zero] at htr
  rw [dotProduct_comm] at htr
  exact star_dotProduct_self_eq_zero.mp htr

end NoCloning

/-- A code of dimension at least two and distance at least `δ + 1` has more than `2 δ` sites
(Gottesman, Lemma 7.4, p. 112, which states `n - 1 ≥ 2 (d - 1)` for an `((n, q, d))_q` code).
The register may have any local dimensions.

**Book ambiguity:** the lemma is stated for codes of dimension `q`; the proof uses only that
the dimension is at least two, and for dimension one the statement is false. -/
theorem two_mul_add_one_le_card_of_distGE {X : ι → Type*} [∀ i, Fintype (X i)]
    [∀ i, DecidableEq (X i)] {Q : QCode (∀ i, X i)} {δ : ℕ}
    (hK : 2 ≤ Module.finrank ℂ Q) (h : DistGE Q (δ + 1)) : 2 * δ + 1 ≤ Fintype.card ι := by
  by_contra hlt
  obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset ι))
    (n := Fintype.card ι - δ) (by simp)
  have hSc : Sᶜ.card = Fintype.card ι - S.card := Finset.card_compl S
  obtain ⟨ρS, hρS⟩ := exists_reducedOn_vecMulVec_eq (h S (by omega))
  obtain ⟨ρT, hρT⟩ := exists_reducedOn_vecMulVec_eq (h Sᶜ (by omega))
  obtain ⟨V, hV, hQV⟩ := Submodule.exists_isometry_range_eq Q
  have hmem : ∀ x, V *ᵥ x ∈ Q := fun x ↦ hQV.le (LinearMap.mem_range_self V.mulVecLin x)
  let j₀ : Fin (Module.finrank ℂ Q) := ⟨0, by omega⟩
  let j₁ : Fin (Module.finrank ℂ Q) := ⟨1, by omega⟩
  have hj : j₀ ≠ j₁ := by simp [j₀, j₁, Fin.ext_iff]
  have hinner : ∀ j j' : Fin (Module.finrank ℂ Q),
      star (V *ᵥ Pi.single j 1) ⬝ᵥ (V *ᵥ Pi.single j' 1) = if j = j' then 1 else 0 := by
    intro j j'
    rw [star_mulVec_dotProduct_mulVec_of_isometry hV]
    by_cases hjj : j = j'
    · subst hjj
      simp [Pi.single_apply, dotProduct]
    · simp [hjj, Ne.symm hjj, Pi.single_apply, dotProduct]
  have h0 := eq_zero_of_reducedOn_eq S (φ := V *ᵥ Pi.single j₀ 1) (ψ := V *ᵥ Pi.single j₁ 1)
    (by rw [hρS _ (hmem _) _ (hmem _), hinner]; simp [hj.symm])
    (by rw [hρT _ (hmem _) _ (hmem _), hρT _ (hmem _) _ (hmem _), hinner, hinner]; simp)
  have h1 := hinner j₀ j₀
  rw [h0] at h1
  simp at h1

-- SKEL unit=quantum.singleton size=XL route=split the sites into `A`, `B` of `δ` sites
--   each and the rest `C` (possible by `two_mul_add_one_le_card_of_distGE`); purify the
--   maximally mixed state of the code with a reference `R`; correctability of the erasure of
--   `A` gives `S(RA) = S(R) + S(A)`, likewise for `B`; purity and subadditivity give
--   `S(R) ≤ S(C) ≤ log |C|`. Needs von Neumann entropy with subadditivity
/-- **Quantum Singleton bound** (Gottesman, Theorem 7.3, p. 112): a code on `n` sites of local
dimension `q`, of dimension `K ≥ 2` and distance at least `δ + 1`, satisfies
`K * q^(2 δ) ≤ q^n`; for `K = q^k` and `d = δ + 1` this is `n - k ≥ 2 (d - 1)`.

**Book erratum:** the theorem is stated without a condition on the dimension. It is false for
codes of dimension one (`k = 0`): a product state is a code of dimension one in which every
operator is detectable. The hypothesis `2 ≤ K` is necessary. -/
theorem singleton_bound {Q : QCode (ι → α)} {δ : ℕ} (hK : 2 ≤ Module.finrank ℂ Q)
    (h : DistGE Q (δ + 1)) :
    Module.finrank ℂ Q * Fintype.card α ^ (2 * δ) ≤ Fintype.card α ^ Fintype.card ι := by
  sorry

/-- The quantum Singleton bound in the form of the book (Gottesman, Theorem 7.3, p. 112): a
code on `n` sites of local dimension `q ≥ 2` that encodes `k ≥ 1` systems of dimension `q`
with distance at least `δ + 1` satisfies `k + 2 δ ≤ n`. -/
theorem singleton_bound_pow {Q : QCode (ι → α)} {k δ : ℕ} (hq : 2 ≤ Fintype.card α)
    (hk : 1 ≤ k) (hK : Module.finrank ℂ Q = Fintype.card α ^ k) (h : DistGE Q (δ + 1)) :
    k + 2 * δ ≤ Fintype.card ι := by
  have h2 : 2 ≤ Module.finrank ℂ Q := by
    rw [hK]
    calc 2 ≤ Fintype.card α := hq
      _ = Fintype.card α ^ 1 := (pow_one _).symm
      _ ≤ Fintype.card α ^ k := Nat.pow_le_pow_right (by omega) hk
  have h3 := singleton_bound h2 h
  rw [hK, ← pow_add] at h3
  exact (Nat.pow_le_pow_iff_right hq).mp h3

end QCode
