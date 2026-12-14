/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.Distance
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Erasure errors and reduced states

An erasure of a site replaces its state by a flag state `⊥` orthogonal to all its basis
states: the basis type `X i` of the site becomes `Option (X i)`, with `none` as the flag. An
erasure error on a set `S` of sites is therefore a rectangular operator, from the register `X`
to the register `fun i ↦ Option (X i)`. Since the flags show which sites were erased, a code
corrects erasures on up to `t` sites exactly when, for each set `S` of at most `t` sites, it
corrects all operators supported on `S`; and this holds exactly when the distance is at least
`t + 1`. A code corrects all operators supported on `S` exactly when the reduced state on `S`
is the same for all codewords.

Source: Gottesman, Definition 1.6 (p. 17), Definition 1.10 (p. 18), Section 2.4.2 (p. 33,
erasures as maps from qubits to qutrits), Theorem 2.10 (p. 39), Proposition 2.12 (p. 40).

## Main definitions

* `Matrix.erasureOp S x`: the erasure error on the sites of `S` that sends the configuration
  `x` on `S` to the flags and annihilates the other configurations on `S`.
* `erasureErrors X t`: the erasure errors on sets of at most `t` sites.

## Main statements

* `Matrix.conjTranspose_erasureOp_mul_erasureOp`: `Eᴴ F` for two erasure errors is a matrix
  unit on the erased sites when the sets of erased sites agree, and `0` otherwise.
* `QCode.corrects_erasureOp_iff`: correcting the erasures on `S` is the same as detecting all
  operators supported on `S`.
* `QCode.distGE_succ_iff_corrects_erasureErrors`: Theorem 2.10: distance at least `t + 1`
  exactly when the code corrects `t` erasure errors, with one recovery for all sets.
* `QCode.detects_supportedOperators_iff_regionMatrix`: Proposition 2.12.
-/

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*}

namespace Matrix

/-- The erasure error on the set `S` of sites labelled by the configuration `x`: on a site of
`S` it is `|⊥⟩⟨x i|`, where `⊥ = none` is the flag state, and on a site outside `S` it is the
inclusion of the basis states of the site (Gottesman, Definitions 1.6 and 1.10, pp. 17-18).
Only the values of `x` on `S` matter.

**Book ambiguity:** Definition 1.6 describes a qubit erasure error as an error "which maps all
qubit states to a third state". No single linear operator does that; the erasure of a site is
the operation with the Kraus operators `|⊥⟩⟨a|`, one for each basis state `a`, and these are
the factors used here. -/
def erasureOp [∀ i, DecidableEq (X i)] (S : Finset ι) (x : ∀ i, X i) :
    Matrix (∀ i, Option (X i)) (∀ i, X i) ℂ :=
  piKronecker fun i ↦
    if i ∈ S then Matrix.single none (x i) (1 : ℂ)
    else Matrix.of fun (a : Option (X i)) (b : X i) ↦ if a = some b then 1 else 0

section ConjTransposeMul

variable [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]

omit [Fintype ι] in
/-- The product of the adjoints of two single-site factors of erasure errors: the matrix unit
`|a⟩⟨b|` when the site is erased by both, the identity when it is erased by neither, and zero
otherwise, because the flag is orthogonal to the basis states. -/
theorem conjTranspose_erasureFactor_mul_erasureFactor (S T : Finset ι) (x y : ∀ i, X i)
    (i : ι) :
    (if i ∈ S then Matrix.single none (x i) (1 : ℂ)
      else Matrix.of fun (a : Option (X i)) (b : X i) ↦ if a = some b then 1 else 0)ᴴ *
      (if i ∈ T then Matrix.single none (y i) (1 : ℂ)
        else Matrix.of fun (a : Option (X i)) (b : X i) ↦ if a = some b then 1 else 0) =
      if i ∈ S then (if i ∈ T then Matrix.single (x i) (y i) 1 else 0)
      else (if i ∈ T then 0 else 1) := by
  split_ifs <;> ext a b <;>
    simp [Matrix.mul_apply, single_apply, Matrix.one_apply, conjTranspose_apply, eq_comm, ite_and]
  split_ifs <;> rfl

/-- The product `Eᴴ F` of two erasure errors (Gottesman, proof of Theorem 2.10, p. 39): when the
sets of erased sites agree it is the matrix unit `|x_S⟩⟨y_S|` on the erased sites placed on the
register, and otherwise it vanishes, because a flag is orthogonal to every basis state. -/
theorem conjTranspose_erasureOp_mul_erasureOp (S T : Finset ι) (x y : ∀ i, X i) :
    (erasureOp S x)ᴴ * erasureOp T y =
      if S = T then ManyBody.place S (Matrix.single (fun i ↦ x i) (fun i ↦ y i) 1) else 0 := by
  rw [erasureOp, erasureOp, conjTranspose_piKronecker, piKronecker_mul]
  simp only [conjTranspose_erasureFactor_mul_erasureFactor]
  split_ifs with hST
  · subst hST
    ext σ τ
    simp only [piKronecker_apply, ManyBody.place_apply, single_apply]
    by_cases h : ∀ i, (i ∈ S → x i = σ i ∧ y i = τ i) ∧ (i ∉ S → σ i = τ i)
    · rw [ite_eq_left fun v hv ↦ (h v).2 hv, ite_eq_left ⟨funext fun v ↦ ((h v).1 v.property).1,
        funext fun v ↦ ((h v).1 v.property).2⟩]
      refine Finset.prod_eq_one fun i _ ↦ ?_
      by_cases hi : i ∈ S
      · simp [hi, (h i).1 hi]
      · simp [hi, (h i).2 hi, Matrix.one_apply]
    · obtain ⟨i, hi⟩ := not_forall.mp h
      rw [Finset.prod_eq_zero (Finset.mem_univ i)]
      · symm
        split_ifs with h1 h2
        · exact absurd ⟨fun hiS ↦ ⟨congrFun h2.1 ⟨i, hiS⟩, congrFun h2.2 ⟨i, hiS⟩⟩,
            h1 i⟩ hi
        · rfl
        · rfl
      · by_cases hiS : i ∈ S
        · simp only [hiS, ite_true, single_apply, ite_eq_right_iff, one_ne_zero, imp_false]
          exact fun hxy ↦ hi ⟨fun _ ↦ hxy, fun h ↦ (h hiS).elim⟩
        · simp only [hiS, ite_false, Matrix.one_apply, ite_eq_right_iff, one_ne_zero, imp_false]
          exact fun hστ ↦ hi ⟨fun h ↦ (hiS h).elim, fun _ ↦ hστ⟩
  · obtain ⟨i, hi⟩ : ∃ i, ¬(i ∈ S ↔ i ∈ T) := by
      by_contra! h
      exact hST (Finset.ext h)
    ext σ τ
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> simp_all

/-- A matrix unit on the sites of `S`, placed on the register, is the product `Eᴴ F` of two
erasure errors on `S`: those labelled by `a` and `b` extended off `S` by a configuration
`σ₀`. -/
theorem place_single_eq_conjTranspose_erasureOp_mul (S : Finset ι)
    (a b : ∀ i : {i // i ∈ S}, X i) (σ₀ : ∀ i, X i) :
    ManyBody.place S (Matrix.single a b 1) =
      (erasureOp S ((ManyBody.cutEquiv X S).symm (a, (ManyBody.cutEquiv X S σ₀).2)))ᴴ *
        erasureOp S ((ManyBody.cutEquiv X S).symm (b, (ManyBody.cutEquiv X S σ₀).2)) := by
  rw [conjTranspose_erasureOp_mul_erasureOp, ite_eq_left rfl]
  congr 2 <;> funext v <;> exact (ManyBody.cutEquiv_symm_apply_mem _ _ v.property).symm

end ConjTransposeMul

section Span

variable [∀ i, DecidableEq (X i)]

/-- A subspace of operators that contains every matrix unit on the sites of `S`, placed on
the register, contains every operator supported on `S`. -/
theorem IsSupportedOn.mem_of_place_single_mem [∀ i, Finite (X i)] {S : Finset ι}
    {D : Submodule ℂ (Matrix (∀ i, X i) (∀ i, X i) ℂ)}
    (hD : ∀ a b : ∀ i : {i // i ∈ S}, X i, ManyBody.place S (Matrix.single a b 1) ∈ D)
    {A : Matrix (∀ i, X i) (∀ i, X i) ℂ} (hA : ManyBody.IsSupportedOn A S) : A ∈ D := by
  have := fun i ↦ Fintype.ofFinite (X i)
  obtain ⟨K, rfl⟩ := ManyBody.mem_supportedOperators_iff_exists_eq_place.mp hA
  let L : Matrix (∀ i : {i // i ∈ S}, X i) (∀ i : {i // i ∈ S}, X i) ℂ →ₗ[ℂ]
      Matrix (∀ i, X i) (∀ i, X i) ℂ :=
    { toFun := ManyBody.place S, map_add' := fun _ _ ↦ ManyBody.place_add _ _,
      map_smul' := fun _ _ ↦ ManyBody.place_smul _ _ }
  change L K ∈ D
  rw [matrix_eq_sum_single K, map_sum]
  refine Submodule.sum_mem _ fun a _ ↦ ?_
  rw [map_sum]
  refine Submodule.sum_mem _ fun b _ ↦ ?_
  rw [show single a b (K a b) = K a b • single a b 1 by rw [smul_single, smul_eq_mul, mul_one],
    map_smul]
  exact D.smul_mem _ (hD a b)

end Span

end Matrix

/-- The erasure errors on sets of at most `t` sites of the register `X`
(Gottesman, Definition 1.10, p. 18). Each has a definite set of erased sites. -/
def erasureErrors (X : ι → Type*) [∀ i, DecidableEq (X i)] (t : ℕ) :
    Set (Matrix (∀ i, Option (X i)) (∀ i, X i) ℂ) :=
  {E | ∃ S : Finset ι, S.card ≤ t ∧ ∃ x : ∀ i, X i, E = erasureOp S x}

namespace QCode

variable [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]

/-- A code corrects the erasure errors on a fixed set `S` of sites exactly when it detects
every operator supported on `S` (Gottesman, proof of Proposition 2.12, p. 41: once `S` is
fixed, correcting erasures on `S` is correcting arbitrary operators supported on `S`). -/
theorem corrects_erasureOp_iff {Q : QCode (∀ i, X i)} {S : Finset ι} :
    Corrects Q (Set.range (erasureOp (X := X) S)) ↔
      Detects Q (ManyBody.supportedOperators X S) := by
  constructor
  · intro h A hA
    cases isEmpty_or_nonempty (∀ i, X i) with
    | inl hE => exact ⟨0, fun ψ _ φ _ ↦ by simp [dotProduct, Finset.univ_eq_empty]⟩
    | inr hne =>
      obtain ⟨σ₀⟩ := hne
      refine IsSupportedOn.mem_of_place_single_mem (fun a b ↦ ?_) hA
      rw [place_single_eq_conjTranspose_erasureOp_mul S a b σ₀]
      exact h _ ⟨_, rfl⟩ _ ⟨_, rfl⟩
  · rintro h _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    rw [conjTranspose_erasureOp_mul_erasureOp, ite_eq_left rfl]
    exact h (ManyBody.place_mem_supportedOperators _)

/-- **Correction of erasure errors** (Gottesman, Theorem 2.10, p. 39): a code has distance at
least `t + 1` exactly when it corrects the erasure errors on all sets of at most `t` sites. In
particular a code of distance `d` corrects `d - 1` erasure errors. One recovery serves all
sets of erased sites, because the flags record which sites were erased. -/
theorem distGE_succ_iff_corrects_erasureErrors {Q : QCode (∀ i, X i)} {t : ℕ} :
    DistGE Q (t + 1) ↔ Corrects Q (erasureErrors X t) := by
  constructor
  · rintro h E ⟨S, hS, x, rfl⟩ F ⟨T, hT, y, rfl⟩
    rw [conjTranspose_erasureOp_mul_erasureOp]
    split_ifs
    · exact h S (Nat.lt_succ_of_le hS) (ManyBody.place_mem_supportedOperators _)
    · exact zero_mem _
  · refine fun h S hS ↦ corrects_erasureOp_iff.mp (h.mono ?_)
    rintro _ ⟨x, rfl⟩
    exact ⟨S, Nat.lt_succ_iff.mp hS, x, rfl⟩

omit [∀ i, DecidableEq (X i)] in
/-- The expectation value `⟨ψ, A ψ⟩` is the trace of `A |ψ⟩⟨ψ|`. -/
theorem star_dotProduct_mulVec_eq_trace (A : Matrix (∀ i, X i) (∀ i, X i) ℂ)
    (ψ : (∀ i, X i) → ℂ) : star ψ ⬝ᵥ (A *ᵥ ψ) = (A * vecMulVec ψ (star ψ)).trace := by
  rw [mul_vecMulVec, trace_vecMulVec, dotProduct_comm]

/-- **Erasures and reduced states** (Gottesman, Proposition 2.12, p. 40): a code corrects the
erasures on the set `S`, that is, it detects every operator supported on `S`, exactly when the
reduced state on `S` is the same for all normalized codewords. Without normalization: the
partial trace of `|ψ⟩⟨ψ|` over the sites outside `S` is `⟨ψ, ψ⟩` times a fixed operator. -/
theorem detects_supportedOperators_iff_regionMatrix {Q : QCode (∀ i, X i)} {S : Finset ι} :
    Detects Q (ManyBody.supportedOperators X S) ↔
      ∃ ρ₀ : Matrix (∀ i : {i // i ∈ S}, X i) (∀ i : {i // i ∈ S}, X i) ℂ, ∀ ψ ∈ Q,
        ManyBody.regionMatrix (vecMulVec ψ (star ψ)) S = (star ψ ⬝ᵥ ψ) • ρ₀ := by
  constructor
  · intro h
    choose c hc using fun a b : ∀ i : {i // i ∈ S}, X i ↦
      mem_detectable_iff_diag.mp (h (ManyBody.place_mem_supportedOperators (Matrix.single b a 1)))
    refine ⟨Matrix.of c, fun ψ hψ ↦ ?_⟩
    ext a b
    rw [Matrix.smul_apply, of_apply, smul_eq_mul, mul_comm, ← hc a b ψ hψ,
      star_dotProduct_mulVec_eq_trace, ManyBody.trace_place_mul, trace_single_mul, one_smul]
  · rintro ⟨ρ₀, hρ⟩ A hA
    obtain ⟨K, rfl⟩ := ManyBody.mem_supportedOperators_iff_exists_eq_place.mp hA
    refine mem_detectable_iff_diag.mpr ⟨(K * ρ₀).trace, fun ψ hψ ↦ ?_⟩
    rw [star_dotProduct_mulVec_eq_trace, ManyBody.trace_place_mul, hρ ψ hψ, Matrix.mul_smul,
      trace_smul, smul_eq_mul, mul_comm]

end QCode
