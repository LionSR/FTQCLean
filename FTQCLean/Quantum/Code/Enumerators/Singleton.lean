/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Matrix.FlatteningRank
import FTQCLean.Quantum.Code.Erasure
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
* `QCode.singleton_bound`: Theorem 7.3, proved with ranks of flattenings of an isometry onto
  the code (`Matrix.card_le_card_of_partialTrace_eq_ite`) in place of entropies.
* `QCode.singleton_bound_pow`: the same for `K = q^k`: `k + 2 δ ≤ n`.

A second proof for qubit codes, from the weight enumerators (Gottesman L6256–6260), is
`QCode.singleton_bound_of_macWilliams` in
`FTQCLean/Quantum/Code/Enumerators/SingletonEnumerator.lean`.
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
  simp only [trace, diag_apply, Matrix.mul_apply, reducedOn_apply, vecMulVec_apply, Pi.star_apply,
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

/-- **Complementary sets of sites cannot both be erased** (no-cloning; Gottesman, Section 9.3,
the discussion after Definition 9.5: if the environment knows about the state of a system, the
information cannot be quantum): if a code detects every operator supported on `S` and every
operator supported on its complement, then it has dimension at most one. -/
theorem finrank_le_one_of_detects_compl {X : ι → Type*} [∀ i, Fintype (X i)]
    [∀ i, DecidableEq (X i)] {Q : QCode (∀ i, X i)} {S : Finset ι}
    (h₁ : Detects Q (supportedOperators X S)) (h₂ : Detects Q (supportedOperators X Sᶜ)) :
    Module.finrank ℂ Q ≤ 1 := by
  by_contra hK
  push Not at hK
  obtain ⟨ρS, hρS⟩ := exists_reducedOn_vecMulVec_eq h₁
  obtain ⟨ρT, hρT⟩ := exists_reducedOn_vecMulVec_eq h₂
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
  have := finrank_le_one_of_detects_compl (h S (by omega)) (h Sᶜ (by omega))
  omega

section Glue

variable {S T C : Finset ι}

/-- For disjoint sets of sites `S` and `T`, and `C` the set of the remaining sites, a
configuration of the sites outside `S` is a pair of configurations of `T` and of `C`. -/
def offEquiv (hST : Disjoint S T) (hC : ∀ i, i ∈ C ↔ i ∉ S ∧ i ∉ T) :
    ({i // i ∈ T} → α) × ({i // i ∈ C} → α) ≃ ({i // i ∉ S} → α) where
  toFun p i := if h : (i : ι) ∈ T then p.1 ⟨i, h⟩ else p.2 ⟨i, (hC i).2 ⟨i.property, h⟩⟩
  invFun w := (fun j ↦ w ⟨j, Finset.disjoint_right.mp hST j.property⟩,
    fun k ↦ w ⟨k, ((hC k).1 k.property).1⟩)
  left_inv p := by
    ext j
    · simp [j.property]
    · simp [((hC j).1 j.property).2]
  right_inv w := by
    funext i
    by_cases h : (i : ι) ∈ T <;> simp [h]

omit [Fintype ι] [Fintype α] [DecidableEq α] in
/-- The entries of the configuration of all sites glued from configurations `x` of `S`, `y`
of `T` and `z` of the remaining sites `C`. -/
theorem cut_symm_offEquiv_apply (hST : Disjoint S T) (hC : ∀ i, i ∈ C ↔ i ∉ S ∧ i ∉ T)
    (x : {i // i ∈ S} → α) (y : {i // i ∈ T} → α) (z : {i // i ∈ C} → α) (i : ι) :
    (Register.cut (fun _ ↦ α) S).symm (x, offEquiv hST hC (y, z)) i =
      if h : i ∈ S then x ⟨i, h⟩ else if h' : i ∈ T then y ⟨i, h'⟩
        else z ⟨i, (hC i).2 ⟨h, h'⟩⟩ := by
  by_cases h : i ∈ S
  · simp [h, Register.cut_symm_apply_of_mem]
  · simp [h, Register.cut_symm_apply_of_notMem, offEquiv]

omit [Fintype ι] [Fintype α] [DecidableEq α] in
/-- Gluing is symmetric in the two disjoint sets `S` and `T`. -/
theorem cut_symm_offEquiv_comm (hST : Disjoint S T) (hC : ∀ i, i ∈ C ↔ i ∉ S ∧ i ∉ T)
    (x : {i // i ∈ S} → α) (y : {i // i ∈ T} → α) (z : {i // i ∈ C} → α) :
    (Register.cut (fun _ ↦ α) S).symm (x, offEquiv hST hC (y, z)) =
      (Register.cut (fun _ ↦ α) T).symm
        (y, offEquiv hST.symm (fun i ↦ (hC i).trans and_comm) (x, z)) := by
  funext i
  rw [cut_symm_offEquiv_apply, cut_symm_offEquiv_apply]
  by_cases hS : i ∈ S <;> by_cases hT : i ∈ T
  · exact absurd hT (Finset.disjoint_left.mp hST hS)
  all_goals simp [hS, hT]

omit [Fintype ι] [Fintype α] [DecidableEq α] in
/-- Every configuration is glued from its restrictions to `S`, `T` and `C`. -/
theorem cut_symm_offEquiv_restrict (hST : Disjoint S T) (hC : ∀ i, i ∈ C ↔ i ∉ S ∧ i ∉ T)
    (σ : ι → α) :
    (Register.cut (fun _ ↦ α) S).symm
      (fun i ↦ σ i, offEquiv hST hC (fun i ↦ σ i, fun i ↦ σ i)) = σ := by
  funext i
  rw [cut_symm_offEquiv_apply]
  split_ifs <;> rfl

end Glue

/-- If a code detects every operator supported on `S` and `V` is an isometry onto the code,
then the partial trace over the sites outside `S` of `|V e_r⟩⟨V e_{r'}|` is `δ_{r r'}` times a
fixed operator `Γ`. -/
theorem exists_sum_cut_eq_ite {Q : QCode (ι → α)} {S : Finset ι}
    (hS : Detects Q (supportedOperators (fun _ : ι ↦ α) S)) {k : Type*} [Fintype k]
    [DecidableEq k] {V : Matrix (ι → α) k ℂ} (hV : Vᴴ * V = 1)
    (hQV : LinearMap.range V.mulVecLin = Q) :
    ∃ Γ : Matrix ({i // i ∈ S} → α) ({i // i ∈ S} → α) ℂ, ∀ r r' x x',
      ∑ w, V ((Register.cut (fun _ ↦ α) S).symm (x, w)) r *
        star (V ((Register.cut (fun _ ↦ α) S).symm (x', w)) r') =
          if r = r' then Γ x x' else 0 := by
  obtain ⟨Γ, hΓ⟩ := exists_reducedOn_vecMulVec_eq hS
  have hmem : ∀ v, V *ᵥ v ∈ Q := fun v ↦ hQV.le (LinearMap.mem_range_self V.mulVecLin v)
  refine ⟨Γ, fun r r' x x' ↦ ?_⟩
  have h := congrFun (congrFun (hΓ _ (hmem (Pi.single r' 1)) _ (hmem (Pi.single r 1))) x) x'
  rw [star_mulVec_dotProduct_mulVec_of_isometry hV, reducedOn_apply] at h
  simp only [vecMulVec_apply, mulVec_single_one, col_apply, Pi.star_apply] at h
  rw [h]
  by_cases hr : r = r'
  · subst hr
    simp [dotProduct, Pi.single_apply]
  · simp [hr, dotProduct, Pi.single_apply]

/-- **Quantum Singleton bound** (Gottesman, Theorem 7.3, p. 112): a code on `n` sites of local
dimension `q`, of dimension `K ≥ 2` and distance at least `δ + 1`, satisfies
`K * q^(2 δ) ≤ q^n`; for `K = q^k` and `d = δ + 1` this is `n - k ≥ 2 (d - 1)`.

**Book erratum:** the theorem is stated without a condition on the dimension. It is false for
codes of dimension one (`k = 0`): a product state is a code of dimension one in which every
operator is detectable. The hypothesis `2 ≤ K` is necessary. -/
theorem singleton_bound {Q : QCode (ι → α)} {δ : ℕ} (hK : 2 ≤ Module.finrank ℂ Q)
    (h : DistGE Q (δ + 1)) :
    Module.finrank ℂ Q * Fintype.card α ^ (2 * δ) ≤ Fintype.card α ^ Fintype.card ι := by
  have hn := two_mul_add_one_le_card_of_distGE hK h
  obtain ⟨A, -, hA⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset ι)) (n := δ)
    (by rw [Finset.card_univ]; omega)
  obtain ⟨B, hBA, hB⟩ := Finset.exists_subset_card_eq (s := Aᶜ) (n := δ)
    (by rw [Finset.card_compl]; omega)
  have hAB : Disjoint A B := Finset.disjoint_of_subset_right hBA disjoint_compl_right
  set C := (A ∪ B)ᶜ with hCdef
  have hC : ∀ i, i ∈ C ↔ i ∉ A ∧ i ∉ B := fun i ↦ by simp [hCdef]
  have hCcard : C.card + 2 * δ = Fintype.card ι := by
    rw [hCdef, Finset.card_compl, Finset.card_union_of_disjoint hAB]
    omega
  obtain ⟨V, hV, hQV⟩ := Submodule.exists_isometry_range_eq Q
  obtain ⟨ΓA, hΓA⟩ := exists_sum_cut_eq_ite (h A (by omega)) hV hQV
  obtain ⟨ΓB, hΓB⟩ := exists_sum_cut_eq_ite (h B (by omega)) hV hQV
  let M : Matrix (({i // i ∈ A} → α) × ({i // i ∈ B} → α) × ({i // i ∈ C} → α))
      (Fin (Module.finrank ℂ Q)) ℂ :=
    of fun p r ↦ V ((Register.cut (fun _ ↦ α) A).symm (p.1, offEquiv hAB hC (p.2.1, p.2.2))) r
  have hM : M ≠ 0 := by
    intro h0
    have hV0 : V = 0 := by
      ext σ r
      have := congrFun (congrFun h0 (fun i ↦ σ i, fun i ↦ σ i, fun i ↦ σ i)) r
      simp only [M, of_apply, Matrix.zero_apply, cut_symm_offEquiv_restrict] at this
      rw [Matrix.zero_apply, this]
    have h1 := congrFun (congrFun hV ⟨0, by omega⟩) ⟨0, by omega⟩
    simp [hV0] at h1
  have hcard := Matrix.card_le_card_of_partialTrace_eq_ite M hM ΓA ΓB
    (fun r r' x x' ↦ by
      rw [← hΓA r r' x x', ← (offEquiv hAB hC).sum_comp, Fintype.sum_prod_type]
      rfl)
    (fun r r' y y' ↦ by
      rw [← hΓB r r' y y', ← (offEquiv hAB.symm (fun i ↦ (hC i).trans and_comm)).sum_comp,
        Fintype.sum_prod_type]
      simp only [M, of_apply, cut_symm_offEquiv_comm hAB hC])
  rw [Fintype.card_fin, Fintype.card_fun, Fintype.card_coe] at hcard
  calc Module.finrank ℂ Q * Fintype.card α ^ (2 * δ)
      ≤ Fintype.card α ^ C.card * Fintype.card α ^ (2 * δ) := Nat.mul_le_mul_right _ hcard
    _ = Fintype.card α ^ Fintype.card ι := by rw [← pow_add, hCcard]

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
