/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.HarrowNielsenComposition
import FTQCLean.Quantum.HarrowNielsenQuditSwap

/-!
# Random robustness of states and gates, Harrow–Nielsen Proposition 3, and ancilla separability

This file formalizes three foundational results from Vidal–Tarrach (Phys. Rev. A 59, 141 (1999),
`arXiv:quant-ph/9806094`, §III, eq. (27)) and Harrow–Nielsen (*Robustness of quantum gates in the
presence of noise*, Phys. Rev. A 68, 012308 (2003), `arXiv:quant-ph/0301108`, §II, Theorem 3, and
§V.A, Proposition 3):

1. **Exact random robustness of every pure bipartite state (Vidal–Tarrach eq. (27))**:
   for every normalized pure state `ψ` on `A × B` with Schmidt coefficients `s : κ → ℝ`,
   `HarrowNielsen.randomStateRob_pure_eq` proves
   `R_r(|ψ⟩⟨ψ|) = |A| |B| · max_{i ≠ j} (s_i s_j)` (the product of the two largest Schmidt
   coefficients, or `0` for product states), and `HarrowNielsen.randomStateRob_pure_le_half_card`
   proves the universal upper bound `R_r(|ψ⟩⟨ψ|) ≤ |A| |B| / 2`.

2. **Operational random robustness `R_r(E)` and Harrow–Nielsen §V.A, Proposition 3**:
   defining `opRandomRob E` as the least `t ≥ 0` making `E + t • depolChannel` separable,
   * `HarrowNielsen.opRandomRob_eq_randomStateRob_choiState`: for every trace-preserving `E`,
     `R_r(E) = R_r(ρ(E))` (no state-versus-operation gap for random robustness).
   * `HarrowNielsen.opGlobalRob_le_opRandomRob`, `HarrowNielsen.opSepRob_le_opRandomRob`:
     `R_g(E) ≤ R_s(E) ≤ R_r(E)`.
   * `HarrowNielsen.opRandomRob_unitary_le_half_card_sq`: for every bipartite unitary
     `U ∈ U(A × B)`, `R_r(U) ≤ |A|² |B|² / 2`.
   * `HarrowNielsen.opRandomRob_twoQubit_le_eight` and `HarrowNielsen.opRandomRob_cnot_eq_eight`
     (**Harrow–Nielsen Proposition 3, optimality of `CNOT`**): every two-qubit unitary
     `U ∈ U(4)` satisfies `R_r(U) ≤ 8 = R_r(CNOT)`, strictly exceeding `R_r(SWAP) = 4`
     (`HarrowNielsen.opRandomRob_swap2_eq_four`).
   * Exact qudit and controlled formulas: `R_r(SUM_d) = d³` (`opRandomRob_quditSUM_eq`),
     `R_r(SWAP_d) = d²` (`HarrowNielsen.opRandomRob_quditSwap_eq`),
     `R_r(e^{i θ SWAP_d}) = d³ |sin θ| √(cos² θ + sin² θ / d²)`
     (`HarrowNielsen.opRandomRob_quditFracSwap_eq`), and
     `R_r(C-V) = 2 |B|² √(1 - (‖tr V‖ / |B|)²)` (`HarrowNielsen.opRandomRob_cGate_eq`).
   * Exact global-depolarizing operation-separability iff threshold
     (`HarrowNielsen.isSepCPTP_depolMix_unitary_iff`,
     `HarrowNielsen.isSepCPTP_depolMix_twoQubit_of_ge_eight_ninths`):
     `(1 - p) • krausOp U + p • depolChannel` is separable CPTP iff
     `R_r(U) / (1 + R_r(U)) ≤ p` (hence unconditionally for `8/9 ≤ p ≤ 1` for every `U ∈ U(4)`).

3. **Harrow–Nielsen operation-separability theorem with arbitrary local ancillas (§II / Thm. 3)**:
   `HarrowNielsen.isSepCPTP_iff_forall_ancilla_preserves_sep` proves that a CPTP operation
   `E : OpMap A B` is separable (`IsSepCPTP E`) **if and only if** `I_{RA} ⊗ E_{AB} ⊗ I_{RB}`
   preserves `VidalTarrach.Sep (RA × A) (RB × B)` for all finite local ancillas `RA, RB`.
-/

open Matrix Finset VidalTarrach
open scoped Kronecker ComplexOrder

universe u v

namespace HarrowNielsen

/-! ### Part 1: Pure-state random robustness (Vidal–Tarrach eq. (27)) -/

section PartialTranspose

variable {A B : Type*}

/-- Partial transpose on the second tensor factor `B`:
`(M^{Γ_B})_{(a₁,b₁),(a₂,b₂)} = M_{(a₁,b₂),(a₂,b₁)}`. -/
def partialTransposeB (M : Matrix (A × B) (A × B) ℂ) : Matrix (A × B) (A × B) ℂ :=
  Matrix.of fun p q => M (p.1, q.2) (q.1, p.2)

/-- `partialTransposeB` as an `ℝ`-linear map. -/
def partialTransposeBL :
    Matrix (A × B) (A × B) ℂ →ₗ[ℝ] Matrix (A × B) (A × B) ℂ where
  toFun := partialTransposeB
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem partialTransposeB_kronecker (α : Matrix A A ℂ) (β : Matrix B B ℂ) :
    partialTransposeB (α ⊗ₖ β) = α ⊗ₖ βᵀ := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp [partialTransposeB, kroneckerMap_apply, Matrix.transpose_apply]

theorem partialTransposeB_one [DecidableEq A] [DecidableEq B] :
    partialTransposeB (1 : Matrix (A × B) (A × B) ℂ) = 1 := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp only [partialTransposeB, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases ha : a₁ = a₂ <;> by_cases hb : b₁ = b₂ <;> simp [ha, hb, eq_comm]

theorem partialTransposeB_add (M N : Matrix (A × B) (A × B) ℂ) :
    partialTransposeB (M + N) = partialTransposeB M + partialTransposeB N := rfl

theorem partialTransposeB_smul (c : ℂ) (M : Matrix (A × B) (A × B) ℂ) :
    partialTransposeB (c • M) = c • partialTransposeB M := rfl

theorem partialTransposeB_real_smul (r : ℝ) (M : Matrix (A × B) (A × B) ℂ) :
    partialTransposeB (r • M) = r • partialTransposeB M := rfl

private theorem real_smul_mat {I J : Type*} (a : ℝ) (M : Matrix I J ℂ) :
    a • M = (a : ℂ) • M := by
  ext i j; simp [Complex.real_smul]

private theorem posSemidef_sum {n ι : Type*} [Finite n] (s : Finset ι)
    (f : ι → Matrix n n ℂ) (hf : ∀ i ∈ s, (f i).PosSemidef) :
    (∑ i ∈ s, f i).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Matrix.PosSemidef.zero (n := n) (R := ℂ))
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem sum_kronecker_mat {ι X Y : Type*} (s : Finset ι)
    (f : ι → Matrix X X ℂ) (B : Matrix Y Y ℂ) :
    (∑ i ∈ s, f i) ⊗ₖ B = ∑ i ∈ s, (f i ⊗ₖ B) := by
  ext ⟨x₁, y₁⟩ ⟨x₂, y₂⟩
  simp [kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]

private theorem kronecker_sum_mat {ι X Y : Type*} (s : Finset ι)
    (A : Matrix X X ℂ) (f : ι → Matrix Y Y ℂ) :
    A ⊗ₖ (∑ i ∈ s, f i) = ∑ i ∈ s, (A ⊗ₖ f i) := by
  ext ⟨x₁, y₁⟩ ⟨x₂, y₂⟩
  simp [kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]

/-- The transpose of a complex positive semidefinite matrix is positive semidefinite. -/
private theorem posSemidef_transpose {n : Type*} [Finite n] {M : Matrix n n ℂ}
    (hM : M.PosSemidef) : Mᵀ.PosSemidef := by
  let _ : Fintype n := Fintype.ofFinite n
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · ext i j
    have hH := congrFun (congrFun hM.isHermitian.eq j) i
    simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply] using hH
  · intro x
    have hx := (Matrix.posSemidef_iff_dotProduct_mulVec.1 hM).2 (star x)
    have heq : star x ⬝ᵥ (Mᵀ *ᵥ x) = star (star x) ⬝ᵥ (M *ᵥ star x) := by
      simp only [dotProduct, mulVec, Matrix.transpose_apply, Pi.star_apply, star_star,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    rw [heq]
    exact hx

/-- Positive semidefiniteness of the Kronecker product of two positive semidefinite matrices. -/
private theorem posSemidef_kronecker [Finite A] [Finite B] {α : Matrix A A ℂ} {β : Matrix B B ℂ}
    (hα : α.PosSemidef) (hβ : β.PosSemidef) : (α ⊗ₖ β).PosSemidef := by
  let _ : Fintype A := Fintype.ofFinite A
  let _ : Fintype B := Fintype.ofFinite B
  classical
  have hα_exp : α = ∑ i : A, ((hα.isHermitian.eigenvalues i : ℝ) : ℂ) •
      pureMat (fun a => (hα.isHermitian.eigenvectorUnitary : Matrix A A ℂ) a i) := by
    have hspec := hα.isHermitian.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] at hspec
    ext a₁ a₂
    conv_lhs => rw [hspec]
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.sum_apply, Matrix.smul_apply,
      pureMat, vecMulVec_apply, Pi.star_apply, Matrix.conjTranspose_apply, smul_eq_mul,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Function.comp_def, RCLike.ofReal_eq_complex_ofReal]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hβ_exp : β = ∑ j : B, ((hβ.isHermitian.eigenvalues j : ℝ) : ℂ) •
      pureMat (fun b => (hβ.isHermitian.eigenvectorUnitary : Matrix B B ℂ) b j) := by
    have hspec := hβ.isHermitian.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] at hspec
    ext b₁ b₂
    conv_lhs => rw [hspec]
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.sum_apply, Matrix.smul_apply,
      pureMat, vecMulVec_apply, Pi.star_apply, Matrix.conjTranspose_apply, smul_eq_mul,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Function.comp_def, RCLike.ofReal_eq_complex_ofReal]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hα_exp, hβ_exp, sum_kronecker_mat]
  refine posSemidef_sum _ _ fun i _ => ?_
  rw [kronecker_sum_mat]
  refine posSemidef_sum _ _ fun j _ => ?_
  rw [Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul, ← pureMat_tvec]
  have hnn : 0 ≤ hα.isHermitian.eigenvalues i * hβ.isHermitian.eigenvalues j :=
    mul_nonneg (hα.eigenvalues_nonneg i) (hβ.eigenvalues_nonneg j)
  have hcast : ((hα.isHermitian.eigenvalues i : ℝ) : ℂ) *
      ((hβ.isHermitian.eigenvalues j : ℝ) : ℂ) =
      ((hα.isHermitian.eigenvalues i * hβ.isHermitian.eigenvalues j : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast, ← real_smul_mat]
  exact (pureMat_posSemidef _).smul hnn

end PartialTranspose

section StateRandomRob

variable {A B : Type*} [Fintype A] [Fintype B]

/-- The maximally mixed bipartite density matrix `I_{AB} / (|A| |B|)`. -/
noncomputable def maxMixed (A B : Type*) [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] :
    Matrix (A × B) (A × B) ℂ :=
  ((Fintype.card A * Fintype.card B : ℂ)⁻¹) • (1 : Matrix (A × B) (A × B) ℂ)

/-- **State random robustness `R_r(ρ)`** (Vidal–Tarrach 1999, §III; Harrow–Nielsen, §IV):
least `t ≥ 0` such that `(ρ + t · I / (|A||B|)) / (1 + t)` is separable. -/
noncomputable def randomStateRob [DecidableEq A] [DecidableEq B]
    (ρ : Matrix (A × B) (A × B) ℂ) : ℝ :=
  sInf {t : ℝ | 0 ≤ t ∧ mix ρ (maxMixed A B) t ∈ VidalTarrach.Sep A B}

/-- **PPT criterion for `VidalTarrach.Sep`**: every separable state has positive semidefinite
partial transpose. -/
theorem partialTransposeB_posSemidef_of_mem_sep {σ : Matrix (A × B) (A × B) ℂ}
    (hσ : σ ∈ VidalTarrach.Sep A B) : (partialTransposeB σ).PosSemidef := by
  have hconv : Convex ℝ {M : Matrix (A × B) (A × B) ℂ | (partialTransposeB M).PosSemidef} := by
    intro M₁ hM₁ M₂ hM₂ a b ha hb _
    change (partialTransposeB (a • M₁ + b • M₂)).PosSemidef
    rw [partialTransposeB_add, partialTransposeB_real_smul, partialTransposeB_real_smul]
    exact (hM₁.smul ha).add (hM₂.smul hb)
  have hsub : {ρ : Matrix (A × B) (A × B) ℂ | ∃ (α : Matrix A A ℂ) (β : Matrix B B ℂ),
      IsDensity α ∧ IsDensity β ∧ ρ = α ⊗ₖ β} ⊆
      {M | (partialTransposeB M).PosSemidef} := by
    rintro ρ ⟨α, β, hα, hβ, rfl⟩
    change (partialTransposeB (α ⊗ₖ β)).PosSemidef
    rw [partialTransposeB_kronecker]
    exact posSemidef_kronecker hα.1 (posSemidef_transpose hβ.1)
  exact convexHull_min hsub hconv hσ

/-- The maximally mixed state `I_{AB} / (|A||B|)` is separable. -/
theorem maxMixed_mem_sep [Nonempty A] [Nonempty B] [DecidableEq A] [DecidableEq B] :
    maxMixed A B ∈ VidalTarrach.Sep A B := by
  have hA : (0 : ℝ) < (Fintype.card A : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  have hB : (0 : ℝ) < (Fintype.card B : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  have hAne : (Fintype.card A : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hBne : (Fintype.card B : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  let α : Matrix A A ℂ := ((Fintype.card A : ℂ)⁻¹) • (1 : Matrix A A ℂ)
  let β : Matrix B B ℂ := ((Fintype.card B : ℂ)⁻¹) • (1 : Matrix B B ℂ)
  have hα : IsDensity α := by
    refine ⟨?_, ?_⟩
    · have : α = ((Fintype.card A : ℝ)⁻¹ : ℝ) • (1 : Matrix A A ℂ) := by
        ext i j; simp [α, Complex.real_smul]
      rw [this]
      exact Matrix.PosSemidef.one.smul (inv_nonneg.2 hA.le)
    · simp [α, Matrix.trace_smul, Matrix.trace_one]
  have hβ : IsDensity β := by
    refine ⟨?_, ?_⟩
    · have : β = ((Fintype.card B : ℝ)⁻¹ : ℝ) • (1 : Matrix B B ℂ) := by
        ext i j; simp [β, Complex.real_smul]
      rw [this]
      exact Matrix.PosSemidef.one.smul (inv_nonneg.2 hB.le)
    · simp [β, Matrix.trace_smul, Matrix.trace_one]
  have heq : maxMixed A B = α ⊗ₖ β := by
    simp only [maxMixed, α, β, Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul,
      Matrix.one_kronecker_one, mul_inv, mul_comm]
  rw [heq]
  exact subset_convexHull ℝ _ ⟨α, β, hα, hβ, rfl⟩

/-- `R(ρ) ≤ R_r(ρ)` whenever `R_r(ρ)` has a nonempty feasible set. -/
theorem stateRob_le_randomStateRob [Nonempty A] [Nonempty B] [DecidableEq A] [DecidableEq B]
    {ρ : Matrix (A × B) (A × B) ℂ}
    (hne : {t : ℝ | 0 ≤ t ∧ mix ρ (maxMixed A B) t ∈ VidalTarrach.Sep A B}.Nonempty) :
    stateRob ρ ≤ randomStateRob ρ :=
  csInf_le_csInf ⟨0, fun _ h => h.1⟩ hne fun _ ⟨ht, hmix⟩ =>
    ⟨ht, maxMixed A B, maxMixed_mem_sep, hmix⟩

/-! #### Separable cone helpers -/

/-- Unnormalized separable cone: nonnegative real multiples of `VidalTarrach.Sep A B`. -/
private def IsSepCone (M : Matrix (A × B) (A × B) ℂ) : Prop :=
  ∃ (c : ℝ) (σ : Matrix (A × B) (A × B) ℂ), 0 ≤ c ∧ σ ∈ VidalTarrach.Sep A B ∧ M = c • σ

private theorem isSepCone_zero [Nonempty A] [Nonempty B] :
    IsSepCone (0 : Matrix (A × B) (A × B) ℂ) := by
  classical
  exact ⟨0, maxMixed A B, le_rfl, maxMixed_mem_sep, by simp⟩

private theorem isSepCone_smul {c : ℝ} (hc : 0 ≤ c) {M : Matrix (A × B) (A × B) ℂ}
    (hM : IsSepCone M) : IsSepCone (c • M) := by
  rcases hM with ⟨d, σ, hd, hσ, rfl⟩
  exact ⟨c * d, σ, mul_nonneg hc hd, hσ, by rw [smul_smul]⟩

private theorem isSepCone_add {M N : Matrix (A × B) (A × B) ℂ}
    (hM : IsSepCone M) (hN : IsSepCone N) : IsSepCone (M + N) := by
  rcases hM with ⟨c₁, σ₁, hc₁, hσ₁, rfl⟩
  rcases hN with ⟨c₂, σ₂, hc₂, hσ₂, rfl⟩
  rcases eq_or_lt_of_le (add_nonneg hc₁ hc₂) with h0 | hpos
  · have h1 : c₁ = 0 := by linarith
    have h2 : c₂ = 0 := by linarith
    subst h1; subst h2
    exact ⟨0, σ₁, le_rfl, hσ₁, by simp⟩
  · refine ⟨c₁ + c₂, (c₁ / (c₁ + c₂)) • σ₁ + (c₂ / (c₁ + c₂)) • σ₂, hpos.le, ?_, ?_⟩
    · exact convex_convexHull ℝ _ hσ₁ hσ₂ (div_nonneg hc₁ hpos.le) (div_nonneg hc₂ hpos.le)
        (by rw [← add_div, div_self hpos.ne'])
    · rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hpos.ne', mul_div_cancel₀ _ hpos.ne']

private theorem isSepCone_sum [Nonempty A] [Nonempty B] {ι : Type*} (s : Finset ι)
    (f : ι → Matrix (A × B) (A × B) ℂ) (hf : ∀ i ∈ s, IsSepCone (f i)) :
    IsSepCone (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isSepCone_zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isSepCone_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem posSemidef_eq_zero_of_trace_eq_zero {n : Type*} [Fintype n]
    {M : Matrix n n ℂ} (hM : M.PosSemidef) (htr : M.trace = 0) : M = 0 := by
  classical
  have hspec := hM.isHermitian.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] at hspec
  have hsum : ∑ i : n, hM.isHermitian.eigenvalues i = 0 := by
    have htr' := hM.isHermitian.trace_eq_sum_eigenvalues
    rw [htr] at htr'
    have hre := congrArg Complex.re htr'
    simpa [RCLike.ofReal_eq_complex_ofReal] using hre.symm
  have hall : ∀ i : n, hM.isHermitian.eigenvalues i = 0 := fun i =>
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hM.eigenvalues_nonneg j)).1 hsum i
      (Finset.mem_univ i)
  rw [hspec]
  have hdiag :
      Matrix.diagonal (RCLike.ofReal ∘ hM.isHermitian.eigenvalues) = (0 : Matrix n n ℂ) := by
    ext i j; simp [Matrix.diagonal_apply, hall]
  rw [hdiag, Matrix.mul_zero, Matrix.zero_mul]

private theorem isSepCone_kronecker_posSemidef [Nonempty A] [Nonempty B]
    {X : Matrix A A ℂ} {Y : Matrix B B ℂ} (hX : X.PosSemidef) (hY : Y.PosSemidef) :
    IsSepCone (X ⊗ₖ Y) := by
  classical
  have hXtr_re : 0 ≤ X.trace.re := by
    have h := hX.isHermitian.trace_eq_sum_eigenvalues
    rw [h]; simp only [Complex.re_sum, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_re]
    exact Finset.sum_nonneg fun i _ => hX.eigenvalues_nonneg i
  have hYtr_re : 0 ≤ Y.trace.re := by
    have h := hY.isHermitian.trace_eq_sum_eigenvalues
    rw [h]; simp only [Complex.re_sum, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_re]
    exact Finset.sum_nonneg fun j _ => hY.eigenvalues_nonneg j
  have hXtr_real : X.trace = (X.trace.re : ℂ) := by
    rw [hX.isHermitian.trace_eq_sum_eigenvalues]; simp
  have hYtr_real : Y.trace = (Y.trace.re : ℂ) := by
    rw [hY.isHermitian.trace_eq_sum_eigenvalues]; simp
  rcases eq_or_lt_of_le hXtr_re with hX0 | hXpos
  · have hXz : X = 0 := posSemidef_eq_zero_of_trace_eq_zero hX (by rw [hXtr_real, ← hX0]; simp)
    rw [hXz, Matrix.zero_kronecker]; exact isSepCone_zero
  · rcases eq_or_lt_of_le hYtr_re with hY0 | hYpos
    · have hYz : Y = 0 := posSemidef_eq_zero_of_trace_eq_zero hY (by rw [hYtr_real, ← hY0]; simp)
      rw [hYz, Matrix.kronecker_zero]; exact isSepCone_zero
    · let α : Matrix A A ℂ := (X.trace.re⁻¹ : ℝ) • X
      let β : Matrix B B ℂ := (Y.trace.re⁻¹ : ℝ) • Y
      have hα : IsDensity α := by
        refine ⟨hX.smul (inv_nonneg.2 hXpos.le), ?_⟩
        have h1 : α.trace = ((X.trace.re⁻¹ : ℝ) : ℂ) * X.trace := by
          dsimp [α]; rw [real_smul_mat, Matrix.trace_smul, smul_eq_mul]
        rw [h1, hXtr_real]
        exact_mod_cast inv_mul_cancel₀ hXpos.ne'
      have hβ : IsDensity β := by
        refine ⟨hY.smul (inv_nonneg.2 hYpos.le), ?_⟩
        have h1 : β.trace = ((Y.trace.re⁻¹ : ℝ) : ℂ) * Y.trace := by
          dsimp [β]; rw [real_smul_mat, Matrix.trace_smul, smul_eq_mul]
        rw [h1, hYtr_real]
        exact_mod_cast inv_mul_cancel₀ hYpos.ne'
      refine ⟨X.trace.re * Y.trace.re, α ⊗ₖ β, mul_nonneg hXpos.le hYpos.le,
        subset_convexHull ℝ _ ⟨α, β, hα, hβ, rfl⟩, ?_⟩
      ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
      simp only [α, β, Complex.real_smul, Matrix.smul_apply, kroneckerMap_apply]
      have h1 : ((X.trace.re * Y.trace.re : ℝ) : ℂ) *
          (((X.trace.re⁻¹ : ℝ) : ℂ) * ((Y.trace.re⁻¹ : ℝ) : ℂ)) = 1 := by
        have : X.trace.re * Y.trace.re * (X.trace.re⁻¹ * Y.trace.re⁻¹) = 1 := by field_simp
        exact_mod_cast this
      linear_combination -(X a₁ a₂ * Y b₁ b₂) * h1

private theorem mem_sep_of_isSepCone_trace_one {M : Matrix (A × B) (A × B) ℂ}
    (hM : IsSepCone M) (htr : M.trace = 1) : M ∈ VidalTarrach.Sep A B := by
  rcases hM with ⟨c, σ, _, hσ, rfl⟩
  have hσtr : σ.trace = 1 := (isDensity_of_mem_sep hσ).2
  have hc1 : (c : ℂ) = 1 := by
    have h := htr
    rw [real_smul_mat, Matrix.trace_smul, hσtr, smul_eq_mul, mul_one] at h
    exact h
  have hcr : c = 1 := Complex.ofReal_injective hc1
  subst hcr
  simpa using hσ

/-! #### Maximum off-diagonal Schmidt product `max_{i ≠ j} s_i s_j` -/

/-- The maximum product `s_i * s_j` over distinct indices `i ≠ j` (or `0` when `|κ| ≤ 1`). -/
def maxOffDiagProd {κ : Type*} [Fintype κ] [DecidableEq κ] (s : κ → ℝ) : ℝ :=
  if h : ∃ p : κ × κ, p.1 ≠ p.2 then
    ((Finset.univ ×ˢ Finset.univ).filter fun p : κ × κ => p.1 ≠ p.2).sup'
      (by
        rcases h with ⟨p, hp⟩
        exact ⟨p, Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
          hp⟩⟩)
      (fun p => s p.1 * s p.2)
  else 0

theorem maxOffDiagProd_nonneg {κ : Type*} [Fintype κ] [DecidableEq κ] {s : κ → ℝ}
    (hs : ∀ k, 0 ≤ s k) : 0 ≤ maxOffDiagProd s := by
  unfold maxOffDiagProd
  split_ifs with h
  · rcases h with ⟨p, hp⟩
    have hmem : p ∈ (Finset.univ ×ˢ Finset.univ).filter fun q : κ × κ => q.1 ≠ q.2 :=
      Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hp⟩
    exact le_trans (mul_nonneg (hs p.1) (hs p.2)) (Finset.le_sup' (fun q => s q.1 * s q.2) hmem)
  · exact le_rfl

theorem mul_le_maxOffDiagProd {κ : Type*} [Fintype κ] [DecidableEq κ] {s : κ → ℝ}
    {i j : κ} (hij : i ≠ j) : s i * s j ≤ maxOffDiagProd s := by
  have h : ∃ p : κ × κ, p.1 ≠ p.2 := ⟨(i, j), hij⟩
  unfold maxOffDiagProd
  rw [dite_eq_left h]
  have hmem : (i, j) ∈ (Finset.univ ×ˢ Finset.univ).filter fun q : κ × κ => q.1 ≠ q.2 :=
    Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hij⟩
  exact Finset.le_sup' (f := fun q : κ × κ => s q.1 * s q.2) hmem

theorem maxOffDiagProd_eq_zero_or_exists {κ : Type*} [Fintype κ] [DecidableEq κ] (s : κ → ℝ) :
    maxOffDiagProd s = 0 ∨ ∃ i j : κ, i ≠ j ∧ maxOffDiagProd s = s i * s j := by
  unfold maxOffDiagProd
  split_ifs with h
  · right
    have hne : ((Finset.univ ×ˢ Finset.univ).filter fun p : κ × κ => p.1 ≠ p.2).Nonempty := by
      rcases h with ⟨p, hp⟩
      exact ⟨p, Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
        hp⟩⟩
    obtain ⟨p, hp_mem, hp_eq⟩ := Finset.exists_mem_eq_sup' hne (fun q : κ × κ => s q.1 * s q.2)
    exact ⟨p.1, p.2, (Finset.mem_filter.1 hp_mem).2, hp_eq⟩
  · left; rfl

theorem maxOffDiagProd_le_half {κ : Type*} [Fintype κ] [DecidableEq κ] {s : κ → ℝ}
    (hs2 : ∑ k : κ, s k ^ 2 = 1) : maxOffDiagProd s ≤ 1 / 2 := by
  rcases maxOffDiagProd_eq_zero_or_exists s with h0 | ⟨i, j, hij, heq⟩
  · rw [h0]; norm_num
  · rw [heq]
    have hpair : s i ^ 2 + s j ^ 2 ≤ ∑ k : κ, s k ^ 2 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩
      have hle : s j ^ 2 ≤ ∑ k ∈ Finset.univ.erase i, s k ^ 2 :=
        Finset.single_le_sum (fun k _ => sq_nonneg (s k)) hj
      linarith
    have ham : 2 * (s i * s j) ≤ s i ^ 2 + s j ^ 2 := by nlinarith [sq_nonneg (s i - s j)]
    linarith

theorem maxOffDiagProd_const {κ : Type*} [Fintype κ] [DecidableEq κ] (c : ℝ)
    (hcard : 2 ≤ Fintype.card κ) :
    maxOffDiagProd (fun _ : κ => c) = c ^ 2 := by
  have h1 : 1 < Fintype.card κ := by omega
  obtain ⟨i, j, hij⟩ := Fintype.exists_pair_of_one_lt_card h1
  refine le_antisymm ?_ ?_
  · rcases maxOffDiagProd_eq_zero_or_exists (fun _ : κ => c) with h0 | ⟨_, _, _, heq⟩
    · rw [h0]; exact sq_nonneg c
    · rw [heq, sq]
  · simpa [sq] using mul_le_maxOffDiagProd (s := fun _ : κ => c) hij

/-! #### Vidal–Tarrach eq. (27): exact random robustness of pure states -/

private theorem one_sub_sum_pureMat_posSemidef {κ X : Type*} [Fintype κ] [Fintype X]
    [DecidableEq κ] [DecidableEq X] {e : κ → X → ℂ}
    (he : ∀ j k, star (e j) ⬝ᵥ e k = if j = k then 1 else 0) :
    ((1 : Matrix X X ℂ) - ∑ k : κ, pureMat (e k)).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · have hP : (∑ k : κ, pureMat (e k)).IsHermitian :=
      (posSemidef_sum _ _ fun k _ => pureMat_posSemidef (e k)).isHermitian
    change ((1 : Matrix X X ℂ) - ∑ k : κ, pureMat (e k))ᴴ = _
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hP.eq]
  · intro u
    have hmul : star u ⬝ᵥ (((1 : Matrix X X ℂ) - ∑ k : κ, pureMat (e k)) *ᵥ u) =
        star u ⬝ᵥ u - ∑ k : κ, ((‖star (e k) ⬝ᵥ u‖ ^ 2 : ℝ) : ℂ) := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]
      congr 1
      simp only [Matrix.sum_mulVec, dotProduct_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have h1 : star u ⬝ᵥ (pureMat (e k) *ᵥ u) =
          (star (star (e k) ⬝ᵥ u)) * (star (e k) ⬝ᵥ u) := by
        simp only [pureMat, dotProduct, mulVec, vecMulVec_apply, Pi.star_apply, star_sum,
          star_mul', star_star, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      rw [h1, Complex.star_def, Complex.conj_mul']
      push_cast; rfl
    rw [hmul, Complex.le_def]
    have hreal_u : (star u ⬝ᵥ u).im = 0 := by
      simp only [dotProduct, Pi.star_apply, Complex.im_sum, Complex.star_def, Complex.mul_im,
        Complex.conj_re, Complex.conj_im]
      exact Finset.sum_eq_zero fun x _ => by ring
    have hbes := sum_normSq_dot_le he u
    refine ⟨?_, ?_⟩
    · simp only [Complex.zero_re, Complex.sub_re, Complex.re_sum, Complex.ofReal_re]
      linarith
    · simp only [Complex.zero_im, Complex.sub_im, hreal_u, Complex.im_sum, Complex.ofReal_im,
        Finset.sum_const_zero, sub_self]

/-- **Attainment of Vidal–Tarrach eq. (27)**: for any normalized pure state `ψ` with Schmidt
decomposition `(s, e, f)` and `t = |A| |B| · maxOffDiagProd s`, the depolarized mixture
`mix (pureMat ψ) (maxMixed A B) t` belongs to `VidalTarrach.Sep A B`. -/
theorem mix_pureMat_maxMixed_mem_sep [Nonempty A] [Nonempty B] [DecidableEq A] [DecidableEq B]
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    {s : κ → ℝ} (hs : ∀ k, 0 ≤ s k) (hs2 : ∑ k : κ, s k ^ 2 = 1)
    {e : κ → A → ℂ} (he : ∀ j k, star (e j) ⬝ᵥ e k = if j = k then 1 else 0)
    {f : κ → B → ℂ} (hf : ∀ j k, star (f j) ⬝ᵥ f k = if j = k then 1 else 0) :
    let ψ : A × B → ℂ := ∑ k : κ, (s k : ℂ) • tvec (e k) (f k)
    mix (pureMat ψ) (maxMixed A B)
      ((Fintype.card A * Fintype.card B : ℝ) * maxOffDiagProd s) ∈ VidalTarrach.Sep A B := by
  intro ψ
  set m : ℝ := maxOffDiagProd s
  set D : ℝ := (Fintype.card A : ℝ) * (Fintype.card B : ℝ)
  set t : ℝ := D * m
  have hm0 : 0 ≤ m := maxOffDiagProd_nonneg hs
  have hDpos : 0 < D := mul_pos (Nat.cast_pos.2 Fintype.card_pos) (Nat.cast_pos.2 Fintype.card_pos)
  have ht0 : 0 ≤ t := mul_nonneg hDpos.le hm0
  have h1t : 0 < 1 + t := by linarith
  have hVT := explicit_mix_mem_sep_pure hs hs2 he hf
  dsimp only at hVT
  set tVT : ℝ := (∑ k : κ, s k) ^ 2 - 1
  have hbase_cone : IsSepCone (pureMat ψ +
      ∑ j : κ, ∑ k ∈ Finset.univ.erase j, (s j * s k) • pureMat (tvec (e j) (f k))) := by
    by_cases htVT0 : tVT = 0
    · have hoff0 : ∀ j : κ, ∀ k ∈ Finset.univ.erase j, s j * s k = 0 := by
        have hsum0 : ∑ j : κ, ∑ k ∈ Finset.univ.erase j, s j * s k = 0 := by
          have hfull : ∑ j : κ, ∑ k : κ, s j * s k = (∑ k : κ, s k) ^ 2 := by
            rw [sq, Finset.sum_mul]
            exact Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
          have hsplit : ∑ j : κ, ∑ k : κ, s j * s k =
              ∑ j : κ, s j ^ 2 + ∑ j : κ, ∑ k ∈ Finset.univ.erase j, s j * s k := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [sq, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
          linarith [hfull, hsplit, hs2, htVT0]
        intro j k hk
        have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
          Finset.sum_nonneg fun b _ => mul_nonneg (hs a) (hs b)).1 hsum0 j (Finset.mem_univ j)
        exact (Finset.sum_eq_zero_iff_of_nonneg fun b _ => mul_nonneg (hs j) (hs b)).1 h1 k hk
      have hsumZ : (∑ j : κ, ∑ k ∈ Finset.univ.erase j,
          (s j * s k) • pureMat (tvec (e j) (f k))) = 0 := by
        refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k hk => ?_
        rw [hoff0 j k hk, zero_smul]
      rw [hsumZ, add_zero]
      have hmem : pureMat ψ ∈ VidalTarrach.Sep A B := by
        simpa [ψ, tVT, htVT0] using hVT.2.1
      exact ⟨1, pureMat ψ, zero_le_one, hmem, by simp⟩
    · have h1tVT : 0 < 1 + tVT := by linarith [hVT.1]
      refine ⟨1 + tVT, mix (pureMat ψ)
        ((1 / tVT) • ∑ j : κ, ∑ k ∈ Finset.univ.erase j,
          (s j * s k) • pureMat (tvec (e j) (f k))) tVT, h1tVT.le, ?_, ?_⟩
      · simpa [ψ, tVT, htVT0] using hVT.2.2
      · unfold mix
        rw [smul_add, smul_smul, smul_smul, smul_smul]
        have h1 : (1 + tVT) * (1 / (1 + tVT)) = 1 := by field_simp [h1tVT.ne']
        have h2 : (1 + tVT) * (tVT / (1 + tVT)) * (1 / tVT) = 1 := by
          field_simp [h1tVT.ne', htVT0]
        rw [h1, h2, one_smul, one_smul]
  set PA : Matrix A A ℂ := ∑ k : κ, pureMat (e k)
  set PB : Matrix B B ℂ := ∑ k : κ, pureMat (f k)
  have hPA_psd : PA.PosSemidef := posSemidef_sum _ _ fun k _ => pureMat_posSemidef (e k)
  have hPB_psd : PB.PosSemidef := posSemidef_sum _ _ fun k _ => pureMat_posSemidef (f k)
  have hQA_psd : (1 - PA).PosSemidef := one_sub_sum_pureMat_posSemidef he
  have hQB_psd : (1 - PB).PosSemidef := one_sub_sum_pureMat_posSemidef hf
  have h1_split : (1 : Matrix (A × B) (A × B) ℂ) =
      PA ⊗ₖ PB + PA ⊗ₖ (1 - PB) + (1 - PA) ⊗ₖ PB + (1 - PA) ⊗ₖ (1 - PB) := by
    have hA1 : (1 : Matrix A A ℂ) = PA + (1 - PA) := by abel
    have hB1 : (1 : Matrix B B ℂ) = PB + (1 - PB) := by abel
    conv_lhs => rw [← Matrix.one_kronecker_one, hA1, hB1]
    rw [Matrix.add_kronecker, Matrix.kronecker_add, Matrix.kronecker_add]
    abel
  have hPAPB : PA ⊗ₖ PB = ∑ j : κ, ∑ k : κ, pureMat (tvec (e j) (f k)) := by
    dsimp only [PA, PB]
    rw [sum_kronecker_mat]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [kronecker_sum_mat]
    exact Finset.sum_congr rfl fun k _ => (pureMat_tvec (e j) (f k)).symm
  have hcore_eq : pureMat ψ + m • (PA ⊗ₖ PB) =
      (pureMat ψ + ∑ j : κ, ∑ k ∈ Finset.univ.erase j, (s j * s k) • pureMat (tvec (e j) (f k))) +
        (∑ j : κ, m • pureMat (tvec (e j) (f j))) +
        (∑ j : κ, ∑ k ∈ Finset.univ.erase j, (m - s j * s k) • pureMat (tvec (e j) (f k))) := by
    rw [hPAPB, Finset.smul_sum]
    have hinner : ∀ j : κ, m • ∑ k : κ, pureMat (tvec (e j) (f k)) =
        m • pureMat (tvec (e j) (f j)) +
          ∑ k ∈ Finset.univ.erase j, (s j * s k) • pureMat (tvec (e j) (f k)) +
          ∑ k ∈ Finset.univ.erase j, (m - s j * s k) • pureMat (tvec (e j) (f k)) := by
      intro j
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), smul_add, Finset.smul_sum, add_assoc]
      congr 1
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← add_smul, add_sub_cancel]
    simp_rw [hinner, Finset.sum_add_distrib]
    abel
  have hcore_cone : IsSepCone (pureMat ψ + m • (PA ⊗ₖ PB)) := by
    rw [hcore_eq]
    refine isSepCone_add (isSepCone_add hbase_cone ?_) ?_
    · refine isSepCone_sum _ _ fun j _ => ?_
      rw [pureMat_tvec]
      exact isSepCone_smul hm0 (isSepCone_kronecker_posSemidef (pureMat_posSemidef _)
        (pureMat_posSemidef _))
    · refine isSepCone_sum _ _ fun j _ => isSepCone_sum _ _ fun k hk => ?_
      rw [pureMat_tvec]
      have hsub_nn : 0 ≤ m - s j * s k :=
        sub_nonneg.2 (mul_le_maxOffDiagProd (Finset.ne_of_mem_erase hk).symm)
      exact isSepCone_smul hsub_nn (isSepCone_kronecker_posSemidef (pureMat_posSemidef _)
        (pureMat_posSemidef _))
  have hsum_cone : IsSepCone (pureMat ψ + m • (1 : Matrix (A × B) (A × B) ℂ)) := by
    rw [h1_split, smul_add, smul_add, smul_add]
    have hreassoc : pureMat ψ + (m • (PA ⊗ₖ PB) + m • (PA ⊗ₖ (1 - PB)) +
        m • ((1 - PA) ⊗ₖ PB) + m • ((1 - PA) ⊗ₖ (1 - PB))) =
        (pureMat ψ + m • (PA ⊗ₖ PB)) + m • (PA ⊗ₖ (1 - PB)) +
        m • ((1 - PA) ⊗ₖ PB) + m • ((1 - PA) ⊗ₖ (1 - PB)) := by abel
    rw [hreassoc]
    exact isSepCone_add (isSepCone_add (isSepCone_add hcore_cone
      (isSepCone_smul hm0 (isSepCone_kronecker_posSemidef hPA_psd hQB_psd)))
      (isSepCone_smul hm0 (isSepCone_kronecker_posSemidef hQA_psd hPB_psd)))
      (isSepCone_smul hm0 (isSepCone_kronecker_posSemidef hQA_psd hQB_psd))
  have htmix : t • maxMixed A B = m • (1 : Matrix (A × B) (A × B) ℂ) := by
    rw [real_smul_mat, real_smul_mat, maxMixed, smul_smul]
    congr 1
    have hDne : (Fintype.card A : ℂ) * (Fintype.card B : ℂ) ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
        (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
    simp only [t, D]; push_cast
    field_simp [hDne]
  have hmix_eq : mix (pureMat ψ) (maxMixed A B) t =
      (1 / (1 + t)) • (pureMat ψ + m • (1 : Matrix (A × B) (A × B) ℂ)) := by
    rw [mix, ← htmix, smul_add, smul_smul]
    congr 1
    rw [div_eq_mul_inv, one_div, mul_comm]
  have hψ_norm : star ψ ⬝ᵥ ψ = 1 := by
    have hst : star ψ = ∑ j : κ, (s j : ℂ) • star (tvec (e j) (f j)) := by
      ext p; simp [ψ, star_sum]
    rw [hst, sum_dotProduct]
    simp only [ψ, dotProduct_sum, smul_dotProduct, dotProduct_smul, smul_eq_mul, dot_tvec, he, hf,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have : ∑ k : κ, (s k : ℂ) * (s k : ℂ) = ((∑ k : κ, s k ^ 2 : ℝ) : ℂ) := by
      push_cast; refine Finset.sum_congr rfl fun k _ => by ring
    rw [this, hs2]; simp
  have htr : (mix (pureMat ψ) (maxMixed A B) t).trace = 1 := by
    rw [hmix_eq, real_smul_mat, Matrix.trace_smul, Matrix.trace_add, trace_pureMat, hψ_norm,
      real_smul_mat, Matrix.trace_smul, Matrix.trace_one, Fintype.card_prod]
    simp only [smul_eq_mul, Nat.cast_mul]
    have h1tc : ((1 + t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h1t.ne'
    have hnum : (1 : ℂ) + (m : ℂ) * ((Fintype.card A : ℂ) * (Fintype.card B : ℂ)) =
        ((1 + t : ℝ) : ℂ) := by
      simp only [t, D]; push_cast; ring
    rw [hnum]
    push_cast
    field_simp [h1tc]
  exact mem_sep_of_isSepCone_trace_one
    (by rw [hmix_eq]; exact isSepCone_smul (by positivity) hsum_cone) htr

/-- **PPT lower bound for Vidal–Tarrach eq. (27)**: every `t ≥ 0` making
`mix (pureMat ψ) (maxMixed A B) t` separable satisfies `|A| |B| · maxOffDiagProd s ≤ t`. -/
theorem le_of_mix_pureMat_maxMixed_mem_sep [Nonempty A] [Nonempty B] [DecidableEq A] [DecidableEq B]
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    {s : κ → ℝ}
    {e : κ → A → ℂ} (he : ∀ j k, star (e j) ⬝ᵥ e k = if j = k then 1 else 0)
    {f : κ → B → ℂ} (hf : ∀ j k, star (f j) ⬝ᵥ f k = if j = k then 1 else 0)
    {t : ℝ} (ht0 : 0 ≤ t)
    (hmix : mix (pureMat (∑ k : κ, (s k : ℂ) • tvec (e k) (f k)))
      (maxMixed A B) t ∈ VidalTarrach.Sep A B) :
    (Fintype.card A * Fintype.card B : ℝ) * maxOffDiagProd s ≤ t := by
  set ψ : A × B → ℂ := ∑ k : κ, (s k : ℂ) • tvec (e k) (f k)
  rcases maxOffDiagProd_eq_zero_or_exists s with h0 | ⟨i, j, hij, hmax⟩
  · rw [h0, mul_zero]; exact ht0
  · rw [hmax]
    have hDpos : (0 : ℝ) < (Fintype.card A : ℝ) * (Fintype.card B : ℝ) :=
      mul_pos (Nat.cast_pos.2 Fintype.card_pos) (Nat.cast_pos.2 Fintype.card_pos)
    have h1t : 0 < 1 + t := by linarith
    have hpsd := partialTransposeB_posSemidef_of_mem_sep hmix
    let u : κ → κ → A × B → ℂ := fun k l => tvec (e k) (star (f l))
    let w : A × B → ℂ := u i j - u j i
    have hf_star : ∀ m n, star (star (f m)) ⬝ᵥ star (f n) = if m = n then 1 else 0 := by
      intro m n
      have h1 : star (star (f m)) ⬝ᵥ star (f n) = star (star (f m) ⬝ᵥ f n) := by
        simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star]
      rw [h1, hf m n]
      split_ifs <;> simp
    have hu_dot : ∀ k₁ l₁ k₂ l₂, star (u k₁ l₁) ⬝ᵥ u k₂ l₂ =
        (if k₁ = k₂ then 1 else 0) * (if l₁ = l₂ then 1 else 0) := by
      intro k₁ l₁ k₂ l₂
      rw [dot_tvec, he, hf_star]
    have hw_norm : star w ⬝ᵥ w = 2 := by
      have hst : star w = star (u i j) - star (u j i) := by ext p; simp [w]
      rw [hst, sub_dotProduct, dotProduct_sub, dotProduct_sub, hu_dot, hu_dot, hu_dot, hu_dot]
      simp [hij, hij.symm]
      norm_num
    have hpt_psi : partialTransposeB (pureMat ψ) =
        ∑ k : κ, ∑ l : κ, ((s k * s l : ℝ) : ℂ) • vecMulVec (u k l) (star (u l k)) := by
      ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
      simp only [partialTransposeB, Matrix.of_apply, pureMat, vecMulVec_apply, ψ,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.star_apply, star_sum, star_mul',
        star_star, Matrix.sum_apply, Matrix.smul_apply, u, tvec, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      simp only [Complex.star_def, Complex.conj_ofReal]
      push_cast; ring
    have hquad_psi : star w ⬝ᵥ (partialTransposeB (pureMat ψ) *ᵥ w) =
        ((-2 * (s i * s j) : ℝ) : ℂ) := by
      rw [hpt_psi]
      simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_sum, dotProduct_smul,
        smul_eq_mul]
      have hterm : ∀ k l : κ,
          star w ⬝ᵥ (vecMulVec (u k l) (star (u l k)) *ᵥ w) =
            (star w ⬝ᵥ u k l) * (star (u l k) ⬝ᵥ w) := by
        intro k l
        simp only [dotProduct, mulVec, vecMulVec_apply, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
      simp_rw [hterm]
      have hmul_ite : ∀ (P Q : Prop) [Decidable P] [Decidable Q],
          (if P then (1 : ℂ) else 0) * (if Q then 1 else 0) = if P ∧ Q then 1 else 0 := by
        intro P Q _ _; by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]
      have hw_left : ∀ k l : κ, star w ⬝ᵥ u k l =
          (if i = k ∧ j = l then 1 else 0) - (if j = k ∧ i = l then 1 else 0) := by
        intro k l
        have hst : star w = star (u i j) - star (u j i) := by ext p; simp [w]
        rw [hst, sub_dotProduct, hu_dot, hu_dot, hmul_ite, hmul_ite]
      have hw_right : ∀ k l : κ, star (u l k) ⬝ᵥ w =
          (if l = i ∧ k = j then 1 else 0) - (if l = j ∧ k = i then 1 else 0) := by
        intro k l
        rw [show w = u i j - u j i from rfl, dotProduct_sub, hu_dot, hu_dot, hmul_ite, hmul_ite]
      simp_rw [hw_left, hw_right]
      have hinner : ∀ k : κ,
          ∑ l : κ, ((s k * s l : ℝ) : ℂ) *
            (((if i = k ∧ j = l then (1 : ℂ) else 0) - if j = k ∧ i = l then 1 else 0) *
              ((if l = i ∧ k = j then 1 else 0) - if l = j ∧ k = i then 1 else 0)) =
            (if k = i then -((s i * s j : ℝ) : ℂ) else 0) +
              (if k = j then -((s j * s i : ℝ) : ℂ) else 0) := by
        intro k
        by_cases hki : k = i
        · subst hki
          rw [Finset.sum_eq_single j]
          · simp [hij, hij.symm]
          · intro l _ hlj; simp [hij, hij.symm, hlj, hlj.symm]
          · intro h; exact absurd (Finset.mem_univ _) h
        · by_cases hkj : k = j
          · subst hkj
            rw [Finset.sum_eq_single i]
            · simp [hij, hij.symm]
            · intro l _ hli; simp [hij, hij.symm, hli, hli.symm]
            · intro h; exact absurd (Finset.mem_univ _) h
          · simp only [hki, hkj, ↓reduceIte, add_zero]
            refine Finset.sum_eq_zero fun l _ => ?_
            simp [Ne.symm hki, Ne.symm hkj]
      simp only [hinner, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      push_cast; ring
    have hquad_mix :
        0 ≤ (star w ⬝ᵥ (partialTransposeB (mix (pureMat ψ) (maxMixed A B) t) *ᵥ w)).re :=
      (Complex.le_def.1 ((Matrix.posSemidef_iff_dotProduct_mulVec.1 hpsd).2 w)).1
    have hpt_mix : partialTransposeB (mix (pureMat ψ) (maxMixed A B) t) =
        ((1 / (1 + t) : ℝ) : ℂ) • partialTransposeB (pureMat ψ) +
          ((t / (1 + t) : ℝ) : ℂ) •
            (((Fintype.card A * Fintype.card B : ℂ)⁻¹) • (1 : Matrix (A × B) (A × B) ℂ)) := by
      rw [mix, partialTransposeB_add, partialTransposeB_real_smul, partialTransposeB_real_smul,
        maxMixed, partialTransposeB_smul, partialTransposeB_one, real_smul_mat, real_smul_mat]
    rw [hpt_mix, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul, dotProduct_smul,
      hquad_psi, hw_norm] at hquad_mix
    simp only [smul_eq_mul, Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat] at hquad_mix
    have hinv_re : (((Fintype.card A : ℂ) * (Fintype.card B : ℂ))⁻¹).re =
        ((Fintype.card A : ℝ) * (Fintype.card B : ℝ))⁻¹ := by
      have : ((Fintype.card A : ℂ) * (Fintype.card B : ℂ))⁻¹ =
          ((((Fintype.card A : ℝ) * (Fintype.card B : ℝ))⁻¹ : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.ofReal_re]
    have hinv_im : (((Fintype.card A : ℂ) * (Fintype.card B : ℂ))⁻¹).im = 0 := by
      have : ((Fintype.card A : ℂ) * (Fintype.card B : ℂ))⁻¹ =
          ((((Fintype.card A : ℝ) * (Fintype.card B : ℝ))⁻¹ : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.ofReal_im]
    rw [hinv_re, hinv_im] at hquad_mix
    have hsimp : 0 ≤ (1 / (1 + t)) * (-2 * (s i * s j)) +
        (t / (1 + t)) * (((Fintype.card A : ℝ) * (Fintype.card B : ℝ))⁻¹ * 2) := by linarith
    have hmul1 : 0 ≤ (-2 * (s i * s j)) +
        t * (((Fintype.card A : ℝ) * (Fintype.card B : ℝ))⁻¹ * 2) := by
      have h := mul_nonneg h1t.le hsimp
      have heq : (1 + t) * ((1 / (1 + t)) * (-2 * (s i * s j)) +
          (t / (1 + t)) * (((Fintype.card A : ℝ) * (Fintype.card B : ℝ))⁻¹ * 2)) =
          (-2 * (s i * s j)) + t * (((Fintype.card A : ℝ) * (Fintype.card B : ℝ))⁻¹ * 2) := by
        field_simp [h1t.ne']
      linarith
    have hmul2 : 0 ≤ (Fintype.card A * Fintype.card B : ℝ) *
        ((-2 * (s i * s j)) + t * (((Fintype.card A : ℝ) * (Fintype.card B : ℝ))⁻¹ * 2)) :=
      mul_nonneg hDpos.le hmul1
    have hDne : (Fintype.card A : ℝ) * (Fintype.card B : ℝ) ≠ 0 := hDpos.ne'
    have heq2 : (Fintype.card A * Fintype.card B : ℝ) *
        ((-2 * (s i * s j)) + t * (((Fintype.card A : ℝ) * (Fintype.card B : ℝ))⁻¹ * 2)) =
        2 * (t - (Fintype.card A * Fintype.card B : ℝ) * (s i * s j)) := by
      field_simp [hDne]; ring
    linarith

/-- **Vidal–Tarrach (1999) eq. (27)**: exact random robustness of every finite-dimensional pure
bipartite state with Schmidt decomposition `ψ = ∑ k, s_k (e_k ⊗ f_k)`:
`R_r(|ψ⟩⟨ψ|) = |A| |B| · max_{i ≠ j} (s_i s_j)`. -/
theorem randomStateRob_pure_eq [Nonempty A] [Nonempty B] [DecidableEq A] [DecidableEq B]
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    {s : κ → ℝ} (hs : ∀ k, 0 ≤ s k) (hs2 : ∑ k : κ, s k ^ 2 = 1)
    {e : κ → A → ℂ} (he : ∀ j k, star (e j) ⬝ᵥ e k = if j = k then 1 else 0)
    {f : κ → B → ℂ} (hf : ∀ j k, star (f j) ⬝ᵥ f k = if j = k then 1 else 0) :
    randomStateRob (pureMat (∑ k : κ, (s k : ℂ) • tvec (e k) (f k))) =
      (Fintype.card A * Fintype.card B : ℝ) * maxOffDiagProd s := by
  have hmem : (Fintype.card A * Fintype.card B : ℝ) * maxOffDiagProd s ∈
      {t : ℝ | 0 ≤ t ∧ mix (pureMat (∑ k : κ, (s k : ℂ) • tvec (e k) (f k)))
        (maxMixed A B) t ∈ VidalTarrach.Sep A B} :=
    ⟨mul_nonneg (by positivity) (maxOffDiagProd_nonneg hs),
      mix_pureMat_maxMixed_mem_sep hs hs2 he hf⟩
  refine le_antisymm (csInf_le ⟨0, fun _ h => h.1⟩ hmem) ?_
  exact le_csInf ⟨_, hmem⟩ fun _ ⟨ht0, hmix⟩ =>
    le_of_mix_pureMat_maxMixed_mem_sep he hf ht0 hmix

/-- **Universal pure-state random robustness upper bound**: for every normalized pure bipartite
state `ψ` on `A × B`, `R_r(|ψ⟩⟨ψ|) ≤ |A| |B| / 2`, and `mix (pureMat ψ) (maxMixed A B) R_r(|ψ⟩⟨ψ|)`
belongs to `VidalTarrach.Sep A B`. -/
theorem randomStateRob_pure_attained_and_le_half_card [Nonempty A] [Nonempty B]
    [DecidableEq A] [DecidableEq B] {ψ : A × B → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) :
    mix (pureMat ψ) (maxMixed A B) (randomStateRob (pureMat ψ)) ∈ VidalTarrach.Sep A B ∧
      randomStateRob (pureMat ψ) ≤ (Fintype.card A * Fintype.card B : ℝ) / 2 := by
  obtain ⟨κ, _, _, s, e, f, hs, hs2, he, hf, rfl, _⟩ := exists_schmidt hψ
  rw [randomStateRob_pure_eq hs hs2 he hf]
  refine ⟨mix_pureMat_maxMixed_mem_sep hs hs2 he hf, ?_⟩
  have hle := maxOffDiagProd_le_half hs2
  have hD : (0 : ℝ) ≤ (Fintype.card A * Fintype.card B : ℝ) := by positivity
  nlinarith

end StateRandomRob

/-! ### Part 2: Operational random robustness and Harrow–Nielsen Proposition 3 -/

section OpRandomRob

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

/-- The completely depolarizing channel `X ↦ tr(X) · I_{AB} / (|A| |B|)` on `A × B`. -/
noncomputable def depolChannel : OpMap A B where
  toFun X := (X.trace * ((Fintype.card A * Fintype.card B : ℂ)⁻¹)) •
    (1 : Matrix (A × B) (A × B) ℂ)
  map_add' X Y := by simp [Matrix.trace_add, add_mul, add_smul]
  map_smul' c X := by simp [Matrix.trace_smul, smul_eq_mul, mul_assoc, smul_smul]

theorem choiState_depolChannel :
    choiState (depolChannel (A := A) (B := B)) = maxMixed (A × A) (B × B) := by
  ext ⟨⟨rA, a⟩, ⟨rB, b⟩⟩ ⟨⟨rA', a'⟩, ⟨rB', b'⟩⟩
  simp only [choiState, depolChannel, LinearMap.coe_mk, AddHom.coe_mk, maxMixed, Matrix.of_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Prod.mk.injEq, Fintype.card_prod,
    Nat.cast_mul]
  have htr : (Matrix.single (rA, rB) (rA', rB') (1 : ℂ)).trace =
      if rA = rA' ∧ rB = rB' then 1 else 0 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.single_apply]
    by_cases h : rA = rA' ∧ rB = rB'
    · rcases h with ⟨rfl, rfl⟩
      rw [Finset.sum_eq_single (rA, rB)]
      · simp
      · intro p _ hp
        simp [Ne.symm hp]
      · intro h'; exact absurd (Finset.mem_univ _) h'
    · simp only [h, ↓reduceIte]
      refine Finset.sum_eq_zero fun p _ => ?_
      have hne : (rA, rB) ≠ p ∨ (rA', rB') ≠ p := by
        by_contra hc
        push Not at hc
        have h1 : (rA, rB) = (rA', rB') := hc.1.trans hc.2.symm
        exact h ⟨congrArg Prod.fst h1, congrArg Prod.snd h1⟩
      rcases hne with h1 | h2
      · simp [h1]
      · simp [h2]
  rw [htr]
  by_cases h1 : rA = rA' <;> by_cases h2 : rB = rB' <;>
    by_cases h3 : a = a' <;> by_cases h4 : b = b' <;>
    simp [h1, h2, h3, h4]
  ring

theorem isSepCPTP_depolChannel [Nonempty A] [Nonempty B] :
    IsSepCPTP (depolChannel (A := A) (B := B)) := by
  rw [isSepCPTP_iff_mem_sep_and_refMarg, choiState_depolChannel]
  refine ⟨maxMixed_mem_sep (A := A × A) (B := B × B), ?_⟩
  ext ⟨rA, rB⟩ ⟨rA', rB'⟩
  simp only [refMarg, maxMixed, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    Prod.mk.injEq, Fintype.card_prod, Nat.cast_mul]
  by_cases h : rA = rA' ∧ rB = rB'
  · rcases h with ⟨rfl, rfl⟩
    simp only [and_self, ↓reduceIte, mul_one]
    have hA : (Fintype.card A : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    have hB : (Fintype.card B : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp [hA, hB]
  · simp [h]

/-- **Operational random robustness `R_r(E)`** (Harrow–Nielsen, §V.A):
least `t ≥ 0` such that `E + t • depolChannel` is a separable completely positive operation. -/
noncomputable def opRandomRob (E : OpMap A B) : ℝ :=
  sInf {t : ℝ | 0 ≤ t ∧ IsSepCP (E + (t : ℂ) • depolChannel)}

/-- **State–operation equality for random robustness** (Harrow–Nielsen, §V.A):
for every trace-preserving operation `E`, `R_r(E) = R_r(ρ(E))`. -/
theorem opRandomRob_eq_randomStateRob_choiState [Nonempty A] [Nonempty B]
    {E : OpMap A B} (hE : IsTP E) :
    opRandomRob E = randomStateRob (choiState E) := by
  unfold opRandomRob randomStateRob
  congr 1
  ext t
  constructor
  · rintro ⟨ht, hSep⟩
    refine ⟨ht, ?_⟩
    rw [← choiState_depolChannel]
    exact (isSepCP_add_smul_iff_mix_mem_sep hE isSepCPTP_depolChannel.2 ht).1 hSep
  · rintro ⟨ht, hmix⟩
    refine ⟨ht, ?_⟩
    rw [← choiState_depolChannel] at hmix
    exact (isSepCP_add_smul_iff_mix_mem_sep hE isSepCPTP_depolChannel.2 ht).2 hmix

/-- `R_s(E) ≤ R_r(E)` whenever `R_r(E)` has a nonempty feasible set. -/
theorem opSepRob_le_opRandomRob [Nonempty A] [Nonempty B] {E : OpMap A B}
    (hne : {t : ℝ | 0 ≤ t ∧ IsSepCP (E + (t : ℂ) • depolChannel)}.Nonempty) :
    opSepRob E ≤ opRandomRob E :=
  csInf_le_csInf ⟨0, fun _ h => h.1⟩ hne fun _ ⟨ht, hSep⟩ =>
    ⟨ht, depolChannel, isSepCPTP_depolChannel, hSep⟩

/-- `R_g(E) ≤ R_r(E)` whenever `R_r(E)` has a nonempty feasible set. -/
theorem opGlobalRob_le_opRandomRob [Nonempty A] [Nonempty B] {E : OpMap A B}
    (hne : {t : ℝ | 0 ≤ t ∧ IsSepCP (E + (t : ℂ) • depolChannel)}.Nonempty) :
    opGlobalRob E ≤ opRandomRob E :=
  csInf_le_csInf ⟨0, fun _ h => h.1⟩ hne fun _ ⟨ht, hSep⟩ =>
    ⟨ht, depolChannel, isSepCPTP_depolChannel.isCPTP, hSep⟩

/-- **Universal random robustness bound for every bipartite unitary** (Harrow–Nielsen, §V.A):
for every `U ∈ U(A × B)`, `R_r(U)` is attained (`IsSepCP (krausOp U + R_r(U) • depolChannel)`)
and satisfies `R_r(U) ≤ |A|² |B|² / 2`. -/
theorem opRandomRob_unitary_attained_and_le [Nonempty A] [Nonempty B]
    {U : Matrix (A × B) (A × B) ℂ} (hU : U ∈ Matrix.unitaryGroup (A × B) ℂ) :
    IsSepCP (krausOp U + (opRandomRob (krausOp U) : ℂ) • depolChannel) ∧
      opRandomRob (krausOp U) ≤ ((Fintype.card A * Fintype.card B : ℝ) ^ 2) / 2 := by
  have hTP : IsTP (krausOp U) := isTP_krausOp_of_unitary hU
  have hDpos : (0 : ℝ) < (Fintype.card A : ℝ) * (Fintype.card B : ℝ) :=
    mul_pos (Nat.cast_pos.2 Fintype.card_pos) (Nat.cast_pos.2 Fintype.card_pos)
  let ψ : (A × A) × (B × B) → ℂ :=
    ((Real.sqrt ((Fintype.card A : ℝ) * (Fintype.card B : ℝ)) : ℝ) : ℂ)⁻¹ • opVec U
  have hchoi : choiState (krausOp U) = pureMat ψ := by
    rw [choiState_krausOp]
    ext p q
    simp only [ψ, pureMat, vecMulVec_apply, Matrix.smul_apply, Pi.smul_apply, Pi.star_apply,
      smul_eq_mul, star_mul', Complex.star_def, map_inv₀, Complex.conj_ofReal]
    have hsq : ((Real.sqrt ((Fintype.card A : ℝ) * (Fintype.card B : ℝ)) : ℝ) : ℂ) *
        ((Real.sqrt ((Fintype.card A : ℝ) * (Fintype.card B : ℝ)) : ℝ) : ℂ) =
        (Fintype.card A : ℂ) * (Fintype.card B : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hDpos.le]; push_cast; rfl
    have hinv : ((Real.sqrt ((Fintype.card A : ℝ) * (Fintype.card B : ℝ)) : ℝ) : ℂ)⁻¹ *
        ((Real.sqrt ((Fintype.card A : ℝ) * (Fintype.card B : ℝ)) : ℝ) : ℂ)⁻¹ =
        ((Fintype.card A : ℂ) * (Fintype.card B : ℂ))⁻¹ := by
      rw [← mul_inv, hsq]
    calc ((Fintype.card A : ℂ) * (Fintype.card B : ℂ))⁻¹ *
          (opVec U p * (starRingEnd ℂ) (opVec U q))
        = (((Real.sqrt ((Fintype.card A : ℝ) * (Fintype.card B : ℝ)) : ℝ) : ℂ)⁻¹ *
            ((Real.sqrt ((Fintype.card A : ℝ) * (Fintype.card B : ℝ)) : ℝ) : ℂ)⁻¹) *
            (opVec U p * (starRingEnd ℂ) (opVec U q)) := by rw [hinv]
      _ = _ := by ring
  have hψ : star ψ ⬝ᵥ ψ = 1 := by
    have htr := trace_choiState_eq_one_of_isTP hTP
    rw [hchoi, trace_pureMat] at htr
    exact htr
  have hmain := randomStateRob_pure_attained_and_le_half_card hψ
  rw [opRandomRob_eq_randomStateRob_choiState hTP, hchoi]
  refine ⟨?_, ?_⟩
  · have ht0 : 0 ≤ randomStateRob (pureMat ψ) := Real.sInf_nonneg fun _ h => h.1
    rw [isSepCP_add_smul_iff_mix_mem_sep hTP isSepCPTP_depolChannel.2 ht0, hchoi,
      choiState_depolChannel]
    exact hmain.1
  · have hcard : (Fintype.card (A × A) * Fintype.card (B × B) : ℝ) / 2 =
        ((Fintype.card A * Fintype.card B : ℝ) ^ 2) / 2 := by
      simp only [Fintype.card_prod, Nat.cast_mul]; ring
    rw [← hcard]
    exact hmain.2

/-- **Harrow–Nielsen Proposition 3 (upper bound)**: every two-qubit unitary `U ∈ U(4)` has
random robustness `R_r(U) ≤ 8`. -/
theorem opRandomRob_twoQubit_le_eight {U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ) :
    opRandomRob (krausOp U) ≤ 8 := by
  have h := (opRandomRob_unitary_attained_and_le hU).2
  norm_num at h
  exact h

/-- **Exact random robustness for unitary-Schmidt gates**: if `U = ∑ k, s_k (UA_k ⊗ UB_k)` with
mutually trace-orthogonal unitary factors, then `R_r(U) = |A|² |B|² · max_{i ≠ j} (s_i s_j)`. -/
theorem opRandomRob_eq_of_unitary_schmidt [Nonempty A] [Nonempty B]
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    {U : Matrix (A × B) (A × B) ℂ} (hU : U ∈ Matrix.unitaryGroup (A × B) ℂ)
    {s : κ → ℝ} (hs : ∀ k, 0 ≤ s k)
    {UA : κ → Matrix A A ℂ}
    (hUA_orth : ∀ j k, ((UA j)ᴴ * UA k).trace = if j = k then (Fintype.card A : ℂ) else 0)
    {UB : κ → Matrix B B ℂ}
    (hUB_orth : ∀ j k, ((UB j)ᴴ * UB k).trace = if j = k then (Fintype.card B : ℂ) else 0)
    (hdecomp : U = ∑ k : κ, (s k : ℂ) • (UA k ⊗ₖ UB k)) :
    opRandomRob (krausOp U) = ((Fintype.card A * Fintype.card B : ℝ) ^ 2) * maxOffDiagProd s := by
  have hA_pos : (0 : ℝ) < (Fintype.card A : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  have hB_pos : (0 : ℝ) < (Fintype.card B : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  have hsqA : ((Real.sqrt (Fintype.card A : ℝ) : ℝ) : ℂ) *
      ((Real.sqrt (Fintype.card A : ℝ) : ℝ) : ℂ) = (Fintype.card A : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hA_pos.le]; simp
  have hsqB : ((Real.sqrt (Fintype.card B : ℝ) : ℝ) : ℂ) *
      ((Real.sqrt (Fintype.card B : ℝ) : ℝ) : ℂ) = (Fintype.card B : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hB_pos.le]; simp
  have hsA_ne : ((Real.sqrt (Fintype.card A : ℝ) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hA_pos).ne'
  have hsB_ne : ((Real.sqrt (Fintype.card B : ℝ) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hB_pos).ne'
  let e : κ → A × A → ℂ := fun k =>
    ((Real.sqrt (Fintype.card A : ℝ) : ℝ) : ℂ)⁻¹ • opVec1 (UA k)
  let f : κ → B × B → ℂ := fun k =>
    ((Real.sqrt (Fintype.card B : ℝ) : ℝ) : ℂ)⁻¹ • opVec1 (UB k)
  have he : ∀ j k, star (e j) ⬝ᵥ e k = if j = k then 1 else 0 := by
    intro j k
    have hst : star (e j) =
        ((Real.sqrt (Fintype.card A : ℝ) : ℝ) : ℂ)⁻¹ • star (opVec1 (UA j)) := by
      ext p; simp [e]
    rw [hst, smul_dotProduct, dotProduct_smul, star_opVec1_dot_opVec1, hUA_orth j k,
      smul_eq_mul, smul_eq_mul]
    by_cases hjk : j = k
    · subst hjk; simp only [↓reduceIte, ← hsqA]; field_simp
    · simp [hjk]
  have hf : ∀ j k, star (f j) ⬝ᵥ f k = if j = k then 1 else 0 := by
    intro j k
    have hst : star (f j) =
        ((Real.sqrt (Fintype.card B : ℝ) : ℝ) : ℂ)⁻¹ • star (opVec1 (UB j)) := by
      ext p; simp [f]
    rw [hst, smul_dotProduct, dotProduct_smul, star_opVec1_dot_opVec1, hUB_orth j k,
      smul_eq_mul, smul_eq_mul]
    by_cases hjk : j = k
    · subst hjk; simp only [↓reduceIte, ← hsqB]; field_simp
    · simp [hjk]
  let ψ : (A × A) × (B × B) → ℂ := ∑ k : κ, (s k : ℂ) • tvec (e k) (f k)
  have hchoi : choiState (krausOp U) = pureMat ψ := by
    rw [choiState_krausOp]
    have hvec : opVec U =
        (((Real.sqrt (Fintype.card A : ℝ) : ℝ) : ℂ) *
          ((Real.sqrt (Fintype.card B : ℝ) : ℝ) : ℂ)) • ψ := by
      ext ⟨⟨rA, a⟩, ⟨rB, b⟩⟩
      simp only [opVec, hdecomp, Matrix.sum_apply, Matrix.smul_apply, kroneckerMap_apply,
        ψ, e, f, opVec1, tvec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      field_simp [hsA_ne, hsB_ne]
    ext p q
    simp only [Matrix.smul_apply, pureMat, vecMulVec_apply, hvec, Pi.smul_apply, Pi.star_apply,
      smul_eq_mul, star_mul', Complex.star_def, Complex.conj_ofReal]
    have hmul : ((Real.sqrt (Fintype.card A : ℝ) : ℝ) : ℂ) *
        ((Real.sqrt (Fintype.card B : ℝ) : ℝ) : ℂ) *
        (((Real.sqrt (Fintype.card A : ℝ) : ℝ) : ℂ) *
          ((Real.sqrt (Fintype.card B : ℝ) : ℝ) : ℂ)) =
        (Fintype.card A : ℂ) * (Fintype.card B : ℂ) := by
      calc _ = (((Real.sqrt (Fintype.card A : ℝ) : ℝ) : ℂ) *
              ((Real.sqrt (Fintype.card A : ℝ) : ℝ) : ℂ)) *
              (((Real.sqrt (Fintype.card B : ℝ) : ℝ) : ℂ) *
              ((Real.sqrt (Fintype.card B : ℝ) : ℝ) : ℂ)) := by ring
        _ = (Fintype.card A : ℂ) * (Fintype.card B : ℂ) := by rw [hsqA, hsqB]
    have hABne : (Fintype.card A : ℂ) * (Fintype.card B : ℂ) ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
        (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
    calc ((Fintype.card A : ℂ) * (Fintype.card B : ℂ))⁻¹ *
          (((Real.sqrt (Fintype.card A : ℝ) : ℝ) : ℂ) *
            ((Real.sqrt (Fintype.card B : ℝ) : ℝ) : ℂ) * ψ p *
            (((Real.sqrt (Fintype.card A : ℝ) : ℝ) : ℂ) *
              ((Real.sqrt (Fintype.card B : ℝ) : ℝ) : ℂ) * (starRingEnd ℂ) (ψ q)))
        = ((Fintype.card A : ℂ) * (Fintype.card B : ℂ))⁻¹ *
            (((Real.sqrt (Fintype.card A : ℝ) : ℝ) : ℂ) *
              ((Real.sqrt (Fintype.card B : ℝ) : ℝ) : ℂ) *
              (((Real.sqrt (Fintype.card A : ℝ) : ℝ) : ℂ) *
                ((Real.sqrt (Fintype.card B : ℝ) : ℝ) : ℂ))) *
            (ψ p * (starRingEnd ℂ) (ψ q)) := by ring
      _ = ψ p * (starRingEnd ℂ) (ψ q) := by rw [hmul, inv_mul_cancel₀ hABne, one_mul]
  have hs2 : ∑ k : κ, s k ^ 2 = 1 := by
    have htr := trace_choiState_eq_one_of_isTP (isTP_krausOp_of_unitary hU)
    rw [hchoi, trace_pureMat] at htr
    have hst : star ψ = ∑ j : κ, (s j : ℂ) • star (tvec (e j) (f j)) := by
      ext p; simp [ψ, star_sum]
    rw [hst, sum_dotProduct] at htr
    simp only [ψ, dotProduct_sum, smul_dotProduct, dotProduct_smul, smul_eq_mul, dot_tvec, he, hf,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at htr
    have hcast : ∑ k : κ, (s k : ℂ) * (s k : ℂ) = ((∑ k : κ, s k ^ 2 : ℝ) : ℂ) := by
      push_cast; refine Finset.sum_congr rfl fun k _ => by ring
    rw [hcast] at htr
    exact Complex.ofReal_injective (by simpa using htr)
  rw [opRandomRob_eq_randomStateRob_choiState (isTP_krausOp_of_unitary hU), hchoi,
    randomStateRob_pure_eq hs hs2 he hf]
  simp only [Fintype.card_prod, Nat.cast_mul]
  ring

/-- **Exact random robustness of two-qubit `SWAP`**: `R_r(SWAP) = 4`. -/
theorem opRandomRob_swap2_eq_four :
    opRandomRob (krausOp swap2) = 4 := by
  have hmain := opRandomRob_eq_of_unitary_schmidt swap2_mem_unitary
    (s := fun _ : Fin 4 => (1 / 2 : ℝ)) (fun _ => by positivity)
    pauli2_trace_orth pauli2_trace_orth
    (by rw [swap2_eq_pauliDiag])
  rw [hmain, maxOffDiagProd_const (1 / 2 : ℝ) (by simp)]
  norm_num

/-- **Exact random robustness of `d`-dimensional `quditSwap d`** (`d ≥ 2`): `R_r(SWAP_d) = d²`. -/
theorem opRandomRob_quditSwap_eq (d : ℕ) [NeZero d] (hd : 2 ≤ d) :
    opRandomRob (krausOp (quditSwap d)) = (d : ℝ) ^ 2 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.2 (by omega)
  have hmain := opRandomRob_eq_of_unitary_schmidt (quditSwap_mem_unitary d)
    (s := fun _ : ZMod d × ZMod d => (d : ℝ)⁻¹) (fun _ => by positivity)
    (UA := fun p => weylOp d p.1 p.2) (weylOp_trace_orth d)
    (UB := fun p => (weylOp d p.1 p.2)ᴴ)
    (fun p q => by
      rw [Matrix.conjTranspose_conjTranspose, Matrix.trace_mul_comm, weylOp_trace_orth d]
      by_cases hpq : p = q <;> simp [hpq, eq_comm])
    (by
      rw [quditSwap_eq_sum_weylOp d]
      refine Finset.sum_congr rfl fun p _ => by simp)
  have hcard : 2 ≤ Fintype.card (ZMod d × ZMod d) := by
    simp only [Fintype.card_prod, ZMod.card]; nlinarith
  rw [hmain, maxOffDiagProd_const _ hcard]
  simp only [ZMod.card]
  rw [mul_pow, inv_pow]
  field_simp [hd_pos.ne']

/-- **Exact random robustness of `d`-dimensional `quditSUM d`** (`d ≥ 2`): `R_r(SUM_d) = d³`.
In particular `R_r(SUM_2) = 8`. -/
theorem opRandomRob_quditSUM_eq (d : ℕ) [NeZero d] (hd : 2 ≤ d) :
    opRandomRob (krausOp (quditSUM d)) = (d : ℝ) ^ 3 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.2 (by omega)
  have hsqd : ((Real.sqrt (d : ℝ) : ℝ) : ℂ) * ((Real.sqrt (d : ℝ) : ℝ) : ℂ) = (d : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hd_pos.le]; simp
  let e : ZMod d → ZMod d × ZMod d → ℂ := fun k p =>
    if p.1 = k ∧ p.2 = k then 1 else 0
  let f : ZMod d → ZMod d × ZMod d → ℂ := fun k p =>
    ((Real.sqrt (d : ℝ) : ℝ) : ℂ)⁻¹ * (if p.2 = p.1 + k then 1 else 0)
  have he : ∀ j k : ZMod d, star (e j) ⬝ᵥ e k = if j = k then 1 else 0 := by
    intro j k
    simp only [dotProduct, e, Pi.star_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single j]
      · by_cases hjk : j = k <;> simp [hjk]
      · intro a _ haj; simp [haj]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro rA _ hrAj
      refine Finset.sum_eq_zero fun a _ => ?_
      simp [hrAj]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hf : ∀ j k : ZMod d, star (f j) ⬝ᵥ f k = if j = k then 1 else 0 := by
    intro j k
    simp only [dotProduct, f, Pi.star_apply, Fintype.sum_prod_type, star_mul', Complex.star_def,
      map_inv₀, Complex.conj_ofReal]
    have hinner : ∀ rB : ZMod d,
        ∑ b : ZMod d,
          (((Real.sqrt (d : ℝ) : ℝ) : ℂ)⁻¹ * (starRingEnd ℂ) (if b = rB + j then (1 : ℂ) else 0)) *
          (((Real.sqrt (d : ℝ) : ℝ) : ℂ)⁻¹ * (if b = rB + k then (1 : ℂ) else 0)) =
        if j = k then (d : ℂ)⁻¹ else 0 := by
      intro rB
      rw [Finset.sum_eq_single (rB + j)]
      · by_cases hjk : j = k
        · subst hjk
          simp only [↓reduceIte, map_one, mul_one]
          rw [← mul_inv, hsqd]
        · have hne : rB + j ≠ rB + k := fun h => hjk (add_left_cancel h)
          simp [hjk, hne]
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hinner]
    by_cases hjk : j = k
    · subst hjk
      simp only [↓reduceIte, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 (NeZero.ne d))
    · simp [hjk]
  let s : ZMod d → ℝ := fun _ => (Real.sqrt (d : ℝ))⁻¹
  have hs : ∀ k, 0 ≤ s k := fun _ => by positivity
  have hs2 : ∑ k : ZMod d, s k ^ 2 = 1 := by
    simp only [s, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, inv_pow,
      Real.sq_sqrt hd_pos.le]
    exact mul_inv_cancel₀ hd_pos.ne'
  let ψ : (ZMod d × ZMod d) × (ZMod d × ZMod d) → ℂ :=
    ∑ k : ZMod d, (s k : ℂ) • tvec (e k) (f k)
  have hchoi : choiState (krausOp (quditSUM d)) = pureMat ψ := by
    rw [choiState_krausOp]
    have hψ_val : ∀ p : (ZMod d × ZMod d) × (ZMod d × ZMod d),
        ψ p = (d : ℂ)⁻¹ * opVec (quditSUM d) p := by
      intro ⟨⟨rA, a⟩, ⟨rB, b⟩⟩
      simp only [ψ, s, e, f, tvec, opVec, quditSUM, Matrix.of_apply, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, Complex.ofReal_inv]
      rw [Finset.sum_eq_single rA]
      · by_cases ha : a = rA
        · subst ha
          by_cases hb : b = rB + a
          · subst hb
            simp only [and_self, ↓reduceIte, mul_one, one_mul]
            rw [← mul_inv, hsqd]
          · simp [hb]
        · simp [ha]
      · intro k _ hk; simp [Ne.symm hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    ext p q
    simp only [Matrix.smul_apply, pureMat, vecMulVec_apply, hψ_val, Pi.star_apply, smul_eq_mul,
      ZMod.card, star_mul', Complex.star_def, map_inv₀, Complex.conj_natCast]
    ring
  rw [opRandomRob_eq_randomStateRob_choiState (isTP_krausOp_of_unitary (quditSUM_mem_unitary d)),
    hchoi, randomStateRob_pure_eq hs hs2 he hf,
    maxOffDiagProd_const _ (by simp only [ZMod.card]; exact hd)]
  simp only [Fintype.card_prod, ZMod.card, Nat.cast_mul, inv_pow, Real.sq_sqrt hd_pos.le]
  field_simp [hd_pos.ne']

/-- Pre-Schmidt orthogonal decomposition of the Choi state of a qubit-controlled unitary `C-V`. -/
private theorem cGate_choi_pre_schmidt [Nonempty B] {V : Matrix B B ℂ}
    (hV : V ∈ Matrix.unitaryGroup B ℂ) :
    let r : ℝ := ‖V.trace‖ / (Fintype.card B : ℝ)
    ∃ (g h : Fin 2 × Fin 2 → ℂ) (e' f' : B × B → ℂ),
      star g ⬝ᵥ g = 1 ∧ star h ⬝ᵥ h = 1 ∧ star g ⬝ᵥ h = 0 ∧
      star e' ⬝ᵥ e' = ((2 * (1 + r) : ℝ) : ℂ) ∧
      star f' ⬝ᵥ f' = ((2 * (1 - r) : ℝ) : ℂ) ∧
      star e' ⬝ᵥ f' = 0 ∧ r ≤ 1 ∧
      choiState (krausOp (cGate V)) =
        pureMat (((1 / 2 : ℝ) : ℂ) • tvec g e' + ((1 / 2 : ℝ) : ℂ) • tvec h f') := by
  have hVV : Vᴴ * V = 1 := Matrix.mem_unitaryGroup_iff'.mp hV
  set d : ℝ := (Fintype.card B : ℝ)
  have hd_pos : 0 < d := Nat.cast_pos.2 Fintype.card_pos
  have hsd_sq : ((Real.sqrt d : ℝ) : ℂ) * ((Real.sqrt d : ℝ) : ℂ) = (d : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hd_pos.le]
  have hs2_sq : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hsd_ne : ((Real.sqrt d : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hd_pos).ne'
  have hs2_ne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'
  let u0 : Fin 2 × Fin 2 → ℂ := fun p => if p = (0, 0) then 1 else 0
  let u1 : Fin 2 × Fin 2 → ℂ := fun p => if p = (1, 1) then 1 else 0
  let v0 : B × B → ℂ := fun p => (if p.2 = p.1 then (1 : ℂ) else 0) / (Real.sqrt d : ℂ)
  let v1 : B × B → ℂ := fun p => V p.2 p.1 / (Real.sqrt d : ℂ)
  have hu00 : star u0 ⬝ᵥ u0 = 1 := by simp [u0, dotProduct]
  have hu11 : star u1 ⬝ᵥ u1 = 1 := by simp [u1, dotProduct]
  have hu01 : star u0 ⬝ᵥ u1 = 0 := by simp [u0, u1, dotProduct]
  have hu10 : star u1 ⬝ᵥ u0 = 0 := by simp [u0, u1, dotProduct]
  have hv00 : star v0 ⬝ᵥ v0 = 1 := by
    simp only [v0, dotProduct, Fintype.sum_prod_type, Pi.star_apply, Complex.star_def, map_div₀,
      Complex.conj_ofReal]
    have h1 : ∀ rB : B, ∑ b : B,
        (starRingEnd ℂ) (if b = rB then (1 : ℂ) else 0) / ↑(Real.sqrt d) *
          ((if b = rB then 1 else 0) / ↑(Real.sqrt d)) = (d : ℂ)⁻¹ := by
      intro rB
      rw [Finset.sum_eq_single rB (fun b _ hb => by simp [hb])
        (fun h => absurd (Finset.mem_univ _) h)]
      simp only [↓reduceIte, map_one, one_div, ← mul_inv, hsd_sq]
    simp_rw [h1]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, d]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  have hv11 : star v1 ⬝ᵥ v1 = 1 := by
    simp only [v1, dotProduct, Fintype.sum_prod_type, Pi.star_apply, Complex.star_def, map_div₀,
      Complex.conj_ofReal]
    have hsum : ∑ rB : B, ∑ b : B,
        (starRingEnd ℂ) (V b rB) / ↑(Real.sqrt d) * (V b rB / ↑(Real.sqrt d)) =
        (∑ rB : B, (Vᴴ * V) rB rB) / ((Real.sqrt d : ℂ) * (Real.sqrt d : ℂ)) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun rB _ => ?_
      rw [Matrix.mul_apply, Finset.sum_div]
      exact Finset.sum_congr rfl fun b _ => by simp [conjTranspose_apply, div_mul_div_comm]
    rw [hsum, hVV, hsd_sq]
    simp only [Matrix.one_apply_eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, d]
    exact div_self (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  set c : ℂ := V.trace / (d : ℂ)
  have hv01 : star v0 ⬝ᵥ v1 = c := by
    simp only [v0, v1, dotProduct, Fintype.sum_prod_type, Pi.star_apply, Complex.star_def, map_div₀,
      Complex.conj_ofReal, c, Matrix.trace, Matrix.diag]
    have h1 : ∀ rB : B, ∑ b : B,
        (starRingEnd ℂ) (if b = rB then (1 : ℂ) else 0) / ↑(Real.sqrt d) *
          (V b rB / ↑(Real.sqrt d)) = V rB rB / (d : ℂ) := by
      intro rB
      rw [Finset.sum_eq_single rB (fun b _ hb => by simp [hb])
        (fun h => absurd (Finset.mem_univ _) h)]
      simp only [↓reduceIte, map_one, div_mul_div_comm, one_mul, hsd_sq]
    simp_rw [h1, Finset.sum_div]
  have hv10 : star v1 ⬝ᵥ v0 = star c := by
    rw [← hv01]
    simp only [dotProduct, star_sum, star_mul', Pi.star_apply, star_star]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  let ω : ℂ := if c = 0 then 1 else c / (‖c‖ : ℂ)
  have hω_unit : star ω * ω = 1 := by
    by_cases hc0 : c = 0
    · simp [ω, hc0]
    · have hne : (‖c‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_pos_iff.2 hc0).ne'
      simp only [ω, hc0, ↓reduceIte, Complex.star_def, map_div₀, Complex.conj_ofReal,
        div_mul_div_comm, Complex.conj_mul']
      field_simp
  have hω_c : star ω * c = (‖c‖ : ℂ) := by
    by_cases hc0 : c = 0
    · simp [ω, hc0]
    · have hne : (‖c‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_pos_iff.2 hc0).ne'
      simp only [ω, hc0, ↓reduceIte, Complex.star_def, map_div₀, Complex.conj_ofReal,
        div_mul_eq_mul_div, Complex.conj_mul']
      field_simp
  have hω_sc : ω * star c = (‖c‖ : ℂ) := by
    have := congrArg star hω_c
    simpa [mul_comm] using this
  have hc_norm : ‖c‖ = ‖V.trace‖ / d := by
    simp [c, Complex.norm_real, Real.norm_of_nonneg hd_pos.le]
  let e' : B × B → ℂ := v0 + star ω • v1
  let f' : B × B → ℂ := v0 - star ω • v1
  have he'_norm : star e' ⬝ᵥ e' = ((2 * (1 + ‖c‖) : ℝ) : ℂ) := by
    have hst : star e' = star v0 + ω • star v1 := by ext p; simp [e']
    rw [hst, add_dotProduct, dotProduct_add, dotProduct_add, smul_dotProduct, dotProduct_smul,
      dotProduct_smul, smul_dotProduct, hv00, hv01, hv10, hv11]
    simp only [smul_eq_mul]; push_cast
    linear_combination hω_c + hω_sc + hω_unit
  have hf'_norm : star f' ⬝ᵥ f' = ((2 * (1 - ‖c‖) : ℝ) : ℂ) := by
    have hst : star f' = star v0 - ω • star v1 := by ext p; simp [f']
    rw [hst, sub_dotProduct, dotProduct_sub, dotProduct_sub, smul_dotProduct, dotProduct_smul,
      dotProduct_smul, smul_dotProduct, hv00, hv01, hv10, hv11]
    simp only [smul_eq_mul]; push_cast
    linear_combination -hω_c - hω_sc + hω_unit
  have hef'_orth : star e' ⬝ᵥ f' = 0 := by
    have hst : star e' = star v0 + ω • star v1 := by ext p; simp [e']
    rw [hst, add_dotProduct, dotProduct_sub, dotProduct_sub, smul_dotProduct, dotProduct_smul,
      dotProduct_smul, smul_dotProduct, hv00, hv01, hv10, hv11]
    simp only [smul_eq_mul]
    linear_combination -hω_c + hω_sc - hω_unit
  have hc_le_one : ‖c‖ ≤ 1 := by
    have hnn := star_dot_self_nonneg f'
    rw [hf'_norm, Complex.ofReal_re] at hnn; linarith
  let g : Fin 2 × Fin 2 → ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (u0 + ω • u1)
  let h : Fin 2 × Fin 2 → ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (u0 - ω • u1)
  have hg_norm : star g ⬝ᵥ g = 1 := by
    have hst : star g = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (star u0 + star ω • star u1) := by
      ext p; simp [g]; ring
    rw [hst, smul_dotProduct, dotProduct_smul, add_dotProduct, dotProduct_add, dotProduct_add,
      smul_dotProduct, dotProduct_smul, dotProduct_smul, smul_dotProduct, hu00, hu01, hu10, hu11]
    simp only [smul_eq_mul, mul_zero, add_zero, zero_add, mul_one]
    have h2 : (1 : ℂ) + ω * star ω = 2 := by rw [mul_comm, hω_unit]; norm_num
    rw [h2, ← mul_assoc, ← mul_inv, hs2_sq]; norm_num
  have hh_norm : star h ⬝ᵥ h = 1 := by
    have hst : star h = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (star u0 - star ω • star u1) := by
      ext p; simp [h]
    rw [hst, smul_dotProduct, dotProduct_smul, sub_dotProduct, dotProduct_sub, dotProduct_sub,
      smul_dotProduct, dotProduct_smul, dotProduct_smul, smul_dotProduct, hu00, hu01, hu10, hu11]
    simp only [smul_eq_mul, mul_zero, sub_zero, zero_sub, mul_one]
    have h2 : (1 : ℂ) - -(ω * star ω) = 2 := by rw [sub_neg_eq_add, mul_comm, hω_unit]; norm_num
    rw [h2, ← mul_assoc, ← mul_inv, hs2_sq]; norm_num
  have hgh_orth : star g ⬝ᵥ h = 0 := by
    have hst : star g = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (star u0 + star ω • star u1) := by
      ext p; simp [g]; ring
    rw [hst, smul_dotProduct, dotProduct_smul, add_dotProduct, dotProduct_sub, dotProduct_sub,
      smul_dotProduct, dotProduct_smul, dotProduct_smul, smul_dotProduct, hu00, hu01, hu10, hu11]
    simp only [smul_eq_mul, mul_zero, sub_zero, zero_sub, mul_one]
    have h0 : (1 : ℂ) + -(ω * star ω) = 0 := by rw [mul_comm, hω_unit, add_neg_cancel]
    rw [h0, mul_zero, mul_zero]
  have hchoi_raw : choiState (krausOp (cGate V)) =
      pureMat (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (tvec u0 v0 + tvec u1 v1)) := by
    rw [choiState_krausOp]
    have hvec : opVec (cGate V) =
        ((Real.sqrt d : ℝ) : ℂ) • (tvec u0 v0 + tvec u1 v1) := by
      ext ⟨⟨rA, a⟩, ⟨rB, b⟩⟩
      simp only [opVec, cGate, Pi.smul_apply, Pi.add_apply, tvec, u0, u1, v0, v1, smul_eq_mul]
      fin_cases rA <;> fin_cases a <;>
        simp [Matrix.one_apply, mul_div_cancel₀ _ hsd_ne]
    ext p q
    simp only [Matrix.smul_apply, pureMat, vecMulVec_apply, hvec, Pi.smul_apply, Pi.star_apply,
      smul_eq_mul, star_mul', Complex.star_def, map_inv₀, Complex.conj_ofReal, Fintype.card_fin,
      Nat.cast_ofNat, d]
    have hmul : ((Real.sqrt d : ℝ) : ℂ) * ((Real.sqrt d : ℝ) : ℂ) = (Fintype.card B : ℂ) := hsd_sq
    have hinv2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
      rw [← mul_inv, hs2_sq]
    have hBne : (Fintype.card B : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    calc ((2 : ℂ) * (Fintype.card B : ℂ))⁻¹ *
          (((Real.sqrt d : ℝ) : ℂ) * (tvec u0 v0 p + tvec u1 v1 p) *
            (((Real.sqrt d : ℝ) : ℂ) * (starRingEnd ℂ) (tvec u0 v0 q + tvec u1 v1 q)))
        = (2 : ℂ)⁻¹ * ((Fintype.card B : ℂ)⁻¹ *
            (((Real.sqrt d : ℝ) : ℂ) * ((Real.sqrt d : ℝ) : ℂ))) *
            ((tvec u0 v0 p + tvec u1 v1 p) * (starRingEnd ℂ) (tvec u0 v0 q + tvec u1 v1 q)) := by
          rw [mul_inv]; ring
      _ = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (tvec u0 v0 p + tvec u1 v1 p) *
            (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (starRingEnd ℂ) (tvec u0 v0 q + tvec u1 v1 q)) := by
          rw [hmul, inv_mul_cancel₀ hBne, mul_one, ← hinv2]; ring
  have hsplit : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (tvec u0 v0 + tvec u1 v1) =
      ((1 / 2 : ℝ) : ℂ) • tvec g e' + ((1 / 2 : ℝ) : ℂ) • tvec h f' := by
    ext ⟨pA, pB⟩
    simp only [Pi.smul_apply, Pi.add_apply, tvec, g, h, e', f', Pi.sub_apply, smul_eq_mul]
    have hω' : ω * star ω = 1 := by rw [mul_comm, hω_unit]
    have hhalf : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (1 / 2 : ℂ) +
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (1 / 2 : ℂ) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by ring
    push_cast
    linear_combination -((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * u1 pA * v1 pB * hω'
  exact ⟨g, h, e', f', hg_norm, hh_norm, hgh_orth, by rw [← hc_norm]; exact he'_norm,
    by rw [← hc_norm]; exact hf'_norm, hef'_orth, by rw [← hc_norm]; exact hc_le_one,
    by rw [hchoi_raw, hsplit]⟩

/-- **Exact random robustness of every qubit-controlled unitary `C-V`** on `ℂ² ⊗ ℂ^B`:
`R_r(C-V) = 2 |B|² √(1 - (‖tr V‖ / |B|)²)`. -/
theorem opRandomRob_cGate_eq [Nonempty B] {V : Matrix B B ℂ} (hV : V ∈ Matrix.unitaryGroup B ℂ) :
    opRandomRob (krausOp (cGate V)) =
      2 * (Fintype.card B : ℝ) ^ 2 *
        Real.sqrt (1 - (‖V.trace‖ / (Fintype.card B : ℝ)) ^ 2) := by
  obtain ⟨g, h, e', f', hg_norm, hh_norm, hgh_orth, he'_norm, hf'_norm, hef'_orth, hr_le_one,
    hchoi_eq⟩ := cGate_choi_pre_schmidt hV
  set r : ℝ := ‖V.trace‖ / (Fintype.card B : ℝ)
  have hr0 : 0 ≤ r := by positivity
  rw [opRandomRob_eq_randomStateRob_choiState (isTP_krausOp_of_unitary (cGate_mem_unitary hV)),
    hchoi_eq]
  by_cases hc1 : r = 1
  · have hf'_zero : f' = 0 := by
      have h0 : star f' ⬝ᵥ f' = 0 := by rw [hf'_norm, hc1]; norm_num
      have hre : (star f' ⬝ᵥ f').re = 0 := by rw [h0]; rfl
      rw [Matrix.dotProduct_star_self_re] at hre
      ext p
      have hp := (Finset.sum_eq_zero_iff_of_nonneg fun x _ => sq_nonneg ‖f' x‖).1 hre p
        (Finset.mem_univ p)
      exact norm_eq_zero.1 (sq_eq_zero_iff.1 hp)
    have hterm_zero : ((1 / 2 : ℝ) : ℂ) • tvec h f' = 0 := by ext p; simp [tvec, hf'_zero]
    rw [hterm_zero, add_zero]
    let eB : Fin 1 → B × B → ℂ := fun _ => ((1 / 2 : ℝ) : ℂ) • e'
    have heB : ∀ j k : Fin 1, star (eB j) ⬝ᵥ eB k = if j = k then 1 else 0 := by
      intro j k; fin_cases j; fin_cases k
      have hst : star (eB 0) = ((1 / 2 : ℝ) : ℂ) • star e' := by ext p; simp [eB]
      rw [hst, smul_dotProduct, dotProduct_smul, he'_norm, hc1]
      simp; norm_num
    have hrr := randomStateRob_pure_eq (A := Fin 2 × Fin 2) (B := B × B) (κ := Fin 1)
      (s := fun _ => 1) (fun _ => by norm_num) (by simp)
      (e := fun _ => g) (fun j k => by fin_cases j; fin_cases k; simpa using hg_norm)
      (f := eB) heB
    have heqψ : (∑ k : Fin 1, ((1 : ℝ) : ℂ) • tvec g (eB k)) =
        ((1 / 2 : ℝ) : ℂ) • tvec g e' := by
      ext ⟨pA, pB⟩; simp [eB, tvec]; ring
    rw [← heqψ, hrr]
    have hm0 : maxOffDiagProd (fun _ : Fin 1 => (1 : ℝ)) = 0 := by
      unfold maxOffDiagProd
      rw [dite_eq_right]
      rintro ⟨⟨i, j⟩, hij⟩; exact hij (Subsingleton.elim i j)
    rw [hm0, mul_zero, hc1]
    simp
  · have hlt1 : r < 1 := lt_of_le_of_ne hr_le_one hc1
    have hp_pos : 0 < 2 * (1 + r) := by positivity
    have hm_pos : 0 < 2 * (1 - r) := by linarith
    let s : Fin 2 → ℝ := ![Real.sqrt ((1 + r) / 2), Real.sqrt ((1 - r) / 2)]
    let eA : Fin 2 → Fin 2 × Fin 2 → ℂ := ![g, h]
    let eB : Fin 2 → B × B → ℂ :=
      ![((Real.sqrt (2 * (1 + r)) : ℝ) : ℂ)⁻¹ • e',
        ((Real.sqrt (2 * (1 - r)) : ℝ) : ℂ)⁻¹ • f']
    have hs : ∀ k, 0 ≤ s k := fun k => by fin_cases k <;> exact Real.sqrt_nonneg _
    have hs2 : ∑ k : Fin 2, s k ^ 2 = 1 := by
      simp only [Fin.sum_univ_two, s, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
      ring
    have heA : ∀ j k : Fin 2, star (eA j) ⬝ᵥ eA k = if j = k then 1 else 0 := by
      have hhg_orth : star h ⬝ᵥ g = 0 := by
        have : star h ⬝ᵥ g = star (star g ⬝ᵥ h) := by
          simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star]
          exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
        rw [this, hgh_orth, star_zero]
      intro j k
      fin_cases j <;> fin_cases k <;> simp [eA, hg_norm, hh_norm, hgh_orth, hhg_orth]
    have heB : ∀ j k : Fin 2, star (eB j) ⬝ᵥ eB k = if j = k then 1 else 0 := by
      intro j k
      have hsqp : ((Real.sqrt (2 * (1 + r)) : ℝ) : ℂ) *
          ((Real.sqrt (2 * (1 + r)) : ℝ) : ℂ) = ((2 * (1 + r) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt hp_pos.le]
      have hsqm : ((Real.sqrt (2 * (1 - r)) : ℝ) : ℂ) *
          ((Real.sqrt (2 * (1 - r)) : ℝ) : ℂ) = ((2 * (1 - r) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt hm_pos.le]
      fin_cases j <;> fin_cases k
      · simp only [Fin.zero_eta, ↓reduceIte, eB, Matrix.cons_val_zero]
        have hst : star (((Real.sqrt (2 * (1 + r)) : ℝ) : ℂ)⁻¹ • e') =
            ((Real.sqrt (2 * (1 + r)) : ℝ) : ℂ)⁻¹ • star e' := by ext p; simp
        rw [hst, smul_dotProduct, dotProduct_smul, he'_norm, smul_eq_mul, smul_eq_mul,
          ← mul_assoc, ← mul_inv, hsqp]
        exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 hp_pos.ne')
      · simp only [Fin.zero_eta, Fin.mk_one, Fin.zero_ne_one, ↓reduceIte, eB,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        have hst : star (((Real.sqrt (2 * (1 + r)) : ℝ) : ℂ)⁻¹ • e') =
            ((Real.sqrt (2 * (1 + r)) : ℝ) : ℂ)⁻¹ • star e' := by ext p; simp
        rw [hst, smul_dotProduct, dotProduct_smul, hef'_orth]; simp
      · have h10 : (1 : Fin 2) ≠ 0 := by decide
        simp only [Fin.mk_one, Fin.zero_eta, h10, ↓reduceIte, eB,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        have hst : star (((Real.sqrt (2 * (1 - r)) : ℝ) : ℂ)⁻¹ • f') =
            ((Real.sqrt (2 * (1 - r)) : ℝ) : ℂ)⁻¹ • star f' := by ext p; simp
        have hfe' : star f' ⬝ᵥ e' = 0 := by
          have : star f' ⬝ᵥ e' = star (star e' ⬝ᵥ f') := by
            simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star]
            exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
          rw [this, hef'_orth, star_zero]
        rw [hst, smul_dotProduct, dotProduct_smul, hfe']; simp
      · simp only [Fin.mk_one, ↓reduceIte, eB, Matrix.cons_val_one, Matrix.cons_val_zero]
        have hst : star (((Real.sqrt (2 * (1 - r)) : ℝ) : ℂ)⁻¹ • f') =
            ((Real.sqrt (2 * (1 - r)) : ℝ) : ℂ)⁻¹ • star f' := by ext p; simp
        rw [hst, smul_dotProduct, dotProduct_smul, hf'_norm, smul_eq_mul, smul_eq_mul,
          ← mul_assoc, ← mul_inv, hsqm]
        exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 hm_pos.ne')
    have hψ_eq : ((1 / 2 : ℝ) : ℂ) • tvec g e' + ((1 / 2 : ℝ) : ℂ) • tvec h f' =
        ∑ k : Fin 2, (s k : ℂ) • tvec (eA k) (eB k) := by
      have hp_ratio : Real.sqrt ((1 + r) / 2) * (Real.sqrt (2 * (1 + r)))⁻¹ = 1 / 2 := by
        rw [← Real.sqrt_inv, ← Real.sqrt_mul (by positivity)]
        have h1 : ((1 + r) / 2) * (2 * (1 + r))⁻¹ = (1 / 2) ^ 2 := by
          field_simp [hp_pos.ne']
        rw [h1, Real.sqrt_sq (by norm_num)]
      have hm_ratio : Real.sqrt ((1 - r) / 2) * (Real.sqrt (2 * (1 - r)))⁻¹ = 1 / 2 := by
        rw [← Real.sqrt_inv, ← Real.sqrt_mul (by linarith)]
        have h1 : ((1 - r) / 2) * (2 * (1 - r))⁻¹ = (1 / 2) ^ 2 := by
          field_simp [hm_pos.ne']
        rw [h1, Real.sqrt_sq (by norm_num)]
      have hp_c : ((Real.sqrt ((1 + r) / 2) : ℝ) : ℂ) *
          ((Real.sqrt (2 * (1 + r)) : ℝ) : ℂ)⁻¹ = ((1 / 2 : ℝ) : ℂ) := by
        exact_mod_cast hp_ratio
      have hm_c : ((Real.sqrt ((1 - r) / 2) : ℝ) : ℂ) *
          ((Real.sqrt (2 * (1 - r)) : ℝ) : ℂ)⁻¹ = ((1 / 2 : ℝ) : ℂ) := by
        exact_mod_cast hm_ratio
      ext ⟨pA, pB⟩
      simp only [Fin.sum_univ_two, s, eA, eB, tvec, Matrix.cons_val_zero, Matrix.cons_val_one,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination -(g pA * e' pB) * hp_c - (h pA * f' pB) * hm_c
    rw [hψ_eq, randomStateRob_pure_eq hs hs2 heA heB]
    have hmax : maxOffDiagProd s = Real.sqrt (1 - r ^ 2) / 2 := by
      have hprod : s 0 * s 1 = Real.sqrt (1 - r ^ 2) / 2 := by
        simp only [s, Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [← Real.sqrt_mul (by linarith)]
        have h1 : ((1 + r) / 2) * ((1 - r) / 2) = (1 - r ^ 2) / 4 := by ring
        rw [h1, Real.sqrt_div (by nlinarith), show Real.sqrt 4 = 2 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      refine le_antisymm ?_ ?_
      · rcases maxOffDiagProd_eq_zero_or_exists s with h0 | ⟨i, j, hij, heq⟩
        · rw [h0]; positivity
        · rw [heq]
          fin_cases i <;> fin_cases j
          · exact absurd rfl hij
          · exact hprod.le
          · exact (by rw [mul_comm]; exact hprod.le)
          · exact absurd rfl hij
      · rw [← hprod]
        exact mul_le_maxOffDiagProd (by decide : (0 : Fin 2) ≠ 1)
    rw [hmax]
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat]
    ring

/-- **Harrow–Nielsen Proposition 3 (optimality of `CNOT`)**: `R_r(CNOT) = 8`, attaining the
universal maximum `R_r(U) ≤ 8` over all two-qubit unitaries `U ∈ U(4)`. -/
theorem opRandomRob_cnot_eq_eight :
    opRandomRob (krausOp (cGate (pauli2 1))) = 8 := by
  rw [opRandomRob_cGate_eq (pauli2_mem_unitary 1)]
  have htr : (pauli2 1).trace = 0 := by
    simp [pauli2, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  rw [htr]
  norm_num

/-- **Exact random robustness of the `d`-dimensional fractional `SWAP` gate `e^{i θ SWAP_d}`**
(`d ≥ 2`): `R_r(e^{i θ SWAP_d}) = d³ |sin θ| √(cos² θ + sin² θ / d²)`. -/
theorem opRandomRob_quditFracSwap_eq (d : ℕ) [NeZero d] (hd : 2 ≤ d) (θ : ℝ) :
    opRandomRob (krausOp (quditFracSwap d θ)) =
      (d : ℝ) ^ 3 * |Real.sin θ| * Real.sqrt (Real.cos θ ^ 2 + Real.sin θ ^ 2 / (d : ℝ) ^ 2) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.2 (by omega)
  let c : ZMod d × ZMod d → ℂ := fun p =>
    (if p = (0, 0) then (Real.cos θ : ℂ) else 0) + ((Real.sin θ : ℂ) * Complex.I) * (d : ℂ)⁻¹
  have hdecomp : quditFracSwap d θ =
      ∑ p : ZMod d × ZMod d, c p • (weylOp d p.1 p.2 ⊗ₖ (weylOp d p.1 p.2)ᴴ) := by
    have h1 : (1 : Matrix (ZMod d × ZMod d) (ZMod d × ZMod d) ℂ) =
        weylOp d 0 0 ⊗ₖ (weylOp d 0 0)ᴴ := by
      rw [weylOp_zero_zero, Matrix.conjTranspose_one, Matrix.one_kronecker_one]
    simp only [c, add_smul, Finset.sum_add_distrib]
    have hfirst : ∑ p : ZMod d × ZMod d,
        (if p = (0, 0) then (Real.cos θ : ℂ) else 0) • (weylOp d p.1 p.2 ⊗ₖ (weylOp d p.1 p.2)ᴴ) =
        (Real.cos θ : ℂ) • (1 : Matrix (ZMod d × ZMod d) (ZMod d × ZMod d) ℂ) := by
      rw [Finset.sum_eq_single (0, 0)]
      · simp [h1]
      · intro p _ hp; simp [hp]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hsecond : ∑ p : ZMod d × ZMod d,
        (((Real.sin θ : ℂ) * Complex.I) * (d : ℂ)⁻¹) • (weylOp d p.1 p.2 ⊗ₖ (weylOp d p.1 p.2)ᴴ) =
        ((Real.sin θ : ℂ) * Complex.I) • quditSwap d := by
      rw [quditSwap_eq_sum_weylOp d, Finset.smul_sum]
      refine Finset.sum_congr rfl fun p _ => by rw [smul_smul]
    rw [hfirst, hsecond]; rfl
  let ph : ZMod d × ZMod d → ℂ := fun p => if c p = 0 then 1 else c p / (‖c p‖ : ℂ)
  have hph_unit : ∀ p, star (ph p) * ph p = 1 := by
    intro p
    by_cases h0 : c p = 0
    · simp [ph, h0]
    · have hne : (‖c p‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_pos_iff.2 h0).ne'
      simp only [ph, h0, ↓reduceIte, Complex.star_def, map_div₀, Complex.conj_ofReal,
        div_mul_div_comm, Complex.conj_mul']
      field_simp
  have hph_mul : ∀ p, (‖c p‖ : ℂ) * ph p = c p := by
    intro p
    by_cases h0 : c p = 0
    · simp [ph, h0]
    · have hne : (‖c p‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_pos_iff.2 h0).ne'
      simp only [ph, h0, ↓reduceIte]
      field_simp
  let UA : ZMod d × ZMod d → Matrix (ZMod d) (ZMod d) ℂ := fun p => ph p • weylOp d p.1 p.2
  have hUA_orth : ∀ p q,
      ((UA p)ᴴ * UA q).trace = if p = q then (Fintype.card (ZMod d) : ℂ) else 0 := by
    intro p q
    simp only [UA, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
      smul_eq_mul, weylOp_trace_orth d]
    by_cases hpq : p = q
    · subst hpq
      simp only [↓reduceIte, ZMod.card]
      rw [← mul_assoc, mul_comm (ph p), hph_unit, one_mul]
    · simp [hpq]
  have hdecomp' : quditFracSwap d θ =
      ∑ p : ZMod d × ZMod d, ((‖c p‖ : ℝ) : ℂ) • (UA p ⊗ₖ (weylOp d p.1 p.2)ᴴ) := by
    rw [hdecomp]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [show UA p = ph p • weylOp d p.1 p.2 from rfl, Matrix.smul_kronecker, smul_smul, hph_mul]
  have hmain := opRandomRob_eq_of_unitary_schmidt (quditFracSwap_mem_unitary d θ)
    (fun p => norm_nonneg (c p)) hUA_orth
    (fun p q => by
      rw [Matrix.conjTranspose_conjTranspose, Matrix.trace_mul_comm, weylOp_trace_orth d]
      by_cases hpq : p = q <;> simp [hpq, eq_comm])
    hdecomp'
  have hc0 : ‖c (0, 0)‖ = Real.sqrt (Real.cos θ ^ 2 + Real.sin θ ^ 2 / (d : ℝ) ^ 2) := by
    have hval : c (0, 0) = (Real.cos θ : ℂ) + ((Real.sin θ / (d : ℝ) : ℝ) : ℂ) * Complex.I := by
      simp only [c, ↓reduceIte, Complex.ofReal_div, Complex.ofReal_natCast]
      rw [div_eq_mul_inv]; ring
    rw [hval, Complex.norm_def, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im, zero_add,
      Complex.mul_im, ← sq]
    congr 1; ring
  have hcp : ∀ p : ZMod d × ZMod d, p ≠ (0, 0) → ‖c p‖ = |Real.sin θ| / (d : ℝ) := by
    intro p hp
    simp only [c, hp, ↓reduceIte, zero_add, norm_mul, norm_inv, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast, div_eq_mul_inv]
  have hcp_le : |Real.sin θ| / (d : ℝ) ≤ ‖c (0, 0)‖ := by
    rw [hc0]
    have h1 : (|Real.sin θ| / (d : ℝ)) ^ 2 = Real.sin θ ^ 2 / (d : ℝ) ^ 2 := by
      rw [div_pow, sq_abs]
    rw [← Real.sqrt_sq (by positivity : 0 ≤ |Real.sin θ| / (d : ℝ)), h1]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (Real.cos θ)])
  have hmax : maxOffDiagProd (fun p => ‖c p‖) =
      (|Real.sin θ| / (d : ℝ)) * Real.sqrt (Real.cos θ ^ 2 + Real.sin θ ^ 2 / (d : ℝ) ^ 2) := by
    have h1 : (1 : ZMod d) ≠ 0 := by
      let _ : Fact (1 < d) := ⟨by omega⟩
      exact one_ne_zero
    refine le_antisymm ?_ ?_
    · rcases maxOffDiagProd_eq_zero_or_exists (fun p => ‖c p‖) with h0 | ⟨p, q, hpq, heq⟩
      · rw [h0]; positivity
      · rw [heq, ← hc0]
        by_cases hp0 : p = (0, 0)
        · have hq0 : q ≠ (0, 0) := fun h => hpq (hp0.trans h.symm)
          rw [hp0, hcp q hq0, mul_comm]
        · by_cases hq0 : q = (0, 0)
          · rw [hq0, hcp p hp0]
          · rw [hcp p hp0, hcp q hq0]
            exact mul_le_mul_of_nonneg_left hcp_le (by positivity)
    · have hne01 : ((0, 0) : ZMod d × ZMod d) ≠ (1, 0) :=
        fun h => h1 (congrArg Prod.fst h).symm
      have hge := mul_le_maxOffDiagProd (s := fun p => ‖c p‖) hne01
      rw [hc0, hcp (1, 0) hne01.symm, mul_comm] at hge
      exact hge
  rw [hmain, hmax]
  have hcard : (Fintype.card (ZMod d) : ℝ) = (d : ℝ) := by simp
  rw [hcard]
  generalize Real.sqrt (Real.cos θ ^ 2 + Real.sin θ ^ 2 / (d : ℝ) ^ 2) = S
  have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
  field_simp [hd_ne]

/-- **Exact global-depolarizing operation-separability iff threshold**:
for every bipartite unitary `U ∈ U(A × B)` and `0 ≤ p ≤ 1`, the globally depolarized gate
`(1 - p) • krausOp U + p • depolChannel` is separable CPTP **if and only if**
`R_r(U) / (1 + R_r(U)) ≤ p`. -/
theorem isSepCPTP_depolMix_unitary_iff [Nonempty A] [Nonempty B]
    {U : Matrix (A × B) (A × B) ℂ} (hU : U ∈ Matrix.unitaryGroup (A × B) ℂ)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsSepCPTP (((1 - p : ℝ) : ℂ) • krausOp U + (p : ℂ) • depolChannel) ↔
      opRandomRob (krausOp U) / (1 + opRandomRob (krausOp U)) ≤ p := by
  have hTP : IsTP (krausOp U) := isTP_krausOp_of_unitary hU
  have hrr0 : 0 ≤ opRandomRob (krausOp U) := Real.sInf_nonneg fun _ h => h.1
  have h1rr : 0 < 1 + opRandomRob (krausOp U) := by linarith
  constructor
  · intro hSep
    by_contra hlt
    push Not at hlt
    have hlt1 : opRandomRob (krausOp U) / (1 + opRandomRob (krausOp U)) < 1 :=
      (div_lt_one h1rr).2 (by linarith)
    have hp_lt1 : p < 1 := hlt.trans hlt1
    have h1mp : 0 < 1 - p := sub_pos.2 hp_lt1
    let t : ℝ := p / (1 - p)
    have heq : krausOp U + (t : ℂ) • depolChannel =
        (((1 - p)⁻¹ : ℝ) : ℂ) • (((1 - p : ℝ) : ℂ) • krausOp U + (p : ℂ) • depolChannel) := by
      have h1ne : ((1 - p : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h1mp.ne'
      have hpt : ((1 - p)⁻¹ : ℝ) * p = t := by dsimp [t]; ring
      have hptc : (((1 - p)⁻¹ : ℝ) : ℂ) * (p : ℂ) = (t : ℂ) := by exact_mod_cast hpt
      ext X i j
      simp only [LinearMap.add_apply, LinearMap.smul_apply, Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul, Complex.ofReal_inv]
      rw [mul_add, ← mul_assoc, inv_mul_cancel₀ h1ne, one_mul, ← mul_assoc, ← Complex.ofReal_inv,
        hptc]
    have hSep' : IsSepCP (krausOp U + (t : ℂ) • depolChannel) := by
      rw [heq]; exact isSepCP_smul_nonneg (inv_nonneg.2 h1mp.le) hSep.1
    have hle : opRandomRob (krausOp U) ≤ t :=
      csInf_le ⟨0, fun _ h => h.1⟩ ⟨div_nonneg hp0 h1mp.le, hSep'⟩
    have hmul : opRandomRob (krausOp U) * (1 - p) ≤ p := (le_div_iff₀ h1mp).1 hle
    have hgt : p * (1 + opRandomRob (krausOp U)) < opRandomRob (krausOp U) :=
      (lt_div_iff₀ h1rr).1 hlt
    linarith
  · intro hge
    refine ⟨?_, isTP_convex (by ring) hTP isSepCPTP_depolChannel.2⟩
    rcases eq_or_lt_of_le hp1 with rfl | hp_lt1
    · simpa using (isSepCPTP_depolChannel (A := A) (B := B)).1
    · have h1mp : 0 < 1 - p := sub_pos.2 hp_lt1
      set r : ℝ := opRandomRob (krausOp U)
      have hmul : r ≤ p * (1 + r) := (div_le_iff₀ h1rr).1 hge
      have hdiff : 0 ≤ p - (1 - p) * r := by linarith
      have heq : ((1 - p : ℝ) : ℂ) • krausOp U + (p : ℂ) • depolChannel =
          ((1 - p : ℝ) : ℂ) • (krausOp U + (r : ℂ) • depolChannel) +
            ((p - (1 - p) * r : ℝ) : ℂ) • depolChannel := by
        ext X i j
        simp only [LinearMap.add_apply, LinearMap.smul_apply, Matrix.add_apply, Matrix.smul_apply,
          smul_eq_mul]
        push_cast; ring
      rw [heq]
      exact isSepCP_add
        (isSepCP_smul_nonneg h1mp.le (opRandomRob_unitary_attained_and_le hU).1)
        (isSepCP_smul_nonneg hdiff isSepCPTP_depolChannel.1)

/-- **Uniform two-qubit global-depolarizing separability threshold**: every two-qubit unitary
`U ∈ U(4)` mixed with global depolarizing noise of rate `8 / 9 ≤ p ≤ 1` is separable CPTP
(and sharp at `CNOT`). -/
theorem isSepCPTP_depolMix_twoQubit_of_ge_eight_ninths
    {U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ)
    {p : ℝ} (hp : 8 / 9 ≤ p) (hp1 : p ≤ 1) :
    IsSepCPTP (((1 - p : ℝ) : ℂ) • krausOp U + (p : ℂ) • depolChannel) := by
  rw [isSepCPTP_depolMix_unitary_iff hU (by linarith) hp1]
  have hr0 : 0 ≤ opRandomRob (krausOp U) := Real.sInf_nonneg fun _ h => h.1
  have hr8 : opRandomRob (krausOp U) ≤ 8 := opRandomRob_twoQubit_le_eight hU
  have hle : opRandomRob (krausOp U) / (1 + opRandomRob (krausOp U)) ≤ 8 / 9 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  linarith

end OpRandomRob

/-! ### Part 3: Operation-separability theorem with arbitrary local ancillas -/

section AncillaSeparability

/-- Slice of a matrix `ρ` on `(RA × A) × (RB × B)` at ancilla indices `(rA, rB), (rA', rB')`. -/
def ancillaSlice {RA RB A B : Type*}
    (ρ : Matrix ((RA × A) × (RB × B)) ((RA × A) × (RB × B)) ℂ)
    (rA : RA) (rB : RB) (rA' : RA) (rB' : RB) : Matrix (A × B) (A × B) ℂ :=
  Matrix.of fun ab ab' => ρ ((rA, ab.1), (rB, ab.2)) ((rA', ab'.1), (rB', ab'.2))

/-- The ancilla-extended superoperator `I_{RA} ⊗ E_{AB} ⊗ I_{RB}` acting on
`Matrix ((RA × A) × (RB × B)) ((RA × A) × (RB × B)) ℂ`. -/
def extendAncilla (RA RB : Type*) {A B : Type*} (E : OpMap A B) :
    Matrix ((RA × A) × (RB × B)) ((RA × A) × (RB × B)) ℂ →ₗ[ℂ]
      Matrix ((RA × A) × (RB × B)) ((RA × A) × (RB × B)) ℂ where
  toFun ρ := Matrix.of fun p q =>
    E (ancillaSlice ρ p.1.1 p.2.1 q.1.1 q.2.1) (p.1.2, p.2.2) (q.1.2, q.2.2)
  map_add' ρ σ := by
    ext ⟨⟨rA, a⟩, ⟨rB, b⟩⟩ ⟨⟨rA', a'⟩, ⟨rB', b'⟩⟩
    have hslice : ancillaSlice (ρ + σ) rA rB rA' rB' =
        ancillaSlice ρ rA rB rA' rB' + ancillaSlice σ rA rB rA' rB' := rfl
    simp [hslice]
  map_smul' c ρ := by
    ext ⟨⟨rA, a⟩, ⟨rB, b⟩⟩ ⟨⟨rA', a'⟩, ⟨rB', b'⟩⟩
    have hslice : ancillaSlice (c • ρ) rA rB rA' rB' =
        c • ancillaSlice ρ rA rB rA' rB' := rfl
    simp [hslice]

theorem trace_extendAncilla {RA RB A B : Type*} [Fintype RA] [Fintype RB] [Fintype A] [Fintype B]
    {E : OpMap A B} (hE : IsTP E)
    (ρ : Matrix ((RA × A) × (RB × B)) ((RA × A) × (RB × B)) ℂ) :
    (extendAncilla RA RB E ρ).trace = ρ.trace := by
  simp only [Matrix.trace, Matrix.diag, extendAncilla, LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.of_apply, Fintype.sum_prod_type]
  calc ∑ rA : RA, ∑ a : A, ∑ rB : RB, ∑ b : B,
          E (ancillaSlice ρ rA rB rA rB) (a, b) (a, b)
      = ∑ rA : RA, ∑ rB : RB, ∑ a : A, ∑ b : B,
          E (ancillaSlice ρ rA rB rA rB) (a, b) (a, b) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ rA : RA, ∑ rB : RB, (E (ancillaSlice ρ rA rB rA rB)).trace := by
        refine Finset.sum_congr rfl fun rA _ => Finset.sum_congr rfl fun rB _ => ?_
        simp [Matrix.trace, Matrix.diag, Fintype.sum_prod_type]
    _ = ∑ rA : RA, ∑ rB : RB, (ancillaSlice ρ rA rB rA rB).trace := by
        refine Finset.sum_congr rfl fun rA _ => Finset.sum_congr rfl fun rB _ => hE _
    _ = ∑ rA : RA, ∑ rB : RB, ∑ a : A, ∑ b : B, ρ ((rA, a), (rB, b)) ((rA, a), (rB, b)) := by
        refine Finset.sum_congr rfl fun rA _ => Finset.sum_congr rfl fun rB _ => ?_
        simp [Matrix.trace, Matrix.diag, ancillaSlice, Fintype.sum_prod_type]
    _ = ∑ rA : RA, ∑ a : A, ∑ rB : RB, ∑ b : B, ρ ((rA, a), (rB, b)) ((rA, a), (rB, b)) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- Action of a product Kraus term on a product matrix `α ⊗ₖ β` under `extendAncilla`. -/
private theorem extendAncilla_sepKraus_kronecker {RA RB A B : Type*}
    [Fintype RA] [Fintype RB] [Fintype A] [Fintype B] [DecidableEq RA] [DecidableEq RB]
    (KA : Matrix A A ℂ) (KB : Matrix B B ℂ)
    (α : Matrix (RA × A) (RA × A) ℂ) (β : Matrix (RB × B) (RB × B) ℂ) :
    extendAncilla RA RB (krausOp (KA ⊗ₖ KB)) (α ⊗ₖ β) =
      (((1 : Matrix RA RA ℂ) ⊗ₖ KA) * α * ((1 : Matrix RA RA ℂ) ⊗ₖ KA)ᴴ) ⊗ₖ
        (((1 : Matrix RB RB ℂ) ⊗ₖ KB) * β * ((1 : Matrix RB RB ℂ) ⊗ₖ KB)ᴴ) := by
  ext ⟨⟨rA, a⟩, ⟨rB, b⟩⟩ ⟨⟨rA', a'⟩, ⟨rB', b'⟩⟩
  have hL : (extendAncilla RA RB (krausOp (KA ⊗ₖ KB)) (α ⊗ₖ β))
        ((rA, a), (rB, b)) ((rA', a'), (rB', b')) =
      (∑ a₁ : A, ∑ a₂ : A, KA a a₁ * α (rA, a₁) (rA', a₂) * star (KA a' a₂)) *
        (∑ b₁ : B, ∑ b₂ : B, KB b b₁ * β (rB, b₁) (rB', b₂) * star (KB b' b₂)) := by
    have hLHS : (extendAncilla RA RB (krausOp (KA ⊗ₖ KB)) (α ⊗ₖ β))
          ((rA, a), (rB, b)) ((rA', a'), (rB', b')) =
        ∑ a₂ : A, ∑ b₂ : B, ∑ a₁ : A, ∑ b₁ : B,
          (KA a a₁ * α (rA, a₁) (rA', a₂) * star (KA a' a₂)) *
            (KB b b₁ * β (rB, b₁) (rB', b₂) * star (KB b' b₂)) := by
      simp only [extendAncilla, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, krausOp_apply,
        Matrix.mul_apply, Matrix.conjTranspose_apply, kroneckerMap_apply, ancillaSlice,
        Fintype.sum_prod_type, star_mul']
      refine Finset.sum_congr rfl fun a₂ _ => Finset.sum_congr rfl fun b₂ _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a₁ _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun b₁ _ => by ring
    rw [hLHS]
    have hRHS :
        (∑ a₁ : A, ∑ a₂ : A, KA a a₁ * α (rA, a₁) (rA', a₂) * star (KA a' a₂)) *
          (∑ b₁ : B, ∑ b₂ : B, KB b b₁ * β (rB, b₁) (rB', b₂) * star (KB b' b₂)) =
        ∑ a₁ : A, ∑ a₂ : A, ∑ b₁ : B, ∑ b₂ : B,
          (KA a a₁ * α (rA, a₁) (rA', a₂) * star (KA a' a₂)) *
            (KB b b₁ * β (rB, b₁) (rB', b₂) * star (KB b' b₂)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a₁ _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a₂ _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun b₁ _ => Finset.mul_sum _ _ _
    rw [hRHS]
    calc ∑ a₂ : A, ∑ b₂ : B, ∑ a₁ : A, ∑ b₁ : B,
            (KA a a₁ * α (rA, a₁) (rA', a₂) * star (KA a' a₂)) *
              (KB b b₁ * β (rB, b₁) (rB', b₂) * star (KB b' b₂))
        = ∑ a₂ : A, ∑ a₁ : A, ∑ b₂ : B, ∑ b₁ : B,
            (KA a a₁ * α (rA, a₁) (rA', a₂) * star (KA a' a₂)) *
              (KB b b₁ * β (rB, b₁) (rB', b₂) * star (KB b' b₂)) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ a₁ : A, ∑ a₂ : A, ∑ b₂ : B, ∑ b₁ : B,
            (KA a a₁ * α (rA, a₁) (rA', a₂) * star (KA a' a₂)) *
              (KB b b₁ * β (rB, b₁) (rB', b₂) * star (KB b' b₂)) := Finset.sum_comm
      _ = ∑ a₁ : A, ∑ a₂ : A, ∑ b₁ : B, ∑ b₂ : B,
            (KA a a₁ * α (rA, a₁) (rA', a₂) * star (KA a' a₂)) *
              (KB b b₁ * β (rB, b₁) (rB', b₂) * star (KB b' b₂)) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  have hA : ((((1 : Matrix RA RA ℂ) ⊗ₖ KA) * α * ((1 : Matrix RA RA ℂ) ⊗ₖ KA)ᴴ) (rA, a) (rA', a')) =
      ∑ a₁ : A, ∑ a₂ : A, KA a a₁ * α (rA, a₁) (rA', a₂) * star (KA a' a₂) := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, kroneckerMap_apply,
      Fintype.sum_prod_type, Matrix.one_apply, star_mul']
    rw [Finset.sum_eq_single rA']
    · simp only [↓reduceIte, star_one, one_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a₂ _ => ?_
      rw [Finset.sum_eq_single rA]
      · simp [Finset.sum_mul]
      · intro r₁ _ hr₁; simp [Ne.symm hr₁]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro r₂ _ hr₂
      refine Finset.sum_eq_zero fun a₂ _ => ?_
      simp [Ne.symm hr₂]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hB : ((((1 : Matrix RB RB ℂ) ⊗ₖ KB) * β * ((1 : Matrix RB RB ℂ) ⊗ₖ KB)ᴴ) (rB, b) (rB', b')) =
      ∑ b₁ : B, ∑ b₂ : B, KB b b₁ * β (rB, b₁) (rB', b₂) * star (KB b' b₂) := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, kroneckerMap_apply,
      Fintype.sum_prod_type, Matrix.one_apply, star_mul']
    rw [Finset.sum_eq_single rB']
    · simp only [↓reduceIte, star_one, one_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b₂ _ => ?_
      rw [Finset.sum_eq_single rB]
      · simp [Finset.sum_mul]
      · intro r₁ _ hr₁; simp [Ne.symm hr₁]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro r₂ _ hr₂
      refine Finset.sum_eq_zero fun b₂ _ => ?_
      simp [Ne.symm hr₂]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hL, kroneckerMap_apply, hA, hB]

/-- Every separable CPTP operation preserves separability across `RA × A : RB × B` for arbitrary
finite local ancillas `RA, RB`. -/
theorem extendAncilla_mem_sep_of_isSepCPTP {RA RB A B : Type*}
    [Fintype RA] [Fintype RB] [Fintype A] [Fintype B]
    [Nonempty RA] [Nonempty RB] [Nonempty A] [Nonempty B]
    {E : OpMap A B} (hE : IsSepCPTP E)
    {ρ : Matrix ((RA × A) × (RB × B)) ((RA × A) × (RB × B)) ℂ}
    (hρ : ρ ∈ VidalTarrach.Sep (RA × A) (RB × B)) :
    extendAncilla RA RB E ρ ∈ VidalTarrach.Sep (RA × A) (RB × B) := by
  classical
  have hconv : Convex ℝ {σ : Matrix ((RA × A) × (RB × B)) ((RA × A) × (RB × B)) ℂ |
      extendAncilla RA RB E σ ∈ VidalTarrach.Sep (RA × A) (RB × B)} := by
    intro σ₁ h₁ σ₂ h₂ a b ha hb hab
    change extendAncilla RA RB E (a • σ₁ + b • σ₂) ∈ VidalTarrach.Sep (RA × A) (RB × B)
    rw [map_add, real_smul_mat, real_smul_mat, map_smul, map_smul,
      ← real_smul_mat, ← real_smul_mat]
    exact convex_convexHull ℝ _ h₁ h₂ ha hb hab
  have hsub : {σ : Matrix ((RA × A) × (RB × B)) ((RA × A) × (RB × B)) ℂ |
      ∃ (α : Matrix (RA × A) (RA × A) ℂ) (β : Matrix (RB × B) (RB × B) ℂ),
        IsDensity α ∧ IsDensity β ∧ σ = α ⊗ₖ β} ⊆
      {σ | extendAncilla RA RB E σ ∈ VidalTarrach.Sep (RA × A) (RB × B)} := by
    rintro σ ⟨α, β, hα, hβ, rfl⟩
    change extendAncilla RA RB E (α ⊗ₖ β) ∈ VidalTarrach.Sep (RA × A) (RB × B)
    rcases hE.1 with ⟨m, KA, KB, hK⟩
    have hE_eq : extendAncilla RA RB E (α ⊗ₖ β) =
        ∑ r : Fin m,
          (((1 : Matrix RA RA ℂ) ⊗ₖ KA r) * α * ((1 : Matrix RA RA ℂ) ⊗ₖ KA r)ᴴ) ⊗ₖ
            (((1 : Matrix RB RB ℂ) ⊗ₖ KB r) * β * ((1 : Matrix RB RB ℂ) ⊗ₖ KB r)ᴴ) := by
      have h1 : extendAncilla RA RB E (α ⊗ₖ β) =
          ∑ r : Fin m, extendAncilla RA RB (krausOp (KA r ⊗ₖ KB r)) (α ⊗ₖ β) := by
        ext ⟨⟨rA, a⟩, ⟨rB, b⟩⟩ ⟨⟨rA', a'⟩, ⟨rB', b'⟩⟩
        simp only [extendAncilla, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
          Matrix.sum_apply, hK, krausOp_apply]
      rw [h1]
      exact Finset.sum_congr rfl fun r _ => extendAncilla_sepKraus_kronecker (KA r) (KB r) α β
    have hcone : IsSepCone (extendAncilla RA RB E (α ⊗ₖ β)) := by
      rw [hE_eq]
      refine isSepCone_sum _ _ fun r _ => isSepCone_kronecker_posSemidef ?_ ?_
      · exact hα.1.mul_mul_conjTranspose_same _
      · exact hβ.1.mul_mul_conjTranspose_same _
    have htr : (extendAncilla RA RB E (α ⊗ₖ β)).trace = 1 := by
      rw [trace_extendAncilla hE.2, Matrix.trace_kronecker, hα.2, hβ.2, mul_one]
    exact mem_sep_of_isSepCone_trace_one hcone htr
  exact convexHull_min hsub hconv hρ

/-- **Harrow–Nielsen operation-separability theorem with arbitrary local ancillas**
(arXiv:quant-ph/0301108, §II & Theorem 3):
a bipartite CPTP operation `E : OpMap A B` is separable (`IsSepCPTP E`) **if and only if**
`I_{RA} ⊗ E_{AB} ⊗ I_{RB}` preserves `Sep (RA × A) (RB × B)` for all finite nonempty local
ancillas `RA, RB`. -/
theorem isSepCPTP_iff_forall_ancilla_preserves_sep {A : Type u} {B : Type v}
    [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    {E : OpMap A B} (hE : IsCPTP E) :
    IsSepCPTP E ↔
      ∀ (RA : Type u) (RB : Type v) [Fintype RA] [Fintype RB] [Nonempty RA] [Nonempty RB]
        (ρ : Matrix ((RA × A) × (RB × B)) ((RA × A) × (RB × B)) ℂ),
        ρ ∈ VidalTarrach.Sep (RA × A) (RB × B) →
          extendAncilla RA RB E ρ ∈ VidalTarrach.Sep (RA × A) (RB × B) := by
  classical
  constructor
  · intro hSep RA RB _ _ _ _ ρ hρ
    exact extendAncilla_mem_sep_of_isSepCPTP hSep hρ
  · intro hpres
    have hA_pos : (0 : ℝ) < (Fintype.card A : ℝ) := Nat.cast_pos.2 Fintype.card_pos
    have hB_pos : (0 : ℝ) < (Fintype.card B : ℝ) := Nat.cast_pos.2 Fintype.card_pos
    have hsqA : ((Real.sqrt (Fintype.card A : ℝ) : ℝ) : ℂ) *
        ((Real.sqrt (Fintype.card A : ℝ) : ℝ) : ℂ) = (Fintype.card A : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hA_pos.le]; simp
    have hsqB : ((Real.sqrt (Fintype.card B : ℝ) : ℝ) : ℂ) *
        ((Real.sqrt (Fintype.card B : ℝ) : ℝ) : ℂ) = (Fintype.card B : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hB_pos.le]; simp
    let maxEntA : A × A → ℂ := fun p =>
      if p.1 = p.2 then ((Real.sqrt (Fintype.card A : ℝ) : ℝ) : ℂ)⁻¹ else 0
    let maxEntB : B × B → ℂ := fun p =>
      if p.1 = p.2 then ((Real.sqrt (Fintype.card B : ℝ) : ℝ) : ℂ)⁻¹ else 0
    have hmaxA : star maxEntA ⬝ᵥ maxEntA = 1 := by
      simp only [dotProduct, maxEntA, Pi.star_apply, Fintype.sum_prod_type]
      have h1 : ∀ rA : A, ∑ a : A,
          star (if rA = a then ((Real.sqrt (Fintype.card A : ℝ) : ℝ) : ℂ)⁻¹ else 0) *
            (if rA = a then ((Real.sqrt (Fintype.card A : ℝ) : ℝ) : ℂ)⁻¹ else 0) =
          (Fintype.card A : ℂ)⁻¹ := by
        intro rA
        rw [Finset.sum_eq_single rA (fun a _ ha => by simp [Ne.symm ha])
          (fun h => absurd (Finset.mem_univ _) h)]
        simp only [↓reduceIte, Complex.star_def, map_inv₀, Complex.conj_ofReal, ← mul_inv, hsqA]
      simp_rw [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
    have hmaxB : star maxEntB ⬝ᵥ maxEntB = 1 := by
      simp only [dotProduct, maxEntB, Pi.star_apply, Fintype.sum_prod_type]
      have h1 : ∀ rB : B, ∑ b : B,
          star (if rB = b then ((Real.sqrt (Fintype.card B : ℝ) : ℝ) : ℂ)⁻¹ else 0) *
            (if rB = b then ((Real.sqrt (Fintype.card B : ℝ) : ℝ) : ℂ)⁻¹ else 0) =
          (Fintype.card B : ℂ)⁻¹ := by
        intro rB
        rw [Finset.sum_eq_single rB (fun b _ hb => by simp [Ne.symm hb])
          (fun h => absurd (Finset.mem_univ _) h)]
        simp only [↓reduceIte, Complex.star_def, map_inv₀, Complex.conj_ofReal, ← mul_inv, hsqB]
      simp_rw [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
    have hρ_sep : pureMat (tvec maxEntA maxEntB) ∈ VidalTarrach.Sep (A × A) (B × B) :=
      mem_sep_of_unit_tvec hmaxA hmaxB
    have hchoi_eq : extendAncilla A B E (pureMat (tvec maxEntA maxEntB)) = choiState E := by
      ext ⟨⟨rA, a⟩, ⟨rB, b⟩⟩ ⟨⟨rA', a'⟩, ⟨rB', b'⟩⟩
      have hslice : ancillaSlice (pureMat (tvec maxEntA maxEntB)) rA rB rA' rB' =
          ((Fintype.card A * Fintype.card B : ℂ)⁻¹) •
            Matrix.single (rA, rB) (rA', rB') (1 : ℂ) := by
        ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
        simp only [ancillaSlice, Matrix.of_apply, pureMat, vecMulVec_apply, tvec, maxEntA, maxEntB,
          Pi.star_apply, star_mul', Matrix.smul_apply, Matrix.single_apply, Prod.mk.injEq,
          smul_eq_mul]
        by_cases h1 : rA = a₁ <;> by_cases h2 : rB = b₁ <;>
          by_cases h3 : rA' = a₂ <;> by_cases h4 : rB' = b₂ <;>
          simp only [h1, h2, h3, h4, ↓reduceIte, mul_zero, zero_mul, star_zero, and_self,
            and_false, false_and, mul_one, Complex.star_def, map_inv₀, Complex.conj_ofReal]
        have hinvA : ((Real.sqrt (Fintype.card A : ℝ) : ℝ) : ℂ)⁻¹ *
            ((Real.sqrt (Fintype.card A : ℝ) : ℝ) : ℂ)⁻¹ = (Fintype.card A : ℂ)⁻¹ := by
          rw [← mul_inv, hsqA]
        have hinvB : ((Real.sqrt (Fintype.card B : ℝ) : ℝ) : ℂ)⁻¹ *
            ((Real.sqrt (Fintype.card B : ℝ) : ℝ) : ℂ)⁻¹ = (Fintype.card B : ℂ)⁻¹ := by
          rw [← mul_inv, hsqB]
        calc ((Real.sqrt (Fintype.card A : ℝ) : ℝ) : ℂ)⁻¹ *
              ((Real.sqrt (Fintype.card B : ℝ) : ℝ) : ℂ)⁻¹ *
              (((Real.sqrt (Fintype.card A : ℝ) : ℝ) : ℂ)⁻¹ *
                ((Real.sqrt (Fintype.card B : ℝ) : ℝ) : ℂ)⁻¹)
            = (((Real.sqrt (Fintype.card A : ℝ) : ℝ) : ℂ)⁻¹ *
                ((Real.sqrt (Fintype.card A : ℝ) : ℝ) : ℂ)⁻¹) *
                (((Real.sqrt (Fintype.card B : ℝ) : ℝ) : ℂ)⁻¹ *
                ((Real.sqrt (Fintype.card B : ℝ) : ℝ) : ℂ)⁻¹) := by ring
          _ = ((Fintype.card A : ℂ) * (Fintype.card B : ℂ))⁻¹ := by
                rw [hinvA, hinvB, mul_inv]
      simp only [extendAncilla, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, choiState,
        hslice, map_smul, Matrix.smul_apply, smul_eq_mul]
    rw [isSepCPTP_iff_mem_sep_and_refMarg]
    exact ⟨by rw [← hchoi_eq]; exact hpres A B _ hρ_sep, ((isCPTP_iff_isChoiTP E).1 hE).2⟩

end AncillaSeparability

end HarrowNielsen
