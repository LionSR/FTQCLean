/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.MagicTwirl
import FTQCLean.Codes.Quantum.Small
import FTQCLean.Codes.Quantum.SteaneTransversalClifford
import FTQCLean.Quantum.Code.Equivalence
import FTQCLean.Stabilizer.Hilbert.AncillaMeasurement
import FTQCSkel.Quantum.Code.FourQubitProduct

/-!
# Every `((4, 4, 2))` code is the `[[4, 2, 2]]` code up to single-qubit unitaries

Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 31 March 2026),
Section 8.2.2, p. 134, states that the five-qubit code is unique up to single-qubit unitaries.
The proof for general codes uses the classification of the `((4, 4, 2))` codes (E. M. Rains,
*Quantum codes of minimum distance two*, IEEE Trans. Inform. Theory 45 (1999)), which this file
completes from `Code442.exists_maxEntangled_span`: an orthonormal basis of maximally entangled
two-qubit vectors is carried to the four Bell vectors, up to scalars, by a unitary on each
qubit, and the span of the four products of a Bell vector with itself is the code space of the
`[[4, 2, 2]]` code of Section 5.1.

The file also determines the products of one-qubit reflections that fix the `[[4, 2, 2]]`
code: only `± X⊗X⊗X⊗X`, `± Y⊗Y⊗Y⊗Y`, `± Z⊗Z⊗Z⊗Z` with the signs distributed over the factors.
This is what makes the one-qubit frames of the slices of a `((5, 2, 3))` code rigid.

## Main definitions

* `Code442.bell`: the four Bell vectors `|00⟩ ± |11⟩`, `|01⟩ ± |10⟩` (not normalized).
* `Code442.pauliMat`: the Pauli matrices `X`, `Y`, `Z` indexed by `Fin 3`.
* `Code442.IsReflection M`: `M` is a Hermitian `2 × 2` matrix of trace zero and square one.

## Main statements

* `Code442.exists_localUnitary_bell`: the Bell lemma.
* `Code442.span_pairProd_bell`: the span of `bell s ⊗ bell s` is the `[[4, 2, 2]]` code space.
* `Code442.exists_localUnitary_eq_code422`: every `((4, 4, 2))` code is the `[[4, 2, 2]]` code
  up to a unitary on each qubit.
* `Code442.eq_pauliMat_of_fix_code422`: the product reflections fixing the `[[4, 2, 2]]` code.
-/

open Matrix Module MagicTwirl SteaneTransversal

namespace Code442

/-- **The four Bell vectors** `|00⟩ + |11⟩`, `|00⟩ - |11⟩`, `|01⟩ + |10⟩`, `|01⟩ - |10⟩`,
not normalized. -/
def bell : Fin 4 → (Fin 2 → F2) → ℂ
  | 0 => fun x => if x 0 = x 1 then 1 else 0
  | 1 => fun x => if x 0 = x 1 then (-1) ^ (x 0).val else 0
  | 2 => fun x => if x 0 = x 1 then 0 else 1
  | 3 => fun x => if x 0 = x 1 then 0 else (-1) ^ (x 0).val

/-- The Pauli matrices `X`, `Y`, `Z`, in this order. -/
noncomputable def pauliMat : Fin 3 → Matrix F2 F2 ℂ :=
  ![sigmaX, sigmaY, sigmaZ]

/-- **A one-qubit reflection**: a Hermitian matrix of trace zero and square one, that is,
`n_x X + n_y Y + n_z Z` for a real unit vector `n`. -/
def IsReflection (M : Matrix F2 F2 ℂ) : Prop :=
  M.IsHermitian ∧ M.trace = 0 ∧ M * M = 1

/-- The splitting of a configuration of four qubits into its restrictions to the pairs `{0, 1}`
and `{2, 3}`. -/
def pairSplit : (Fin 4 → F2) ≃ (Fin 2 → F2) × (Fin 2 → F2) where
  toFun x := (![x 0, x 1], ![x 2, x 3])
  invFun p := ![p.1 0, p.1 1, p.2 0, p.2 1]
  left_inv x := by ext i; fin_cases i <;> rfl
  right_inv p := by
    obtain ⟨a, b⟩ := p
    ext i <;> fin_cases i <;> rfl

/-- A product of four one-qubit matrices acts on a product of two pairs through its two
halves. -/
theorem piKron_mulVec_pairProd (W : Fin 4 → Matrix F2 F2 ℂ) (β γ : (Fin 2 → F2) → ℂ) :
    piKron W *ᵥ pairProd β γ =
      pairProd (piKron ![W 0, W 1] *ᵥ β) (piKron ![W 2, W 3] *ᵥ γ) := by
  ext x
  simp only [mulVec, dotProduct, pairProd]
  rw [Finset.sum_mul_sum, ← Finset.sum_product', Finset.univ_product_univ]
  refine Fintype.sum_equiv pairSplit _ _ fun y => ?_
  simp only [pairSplit, Equiv.coe_fn_mk, piKron_apply, Fin.prod_univ_four, Fin.prod_univ_two]
  simp
  ring

/-- Scalars pull out of the two factors of a product of pairs. -/
theorem pairProd_smul (c c' : ℂ) (β γ : (Fin 2 → F2) → ℂ) :
    pairProd (c • β) (c' • γ) = (c * c') • pairProd β γ := by
  ext x
  simp only [pairProd, Pi.smul_apply, smul_eq_mul]
  ring

-- SKEL unit=g08.code442_unique size=L route=`√2 B_s B_0⁻¹` traceless unitaries, diagonalize one
/-- **The Bell lemma.** Four pairwise orthogonal maximally entangled two-qubit vectors are
carried to the four Bell vectors, in the given order and up to nonzero scalars, by a unitary on
each of the two qubits. -/
theorem exists_localUnitary_bell (β : Fin 4 → (Fin 2 → F2) → ℂ)
    (hβ : ∀ s, IsMaxEntangled (β s)) (horth : ∀ s t, s ≠ t → star (β s) ⬝ᵥ β t = 0) :
    ∃ U : Fin 2 → Matrix F2 F2 ℂ, (∀ i, U i ∈ Matrix.unitaryGroup F2 ℂ) ∧
      ∀ s, ∃ c : ℂ, c ≠ 0 ∧ piKron U *ᵥ β s = c • bell s := by
  sorry

/-- The Bell vectors, with integer coefficients. -/
def bellInt : Fin 4 → (Fin 2 → F2) → ℤ
  | 0 => fun x => if x 0 = x 1 then 1 else 0
  | 1 => fun x => if x 0 = x 1 then (-1) ^ (x 0).val else 0
  | 2 => fun x => if x 0 = x 1 then 0 else 1
  | 3 => fun x => if x 0 = x 1 then 0 else (-1) ^ (x 0).val

/-- The Bell vectors have integer coefficients. -/
theorem bell_eq_cast (s : Fin 4) : bell s = fun x => (bellInt s x : ℂ) := by
  funext x
  fin_cases s <;> simp only [bell, bellInt] <;> split_ifs <;> push_cast <;> rfl

/-- The products `bell s ⊗ bell s`, with integer coefficients. -/
def bellPairInt (s : Fin 4) : (Fin 4 → F2) → ℤ :=
  fun t => bellInt s ![t 0, t 1] * bellInt s ![t 2, t 3]

/-- The products `bell s ⊗ bell s` have integer coefficients. -/
theorem pairProd_bell_eq_cast (s : Fin 4) :
    pairProd (bell s) (bell s) = fun t => (bellPairInt s t : ℂ) := by
  funext t
  simp [pairProd, bellPairInt, bell_eq_cast]

/-- The products `bell s ⊗ bell s` are fixed by the four operators `X^x Z^z ⊗ ⋯ ⊗ X^x Z^z`. -/
theorem intAct_bellPairInt (x z : F2) (s : Fin 4) :
    AncillaMeas.intAct (⟨fun _ => x, fun _ => z, 0⟩ : Pauli (Fin 4)) (bellPairInt s) =
      bellPairInt s := by
  revert x z s
  decide

/-- The products `bell s ⊗ bell s` are pairwise orthogonal, of squared norm `4`. -/
theorem dotProduct_bellPairInt (s t : Fin 4) :
    bellPairInt s ⬝ᵥ bellPairInt t = if s = t then 4 else 0 := by
  revert s t
  decide

/-- The products `bell s ⊗ bell s` are pairwise orthogonal, of squared norm `4`. -/
theorem star_dotProduct_pairProd_bell (s t : Fin 4) :
    star (pairProd (bell s) (bell s)) ⬝ᵥ pairProd (bell t) (bell t) =
      if s = t then 4 else 0 := by
  have h := congrArg (Int.cast : ℤ → ℂ) (dotProduct_bellPairInt s t)
  rw [pairProd_bell_eq_cast, pairProd_bell_eq_cast]
  simp only [dotProduct, Int.cast_sum, Int.cast_mul] at h
  simp only [dotProduct, Pi.star_apply, star_intCast, h]
  split_ifs <;> simp

/-- The span of `1111` over `F2` consists of `0000` and `1111`. -/
theorem mem_span_one {x : Fin 4 → F2} :
    x ∈ Submodule.span F2 {(1 : Fin 4 → F2)} ↔ x = 0 ∨ x = 1 := by
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    rcases F2_cases a with rfl | rfl <;> simp
  · rintro (rfl | rfl)
    · exact ⟨0, zero_smul _ _⟩
    · exact ⟨1, one_smul _ _⟩

/-- The stabilizer of the `[[4, 2, 2]]` code: the operators `X^x Z^z` with `x, z ∈ {0000, 1111}`
and phase `0`. -/
theorem mem_code422 {P : Pauli (Fin 4)} :
    P ∈ Code422.code ↔ (P.x = 0 ∨ P.x = 1) ∧ (P.z = 0 ∨ P.z = 1) ∧ P.phase = 0 := by
  rw [Code422.code, CSSCode.mem_toStabCode, Code422.css, CSSCode.ofWeaklySelfDual_C_X,
    CSSCode.ofWeaklySelfDual_C_Z, Code422.classicalCode_eq_span, mem_span_one, mem_span_one]

/-- A vector equal to `0000` or `1111` is constant. -/
theorem exists_eq_const {x : Fin 4 → F2} (h : x = 0 ∨ x = 1) : ∃ a : F2, x = fun _ => a := by
  rcases h with rfl | rfl
  exacts [⟨0, rfl⟩, ⟨1, rfl⟩]

/-- The Pauli operator `X^x Z^z ⊗ X^x Z^z ⊗ X^x Z^z ⊗ X^x Z^z`. -/
def uniformPauli (x z : F2) : Pauli (Fin 4) := ⟨fun _ => x, fun _ => z, 0⟩

/-- The matrix of `uniformPauli x z` is the fourth tensor power of `X^x Z^z`. -/
theorem toMatrix_uniformPauli (x z : F2) :
    Pauli.toMatrix (uniformPauli x z) = piKron fun _ : Fin 4 => xzMat x z := by
  rw [FaceDistillation.toMatrix_eq_smul_piKron]
  simp [uniformPauli]

/-- Each `uniformPauli x z` lies in the stabilizer of the `[[4, 2, 2]]` code. -/
theorem uniformPauli_mem (x z : F2) : uniformPauli x z ∈ Code422.code := by
  have h : ∀ a : F2, (fun _ : Fin 4 => a) = 0 ∨ (fun _ : Fin 4 => a) = 1 := fun a => by
    rcases F2_cases a with rfl | rfl
    exacts [Or.inl rfl, Or.inr rfl]
  exact mem_code422.2 ⟨h x, h z, rfl⟩

/-- The stabilizer of the `[[4, 2, 2]]` code has the four elements `uniformPauli x z`. -/
theorem stabFinset_code422 : stabFinset Code422.code =
    {uniformPauli 0 0, uniformPauli 1 0, uniformPauli 0 1, uniformPauli 1 1} := by
  ext P
  rw [mem_stabFinset]
  constructor
  · intro hP
    obtain ⟨hx, hz, hph⟩ := mem_code422.1 hP
    obtain ⟨a, ha⟩ := exists_eq_const hx
    obtain ⟨b, hb⟩ := exists_eq_const hz
    have hP' : P = uniformPauli a b := GenPauli.ext ha hb hph
    subst hP'
    rcases F2_cases a with rfl | rfl <;> rcases F2_cases b with rfl | rfl <;> simp
  · intro hP
    simp only [Finset.mem_insert, Finset.mem_singleton] at hP
    rcases hP with rfl | rfl | rfl | rfl <;> exact uniformPauli_mem _ _

/-- A sum over the stabilizer of the `[[4, 2, 2]]` code, written out. -/
theorem sum_stabFinset_code422 (f : Pauli (Fin 4) → ℂ) :
    ∑ P ∈ stabFinset Code422.code, f P = f (uniformPauli 0 0) + f (uniformPauli 1 0) +
      f (uniformPauli 0 1) + f (uniformPauli 1 1) := by
  rw [stabFinset_code422, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_pair (by decide)]
  ring

/-- The four products of a Bell vector with itself span the code space of the `[[4, 2, 2]]`
code, the space fixed by `X⊗X⊗X⊗X` and `Z⊗Z⊗Z⊗Z`. -/
theorem span_pairProd_bell :
    Submodule.span ℂ (Set.range fun s => pairProd (bell s) (bell s)) =
      Code422.code.codeSpace := by
  have hli : LinearIndependent ℂ fun s => pairProd (bell s) (bell s) := by
    refine Fintype.linearIndependent_iff.2 fun g hg t => ?_
    have h := congrArg (fun v => star (pairProd (bell t) (bell t)) ⬝ᵥ v) hg
    simp only [dotProduct_sum, dotProduct_smul, star_dotProduct_pairProd_bell, smul_eq_mul,
      mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, dotProduct_zero] at h
    simpa using h
  refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨s, rfl⟩
    refine StabCode.mem_codeSpace.2 fun P hP => ?_
    obtain ⟨hx, hz, hph⟩ := mem_code422.1 hP
    obtain ⟨a, ha⟩ := exists_eq_const hx
    obtain ⟨b, hb⟩ := exists_eq_const hz
    have hP' : P = ⟨fun _ => a, fun _ => b, 0⟩ := GenPauli.ext ha hb hph
    dsimp only
    rw [hP', pairProd_bell_eq_cast, AncillaMeas.toMatrix_mulVec_intCast rfl, intAct_bellPairInt]
  · rw [finrank_span_eq_card hli, StabCode.finrank_codeSpace, Code422.numLogical_code]
    simp

/-- A span does not change when its generators are multiplied by nonzero scalars. -/
theorem span_range_smul {ι M : Type*} [AddCommGroup M] [Module ℂ M] (d : ι → ℂ)
    (hd : ∀ i, d i ≠ 0) (w : ι → M) :
    Submodule.span ℂ (Set.range fun i => d i • w i) = Submodule.span ℂ (Set.range w) := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨i, rfl⟩
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · rintro _ ⟨i, rfl⟩
    have : w i = (d i)⁻¹ • (d i • w i) := by rw [smul_smul, inv_mul_cancel₀ (hd i), one_smul]
    rw [SetLike.mem_coe, this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- **Every `((4, 4, 2))` code is the `[[4, 2, 2]]` code up to a unitary on each qubit** (Rains
1999; the step of the uniqueness of the five-qubit code, Gottesman, Section 8.2.2, that
concerns the slices at one qubit). -/
theorem exists_localUnitary_eq_code422 (C : QCode (Fin 4 → F2))
    (h : QCode.HasParams (X := fun _ : Fin 4 => F2) C 4 2) :
    ∃ U : Fin 4 → Matrix F2 F2 ℂ, (∀ i, U i ∈ Matrix.unitaryGroup F2 ℂ) ∧
      QCode.localUnitary U C = Code422.code.codeSpace := by
  obtain ⟨β, γ, hβ, hγ, hβo, hγo, rfl⟩ := exists_maxEntangled_span C h
  obtain ⟨U₁, hU₁, hc₁⟩ := exists_localUnitary_bell β hβ hβo
  obtain ⟨U₂, hU₂, hc₂⟩ := exists_localUnitary_bell γ hγ hγo
  choose c hc0 hc using hc₁
  choose c' hc0' hc' using hc₂
  refine ⟨![U₁ 0, U₁ 1, U₂ 0, U₂ 1], fun i => ?_, ?_⟩
  · fin_cases i
    exacts [hU₁ 0, hU₁ 1, hU₂ 0, hU₂ 1]
  set U : Fin 4 → Matrix F2 F2 ℂ := ![U₁ 0, U₁ 1, U₂ 0, U₂ 1] with hU
  have e₁ : ![U 0, U 1] = U₁ := by funext i; fin_cases i <;> rfl
  have e₂ : ![U 2, U 3] = U₂ := by funext i; fin_cases i <;> rfl
  rw [QCode.localUnitary, Submodule.map_span, ← Set.range_comp, ← span_pairProd_bell,
    ← span_range_smul (fun s => c s * c' s) (fun s => mul_ne_zero (hc0 s) (hc0' s))
      fun s => pairProd (bell s) (bell s)]
  refine congrArg (fun S => Submodule.span ℂ (Set.range S)) (funext fun s => ?_)
  rw [Function.comp_apply, mulVecLin_apply, piKron_mulVec_pairProd, e₁, e₂, hc, hc',
    pairProd_smul]

/-- The fourth tensor powers of `X`, `Y`, `Z` are the matrices of elements of the stabilizer of
the `[[4, 2, 2]]` code. -/
theorem piKron_pauliMat_eq (i : Fin 3) : piKron (fun _ : Fin 4 => pauliMat i) =
    Pauli.toMatrix (uniformPauli (if i = 2 then 0 else 1) (if i = 0 then 0 else 1)) := by
  rw [toMatrix_uniformPauli]
  fin_cases i
  · rfl
  · change piKron (fun _ => Complex.I • xzMat 1 1) = piKron fun _ => xzMat 1 1
    rw [SteaneTransversal.piKron_smul (fun _ => Complex.I)]
    simp
  · rfl

/-- Each of `X⊗X⊗X⊗X`, `Y⊗Y⊗Y⊗Y`, `Z⊗Z⊗Z⊗Z` fixes the code space of the `[[4, 2, 2]]`
code. -/
theorem piKron_pauliMat_mulVec_of_mem_code422 (i : Fin 3) {ψ : (Fin 4 → F2) → ℂ}
    (hψ : ψ ∈ Code422.code.codeSpace) : piKron (fun _ : Fin 4 => pauliMat i) *ᵥ ψ = ψ := by
  rw [piKron_pauliMat_eq]
  exact StabCode.mem_codeSpace.1 hψ _ (uniformPauli_mem _ _)

/-- A reflection with a nonzero Bloch coordinate is, up to sign, the corresponding Pauli
matrix. -/
theorem eq_pauliMat_of_bloch_ne_zero {ρ : Matrix F2 F2 ℂ} (hρ : IsReflection ρ)
    (hxy : blochX ρ ^ 2 * blochY ρ ^ 2 = 0) (hyz : blochY ρ ^ 2 * blochZ ρ ^ 2 = 0)
    (hxz : blochX ρ ^ 2 * blochZ ρ ^ 2 = 0) :
    (blochX ρ ≠ 0 → ρ = pauliMat 0 ∨ ρ = -pauliMat 0) ∧
      (blochY ρ ≠ 0 → ρ = pauliMat 1 ∨ ρ = -pauliMat 1) ∧
      (blochZ ρ ≠ 0 → ρ = pauliMat 2 ∨ ρ = -pauliMat 2) := by
  obtain ⟨hH, htr, hsq⟩ := hρ
  have hn := bloch_norm hH htr hsq
  have he := eq_bloch hH htr
  set a := blochX ρ
  set b := blochY ρ
  set c := blochZ ρ
  have sq0 : ∀ r : ℝ, r ^ 2 = 0 → r = 0 := fun r h => pow_eq_zero_iff (n := 2) two_ne_zero |>.1 h
  have pm : ∀ r : ℝ, r ^ 2 = 1 → r = 1 ∨ r = -1 := fun r h => by
    have h' : (r - 1) * (r + 1) = 0 := by ring_nf; linarith
    rcases mul_eq_zero.1 h' with h' | h'
    exacts [Or.inl (by linarith), Or.inr (by linarith)]
  refine ⟨fun ha => ?_, fun hb => ?_, fun hc => ?_⟩
  · have hb : b = 0 := sq0 _ ((mul_eq_zero.1 hxy).resolve_left (pow_ne_zero 2 ha))
    have hc : c = 0 := sq0 _ ((mul_eq_zero.1 hxz).resolve_left (pow_ne_zero 2 ha))
    rw [hb, hc] at he
    rcases pm a (by rw [hb, hc] at hn; linarith) with h | h <;> rw [h] at he
    · left; rw [he]; simp [pauliMat, sigmaX]
    · right; rw [he]; simp [pauliMat, sigmaX]
  · have ha : a = 0 := sq0 _ ((mul_eq_zero.1 hxy).resolve_right (pow_ne_zero 2 hb))
    have hc : c = 0 := sq0 _ ((mul_eq_zero.1 hyz).resolve_left (pow_ne_zero 2 hb))
    rw [ha, hc] at he
    rcases pm b (by rw [ha, hc] at hn; linarith) with h | h <;> rw [h] at he
    · right; rw [he]; simp [pauliMat, sigmaY]
    · left; rw [he]; simp [pauliMat, sigmaY]
  · have ha : a = 0 := sq0 _ ((mul_eq_zero.1 hxz).resolve_right (pow_ne_zero 2 hc))
    have hb : b = 0 := sq0 _ ((mul_eq_zero.1 hyz).resolve_right (pow_ne_zero 2 hc))
    rw [ha, hb] at he
    rcases pm c (by rw [ha, hb] at hn; linarith) with h | h <;> rw [h] at he
    · left; rw [he]; simp [pauliMat, sigmaZ]
    · right; rw [he]; simp [pauliMat, sigmaZ]

/-- **The product reflections that fix the `[[4, 2, 2]]` code.** If a product of four one-qubit
reflections fixes every vector of the code space, then all four are, up to signs, the same
Pauli matrix. -/
theorem eq_pauliMat_of_fix_code422 (r : Fin 4 → Matrix F2 F2 ℂ) (hr : ∀ q, IsReflection (r q))
    (hfix : ∀ ψ ∈ Code422.code.codeSpace, piKron r *ᵥ ψ = ψ) :
    ∃ i : Fin 3, ∀ q, r q = pauliMat i ∨ r q = -pauliMat i := by
  set Pr := Code422.code.codeSpace.projMatrix
  have hHPr : piKron r * Pr = Pr := by
    refine Matrix.mulVecLin_injective (LinearMap.ext fun ψ => ?_)
    simp only [Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec]
    exact hfix _ (Submodule.projMatrix_mulVec_mem _ ψ)
  have hsum : ∑ P ∈ stabFinset Code422.code, (piKron r * Pauli.toMatrix P).trace =
      ∑ P ∈ stabFinset Code422.code, (1 * Pauli.toMatrix P).trace := by
    have h1 := trace_mul_projMatrix Code422.code (piKron r)
    have h2 := trace_mul_projMatrix Code422.code 1
    rw [hHPr, ← Matrix.one_mul Pr, h2] at h1
    have hN : (Nat.card Code422.code : ℂ)⁻¹ ≠ 0 := by
      rw [StabCode.card_eq]; simp
    exact (mul_left_cancel₀ hN h1).symm
  simp only [sum_stabFinset_code422, toMatrix_uniformPauli, piKron_mul, trace_piKron,
    Matrix.one_mul] at hsum
  have hb := fun q => trace_mul_xzMat (hr q).1 (hr q).2.1
  simp only [xzMat_zero_zero, Matrix.mul_one, (hr _).2.1, trace_xzMat, (hb _).1, (hb _).2.1,
    (hb _).2.2, Fin.prod_univ_four] at hsum
  set X := fun q => blochX (r q)
  set Y := fun q => blochY (r q)
  set Z := fun q => blochZ (r q)
  have hI : Complex.I ^ 4 = 1 := Complex.I_pow_four
  have key : ((∏ q, X q + ∏ q, Y q + ∏ q, Z q : ℝ) : ℂ) = 1 := by
    simp only [Fin.prod_univ_four, Matrix.trace_one] at hsum ⊢
    norm_num at hsum
    push_cast
    linear_combination (1 / 16 : ℂ) * hsum - (Y 0 * Y 1 * Y 2 * Y 3 : ℂ) * hI
  have hs : ∏ q, X q + ∏ q, Y q + ∏ q, Z q = 1 := by exact_mod_cast key
  have hm := amgm_four (A := Finset.univ) (by simp) X Y Z
    (fun q _ => bloch_norm (hr q).1 (hr q).2.1 (hr q).2.2) (by simpa using hs)
  have F := fun q => eq_pauliMat_of_bloch_ne_zero (hr q) (hm q (Finset.mem_univ _)).1
    (hm q (Finset.mem_univ _)).2.1 (hm q (Finset.mem_univ _)).2.2
  by_cases hX : ∏ q, X q = 0
  · by_cases hY : ∏ q, Y q = 0
    · have hZ : ∏ q, Z q ≠ 0 := by rw [hX, hY] at hs; linarith
      exact ⟨2, fun q => (F q).2.2 (Finset.prod_ne_zero_iff.1 hZ q (Finset.mem_univ _))⟩
    · exact ⟨1, fun q => (F q).2.1 (Finset.prod_ne_zero_iff.1 hY q (Finset.mem_univ _))⟩
  · exact ⟨0, fun q => (F q).1 (Finset.prod_ne_zero_iff.1 hX q (Finset.mem_univ _))⟩


end Code442
