/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.TransversalInstances

/-!
# Global phases, transversal Hadamard and transversal measurement on CSS codes

Complements to `FTQCLean.FT.Transversal` following Part 3, §2 of Trivedi's notes.

1. **Global phases are Clifford.** Every unitary scalar matrix, in particular `e^{iθ} I`, lies
   in the Clifford group (remark (1) after Definition 2.1).
2. **Transversal Hadamard on a self-dual CSS code with `k = 1`.** Writing `C_X = C_Z = C^⊥`, every
   logical vector `e ∈ C \ C^⊥` satisfies `eᵀe = 1`, so that `X̄ = X^e` and `Z̄ = Z^e` anticommute
   and form a logical frame, which `H^{⊗n}` exchanges: `H^{⊗n}` acts as the logical Hadamard.
3. **`H^{⊗4}` on the `[[4, 2, 2]]` code** exchanges `X̄₁ ↔ Z̄₂` and `X̄₂ ↔ Z̄₁`: it is the logical
   Hadamard on both qubits followed by the logical swap.
4. **Transversal measurement of logical `Z` on a CSS code.** The logical basis states
   `|u + C_X⟩` are supported on the coset `u + C_X`, distinct cosets have disjoint supports, every
   state of the code space is supported on `C_Z^⊥`, and on a measured string `b` in the support of
   `|u + C_X⟩` every logical `Z^z` (`z ∈ C_X^⊥`) takes the value `z · b = z · u`: the logical
   outcome is computed from `b` by classical post-processing.

Notation. The notes write a CSS code from classical codes `C_x`, `C_z` with stabilizers
`X^{h_x}`, `h_x ∈ C_x^⊥`, and `Z^{h_z}`, `h_z ∈ C_z^⊥`; in the library, `C.C_X = C_x^⊥` and
`C.C_Z = C_z^⊥` are the stabilizer codes themselves. For a self-dual code the notes' `C` is
`C.C_X.dual`.

Source: R. Trivedi, NAT3045 lecture notes (2026), Part 3, §2 (Definition 2.1 and remark (1)),
§2.1 (transversal measurement, transversal Hadamard, the `[[4, 2, 2]]` example).

## Main definitions

* `Clifford.scalarUnitary c`, `Clifford.globalPhase θ`: the unitaries `c I` and `e^{iθ} I`.
* `CSSCode.IsSelfDual.logicalFrameOfVec`: the logical frame `(X^e, Z^e)` of a self-dual CSS code
  with one logical qubit.

## Main statements

* `Clifford.scalarUnitary_mem`, `Clifford.globalPhase_mem`: global phases are Clifford.
* `CSSCode.IsSelfDual.dotProduct_self_eq_one`, `CSSCode.IsSelfDual.exists_logicalVec`:
  `eᵀe = 1`.
* `CSSCode.IsSelfDual.transversalH_xbar`, `CSSCode.IsSelfDual.transversalH_zbar`: transversal
  `H` is the logical `H`.
* `Code422.transversalH_logicalX`, `Code422.transversalH_logicalZ`: `H^{⊗4} = SWAP_L ∘ (H ⊗ H)_L`.
* `CSSCode.cosetState_apply_ne_zero_iff`, `CSSCode.eq_zero_of_mem_codeSpace`,
  `CSSCode.dotProduct_eq_of_cosetState_apply_ne_zero`: transversal `Z` measurement.
-/

open Matrix

/-! ### Global phases -/

namespace Clifford

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The scalar unitary `c I` for a complex number `c` of modulus one. -/
noncomputable def scalarUnitary {c : ℂ} (hc : star c * c = 1) :
    Matrix.unitaryGroup (ι → F2) ℂ :=
  ⟨c • 1, by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, conjTranspose_smul,
      conjTranspose_one, smul_mul_smul_comm, Matrix.one_mul, mul_comm, hc, one_smul]⟩

@[simp] theorem coe_scalarUnitary {c : ℂ} (hc : star c * c = 1) :
    ((scalarUnitary hc : Matrix.unitaryGroup (ι → F2) ℂ) : Matrix (ι → F2) (ι → F2) ℂ) = c • 1 :=
  rfl

/-- Every unitary scalar matrix is a Clifford unitary: it conjugates each Pauli matrix to itself
(Trivedi, NAT3045 (2026), Part 3, §2, remark (1) after Definition 2.1). -/
theorem scalarUnitary_mem {c : ℂ} (hc : star c * c = 1) :
    scalarUnitary (ι := ι) hc ∈ Clifford ι := by
  refine mem_iff.2 fun P => ⟨P, ?_⟩
  rw [coe_scalarUnitary, conjTranspose_smul, conjTranspose_one, Matrix.smul_mul, Matrix.one_mul,
    Matrix.mul_smul, Matrix.mul_one, smul_smul, hc, one_smul]

private theorem star_exp_mul_exp (θ : ℝ) :
    star (Complex.exp (θ * Complex.I)) * Complex.exp (θ * Complex.I) = 1 := by
  rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  simp [Complex.conj_ofReal, Complex.conj_I]

/-- The global phase `e^{iθ} I`. -/
noncomputable def globalPhase (θ : ℝ) : Matrix.unitaryGroup (ι → F2) ℂ :=
  scalarUnitary (star_exp_mul_exp θ)

/-- **`e^{iθ} I` is a Clifford unitary** for every `θ` (Trivedi, NAT3045 (2026), Part 3, §2,
remark (1) after Definition 2.1). -/
theorem globalPhase_mem (θ : ℝ) : globalPhase (ι := ι) θ ∈ Clifford ι :=
  scalarUnitary_mem _

end Clifford

/-! ### Transversal Hadamard on self-dual CSS codes with one logical qubit -/

namespace CSSCode

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- For a self-dual CSS code the dimensions satisfy `dim C_X^⊥ = dim C_X + k`. -/
theorem IsSelfDual.finrank_dual {C : CSSCode ι} (hSD : C.IsSelfDual) :
    Module.finrank F2 C.C_X.dual = Module.finrank F2 C.C_X + C.toStabCode.numLogical := by
  have h1 := C.numLogical_toStabCode_add
  have h2 := LinearCode.finrank_dual_add_finrank C.C_X
  rw [← hSD] at h1
  omega

omit [DecidableEq ι] in
/-- **`eᵀe = 1`.** For a self-dual CSS code with one logical qubit, every vector `e ∈ C_X^⊥`
outside `C_X` has odd weight: `e · e = 1` (Trivedi, NAT3045 (2026), Part 3, §2.1, transversal
Hadamard, the argument that `eᵀe = 1` for `[[n, 1, d]]` codes). -/
theorem IsSelfDual.dotProduct_self_eq_one {C : CSSCode ι} (hSD : C.IsSelfDual)
    (hk : C.toStabCode.numLogical = 1) {e : ι → F2} (he : e ∈ C.C_X.dual) (he' : e ∉ C.C_X) :
    e ⬝ᵥ e = 1 := by
  by_contra hee
  have hee : e ⬝ᵥ e = 0 := by
    rcases F2.eq_zero_or_eq_one (e ⬝ᵥ e) with h | h
    · exact h
    · exact absurd h hee
  -- `C_X ⊔ span {e}` has dimension `dim C_X + 1 = dim C_X^⊥`, hence equals `C_X^⊥`.
  have hle : C.C_X ⊔ Submodule.span F2 {e} ≤ C.C_X.dual :=
    sup_le hSD.isWeaklySelfDual_C_X ((Submodule.span_singleton_le_iff_mem _ _).2 he)
  have hdim : Module.finrank F2 ↥(C.C_X ⊔ Submodule.span F2 {e}) =
      Module.finrank F2 C.C_X + 1 := by
    have hdisj : C.C_X ⊓ Submodule.span F2 {e} = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      obtain ⟨hx1, hx2⟩ := Submodule.mem_inf.1 hx
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx2
      rcases F2.eq_zero_or_eq_one c with rfl | rfl
      · simp
      · exact absurd (by simpa using hx1) he'
    have he0 : e ≠ 0 := fun h => he' (h ▸ C.C_X.zero_mem)
    have := Submodule.finrank_sup_add_finrank_inf_eq C.C_X (Submodule.span F2 {e})
    rw [hdisj, finrank_bot, finrank_span_singleton he0] at this
    omega
  have heq : C.C_X ⊔ Submodule.span F2 {e} = C.C_X.dual :=
    Submodule.eq_of_le_of_finrank_eq hle (by rw [hdim, hSD.finrank_dual, hk])
  -- Then `e` is orthogonal to all of `C_X^⊥`, so `e ∈ C_X`.
  refine he' ?_
  rw [← LinearCode.dual_dual C.C_X, LinearCode.mem_dual]
  intro x hx
  rw [← heq] at hx
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hx
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
  rw [add_dotProduct, smul_dotProduct, hee, smul_zero, add_zero,
    LinearCode.mem_dual.1 he y hy]

omit [DecidableEq ι] in
/-- A self-dual CSS code with one logical qubit has a logical vector `e ∈ C_X^⊥ \ C_X`, and every
such vector satisfies `e · e = 1` (Trivedi, NAT3045 (2026), Part 3, §2.1). -/
theorem IsSelfDual.exists_logicalVec {C : CSSCode ι} (hSD : C.IsSelfDual)
    (hk : C.toStabCode.numLogical = 1) : ∃ e ∈ C.C_X.dual, e ∉ C.C_X ∧ e ⬝ᵥ e = 1 := by
  have hlt : C.C_X < C.C_X.dual := by
    refine lt_of_le_of_ne hSD.isWeaklySelfDual_C_X fun h => ?_
    have := hSD.finrank_dual
    rw [← h, hk] at this
    omega
  obtain ⟨e, he, he'⟩ := IsConcreteLE.exists_of_lt hlt
  exact ⟨e, he, he', hSD.dotProduct_self_eq_one hk he he'⟩

/-- The logical frame `X̄ = X^e`, `Z̄ = Z^e` of a self-dual CSS code with one logical qubit, for
any `e ∈ C_X^⊥ \ C_X` (Trivedi, NAT3045 (2026), Part 3, §2.1: "`X_L = X^e`, `Z_L = Z^e` are valid
logical Paulis, since `{X_L, Z_L} = 0`"). -/
def IsSelfDual.logicalFrameOfVec {C : CSSCode ι} (hSD : C.IsSelfDual)
    (hk : C.toStabCode.numLogical = 1) {e : ι → F2} (he : e ∈ C.C_X.dual) (he' : e ∉ C.C_X) :
    C.toStabCode.LogicalFrame (Fin 1) where
  xbar _ := Pauli.ofX e
  zbar _ := Pauli.ofZ e
  isHermitian_xbar _ := by rw [Pauli.isHermitian_iff_phase]; simp
  isHermitian_zbar _ := by rw [Pauli.isHermitian_iff_phase]; simp
  xbar_mem _ := ofX_mem_normalizer_toStabCode_iff.2 (hSD ▸ he)
  zbar_mem _ := ofZ_mem_normalizer_toStabCode_iff.2 he
  isSymplecticFamily :=
    { apply_x_x := fun _ _ => by simp [GenPauli.toSymp_ofX]
      apply_z_z := fun _ _ => by simp [GenPauli.toSymp_ofZ]
      apply_z_x_self := fun _ => by
        simp [GenPauli.toSymp_ofX, GenPauli.toSymp_ofZ, hSD.dotProduct_self_eq_one hk he he']
      apply_z_x_of_ne := fun i j h => absurd (Subsingleton.elim i j) h }
  card_eq := by rw [Fintype.card_fin, hk]

/-- **Transversal Hadamard is the logical Hadamard (`X̄ ↦ Z̄`).** For a self-dual CSS code with
one logical qubit and the frame `(X^e, Z^e)`, `H^{⊗n} X̄ H^{⊗n} = Z̄` (Trivedi, NAT3045 (2026),
Part 3, §2.1, transversal Hadamard). -/
theorem IsSelfDual.transversalH_xbar {C : CSSCode ι} (hSD : C.IsSelfDual)
    (hk : C.toStabCode.numLogical = 1) {e : ι → F2} (he : e ∈ C.C_X.dual) (he' : e ∉ C.C_X)
    (j : Fin 1) :
    PauliAut.transversalH ι ((hSD.logicalFrameOfVec hk he he').xbar j) =
      (hSD.logicalFrameOfVec hk he he').zbar j :=
  PauliAut.transversalH_ofX e

/-- **Transversal Hadamard is the logical Hadamard (`Z̄ ↦ X̄`)** (Trivedi, NAT3045 (2026),
Part 3, §2.1, transversal Hadamard). -/
theorem IsSelfDual.transversalH_zbar {C : CSSCode ι} (hSD : C.IsSelfDual)
    (hk : C.toStabCode.numLogical = 1) {e : ι → F2} (he : e ∈ C.C_X.dual) (he' : e ∉ C.C_X)
    (j : Fin 1) :
    PauliAut.transversalH ι ((hSD.logicalFrameOfVec hk he he').zbar j) =
      (hSD.logicalFrameOfVec hk he he').xbar j :=
  PauliAut.transversalH_ofZ e

/-- In matrix form: `H^{⊗n} X̄ = Z̄ H^{⊗n}` for the frame `(X^e, Z^e)`. -/
theorem IsSelfDual.transversalH_mul_toMatrix_xbar {C : CSSCode ι} (hSD : C.IsSelfDual)
    (hk : C.toStabCode.numLogical = 1) {e : ι → F2} (he : e ∈ C.C_X.dual) (he' : e ∉ C.C_X)
    (j : Fin 1) :
    Clifford.transversalH ι * Pauli.toMatrix ((hSD.logicalFrameOfVec hk he he').xbar j) =
      Pauli.toMatrix ((hSD.logicalFrameOfVec hk he he').zbar j) * Clifford.transversalH ι := by
  rw [Clifford.transversalH_mul_toMatrix, hSD.transversalH_xbar]

/-! ### Transversal measurement of logical `Z` -/

/-- The logical basis state `|u + C_X⟩` is supported exactly on the coset `u + C_X` (Trivedi,
NAT3045 (2026), Part 3, §2.1, transversal computational-basis measurement). -/
theorem cosetState_apply_ne_zero_iff (C : CSSCode ι) (u b : ι → F2) :
    C.cosetState u b ≠ 0 ↔ b - u ∈ C.C_X := by
  classical
  simp [cosetState]

/-- Coset states of distinct cosets have disjoint supports: "the codewords `|θ_c⟩` partition all
bit strings" (Trivedi, NAT3045 (2026), Part 3, §2.1). -/
theorem cosetState_apply_eq_zero_of_ne {C : CSSCode ι} {u v b : ι → F2} (huv : u - v ∉ C.C_X)
    (hu : C.cosetState u b ≠ 0) : C.cosetState v b = 0 := by
  by_contra hv
  have hu := (cosetState_apply_ne_zero_iff C u b).1 hu
  have hv := (cosetState_apply_ne_zero_iff C v b).1 hv
  exact huv (by simpa using C.C_X.sub_mem hv hu)

/-- Every state of the code space is supported on `C_Z^⊥`: the computational-basis measurement of
a code state returns a string of `C_Z^⊥` (Trivedi, NAT3045 (2026), Part 3, §2.1). -/
theorem eq_zero_of_mem_codeSpace {C : CSSCode ι} {ψ : (ι → F2) → ℂ}
    (hψ : ψ ∈ C.toStabCode.codeSpace) {b : ι → F2} (hb : b ∉ C.C_Z.dual) : ψ b = 0 := by
  rw [← span_cosetState_eq_codeSpace] at hψ
  induction hψ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u, hu, rfl⟩ := hx
    by_contra h
    have h := (cosetState_apply_ne_zero_iff C u b).1 h
    refine hb ?_
    have := C.C_Z.dual.add_mem (C.orth h) hu
    simpa using this
  | zero => rfl
  | add x y _ _ hx hy => simp [hx, hy]
  | smul a x _ hx => simp [hx]

/-- **Classical decoding of logical `Z`.** If the measured string `b` lies in the support of the
logical basis state `|u + C_X⟩`, every logical `Z` vector `z ∈ C_X^⊥` gives `z · b = z · u`, the
eigenvalue exponent of `Z^z` on `|u + C_X⟩` (`CSSCode.toMatrix_ofZ_mulVec_cosetState`): the
logical outcome is a function of `b` (Trivedi, NAT3045 (2026), Part 3, §2.1, the post-processing
`f(b)`). -/
theorem dotProduct_eq_of_cosetState_apply_ne_zero {C : CSSCode ι} {z u b : ι → F2}
    (hz : z ∈ C.C_X.dual) (hb : C.cosetState u b ≠ 0) : z ⬝ᵥ b = z ⬝ᵥ u := by
  have h := LinearCode.mem_dual.1 hz _ ((cosetState_apply_ne_zero_iff C u b).1 hb)
  rwa [dotProduct_comm, dotProduct_sub, sub_eq_zero] at h

end CSSCode

/-! ### The `[[4, 2, 2]]` code -/

namespace Code422

/-- **`H^{⊗4}` on the `[[4, 2, 2]]` code, `X̄_j ↦ Z̄_{1−j}`.** With `X̄₀ = X₀X₁`, `X̄₁ = X₀X₂`,
`Z̄₀ = Z₀Z₂`, `Z̄₁ = Z₀Z₁` (the notes' `Z_{L1} = Z₁Z₃` and `Z_{L2} = Z₂Z₃`, in one-based indices,
differ from these by the stabilizer `Z^{⊗4}`), transversal Hadamard maps `X̄_j` to `Z̄` of the
other qubit (Trivedi, NAT3045 (2026), Part 3, §2.1: `H^{⊗n} ≅ SWAP_L · H_L`). -/
theorem transversalH_logicalX (j : Fin 2) :
    PauliAut.transversalH (Fin 4) (logicalX j) = logicalZ (Equiv.swap 0 1 j) := by
  fin_cases j
  · exact PauliAut.transversalH_ofX logicalVec0
  · exact PauliAut.transversalH_ofX logicalVec1

/-- **`H^{⊗4}` on the `[[4, 2, 2]]` code, `Z̄_j ↦ X̄_{1−j}`** (Trivedi, NAT3045 (2026), Part 3,
§2.1: `H^{⊗n} ≅ SWAP_L · H_L`). -/
theorem transversalH_logicalZ (j : Fin 2) :
    PauliAut.transversalH (Fin 4) (logicalZ j) = logicalX (Equiv.swap 0 1 j) := by
  fin_cases j
  · exact PauliAut.transversalH_ofZ logicalVec1
  · exact PauliAut.transversalH_ofZ logicalVec0

end Code422
