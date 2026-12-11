/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Clifford.Matrix.Group

/-!
# The Clifford group modulo phases and modulo Pauli operators

The two homomorphisms `Clifford.conjAut : Clifford ι →* PauliAut ι` and
`Clifford.toSymplectic : Clifford ι →* Matrix.symplecticGroup ι F2` are surjective, and their
kernels are the phases and the Pauli operators times phases:

* `conjAut` is surjective (Procedure 6.1 and Theorem 6.3), with kernel the group of phases
  (Theorem 6.1, `Clifford.mem_ker_conjAut`), so `PauliAut ι` is the Clifford group modulo
  phases, the group `Ĉ_n` of Definition 6.2;
* the kernel of `toSymplectic` consists of the Pauli operators times phases (Proposition 6.2),
  and `toSymplectic` is surjective, so the quotient `Č_n` of Definition 6.2 is `Sp(2n, Z_2)`
  (Theorem 6.3).

Qudits: the surjectivity statement is specific to the qubit relations.

Source: Gottesman, Sections 6.1.3 and 6.1.4.

## Main definitions

* `Clifford.quotientEquivPauliAut`, `Clifford.quotientEquivSymplectic`: the groups `Ĉ_n` and
  `Č_n` of Definition 6.2 as `PauliAut ι` and `Sp(2n, Z_2)`.

## Main statements

* `Clifford.exists_unitary_of_hom`: Procedure 6.1.
* `Clifford.conjAut_surjective`, `Clifford.exists_of_tableau`,
  `Clifford.toSymplectic_surjective`: Theorem 6.3.
* `Clifford.mem_ker_toSymplectic`, `Clifford.exists_smul_toMatrix_of_conj_eq_or_neg`:
  Proposition 6.2.
-/

open Matrix

namespace Clifford

open Pauli

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Every homomorphism from the Pauli group to the unitary group of the register that sends
the phase `i` to the scalar `i` is the standard representation conjugated by a unitary
(Gottesman, Procedure 6.1, pp. 91-92: the matrix `U` with columns `X̄(b) |ψ₀⟩` performs the map
`M` under conjugation).

**Book erratum:** the procedure asks for a group homomorphism `M` from the Pauli group to the
unitary group whose values on the generators have the commutation relations (6.31). It must
also be required that `M (iI) = iI`: the homomorphism `P ↦ conj(P)`, entrywise complex
conjugation, satisfies all the stated conditions, and it is not conjugation by any unitary
(conjugation fixes `iI`). The commutation relations then follow from `M` being a homomorphism.
Also, the proof uses that the projection onto the common `+1` eigenspace of the `M (Z_j)` has
rank one, which the book does not justify. -/
theorem exists_unitary_of_hom (M : Pauli ι →* Matrix.unitaryGroup (ι → F2) ℂ)
    (hM : ((M (scalar 1) : Matrix.unitaryGroup (ι → F2) ℂ) : Matrix (ι → F2) (ι → F2) ℂ) =
      Complex.I • 1) :
    ∃ U : Matrix.unitaryGroup (ι → F2) ℂ, ∀ P, M P = U * toUnitary P * U⁻¹ := by
  let m : Pauli ι →* Matrix (ι → F2) (ι → F2) ℂ :=
    { toFun := fun P => (M P : Matrix (ι → F2) (ι → F2) ℂ)
      map_one' := congrArg Subtype.val M.map_one
      map_mul' := fun P Q => congrArg Subtype.val (M.map_mul P Q) }
  have hm_conj : ∀ P, (m P)ᴴ = m P⁻¹ := fun P => by
    change (M P : Matrix (ι → F2) (ι → F2) ℂ)ᴴ = (M P⁻¹ : Matrix (ι → F2) (ι → F2) ℂ)
    rw [map_inv, ← Matrix.star_eq_conjTranspose]
    rfl
  have hm_s1 : m (scalar 1) = Complex.I • 1 := hM
  have hm_s2 : m (scalar 2) = -1 := by
    have h2 : (scalar 2 : Pauli ι) = scalar 1 * scalar 1 := by
      rw [← GenPauli.scalar_add]; rfl
    rw [h2, map_mul, hm_s1, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
      Complex.I_mul_I, neg_one_smul]
  have hm_neg : ∀ P, m (-P) = -m P := fun P => by
    rw [GenPauli.neg_eq_scalar_mul, map_mul, hm_s2, Matrix.neg_mul, Matrix.one_mul]
  have hm_ofZ_trace : ∀ b : ι → F2, b ≠ 0 → (m (ofZ b)).trace = 0 := by
    intro b hb
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hb
    have hbj : b j = 1 := F2.eq_one_of_ne_zero hj
    have hanti : (X j * ofZ b * X j : Pauli ι) = -ofZ b := by
      have hzx : (ofZ b * X j : Pauli ι) = -(X j * ofZ b) := by
        rw [GenPauli.X_def, GenPauli.ofZ_mul_ofX, dotProduct_single, mul_one, hbj,
          F2.toPhase_one, ← GenPauli.neg_eq_scalar_mul]
      rw [mul_assoc, hzx, mul_neg, ← mul_assoc, Pauli.X_mul_X, one_mul]
    have htr : (m (ofZ b)).trace = -(m (ofZ b)).trace := by
      calc (m (ofZ b)).trace
          = (m (X j * X j) * m (ofZ b)).trace := by rw [Pauli.X_mul_X, map_one, Matrix.one_mul]
        _ = (m (X j) * (m (X j) * m (ofZ b))).trace := by rw [map_mul, Matrix.mul_assoc]
        _ = (m (X j) * m (ofZ b) * m (X j)).trace := by rw [Matrix.trace_mul_comm]
        _ = (m (X j * ofZ b * X j)).trace := by rw [map_mul, map_mul]
        _ = -(m (ofZ b)).trace := by rw [hanti, hm_neg, Matrix.trace_neg]
    have h2 : (2 : ℂ) * (m (ofZ b)).trace = 0 := by
      rw [two_mul, ← eq_neg_iff_add_eq_zero]
      exact htr
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  set S : Matrix (ι → F2) (ι → F2) ℂ := ∑ b : ι → F2, m (ofZ b)
  have hS_trace : S.trace = (Fintype.card (ι → F2) : ℂ) := by
    rw [Matrix.trace_sum, Finset.sum_eq_single (0 : ι → F2)]
    · rw [GenPauli.ofZ_zero, map_one, Matrix.trace_one]
    · intro b _ hb
      exact hm_ofZ_trace b hb
    · intro h
      exact absurd (Finset.mem_univ 0) h
  have hS_ne : S ≠ 0 := by
    intro h0
    rw [h0, Matrix.trace_zero] at hS_trace
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero hS_trace.symm
  have hS_entry : ∃ r₀ s₀ : ι → F2, S r₀ s₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hS_ne (Matrix.ext h)
  obtain ⟨r₀, s₀, hS0⟩ := hS_entry
  let v : (ι → F2) → ℂ := fun t => S t s₀
  have hZ_mul_S : ∀ j : ι, m (Z j) * S = S := by
    intro j
    rw [Matrix.mul_sum]
    have hsum : ∀ b : ι → F2, m (Z j) * m (ofZ b) = m (ofZ (Pi.single j 1 + b)) := fun b => by
      rw [← map_mul, GenPauli.Z_def, ← GenPauli.ofZ_add]
    simp_rw [hsum]
    exact Equiv.sum_comp (Equiv.addLeft (Pi.single j 1)) (fun b => m (ofZ b))
  have hZ_mulVec_v : ∀ j : ι, m (Z j) *ᵥ v = v := by
    intro j
    have hv : v = S *ᵥ Pi.single s₀ 1 := by
      ext t; simp [v]
    rw [hv, Matrix.mulVec_mulVec, hZ_mul_S j]
  let N : ℝ := ∑ t : ι → F2, Complex.normSq (v t)
  have hN_pos : 0 < N := by
    refine lt_of_lt_of_le (Complex.normSq_pos.mpr hS0) ?_
    exact Finset.single_le_sum (fun t _ => Complex.normSq_nonneg (v t)) (Finset.mem_univ r₀)
  let α : ℝ := Real.sqrt N
  have hα_ne : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hN_pos)
  let ψ₀ : (ι → F2) → ℂ := ((α : ℂ)⁻¹) • v
  have hZ_ψ₀ : ∀ j : ι, m (Z j) *ᵥ ψ₀ = ψ₀ := fun j => by
    simp only [ψ₀, Matrix.mulVec_smul, hZ_mulVec_v j]
  have hψ₀_norm : star ψ₀ ⬝ᵥ ψ₀ = 1 := by
    have hv_dot : star v ⬝ᵥ v = (N : ℂ) := by
      simp only [dotProduct, Pi.star_apply, N, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Complex.star_def, mul_comm, Complex.mul_conj]
    have hα_sq : (α : ℂ) * (α : ℂ) = (N : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hN_pos.le]
    have hstar : star ψ₀ = ((α : ℂ)⁻¹) • star v := by
      ext t
      simp [ψ₀]
    rw [hstar, smul_dotProduct, dotProduct_smul, hv_dot, smul_eq_mul, smul_eq_mul, ← hα_sq]
    field_simp [hα_ne]
  let U : Matrix (ι → F2) (ι → F2) ℂ := Matrix.of fun t b => (m (ofX b) *ᵥ ψ₀) t
  have hdot_mulVec : ∀ (A : Matrix (ι → F2) (ι → F2) ℂ) (x y : (ι → F2) → ℂ),
      star (A *ᵥ x) ⬝ᵥ y = star x ⬝ᵥ (Aᴴ *ᵥ y) := fun A x y => by
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec]
  have hU_mem : U ∈ Matrix.unitaryGroup (ι → F2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    ext a b
    have hentry : (Uᴴ * U) a b = star ψ₀ ⬝ᵥ (m (ofX (a + b)) *ᵥ ψ₀) := by
      have h1 : (Uᴴ * U) a b = star (m (ofX a) *ᵥ ψ₀) ⬝ᵥ (m (ofX b) *ᵥ ψ₀) := by
        simp [Matrix.mul_apply, dotProduct, U, Matrix.conjTranspose_apply]
      rw [h1, hdot_mulVec, Matrix.mulVec_mulVec, hm_conj, GenPauli.ofX_inv,
        show -a = a from funext fun j => F2.neg_eq (a j), ← map_mul, ← GenPauli.ofX_add]
    rw [hentry, Matrix.one_apply]
    split_ifs with hab
    · subst hab
      rw [F2.vec_add_self, GenPauli.ofX_zero, map_one, Matrix.one_mulVec, hψ₀_norm]
    · have hne : a + b ≠ 0 := by
        intro h0
        apply hab
        calc a = a + (b + b) := by rw [F2.vec_add_self, add_zero]
          _ = (a + b) + b := by rw [add_assoc]
          _ = b := by rw [h0, zero_add]
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
      have hj1 : (a + b) j = 1 := F2.eq_one_of_ne_zero hj
      have hanti : (Z j * ofX (a + b) * Z j : Pauli ι) = -ofX (a + b) := by
        have hzx : (Z j * ofX (a + b) : Pauli ι) = -(ofX (a + b) * Z j) := by
          rw [GenPauli.Z_def, GenPauli.ofZ_mul_ofX, single_dotProduct, one_mul, hj1,
            F2.toPhase_one, ← GenPauli.neg_eq_scalar_mul]
        rw [hzx, neg_mul, mul_assoc, Pauli.Z_mul_Z, mul_one]
      have hZj_conj : (m (Z j))ᴴ = m (Z j) := by
        rw [hm_conj, GenPauli.isHermitian_iff.mp (Pauli.isHermitian_Z j)]
      have hneg : star ψ₀ ⬝ᵥ (m (ofX (a + b)) *ᵥ ψ₀) =
          -(star ψ₀ ⬝ᵥ (m (ofX (a + b)) *ᵥ ψ₀)) := by
        calc star ψ₀ ⬝ᵥ (m (ofX (a + b)) *ᵥ ψ₀)
            = star (m (Z j) *ᵥ ψ₀) ⬝ᵥ (m (ofX (a + b)) *ᵥ (m (Z j) *ᵥ ψ₀)) := by
              rw [hZ_ψ₀ j]
          _ = star ψ₀ ⬝ᵥ ((m (Z j))ᴴ *ᵥ (m (ofX (a + b)) *ᵥ (m (Z j) *ᵥ ψ₀))) :=
              hdot_mulVec _ _ _
          _ = star ψ₀ ⬝ᵥ (m (Z j * ofX (a + b) * Z j) *ᵥ ψ₀) := by
              rw [hZj_conj, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← map_mul, ← map_mul]
          _ = -(star ψ₀ ⬝ᵥ (m (ofX (a + b)) *ᵥ ψ₀)) := by
              rw [hanti, hm_neg, Matrix.neg_mulVec, dotProduct_neg]
      have h2 : (2 : ℂ) * (star ψ₀ ⬝ᵥ (m (ofX (a + b)) *ᵥ ψ₀)) = 0 := by
        rw [two_mul, ← eq_neg_iff_add_eq_zero]
        exact hneg
      exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  have hmul_U : ∀ (A : Matrix (ι → F2) (ι → F2) ℂ) (t b : ι → F2),
      (A * U) t b = ((A * m (ofX b)) *ᵥ ψ₀) t := fun A t b => by
    rw [← Matrix.mulVec_mulVec]
    rfl
  let U' : Matrix.unitaryGroup (ι → F2) ℂ := ⟨U, hU_mem⟩
  have hconj_eq : ∀ P : Pauli ι, m P * U = U * toMatrix P →
      M P = (MulAut.conj U') (toUnitary P) := by
    intro P hP
    apply Subtype.ext
    change m P = U * toMatrix P * Uᴴ
    rw [← hP, Matrix.mul_assoc, mul_conjTranspose_self U', Matrix.mul_one]
  have hhom : M = ((MulAut.conj U').toMonoidHom).comp toUnitary := by
    refine Pauli.hom_ext ?_ (fun j => ?_) (fun j => ?_)
    · apply hconj_eq
      rw [hm_s1, toMatrix_scalar, show (1 : ZMod 4).val = 1 from rfl, pow_one,
        Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one]
    · apply hconj_eq
      ext t b
      have hXb : (X j * ofX b : Pauli ι) = ofX (b + Pi.single j 1) := by
        rw [GenPauli.X_def, ← GenPauli.ofX_add, add_comm]
      rw [hmul_U, ← map_mul, hXb, Matrix.mul_apply]
      simp [toMatrix_X_apply, U]
    · apply hconj_eq
      ext t b
      have hsign : m (scalar (F2.toPhase (b j))) = ((-1 : ℂ) ^ (b j).val) • 1 := by
        rcases F2.eq_zero_or_eq_one (b j) with hb | hb <;> rw [hb]
        · simp [show (0 : ZMod 2).val = 0 from rfl]
        · simp [hm_s2, show (1 : ZMod 2).val = 1 from rfl]
      rw [hmul_U, ← map_mul, GenPauli.Z_def, GenPauli.ofZ_mul_ofX, single_dotProduct, one_mul,
        map_mul, map_mul, hsign, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mulVec,
        ← Matrix.mulVec_mulVec, ← GenPauli.Z_def, hZ_ψ₀ j, Pi.smul_apply, smul_eq_mul,
        Matrix.mul_apply]
      simp [toMatrix_Z_apply, U, mul_comm]
  exact ⟨U', fun P => DFunLike.congr_fun hhom P⟩

/-- Every phase-fixing automorphism of the Pauli group is conjugation by a Clifford unitary
(Gottesman, Theorem 6.3, p. 93, with Procedure 6.1). Together with `mem_ker_conjAut` this
identifies `PauliAut ι` with the Clifford group modulo phases. -/
theorem conjAut_surjective : Function.Surjective (conjAut (ι := ι)) := by
  intro φ
  let M : Pauli ι →* Matrix.unitaryGroup (ι → F2) ℂ :=
    toUnitary.comp (PauliAut.toMulAut φ).toMonoidHom
  have hM : ((M (scalar 1) : Matrix.unitaryGroup (ι → F2) ℂ) : Matrix (ι → F2) (ι → F2) ℂ) =
      Complex.I • 1 := by
    change toMatrix (φ (scalar 1)) = Complex.I • 1
    rw [PauliAut.apply_scalar, toMatrix_scalar, show (1 : ZMod 4).val = 1 from rfl, pow_one]
  obtain ⟨U, hU⟩ := exists_unitary_of_hom M hM
  have hmul : ∀ P : Pauli ι,
      (U : Matrix (ι → F2) (ι → F2) ℂ) * toMatrix P =
        toMatrix (φ P) * (U : Matrix (ι → F2) (ι → F2) ℂ) := fun P => by
    have hP : M P * U = U * toUnitary P := by
      rw [hU P, inv_mul_cancel_right]
    exact (congrArg Subtype.val hP).symm
  obtain ⟨hC, hconj⟩ := exists_conjAut_eq_of_forall_mul_eq U.property φ hmul
  exact ⟨⟨U, hC⟩, hconj⟩

/-- The Clifford group modulo phases is the group of phase-fixing automorphisms of the Pauli
group (Gottesman, Definition 6.2, p. 88: the group `Ĉ_n`; the kernel is the group of phases by
`Clifford.mem_ker_conjAut`). -/
noncomputable def quotientEquivPauliAut : Clifford ι ⧸ (conjAut (ι := ι)).ker ≃* PauliAut ι :=
  QuotientGroup.quotientKerEquivOfSurjective conjAut conjAut_surjective

/-- For every assignment `X_j ↦ xImg j`, `Z_j ↦ zImg j` of Hermitian Pauli operators with the
commutation relations of the generators, there is a Clifford unitary that performs it under
conjugation (Gottesman, Theorem 6.3, p. 93, second form). It is unique up to a phase by
`Clifford.exists_smul_eq_of_forall_conj_eq`, since the `X_j` and `Z_j` generate the Pauli group
together with the phases.

**Book erratum:** the images must be Hermitian; see `Tableau`. -/
theorem exists_of_tableau (T : Tableau ι) :
    ∃ U : Clifford ι, (∀ j, conjAut U (X j) = T.xImg j) ∧ ∀ j, conjAut U (Z j) = T.zImg j := by
  obtain ⟨U, hU⟩ := conjAut_surjective T.toPauliAut
  exact ⟨U, fun j => by rw [hU, T.toPauliAut_X], fun j => by rw [hU, T.toPauliAut_Z]⟩

/-- Every binary symplectic matrix is the matrix of a Clifford unitary (Gottesman, Theorem 6.3,
p. 93). -/
theorem toSymplectic_surjective : Function.Surjective (toSymplectic (ι := ι)) :=
  PauliAut.toSymplectic_surjective.comp conjAut_surjective

/-- The Clifford unitaries with trivial symplectic matrix are the Pauli matrices times phases
(Gottesman, Proposition 6.2, p. 93, and eq. (6.4): the subgroup by which `Ĉ_n` is divided to
get `Č_n`). -/
theorem mem_ker_toSymplectic {U : Clifford ι} :
    U ∈ (toSymplectic (ι := ι)).ker ↔ ∃ (c : ℂ) (Q : Pauli ι),
      ((U : Matrix.unitaryGroup (ι → F2) ℂ) : Matrix (ι → F2) (ι → F2) ℂ) = c • toMatrix Q := by
  constructor
  · intro hU
    have hmem : conjAut U ∈ (PauliAut.toSymplectic (ι := ι)).ker := hU
    rw [PauliAut.ker_toSymplectic, MonoidHom.mem_range] at hmem
    obtain ⟨Q, hQ⟩ := hmem
    have hker : (ofPauli Q)⁻¹ * U ∈ (conjAut (ι := ι)).ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, conjAut_ofPauli, hQ, inv_mul_cancel]
    obtain ⟨c, hc⟩ := mem_ker_conjAut.mp hker
    refine ⟨c, Q, ?_⟩
    have hprod : ofPauli Q * ((ofPauli Q)⁻¹ * U) = U := mul_inv_cancel_left (ofPauli Q) U
    have hmat := congrArg (fun V : Clifford ι =>
      ((V : Matrix.unitaryGroup (ι → F2) ℂ) : Matrix (ι → F2) (ι → F2) ℂ)) hprod.symm
    change ((U : Matrix.unitaryGroup (ι → F2) ℂ) : Matrix (ι → F2) (ι → F2) ℂ) =
      toMatrix Q * ((((ofPauli Q)⁻¹ * U : Clifford ι) : Matrix.unitaryGroup (ι → F2) ℂ) :
        Matrix (ι → F2) (ι → F2) ℂ) at hmat
    rw [hmat, hc, Matrix.mul_smul, Matrix.mul_one]
  · rintro ⟨c, Q, hU⟩
    have hc : star c * c = 1 := by
      have h1 := conjTranspose_mul_self (U : Matrix.unitaryGroup (ι → F2) ℂ)
      rw [hU, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        conjTranspose_toMatrix, ← map_mul, inv_mul_cancel, map_one] at h1
      simpa using congrFun (congrFun h1 0) 0
    have hconj : conjAut U = PauliAut.inner Q := by
      refine PauliAut.ext fun P => toMatrix_injective ?_
      rw [toMatrix_conjAut, hU, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.smul_mul, smul_smul, hc, one_smul, conjTranspose_toMatrix, PauliAut.inner_apply,
        map_mul, map_mul]
    have hmem : conjAut U ∈ (PauliAut.toSymplectic (ι := ι)).ker := by
      rw [PauliAut.ker_toSymplectic, MonoidHom.mem_range]
      exact ⟨Q, hconj.symm⟩
    exact hmem

/-- The Clifford group modulo phases and Pauli operators is the binary symplectic group
(Gottesman, Theorem 6.3, p. 93: `Č_n ≅ Sp(2n, Z_2)`; the kernel is described by
`Clifford.mem_ker_toSymplectic`). -/
noncomputable def quotientEquivSymplectic :
    Clifford ι ⧸ (toSymplectic (ι := ι)).ker ≃* Matrix.symplecticGroup ι F2 :=
  QuotientGroup.quotientKerEquivOfSurjective toSymplectic toSymplectic_surjective

/-- A unitary that conjugates every Pauli matrix `P` to `P` or `-P` is a Pauli matrix times a
phase (Gottesman, Proposition 6.2, p. 93). -/
theorem exists_smul_toMatrix_of_conj_eq_or_neg {U : Matrix (ι → F2) (ι → F2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (ι → F2) ℂ)
    (h : ∀ P : Pauli ι, U * toMatrix P * Uᴴ = toMatrix P ∨ U * toMatrix P * Uᴴ = -toMatrix P) :
    ∃ (c : ℂ) (Q : Pauli ι), U = c • toMatrix Q := by
  have hC : (⟨U, hU⟩ : Matrix.unitaryGroup (ι → F2) ℂ) ∈ Clifford ι := by
    refine mem_iff.mpr fun P => ?_
    rcases h P with hP | hP
    · exact ⟨P, hP⟩
    · exact ⟨-P, by rw [toMatrix_neg]; exact hP⟩
  let W : Clifford ι := ⟨⟨U, hU⟩, hC⟩
  have hker : W ∈ (toSymplectic (ι := ι)).ker := by
    rw [MonoidHom.mem_ker, toSymplectic, MonoidHom.comp_apply, PauliAut.toSymplectic_eq_one_iff]
    intro P
    rcases h P with hP | hP
    · have hEq : conjAut W P = P := toMatrix_injective ((toMatrix_conjAut W P).trans hP)
      rw [hEq]
    · have hEq : conjAut W P = -P :=
        toMatrix_injective ((toMatrix_conjAut W P).trans (hP.trans (toMatrix_neg P).symm))
      rw [hEq, GenPauli.toSymp_neg]
  exact mem_ker_toSymplectic.mp hker
end Clifford
