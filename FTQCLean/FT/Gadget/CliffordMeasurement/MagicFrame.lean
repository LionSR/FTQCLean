/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Gadget.CliffordMeasurement.MagicCode
import FTQCLean.FT.Gadget.StabilizerCode.DistillationGadget

/-!
# The magic ancilla as an encoded magic state

The magic ancilla `(I ⊗ T̄_j)|Φ̄⟩` of the `T_j` gadget of Protocol 13.1 spans, with
`(I ⊗ Z̄_j T̄_j)|Φ̄⟩`, the code space of the stabilizer code `magicCode F z j` on the two blocks,
with one logical qubit and the distance of the code
(`FTQCLean.FT.Gadget.CliffordMeasurement.MagicCode`). This file chooses a frame of that code in
which the magic ancilla is the encoded state `T|+⟩`: the logical `Z` is `± I ⊗ Z̄_j` and the logical
`X` is `±` the Pauli operator `X̄_j` on both blocks. A fault-tolerant preparation of `T|+⟩` in this
code (Protocol 13.4) is then a fault-tolerant preparation of the magic ancilla.

## Main statements

* `exists_magicLogicalFrame`, `exists_magicFrame`: the frame, of least weight.
* `mem_nearSpace_magicAnc_of_isFTPrep`: a fault-tolerant preparation of `T|+⟩` in that frame with
  `s ≤ t` faults is within `s` Pauli errors of the magic ancilla.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Protocol 13.1, Section 13.5 (the state `|T⟩` of Protocol 13.4).
-/

open Matrix

namespace StabProtocol.Multi

namespace Magic133

open PauliFrame PauliFrame.ECCircuit PauliFrame.Ancilla ShorPrepared MagicPrep DistillGadget
open GateTeleportation (magicStateT)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {S : StabCode ι} {k : ℕ} {κ : Type}

/-- Scaling a state does not enlarge the states within `s` Pauli errors of it. -/
theorem nearSpace_smul_le {Q : Type*} [Fintype Q] [DecidableEq Q] (c : ℂ) (ζ : (Q → F2) → ℂ)
    (s : ℕ) : nearSpace (c • ζ) s ≤ nearSpace ζ s := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨E, hE, rfl⟩
  rw [Matrix.mulVec_smul]
  exact Submodule.smul_mem _ c (toMatrix_mulVec_mem_nearSpace hE ζ)

/-! ### The logical operators of the code of the magic ancilla -/

/-- **A Pauli operator mapping one nonzero codeword into the code space lies in the
normalizer**: an element of the stabilizer anticommuting with it would negate the image. -/
theorem mem_normalizer_of_mulVec_mem_codeSpace {P : Pauli ι} {ψ : (ι → F2) → ℂ}
    (hψ : ψ ∈ S.codeSpace) (hψ0 : ψ ≠ 0) (hP : Pauli.toMatrix P *ᵥ ψ ∈ S.codeSpace) :
    P ∈ S.normalizer := by
  refine StabCode.mem_normalizer.2 fun Q hQ => ?_
  rw [Pauli.commute_iff]
  rcases F2.eq_zero_or_eq_one (Symp.form Q.toSymp P.toSymp) with h | h
  · exact h
  · have h1 := StabCode.mem_codeSpace.1 hP Q hQ
    rw [Matrix.mulVec_mulVec, Pauli.toMatrix_mul_eq_neg_iff.2 h, Matrix.neg_mulVec,
      ← Matrix.mulVec_mulVec, StabCode.mem_codeSpace.1 hψ Q hQ, neg_eq_self] at h1
    refine absurd ?_ hψ0
    rw [← Matrix.one_mulVec ψ, ← map_one Pauli.toMatrix, ← inv_mul_cancel P, map_mul,
      ← Matrix.mulVec_mulVec, h1, Matrix.mulVec_zero]

/-- **The Pauli operator `(v, v)` without phase conjugates a vectorized operator** by any Pauli
operator `Q` of class `v`: it maps `Γ_M` to `Γ_{Q M Q†}`, whatever the phase of `Q`. -/
theorem toMatrix_pairSymp_toSymp_mulVec_vecState (Q : Pauli ι)
    (M : Matrix (ι → F2) (ι → F2) ℂ) :
    Pauli.toMatrix (GenPauli.ofSymp (pairSymp (Q.toSymp, Q.toSymp))) *ᵥ vecState M =
      vecState (Pauli.toMatrix Q * M * (Pauli.toMatrix Q)ᴴ) := by
  rw [toMatrix_pairSymp_mulVec_vecState, ← conjTranspose_toMatrix_ofSymp]
  conv_rhs => rw [GenPauli.eq_scalar_mul_ofSymp Q]
  rw [map_mul, Pauli.toMatrix_scalar, Matrix.smul_mul, Matrix.one_mul, Matrix.conjTranspose_smul]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [star_pow, Complex.star_def, Complex.conj_I, ← mul_pow, neg_mul, Complex.I_mul_I, neg_neg,
    one_pow, one_smul]

/-- **A Pauli operator `Q` placed on block `1`** (with its phase, as `i^a (0, v)`) maps the
vectorized operator `Γ_M` to `Γ_{Q M}`. -/
theorem toMatrix_scalar_mul_pairSymp_zero_mulVec_vecState (Q : Pauli ι)
    (M : Matrix (ι → F2) (ι → F2) ℂ) :
    Pauli.toMatrix (GenPauli.scalar Q.phase * GenPauli.ofSymp (pairSymp (0, Q.toSymp))) *ᵥ
      vecState M = vecState (Pauli.toMatrix Q * M) := by
  have h0 : (GenPauli.ofSymp (0 : Symp ι F2) : Pauli ι) = 1 := by
    ext1 <;> simp [GenPauli.ofSymp]
  rw [map_mul, ← Matrix.mulVec_mulVec, toMatrix_pairSymp_mulVec_vecState, h0, map_one,
    Matrix.transpose_one, Matrix.mul_one, Pauli.toMatrix_scalar, Matrix.smul_mulVec,
    Matrix.one_mulVec, ← vecState_smul]
  conv_rhs => rw [GenPauli.eq_scalar_mul_ofSymp Q]
  rw [map_mul, Pauli.toMatrix_scalar, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul]

omit [DecidableEq ι] in
/-- The Pauli operator `(v, v)` without phase on two blocks is Hermitian: it has an even number
of sites of `Y` type. -/
theorem isHermitian_ofSymp_pairSymp_self (v : Symp ι F2) :
    (GenPauli.ofSymp (pairSymp (v, v)) : Pauli (Fin 2 × ι)).IsHermitian := by
  rw [Pauli.isHermitian_iff_phase]
  have h : (GenPauli.ofSymp (pairSymp (v, v)) : Pauli (Fin 2 × ι)).z ⬝ᵥ
      (GenPauli.ofSymp (pairSymp (v, v)) : Pauli (Fin 2 × ι)).x = 0 := by
    simp only [GenPauli.ofSymp_z, GenPauli.ofSymp_x, dotProduct, Fintype.sum_prod_type,
      Fin.sum_univ_two, pairSymp, LinearMap.coe_mk, AddHom.coe_mk, Symp.x_mk, Symp.z_mk,
      Fin.isValue, ↓reduceIte, one_ne_zero]
    exact CharTwo.add_self_eq_zero _
  rw [h, map_zero, GenPauli.ofSymp_phase, add_zero]

omit [DecidableEq ι] in
/-- A Hermitian Pauli operator placed on block `1` is Hermitian. -/
theorem isHermitian_scalar_mul_pairSymp_zero {Q : Pauli ι} (hQ : Q.IsHermitian) :
    (GenPauli.scalar Q.phase * GenPauli.ofSymp (pairSymp (0, Q.toSymp)) :
      Pauli (Fin 2 × ι)).IsHermitian := by
  rw [Pauli.isHermitian_iff_phase] at hQ ⊢
  have h : (GenPauli.scalar Q.phase * GenPauli.ofSymp (pairSymp (0, Q.toSymp)) :
      Pauli (Fin 2 × ι)).z ⬝ᵥ (GenPauli.scalar Q.phase *
        GenPauli.ofSymp (pairSymp (0, Q.toSymp)) : Pauli (Fin 2 × ι)).x = Q.z ⬝ᵥ Q.x := by
    simp only [GenPauli.mul_z, GenPauli.mul_x, GenPauli.scalar_z, GenPauli.scalar_x,
      GenPauli.ofSymp_z, GenPauli.ofSymp_x, zero_add, dotProduct, Fintype.sum_prod_type,
      Fin.sum_univ_two, pairSymp, LinearMap.coe_mk, AddHom.coe_mk, Symp.x_mk, Symp.z_mk,
      Fin.isValue, ↓reduceIte, one_ne_zero, map_zero, Pi.zero_apply, zero_mul,
      Finset.sum_const_zero]
    rfl
  rw [h, ← hQ]
  simp

/-- **The encoder of a code with one logical qubit**: it maps `v` to
`v(0) |0̄⟩ + v(1) X̄ |0̄⟩`. -/
theorem encoderMatrix_mulVec_fin_one {ι' : Type} [Fintype ι'] [DecidableEq ι']
    {S' : StabCode ι'} (L : S'.LogicalFrame (Fin 1)) (z₁ : L.ZeroState)
    (v : (Fin 1 → F2) → ℂ) :
    L.encoderMatrix z₁ *ᵥ v =
      v 0 • z₁.vec + v (Pi.single 0 1) • (Pauli.toMatrix (L.xbar 0) *ᵥ z₁.vec) := by
  have hv : v = v 0 • Pi.single 0 1 +
      v (Pi.single 0 1) • Pi.single (Pi.single (0 : Fin 1) (1 : F2)) 1 := by
    funext y
    rcases F2.eq_zero_or_eq_one (y 0) with h | h
    · obtain rfl : y = 0 := funext fun i => by fin_cases i; exact h
      simp
    · obtain rfl : y = Pi.single 0 1 := funext fun i => by fin_cases i; simpa using h
      simp
  conv_lhs => rw [hv]
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, L.encoderMatrix_mulVec_single,
    L.encoderMatrix_mulVec_single, GenPauli.ofX_zero, map_one, map_one, Matrix.one_mulVec,
    ← GenPauli.X_def, L.toHom_X]

/-! ### The magic state in the logical basis -/

/-- The gate `T_j` is diagonal with entries `√2` times the amplitudes of `|T⟩ = T|+⟩` at the
bit `j`. -/
theorem tGate_eq_diagonal_magicStateT (j : Fin k) :
    Clifford.tGate j =
      Matrix.diagonal fun s => ((Real.sqrt 2 : ℝ) : ℂ) * magicStateT (s j) := by
  rw [Clifford.tGate, Clifford.rot_eq_diagonal]
  congr 1
  funext s
  have h : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 two_pos).ne'
  rw [GateTeleportation.magicStateT_apply, mul_left_comm, mul_inv_cancel₀ h, mul_one]

/-- Conjugating a diagonal matrix by `X_j` flips the bit `j` of its index. -/
theorem toMatrix_X_mul_diagonal_mul_toMatrix_X (j : Fin k) (d : (Fin k → F2) → ℂ) :
    Pauli.toMatrix (Pauli.X j : Pauli (Fin k)) * Matrix.diagonal d *
      Pauli.toMatrix (Pauli.X j : Pauli (Fin k)) =
      Matrix.diagonal fun s => d (s + Pi.single j 1) := by
  ext t s
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Pauli.toMatrix_X_apply, Matrix.diagonal_apply]
  have he : ∀ u : Fin k → F2, u + Pi.single j 1 + Pi.single j 1 = u := fun u => by
    rw [add_assoc, ZModModule.add_self, add_zero]
  rw [Finset.sum_eq_single (t + Pi.single j 1)]
  · simp only [he, ↓reduceIte, one_mul, add_left_inj]
    split_ifs <;> simp
  · intro x _ hx
    rw [ite_eq_right fun h => hx (by rw [h, he]), zero_mul, zero_mul]
  · simp

/-- **`T_j` from its component with `x_j = 0`**: with `|T⟩ = m₀|0⟩ + m₁|1⟩`,
`m₀ (T + Z T) + m₁ X (T + Z T) X = 2 m₀ T`, where `T + Z T` is twice the part of `T` with
`x_j = 0` and its conjugate by `X_j` twice `m₀ / m₁` the part with `x_j = 1`. -/
theorem magicStateT_smul_add_eq_smul_tGate (j : Fin k) :
    magicStateT 0 • (Clifford.tGate j + Pauli.toMatrix (Pauli.Z j) * Clifford.tGate j) +
      magicStateT 1 • (Pauli.toMatrix (Pauli.X j : Pauli (Fin k)) *
        (Clifford.tGate j + Pauli.toMatrix (Pauli.Z j) * Clifford.tGate j) *
          Pauli.toMatrix (Pauli.X j : Pauli (Fin k))) =
      (2 * magicStateT 0) • Clifford.tGate j := by
  rw [tGate_eq_diagonal_magicStateT, Pauli.toMatrix_Z_eq_diagonal,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_add, toMatrix_X_mul_diagonal_mul_toMatrix_X]
  ext t s
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
  split_ifs with h
  · subst h
    rw [Pi.add_apply, Pi.single_eq_same]
    rcases F2.eq_zero_or_eq_one (t j) with h | h <;> rw [h]
    · simp [show (1 : F2).val = 1 from rfl]
      ring
    · simp [show (1 : F2) + 1 = 0 from rfl, show (1 : F2).val = 1 from rfl]
      ring
  · simp

/-! ### The frame -/

/-- The vectorized encoded operators `Γ_{enc D enc†}` determine `D`. -/
theorem eq_of_vecState_encoderMatrix_eq {F : S.Frame (Fin k) κ} {z : F.toLogicalFrame.ZeroState}
    {D D' : Matrix (Fin k → F2) (Fin k → F2) ℂ}
    (h : vecState (F.encoderMatrix z * D * (F.encoderMatrix z)ᴴ) =
      vecState (F.encoderMatrix z * D' * (F.encoderMatrix z)ᴴ)) : D = D' := by
  have hEE := F.toLogicalFrame.conjTranspose_encoderMatrix_mul_self z
  have red : ∀ D : Matrix (Fin k → F2) (Fin k → F2) ℂ,
      (F.encoderMatrix z)ᴴ * (F.encoderMatrix z * D * (F.encoderMatrix z)ᴴ) *
        F.encoderMatrix z = D := fun D => by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hEE, Matrix.one_mul, Matrix.mul_assoc, hEE,
      Matrix.mul_one]
  simpa only [red] using
    congrArg (fun M => (F.encoderMatrix z)ᴴ * M * F.encoderMatrix z) (vecState_injective h)

/-- **The logical `Z̄_j` placed on block `1`** maps the vectorized encoded operator
`Γ_{enc D enc†}` to `Γ_{enc Z_j D enc†}`. -/
theorem toMatrix_zbar_place_mulVec_vecState (F : S.Frame (Fin k) κ)
    (z : F.toLogicalFrame.ZeroState) (j : Fin k) (D : Matrix (Fin k → F2) (Fin k → F2) ℂ) :
    Pauli.toMatrix (GenPauli.scalar (F.zbar j).phase *
        GenPauli.ofSymp (pairSymp (0, (F.zbar j).toSymp))) *ᵥ
      vecState (F.encoderMatrix z * D * (F.encoderMatrix z)ᴴ) =
      vecState (F.encoderMatrix z * (Pauli.toMatrix (Pauli.Z j : Pauli (Fin k)) * D) *
        (F.encoderMatrix z)ᴴ) := by
  have hZe : Pauli.toMatrix (F.zbar j) * F.encoderMatrix z =
      F.encoderMatrix z * Pauli.toMatrix (Pauli.Z j : Pauli (Fin k)) := by
    have h := F.toLogicalFrame.toMatrix_toHom_mul_encoderMatrix z (Pauli.Z j)
    rwa [StabCode.LogicalFrame.toHom_Z] at h
  rw [toMatrix_scalar_mul_pairSymp_zero_mulVec_vecState, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    hZe, Matrix.mul_assoc (F.encoderMatrix z)]

/-- **The logical `X̄_j` on both blocks** maps the vectorized encoded operator `Γ_{enc D enc†}` to
`Γ_{enc X_j D X_j enc†}`. -/
theorem toMatrix_xbar_pair_mulVec_vecState (F : S.Frame (Fin k) κ)
    (z : F.toLogicalFrame.ZeroState) (j : Fin k) (D : Matrix (Fin k → F2) (Fin k → F2) ℂ) :
    Pauli.toMatrix (GenPauli.ofSymp (pairSymp ((F.xbar j).toSymp, (F.xbar j).toSymp))) *ᵥ
      vecState (F.encoderMatrix z * D * (F.encoderMatrix z)ᴴ) =
      vecState (F.encoderMatrix z * (Pauli.toMatrix (Pauli.X j : Pauli (Fin k)) * D *
        Pauli.toMatrix (Pauli.X j : Pauli (Fin k))) * (F.encoderMatrix z)ᴴ) := by
  have hXe : Pauli.toMatrix (F.xbar j) * F.encoderMatrix z =
      F.encoderMatrix z * Pauli.toMatrix (Pauli.X j : Pauli (Fin k)) := by
    have h := F.toLogicalFrame.toMatrix_toHom_mul_encoderMatrix z (Pauli.X j)
    rwa [StabCode.LogicalFrame.toHom_X] at h
  have hXH : (Pauli.toMatrix (Pauli.X j : Pauli (Fin k)))ᴴ = Pauli.toMatrix (Pauli.X j) :=
    (Pauli.isHermitian_toMatrix_iff.2 (Pauli.isHermitian_X j)).eq
  have h2 : (F.encoderMatrix z)ᴴ * (Pauli.toMatrix (F.xbar j))ᴴ =
      Pauli.toMatrix (Pauli.X j : Pauli (Fin k)) * (F.encoderMatrix z)ᴴ := by
    rw [← Matrix.conjTranspose_mul, hXe, Matrix.conjTranspose_mul, hXH]
  rw [toMatrix_pairSymp_toSymp_mulVec_vecState, show Pauli.toMatrix (F.xbar j) *
      (F.encoderMatrix z * D * (F.encoderMatrix z)ᴴ) * (Pauli.toMatrix (F.xbar j))ᴴ =
      Pauli.toMatrix (F.xbar j) * F.encoderMatrix z * D *
        ((F.encoderMatrix z)ᴴ * (Pauli.toMatrix (F.xbar j))ᴴ) by simp only [Matrix.mul_assoc],
    h2, hXe]
  simp only [Matrix.mul_assoc]

/-- **A logical frame of the code of the magic ancilla in which the magic ancilla encodes
`T|+⟩`**: for every encoded zero state of the frame, the encoder maps `T|+⟩` to a nonzero multiple
of `(I ⊗ T̄_j)|Φ̄⟩`. The logical `Z` is `± I ⊗ Z̄_j`, which exchanges the magic ancilla and
`(I ⊗ Z̄_j T̄_j)|Φ̄⟩`; the logical `X` is `±` the Pauli operator of `X̄_j` on both blocks, the
signs chosen so that the encoded `|0⟩` is the component of the magic ancilla with `x_j = 0` and
the encoded `|1⟩` the component with `x_j = 1` divided by the phase `e^{iπ/4}`. -/
theorem exists_magicLogicalFrame (F : S.Frame (Fin k) κ) (z : F.toLogicalFrame.ZeroState)
    (j : Fin k) :
    ∃ L : (magicCode F z j).LogicalFrame (Fin 1), ∀ z₁ : L.ZeroState, ∃ c : ℂ, c ≠ 0 ∧
      L.encoderMatrix z₁ *ᵥ magicL = c • magicAnc F z j := by
  set T := Clifford.tGate j with hT
  set Zj := Pauli.toMatrix (Pauli.Z j : Pauli (Fin k)) with hZj
  set Xj := Pauli.toMatrix (Pauli.X j : Pauli (Fin k)) with hXj
  let Φ : Matrix (Fin k → F2) (Fin k → F2) ℂ →ₗ[ℂ] (Fin 2 × ι → F2) → ℂ :=
    { toFun := fun D => vecState (F.encoderMatrix z * D * (F.encoderMatrix z)ᴴ)
      map_add' := fun D D' => by rw [Matrix.mul_add, Matrix.add_mul]; rfl
      map_smul' := fun c D => by rw [Matrix.mul_smul, Matrix.smul_mul]; rfl }
  have hΦinj : ∀ {D D'}, Φ D = Φ D' → D = D' := eq_of_vecState_encoderMatrix_eq
  set Zn : Pauli (Fin 2 × ι) :=
    GenPauli.scalar (F.zbar j).phase * GenPauli.ofSymp (pairSymp (0, (F.zbar j).toSymp)) with hZn
  set Xn : Pauli (Fin 2 × ι) :=
    GenPauli.ofSymp (pairSymp ((F.xbar j).toSymp, (F.xbar j).toSymp)) with hXn
  have hZΦ : ∀ D, Pauli.toMatrix Zn *ᵥ Φ D = Φ (Zj * D) :=
    toMatrix_zbar_place_mulVec_vecState F z j
  have hXΦ : ∀ D, Pauli.toMatrix Xn *ᵥ Φ D = Φ (Xj * D * Xj) :=
    toMatrix_xbar_pair_mulVec_vecState F z j
  obtain ⟨f, hf⟩ := exists_magicAnc₁_eq F z j
  have hΓ₀ : magicAnc F z j = Φ T := magicAnc_eq F z j
  have hΓ₁ : Φ (Zj * T) = sgn f • magicAnc₁ F z j := by
    rw [hf, smul_smul, sgn_mul_self, one_smul]
    rfl
  have hcode : ∀ a b : ℂ, Φ (a • T + b • (Zj * T)) ∈ (magicCode F z j).codeSpace := fun a b => by
    rw [map_add, map_smul, map_smul, ← hΓ₀, hΓ₁]
    exact add_mem (Submodule.smul_mem _ _ (magicAnc_mem_codeSpace F z j))
      (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (magicAnc₁_mem_codeSpace F z j)))
  have hs2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ≠ 0 :=
    inv_ne_zero (by exact_mod_cast (Real.sqrt_pos.2 two_pos).ne')
  have hm : ∀ a, magicStateT a ≠ 0 := fun a => by
    rw [GateTeleportation.magicStateT_apply]
    exact mul_ne_zero (Complex.exp_ne_zero _) hs2
  have hkey := magicStateT_smul_add_eq_smul_tGate j
  rw [← hT, ← hZj, ← hXj] at hkey
  have hY : Xj * (T + Zj * T) * Xj = ((magicStateT 1)⁻¹ * magicStateT 0) • T +
      (-((magicStateT 1)⁻¹ * magicStateT 0)) • (Zj * T) := by
    have h := congrArg (fun M => (magicStateT 1)⁻¹ • (M - magicStateT 0 • (T + Zj * T))) hkey
    simp only [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ (hm 1), one_smul] at h
    rw [h]
    module
  have hZN : Zn ∈ (magicCode F z j).normalizer := by
    refine mem_normalizer_of_mulVec_mem_codeSpace (magicAnc_mem_codeSpace F z j)
      (magicAnc_ne_zero F z j) ?_
    rw [hΓ₀, hZΦ]
    simpa only [zero_smul, one_smul, zero_add] using hcode 0 1
  have hTZ0 : Φ (T + Zj * T) ≠ 0 := by
    intro h
    have h0 : T + Zj * T = 0 := hΦinj (by rw [h, map_zero])
    rw [h0, smul_zero, Matrix.mul_zero, Matrix.zero_mul, smul_zero, zero_add, eq_comm,
      smul_eq_zero] at hkey
    refine magicAnc_ne_zero F z j ?_
    rw [hΓ₀, hkey.resolve_left (mul_ne_zero two_ne_zero (hm 0)), map_zero]
  have hXN : Xn ∈ (magicCode F z j).normalizer := by
    refine mem_normalizer_of_mulVec_mem_codeSpace (by simpa only [one_smul] using hcode 1 1)
      hTZ0 ?_
    rw [hXΦ, hY]
    exact hcode _ _
  have hform : Symp.form Zn.toSymp Xn.toSymp = 1 := by
    rw [hZn, hXn, GenPauli.toSymp_mul, GenPauli.toSymp_scalar, zero_add, GenPauli.toSymp_ofSymp,
      GenPauli.toSymp_ofSymp, form_pairSymp, map_zero, LinearMap.zero_apply, zero_add]
    exact F.toLogicalFrame.isSymplecticFamily.apply_z_x_self j
  refine ⟨⟨fun _ => Xn, fun _ => Zn, fun _ => isHermitian_ofSymp_pairSymp_self _,
    fun _ => isHermitian_scalar_mul_pairSymp_zero (F.toLogicalFrame.isHermitian_zbar j),
    fun _ => hXN, fun _ => hZN,
    ⟨fun _ _ => Symp.form_self _, fun _ _ => Symp.form_self _, fun _ => hform,
      fun i i' h => absurd (Subsingleton.elim i i') h⟩,
    by rw [numLogical_magicCode]; rfl⟩, fun z₁ => ?_⟩
  obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.1
    ((codeSpace_magicCode F z j) ▸ z₁.mem_codeSpace)
  set D₁ := a • T + (b * sgn f) • (Zj * T) with hD₁
  have hvec : z₁.vec = Φ D₁ := by
    rw [← hab, hΓ₀, hD₁, map_add, map_smul, map_smul, hΓ₁, smul_smul, mul_assoc, sgn_mul_self,
      mul_one]
  have hZD : Zj * D₁ = D₁ := hΦinj (by rw [← hZΦ, ← hvec]; exact z₁.zbar_mulVec 0)
  set μ := (a + b * sgn f) / 2 with hμ
  have hD : D₁ = μ • (T + Zj * T) := by
    have h2 : D₁ + Zj * D₁ = (a + b * sgn f) • (T + Zj * T) := by
      rw [hD₁, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, ← Matrix.mul_assoc,
        Pauli.toMatrix_mul_self_of_isHermitian (Pauli.isHermitian_Z j), Matrix.one_mul]
      module
    rw [hZD, ← two_smul ℂ] at h2
    rw [hμ, div_eq_inv_mul, ← smul_smul, ← h2, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
  refine ⟨μ * (2 * magicStateT 0), mul_ne_zero ?_ (mul_ne_zero two_ne_zero (hm 0)), ?_⟩
  · intro h0
    have h1 := z₁.norm_eq
    rw [hvec, hD, h0, zero_smul, map_zero] at h1
    simp at h1
  · rw [encoderMatrix_mulVec_fin_one]
    change magicL 0 • z₁.vec + magicL (Pi.single 0 1) • (Pauli.toMatrix Xn *ᵥ z₁.vec) = _
    have hL1 : magicL (Pi.single 0 1) = magicStateT 1 := by simp [magicL, e1]
    rw [show magicL 0 = magicStateT 0 from rfl, hL1, hvec, hXΦ, ← map_smul, ← map_smul,
      ← map_add, hΓ₀, ← map_smul, hD, ← smul_smul, ← hkey]
    refine congrArg Φ ?_
    rw [Matrix.mul_smul, Matrix.smul_mul]
    module

/-- **A frame of least weight of the code of the magic ancilla in which it encodes `T|+⟩`.** -/
theorem exists_magicFrame (F : S.Frame (Fin k) κ) (z : F.toLogicalFrame.ZeroState) (j : Fin k) :
    ∃ F₁ : (magicCode F z j).Frame (Fin 1) (Fin (magicCode F z j).rank), F₁.IsMinWeight ∧
      ∀ z₁ : F₁.toLogicalFrame.ZeroState, ∃ c : ℂ, c ≠ 0 ∧
        F₁.encoderMatrix z₁ *ᵥ magicL = c • magicAnc F z j := by
  obtain ⟨L, hL⟩ := exists_magicLogicalFrame F z j
  obtain ⟨M, hM⟩ := (magicCode F z j).exists_isBasis
  obtain ⟨F₁, rfl, -, hMin⟩ := StabCode.exists_frame hM L
  exact ⟨F₁, hMin, hL⟩

/-- **A fault-tolerant preparation of `T|+⟩` in the code of the magic ancilla is close to the
magic ancilla** (Definitions 10.12 and 10.7): in a frame of least weight in which the magic
ancilla encodes `T|+⟩`, a state satisfying PPP and PCP for `T|+⟩` with `s ≤ t` faults is within
`s` Pauli errors of `(I ⊗ T̄_j)|Φ̄⟩`. -/
theorem mem_nearSpace_magicAnc_of_isFTPrep {κ₁ : Type} [Fintype κ₁] [DecidableEq κ₁]
    {F : S.Frame (Fin k) κ} {z : F.toLogicalFrame.ZeroState} {j : Fin k}
    {F₁ : (magicCode F z j).Frame (Fin 1) κ₁} {z₁ : F₁.toLogicalFrame.ZeroState}
    (hMin₁ : F₁.IsMinWeight) {t : ℕ} (hd₁ : (magicCode F z j).DistGE (2 * t + 1)) {c : ℂ}
    (hc : F₁.encoderMatrix z₁ *ᵥ magicL = c • magicAnc F z j) {ψ : (Fin 2 × ι → F2) → ℂ}
    {s : ℕ} (h : (F₁.toIdealDecoder z₁ hMin₁ hd₁).IsFTPrep magicL ψ s) (hs : s ≤ t) :
    ψ ∈ nearSpace (magicAnc F z j) s := by
  have hp := Gadget.IsPrep.mem_nearSpace hMin₁
    ((Gadget.isPrep_iff_isFTPrep F₁ z₁ hMin₁ hd₁).mpr h) hs
  rw [hc] at hp
  exact nearSpace_smul_le c _ s hp

end Magic133

end StabProtocol.Multi
