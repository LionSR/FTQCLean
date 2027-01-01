/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Postselection.MagicCheck.GSJBound

/-!
# The GSJ bound is not vacuous: two faults give a wrong magic component

The fault terms `141` (`X` on qubit 3 after the second CNOT layer) and `535` (`Y` on qubit 7
just before the final `T` layer). Together they act on the data as `F0 = X_{4,5,6} Z_5` (labels
of `tri7`) between the `T` layers (`out_pair`), and the output has the component `8` along the
code vector `|0̄⟩ - ω⁷ |1̄⟩`, orthogonal to the magic state (`wrong_pair`). This is the
mechanism of Chan, Strikis, Sun, Cai (arXiv:2609.17706).
-/

open Matrix Finset Pauli Cultivation ColorCode2D GSJCertificate CheckCircuit CheckGSJ
  CheckGSJBound

namespace CheckGSJWitness

/-- The data frame of the two faults. -/
def F0 : Pauli (Fin 7) := ⟨![0, 0, 0, 0, 1, 1, 1], ![0, 0, 0, 0, 0, 1, 0], 0⟩

/-- `X` on qubit 3 and `Y` on qubit 7 (up to phase). -/
def X3 : Pauli (Fin 13) := GSJCertificate.single 3 1 0
def Y7 : Pauli (Fin 13) := GSJCertificate.single 7 1 1

/-- The two fault terms. -/
def S2 : Finset (Fin N) := {141, 535}

theorem ins_S2 : ins S2 = fun b n => if (b, n) = (true, 9) then toMatrix X3
    else if (b, n) = (false, 12) then toMatrix Y7 else 1 := by
  have h1 : fault 141 = ((true, 9), X3) := by decide +kernel
  have h2 : fault 535 = ((false, 12), Y7) := by decide +kernel
  funext b n
  have key : ∀ k : Fin N, (k ∈ S2 ∧ (fault k).1 = (b, n)) ↔
      ((k = 141 ∧ (b, n) = (true, 9)) ∨ (k = 535 ∧ (b, n) = (false, 12))) := fun k => by
    simp only [S2, mem_insert, mem_singleton]
    constructor
    · rintro ⟨rfl | rfl, h⟩
      · rw [h1] at h; exact Or.inl ⟨rfl, h.symm⟩
      · rw [h2] at h; exact Or.inr ⟨rfl, h.symm⟩
    · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩)
      · exact ⟨Or.inl rfl, by rw [h1, h]⟩
      · exact ⟨Or.inr rfl, by rw [h2, h]⟩
  have hl : ∀ k : Fin N, (List.finRange N).filter (· = k) = [k] := fun k => by
    rw [List.filter_eq, List.count_eq_one_of_mem (List.nodup_finRange N) (List.mem_finRange k)]
    rfl
  simp only [ins, key]
  split_ifs with ha hb
  · simp [ha, hl, h1]
  · simp [hb, hl, h2]
  · simp [ha, hb]

/-- **The two faults act as `F0` between the `T` layers.** -/
theorem out_pair : out S2 = tN *ᵥ (toMatrix F0 *ᵥ (tNᴴ *ᵥ mag)) := by
  have hP : ∃ P, prop (true, 9) (X3) = some P ∧ (Y7 * P).z ∘ pq = 0 ∧
      restr (Y7 * P) = F0 := by
    rcases h : prop (true, 9) (X3) with _ | P
    · exact absurd h (by decide +kernel)
    · have : ((Y7 * P).z ∘ pq = 0 ∧ restr (Y7 * P) = F0) := by
        have hh : (prop (true, 9) (X3)).map (fun P => decide
            ((Y7 * P).z ∘ pq = 0 ∧ restr (Y7 * P) = F0)) = some true := by
          decide +kernel
        rw [h] at hh; simpa using hh
      exact ⟨P, rfl, this⟩
  obtain ⟨P, hp, hz, hr⟩ := hP
  have hfull : full S2 = toMatrix Y7 * kOp (true, 9) (X3) := by
    simp only [full, ins_S2, Prod.mk.injEq, Bool.false_eq_true, false_and, ↓reduceIte, true_and,
      Bool.true_eq_false]
    rw [run_single gB _ 12 (by decide), run_single gA _ 9 (by decide)]
    simp [kOp, show gB.drop 12 = [] from rfl, show gB.take 12 = gB from rfl,
      CliffordCircuit.toMatrix, Matrix.mul_assoc]
  have h1 := kOp_lift (true, 9) (X3)
  rw [hp] at h1
  rw [out, hfull, ← mulVec_mulVec, h1, mulVec_mulVec, ← map_mul, toMatrix_mulVec_lift _ hz, hr,
    readout_lift, mulVec_smul, smul_smul]
  norm_num

/-! ### The wrong component, exactly -/

theorem omega_pow_eight : omega ^ 8 = 1 := by
  rw [show 8 = 2 * 4 from rfl, pow_mul, omega_sq, Complex.I_pow_four]

/-- Membership in `C_X` as an integer. -/
def cx (y : Fin 7 → F2) : ℤ := if ∃ c : Fin 3 → F2, c ᵥ* tri7.checkMatrix = y then 1 else 0

theorem cosetState_eq (u y : Fin 7 → F2) : tri7.toCSSCode.cosetState u y = (cx (y - u) : ℂ) := by
  simp only [CSSCode.cosetState, cx, ColorComplex2D.toCSSCode_C_X, LinearCode.mem_ofGenerator]
  split_ifs <;> simp

/-- The code vector `|0̄⟩ - ω⁷ |1̄⟩`. -/
noncomputable def mperp : (Fin 7 → F2) → ℂ :=
  tri7.toCSSCode.cosetState 0 - omega ^ 7 • tri7.toCSSCode.cosetState 1

/-- The four monomials of `⟨mperp, tN X^a Z^b tN† m̄⟩` at `x`. -/
def mono (a b : Fin 7 → F2) : (Fin 7 → F2) × Fin 4 → ℤ × ℕ := fun ⟨x, i⟩ =>
  let e := hammingNorm x + 7 * hammingNorm (x + a)
  let sg : ℤ := (-1) ^ (b ⬝ᵥ (x + a)).val
  match i with
  | 0 => (sg * cx x * cx (x + a), e)
  | 1 => (sg * cx x * cx (x + a - 1), e + 7)
  | 2 => (-sg * cx (x - 1) * cx (x + a), e + 49)
  | 3 => (-sg * cx (x - 1) * cx (x + a - 1), e + 56)

/-- The coefficients of `ω^j`, `j < 8`. -/
def coef (a b : Fin 7 → F2) (j : Fin 8) : ℤ :=
  ∑ p, if (mono a b p).2 % 8 = j then (mono a b p).1 else 0

theorem inner_eq (a b : Fin 7 → F2) :
    star mperp ⬝ᵥ (tN *ᵥ (toMatrix (⟨a, b, 0⟩ : Pauli (Fin 7)) *ᵥ (tNᴴ *ᵥ mag))) =
      ∑ j : Fin 8, (coef a b j : ℂ) * omega ^ (j : ℕ) := by
  have hw : omega⁻¹ = omega ^ 7 := inv_eq_of_mul_eq_one_right (by rw [← pow_succ', omega_pow_eight])
  have hterm : ∀ x, star (mperp x) * (tN *ᵥ (toMatrix (⟨a, b, 0⟩ : Pauli (Fin 7)) *ᵥ
      (tNᴴ *ᵥ mag))) x = ∑ i : Fin 4, ((mono a b (x, i)).1 : ℂ) * omega ^ (mono a b (x, i)).2 := by
    intro x
    simp only [tN, diagonal_conjTranspose, mulVec_diagonal, Pauli.toMatrix_mulVec_apply,
      Pi.star_apply, prod_tb, star_pow, star_omega, hw, mperp, mag, magic, Pi.sub_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, cosetState_eq, star_sub, star_mul',
      Fintype.card_fin, Fin.sum_univ_four, mono, sub_zero, ZMod.val_zero, pow_zero, one_mul]
    push_cast
    simp only [star_intCast]
    ring
  simp only [dotProduct, Pi.star_apply, hterm]
  rw [← Fintype.sum_prod_type']
  simp only [coef, Int.cast_sum, Int.cast_ite, Int.cast_zero, ite_mul, zero_mul, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  have pw : ∀ n : ℕ, omega ^ n = omega ^ (n % 8) := fun n => by
    conv_lhs => rw [← Nat.mod_add_div n 8]
    rw [pow_add, pow_mul, omega_pow_eight, one_pow, mul_one]
  rw [Fintype.sum_eq_single ⟨(mono a b p).2 % 8, Nat.mod_lt _ (by norm_num)⟩ fun j hj => by
    rw [ite_eq_right_iff]; exact fun h => absurd (Fin.ext h.symm) hj]
  simp only [↓reduceIte, Prod.mk.eta]
  rw [← pw]

theorem mperp_mem : mperp ∈ tri7.toStabCode.codeSpace :=
  Submodule.sub_mem _ (CSSCode.cosetState_mem_codeSpace (zero_mem _))
    (Submodule.smul_mem _ _ (CSSCode.cosetState_mem_codeSpace
      (one_mem_dual_C_Z _ tri7.isSelfDual tri7_isDoublyEven)))

theorem mperp_orth : star mperp ⬝ᵥ mag = 0 := by
  have h := inner_eq 0 0
  rw [show coef 0 0 = 0 from funext (by decide +kernel),
    show (⟨0, 0, 0⟩ : Pauli (Fin 7)) = 1 from rfl, map_one, one_mulVec, mulVec_mulVec,
    CheckGSJBound.tN_mul_conjTranspose, one_mulVec] at h
  simpa using h

/-- **Two faults give a wrong magic component**: with the fault terms `141` and `535`, the
accepted output has the component `8` along the code vector `mperp ⊥ m̄`
(`mperp_mem`, `mperp_orth`). So `CheckGSJBound.gsj_bound` is not vacuous. -/
theorem wrong_pair : star mperp ⬝ᵥ out S2 = 8 := by
  rw [out_pair, show F0 = ⟨F0.x, F0.z, 0⟩ from rfl, inner_eq,
    show coef F0.x F0.z = ![4, 0, 0, 0, -4, 0, 0, 0] from funext (by decide +kernel)]
  have h4 : omega ^ 4 = -1 := by rw [show 4 = 2 * 2 from rfl, pow_mul, omega_sq, Complex.I_sq]
  simp [Fin.sum_univ_eight, h4]
  norm_num

end CheckGSJWitness
