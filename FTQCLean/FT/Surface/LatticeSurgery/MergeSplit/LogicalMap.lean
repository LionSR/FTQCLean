/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.LatticeSurgery.MergeSplit.LogicalExpectation
import FTQCLean.Quantum.Channel.Diamond.DiamondNorm

/-!
# The logical state and the logical flips as linear maps

The definitions of `LogicalState.lean` for state vectors, as linear maps on matrices. In this form
they act on one part of an entangled state, and maps can be composed.

* `LogicalQubits.eq_of_pure`: two linear maps are equal if they agree on all pure states.
* `LogicalQubits.logicalMap`: the state of the two logical qubits.
* `LogicalQubits.flipOp`, `flipMap`: logical flips together with a flip of the register.
* `LogicalQubits.measureZZ`: **the ideal measurement of `Z₁ Z₂`** on two qubits, with the outcome in
  a register.
-/

open Finset Matrix IndependentNoise
open scoped ComplexOrder

namespace LogicalQubits

/-! ### Linear maps on pure states -/

/-- **Two linear maps are equal if they agree on all pure states** (polarization). -/
theorem eq_of_pure {k l : Type*} [Fintype k] {Φ Ψ : Matrix k k ℂ →ₗ[ℂ] Matrix l l ℂ}
    (h : ∀ φ : k → ℂ, star φ ⬝ᵥ φ = 1 →
      Φ (vecMulVec φ (star φ)) = Ψ (vecMulVec φ (star φ))) : Φ = Ψ := by
  classical
  set D := Φ - Ψ with hD
  have h0 : ∀ φ : k → ℂ, D (vecMulVec φ (star φ)) = 0 := by
    intro φ
    by_cases hφ : φ = 0
    · rw [hφ, zero_vecMulVec, map_zero]
    obtain ⟨hN0, hN1⟩ := Complex.pos_iff.1 (dotProduct_star_self_pos_iff.2 hφ)
    set N := star φ ⬝ᵥ φ with hN
    set s : ℂ := (((√N.re)⁻¹ : ℝ) : ℂ) with hs
    have hss : s * star s = ((N.re)⁻¹ : ℝ) := by
      rw [hs, RCLike.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv,
        Real.mul_self_sqrt hN0.le]
    have hNr : N = (N.re : ℂ) := Complex.ext rfl hN1.symm
    have h1 : star (s • φ) ⬝ᵥ (s • φ) = 1 := by
      rw [star_smul, smul_dotProduct, dotProduct_smul, smul_smul, smul_eq_mul, mul_comm (star s),
        hss, ← hN, hNr, Complex.ofReal_re, ← Complex.ofReal_mul, inv_mul_cancel₀ hN0.ne',
        Complex.ofReal_one]
    have h2 := sub_eq_zero.2 (h _ h1)
    rw [← LinearMap.sub_apply, ← hD, star_smul, smul_vecMulVec, vecMulVec_smul, smul_smul, hss,
      map_smul] at h2
    exact (smul_eq_zero.1 h2).resolve_left
      (Complex.ofReal_ne_zero.2 (inv_ne_zero hN0.ne'))
  have hpol : ∀ u v : k → ℂ, D (vecMulVec u (star v)) = 0 := by
    intro u v
    have h1 := h0 (u + v)
    have h2 := h0 (u + Complex.I • v)
    rw [star_add, add_vecMulVec, vecMulVec_add, vecMulVec_add, map_add, map_add, map_add, h0, h0,
      zero_add, add_zero] at h1
    rw [star_add, star_smul, add_vecMulVec, vecMulVec_add, vecMulVec_add, map_add, map_add, map_add,
      h0, zero_add, smul_vecMulVec, smul_vecMulVec, vecMulVec_smul, vecMulVec_smul, map_smul,
      map_smul, map_smul, map_smul, h0, smul_zero, smul_zero, add_zero, Complex.star_def,
      Complex.conj_I, neg_smul] at h2
    have h3 : D (vecMulVec v (star u)) = - D (vecMulVec u (star v)) :=
      eq_neg_of_add_eq_zero_right h1
    rw [h3, smul_neg, ← neg_add, ← two_smul ℂ, neg_eq_zero, smul_smul] at h2
    exact (smul_eq_zero.1 h2).resolve_left (mul_ne_zero two_ne_zero Complex.I_ne_zero)
  have hz : D = 0 := by
    refine LinearMap.ext fun X => ?_
    rw [matrix_eq_sum_single X, map_sum, LinearMap.zero_apply]
    refine sum_eq_zero fun i _ => ?_
    rw [map_sum]
    refine sum_eq_zero fun j _ => ?_
    have h1 : single i j (X i j) = X i j • vecMulVec (Pi.single i 1) (star (Pi.single j 1)) := by
      ext a c
      rw [Matrix.smul_apply, vecMulVec_apply, Pi.star_apply, single_apply, Pi.single_apply,
        Pi.single_apply, smul_eq_mul]
      by_cases ha : i = a <;> by_cases hc : j = c <;> simp [ha, hc, eq_comm]
    rw [h1, map_smul, hpol, smul_zero]
  exact sub_eq_zero.1 hz

/-! ### The maps -/

section Maps

variable {n : Type} [Fintype n] [DecidableEq n]

/-- The operator that gives the component `x` of a state. -/
noncomputable def compOp (A₁ A₂ B : Matrix n n ℂ) (x : F2 × F2) : Matrix n n ℂ :=
  bpow B x.1 * (proj A₁ x.1 * proj A₂ x.2)

/-- **The state of the two logical qubits**, as a linear map. -/
noncomputable def logicalMap (A₁ A₂ B : Matrix n n ℂ) :
    Matrix n n ℂ →ₗ[ℂ] Matrix (F2 × F2) (F2 × F2) ℂ where
  toFun X := of fun x y => if x.1 + x.2 = y.1 + y.2 then
    (compOp A₁ A₂ B x * X * (compOp A₁ A₂ B y)ᴴ).trace else 0
  map_add' X Y := by
    ext x y
    simp only [of_apply, Matrix.add_apply]
    split_ifs
    · rw [Matrix.mul_add, Matrix.add_mul, trace_add]
    · rw [add_zero]
  map_smul' c X := by
    ext x y
    simp only [of_apply, Matrix.smul_apply, RingHom.id_apply, smul_eq_mul]
    split_ifs
    · rw [Matrix.mul_smul, Matrix.smul_mul, trace_smul, smul_eq_mul]
    · rw [mul_zero]

theorem logicalMap_pure (A₁ A₂ B : Matrix n n ℂ) (φ : n → ℂ) :
    logicalMap A₁ A₂ B (vecMulVec φ (star φ)) = logicalState A₁ A₂ B φ := by
  have h : ∀ x, logicalVec A₁ A₂ B φ x = compOp A₁ A₂ B x *ᵥ φ := fun x => by
    rw [logicalVec, compOp, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]
  ext x y
  change (if _ then _ else _) = if _ then _ else _
  rw [mul_vecMulVec, vecMulVec_mul, trace_vecMulVec, ← star_mulVec, ← h, ← h, dotProduct_comm]

/-- The part of a matrix on the two qubits for the outcome `o`. -/
def placeMap (o : F2) : Matrix (F2 × F2) (F2 × F2) ℂ →ₗ[ℂ]
    Matrix (F2 × F2 × F2) (F2 × F2 × F2) ℂ where
  toFun M := of fun i j => if i.1 = o ∧ j.1 = o then M i.2 j.2 else 0
  map_add' X Y := by
    ext i j
    simp only [of_apply, Matrix.add_apply]
    split_ifs
    · rfl
    · rw [add_zero]
  map_smul' c X := by
    ext i j
    simp only [of_apply, Matrix.smul_apply, RingHom.id_apply, smul_eq_mul]
    split_ifs
    · rfl
    · rw [mul_zero]

theorem placeMap_eq (y : F2) (M : Matrix (F2 × F2) (F2 × F2) ℂ) :
    placeMap y M = registerState fun o => if y = o then M else 0 := by
  ext i j
  have h0 : ∀ o, (if y = o then M else 0) i.2 j.2 = if y = o then M i.2 j.2 else 0 := fun o => by
    split_ifs <;> rfl
  refine Eq.trans ?_ (if_congr Iff.rfl (h0 i.1).symm rfl)
  change (if _ then _ else _) = _
  by_cases h1 : i.1 = y
  · by_cases h2 : j.1 = y
    · rw [ite_eq_left ⟨h1, h2⟩, ite_eq_left (h1.trans h2.symm), ite_eq_left h1.symm]
    · rw [ite_eq_right fun h => h2 h.2, ite_eq_right fun h => h2 (h.symm.trans h1)]
  · rw [ite_eq_right fun h => h1 h.1, ite_eq_right (Ne.symm h1), ite_self]

/-- The unitary operator of the logical flips `Z₁ ^ c X₁ ^ a X₂ ^ b` and the flip `d` of the
register. -/
def flipOp (a b c d : F2) : Matrix (F2 × F2 × F2) (F2 × F2 × F2) ℂ :=
  of fun i j => if j = i + (d, a, b) then F2.sign ℂ (c * i.2.1) else 0

/-- The flips as a linear map. -/
def flipMap (a b c d : F2) :
    Matrix (F2 × F2 × F2) (F2 × F2 × F2) ℂ →ₗ[ℂ] Matrix (F2 × F2 × F2) (F2 × F2 × F2) ℂ :=
  sandwich (flipOp a b c d) (flipOp a b c d)

theorem flipMap_apply (a b c d : F2) (M : Matrix (F2 × F2 × F2) (F2 × F2 × F2) ℂ)
    (i j : F2 × F2 × F2) : flipMap a b c d M i j =
      F2.sign ℂ (c * i.2.1) * M (i + (d, a, b)) (j + (d, a, b)) * F2.sign ℂ (c * j.2.1) := by
  rw [flipMap, sandwich_apply, Matrix.mul_apply, sum_eq_single (j + (d, a, b))]
  · rw [Matrix.mul_apply, sum_eq_single (i + (d, a, b))]
    · simp [flipOp, F2.star_sign]
    · intro x _ hx
      simp [flipOp, hx]
    · exact fun h => absurd (mem_univ _) h
  · intro x _ hx
    simp [flipOp, hx]
  · exact fun h => absurd (mem_univ _) h

theorem flipMap_registerState (a b c d : F2) (M : F2 → Matrix (F2 × F2) (F2 × F2) ℂ) :
    flipMap a b c d (registerState M) = shiftState a b c d M := by
  ext i j
  rw [flipMap_apply]
  simp only [registerState, shiftState, flipState, of_apply, Prod.fst_add, Prod.snd_add,
    add_left_inj]
  split_ifs
  · rw [mul_add, F2.sign_add]
    ring
  · simp

/-- The Kraus operators of the ideal measurement of `Z₁ Z₂`: the projector on the outcome `o`, which
is written to the register. -/
def measureZZKraus : KrausFamily (F2 × F2) (F2 × F2 × F2) :=
  ⟨F2, fun o => of fun i x => if i = (o, x) ∧ x.1 + x.2 = o then 1 else 0⟩

/-- **The ideal measurement of `Z₁ Z₂`** on two qubits, with the outcome in a register. -/
noncomputable def measureZZ : Matrix (F2 × F2) (F2 × F2) ℂ →ₗ[ℂ]
    Matrix (F2 × F2 × F2) (F2 × F2 × F2) ℂ :=
  measureZZKraus.map

theorem measureZZ_apply (X : Matrix (F2 × F2) (F2 × F2) ℂ) (i j : F2 × F2 × F2) :
    measureZZ X i j = if i.1 = j.1 ∧ i.2.1 + i.2.2 = i.1 ∧ j.2.1 + j.2.2 = j.1 then X i.2 j.2
      else 0 := by
  have h : ∀ o : F2, (measureZZKraus.op o * X * (measureZZKraus.op o)ᴴ) i j =
      if (i.1 = o ∧ i.2.1 + i.2.2 = o) ∧ j.1 = o ∧ j.2.1 + j.2.2 = o then X i.2 j.2 else 0 := by
    intro o
    have h1 : ∀ i : F2 × F2 × F2, ∀ x, measureZZKraus.op o i x =
        if x = i.2 then (if i.1 = o ∧ i.2.1 + i.2.2 = o then 1 else 0) else 0 := by
      intro i x
      change (if i = (o, x) ∧ x.1 + x.2 = o then (1 : ℂ) else 0) = _
      by_cases hx : x = i.2
      · subst hx
        simp [Prod.ext_iff]
      · rw [ite_eq_right hx, ite_eq_right]
        rintro ⟨h2, -⟩
        exact hx (by rw [h2])
    rw [Matrix.mul_apply, sum_eq_single j.2]
    · rw [Matrix.mul_apply, sum_eq_single i.2]
      · rw [conjTranspose_apply, h1, h1, ite_eq_left rfl, ite_eq_left rfl]
        by_cases h2 : i.1 = o ∧ i.2.1 + i.2.2 = o <;> by_cases h3 : j.1 = o ∧ j.2.1 + j.2.2 = o <;>
          simp [h2, h3]
      · intro x _ hx
        rw [h1, ite_eq_right hx, zero_mul]
      · exact fun h => absurd (mem_univ _) h
    · intro x _ hx
      rw [conjTranspose_apply, h1, ite_eq_right hx, star_zero, mul_zero]
    · exact fun h => absurd (mem_univ _) h
  rw [measureZZ, KrausFamily.map_apply, Matrix.sum_apply]
  refine (sum_congr rfl fun o _ => h o).trans ?_
  change ∑ o : F2, _ = _
  rw [sum_eq_single i.1]
  · refine if_congr ?_ rfl rfl
    constructor
    · rintro ⟨⟨-, h2⟩, h3, h4⟩
      exact ⟨h3.symm, h2, h4.trans h3.symm⟩
    · rintro ⟨h2, h3, h4⟩
      exact ⟨⟨rfl, h3⟩, h2.symm, h4.trans h2.symm⟩
  · intro o _ ho
    exact ite_eq_right fun h2 => ho h2.1.1.symm
  · exact fun h => absurd (mem_univ _) h

theorem trace_measureZZ (X : Matrix (F2 × F2) (F2 × F2) ℂ) : (measureZZ X).trace = X.trace := by
  simp only [Matrix.trace, diag_apply, measureZZ_apply, true_and, and_self]
  rw [Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single (x.1 + x.2) (fun o _ ho => ite_eq_right (Ne.symm ho))
    fun h => absurd (mem_univ _) h]
  exact ite_eq_left rfl

/-- The ideal measurement is a quantum channel. -/
theorem isTP_measureZZKraus : measureZZKraus.IsTP := by
  rw [KrausFamily.isTP_iff_effect_eq_one]
  refine Matrix.ext_iff_trace_mul_right.2 fun X => ?_
  rw [← KrausFamily.trace_map_eq_trace_effect_mul, Matrix.one_mul]
  exact trace_measureZZ X

/-- The flips are unitary. -/
theorem flipOp_mul (a b c d : F2) : (flipOp a b c d)ᴴ * flipOp a b c d = 1 := by
  have h : ∀ i s : F2 × F2 × F2, i + s + s = i := by decide
  ext i j
  rw [Matrix.mul_apply, sum_eq_single (i + (d, a, b))]
  · rw [conjTranspose_apply, Matrix.one_apply]
    simp only [flipOp, of_apply, h, ite_true, F2.star_sign]
    by_cases hij : i = j
    · rw [ite_eq_left hij.symm, ite_eq_left hij, F2.sign_mul_self]
    · rw [ite_eq_right (Ne.symm hij), ite_eq_right hij, mul_zero]
  · intro x _ hx
    have h2 : flipOp a b c d x i = 0 := ite_eq_right fun h3 => hx (by rw [h3, h])
    rw [conjTranspose_apply, h2, star_zero, zero_mul]
  · exact fun h => absurd (mem_univ _) h

theorem isTP_flipOp (a b c d : F2) : (KrausFamily.single (flipOp a b c d)).IsTP := by
  change ∑ _i : Unit, (flipOp a b c d)ᴴ * flipOp a b c d = 1
  rw [Fintype.sum_unique, flipOp_mul]

theorem flipMap_eq (a b c d : F2) : flipMap a b c d = (KrausFamily.single (flipOp a b c d)).map :=
  LinearMap.ext fun X => (KrausFamily.map_single _ X).symm

theorem flipMap_zero : flipMap 0 0 0 0 = LinearMap.id := by
  refine LinearMap.ext fun X => ?_
  ext i j
  rw [flipMap_apply, zero_mul, zero_mul, F2.sign_zero, one_mul, mul_one,
    show ((0 : F2), (0 : F2), (0 : F2)) = 0 from rfl, add_zero, add_zero]
  rfl

end Maps

end LogicalQubits
