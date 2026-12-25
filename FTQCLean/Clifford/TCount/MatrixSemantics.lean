/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Clifford.TCount.Construction
import FTQCLean.Clifford.Matrix.Gates

/-!
# Matrix semantics of Hadamard-free circuits

The gates of `TCount.Gate` as matrices on the register `W → F2`: `CNOT` is the library's
`Clifford.cnot`, `X` on wire `i` is the bit flip, and `T^k` on wire `i` is
`diag(1, ω^k)` with `ω = e^{2πi/8}`. The matrix of a circuit is the product of the matrices of
its gates, the first gate rightmost.

* `TCount.circMatrix_eq_monomial`: the matrix of a circuit maps the basis vector `|s⟩` to
  `ω^p |s'⟩`, where `(s', p)` is the result of `Circuit.run`.
* `TCount.implements_iff_matrix`: `Circuit.Implements C φ` holds iff the matrix of `C` maps
  every `|x⟩|0⟩` to `ω^{φ x + c} |x⟩|0⟩` for one constant `c`.
* `TCount.cczLayer_tCount_ge_matrix`: the lower bound `6m + 1` for `CCZ^{⊗m}`, stated for the
  product of the gate matrices.
-/

namespace TCount

open Matrix

/-- `ω = e^{2πi/8}`. -/
noncomputable def ω8 : ℂ := Complex.exp (2 * Real.pi * Complex.I / 8)

lemma ω8_pow_eight : ω8 ^ 8 = 1 := by
  rw [ω8, ← Complex.exp_natCast_mul]
  have : ((8 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / 8) = 2 * Real.pi * Complex.I := by
    push_cast; ring
  rw [this, Complex.exp_two_pi_mul_I]

/-- `ω^k` for `k ∈ ℤ/8`. -/
noncomputable def omegaPow (k : ZMod 8) : ℂ := ω8 ^ k.val

lemma ω8_pow_mod (n : ℕ) : ω8 ^ (n % 8) = ω8 ^ n := by
  conv_rhs => rw [← Nat.mod_add_div n 8, pow_add, pow_mul, ω8_pow_eight, one_pow, mul_one]

lemma omegaPow_add (a b : ZMod 8) : omegaPow (a + b) = omegaPow a * omegaPow b := by
  simp only [omegaPow, ← pow_add, ZMod.val_add, ω8_pow_mod]

lemma omegaPow_zero : omegaPow 0 = 1 := by simp [omegaPow]

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- `X` on wire `i`. -/
def xGate (i : W) : Matrix (W → F2) (W → F2) ℂ :=
  Matrix.of fun s' s => if s' = Function.update s i (s i + 1) then 1 else 0

/-- `T^k = diag(1, ω^k)` on wire `i`. -/
noncomputable def tPow (k : ZMod 8) (i : W) : Matrix (W → F2) (W → F2) ℂ :=
  Matrix.diagonal fun s => if s i = 1 then omegaPow k else 1

/-- The matrix of a gate. -/
noncomputable def Gate.toMatrix : Gate W → Matrix (W → F2) (W → F2) ℂ
  | .cnot c t _ => Clifford.cnot c t
  | .x i => xGate i
  | .phase k i => tPow k i

/-- The matrix of a circuit: the first gate acts first. -/
noncomputable def circMatrix : List (Gate W) → Matrix (W → F2) (W → F2) ℂ
  | [] => 1
  | g :: C => circMatrix C * g.toMatrix

/-- The matrix sending `|s⟩` to `ω^p |s'⟩` where `f ⟨s, 0⟩ = ⟨s', p⟩`. -/
noncomputable def monomial (f : BState W → BState W) : Matrix (W → F2) (W → F2) ℂ :=
  Matrix.of fun s' s => if s' = (f ⟨s, 0⟩).bits then omegaPow (f ⟨s, 0⟩).phase else 0

omit [Fintype W] in
lemma apply_phase_shift (g : Gate W) (s : W → F2) (p : ZMod 8) :
    g.apply ⟨s, p⟩ = ⟨(g.apply ⟨s, 0⟩).bits, (g.apply ⟨s, 0⟩).phase + p⟩ := by
  cases g <;> simp [Gate.apply]; ring

omit [Fintype W] in
lemma run_phase_shift (C : List (Gate W)) (s : W → F2) (p : ZMod 8) :
    Circuit.run C ⟨s, p⟩ = ⟨(Circuit.run C ⟨s, 0⟩).bits, (Circuit.run C ⟨s, 0⟩).phase + p⟩ := by
  induction C generalizing s p with
  | nil => simp
  | cons g C ih =>
    simp only [Circuit.run_cons]
    have e : g.apply ⟨s, 0⟩ = ⟨(g.apply ⟨s, 0⟩).bits, (g.apply ⟨s, 0⟩).phase⟩ := rfl
    rw [apply_phase_shift g s p, ih, e, ih _ (g.apply ⟨s, 0⟩).phase]
    simp only [BState.mk.injEq, true_and]
    ring

lemma gate_toMatrix_eq (g : Gate W) : g.toMatrix = monomial g.apply := by
  ext s' s
  cases g with
  | cnot c t h => simp [Gate.toMatrix, Clifford.cnot, monomial, Gate.apply, omegaPow_zero]
  | x i => simp [Gate.toMatrix, xGate, monomial, Gate.apply, omegaPow_zero]
  | phase k i =>
    simp only [Gate.toMatrix, tPow, monomial, Gate.apply, Matrix.diagonal_apply, Matrix.of_apply,
      zero_add]
    have hs : s i = 0 ∨ s i = 1 := by generalize s i = z; revert z; decide
    by_cases he : s' = s
    · subst he
      have h0 : bitZ8 0 = 0 := by decide
      have h1 : bitZ8 1 = 1 := by decide
      rcases hs with h | h <;> simp [h, h0, h1, omegaPow_zero]
    · simp [he]

lemma monomial_mul (f g : BState W → BState W)
    (hg : ∀ s p, g ⟨s, p⟩ = ⟨(g ⟨s, 0⟩).bits, (g ⟨s, 0⟩).phase + p⟩) :
    monomial g * monomial f = monomial (g ∘ f) := by
  ext s' s
  simp only [monomial, Matrix.mul_apply, Matrix.of_apply, Function.comp_apply]
  rw [Finset.sum_eq_single (f ⟨s, 0⟩).bits]
  · have hf : f ⟨s, 0⟩ = ⟨(f ⟨s, 0⟩).bits, (f ⟨s, 0⟩).phase⟩ := rfl
    rw [hf, hg (f ⟨s, 0⟩).bits (f ⟨s, 0⟩).phase]
    simp only [ite_true]
    split_ifs <;> simp [omegaPow_add, mul_comm]
  · intro r _ hr; simp [hr]
  · simp

/-- The matrix of a circuit is the monomial matrix of its action on basis states. -/
theorem circMatrix_eq_monomial (C : List (Gate W)) : circMatrix C = monomial (Circuit.run C) := by
  induction C with
  | nil =>
    ext s' s
    simp [circMatrix, monomial, Matrix.one_apply, omegaPow_zero]
  | cons g C ih =>
    rw [circMatrix, ih, gate_toMatrix_eq, monomial_mul _ _ (run_phase_shift C)]
    rfl

/-- The matrix of a circuit on a basis vector. -/
lemma circMatrix_mulVec_single (C : List (Gate W)) (s : W → F2) :
    circMatrix C *ᵥ Pi.single s 1 =
      omegaPow (Circuit.run C ⟨s, 0⟩).phase • Pi.single (Circuit.run C ⟨s, 0⟩).bits 1 := by
  rw [circMatrix_eq_monomial]
  ext s'
  simp only [Matrix.mulVec, dotProduct, monomial, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single s]
  · by_cases h : s' = (Circuit.run C ⟨s, 0⟩).bits
    · subst h; simp
    · simp [h]
  · intro r _ hr; simp [hr]
  · simp

lemma omegaPow_injective : Function.Injective omegaPow := by
  intro a b h
  have hp : IsPrimitiveRoot ω8 8 := by
    simpa [ω8] using Complex.isPrimitiveRoot_exp 8 (by norm_num)
  have := hp.pow_inj (ZMod.val_lt a) (ZMod.val_lt b) h
  exact ZMod.val_injective 8 this

lemma omegaPow_ne_zero (a : ZMod 8) : omegaPow a ≠ 0 := by
  simp [omegaPow, ω8, Complex.exp_ne_zero]

/-- **Matrix form of `Implements`.** A Hadamard-free circuit implements the diagonal gate with
phase function `φ` with clean ancillas exactly when the product of its gate matrices maps every
`|x⟩|0⟩` to `ω^{φ x + c} |x⟩|0⟩`, for one constant `c`. -/
theorem implements_iff_matrix {D A : Type*} [Fintype D] [Fintype A] [DecidableEq D]
    [DecidableEq A] (C : List (Gate (D ⊕ A))) (φ : (D → ZMod 2) → ZMod 8) :
    Circuit.Implements C φ ↔ ∃ c : ZMod 8, ∀ x : D → F2,
      circMatrix C *ᵥ Pi.single (Sum.elim x 0) 1 =
        omegaPow (φ x + c) • Pi.single (Sum.elim x 0) 1 := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, fun x => ?_⟩
    rw [circMatrix_mulVec_single]
    have := hc x
    simp only [Circuit.clean] at this
    rw [this]
  · rintro ⟨c, hc⟩
    refine ⟨c, fun x => ?_⟩
    have h := hc x
    rw [circMatrix_mulVec_single] at h
    set r := Circuit.run C ⟨Sum.elim x 0, 0⟩ with hr
    have hb : r.bits = Sum.elim x 0 := by
      by_contra hne
      have := congrFun h (Sum.elim x 0)
      simp [Ne.symm hne] at this
      exact omegaPow_ne_zero _ this.symm
    have hph : r.phase = φ x + c := by
      have := congrFun h (Sum.elim x 0)
      simp only [hb, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one] at this
      exact omegaPow_injective this
    simp only [Circuit.clean]
    have e : r = ⟨r.bits, r.phase⟩ := rfl
    rw [hr] at e
    rw [e, hb, hph]

/-- **`T`-count of a layer of `m` disjoint `CCZ` gates, matrix form** (arXiv:2610.01024v3,
Theorem 1). Let `C` be a list of gates `CNOT`, `X`, `T^k = diag(1, ω^k)` on the data qubits
`Fin m × Fin 3` and a finite set of ancillas `A`. If the product of their matrices maps every
`|x⟩|0⟩` to `ω^c (-1)^{∑ᵢ xᵢ₀ xᵢ₁ xᵢ₂} |x⟩|0⟩`, then at least `6m + 1` of the gates are `T^k`
with `k` odd. -/
theorem cczLayer_tCount_ge_matrix {m : ℕ} (hm : 1 ≤ m) {A : Type} [Fintype A] [DecidableEq A]
    (C : List (Gate ((Fin m × Fin 3) ⊕ A))) (c : ZMod 8)
    (hC : ∀ x : Fin m × Fin 3 → F2, circMatrix C *ᵥ Pi.single (Sum.elim x 0) 1 =
      (omegaPow c * (-1) ^ (∑ i, x (i, 0) * x (i, 1) * x (i, 2)).val) •
        Pi.single (Sum.elim x 0) 1) :
    6 * m + 1 ≤ Circuit.tCount C := by
  apply Circuit.cczLayer_tCount_ge hm
  rw [implements_iff_matrix]
  refine ⟨c, fun x => ?_⟩
  rw [hC x]
  congr 1
  rw [omegaPow_add, mul_comm, cczPhase_layer]
  congr 1
  rw [← four_sum]
  generalize ∑ i, x (i, 0) * x (i, 1) * x (i, 2) = z
  revert z
  intro z
  rcases (show z = 0 ∨ z = 1 by revert z; decide) with rfl | rfl
  · rw [four_zero, omegaPow_zero, ZMod.val_zero, pow_zero]
  · have h4 : ω8 ^ 4 = -1 := by
      rw [ω8, ← Complex.exp_natCast_mul]
      have : ((4 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / 8) = Real.pi * Complex.I := by
        push_cast; ring
      rw [this, Complex.exp_pi_mul_I]
    have hv : (four 1).val = 4 := by decide
    rw [omegaPow, hv, h4, ZMod.val_one, pow_one]

end TCount
