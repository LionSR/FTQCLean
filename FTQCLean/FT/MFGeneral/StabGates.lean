/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MFGeneral.StabGad
/-!
# Clifford gates as products of rotations (Sections 6.1 and 13.3)

Gottesman, Sections 6.1 and 13.3. Up to scalars the Hadamard gate, the `CNOT` gate and the powers
of the phase gate are products of rotations `1 + i P` and Pauli operators; the measurement of `Z`
projects onto a basis state.

## Main statements

* `rotV_had`, `rotV_cnot`, `rotV_phase`: the gates as products of rotations.
* `proj_meas`, `proj_prep`: the measurement of `Z`, and the preparation of `|0⟩`.
* `tr`: the change of the labels of the qubits.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Sections 6.1, 13.3.
-/

open Finset Matrix

namespace HilbertMB

namespace StabKit

open Pauli HilbertStrip SteaneCh Wire
open PauliFrame.ECCircuit (sgn sgn_add sgn_zero sgn_mul_self)

variable {N Bc : Type} [Fintype N] [DecidableEq N]

/-- The operator `-Z` of the qubit `n`. -/
def nZ (n : N) : Pauli N := GenPauli.scalar 2 * aZ n

/-- The operator `-X` of the qubit `n`. -/
def nX (n : N) : Pauli N := GenPauli.scalar 2 * aX n

omit [DecidableEq N] in
/-- A scalar `±1` keeps involutions. -/
theorem two_mul_sq {P : Pauli N} (h : P * P = 1) :
    GenPauli.scalar 2 * P * (GenPauli.scalar 2 * P) = 1 := by
  rw [mul_assoc, ← mul_assoc P, ← GenPauli.scalar_mul_comm, mul_assoc, h, mul_one,
    ← GenPauli.scalar_add]
  exact GenPauli.scalar_zero

/-- The matrix of `-P`. -/
theorem toMatrix_two_mul (P : Pauli N) : toMatrix (GenPauli.scalar 2 * P) = -toMatrix P := by
  rw [map_mul, toMatrix_scalar, show (2 : ZMod 4).val = 2 from rfl, Complex.I_sq, neg_one_smul,
    neg_mul, Matrix.one_mul]

/-- The matrix of `Z`. -/
theorem toMatrix_aZ (n : N) : toMatrix (aZ n) = on1 n (pauli1 0 1) := toMatrix_ofZ_single n 1

/-- The matrix of `X`. -/
theorem toMatrix_aX (n : N) : toMatrix (aX n) = on1 n (pauli1 1 0) := toMatrix_ofX_single n 1

/-- Operators on one qubit form an algebra. -/
theorem one_add_smul_on1 (n : N) (c : ℂ) (U : Matrix F2 F2 ℂ) :
    1 + c • on1 n U = on1 n (1 + c • U) := by
  ext σ τ
  simp only [on1, Matrix.add_apply, Matrix.smul_apply, of_apply, Matrix.one_apply, smul_eq_mul,
    mul_ite, mul_zero]
  by_cases h : ∀ w, w ≠ n → σ w = τ w
  · simp only [ite_eq_left h]
    congr 1
    refine ite_congr (propext ⟨fun h' => congrFun h' n, fun h' => funext fun w => ?_⟩)
      (fun _ => rfl) fun _ => rfl
    by_cases hw : w = n
    · rw [hw, h']
    · exact h w hw
  · simp only [ite_eq_right h, add_zero]
    exact ite_eq_right fun h' => h fun w _ => congrFun h' w

/-- Scalars of operators on one qubit. -/
theorem smul_on1 (n : N) (c : ℂ) (U : Matrix F2 F2 ℂ) : c • on1 n U = on1 n (c • U) := by
  ext σ τ
  simp only [on1, of_apply, Matrix.smul_apply, smul_eq_mul, mul_ite, mul_zero]

/-- The Hadamard gate on one qubit. -/
theorem had_eq : (1 + -Complex.I • pauli1 0 1) * (1 + -Complex.I • pauli1 1 0) *
    (1 + -Complex.I • pauli1 0 1) = (-2 * Complex.I * ((√2 : ℝ) : ℂ)) • hadM := by
  have h0 : ((√2 : ℝ) : ℂ) ≠ 0 := by simp
  have h1 : (1 + 1 : F2) = 0 := rfl
  ext a c
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one c with rfl | rfl <;>
    simp [Matrix.mul_apply, pauli1, hadM, PauliFrame.FlagHilbert.hadA, F2.sum_univ, h1,
      Matrix.one_apply,
      PauliFrame.ECCircuit.sgn_one] <;> ring_nf <;> simp [Complex.I_sq] <;> ring

/-- **The Hadamard gate** as a product of rotations. -/
theorem rotV_had (θ : Bc → F2) (n : N) : rotV θ [one Bc (nZ n), one Bc (nX n), one Bc (nZ n)] =
    (-2 * Complex.I * ((√2 : ℝ) : ℂ)) • on1 n hadM := by
  have h : ∀ P : Pauli N, (1 : Matrix (N → F2) (N → F2) ℂ) +
      Complex.I • toMatrix (GenPauli.scalar 2 * P) = 1 + -Complex.I • toMatrix P := fun P => by
    rw [toMatrix_two_mul, smul_neg, neg_smul]
  rw [smul_on1, ← had_eq]
  simp only [rotV, enV_one, nZ, nX, h, toMatrix_aZ, toMatrix_aX, one_add_smul_on1, Matrix.one_mul,
    WRun.on1_mul]

/-- The product of the operators `Z` of `a` and `X` of `b`. -/
def zx (a b : N) : Pauli N := aZ a * aX b

omit [Fintype N] in
/-- The operators `Z` and `X` on different qubits commute. -/
theorem commute_zx [Fintype N] {a b : N} (hab : a ≠ b) : Commute (aZ a) (aX b) := by
  rw [Pauli.commute_iff]
  simpa [Symp.form, aZ, aX, GenPauli.toSymp] using hab.symm

/-- The operator `Z ⊗ X` is an involution. -/
theorem zx_sq {a b : N} (hab : a ≠ b) : zx a b * zx a b = 1 := by
  rw [zx, (commute_zx hab).symm.mul_mul_mul_comm, aZ_sq, aX_sq, mul_one]

/-- **The `CNOT` gate** as a product of rotations. -/
theorem rotV_cnot (θ : Bc → F2) {a b : N} (hab : a ≠ b) :
    rotV θ [one Bc (GenPauli.scalar 2 * zx a b), one Bc (aX b), one Bc (aZ a)] =
      (2 * (1 + Complex.I)) • DepthOne.permM (Clifford.cnotMap a b) := by
  have hZ : toMatrix (aZ a) * toMatrix (aZ a) = 1 := by rw [← map_mul, aZ_sq, map_one]
  have hX : toMatrix (aX b) * toMatrix (aX b) = 1 := by rw [← map_mul, aX_sq, map_one]
  have hc : toMatrix (aX b) * toMatrix (aZ a) = toMatrix (aZ a) * toMatrix (aX b) := by
    rw [← map_mul, ← map_mul, (commute_zx hab).eq]
  have h2 : toMatrix (aZ a) + toMatrix (aX b) + 1 - toMatrix (aZ a) * toMatrix (aX b) =
      (2 : ℂ) • DepthOne.permM (Clifford.cnotMap a b) := by
    have hZd : toMatrix (aZ a) = diagonal fun τ : N → F2 => sgn (τ a) := by
      ext σ τ
      rw [Pauli.toMatrix_apply, diagonal_apply]
      by_cases h : σ = τ
      · subst h
        simp [aZ, ← Pauli.phaseChar_toPhase]
        rfl
      · simp [aZ, h]
    have hXp : ∀ σ τ : N → F2, toMatrix (aX b) σ τ = if σ = τ + Pi.single b 1 then 1 else 0 := by
      intro σ τ
      simp [Pauli.toMatrix_apply, aX]
    ext σ τ
    have hne : τ + Pi.single b (1 : F2) ≠ τ := fun h => by
      have := congrFun h b
      simp at this
    have ha : (τ + Pi.single b (1 : F2) : N → F2) a = τ a := by
      rw [Pi.add_apply, Pi.single_eq_of_ne hab, add_zero]
    rw [Matrix.sub_apply, Matrix.add_apply, Matrix.add_apply, hZd, diagonal_mul, hXp,
      Matrix.smul_apply, DepthOne.permM_apply, diagonal_apply, Matrix.one_apply]
    rcases F2.eq_zero_or_eq_one (τ a) with h | h
    · have h6 : Clifford.cnotMap a b τ = τ := by
        rw [Clifford.cnotMap, h, add_zero, Function.update_eq_self]
      rw [h6]
      by_cases h7 : σ = τ
      · subst h7
        rw [ite_eq_right hne.symm]
        simp [h]
        norm_num
      · by_cases h8 : σ = τ + Pi.single b 1
        · rw [h8, ha, h]
          simp
        · simp [h7, h8]
    · have h6 : Clifford.cnotMap a b τ = τ + Pi.single b 1 := by
        funext w
        rw [Clifford.cnotMap, h]
        by_cases hw : w = b
        · rw [hw, Function.update_self, Pi.add_apply, Pi.single_eq_same]
        · rw [Function.update_of_ne hw, Pi.add_apply, Pi.single_eq_of_ne hw, add_zero]
      rw [h6]
      by_cases h7 : σ = τ
      · subst h7
        rw [ite_eq_right hne.symm]
        simp [h, PauliFrame.ECCircuit.sgn_one]
      · by_cases h8 : σ = τ + Pi.single b 1
        · rw [h8, ha, h]
          simp [PauliFrame.ECCircuit.sgn_one]
          norm_num
        · simp [h7, h8]
  rw [mul_comm (2 : ℂ), mul_smul, ← h2]
  simp only [rotV, enV_one, toMatrix_two_mul, zx, Matrix.one_mul]
  rw [map_mul]
  generalize toMatrix (aZ a) = Z at *
  generalize toMatrix (aX b) = X at *
  have h3 : Z * X * (Z * X) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc X, hc, Matrix.mul_assoc Z X X, hX, Matrix.mul_one, hZ]
  have h4 : X * (Z * X) = Z := by rw [← Matrix.mul_assoc, hc, Matrix.mul_assoc, hX, Matrix.mul_one]
  have h5 : Z * (Z * X) = X := by rw [← Matrix.mul_assoc, hZ, Matrix.one_mul]
  have hI := Complex.I_mul_I
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_smul,
    Matrix.smul_mul, smul_neg, Matrix.mul_neg, h3, h4, h5, smul_smul, smul_add, smul_sub]
  match_scalars <;> first
    | linear_combination hI | linear_combination -hI | linear_combination -Complex.I * hI

/-- The phase gates on one qubit. -/
theorem phase_eq (j : ZMod 4) : ∃ c : ℂ, c ≠ 0 ∧
    pauli1 0 (if j.val / 2 = 1 then 1 else 0) *
      (if j.val % 2 = 1 then 1 + -Complex.I • pauli1 0 1 else 1) = c • phaseM j := by
  have h1 : (1 : ZMod 4).val = 1 := rfl
  have h2 : (2 : ZMod 4).val = 2 := rfl
  have h3 : (3 : ZMod 4).val = 3 := rfl
  have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by revert j; decide
  have h5 : (1 : ℂ) - Complex.I ≠ 0 := fun h => by
    have := congrArg Complex.re h
    simp at this
  rcases hj with rfl | rfl | rfl | rfl
  · refine ⟨1, one_ne_zero, ?_⟩
    ext a c
    rcases F2.eq_zero_or_eq_one a with rfl | rfl <;>
      rcases F2.eq_zero_or_eq_one c with rfl | rfl <;>
      simp [pauli1, phaseM]
  · refine ⟨1 - Complex.I, h5, ?_⟩
    ext a c
    rcases F2.eq_zero_or_eq_one a with rfl | rfl <;>
      rcases F2.eq_zero_or_eq_one c with rfl | rfl <;>
      simp [Matrix.mul_apply, pauli1, phaseM, Matrix.one_apply, h1] <;>
      ring_nf
    simp [Complex.I_sq]
    ring
  · refine ⟨1, one_ne_zero, ?_⟩
    ext a c
    rcases F2.eq_zero_or_eq_one a with rfl | rfl <;>
      rcases F2.eq_zero_or_eq_one c with rfl | rfl <;>
      simp [Matrix.mul_apply, pauli1, phaseM, Matrix.one_apply, h2]
  · refine ⟨1 - Complex.I, h5, ?_⟩
    ext a c
    rcases F2.eq_zero_or_eq_one a with rfl | rfl <;>
      rcases F2.eq_zero_or_eq_one c with rfl | rfl <;>
      simp [Matrix.mul_apply, pauli1, phaseM, Matrix.one_apply, h3] <;>
      ring_nf
    simp [Complex.I_sq]
    ring

/-- The projection of the measurement of `Z`. -/
theorem proj_meas (n : N) (b : F2) : 1 + sgn b • toMatrix (aZ n) =
    (2 : ℂ) • on1 n (Matrix.single b b 1) := by
  rw [toMatrix_aZ, one_add_smul_on1, smul_on1]
  congr 1
  ext a c
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one c with rfl | rfl <;>
    simp [pauli1, PauliFrame.ECCircuit.sgn_one] <;>
    norm_num

/-- The projection of the preparation of `|0⟩`. -/
theorem proj_prep (n : N) (b : F2) : toMatrix (pw (aX n) b) * (1 + sgn b • toMatrix (aZ n)) =
    (2 : ℂ) • on1 n (MLoc.ketbra (fun y => if y = 0 then 1 else 0) b) := by
  have h : toMatrix (pw (aX n) b) = on1 n (pauli1 b 0) := by
    rcases F2.eq_zero_or_eq_one b with rfl | rfl
    · rw [pw, ite_eq_right zero_ne_one, ← toMatrix_ofX_single, Pi.single_zero, GenPauli.ofX_zero]
    · rw [pw, ite_eq_left rfl, toMatrix_aX]
  rw [h, proj_meas, Matrix.mul_smul, WRun.on1_mul]
  congr 2
  ext a c
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one c with rfl | rfl <;>
    simp [Matrix.mul_apply, F2.sum_univ, pauli1, MLoc.ketbra, show (1 + 1 : F2) = 0 from rfl]

/-! ### Change of labels -/

variable {B : Type} [Fintype B] [DecidableEq B]

/-- **The change of the labels of the qubits.** -/
def tr (e : N ≃ B) : Matrix (N → F2) (B → F2) ℂ := Matrix.of fun a b => if a = b ∘ e then 1 else 0

omit [Fintype B] [DecidableEq B] in
/-- The product with the change of labels on the right. -/
theorem mul_tr {X : Type} (e : N ≃ B) (G : Matrix X (N → F2) ℂ) (a : X) (b : B → F2) :
    (G * tr e) a b = G a (b ∘ e) := by
  rw [Matrix.mul_apply, sum_eq_single (b ∘ e)]
  · rw [tr, of_apply, ite_eq_left rfl, mul_one]
  · intro c _ hc
    rw [tr, of_apply, ite_eq_right hc, mul_zero]
  · exact fun h => absurd (mem_univ _) h

omit [DecidableEq N] in
/-- The product with the change of labels on the left. -/
theorem tr_mul {X : Type} (e : N ≃ B) (G : Matrix (B → F2) X ℂ) (a : N → F2) (b : X) :
    (tr e * G) a b = G (a ∘ e.symm) b := by
  rw [Matrix.mul_apply, sum_eq_single (a ∘ e.symm)]
  · rw [tr, of_apply, ite_eq_left (by funext n; simp), one_mul]
  · intro c _ hc
    rw [tr, of_apply, ite_eq_right fun h => hc (by rw [h]; funext n; simp), zero_mul]
  · exact fun h => absurd (mem_univ _) h

/-- One-qubit operators and the change of labels. -/
theorem on1_mul_tr (e : N ≃ B) (n : N) (U : Matrix F2 F2 ℂ) :
    on1 n U * tr e = tr e * on1 (e n) U := by
  ext a b
  rw [mul_tr, tr_mul]
  simp only [on1, of_apply, Function.comp_apply, Equiv.symm_apply_apply]
  refine ite_congr (propext ⟨fun h w hw => ?_, fun h w hw => ?_⟩) (fun _ => rfl) fun _ => rfl
  · have := h (e.symm w) fun h' => hw (by rw [← h', Equiv.apply_symm_apply])
    rwa [Equiv.apply_symm_apply] at this
  · have := h (e w) fun h' => hw (e.injective h')
    rwa [Equiv.symm_apply_apply] at this

/-- The `CNOT` gate and the change of labels. -/
theorem cnot_mul_tr (e : N ≃ B) (n m : N) :
    DepthOne.permM (Clifford.cnotMap n m) * tr e =
    tr e * DepthOne.permM (Clifford.cnotMap (e n) (e m)) := by
  ext a b
  rw [mul_tr, tr_mul, DepthOne.permM_apply, DepthOne.permM_apply]
  refine ite_congr (propext ?_) (fun _ => rfl) fun _ => rfl
  have h : Clifford.cnotMap n m (b ∘ e) = Clifford.cnotMap (e n) (e m) b ∘ e := by
    funext w
    simp only [Clifford.cnotMap, Function.comp_apply]
    by_cases hw : w = m
    · rw [hw, Function.update_self, Function.update_self]
    · rw [Function.update_of_ne hw, Function.update_of_ne fun h' => hw (e.injective h')]
      rfl
  rw [h]
  exact ⟨fun h' => by rw [h']; funext w; simp, fun h' => by rw [← h']; funext w; simp⟩

end StabKit

end HilbertMB
