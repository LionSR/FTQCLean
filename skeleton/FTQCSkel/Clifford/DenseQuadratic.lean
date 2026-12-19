/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Clifford.Matrix.Group

/-!
# Diagonal Clifford unitaries

A diagonal unitary `diag(d)` on a register of qubits is in the Clifford group exactly when its
phases are those of a quadratic form with values in `ℤ/4`: along every edge of the cube of basis
states the ratio of the two phases is a fourth root of unity, around every two-dimensional face
the alternating product of the four phases is `±1`, and around every three-dimensional face the
alternating product of the eight phases is `1`. The three conditions involve at most three
qubits at a time; this is what reduces Theorem 6.9 for diagonal gates to registers of at most
three qubits (`FTQCSkel.Clifford.DenseDiagonal`).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft),
Section 6.5, Theorem 6.9, p. 107 (the characterization is not printed in the book; it is used
for the case of Theorem 6.9 in which the extra gate is diagonal).

## Main definitions

* `CliffordDense.IsQuadraticPhase`: the three conditions on the diagonal entries.

## Main statements

* `CliffordDense.diagonal_mem_clifford_iff`: a diagonal unitary is Clifford exactly when its
  entries form a quadratic phase.
-/

open Matrix

namespace CliffordDense

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The entries `d` of a diagonal matrix on the register `κ` form a **quadratic phase** if
flipping one qubit multiplies the entry by a fourth root of unity, the alternating product of
the entries around a square of two distinct qubits is `±1`, and the alternating product around
a cube of three distinct qubits is `1`. The conditions are written without division. -/
def IsQuadraticPhase (d : (κ → F2) → ℂ) : Prop :=
  (∀ x j, d (x + Pi.single j 1) ^ 4 = d x ^ 4) ∧
  (∀ x j k, j ≠ k → (d x * d (x + Pi.single j 1 + Pi.single k 1)) ^ 2 =
    (d (x + Pi.single j 1) * d (x + Pi.single k 1)) ^ 2) ∧
  ∀ x j k l, j ≠ k → j ≠ l → k ≠ l →
    d x * d (x + Pi.single j 1 + Pi.single k 1) * d (x + Pi.single j 1 + Pi.single l 1) *
        d (x + Pi.single k 1 + Pi.single l 1) =
      d (x + Pi.single j 1) * d (x + Pi.single k 1) * d (x + Pi.single l 1) *
        d (x + Pi.single j 1 + Pi.single k 1 + Pi.single l 1)

/-! ### Signs, unit vectors and diagonal unitaries -/

/-- The sign `(-1)^(a + b)` of a sum of bits is the product of the two signs. -/
private theorem neg_one_pow_val_add (a b : F2) :
    (-1 : ℂ) ^ (a + b).val = (-1) ^ a.val * (-1) ^ b.val := by
  simp only [← Pauli.phaseChar_toPhase, map_add, AddChar.map_add_eq_mul]

/-- The square of a sign is one. -/
private theorem neg_one_pow_sq (n : ℕ) : ((-1 : ℂ) ^ n) ^ 2 = 1 := by
  rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]

/-- The fourth power of a sign is one. -/
private theorem neg_one_pow_pow_four (n : ℕ) : ((-1 : ℂ) ^ n) ^ 4 = 1 := by
  rw [show 4 = 2 * 2 from rfl, pow_mul, neg_one_pow_sq, one_pow]

/-- Every fourth root of unity is a qubit phase `i^k`. -/
private theorem exists_phaseChar_eq {c : ℂ} (hc : c ^ 4 = 1) :
    ∃ k : ZMod 4, Pauli.phaseChar k = c := by
  obtain ⟨i, hi, rfl⟩ := Complex.isPrimitiveRoot_I.eq_pow_of_pow_eq_one hc
  exact ⟨i, by rw [Pauli.phaseChar_apply, ZMod.val_natCast, Nat.mod_eq_of_lt hi]⟩

omit [Fintype κ] in
/-- A property of binary vectors that holds at zero, is preserved by sums and holds at every
unit vector holds at every binary vector. -/
private theorem vec_induction [Finite κ] {p : (κ → F2) → Prop} (h0 : p 0)
    (hadd : ∀ a b, p a → p b → p (a + b)) (hs : ∀ j, p (Pi.single j 1)) (a : κ → F2) : p a := by
  have := Fintype.ofFinite κ
  rw [← Finset.univ_sum_single a]
  refine Finset.sum_induction _ p hadd h0 fun j _ => ?_
  rcases F2.eq_zero_or_eq_one (a j) with h | h <;> rw [h]
  · rwa [Pi.single_zero]
  · exact hs j

omit [Fintype κ] in
/-- A function on binary vectors that does not change when one bit is flipped is constant. -/
private theorem apply_eq_of_forall_add_single [Finite κ] {β : Type*} {f : (κ → F2) → β}
    (hf : ∀ x j, f (x + Pi.single j 1) = f x) (x : κ → F2) : f x = f 0 := by
  have key : ∀ a y, f (y + a) = f y :=
    vec_induction (p := fun a => ∀ y, f (y + a) = f y) (fun y => by rw [add_zero])
      (fun a b ha hb y => by rw [← add_assoc, hb, ha]) fun j y => hf y j
  simpa using key x 0

omit [Fintype κ] in
/-- Flipping the same bit twice changes nothing. -/
private theorem add_single_add_single_self (x : κ → F2) (j : κ) :
    x + Pi.single j 1 + Pi.single j 1 = x := by
  rw [add_assoc, F2.vec_add_self, add_zero]

/-- The entries of a diagonal unitary have modulus one. -/
theorem mul_star_self_of_diagonal {V : Matrix.unitaryGroup (κ → F2) ℂ} {d : (κ → F2) → ℂ}
    (hV : (V : Matrix (κ → F2) (κ → F2) ℂ) = Matrix.diagonal d) (x : κ → F2) :
    d x * star (d x) = 1 := by
  have h := congrFun (congrFun (Clifford.mul_conjTranspose_self V) x) x
  rwa [hV, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq,
    Matrix.one_apply_eq] at h

/-- The entries of the conjugate `diag(d) M diag(d)†` of a matrix `M`. -/
theorem diagonal_mul_mul_conjTranspose_apply (d : (κ → F2) → ℂ)
    (M : Matrix (κ → F2) (κ → F2) ℂ) (t s : κ → F2) :
    (Matrix.diagonal d * M * (Matrix.diagonal d)ᴴ) t s = d t * M t s * star (d s) := by
  rw [Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul]
  rfl

/-! ### Diagonal Clifford unitaries are quadratic phases -/

/-- If conjugation by a diagonal unitary `diag(d)` sends `X^a` to a Pauli matrix, then the
translate of `d` by `a` is `d` times a fourth root of unity and a sign character. -/
theorem exists_translate_of_mem_clifford {V : Matrix.unitaryGroup (κ → F2) ℂ}
    {d : (κ → F2) → ℂ} (hV : (V : Matrix (κ → F2) (κ → F2) ℂ) = Matrix.diagonal d)
    (hVC : V ∈ Clifford κ) (a : κ → F2) :
    ∃ c : ℂ, ∃ z : κ → F2, c ^ 4 = 1 ∧
      ∀ x, d (x + a) = c * (-1 : ℂ) ^ (z ⬝ᵥ x).val * d x := by
  have hu := mul_star_self_of_diagonal hV
  obtain ⟨Q, hQ⟩ := Clifford.mem_iff.mp hVC (GenPauli.ofX a)
  refine ⟨Complex.I ^ Q.phase.val, Q.z, ?_, fun x => ?_⟩
  · rw [← pow_mul, mul_comm, pow_mul, Complex.I_pow_four, one_pow]
  have h := congrFun (congrFun hQ (x + a)) x
  rw [hV, diagonal_mul_mul_conjTranspose_apply, Pauli.toMatrix_apply, Pauli.toMatrix_apply] at h
  simp only [GenPauli.ofX_x, GenPauli.ofX_z, GenPauli.ofX_phase, ZMod.val_zero, pow_zero,
    zero_dotProduct, mul_one, ↓reduceIte] at h
  split_ifs at h
  · linear_combination d x * h - d (x + a) * hu x
  · have : (1 : ℂ) = 0 := by
      linear_combination -(d x * star (d x)) * hu (x + a) - hu x + (star (d (x + a)) * d x) * h
    exact absurd this one_ne_zero

/-- A function whose translates by unit vectors are the function times a fourth root of unity
and a sign character is a quadratic phase. -/
theorem isQuadraticPhase_of_forall_translate {d : (κ → F2) → ℂ}
    (h : ∀ j, ∃ c : ℂ, ∃ z : κ → F2, c ^ 4 = 1 ∧
      ∀ x, d (x + Pi.single j 1) = c * (-1 : ℂ) ^ (z ⬝ᵥ x).val * d x) :
    IsQuadraticPhase d := by
  refine ⟨fun x j => ?_, fun x j k _ => ?_, fun x j k l _ _ _ => ?_⟩ <;>
    obtain ⟨c, z, hc, hj⟩ := h j
  · rw [hj, mul_pow, mul_pow, hc, neg_one_pow_pow_four, one_mul, one_mul]
  · rw [add_right_comm x (Pi.single j 1), hj, hj]
    linear_combination (c * d x * d (x + Pi.single k 1)) ^ 2 *
      (neg_one_pow_sq (z ⬝ᵥ (x + Pi.single k 1)).val - neg_one_pow_sq (z ⬝ᵥ x).val)
  · rw [show x + Pi.single j 1 + Pi.single k 1 + Pi.single l 1 =
        x + Pi.single k 1 + Pi.single l 1 + Pi.single j 1 by abel,
      add_right_comm x (Pi.single j 1) (Pi.single k 1),
      add_right_comm x (Pi.single j 1) (Pi.single l 1), hj, hj, hj, hj]
    simp only [dotProduct_add, neg_one_pow_val_add]
    ring

/-- The entries of a diagonal Clifford unitary form a quadratic phase. -/
theorem isQuadraticPhase_of_mem_clifford {V : Matrix.unitaryGroup (κ → F2) ℂ}
    {d : (κ → F2) → ℂ} (hV : (V : Matrix (κ → F2) (κ → F2) ℂ) = Matrix.diagonal d)
    (hVC : V ∈ Clifford κ) : IsQuadraticPhase d :=
  isQuadraticPhase_of_forall_translate fun j =>
    exists_translate_of_mem_clifford hV hVC (Pi.single j 1)

/-! ### Quadratic phases have translates of the same form -/

omit [Fintype κ] in
/-- The three conditions of a quadratic phase in one: for all qubits `j`, `k`, `l`, distinct or
not, the alternating product of `d` around the cube spanned by the three unit vectors is one. -/
theorem IsQuadraticPhase.cube {d : (κ → F2) → ℂ} (hd : IsQuadraticPhase d) (x : κ → F2)
    (j k l : κ) :
    d x * d (x + Pi.single j 1 + Pi.single k 1) * d (x + Pi.single j 1 + Pi.single l 1) *
        d (x + Pi.single k 1 + Pi.single l 1) =
      d (x + Pi.single j 1) * d (x + Pi.single k 1) * d (x + Pi.single l 1) *
        d (x + Pi.single j 1 + Pi.single k 1 + Pi.single l 1) := by
  obtain ⟨h1, h2, h3⟩ := hd
  rcases eq_or_ne j k with rfl | hjk
  · rcases eq_or_ne j l with rfl | hjl
    · simp only [add_single_add_single_self]
      linear_combination -h1 x j
    · simp only [add_single_add_single_self]
      linear_combination h2 x j l hjl
  rcases eq_or_ne j l with rfl | hjl
  · rw [add_right_comm (x + Pi.single j 1) (Pi.single k 1), add_single_add_single_self,
      add_right_comm x (Pi.single k 1)]
    linear_combination h2 x j k hjk
  rcases eq_or_ne k l with rfl | hkl
  · simp only [add_single_add_single_self]
    linear_combination h2 x j k hjk
  exact h3 x j k l hjk hjl hkl

/-- For a nowhere vanishing quadratic phase `d` and a qubit `j`, the translate of `d` by the
unit vector `e_j` is `d` times a fourth root of unity and a sign character. -/
theorem exists_translate_single_of_isQuadraticPhase {d : (κ → F2) → ℂ}
    (hd : IsQuadraticPhase d) (hne : ∀ x, d x ≠ 0) (j : κ) :
    ∃ c : ℂ, ∃ z : κ → F2, c ^ 4 = 1 ∧
      ∀ x, d (x + Pi.single j 1) = c * (-1 : ℂ) ^ (z ⬝ᵥ x).val * d x := by
  obtain ⟨r, hr⟩ : ∃ r : (κ → F2) → ℂ, ∀ x, r x = d (x + Pi.single j 1) / d x :=
    ⟨_, fun _ => rfl⟩
  have hr0 : ∀ x, r x ≠ 0 := fun x => by rw [hr]; exact div_ne_zero (hne _) (hne x)
  have hcube : ∀ x k l, r (x + Pi.single k 1 + Pi.single l 1) * r x =
      r (x + Pi.single k 1) * r (x + Pi.single l 1) := by
    intro x k l
    rw [hr, hr, hr, hr, div_mul_div_comm, div_mul_div_comm,
      div_eq_div_iff (mul_ne_zero (hne _) (hne _)) (mul_ne_zero (hne _) (hne _)),
      show x + Pi.single k 1 + Pi.single l 1 + Pi.single j 1 =
        x + Pi.single j 1 + Pi.single k 1 + Pi.single l 1 by abel,
      add_right_comm x (Pi.single k 1), add_right_comm x (Pi.single l 1)]
    linear_combination -hd.cube x j k l
  have hsign : ∀ k, ∃ b : F2, ∀ x, r (x + Pi.single k 1) = (-1 : ℂ) ^ b.val * r x := by
    intro k
    have hs : ∀ x, r (x + Pi.single k 1) / r x = r (0 + Pi.single k 1) / r 0 :=
      apply_eq_of_forall_add_single (f := fun x => r (x + Pi.single k 1) / r x) fun x l => by
        rw [div_eq_div_iff (hr0 _) (hr0 _), add_right_comm x (Pi.single l 1)]
        exact hcube x k l
    have hsq : r (0 + Pi.single k 1) / r 0 * (r (0 + Pi.single k 1) / r 0) = 1 := by
      have := hcube 0 k k
      rw [add_single_add_single_self] at this
      rw [div_mul_div_comm, div_eq_one_iff_eq (mul_ne_zero (hr0 0) (hr0 0)), ← this]
    rcases mul_self_eq_one_iff.mp hsq with h | h
    · refine ⟨0, fun x => ?_⟩
      rw [ZMod.val_zero, pow_zero, one_mul, ← div_eq_one_iff_eq (hr0 x), hs, h]
    · refine ⟨1, fun x => ?_⟩
      rw [ZMod.val_one, pow_one, ← div_eq_iff (hr0 x), hs, h]
  choose z hz using hsign
  have hchar : ∀ a x, r (x + a) = (-1 : ℂ) ^ (z ⬝ᵥ a).val * r x :=
    vec_induction (p := fun a => ∀ x, r (x + a) = (-1 : ℂ) ^ (z ⬝ᵥ a).val * r x)
      (fun x => by simp)
      (fun a b ha hb x => by
        rw [← add_assoc, hb, ha, dotProduct_add, neg_one_pow_val_add]
        ring)
      fun k x => by rw [hz, dotProduct_single, mul_one]
  refine ⟨r 0, z, ?_, fun x => ?_⟩
  · rw [hr, div_pow, hd.1, div_self (pow_ne_zero 4 (hne 0))]
  · have hx := hchar x 0
    rw [zero_add, hr x, div_eq_iff (hne x)] at hx
    rw [hx]
    ring

/-- For a quadratic phase `d`, the translate of `d` by any `a` is `d` times a fourth root of
unity and a sign character. -/
theorem exists_translate_of_isQuadraticPhase {d : (κ → F2) → ℂ} (hd : IsQuadraticPhase d)
    (a : κ → F2) :
    ∃ c : ℂ, ∃ z : κ → F2, c ^ 4 = 1 ∧
      ∀ x, d (x + a) = c * (-1 : ℂ) ^ (z ⬝ᵥ x).val * d x := by
  have h4 : ∀ x, d x ^ 4 = d 0 ^ 4 :=
    apply_eq_of_forall_add_single (f := fun x => d x ^ 4) hd.1
  by_cases h0 : d 0 = 0
  · have hz : ∀ x, d x = 0 := fun x => pow_eq_zero_iff (n := 4) (by norm_num) |>.mp
      (by rw [h4, h0, zero_pow (by norm_num)])
    exact ⟨1, 0, one_pow 4, fun x => by rw [hz, hz, mul_zero]⟩
  have hne : ∀ x, d x ≠ 0 := fun x hx => h0 <| pow_eq_zero_iff (n := 4) (by norm_num) |>.mp
    (by rw [← h4 x, hx, zero_pow (by norm_num)])
  refine vec_induction
    (p := fun a => ∃ c : ℂ, ∃ z : κ → F2, c ^ 4 = 1 ∧
      ∀ x, d (x + a) = c * (-1 : ℂ) ^ (z ⬝ᵥ x).val * d x)
    ⟨1, 0, one_pow 4, fun x => by simp⟩ ?_
    (exists_translate_single_of_isQuadraticPhase hd hne) a
  rintro a b ⟨ca, za, hca, ha⟩ ⟨cb, zb, hcb, hb⟩
  refine ⟨ca * cb * (-1 : ℂ) ^ (zb ⬝ᵥ a).val, za + zb, ?_, fun x => ?_⟩
  · rw [mul_pow, mul_pow, hca, hcb, neg_one_pow_pow_four, one_mul, one_mul]
  · rw [← add_assoc, hb, ha, dotProduct_add, add_dotProduct, neg_one_pow_val_add,
      neg_one_pow_val_add]
    ring

/-! ### Quadratic phases are diagonal Clifford unitaries -/

/-- A diagonal unitary whose entries form a quadratic phase is a Clifford unitary. -/
theorem mem_clifford_of_isQuadraticPhase {V : Matrix.unitaryGroup (κ → F2) ℂ}
    {d : (κ → F2) → ℂ} (hV : (V : Matrix (κ → F2) (κ → F2) ℂ) = Matrix.diagonal d)
    (hd : IsQuadraticPhase d) : V ∈ Clifford κ := by
  have hu := mul_star_self_of_diagonal hV
  refine Clifford.mem_iff.mpr fun P => ?_
  obtain ⟨c, z, hc, h⟩ := exists_translate_of_isQuadraticPhase hd P.x
  obtain ⟨m, rfl⟩ := exists_phaseChar_eq hc
  refine ⟨⟨P.x, P.z + z, P.phase + m⟩, ?_⟩
  ext t s
  rw [hV, diagonal_mul_mul_conjTranspose_apply, Pauli.toMatrix_apply, Pauli.toMatrix_apply]
  split_ifs with hts
  · subst hts
    rw [h s, ← Pauli.phaseChar_apply, ← Pauli.phaseChar_apply, AddChar.map_add_eq_mul,
      add_dotProduct, neg_one_pow_val_add]
    linear_combination (Pauli.phaseChar m * (-1 : ℂ) ^ (z ⬝ᵥ s).val * Pauli.phaseChar P.phase *
      (-1 : ℂ) ^ (P.z ⬝ᵥ s).val) * hu s
  · rw [mul_zero, zero_mul]

/-- **Diagonal Clifford unitaries.** A diagonal unitary is in the Clifford group exactly when
its entries form a quadratic phase. -/
theorem diagonal_mem_clifford_iff {V : Matrix.unitaryGroup (κ → F2) ℂ} {d : (κ → F2) → ℂ}
    (hV : (V : Matrix (κ → F2) (κ → F2) ℂ) = Matrix.diagonal d) :
    V ∈ Clifford κ ↔ IsQuadraticPhase d :=
  ⟨isQuadraticPhase_of_mem_clifford hV, mem_clifford_of_isQuadraticPhase hV⟩

end CliffordDense
