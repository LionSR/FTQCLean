/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.OctagonCode.Intervals

/-!
# A family of triangular `4.8.8` color codes

For `k ≥ 1` and `d = 2 k + 1` we define a self-dual CSS code with weight-four squares and octagons
of weight at most eight on a triangle cut from the `4.8.8` lattice. The centres of the octagons are
the points `(a, b)` with `0 ≤ b < a` and `a + b ≤ 2 k`, in two colours by the parity of `a + b`. The
squares are the unit cells `(x, y)` with lower left corner in the same range and `x + y < 2 k`; each
carries four qubits, one on each side, and a qubit belongs to the octagons at the two ends of its
side. The base `b = 0` carries `2 k + 1` more qubits; the qubit `i` belongs to the octagons `(i, 0)`
and `(i + 1, 0)`. Octagons outside the range are left out.

The code has `4 k² + 2 k + 1 = d² - d + 1` qubits. It is larger than the usual triangular `4.8.8`
code with `(d² - 1) / 2 + d` qubits (`ColorCode2D.tri17`, `ColorCode2D.tri49`), whose legs run in
another direction, and some octagons at the legs have weight six, so it is not doubly even. The
member `d = 9`, a `[[73, 1, 9]]` code, is drawn in H. Bombin, *An introduction to topological
quantum codes*, arXiv:1311.0277, in the figure of the triangular code.

## Main definitions

* `OctagonCode.Qubit`, `OctagonCode.Face`, `OctagonCode.check`: the qubits and the check matrix.
* `OctagonCode.code`: the CSS code.

## Main statements

* `OctagonCode.check_mul_transpose`: the checks commute.
-/

open Finset Matrix

namespace OctagonCode

variable (k : ℕ)

/-- The squares. -/
abbrev Sq : Type :=
  {p : ℕ × ℕ // p ∈ (range (2 * k) ×ˢ range k).filter fun p => p.2 < p.1 ∧ p.1 + p.2 < 2 * k}

/-- The octagons. -/
abbrev Oct : Type :=
  {p : ℕ × ℕ // p ∈ (range (2 * k + 1) ×ˢ range k).filter fun p => p.2 < p.1 ∧ p.1 + p.2 ≤ 2 * k}

/-- The qubits: `2 k + 1` on the base, and four on each square. -/
abbrev Qubit : Type := Fin (2 * k + 1) ⊕ Sq k × Bool × Bool

/-- The faces: squares and octagons. -/
abbrev Face : Type := Sq k ⊕ Oct k

variable {k}

theorem mem_sq {p : ℕ × ℕ} : p ∈ ((range (2 * k) ×ˢ range k).filter fun p =>
    p.2 < p.1 ∧ p.1 + p.2 < 2 * k) ↔ p.2 < p.1 ∧ p.1 + p.2 < 2 * k := by
  simp only [mem_filter, mem_product, mem_range]
  omega

theorem mem_oct {p : ℕ × ℕ} : p ∈ ((range (2 * k + 1) ×ˢ range k).filter fun p =>
    p.2 < p.1 ∧ p.1 + p.2 ≤ 2 * k) ↔ p.2 < p.1 ∧ p.1 + p.2 ≤ 2 * k := by
  simp only [mem_filter, mem_product, mem_range]
  omega

/-- The corners of the unit cell `p` on its main diagonal. -/
def diag (p : ℕ × ℕ) (m : Bool) : ℕ × ℕ := if m then (p.1 + 1, p.2 + 1) else p

/-- The other two corners of the unit cell `p`. -/
def anti (p : ℕ × ℕ) (n : Bool) : ℕ × ℕ := if n then (p.1, p.2 + 1) else (p.1 + 1, p.2)

/-- `1` if the two points agree and `0` otherwise. -/
def eqv (v w : ℕ × ℕ) : F2 := if v = w then 1 else 0

/-- The row of an octagon. The four sides of a unit cell are labelled by their two corners, one on
each diagonal. -/
def octRow (v : ℕ × ℕ) : Qubit k → F2
  | .inl i => eqv v (i, 0) + eqv v (i + 1, 0)
  | .inr (p, m, n) => eqv v (diag p.val m) + eqv v (anti p.val n)

/-- The row of a square. -/
def sqRow (p : Sq k) : Qubit k → F2
  | .inl _ => 0
  | .inr (q, _, _) => if q = p then 1 else 0

variable (k) in
/-- The check matrix. -/
def check : Matrix (Face k) (Qubit k) F2 := Matrix.of fun
  | .inl p => sqRow p
  | .inr v => octRow v.val

/-! ### Overlaps -/

/-- The overlap of a vector with a square. -/
theorem sqRow_dot (p : Sq k) (c : Qubit k → F2) :
    sqRow p ⬝ᵥ c = ∑ m, ∑ n, c (.inr (p, m, n)) := by
  rw [dotProduct, Fintype.sum_sum_type]
  simp only [sqRow, zero_mul, sum_const_zero, zero_add, Fintype.sum_prod_type, ite_mul, one_mul]
  rw [sum_eq_single p]
  · simp
  · intro q _ hq
    simp [hq]
  · simp

/-- The overlap of a vector with an octagon. -/
theorem octRow_dot (v : ℕ × ℕ) (c : Qubit k → F2) :
    octRow v ⬝ᵥ c = (∑ i : Fin (2 * k + 1), (eqv v (i, 0) + eqv v (i + 1, 0)) * c (.inl i)) +
      ∑ p : Sq k, ((∑ m, eqv v (diag p.val m) * ∑ n, c (.inr (p, m, n))) +
        ∑ n, eqv v (anti p.val n) * ∑ m, c (.inr (p, m, n))) := by
  rw [dotProduct, Fintype.sum_sum_type]
  congr 1
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun p _ => ?_
  simp only [octRow, Fintype.sum_prod_type, Fintype.sum_bool]
  ring

theorem sq_dot_sq (p q : Sq k) : sqRow p ⬝ᵥ sqRow q = 0 := by
  rw [sqRow_dot]
  simp only [sqRow, Fintype.sum_bool]
  by_cases h : p = q
  · simp only [h, ↓reduceIte]; decide
  · simp [h]

theorem two_mul_F2 (a : F2) : a + a = 0 := CharTwo.add_self_eq_zero a

theorem sq_dot_oct (p : Sq k) (v : ℕ × ℕ) : sqRow p ⬝ᵥ octRow v = 0 := by
  rw [sqRow_dot]
  simp only [octRow, Fintype.sum_bool]
  linear_combination two_mul_F2 (eqv v (diag p.val true)) + two_mul_F2 (eqv v (diag p.val false)) +
    two_mul_F2 (eqv v (anti p.val true)) + two_mul_F2 (eqv v (anti p.val false))

/-- `1` if the point is a square and `0` otherwise. -/
def isSq (k : ℕ) (p : ℕ × ℕ) : F2 := if p.2 < p.1 ∧ p.1 + p.2 < 2 * k then 1 else 0

/-- A sum over the squares with one corner given. -/
theorem sum_corner (g : ℕ × ℕ → F2) (w : ℕ × ℕ → ℕ × ℕ) (hw : Function.Injective w) (v : ℕ × ℕ) :
    (∀ p, w p = v → ∑ q : Sq k, eqv v (w q.val) * g q.val = isSq k p * g p) ∧
      ((∀ p, w p ≠ v) → ∑ q : Sq k, eqv v (w q.val) * g q.val = 0) := by
  constructor
  · rintro p rfl
    by_cases hp : p.2 < p.1 ∧ p.1 + p.2 < 2 * k
    · rw [sum_eq_single (⟨p, mem_sq.2 hp⟩ : Sq k)]
      · simp [eqv, isSq, hp]
      · intro q _ hq
        have : w p ≠ w q.val := fun h => hq (Subtype.ext (hw h).symm)
        simp [eqv, this]
      · simp
    · rw [sum_eq_zero, isSq, ite_eq_right hp, zero_mul]
      intro q _
      have : w p ≠ w q.val := fun h => hp (by rw [hw h]; exact mem_sq.1 q.property)
      simp [eqv, this]
  · intro h
    refine sum_eq_zero fun q _ => ?_
    simp [eqv, (h q.val).symm]

theorem isSq_mul {p w u u' : ℕ × ℕ}
    (h : ¬ (p.2 < p.1 ∧ p.1 + p.2 < 2 * k) → w ≠ u ∧ w ≠ u') :
    isSq k p * (eqv w u + eqv w u') = eqv w u + eqv w u' := by
  by_cases hp : p.2 < p.1 ∧ p.1 + p.2 < 2 * k
  · rw [isSq, ite_eq_left hp, one_mul]
  · obtain ⟨h1, h2⟩ := h hp
    simp [eqv, h1, h2]

theorem oct_dot_oct {v w : ℕ × ℕ} (hv : v.2 < v.1 ∧ v.1 + v.2 ≤ 2 * k)
    (hw : w.2 < w.1 ∧ w.1 + w.2 ≤ 2 * k) : (octRow v : Qubit k → F2) ⬝ᵥ octRow w = 0 := by
  obtain ⟨a, b⟩ := v
  obtain ⟨a', b'⟩ := w
  dsimp only at hv hw
  rw [octRow_dot]
  -- the overlaps inside one square
  have h1 : ∀ p : ℕ × ℕ, ∀ m, ∑ n, (eqv (a', b') (diag p m) + eqv (a', b') (anti p n)) =
      eqv (a', b') (anti p true) + eqv (a', b') (anti p false) := fun p m => by
    rw [Fintype.sum_bool]
    linear_combination two_mul_F2 (eqv (a', b') (diag p m))
  have h2 : ∀ p : ℕ × ℕ, ∀ n, ∑ m, (eqv (a', b') (diag p m) + eqv (a', b') (anti p n)) =
      eqv (a', b') (diag p true) + eqv (a', b') (diag p false) := fun p n => by
    rw [Fintype.sum_bool]
    linear_combination two_mul_F2 (eqv (a', b') (anti p n))
  simp only [octRow, h1, h2, Fintype.sum_bool, sum_add_distrib]
  -- the base
  have hb : ∑ i : Fin (2 * k + 1), (eqv (a, b) (i, 0) + eqv (a, b) (i + 1, 0)) *
      (eqv (a', b') (i, 0) + eqv (a', b') (i + 1, 0)) =
      if b = 0 ∧ b' = 0 ∧ (a = a' + 1 ∨ a' = a + 1) then 1 else 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun i => (eqv (a, b) (i, 0) + eqv (a, b) (i + 1, 0)) *
      (eqv (a', b') (i, 0) + eqv (a', b') (i + 1, 0)))]
    by_cases hb0 : b = 0
    · subst hb0
      obtain ⟨a, rfl⟩ : ∃ n, a = n + 1 := ⟨a - 1, by omega⟩
      have hsub : ({a, a + 1} : Finset ℕ) ⊆ range (2 * k + 1) := by
        intro i hi
        simp only [mem_insert, mem_singleton] at hi
        rw [mem_range]
        omega
      rw [← sum_subset hsub]
      · rw [sum_pair (by omega)]
        simp only [eqv, Prod.mk.injEq, and_true, true_and]
        split_ifs <;> first | rfl | omega
      · intro i _ hi
        simp only [mem_insert, mem_singleton, not_or] at hi
        have h3 : ¬ (a + 1 = i) := by omega
        simp [eqv, h3, Ne.symm hi.1]
    · rw [sum_eq_zero, ite_eq_right (by omega)]
      intro i _
      simp [eqv, hb0]
  rw [hb]
  have inj1 : Function.Injective fun p => diag p true := fun p q h => by
    simp only [diag, ↓reduceIte, Prod.mk.injEq] at h
    exact Prod.ext (by omega) (by omega)
  have inj2 : Function.Injective fun p => diag p false := fun p q h => by simpa [diag] using h
  have inj3 : Function.Injective fun p => anti p true := fun p q h => by
    simp only [anti, ↓reduceIte, Prod.mk.injEq] at h
    exact Prod.ext (by omega) (by omega)
  have inj4 : Function.Injective fun p => anti p false := fun p q h => by
    simp only [anti, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at h
    exact Prod.ext (by omega) (by omega)
  have s2 := (sum_corner (k := k)
    (fun p => eqv (a', b') (anti p true) + eqv (a', b') (anti p false)) _ inj2 (a, b)).1 (a, b)
      (by simp [diag])
  have s4 := (sum_corner (k := k)
    (fun p => eqv (a', b') (diag p true) + eqv (a', b') (diag p false)) _ inj4 (a, b)).1 (a - 1, b)
      (by simp [anti]; omega)
  have e2 : isSq k (a, b) * (eqv (a', b') (a, b + 1) + eqv (a', b') (a + 1, b)) =
      eqv (a', b') (a, b + 1) + eqv (a', b') (a + 1, b) := isSq_mul fun h => by
    simp only [ne_eq, Prod.mk.injEq]
    omega
  have e4 : isSq k (a - 1, b) * (eqv (a', b') (a - 1 + 1, b + 1) + eqv (a', b') (a - 1, b)) =
      eqv (a', b') (a - 1 + 1, b + 1) + eqv (a', b') (a - 1, b) := isSq_mul fun h => by
    simp only [ne_eq, Prod.mk.injEq]
    omega
  have ha : a - 1 + 1 = a := by omega
  have s2' := s2.trans e2
  have s4' := s4.trans e4
  rw [ha] at s4'
  rw [s2', s4']
  by_cases hb0 : b = 0
  · have s1 := (sum_corner (k := k)
      (fun p => eqv (a', b') (anti p true) + eqv (a', b') (anti p false)) _ inj1 (a, b)).2
        fun p h => by simp [diag, hb0] at h
    have s3 := (sum_corner (k := k)
      (fun p => eqv (a', b') (diag p true) + eqv (a', b') (diag p false)) _ inj3 (a, b)).2
        fun p h => by simp [anti, hb0] at h
    rw [s1, s3]
    have hE : (if b = 0 ∧ b' = 0 ∧ (a = a' + 1 ∨ a' = a + 1) then (1 : F2) else 0) =
        eqv (a', b') (a + 1, b) + eqv (a', b') (a - 1, b) := by
      simp only [eqv, Prod.mk.injEq]
      split_ifs <;> first | rfl | omega
    rw [hE]
    linear_combination two_mul_F2 (eqv (a', b') (a + 1, b)) + two_mul_F2 (eqv (a', b') (a - 1, b)) +
      two_mul_F2 (eqv (a', b') (a, b + 1))
  · have s1 := (sum_corner (k := k)
      (fun p => eqv (a', b') (anti p true) + eqv (a', b') (anti p false)) _ inj1 (a, b)).1
        (a - 1, b - 1) (by simp [diag]; omega)
    have s3 := (sum_corner (k := k)
      (fun p => eqv (a', b') (diag p true) + eqv (a', b') (diag p false)) _ inj3 (a, b)).1
        (a, b - 1) (by simp [anti]; omega)
    have e1 : isSq k (a - 1, b - 1) *
        (eqv (a', b') (a - 1, b - 1 + 1) + eqv (a', b') (a - 1 + 1, b - 1)) =
        eqv (a', b') (a - 1, b - 1 + 1) + eqv (a', b') (a - 1 + 1, b - 1) := isSq_mul fun h => by
      simp only [ne_eq, Prod.mk.injEq]
      omega
    have e3 : isSq k (a, b - 1) *
        (eqv (a', b') (a + 1, b - 1 + 1) + eqv (a', b') (a, b - 1)) =
        eqv (a', b') (a + 1, b - 1 + 1) + eqv (a', b') (a, b - 1) := isSq_mul fun h => by
      simp only [ne_eq, Prod.mk.injEq]
      omega
    have hb' : b - 1 + 1 = b := by omega
    have s1' := s1.trans e1
    have s3' := s3.trans e3
    rw [ha, hb'] at s1'
    rw [hb'] at s3'
    rw [s1', s3', ite_eq_right (by omega)]
    linear_combination two_mul_F2 (eqv (a', b') (a + 1, b)) + two_mul_F2 (eqv (a', b') (a - 1, b)) +
      two_mul_F2 (eqv (a', b') (a, b + 1)) + two_mul_F2 (eqv (a', b') (a, b - 1))

/-- The checks overlap evenly. -/
theorem check_mul_transpose : check k * (check k)ᵀ = 0 := by
  ext f g
  change check k f ⬝ᵥ check k g = 0
  rcases f with p | v <;> rcases g with q | w
  · exact sq_dot_sq p q
  · exact sq_dot_oct p w.val
  · exact (dotProduct_comm _ _).trans (sq_dot_oct q v.val)
  · exact oct_dot_oct (mem_oct.1 v.property) (mem_oct.1 w.property)

variable (k) in
/-- The self-dual CSS code of the family. -/
def code : CSSCode (Qubit k) := CSSCode.ofCheck (check k) (check k) check_mul_transpose

end OctagonCode
