/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.BinaryMacWilliams
import FTQCLean.FT.SweepRule.Unitary.Threshold
import FTQCLean.Semantics.ParityLaw
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# Measurement-free extraction and correction of one type of checks on Hilbert space

Data qubits `D`, ancillas `A`. A state is a function `Φ y a` of the bits `y` of the data and `a` of
the ancillas. The gates are given by their action on basis states:

* `cxL m`: CNOT gates from the ancillas to the data, `|y, a⟩ ↦ |y + a m, a⟩`;
* `hadL`: a Hadamard gate on every ancilla;
* `cczL t`: `|y, a⟩ ↦ (-1)^(t(a) · y) |y, a⟩`; for `t(a)_f = a_l a_l'` these are `CCZ` gates;
* `pauli2`: a Pauli operator, up to a phase.

A Pauli frame `Fr` is followed through the gates (`Fr.cx`, `Fr.had`, `Fr.ccz`):

* `cxL_pauli2`: CNOT gates, for every state;
* `hadL_pauli2`: the Hadamard gates, for ancillas in the state `|+⟩` up to the frame;
* `cczL_pauli2`: **the `CCZ` gates, for ancillas in a basis state up to the frame.** They act as a
  Pauli operator controlled by classical bits. This is Lemma 1 of
  `docs/research/dklp_measurement_free.md`.

`dualize` is a Hadamard gate on every data qubit, with a relabelling.
-/

open Finset Matrix
open LinearCode (sgn sgn_zero sgn_one sgn_add)

namespace SweepRule.Unitary

variable {D A : Type} [Fintype D] [Fintype A]

/-- State vectors of the data. -/
abbrev Vec (D : Type) := (D → F2) → ℂ

/-- State vectors of the data and the ancillas. -/
abbrev State (D A : Type) := (D → F2) → (A → F2) → ℂ

/-- A sign. -/
def IsSign (s : ℂ) : Prop := s = 1 ∨ s = -1

theorem isSign_sgn (a : F2) : IsSign (sgn a) := by
  rcases (by revert a; decide : a = 0 ∨ a = 1) with rfl | rfl
  exacts [.inl sgn_zero, .inr sgn_one]

theorem IsSign.mul {s s' : ℂ} (h : IsSign s) (h' : IsSign s') : IsSign (s * s') := by
  rcases h with rfl | rfl <;> rcases h' with rfl | rfl <;> simp [IsSign]

/-! ### Frames and gates -/

/-- A Pauli frame of data and ancillas. -/
@[ext] structure Fr (D A : Type) where
  /-- The `Z` errors of the data. -/
  z : D → F2
  /-- The `X` errors of the data. -/
  x : D → F2
  /-- The `Z` errors of the ancillas. -/
  za : A → F2
  /-- The `X` errors of the ancillas. -/
  xa : A → F2

instance : Add (Fr D A) := ⟨fun p q => ⟨p.z + q.z, p.x + q.x, p.za + q.za, p.xa + q.xa⟩⟩

/-- The Pauli operator `Z^z X^x` on the data. -/
def pauli1 (z x : D → F2) (φ : Vec D) : Vec D := fun y => sgn (z ⬝ᵥ y) * φ (y + x)

/-- The Pauli operator of a frame. -/
def pauli2 (p : Fr D A) (Φ : State D A) : State D A := fun y a =>
  sgn (p.z ⬝ᵥ y + p.za ⬝ᵥ a) * Φ (y + p.x) (a + p.xa)

/-- CNOT gates from the ancillas to the data. -/
def cxL (m : Matrix A D F2) (Φ : State D A) : State D A := fun y a => Φ (y + a ᵥ* m) a

/-- Hadamard gates on all ancillas. -/
noncomputable def hadL [DecidableEq A] (Φ : State D A) : State D A := fun y a =>
  ((√2 : ℝ) ^ Fintype.card A : ℂ)⁻¹ * ∑ b, sgn (b ⬝ᵥ a) * Φ y b

/-- `Z` gates on the data, controlled by functions `t` of the bits of the ancillas. -/
def cczL (t : (A → F2) → D → F2) (Φ : State D A) : State D A := fun y a => sgn (t a ⬝ᵥ y) * Φ y a

/-- New ancillas in the state `|+⟩`. -/
noncomputable def plus (φ : Vec D) : State D A := fun y _ =>
  ((√2 : ℝ) ^ Fintype.card A : ℂ)⁻¹ * φ y

/-- Ancillas in the state `|0⟩`. -/
def zero (φ : Vec D) : State D A := fun y a => if a = 0 then φ y else 0

/-- The frame after CNOT gates. -/
def Fr.cx (m : Matrix A D F2) (p : Fr D A) : Fr D A :=
  ⟨p.z, p.x + p.xa ᵥ* m, p.za + m *ᵥ p.z, p.xa⟩

/-- The frame after the Hadamard gates. -/
def Fr.had (p : Fr D A) : Fr D A := ⟨p.z, p.x, p.xa, p.za⟩

/-- The frame after the controlled `Z` gates. -/
def Fr.ccz (t : (A → F2) → D → F2) (p : Fr D A) : Fr D A := ⟨p.z + t p.xa, p.x, p.za, p.xa⟩

theorem F2.add_add_cancel (a b : F2) : a + b + b = a := by revert a b; decide

omit [Fintype D] in
theorem vec_add_add_cancel (a b : D → F2) : a + b + b = a :=
  funext fun i => F2.add_add_cancel (a i) (b i)

omit [Fintype D] in
theorem vec_add_eq_zero {a b : D → F2} : a + b = 0 ↔ a = b :=
  ⟨fun h => by rw [← vec_add_add_cancel a b, h, zero_add],
    fun h => funext fun i => by rw [h]; exact Dim.F2.add_self _⟩

theorem pauli2_pauli2 (p q : Fr D A) (Φ : State D A) :
    ∃ s, IsSign s ∧ pauli2 p (pauli2 q Φ) = s • pauli2 (q + p) Φ := by
  refine ⟨_, isSign_sgn (q.z ⬝ᵥ p.x + q.za ⬝ᵥ p.xa), funext fun y => funext fun a => ?_⟩
  change _ = sgn _ * (sgn ((q.z + p.z) ⬝ᵥ y + (q.za + p.za) ⬝ᵥ a) *
    Φ (y + (q.x + p.x)) (a + (q.xa + p.xa)))
  simp only [pauli2, dotProduct_add, add_dotProduct, sgn_add, add_comm q.x, add_comm q.xa,
    add_assoc]
  ring

theorem pauli2_smul (p : Fr D A) (s : ℂ) (Φ : State D A) : pauli2 p (s • Φ) = s • pauli2 p Φ :=
  funext fun _ => funext fun _ => mul_left_comm _ _ _

/-- **CNOT gates move Pauli operators to Pauli operators.** -/
theorem cxL_pauli2 (m : Matrix A D F2) (p : Fr D A) (Φ : State D A) :
    cxL m (pauli2 p Φ) = pauli2 (p.cx m) (cxL m Φ) := by
  funext y a
  have h1 : p.z ⬝ᵥ (a ᵥ* m) = (m *ᵥ p.z) ⬝ᵥ a := by
    rw [dotProduct_comm, ← dotProduct_mulVec, dotProduct_comm]
  have h2 : y + (p.x + p.xa ᵥ* m) + (a + p.xa) ᵥ* m = y + a ᵥ* m + p.x := by
    rw [add_vecMul, show y + (p.x + p.xa ᵥ* m) + (a ᵥ* m + p.xa ᵥ* m) =
      y + a ᵥ* m + p.x + p.xa ᵥ* m + p.xa ᵥ* m by abel, vec_add_add_cancel]
  simp only [cxL, pauli2, Fr.cx, h2, dotProduct_add, add_dotProduct, h1]
  congr 2
  ring

/-- **The Hadamard gates** turn ancillas in the state `|+⟩`, up to a frame, into a basis state. -/
theorem hadL_pauli2 [DecidableEq A] (p : Fr D A) (φ : Vec D) :
    ∃ s, IsSign s ∧ hadL (pauli2 p (plus φ)) = s • pauli2 p.had (zero φ) := by
  refine ⟨_, isSign_sgn (p.xa ⬝ᵥ p.za), funext fun y => funext fun a => ?_⟩
  have hc : ((√2 : ℝ) ^ Fintype.card A : ℂ)⁻¹ * ((√2 : ℝ) ^ Fintype.card A : ℂ)⁻¹ *
      (2 : ℂ) ^ Fintype.card A = 1 := by
    rw [← mul_inv, ← mul_pow, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    push_cast
    exact inv_mul_cancel₀ (by positivity)
  have h1 : ∑ b : A → F2, sgn (b ⬝ᵥ a) * sgn (p.z ⬝ᵥ y + p.za ⬝ᵥ b) =
      sgn (p.z ⬝ᵥ y) * if a = p.za then (2 : ℂ) ^ Fintype.card A else 0 := by
    simp only [← vec_add_eq_zero (a := a) (b := p.za)]
    rw [← FlatCircuit.sum_neg_one_pow_dotProduct_F2, mul_sum]
    refine sum_congr rfl fun b _ => ?_
    change _ = _ * sgn (b ⬝ᵥ (a + p.za))
    rw [dotProduct_add, sgn_add, sgn_add, dotProduct_comm p.za b]
    ring
  change _ * ∑ b, sgn (b ⬝ᵥ a) * (sgn _ * (_ * φ (y + p.x))) = sgn _ * (sgn (p.z ⬝ᵥ y + p.xa ⬝ᵥ a) *
    if a + p.za = 0 then φ (y + p.x) else 0)
  simp only [← mul_assoc]
  rw [← sum_mul, ← sum_mul, h1]
  simp only [vec_add_eq_zero]
  split_ifs with h
  · subst h
    have h2 : sgn (p.xa ⬝ᵥ p.za) * sgn (p.xa ⬝ᵥ p.za) = 1 := by
      rcases isSign_sgn (p.xa ⬝ᵥ p.za) with h | h <;> rw [h] <;> norm_num
    rw [sgn_add]
    linear_combination (sgn (p.z ⬝ᵥ y) * φ (y + p.x)) * hc - (sgn (p.z ⬝ᵥ y) * φ (y + p.x)) * h2
  · simp

/-- **`CCZ` gates on ancillas in a basis state**, up to a frame, act as `Z` operators that are
controlled by classical bits. No condition on the state of the data is needed. -/
theorem cczL_pauli2 (t : (A → F2) → D → F2) (p : Fr D A) (φ : Vec D) :
    cczL t (pauli2 p (zero φ)) = pauli2 (p.ccz t) (zero φ) := by
  funext y a
  simp only [cczL, pauli2, Fr.ccz, zero, vec_add_eq_zero]
  split_ifs with h
  · subst h
    simp only [add_dotProduct, sgn_add]
    ring
  · simp

/-- **Discarding the ancillas.** Exactly one basis state occurs. -/
theorem pauli2_zero_apply (p : Fr D A) (φ : Vec D) (k : A → F2) :
    ∃ s, IsSign s ∧ (fun y => pauli2 p (zero φ) y k) = if k = p.xa then s • pauli1 p.z p.x φ
      else 0 := by
  refine ⟨_, isSign_sgn (p.za ⬝ᵥ k), funext fun y => ?_⟩
  simp only [pauli2, zero, vec_add_eq_zero]
  split_ifs
  · simp only [Pi.smul_apply, smul_eq_mul, pauli1, sgn_add]
    ring
  · simp

/-- Hadamard gates on all data qubits, and the relabelling `δ`. -/
noncomputable def dualize [DecidableEq D] (δ : D → D) (φ : Vec D) : Vec D := fun y =>
  ((√2 : ℝ) ^ Fintype.card D : ℂ)⁻¹ * ∑ x, sgn (x ⬝ᵥ (y ∘ δ)) * φ x

theorem dotProduct_comp {δ : D → D} (hδ : Function.Involutive δ) (u v : D → F2) :
    (u ∘ δ) ⬝ᵥ v = u ⬝ᵥ (v ∘ δ) := by
  rw [dotProduct, ← Equiv.sum_comp hδ.toPerm]
  exact sum_congr rfl fun i _ => by simp [hδ i]

/-- `X` and `Z` operators are exchanged. -/
theorem dualize_pauli1 [DecidableEq D] {δ : D → D} (hδ : Function.Involutive δ) (z x : D → F2)
    (φ : Vec D) :
    ∃ s, IsSign s ∧ dualize δ (pauli1 z x φ) = s • pauli1 (x ∘ δ) (z ∘ δ) (dualize δ φ) := by
  refine ⟨_, isSign_sgn (z ⬝ᵥ x), funext fun y => ?_⟩
  have h1 : (y + z ∘ δ) ∘ δ = y ∘ δ + z := funext fun i => by simp [hδ i]
  simp only [dualize, pauli1, Pi.smul_apply, smul_eq_mul, h1]
  have h2 : ∀ f : (D → F2) → ℂ, ∑ u, f u = ∑ u, f (u + x) := fun f =>
    (Equiv.sum_comp (Equiv.addRight x) f).symm
  rw [h2]
  simp only [mul_sum]
  refine sum_congr rfl fun u _ => ?_
  simp only [vec_add_add_cancel, dotProduct_comp hδ, dotProduct_add, add_dotProduct, sgn_add,
    dotProduct_comm z u]
  ring

theorem dualize_dualize [DecidableEq D] {δ : D → D} (hδ : Function.Involutive δ) (φ : Vec D) :
    dualize δ (dualize δ φ) = φ := by
  funext y
  have hc : ((√2 : ℝ) ^ Fintype.card D : ℂ)⁻¹ * ((√2 : ℝ) ^ Fintype.card D : ℂ)⁻¹ *
      (2 : ℂ) ^ Fintype.card D = 1 := by
    rw [← mul_inv, ← mul_pow, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    push_cast
    exact inv_mul_cancel₀ (by positivity)
  have h1 : ∀ u : D → F2, ∑ x : D → F2, sgn (x ⬝ᵥ (y ∘ δ)) * sgn (u ⬝ᵥ (x ∘ δ)) =
      if u = y then (2 : ℂ) ^ Fintype.card D else 0 := fun u => by
    have h2 : y ∘ δ + u ∘ δ = 0 ↔ u = y := by
      rw [vec_add_eq_zero]
      exact ⟨fun h => funext fun i => by simpa [hδ i] using (congrFun h (δ i)).symm,
        fun h => h ▸ rfl⟩
    simp only [← h2]
    rw [← FlatCircuit.sum_neg_one_pow_dotProduct_F2]
    refine sum_congr rfl fun x _ => ?_
    change _ = sgn (x ⬝ᵥ (y ∘ δ + u ∘ δ))
    rw [dotProduct_add, sgn_add, ← dotProduct_comp hδ u x, dotProduct_comm (u ∘ δ)]
  have h3 : ∑ x : D → F2, sgn (x ⬝ᵥ (y ∘ δ)) * (((√2 : ℝ) ^ Fintype.card D : ℂ)⁻¹ *
      ∑ u, sgn (u ⬝ᵥ (x ∘ δ)) * φ u) =
      ((√2 : ℝ) ^ Fintype.card D : ℂ)⁻¹ * ((2 : ℂ) ^ Fintype.card D * φ y) := by
    simp only [mul_sum]
    rw [sum_comm, sum_eq_single_of_mem y (mem_univ y) fun u _ hu => ?_]
    · have h4 := h1 y
      rw [ite_eq_left rfl] at h4
      rw [← h4, sum_mul, mul_sum]
      exact sum_congr rfl fun x _ => by ring
    · have h4 := h1 u
      rw [ite_eq_right hu] at h4
      rw [← mul_zero (((√2 : ℝ) ^ Fintype.card D : ℂ)⁻¹ * φ u), ← h4, mul_sum]
      exact sum_congr rfl fun x _ => by ring
  rw [dualize, show (∑ x, sgn (x ⬝ᵥ (y ∘ δ)) * dualize δ φ x) = _ from h3]
  linear_combination φ y * hc

end SweepRule.Unitary
