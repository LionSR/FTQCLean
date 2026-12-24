/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Pauli.Matrix.Qubit
import Mathlib.Analysis.Convex.Hull
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# PPT Pauli channels and the set `B_n` of bound magic

Kitzinger, Eisert and Kunjwal (*Bound magic in multi-qubit systems*, arXiv:2611.34872) prove
that multi-qubit bound magic exists. Their tool is the set `B_n` of outputs of *PPT Pauli
channels*: Pauli channels `E` such that `T ∘ E` is completely positive, where `T` is the
transposition in the computational basis. This file sets up the objects.

* `BoundMagic.pauli v`: the Hermitian Pauli matrix `σ_v` above a binary symplectic vector `v`.
* `BoundMagic.pauliChannel p`: the map `X ↦ ∑ v, p v σ_v X σ_v`.
* `BoundMagic.IsKraus f`: `f` has a Kraus representation `X ↦ ∑ i, K i X K iᴴ`, the notion of
  complete positivity of `QICLean` (`IsCPMap`, `IsKrausCP`), here for maps given as functions.
* `BoundMagic.IsPPTPauli p`: `p` is a probability distribution and `X ↦ (pauliChannel p X)ᵀ` is
  completely positive (the paper's Definition of `PPT_n`).
* `BoundMagic.IsState`, `BoundMagic.boundSet`: density matrices and the paper's set
  `B_n = conv { E(ρ) : E ∈ PPT_n, ρ ∈ D_n }`.

## Main statements

* `BoundMagic.transpose_pauli`: `σ_vᵀ = θ_v σ_v` with `θ_v = (-1)^(z · x)`, the sign of the
  number of `Y` factors (the paper's equation for `P_a^T`).
* `BoundMagic.transpose_pauliChannel`: a Pauli channel commutes with the transposition.
* `BoundMagic.IsKraus.conj_comp`: composing a completely positive map with conjugations keeps it
  completely positive.
-/

open Matrix
open scoped ComplexOrder

namespace BoundMagic

/-- Operators on the qubits `ι`: matrices indexed by the bit strings `ι → F2`. -/
abbrev Op (ι : Type*) := Matrix (ι → F2) (ι → F2) ℂ

section Signs

/-- The sign `(-1)^(a + b)` of a sum of bits is the product of the signs. -/
theorem neg_one_pow_val_add (a b : F2) :
    ((-1 : ℂ) ^ (a + b).val) = (-1) ^ a.val * (-1) ^ b.val := by
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;> rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
    simp [show (1 : F2) + 1 = 0 from rfl, show (1 : F2).val = 1 from rfl]

/-- The square of a sign is one. -/
theorem neg_one_pow_val_mul_self (a : F2) : ((-1 : ℂ) ^ a.val) * (-1) ^ a.val = 1 := by
  rw [← pow_add, ← two_mul, pow_mul]; simp

/-- In characteristic two, adding a bit string twice does nothing. -/
theorem add_add_cancel {ι : Type*} (a b : ι → F2) : a + b + b = a := by
  funext i
  simp only [Pi.add_apply, add_assoc, CharTwo.add_self_eq_zero, add_zero]

theorem eq_add_comm {ι : Type*} (t s x : ι → F2) : t = s + x ↔ s = t + x := by
  constructor <;> rintro rfl <;> rw [add_add_cancel]

end Signs

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Pauli matrices -/

/-- The Hermitian Pauli matrix `σ_v = i^(#Y) X^x Z^z` above the binary symplectic vector `v`,
the matrix of `Pauli.herm v`. -/
noncomputable def pauli (v : Symp ι F2) : Op ι := Pauli.toMatrix (Pauli.herm v)

/-- The entries of `σ_v`. -/
theorem pauli_apply (v : Symp ι F2) (t s : ι → F2) :
    pauli v t s = if t = s + Symp.x v then
      Complex.I ^ ((Pauli.numY v : ℕ) : ZMod 4).val * (-1) ^ (Symp.z v ⬝ᵥ s).val else 0 := by
  rw [pauli, Pauli.toMatrix_apply]
  rfl

theorem conjTranspose_pauli (v : Symp ι F2) : (pauli v)ᴴ = pauli v :=
  (Pauli.isHermitian_toMatrix_herm v).eq

theorem pauli_mul_self (v : Symp ι F2) : pauli v * pauli v = 1 :=
  Pauli.toMatrix_mul_self_of_isHermitian (Pauli.isHermitian_herm v)

/-- The sign `θ_v = (-1)^(z · x)`: minus one exactly when `σ_v` has an odd number of `Y`
factors. -/
noncomputable def theta (v : Symp ι F2) : ℂ := (-1) ^ (Symp.z v ⬝ᵥ Symp.x v).val

omit [DecidableEq ι] in
theorem theta_mul_self (v : Symp ι F2) : theta v * theta v = 1 :=
  neg_one_pow_val_mul_self _

/-- Transposing a Pauli matrix multiplies it by the sign of its number of `Y` factors:
`P_a^T = θ_a P_a` (arXiv:2611.34872, Preliminaries). -/
theorem transpose_pauli (v : Symp ι F2) : (pauli v)ᵀ = theta v • pauli v := by
  ext t s
  rw [transpose_apply, Matrix.smul_apply, pauli_apply, pauli_apply]
  simp only [← eq_add_comm t s]
  split_ifs with h
  · subst h
    rw [dotProduct_add, neg_one_pow_val_add, theta, smul_eq_mul]
    ring
  · simp

/-! ### Pauli channels -/

/-- The Pauli channel with error rates `p`: `X ↦ ∑ v, p v σ_v X σ_v`. -/
noncomputable def pauliChannel (p : Symp ι F2 → ℝ) (X : Op ι) : Op ι :=
  ∑ v, (p v : ℂ) • (pauli v * X * pauli v)

theorem pauliChannel_add (p : Symp ι F2 → ℝ) (X Y : Op ι) :
    pauliChannel p (X + Y) = pauliChannel p X + pauliChannel p Y := by
  simp only [pauliChannel, mul_add, add_mul, smul_add, Finset.sum_add_distrib]

theorem pauliChannel_smul (p : Symp ι F2 → ℝ) (c : ℂ) (X : Op ι) :
    pauliChannel p (c • X) = c • pauliChannel p X := by
  simp only [pauliChannel, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum, smul_comm c]

theorem pauliChannel_sum {α : Type*} (p : Symp ι F2 → ℝ) (s : Finset α) (X : α → Op ι) :
    pauliChannel p (∑ a ∈ s, X a) = ∑ a ∈ s, pauliChannel p (X a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pauliChannel]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, pauliChannel_add, ih]

/-- A Pauli channel commutes with the transposition: `(E X)ᵀ = E (Xᵀ)`. -/
theorem transpose_pauliChannel (p : Symp ι F2 → ℝ) (X : Op ι) :
    (pauliChannel p X)ᵀ = pauliChannel p Xᵀ := by
  simp only [pauliChannel, transpose_sum, transpose_smul, transpose_mul, transpose_pauli,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [theta_mul_self, mul_one, Matrix.mul_assoc]

/-- The trace of the output of a Pauli channel is the trace of the input times the total
weight. -/
theorem trace_pauliChannel (p : Symp ι F2 → ℝ) (X : Op ι) :
    (pauliChannel p X).trace = (∑ v, p v : ℝ) * X.trace := by
  simp only [pauliChannel, trace_sum, trace_smul, smul_eq_mul]
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, pauli_mul_self, Matrix.one_mul]

/-! ### Completely positive maps in Kraus form -/

/-- A map between matrix algebras is completely positive in Kraus form:
`f X = ∑ i, K i * X * (K i)ᴴ` for finitely many matrices `K i`. This is `QICLean`'s
`IsKrausCP` for a map given as a function. -/
def IsKraus {α β : Type*} [Fintype α] [Fintype β] (f : Matrix α α ℂ → Matrix β β ℂ) : Prop :=
  ∃ (r : ℕ) (K : Fin r → Matrix β α ℂ), ∀ X, f X = ∑ i, K i * X * (K i)ᴴ

/-- Composing a completely positive map with conjugations `X ↦ B X Bᴴ` before and `Y ↦ A Y Aᴴ`
after keeps it completely positive. -/
theorem IsKraus.conj_comp {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    {f : Matrix α α ℂ → Matrix β β ℂ} (hf : IsKraus f) (A : Matrix δ β ℂ) (B : Matrix α γ ℂ) :
    IsKraus fun X => A * f (B * X * Bᴴ) * Aᴴ := by
  obtain ⟨r, K, hK⟩ := hf
  refine ⟨r, fun i => A * K i * B, fun X => ?_⟩
  simp only
  rw [hK, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [conjTranspose_mul, Matrix.mul_assoc]

/-- A nonnegative multiple of a completely positive map is completely positive. -/
theorem IsKraus.smul {α β : Type*} [Fintype α] [Fintype β] {f : Matrix α α ℂ → Matrix β β ℂ}
    (hf : IsKraus f) {c : ℝ} (hc : 0 ≤ c) : IsKraus fun X => (c : ℂ) • f X := by
  obtain ⟨r, K, hK⟩ := hf
  refine ⟨r, fun i => ((Real.sqrt c : ℝ) : ℂ) • K i, fun X => ?_⟩
  simp only
  rw [hK, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  congr 1
  rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hc]

/-! ### PPT Pauli channels and the set `B_n` -/

/-- A **PPT Pauli channel** (arXiv:2611.34872, Definition of `PPT_n`): the error rates `p`
form a probability distribution and `T ∘ E` is completely positive, where `T` is the
transposition in the computational basis. -/
structure IsPPTPauli (p : Symp ι F2 → ℝ) : Prop where
  nonneg : ∀ v, 0 ≤ p v
  sum_eq_one : ∑ v, p v = 1
  ppt : IsKraus fun X : Op ι => (pauliChannel p X)ᵀ

/-- A density matrix: positive semidefinite of trace one. -/
def IsState (ρ : Op ι) : Prop := ρ.PosSemidef ∧ ρ.trace = 1

variable (ι) in
/-- The outputs `E(ω)` of PPT Pauli channels `E` on states `ω`. -/
noncomputable def pptOutputs : Set (Op ι) :=
  {ρ | ∃ p ω, IsPPTPauli p ∧ IsState ω ∧ ρ = pauliChannel p ω}

variable (ι) in
/-- The set `B_n` of arXiv:2611.34872 (Definition of `B_n`): the convex hull of the outputs of
PPT Pauli channels on the qubits `ι`. -/
noncomputable def boundSet : Set (Op ι) := convexHull ℝ (pptOutputs ι)

theorem convex_boundSet : Convex ℝ (boundSet ι) := convex_convexHull ℝ _

theorem subset_boundSet : pptOutputs ι ⊆ boundSet ι := subset_convexHull ℝ _

/-- The cone over `B_n`: nonnegative multiples of its elements (the outcomes of measurements
are subnormalized). -/
def IsInCone {α : Type*} (S : Set (Matrix α α ℂ)) (X : Matrix α α ℂ) : Prop :=
  ∃ c : ℝ, 0 ≤ c ∧ ∃ ρ ∈ S, X = (c : ℂ) • ρ

end BoundMagic
