/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.BoundMagic.Clifford
import Mathlib.Analysis.InnerProductSpace.Positive

/-!
# Tensor stability of `B_n`

Theorem 1 (i) and (iii) of Kitzinger–Eisert–Kunjwal (arXiv:2611.34872): if `ρ ∈ B_n` and
`σ ∈ B_m` then `ρ ⊗ σ ∈ B_{n+m}`; in particular appending qubits in the state `|0⟩` keeps a
state in `B`. The registers are the qubits `ι` and `κ`, and the joint register is `ι ⊕ κ`.

The tensor product `E ⊗ E'` of Pauli channels is the Pauli channel with the product error
rates, and `T ∘ (E ⊗ E') = (T ∘ E) ⊗ (T ∘ E')` has the Kraus operators `K i ⊗ L j`. The
identity is checked on product operators, which span.

## Main definitions

* `BoundMagic.tensorOp A B`: the operator `A ⊗ B` on the qubits `ι ⊕ κ`.
* `BoundMagic.joinSymp v w`: the Pauli label of `σ_v ⊗ σ_w`.
* `BoundMagic.prodRates p q`: the error rates of `E_p ⊗ E_q`.

## Main statements

* `BoundMagic.pauli_joinSymp`: `σ_(v,w) = σ_v ⊗ σ_w`.
* `BoundMagic.IsPPTPauli.prod`: the tensor product of PPT Pauli channels is PPT.
* `BoundMagic.tensorOp_mem_boundSet`: Theorem 1 (i).
* `BoundMagic.tensorOp_zeroState_mem_boundSet`: Theorem 1 (iii), for any number of appended
  qubits.
-/

open Matrix
open scoped ComplexOrder

namespace BoundMagic

variable {ι κ : Type*}


/-! ### Tensor products of operators -/

/-- The tensor product `A ⊗ B` of operators on the registers `ι` and `κ`, as an operator on
the joint register `ι ⊕ κ`. -/
def tensorOp (A : QubitOp ι) (B : QubitOp κ) : QubitOp (ι ⊕ κ) :=
  Matrix.of fun c c' => A (c ∘ Sum.inl) (c' ∘ Sum.inl) * B (c ∘ Sum.inr) (c' ∘ Sum.inr)

theorem tensorOp_apply (A : QubitOp ι) (B : QubitOp κ) (c c' : ι ⊕ κ → F2) :
    tensorOp A B c c' = A (c ∘ Sum.inl) (c' ∘ Sum.inl) * B (c ∘ Sum.inr) (c' ∘ Sum.inr) := rfl

@[simp] theorem elim_comp_inl (a : ι → F2) (b : κ → F2) : Sum.elim a b ∘ Sum.inl = a := rfl

@[simp] theorem elim_comp_inr (a : ι → F2) (b : κ → F2) : Sum.elim a b ∘ Sum.inr = b := rfl

theorem conjTranspose_tensorOp (A : QubitOp ι) (B : QubitOp κ) :
    (tensorOp A B)ᴴ = tensorOp Aᴴ Bᴴ := by
  ext c c'
  simp [tensorOp_apply, conjTranspose_apply]

theorem transpose_tensorOp (A : QubitOp ι) (B : QubitOp κ) :
    (tensorOp A B)ᵀ = tensorOp Aᵀ Bᵀ := by
  ext c c'
  simp [tensorOp_apply]

theorem tensorOp_add_left (A A' : QubitOp ι) (B : QubitOp κ) :
    tensorOp (A + A') B = tensorOp A B + tensorOp A' B := by
  ext c c'; simp [tensorOp_apply, add_mul]

theorem tensorOp_add_right (A : QubitOp ι) (B B' : QubitOp κ) :
    tensorOp A (B + B') = tensorOp A B + tensorOp A B' := by
  ext c c'; simp [tensorOp_apply, mul_add]

theorem tensorOp_smul_left (c : ℂ) (A : QubitOp ι) (B : QubitOp κ) :
    tensorOp (c • A) B = c • tensorOp A B := by
  ext x y; simp [tensorOp_apply, mul_assoc]

theorem tensorOp_smul_right (c : ℂ) (A : QubitOp ι) (B : QubitOp κ) :
    tensorOp A (c • B) = c • tensorOp A B := by
  ext x y; simp [tensorOp_apply, mul_left_comm]

theorem tensorOp_sum_left {α : Type*} (s : Finset α) (A : α → QubitOp ι) (B : QubitOp κ) :
    tensorOp (∑ i ∈ s, A i) B = ∑ i ∈ s, tensorOp (A i) B := by
  ext x y; simp [tensorOp_apply, Matrix.sum_apply, Finset.sum_mul]

theorem tensorOp_sum_right {α : Type*} (s : Finset α) (A : QubitOp ι) (B : α → QubitOp κ) :
    tensorOp A (∑ i ∈ s, B i) = ∑ i ∈ s, tensorOp A (B i) := by
  ext x y; simp [tensorOp_apply, Matrix.sum_apply, Finset.mul_sum]

/-! ### Pauli matrices of the joint register -/

/-- The Pauli label of `σ_v ⊗ σ_w`. -/
def joinSymp (v : Symp ι F2) (w : Symp κ F2) : Symp (ι ⊕ κ) F2 :=
  Symp.mk (Sum.elim (Symp.x v) (Symp.x w)) (Sum.elim (Symp.z v) (Symp.z w))

/-- The part on `ι` of a Pauli label of the joint register. -/
def leftSymp (u : Symp (ι ⊕ κ) F2) : Symp ι F2 := Symp.mk (Symp.x u ∘ Sum.inl) (Symp.z u ∘ Sum.inl)

/-- The part on `κ` of a Pauli label of the joint register. -/
def rightSymp (u : Symp (ι ⊕ κ) F2) : Symp κ F2 :=
  Symp.mk (Symp.x u ∘ Sum.inr) (Symp.z u ∘ Sum.inr)

theorem joinSymp_left_right (u : Symp (ι ⊕ κ) F2) : joinSymp (leftSymp u) (rightSymp u) = u := by
  refine Symp.ext_xz ?_ ?_ <;> funext i <;> cases i <;> rfl

@[simp] theorem leftSymp_joinSymp (v : Symp ι F2) (w : Symp κ F2) :
    leftSymp (joinSymp v w) = v := by
  refine Symp.ext_xz ?_ ?_ <;> rfl

@[simp] theorem rightSymp_joinSymp (v : Symp ι F2) (w : Symp κ F2) :
    rightSymp (joinSymp v w) = w := by
  refine Symp.ext_xz ?_ ?_ <;> rfl

variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- A sum over the Pauli labels of the joint register is a double sum. -/
theorem sum_joinSymp {M : Type*} [AddCommMonoid M] (g : Symp (ι ⊕ κ) F2 → M) :
    ∑ u, g u = ∑ v : Symp ι F2, ∑ w : Symp κ F2, g (joinSymp v w) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv
    { toFun := fun u => (leftSymp u, rightSymp u)
      invFun := fun vw => joinSymp vw.1 vw.2
      left_inv := joinSymp_left_right
      right_inv := fun vw => by simp } _ _ fun u => by simp [joinSymp_left_right])

/-- A sum over configurations of `ι ⊕ κ` is a double sum over the two registers. -/
theorem sum_config {M : Type*} [AddCommMonoid M] (g : (ι ⊕ κ → F2) → M) :
    ∑ c, g c = ∑ a : ι → F2, ∑ b : κ → F2, g (Sum.elim a b) := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow ι κ F2) _ _ fun c => by
    simp [Equiv.sumArrowEquivProdArrow]

theorem tensorOp_mul (A A' : QubitOp ι) (B B' : QubitOp κ) :
    tensorOp A B * tensorOp A' B' = tensorOp (A * A') (B * B') := by
  ext c c'
  simp only [Matrix.mul_apply, tensorOp_apply]
  rw [sum_config, Fintype.sum_mul_sum]
  simp only [elim_comp_inl, elim_comp_inr]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

theorem trace_tensorOp (A : QubitOp ι) (B : QubitOp κ) :
    (tensorOp A B).trace = A.trace * B.trace := by
  simp only [Matrix.trace, diag_apply, tensorOp_apply]
  rw [sum_config, Fintype.sum_mul_sum]
  simp

omit [DecidableEq ι] [DecidableEq κ] in
/-- Matrix units of the joint register are tensor products of matrix units. -/
theorem single_elim (a a' : ι → F2) (b b' : κ → F2) (x : ℂ) :
    Matrix.single (Sum.elim a b) (Sum.elim a' b') x =
      tensorOp (Matrix.single a a' x) (Matrix.single b b' 1) := by
  ext c c'
  simp only [tensorOp_apply, Matrix.single_apply]
  have h1 : (Sum.elim a b = c) ↔ (a = c ∘ Sum.inl ∧ b = c ∘ Sum.inr) := by
    constructor
    · rintro rfl; exact ⟨rfl, rfl⟩
    · rintro ⟨h, h'⟩; funext i; cases i <;> simp [h, h']
  have h2 : (Sum.elim a' b' = c') ↔ (a' = c' ∘ Sum.inl ∧ b' = c' ∘ Sum.inr) := by
    constructor
    · rintro rfl; exact ⟨rfl, rfl⟩
    · rintro ⟨h, h'⟩; funext i; cases i <;> simp [h, h']
  simp only [h1, h2]
  by_cases ha : a = c ∘ Sum.inl <;> by_cases hb : b = c ∘ Sum.inr <;>
    by_cases ha' : a' = c' ∘ Sum.inl <;> by_cases hb' : b' = c' ∘ Sum.inr <;> simp [*]

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
/-- Two additive, homogeneous maps on the joint register that agree on tensor products agree
everywhere. -/
theorem ext_tensorOp [Finite ι] [Finite κ] {α : Type*} [AddCommMonoid α] [Module ℂ α]
    {F G : QubitOp (ι ⊕ κ) →ₗ[ℂ] α}
    (h : ∀ A B, F (tensorOp A B) = G (tensorOp A B)) : F = G := by
  classical
  cases nonempty_fintype ι; cases nonempty_fintype κ
  refine LinearMap.ext fun X => ?_
  rw [matrix_eq_sum_single X]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun c' _ => ?_
  obtain ⟨a, b, rfl⟩ : ∃ (a : ι → F2) (b : κ → F2), c = Sum.elim a b :=
    ⟨c ∘ Sum.inl, c ∘ Sum.inr, (Sum.elim_comp_inl_inr c).symm⟩
  obtain ⟨a', b', rfl⟩ : ∃ (a : ι → F2) (b : κ → F2), c' = Sum.elim a b :=
    ⟨c' ∘ Sum.inl, c' ∘ Sum.inr, (Sum.elim_comp_inl_inr c').symm⟩
  rw [single_elim, h]

omit [DecidableEq ι] [DecidableEq κ] in
theorem numY_joinSymp (v : Symp ι F2) (w : Symp κ F2) :
    Pauli.numY (joinSymp v w) = Pauli.numY v + Pauli.numY w := by
  simp only [Pauli.numY, Finset.card_filter]
  rw [Fintype.sum_sum_type]
  rfl

/-- `σ_(v,w) = σ_v ⊗ σ_w`. -/
theorem pauli_joinSymp (v : Symp ι F2) (w : Symp κ F2) :
    pauli (joinSymp v w) = tensorOp (pauli v) (pauli w) := by
  ext c c'
  rw [tensorOp_apply, pauli_apply, pauli_apply, pauli_apply, numY_joinSymp]
  have hx : (c = c' + Symp.x (joinSymp v w)) ↔
      (c ∘ Sum.inl = c' ∘ Sum.inl + Symp.x v ∧ c ∘ Sum.inr = c' ∘ Sum.inr + Symp.x w) := by
    constructor
    · rintro rfl; exact ⟨rfl, rfl⟩
    · rintro ⟨h, h'⟩; funext i; cases i with
      | inl i => exact congrFun h i
      | inr i => exact congrFun h' i
  have hz : Symp.z (joinSymp v w) ⬝ᵥ c' =
      Symp.z v ⬝ᵥ (c' ∘ Sum.inl) + Symp.z w ⬝ᵥ (c' ∘ Sum.inr) := by
    simp [joinSymp, dotProduct, Fintype.sum_sum_type]
  have hI : ∀ m n : ℕ, Complex.I ^ (((m + n : ℕ) : ZMod 4)).val =
      Complex.I ^ ((m : ZMod 4)).val * Complex.I ^ ((n : ZMod 4)).val := by
    intro m n
    rw [← Pauli.phaseChar_apply, ← Pauli.phaseChar_apply, ← Pauli.phaseChar_apply, Nat.cast_add,
      AddChar.map_add_eq_mul]
  simp only [hx, hz, F2.neg_one_pow_val_add, hI]
  split_ifs with h1 h2 h3 <;> first | ring1 | (exfalso; tauto)


/-! ### Tensor products of Pauli channels -/

/-- The error rates of the tensor product `E_p ⊗ E_q` of Pauli channels. -/
def prodRates (p : Symp ι F2 → ℝ) (q : Symp κ F2 → ℝ) (u : Symp (ι ⊕ κ) F2) : ℝ :=
  p (leftSymp u) * q (rightSymp u)

/-- `(E_p ⊗ E_q)(A ⊗ B) = E_p(A) ⊗ E_q(B)`. -/
theorem pauliChannel_prodRates (p : Symp ι F2 → ℝ) (q : Symp κ F2 → ℝ) (A : QubitOp ι)
    (B : QubitOp κ) :
    pauliChannel (prodRates p q) (tensorOp A B) =
      tensorOp (pauliChannel p A) (pauliChannel q B) := by
  rw [pauliChannel, sum_joinSymp, pauliChannel, pauliChannel, tensorOp_sum_left]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [tensorOp_sum_right]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [prodRates, leftSymp_joinSymp, rightSymp_joinSymp, pauli_joinSymp, tensorOp_mul,
    tensorOp_mul, tensorOp_smul_left, tensorOp_smul_right, smul_smul]
  push_cast
  ring_nf

/-- The map `X ↦ (E_p X)ᵀ` as a complex-linear map. -/
noncomputable def pptLin {ν : Type*} [Fintype ν] [DecidableEq ν] (p : Symp ν F2 → ℝ) :
    QubitOp ν →ₗ[ℂ] QubitOp ν where
  toFun X := (pauliChannel p X)ᵀ
  map_add' X Y := by rw [pauliChannel_add, transpose_add]
  map_smul' c X := by rw [pauliChannel_smul, transpose_smul]; rfl

/-- The Kraus map `X ↦ ∑ i, K i X K iᴴ` as a complex-linear map. -/
noncomputable def krausLin {α β R : Type*} [Fintype α] [Fintype β] [Fintype R]
    (K : R → Matrix β α ℂ) : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ where
  toFun X := ∑ r, K r * X * (K r)ᴴ
  map_add' X Y := by simp [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
  map_smul' c X := by simp [Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]

/-- The tensor product of PPT Pauli channels is a PPT Pauli channel: its error rates form a
probability distribution and `T ∘ (E ⊗ E') = (T ∘ E) ⊗ (T ∘ E')` is completely positive. -/
theorem IsPPTPauli.prod {p : Symp ι F2 → ℝ} {q : Symp κ F2 → ℝ} (hp : IsPPTPauli p)
    (hq : IsPPTPauli q) : IsPPTPauli (prodRates p q) where
  nonneg u := mul_nonneg (hp.nonneg _) (hq.nonneg _)
  sum_eq_one := by
    rw [sum_joinSymp]
    simp only [prodRates, leftSymp_joinSymp, rightSymp_joinSymp, ← Finset.mul_sum,
      ← Finset.sum_mul, hp.sum_eq_one, hq.sum_eq_one, one_mul]
  ppt := by
    obtain ⟨r, K, hK⟩ := hp.ppt
    obtain ⟨r', L, hL⟩ := hq.ppt
    let M : Fin r × Fin r' → QubitOp (ι ⊕ κ) := fun ij => tensorOp (K ij.1) (L ij.2)
    refine IsKraus.of_fintype M fun X => ?_
    have h := ext_tensorOp (F := pptLin (prodRates p q)) (G := krausLin M) fun A B => by
      simp only [pptLin, krausLin, LinearMap.coe_mk, AddHom.coe_mk, pauliChannel_prodRates,
        transpose_tensorOp, hK, hL, tensorOp_sum_left, tensorOp_sum_right, M,
        Fintype.sum_prod_type, conjTranspose_tensorOp, tensorOp_mul]
      exact Finset.sum_comm
    exact LinearMap.congr_fun h X

/-! ### Tensor products of states -/

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem posSemidef_tensorOp [Finite ι] [Finite κ] {A : QubitOp ι} {B : QubitOp κ}
    (hA : A.PosSemidef)
    (hB : B.PosSemidef) :
    (tensorOp A B).PosSemidef := by
  classical
  cases nonempty_fintype ι; cases nonempty_fintype κ
  obtain ⟨m, u, rfl⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hA
  obtain ⟨m', w, rfl⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hB
  rw [tensorOp_sum_left]
  refine Matrix.posSemidef_sum _ fun i _ => ?_
  rw [tensorOp_sum_right]
  refine Matrix.posSemidef_sum _ fun j _ => ?_
  have : tensorOp (vecMulVec (u i) (star (u i))) (vecMulVec (w j) (star (w j))) =
      vecMulVec (fun c => u i (c ∘ Sum.inl) * w j (c ∘ Sum.inr))
        (star fun c => u i (c ∘ Sum.inl) * w j (c ∘ Sum.inr)) := by
    ext c c'
    simp only [tensorOp_apply, vecMulVec_apply, Pi.star_apply, star_mul']
    ring
  rw [this]
  exact posSemidef_vecMulVec_self_star _

theorem IsState.tensorOp {ω : QubitOp ι} {ω' : QubitOp κ} (hω : IsState ω) (hω' : IsState ω') :
    IsState (tensorOp ω ω') :=
  ⟨posSemidef_tensorOp hω.1 hω'.1, by rw [trace_tensorOp, hω.2, hω'.2, one_mul]⟩

/-- Tensoring with a fixed operator on the right, as a real-linear map. -/
noncomputable def tensorRight (B : QubitOp κ) : QubitOp ι →ₗ[ℝ] QubitOp (ι ⊕ κ) where
  toFun A := tensorOp A B
  map_add' A A' := tensorOp_add_left A A' B
  map_smul' c A := by
    rw [← Complex.coe_smul, tensorOp_smul_left]; rfl

/-- Tensoring with a fixed operator on the left, as a real-linear map. -/
noncomputable def tensorLeft (A : QubitOp ι) : QubitOp κ →ₗ[ℝ] QubitOp (ι ⊕ κ) where
  toFun B := tensorOp A B
  map_add' B B' := tensorOp_add_right A B B'
  map_smul' c B := by
    rw [← Complex.coe_smul, tensorOp_smul_right]; rfl

/-- **Theorem 1 (i)** of arXiv:2611.34872, tensor stability: `ρ ∈ B_n`, `σ ∈ B_m` imply
`ρ ⊗ σ ∈ B_{n+m}`. -/
theorem tensorOp_mem_boundSet {ρ : QubitOp ι} {σ : QubitOp κ} (hρ : ρ ∈ boundSet ι)
    (hσ : σ ∈ boundSet κ) : tensorOp ρ σ ∈ boundSet (ι ⊕ κ) := by
  -- first for `σ` an output of a PPT Pauli channel
  have step : ∀ σ ∈ pptOutputs κ, tensorOp ρ σ ∈ boundSet (ι ⊕ κ) := by
    rintro _ ⟨q, ω', hq, hω', rfl⟩
    have himg : tensorRight (pauliChannel q ω') '' pptOutputs ι ⊆ pptOutputs (ι ⊕ κ) := by
      rintro _ ⟨_, ⟨p, ω, hp, hω, rfl⟩, rfl⟩
      exact ⟨prodRates p q, tensorOp ω ω', hp.prod hq, hω.tensorOp hω',
        (pauliChannel_prodRates p q ω ω').symm⟩
    have : tensorRight (pauliChannel q ω') ρ ∈ tensorRight (pauliChannel q ω') '' boundSet ι :=
      ⟨ρ, hρ, rfl⟩
    rw [boundSet, LinearMap.image_convexHull] at this
    exact convexHull_mono himg this
  have himg : tensorLeft ρ '' pptOutputs κ ⊆ boundSet (ι ⊕ κ) := by
    rintro _ ⟨σ, hσ, rfl⟩
    exact step σ hσ
  have : tensorLeft ρ σ ∈ tensorLeft ρ '' boundSet κ := ⟨σ, hσ, rfl⟩
  rw [boundSet, LinearMap.image_convexHull] at this
  exact convexHull_min himg convex_boundSet this

/-- **Theorem 1 (iii)** of arXiv:2611.34872, appending qubits: `ρ ∈ B_n` implies
`ρ ⊗ |0…0⟩⟨0…0| ∈ B_{n+m}`, for any number `m` of appended qubits. -/
theorem tensorOp_zeroState_mem_boundSet {ρ : QubitOp ι} (hρ : ρ ∈ boundSet ι) :
    tensorOp ρ (zeroState κ) ∈ boundSet (ι ⊕ κ) :=
  tensorOp_mem_boundSet hρ (subset_boundSet zeroState_mem_pptOutputs)

end BoundMagic
