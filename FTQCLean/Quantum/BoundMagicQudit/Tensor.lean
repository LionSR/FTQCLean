/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.BoundMagicQudit.Clifford
import Mathlib.Analysis.InnerProductSpace.Positive

/-!
# Tensor stability of the qudit set `B_n`

The qudit version of `FTQCLean.Quantum.BoundMagic.Tensor` (arXiv:2611.41046, Lemma 2; qubit case arXiv:2611.34872, Theorem 1 (i) and
(iii), for qudits; arXiv:2611.41046, Lemma 2, for qudits): if `ρ ∈ B_n` and `σ ∈ B_m` then
`ρ ⊗ σ ∈ B_{n+m}`; in particular appending qudits in the state `|0⟩` keeps a state in `B`.

The tensor product of Weyl channels is the Weyl channel with the product error rates, since
`W_(v,w) = W_v ⊗ W_w` exactly, and `T ∘ (E ⊗ E') = (T ∘ E) ⊗ (T ∘ E')` has the Kraus operators
`K i ⊗ L j`.

## Main statements

* `BoundMagicQudit.weyl_joinLab`: `W_(v,w) = W_v ⊗ W_w`.
* `BoundMagicQudit.IsPPTWeyl.prod`: the tensor product of PPT Weyl channels is PPT.
* `BoundMagicQudit.tensorOp_mem_boundSet`: `ρ ⊗ σ ∈ B_{n+m}`.
* `BoundMagicQudit.tensorOp_zeroState_mem_boundSet`: appending qudits in `|0⟩`.
-/

open Matrix
open scoped ComplexOrder

namespace BoundMagicQudit

variable {d : ℕ}

variable {ι κ : Type*}


/-! ### Tensor products of operators -/

/-- The tensor product `A ⊗ B` of operators on the registers `ι` and `κ`, as an operator on
the joint register `ι ⊕ κ`. -/
def tensorOp (A : Op d ι) (B : Op d κ) : Op d (ι ⊕ κ) :=
  Matrix.of fun c c' => A (c ∘ Sum.inl) (c' ∘ Sum.inl) * B (c ∘ Sum.inr) (c' ∘ Sum.inr)

theorem tensorOp_apply (A : Op d ι) (B : Op d κ) (c c' : ι ⊕ κ → ZMod d) :
    tensorOp A B c c' = A (c ∘ Sum.inl) (c' ∘ Sum.inl) * B (c ∘ Sum.inr) (c' ∘ Sum.inr) := rfl

@[simp] theorem elim_comp_inl (a : ι → ZMod d) (b : κ → ZMod d) : Sum.elim a b ∘ Sum.inl = a := rfl

@[simp] theorem elim_comp_inr (a : ι → ZMod d) (b : κ → ZMod d) : Sum.elim a b ∘ Sum.inr = b := rfl

theorem conjTranspose_tensorOp (A : Op d ι) (B : Op d κ) :
    (tensorOp A B)ᴴ = tensorOp Aᴴ Bᴴ := by
  ext c c'
  simp [tensorOp_apply, conjTranspose_apply]

theorem transpose_tensorOp (A : Op d ι) (B : Op d κ) :
    (tensorOp A B)ᵀ = tensorOp Aᵀ Bᵀ := by
  ext c c'
  simp [tensorOp_apply]

theorem tensorOp_add_left (A A' : Op d ι) (B : Op d κ) :
    tensorOp (A + A') B = tensorOp A B + tensorOp A' B := by
  ext c c'; simp [tensorOp_apply, add_mul]

theorem tensorOp_add_right (A : Op d ι) (B B' : Op d κ) :
    tensorOp A (B + B') = tensorOp A B + tensorOp A B' := by
  ext c c'; simp [tensorOp_apply, mul_add]

theorem tensorOp_smul_left (c : ℂ) (A : Op d ι) (B : Op d κ) :
    tensorOp (c • A) B = c • tensorOp A B := by
  ext x y; simp [tensorOp_apply, mul_assoc]

theorem tensorOp_smul_right (c : ℂ) (A : Op d ι) (B : Op d κ) :
    tensorOp A (c • B) = c • tensorOp A B := by
  ext x y; simp [tensorOp_apply, mul_left_comm]

theorem tensorOp_sum_left {α : Type*} (s : Finset α) (A : α → Op d ι) (B : Op d κ) :
    tensorOp (∑ i ∈ s, A i) B = ∑ i ∈ s, tensorOp (A i) B := by
  ext x y; simp [tensorOp_apply, Matrix.sum_apply, Finset.sum_mul]

theorem tensorOp_sum_right {α : Type*} (s : Finset α) (A : Op d ι) (B : α → Op d κ) :
    tensorOp A (∑ i ∈ s, B i) = ∑ i ∈ s, tensorOp A (B i) := by
  ext x y; simp [tensorOp_apply, Matrix.sum_apply, Finset.mul_sum]

/-! ### Weyl operators of the joint register -/

/-- The label of `W_v ⊗ W_w`. -/
def joinLab (v : Lab d ι) (w : Lab d κ) : Lab d (ι ⊕ κ) :=
  (Sum.elim v.1 w.1, Sum.elim v.2 w.2)

/-- The part on `ι` of a label of the joint register. -/
def leftLab (u : Lab d (ι ⊕ κ)) : Lab d ι := (u.1 ∘ Sum.inl, u.2 ∘ Sum.inl)

/-- The part on `κ` of a label of the joint register. -/
def rightLab (u : Lab d (ι ⊕ κ)) : Lab d κ := (u.1 ∘ Sum.inr, u.2 ∘ Sum.inr)

theorem joinLab_left_right (u : Lab d (ι ⊕ κ)) : joinLab (leftLab u) (rightLab u) = u := by
  simp [joinLab, leftLab, rightLab]

@[simp] theorem leftLab_joinLab (v : Lab d ι) (w : Lab d κ) : leftLab (joinLab v w) = v := rfl

@[simp] theorem rightLab_joinLab (v : Lab d ι) (w : Lab d κ) : rightLab (joinLab v w) = w := rfl

variable [NeZero d] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- A sum over the Weyl labels of the joint register is a double sum. -/
theorem sum_joinLab {M : Type*} [AddCommMonoid M] (g : Lab d (ι ⊕ κ) → M) :
    ∑ u, g u = ∑ v : Lab d ι, ∑ w : Lab d κ, g (joinLab v w) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv
    { toFun := fun u => (leftLab u, rightLab u)
      invFun := fun vw => joinLab vw.1 vw.2
      left_inv := joinLab_left_right
      right_inv := fun vw => by simp } _ _ fun u => by simp [joinLab_left_right])

/-- A sum over configurations of `ι ⊕ κ` is a double sum over the two registers. -/
theorem sum_config {M : Type*} [AddCommMonoid M] (g : (ι ⊕ κ → ZMod d) → M) :
    ∑ c, g c = ∑ a : ι → ZMod d, ∑ b : κ → ZMod d, g (Sum.elim a b) := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow ι κ (ZMod d)) _ _ fun c => by
    simp [Equiv.sumArrowEquivProdArrow]

theorem tensorOp_mul (A A' : Op d ι) (B B' : Op d κ) :
    tensorOp A B * tensorOp A' B' = tensorOp (A * A') (B * B') := by
  ext c c'
  simp only [Matrix.mul_apply, tensorOp_apply]
  rw [sum_config, Fintype.sum_mul_sum]
  simp only [elim_comp_inl, elim_comp_inr]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

theorem trace_tensorOp (A : Op d ι) (B : Op d κ) :
    (tensorOp A B).trace = A.trace * B.trace := by
  simp only [Matrix.trace, diag_apply, tensorOp_apply]
  rw [sum_config, Fintype.sum_mul_sum]
  simp

omit [NeZero d] [DecidableEq ι] [DecidableEq κ] in
/-- Matrix units of the joint register are tensor products of matrix units. -/
theorem single_elim (a a' : ι → ZMod d) (b b' : κ → ZMod d) (x : ℂ) :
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
    {F G : Op d (ι ⊕ κ) →ₗ[ℂ] α}
    (h : ∀ A B, F (tensorOp A B) = G (tensorOp A B)) : F = G := by
  classical
  cases nonempty_fintype ι; cases nonempty_fintype κ
  refine LinearMap.ext fun X => ?_
  rw [matrix_eq_sum_single X]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun c' _ => ?_
  obtain ⟨a, b, rfl⟩ : ∃ (a : ι → ZMod d) (b : κ → ZMod d), c = Sum.elim a b :=
    ⟨c ∘ Sum.inl, c ∘ Sum.inr, (Sum.elim_comp_inl_inr c).symm⟩
  obtain ⟨a', b', rfl⟩ : ∃ (a : ι → ZMod d) (b : κ → ZMod d), c' = Sum.elim a b :=
    ⟨c' ∘ Sum.inl, c' ∘ Sum.inr, (Sum.elim_comp_inl_inr c').symm⟩
  rw [single_elim, h]

omit [DecidableEq ι] [DecidableEq κ] in
/-- `W_(v,w) = W_v ⊗ W_w`. -/
theorem weyl_joinLab (v : Lab d ι) (w : Lab d κ) :
    weyl (joinLab v w) = tensorOp (weyl v) (weyl w) := by
  ext c c'
  rw [tensorOp_apply, weyl_apply, weyl_apply, weyl_apply]
  have hx : (c = c' + (joinLab v w).1) ↔
      (c ∘ Sum.inl = c' ∘ Sum.inl + v.1 ∧ c ∘ Sum.inr = c' ∘ Sum.inr + w.1) := by
    constructor
    · rintro rfl; exact ⟨rfl, rfl⟩
    · rintro ⟨h, h'⟩; funext i; cases i with
      | inl i => exact congrFun h i
      | inr i => exact congrFun h' i
  have hz : (joinLab v w).2 ⬝ᵥ c' = v.2 ⬝ᵥ (c' ∘ Sum.inl) + w.2 ⬝ᵥ (c' ∘ Sum.inr) := by
    simp [joinLab, dotProduct, Fintype.sum_sum_type]
  simp only [hx, hz, chi_add]
  split_ifs with h1 h2 h3 <;> first | ring1 | (exfalso; tauto)

/-! ### Tensor products of Weyl channels -/

/-- The error rates of the tensor product `E_p ⊗ E_q` of Weyl channels. -/
def prodRates (p : Lab d ι → ℝ) (q : Lab d κ → ℝ) (u : Lab d (ι ⊕ κ)) : ℝ :=
  p (leftLab u) * q (rightLab u)

/-- `(E_p ⊗ E_q)(A ⊗ B) = E_p(A) ⊗ E_q(B)`. -/
theorem weylChannel_prodRates (p : Lab d ι → ℝ) (q : Lab d κ → ℝ) (A : Op d ι) (B : Op d κ) :
    weylChannel (prodRates p q) (tensorOp A B) =
      tensorOp (weylChannel p A) (weylChannel q B) := by
  rw [weylChannel, sum_joinLab, weylChannel, weylChannel, tensorOp_sum_left]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [tensorOp_sum_right]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [prodRates, leftLab_joinLab, rightLab_joinLab, weyl_joinLab, tensorOp_mul,
    conjTranspose_tensorOp, tensorOp_mul, tensorOp_smul_left, tensorOp_smul_right, smul_smul]
  push_cast
  ring_nf

/-- The map `X ↦ (E_p X)ᵀ` as a complex-linear map. -/
noncomputable def pptLin {ν : Type*} [Fintype ν] [DecidableEq ν] (p : Lab d ν → ℝ) :
    Op d ν →ₗ[ℂ] Op d ν where
  toFun X := (weylChannel p X)ᵀ
  map_add' X Y := by rw [weylChannel_add, transpose_add]
  map_smul' c X := by rw [weylChannel_smul, transpose_smul]; rfl

/-- The Kraus map `X ↦ ∑ i, K i X K iᴴ` as a complex-linear map. -/
noncomputable def krausLin {α β R : Type*} [Fintype α] [Fintype β] [Fintype R]
    (K : R → Matrix β α ℂ) : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ where
  toFun X := ∑ r, K r * X * (K r)ᴴ
  map_add' X Y := by simp [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
  map_smul' c X := by simp [Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]

/-- The tensor product of PPT Weyl channels is a PPT Weyl channel: its error rates form a
probability distribution and `T ∘ (E ⊗ E') = (T ∘ E) ⊗ (T ∘ E')` is completely positive. -/
theorem IsPPTWeyl.prod {p : Lab d ι → ℝ} {q : Lab d κ → ℝ} (hp : IsPPTWeyl p)
    (hq : IsPPTWeyl q) : IsPPTWeyl (prodRates p q) where
  nonneg u := mul_nonneg (hp.nonneg _) (hq.nonneg _)
  sum_eq_one := by
    rw [sum_joinLab]
    simp only [prodRates, leftLab_joinLab, rightLab_joinLab, ← Finset.mul_sum,
      ← Finset.sum_mul, hp.sum_eq_one, hq.sum_eq_one, one_mul]
  ppt := by
    obtain ⟨r, K, hK⟩ := hp.ppt
    obtain ⟨r', L, hL⟩ := hq.ppt
    let M : Fin r × Fin r' → Op d (ι ⊕ κ) := fun ij => tensorOp (K ij.1) (L ij.2)
    refine IsKraus.of_fintype M fun X => ?_
    have h := ext_tensorOp (F := pptLin (prodRates p q)) (G := krausLin M) fun A B => by
      simp only [pptLin, krausLin, LinearMap.coe_mk, AddHom.coe_mk, weylChannel_prodRates,
        transpose_tensorOp, hK, hL, tensorOp_sum_left, tensorOp_sum_right, M,
        Fintype.sum_prod_type, conjTranspose_tensorOp, tensorOp_mul]
      exact Finset.sum_comm
    exact LinearMap.congr_fun h X

/-! ### Tensor products of states -/

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem posSemidef_tensorOp [Finite ι] [Finite κ] {A : Op d ι} {B : Op d κ} (hA : A.PosSemidef)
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

theorem IsState.tensorOp {ω : Op d ι} {ω' : Op d κ} (hω : IsState ω) (hω' : IsState ω') :
    IsState (tensorOp ω ω') :=
  ⟨posSemidef_tensorOp hω.1 hω'.1, by rw [trace_tensorOp, hω.2, hω'.2, one_mul]⟩

/-- Tensoring with a fixed operator on the right, as a real-linear map. -/
noncomputable def tensorRight (B : Op d κ) : Op d ι →ₗ[ℝ] Op d (ι ⊕ κ) where
  toFun A := tensorOp A B
  map_add' A A' := tensorOp_add_left A A' B
  map_smul' c A := by
    rw [← Complex.coe_smul, tensorOp_smul_left]; rfl

/-- Tensoring with a fixed operator on the left, as a real-linear map. -/
noncomputable def tensorLeft (A : Op d ι) : Op d κ →ₗ[ℝ] Op d (ι ⊕ κ) where
  toFun B := tensorOp A B
  map_add' B B' := tensorOp_add_right A B B'
  map_smul' c B := by
    rw [← Complex.coe_smul, tensorOp_smul_right]; rfl

/-- **Theorem 1 (i)** of arXiv:2611.41046, Lemma 2; qubit case arXiv:2611.34872, tensor stability: `ρ ∈ B_n`, `σ ∈ B_m` imply
`ρ ⊗ σ ∈ B_{n+m}`. -/
theorem tensorOp_mem_boundSet {ρ : Op d ι} {σ : Op d κ} (hρ : ρ ∈ boundSet d ι)
    (hσ : σ ∈ boundSet d κ) : tensorOp ρ σ ∈ boundSet d (ι ⊕ κ) := by
  -- first for `σ` an output of a PPT Weyl channel
  have step : ∀ σ ∈ pptOutputs d κ, tensorOp ρ σ ∈ boundSet d (ι ⊕ κ) := by
    rintro _ ⟨q, ω', hq, hω', rfl⟩
    have himg : tensorRight (weylChannel q ω') '' pptOutputs d ι ⊆ pptOutputs d (ι ⊕ κ) := by
      rintro _ ⟨_, ⟨p, ω, hp, hω, rfl⟩, rfl⟩
      exact ⟨prodRates p q, tensorOp ω ω', hp.prod hq, hω.tensorOp hω',
        (weylChannel_prodRates p q ω ω').symm⟩
    have : tensorRight (weylChannel q ω') ρ ∈ tensorRight (weylChannel q ω') '' boundSet d ι :=
      ⟨ρ, hρ, rfl⟩
    rw [boundSet, LinearMap.image_convexHull] at this
    exact convexHull_mono himg this
  have himg : tensorLeft ρ '' pptOutputs d κ ⊆ boundSet d (ι ⊕ κ) := by
    rintro _ ⟨σ, hσ, rfl⟩
    exact step σ hσ
  have : tensorLeft ρ σ ∈ tensorLeft ρ '' boundSet d κ := ⟨σ, hσ, rfl⟩
  rw [boundSet, LinearMap.image_convexHull] at this
  exact convexHull_min himg convex_boundSet this

/-- **Theorem 1 (iii)** of arXiv:2611.41046, Lemma 2; qubit case arXiv:2611.34872, appending qudits: `ρ ∈ B_n` implies
`ρ ⊗ |0…0⟩⟨0…0| ∈ B_{n+m}`, for any number `m` of appended qudits. -/
theorem tensorOp_zeroState_mem_boundSet {ρ : Op d ι} (hρ : ρ ∈ boundSet d ι) :
    tensorOp ρ (zeroState d κ) ∈ boundSet d (ι ⊕ κ) :=
  tensorOp_mem_boundSet hρ (subset_boundSet zeroState_mem_pptOutputs)

end BoundMagicQudit
