/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Channel.DiamondBounds
import FTQCLean.Binary.F2
import FTQCLean.FT.ThresholdTheorem

/-!
# Two logical qubits after a joint measurement

Let `A₁`, `A₂` and `B` be operators on a physical system that act as `Z₁`, `Z₂` and `X₁ X₂` of two
logical qubits. A measurement of `Z₁ Z₂` leaves a state that these operators determine: every other
logical Pauli operator that commutes with `Z₁ Z₂` is a product of them.

* `LogicalQubits.logicalState A₁ A₂ B φ`: the state of the two logical qubits in the vector `φ`,
  without the coherences between different values of `Z₁ Z₂`.
* `LogicalQubits.registerState`: the state with a classical register for the outcome.
* `LogicalQubits.shiftState`: the effect of logical flips and of a flip of the register.
* `LogicalQubits.sum_logicalState`: a family of Kraus operators through which the logical operators
  move up to signs acts by such flips.
* `LogicalQubits.traceDistance_mixture_le`: a mixture of states is close to a state if most of its
  parts are equal to it.
-/

open Finset Matrix
open scoped ComplexOrder

namespace LogicalQubits

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The sign of a bit. -/
def sgn (x : F2) : ℂ := (-1 : ℂ) ^ x.val

@[simp] theorem sgn_zero : sgn 0 = 1 := pow_zero _
@[simp] theorem sgn_one : sgn 1 = -1 := pow_one _

theorem sgn_add (x y : F2) : sgn (x + y) = sgn x * sgn y := by
  rcases F2.eq_zero_or_eq_one x with rfl | rfl <;> rcases F2.eq_zero_or_eq_one y with rfl | rfl <;>
    simp [show (1 : F2) + 1 = 0 from rfl]

theorem sgn_mul_self (x : F2) : sgn x * sgn x = 1 := by
  rcases F2.eq_zero_or_eq_one x with rfl | rfl <;> simp

theorem star_sgn (x : F2) : star (sgn x) = sgn x := by
  rcases F2.eq_zero_or_eq_one x with rfl | rfl <;> simp

/-- The projector on the value `x` of an operator with the eigenvalues `±1`. -/
noncomputable def proj (A : Matrix n n ℂ) (x : F2) : Matrix n n ℂ := (1 / 2 : ℂ) • (1 + sgn x • A)

/-- A power of an operator with a bit as the exponent. -/
def bpow (B : Matrix n n ℂ) (x : F2) : Matrix n n ℂ := if x = 1 then B else 1

/-- An observable with the eigenvalues `±1`. -/
structure IsSign (A : Matrix n n ℂ) : Prop where
  /-- It is Hermitian. -/
  herm : Aᴴ = A
  /-- Its square is one. -/
  sq : A * A = 1

section Proj

variable {A K B : Matrix n n ℂ}

theorem IsSign.proj_herm (h : IsSign A) (x : F2) : (proj A x)ᴴ = proj A x := by
  rw [proj, conjTranspose_smul, conjTranspose_add, conjTranspose_one, conjTranspose_smul, h.herm,
    star_sgn]
  norm_num

theorem IsSign.proj_mul_self (h : IsSign A) (x : F2) : proj A x * proj A x = proj A x := by
  have h1 : (1 + sgn x • A) * (1 + sgn x • A) = (2 : ℂ) • (1 + sgn x • A) := by
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul, Matrix.one_mul,
      Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, h.sq, smul_smul, sgn_mul_self, one_smul,
      two_smul]
    abel
  rw [proj, Matrix.smul_mul, Matrix.mul_smul, h1, smul_smul, smul_smul]
  norm_num

omit [Fintype n] in
theorem proj_add_proj (A : Matrix n n ℂ) : proj A 0 + proj A 1 = 1 := by
  rw [proj, proj, sgn_zero, sgn_one, one_smul, neg_smul, one_smul, ← smul_add,
    show (1 + A) + (1 + -A) = (2 : ℂ) • (1 : Matrix n n ℂ) by rw [two_smul]; abel, smul_smul]
  norm_num

/-- The two parts of a vector have the total norm of the vector. -/
theorem IsSign.sum_norm (h : IsSign A) (v : n → ℂ) :
    ∑ x : F2, star (proj A x *ᵥ v) ⬝ᵥ (proj A x *ᵥ v) = star v ⬝ᵥ v := by
  have h1 : ∀ x, star (proj A x *ᵥ v) ⬝ᵥ (proj A x *ᵥ v) = star v ⬝ᵥ (proj A x *ᵥ v) := fun x => by
    rw [star_mulVec, h.proj_herm, ← dotProduct_mulVec, mulVec_mulVec, h.proj_mul_self]
  have h2 : ∀ g : F2 → ℂ, ∑ x, g x = g 0 + g 1 := Fin.sum_univ_two
  rw [h2, h1, h1, ← dotProduct_add, ← add_mulVec, proj_add_proj, one_mulVec]

theorem IsSign.bpow_norm (h : IsSign B) (x : F2) (u v : n → ℂ) :
    star (bpow B x *ᵥ u) ⬝ᵥ (bpow B x *ᵥ v) = star u ⬝ᵥ v := by
  unfold bpow
  split_ifs
  · rw [star_mulVec, h.herm, ← dotProduct_mulVec, mulVec_mulVec, h.sq, one_mulVec]
  · simp

/-- A projector moves through a Kraus operator with a shift of its value. -/
theorem proj_mul_of_move {L : Matrix n n ℂ} {e : F2} (h : L * K = sgn e • (K * A)) (x : F2) :
    proj L x * K = K * proj A (x + e) := by
  rw [proj, proj, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul,
    Matrix.mul_one, Matrix.smul_mul, h, Matrix.mul_smul, smul_smul, sgn_add]

theorem bpow_mul_of_move {L : Matrix n n ℂ} {e : F2} (h : L * K = sgn e • (K * B)) (x : F2) :
    bpow L x * K = sgn (e * x) • (K * bpow B x) := by
  rcases F2.eq_zero_or_eq_one x with rfl | rfl
  · simp [bpow]
  · simp [bpow, h]

end Proj

/-! ### The states -/

/-- The component of `φ` with the values `x` of the two operators, moved to a common reference. -/
noncomputable def logicalVec (A₁ A₂ B : Matrix n n ℂ) (φ : n → ℂ) (x : F2 × F2) : n → ℂ :=
  bpow B x.1 *ᵥ (proj A₁ x.1 *ᵥ (proj A₂ x.2 *ᵥ φ))

/-- **The state of the two logical qubits** in the vector `φ`, without the coherences between
different values of `Z₁ Z₂`. The operators `A₁`, `A₂` and `B` act as `Z₁`, `Z₂` and `X₁ X₂`. -/
noncomputable def logicalState (A₁ A₂ B : Matrix n n ℂ) (φ : n → ℂ) :
    Matrix (F2 × F2) (F2 × F2) ℂ :=
  of fun x y => if x.1 + x.2 = y.1 + y.2 then
    star (logicalVec A₁ A₂ B φ y) ⬝ᵥ logicalVec A₁ A₂ B φ x else 0

/-- **The state with a classical register**: the part for the outcome `o` is `M o`. -/
def registerState (M : F2 → Matrix (F2 × F2) (F2 × F2) ℂ) :
    Matrix (F2 × F2 × F2) (F2 × F2 × F2) ℂ :=
  of fun i j => if i.1 = j.1 then M i.1 i.2 j.2 else 0

/-- Logical flips: `Z₁` changes its value if `a`, `Z₂` if `b`, and `X₁ X₂` if `c`. This is the
conjugation by `Z₁ ^ c X₁ ^ a X₂ ^ b`. -/
noncomputable def flipState (a b c : F2) (M : Matrix (F2 × F2) (F2 × F2) ℂ) :
    Matrix (F2 × F2) (F2 × F2) ℂ :=
  of fun x y => sgn (c * (x.1 + y.1)) * M (x + (a, b)) (y + (a, b))

theorem flipState_flipState (a b c a' b' c' : F2) (M : Matrix (F2 × F2) (F2 × F2) ℂ) :
    flipState a b c (flipState a' b' c' M) = flipState (a + a') (b + b') (c + c') M := by
  ext x y
  simp only [flipState, of_apply, Prod.fst_add, ← mul_assoc, ← sgn_add]
  have h : ∀ c c' x y a : F2, c * (x + y) + c' * (x + a + (y + a)) = (c + c') * (x + y) := by
    decide
  rw [h, show x + (a, b) + (a', b') = x + (a + a', b + b') from add_assoc x (a, b) (a', b'),
    show y + (a, b) + (a', b') = y + (a + a', b + b') from add_assoc y (a, b) (a', b')]

theorem flipState_zero (M : Matrix (F2 × F2) (F2 × F2) ℂ) : flipState 0 0 0 M = M := by
  ext x y
  simp only [flipState, of_apply, zero_mul, sgn_zero, one_mul]
  rw [show ((0 : F2), (0 : F2)) = 0 from rfl, add_zero, add_zero]

theorem flipState_sum {κ : Type*} (s : Finset κ) (a b c : F2)
    (M : κ → Matrix (F2 × F2) (F2 × F2) ℂ) :
    flipState a b c (∑ p ∈ s, M p) = ∑ p ∈ s, flipState a b c (M p) := by
  ext x y
  simp only [flipState, of_apply, Matrix.sum_apply, mul_sum]

/-- Logical flips together with a flip `d` of the register. -/
noncomputable def shiftState (a b c d : F2) (M : F2 → Matrix (F2 × F2) (F2 × F2) ℂ) :
    Matrix (F2 × F2 × F2) (F2 × F2 × F2) ℂ :=
  registerState fun o => flipState a b c (M (o + d))

theorem shiftState_zero (M : F2 → Matrix (F2 × F2) (F2 × F2) ℂ) :
    shiftState 0 0 0 0 M = registerState M := by
  simp only [shiftState, flipState_zero, add_zero]

theorem shiftState_eq (a b c d : F2) (M : F2 → Matrix (F2 × F2) (F2 × F2) ℂ) :
    shiftState a b c d M = diagonal (fun i : F2 × F2 × F2 => sgn (c * i.2.1)) *
      (registerState M).submatrix (Equiv.addRight (d, a, b)) (Equiv.addRight (d, a, b)) *
        (diagonal fun i : F2 × F2 × F2 => sgn (c * i.2.1))ᴴ := by
  ext i j
  rw [diagonal_conjTranspose, mul_diagonal, diagonal_mul]
  simp only [shiftState, registerState, flipState, of_apply, submatrix_apply, Equiv.coe_addRight,
    Pi.star_apply, star_sgn, Prod.fst_add, Prod.snd_add, add_left_inj]
  split_ifs
  · rw [mul_add, sgn_add]
    ring
  · simp

theorem posSemidef_shiftState {M : F2 → Matrix (F2 × F2) (F2 × F2) ℂ}
    (hM : (registerState M).PosSemidef) (a b c d : F2) : (shiftState a b c d M).PosSemidef := by
  rw [shiftState_eq]
  exact (hM.submatrix _).mul_mul_conjTranspose_same _

theorem trace_shiftState (M : F2 → Matrix (F2 × F2) (F2 × F2) ℂ) (a b c d : F2) :
    (shiftState a b c d M).trace = (registerState M).trace := by
  have h : ∀ i : F2 × F2 × F2, shiftState a b c d M i i =
      registerState M (i + (d, a, b)) (i + (d, a, b)) := by
    intro i
    simp only [shiftState, registerState, flipState, of_apply, ite_true, Prod.fst_add,
      Prod.snd_add]
    rw [CharTwo.add_self_eq_zero, mul_zero, sgn_zero, one_mul]
  simp only [Matrix.trace, diag_apply, h]
  exact Equiv.sum_comp (Equiv.addRight (d, a, b)) fun i => registerState M i i

section Ideal

variable {A₁ A₂ B S : Matrix n n ℂ} {ψ : n → ℂ}

/-- **The ideal state after the measurement** of the operator `S` in the state `ψ`, with the outcome
in the register. -/
noncomputable def idealState (A₁ A₂ B S : Matrix n n ℂ) (ψ : n → ℂ) :
    F2 → Matrix (F2 × F2) (F2 × F2) ℂ := fun o => logicalState A₁ A₂ B (proj S o *ᵥ ψ)

theorem posSemidef_idealState : (registerState (idealState A₁ A₂ B S ψ)).PosSemidef := by
  let W : Matrix (F2 × F2 × F2) (n × F2 × F2) ℂ := of fun i q =>
    if (i.1, i.2.1 + i.2.2) = q.2 then logicalVec A₁ A₂ B (proj S i.1 *ᵥ ψ) i.2 q.1 else 0
  have h : registerState (idealState A₁ A₂ B S ψ) = W * Wᴴ := by
    ext i j
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [W, conjTranspose_apply, of_apply, registerState, idealState, logicalState]
    by_cases h1 : (i.1, i.2.1 + i.2.2) = (j.1, j.2.1 + j.2.2)
    · have h2 := (Prod.mk.inj h1).1
      have h3 := (Prod.mk.inj h1).2
      rw [ite_eq_left h2, ite_eq_left h3, dotProduct]
      refine sum_congr rfl fun q _ => ?_
      rw [sum_eq_single (i.1, i.2.1 + i.2.2)]
      · rw [ite_eq_left rfl, ite_eq_left h1.symm, Pi.star_apply, h2, mul_comm]
      · intro x _ hx
        rw [ite_eq_right (Ne.symm hx), zero_mul]
      · exact fun h => absurd (mem_univ _) h
    · have h2 : (if i.1 = j.1 then (if i.2.1 + i.2.2 = j.2.1 + j.2.2 then
          star (logicalVec A₁ A₂ B (proj S i.1 *ᵥ ψ) j.2) ⬝ᵥ
            logicalVec A₁ A₂ B (proj S i.1 *ᵥ ψ) i.2 else 0) else 0) = 0 := by
        split_ifs with h2 h3
        · exact absurd (by rw [h2, h3]) h1
        · rfl
        · rfl
      rw [h2]
      refine (sum_eq_zero fun q _ => sum_eq_zero fun x _ => ?_).symm
      by_cases hx : (i.1, i.2.1 + i.2.2) = x
      · rw [ite_eq_right (fun h3 : (j.1, j.2.1 + j.2.2) = x => h1 (hx.trans h3.symm)), star_zero,
          mul_zero]
      · rw [ite_eq_right hx, zero_mul]
  rw [h]
  exact posSemidef_self_mul_conjTranspose W

theorem trace_idealState (h₁ : IsSign A₁) (h₂ : IsSign A₂) (hB : IsSign B) (hS : IsSign S)
    (hψ : star ψ ⬝ᵥ ψ = 1) : (registerState (idealState A₁ A₂ B S ψ)).trace = 1 := by
  simp only [Matrix.trace, diag_apply, registerState, idealState, logicalState, of_apply, ite_true,
    logicalVec, hB.bpow_norm, Fintype.sum_prod_type]
  have h3 : ∀ o, ∑ x : F2, ∑ y : F2, star (proj A₁ x *ᵥ (proj A₂ y *ᵥ (proj S o *ᵥ ψ))) ⬝ᵥ
      (proj A₁ x *ᵥ (proj A₂ y *ᵥ (proj S o *ᵥ ψ))) =
        star (proj S o *ᵥ ψ) ⬝ᵥ (proj S o *ᵥ ψ) := by
    intro o
    rw [sum_comm]
    simp only [h₁.sum_norm]
    exact h₂.sum_norm _
  simp only [h3, hS.sum_norm, hψ]

end Ideal

/-! ### Kraus operators that act by flips -/

section Move

variable {K A₁ A₂ B S L₁ L₂ L : Matrix n n ℂ} {a b c d : F2}

/-- The logical components move through a Kraus operator. -/
theorem logicalVec_move (h₁ : L₁ * K = sgn a • (K * A₁)) (h₂ : L₂ * K = sgn b • (K * A₂))
    (hL : L * K = sgn c • (K * B)) (ψ : n → ℂ) (x : F2 × F2) :
    logicalVec L₁ L₂ L (K *ᵥ ψ) x = sgn (c * x.1) • (K *ᵥ (bpow B x.1 *ᵥ
      (proj A₁ (x.1 + a) *ᵥ (proj A₂ (x.2 + b) *ᵥ ψ)))) := by
  unfold logicalVec
  rw [mulVec_mulVec _ (proj L₂ x.2), proj_mul_of_move h₂, ← mulVec_mulVec,
    mulVec_mulVec _ (proj L₁ x.1), proj_mul_of_move h₁, ← mulVec_mulVec,
    mulVec_mulVec _ (bpow L x.1), bpow_mul_of_move hL, smul_mulVec, ← mulVec_mulVec]

/-- A Kraus operator with a definite outcome contains the projector on this outcome. -/
theorem mul_proj_of_outcome {y : F2} (h : K * S = sgn (y + d) • K) (o : F2) :
    K * proj S (o + d) = if y = o then K else 0 := by
  rw [proj, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, h, smul_smul,
    ← sgn_add]
  split_ifs with h1
  · rw [h1, CharTwo.add_self_eq_zero, sgn_zero, one_smul, ← two_smul ℂ, smul_smul]
    norm_num
  · have h2 : o + d + (y + d) = 1 := by
      have h3 : ∀ y o d : F2, ¬ y = o → o + d + (y + d) = 1 := by decide
      exact h3 _ _ _ h1
    rw [h2, sgn_one, neg_one_smul, add_neg_cancel, smul_zero]

omit [DecidableEq n] in
theorem mul_proj_comm [DecidableEq n] {A : Matrix n n ℂ} (h : A * S = S * A) (z : F2) :
    A * proj S z = proj S z * A := by
  rw [proj, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one,
    Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul, h]

theorem proj_proj_comm {A : Matrix n n ℂ} (h : A * S = S * A) (x z : F2) :
    proj A x * proj S z = proj S z * proj A x := by
  rw [proj, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_one,
    Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul, mul_proj_comm h]

/-- The logical components of the state after the measurement of a commuting operator. -/
theorem logicalVec_proj (c₁ : A₁ * S = S * A₁) (c₂ : A₂ * S = S * A₂) (z : F2) (ψ : n → ℂ)
    (x : F2 × F2) : logicalVec A₁ A₂ B (proj S z *ᵥ ψ) x =
      bpow B x.1 *ᵥ (proj S z *ᵥ (proj A₁ x.1 *ᵥ (proj A₂ x.2 *ᵥ ψ))) := by
  unfold logicalVec
  rw [mulVec_mulVec _ (proj A₂ _) (proj S z), proj_proj_comm c₂, ← mulVec_mulVec,
    mulVec_mulVec _ (proj A₁ _) (proj S z), proj_proj_comm c₁, ← mulVec_mulVec]

/-- A common factor of the two vectors does not change the inner product. -/
theorem inner_bpow_proj (hB : IsSign B) (hS : IsSign S) (cB : B * S = S * B) (x y z a : F2)
    (u v : n → ℂ) :
    star (bpow B (y + a) *ᵥ (proj S z *ᵥ v)) ⬝ᵥ (bpow B (x + a) *ᵥ (proj S z *ᵥ u)) =
      star (bpow B y *ᵥ v) ⬝ᵥ (proj S z *ᵥ (bpow B x *ᵥ u)) := by
  have hpow : ∀ x z : F2, bpow B (x + z) = bpow B z * bpow B x := by
    intro x z
    have h1 : ¬ ((0 : F2) = 1) := by decide
    rcases F2.eq_zero_or_eq_one x with rfl | rfl <;>
      rcases F2.eq_zero_or_eq_one z with rfl | rfl <;>
      simp [bpow, h1, show (1 : F2) + 1 = 0 from rfl, hB.sq]
  have hQB : ∀ x, bpow B x * proj S z = proj S z * bpow B x := by
    intro x
    unfold bpow
    split_ifs
    · exact mul_proj_comm cB _
    · rw [Matrix.one_mul, Matrix.mul_one]
  rw [hpow, hpow, ← mulVec_mulVec, ← mulVec_mulVec, hB.bpow_norm, mulVec_mulVec _ _ (proj S z),
    hQB, mulVec_mulVec _ _ (proj S z), hQB, ← mulVec_mulVec, ← mulVec_mulVec,
    star_mulVec (proj S z), hS.proj_herm, ← dotProduct_mulVec,
    mulVec_mulVec _ (proj S z) (proj S z), hS.proj_mul_self]

end Move

/-- **Kraus operators through which the logical operators move up to signs act by flips.** Let
`L₁ K = ± K A₁`, `L₂ K = ± K A₂` and `L K = ± K B` with fixed signs, and let `K S = ± K` with a sign
that depends on the outcome `y p`. The parts with the outcome `o` together give the ideal state
after a measurement of `S`, up to flips. -/
theorem sum_logicalState {κ : Type*} [Fintype κ] {K : κ → Matrix n n ℂ}
    {A₁ A₂ B S L₁ L₂ L : Matrix n n ℂ} {a b c d : F2} {y : κ → F2}
    (hK : ∑ p, (K p)ᴴ * K p = 1) (h₁ : ∀ p, L₁ * K p = sgn a • (K p * A₁))
    (h₂ : ∀ p, L₂ * K p = sgn b • (K p * A₂)) (hL : ∀ p, L * K p = sgn c • (K p * B))
    (hy : ∀ p, K p * S = sgn (y p + d) • K p) (hB : IsSign B) (hS : IsSign S)
    (c₁ : A₁ * S = S * A₁) (c₂ : A₂ * S = S * A₂) (cB : B * S = S * B) (ψ : n → ℂ) (o : F2) :
    ∑ p with y p = o, logicalState L₁ L₂ L (K p *ᵥ ψ) =
      flipState a b c (idealState A₁ A₂ B S ψ (o + d)) := by
  ext u v
  have hpar : ∀ x y a x' y' b : F2, (x + a + (y + b) = x' + a + (y' + b)) = (x + y = x' + y') := by
    decide
  simp only [Matrix.sum_apply, logicalState, flipState, idealState, of_apply, Prod.fst_add,
    Prod.snd_add, hpar]
  by_cases huv : u.1 + u.2 = v.1 + v.2
  swap
  · simp only [ite_eq_right huv, sum_const_zero, mul_zero]
  simp only [ite_eq_left huv]
  -- the logical vectors behind the Kraus operators
  set w : F2 × F2 → n → ℂ := fun x => proj A₁ (x.1 + a) *ᵥ (proj A₂ (x.2 + b) *ᵥ ψ) with hw
  have hterm : ∀ p, (if y p = o then star (logicalVec L₁ L₂ L (K p *ᵥ ψ) v) ⬝ᵥ
      logicalVec L₁ L₂ L (K p *ᵥ ψ) u else 0) = sgn (c * (u.1 + v.1)) *
        (star (bpow B v.1 *ᵥ w v) ⬝ᵥ (((K p)ᴴ * K p) *ᵥ
          (proj S (o + d) *ᵥ (bpow B u.1 *ᵥ w u)))) := by
    intro p
    rw [← mulVec_mulVec, mulVec_mulVec _ (K p) (proj S (o + d)), mul_proj_of_outcome (hy p)]
    split_ifs
    · rw [logicalVec_move (h₁ p) (h₂ p) (hL p), logicalVec_move (h₁ p) (h₂ p) (hL p), star_smul,
        smul_dotProduct, dotProduct_smul, star_sgn, smul_smul, smul_eq_mul, ← sgn_add,
        star_mulVec (K p), ← dotProduct_mulVec]
      congr 2
      ring
    · simp
  rw [sum_filter, sum_congr rfl fun p _ => hterm p, ← mul_sum, ← dotProduct_sum, ← sum_mulVec, hK,
    one_mulVec, logicalVec_proj c₁ c₂, logicalVec_proj c₁ c₂]
  exact congrArg _ (inner_bpow_proj hB hS cB u.1 v.1 (o + d) a (w u) (w v)).symm

/-! ### Mixtures -/

/-- **A mixture of states is close to a state** if most of its parts are equal to it. -/
theorem traceDistance_mixture_le {N κ : Type*} [Fintype N] [DecidableEq N] [Fintype κ] {w : κ → ℝ}
    (hw0 : ∀ E, 0 ≤ w E) (hw1 : ∑ E, w E = 1) {τ : κ → Matrix N N ℂ} {τ₀ : Matrix N N ℂ}
    (hτ : ∀ E, w E ≠ 0 → (τ E).PosSemidef ∧ (τ E).trace = 1) (h₀ : τ₀.PosSemidef)
    (h₀1 : τ₀.trace = 1) (bad : κ → Prop) [DecidablePred bad]
    (hgood : ∀ E, w E ≠ 0 → ¬ bad E → τ E = τ₀) :
    traceDistance (∑ E, (w E : ℂ) • τ E) τ₀ ≤ ∑ E with bad E, w E := by
  set P : ℝ := ∑ E with bad E, w E with hP
  have hP0 : 0 ≤ P := sum_nonneg fun E _ => hw0 E
  have hterm : ∀ E, ((w E : ℂ) • τ E).PosSemidef := fun E => by
    by_cases h : w E = 0
    · rw [h, Complex.ofReal_zero, zero_smul]
      exact PosSemidef.zero
    · exact (hτ E h).1.smul (by exact_mod_cast hw0 E)
  have hA : (∑ E with bad E, (w E : ℂ) • τ E).PosSemidef := posSemidef_sum _ fun E _ => hterm E
  have hB : ((P : ℂ) • τ₀).PosSemidef := h₀.smul (by exact_mod_cast hP0)
  have htA : (∑ E with bad E, (w E : ℂ) • τ E).trace = P := by
    rw [trace_sum, hP, Complex.ofReal_sum]
    refine sum_congr rfl fun E _ => ?_
    by_cases h : w E = 0
    · simp [h]
    · rw [trace_smul, (hτ E h).2, smul_eq_mul, mul_one]
  have h1 := IndependentNoise.traceDistance_le_re_trace hA hB
    (by rw [htA, trace_smul, h₀1, smul_eq_mul, mul_one])
  rw [htA, Complex.ofReal_re] at h1
  have hsub : ∑ E, (w E : ℂ) • τ E - τ₀ = ∑ E with bad E, (w E : ℂ) • τ E - (P : ℂ) • τ₀ := by
    have h2 : ∑ E with ¬ bad E, (w E : ℂ) • τ E = (∑ E with ¬ bad E, (w E : ℂ)) • τ₀ := by
      rw [sum_smul]
      refine sum_congr rfl fun E hE => ?_
      by_cases h : w E = 0
      · simp [h]
      · rw [hgood E h (mem_filter.1 hE).2]
    have h3 : (P : ℂ) + ∑ E with ¬ bad E, (w E : ℂ) = 1 := by
      rw [hP, Complex.ofReal_sum, sum_filter_add_sum_filter_not]
      exact_mod_cast hw1
    rw [← sum_filter_add_sum_filter_not univ bad, h2, eq_sub_of_add_eq' h3, sub_smul, one_smul]
    abel
  rwa [traceDistance, hsub, ← traceDistance]

end LogicalQubits
