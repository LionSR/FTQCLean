/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.PauliCircuit
import FTQCLean.Clifford.Matrix.Stabilizer

/-!
# Phase-point operators: the two-bit model of CSS circuits in Hilbert space

The CSS circuits of `FTQCLean.FT.Tower.PauliCircuit` are given a two-bit sampling semantics: a
qubit carries an `X` bit `x` and a `Z` bit `z`. This file supplies the operators that make the
sampling model a statement about density matrices. To the phase-space point `(x, z)` of an
`n`-qubit register it attaches the operator

`A(x, z) = ∑ᵤ (-1)^(z · (u + x)) |u⟩⟨x|`  (`CSSTower.ppo`),

of trace one (`CSSTower.trace_ppo`), with `|0…0⟩⟨0…0| = 2^(-n) ∑_z A(0, z)`
(`CSSTower.sum_ppoB_zero`). These operators are not states (they are not Hermitian), but every
operation of the circuit class maps them to mixtures of operators of the same kind, exactly as
the two-bit model maps the point `(x, z)`:

* a Pauli operator `X^a Z^b` conjugates `A(x, z)` to `A(x + a, z + b)` (`CSSTower.pmat_conj_ppoB`);
* a `CNOT` from `c` to `t` conjugates `A(x, z)` to `A(x', z')` with `x'_t = x_t + x_c` and
  `z'_c = z_c + z_t` (`CSSTower.cnot_conj_ppoB`);
* the projection of the `Z` measurement with outcome `m` gives `0` unless `m = x_q`, and then the
  average of `A(x, z)` over the two values of `z_q` (`CSSTower.measProjZ_conj_ppoB`);
* the projection of the `X` measurement with outcome `m` gives `0` unless `m = z_q`, and then the
  average of `A(x, z)` over the two values of `x_q` (`CSSTower.measProjX_conj_ppoB`).

The projections are the library's `Pauli.measProj`, the Pauli operators are `Pauli.toMatrix`, and
the `CNOT` is `Clifford.cnot` (`CliffordGate.toMatrix` of `CliffordGate.CNOT`). These four rules
are the two-bit model of `FTQCLean.FT.Tower.PauliCircuit`: the model is the evolution of a
mixture of phase-point operators. That the operators `A` are covariant only for the CSS gates
(and not for the Hadamard or phase gate) is why the model is restricted to CSS circuits.

## Main definitions

* `F2.ofBool`, `CSSTower.toF`: bits and bit vectors as elements of `F2`.
* `F2.sign`: the sign `(-1)^a` of `a : F2`.
* `CSSTower.ppo`, `CSSTower.ppoB`: the phase-point operators.
* `CSSTower.pmat`: the matrix of the Pauli operator `X^a Z^b`.

## Main statements

* `CSSTower.trace_ppo`, `CSSTower.sum_ppoB_zero`.
* `CSSTower.pmat_conj_ppoB`, `CSSTower.cnot_conj_ppoB`, `CSSTower.measProjZ_conj_ppoB`,
  `CSSTower.measProjX_conj_ppoB`: the covariance rules.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Sections 3.1 (Pauli matrices), 6.1 (Clifford gates), 6.2 (eq. (6.61), the
measurement projections) and 12.3 (CSS circuits).
-/

open Matrix Finset

namespace CSSTower

/-! ### Bits in `F2` -/

@[simp] theorem bf_false : F2.ofBool false = 0 := rfl

@[simp] theorem bf_true : F2.ofBool true = 1 := rfl

@[simp] theorem bf_zero : F2.ofBool 0 = 0 := rfl

theorem bf_add (a b : Bool) : F2.ofBool (a + b) = F2.ofBool a + F2.ofBool b := by
  cases a <;> cases b <;> decide

/-- `F2.ofBool` of an exclusive or is the sum. -/
theorem bf_xor (a b : Bool) : F2.ofBool (xor a b) = F2.ofBool a + F2.ofBool b :=
  bf_add a b

/-- `F2.ofBool` of a sum of bits is the sum of the `F2.ofBool`s. -/
theorem bf_sum {ι : Type} (s : Finset ι) (f : ι → Bool) :
    F2.ofBool (∑ i ∈ s, f i) = ∑ i ∈ s, F2.ofBool (f i) :=
  map_sum (AddMonoidHom.mk' F2.ofBool bf_add) f s

theorem bf_not (a : Bool) : F2.ofBool (!a) = F2.ofBool a + 1 := by
  cases a <;> decide

theorem bf_injective : Function.Injective F2.ofBool := by
  decide

/-- A bit vector as a vector over `F2`. -/
def toF {Q : Type} (x : Q → Bool) : Q → F2 := fun q => F2.ofBool (x q)

section ToF

variable {Q : Type}

@[simp] theorem toF_apply (x : Q → Bool) (q : Q) : toF x q = F2.ofBool (x q) := rfl

@[simp] theorem toF_zero : toF (0 : Q → Bool) = 0 := rfl

theorem toF_add (x y : Q → Bool) : toF (x + y) = toF x + toF y :=
  funext fun q => bf_add (x q) (y q)

theorem toF_injective : Function.Injective (toF (Q := Q)) := fun _ _ h =>
  funext fun q => bf_injective (congrFun h q)

theorem toF_update [DecidableEq Q] (x : Q → Bool) (q : Q) (c : Bool) :
    toF (Function.update x q c) = Function.update (toF x) q (F2.ofBool c) := by
  funext q'
  by_cases h : q' = q
  · subst h; simp
  · simp [Function.update_of_ne h]

theorem toF_single [DecidableEq Q] (q : Q) (c : Bool) : toF (Pi.single q c) =
  Pi.single q (F2.ofBool c) :=
  by
  funext q'
  by_cases h : q' = q
  · subst h; simp
  · simp [h]

end ToF

/-! ### Signs -/

/-- The sign of a sum of bits is the product of their signs. -/
theorem sg_finset_sum {ι : Type*} (s : Finset ι) (f : ι → F2) :
    F2.sign ℂ (∑ i ∈ s, f i) = ∏ i ∈ s, F2.sign ℂ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, F2.sign_add, ih]

/-- The sign of a sum over all indices is the product of the signs. -/
theorem sg_sum {ι : Type*} [Fintype ι] (f : ι → F2) :
    F2.sign ℂ (∑ i, f i) = ∏ i, F2.sign ℂ (f i) :=
  sg_finset_sum Finset.univ f

/-- The sign `(-1)^a` has norm one. -/
theorem norm_sg (a : F2) : ‖F2.sign ℂ a‖ = 1 := by
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;> simp

theorem sg_ne_zero (a : F2) : F2.sign ℂ a ≠ 0 := by
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;> simp

@[simp] theorem star_sg (a : F2) : star (F2.sign ℂ a) = F2.sign ℂ a := by
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;> simp

/-- `(1 + (-1)^a) / 2` is the indicator of `a = 0`. -/
theorem one_add_sg (a : F2) : (1 + F2.sign ℂ a) = if a = 0 then 2 else 0 := by
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;> norm_num

/-! ### Phase-point operators -/

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- **The phase-point operator** `A(x, z) = ∑ᵤ (-1)^(z · (u + x)) |u⟩⟨x|` of the point `(x, z)`
of the phase space of the register `Q`. -/
noncomputable def ppo (x z : Q → F2) : Matrix (Q → F2) (Q → F2) ℂ :=
  Matrix.of fun u v => if v = x then F2.sign ℂ (z ⬝ᵥ (u + x)) else 0

/-- The phase-point operator of a point with bit coordinates. -/
noncomputable abbrev ppoB (x z : Q → Bool) : Matrix (Q → F2) (Q → F2) ℂ :=
  ppo (toF x) (toF z)

omit [DecidableEq Q] in
theorem ppo_apply (x z u v : Q → F2) :
    ppo x z u v = if v = x then F2.sign ℂ (z ⬝ᵥ (u + x)) else 0 := rfl

/-- **A phase-point operator has trace one.** -/
theorem trace_ppo (x z : Q → F2) : (ppo x z).trace = 1 := by
  rw [Matrix.trace, Finset.sum_eq_single x]
  · simp [ppo_apply, F2.vec_add_self]
  · intro u _ hu
    simp [ppo_apply, hu]
  · simp

/-- The character sum: `∑_z (-1)^(z · u)` over the bit vectors `z` is `2^n` at `u = 0` and `0`
elsewhere. -/
theorem sum_sg_dot (u : Q → F2) :
    ∑ z : Q → Bool, F2.sign ℂ (toF z ⬝ᵥ u) = if u = 0 then (2 : ℂ) ^ Fintype.card Q else 0 := by
  split_ifs with hu
  · subst hu
    simp [Fintype.card_bool]
  · obtain ⟨q, hq⟩ : ∃ q, u q ≠ 0 := by
      by_contra h
      exact hu (funext fun q => by_contra fun hq => h ⟨q, hq⟩)
    have hq1 : u q = 1 := F2.eq_one_of_ne_zero hq
    set e : Q → Bool := Pi.single q true
    have hshift : ∑ z : Q → Bool, F2.sign ℂ (toF z ⬝ᵥ u) = ∑ z : Q → Bool,
      F2.sign ℂ (toF (z + e) ⬝ᵥ u) :=
      (Fintype.sum_equiv (Equiv.addRight e) _ _ fun _ => rfl).symm
    have hneg : ∑ z : Q → Bool, F2.sign ℂ (toF (z + e) ⬝ᵥ u) = -∑ z : Q → Bool,
      F2.sign ℂ (toF z ⬝ᵥ u) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [toF_add, add_dotProduct, F2.sign_add, toF_single, single_dotProduct, bf_true, one_mul,
        hq1, F2.sign_one, mul_neg_one]
    have h2 : (2 : ℂ) * ∑ z : Q → Bool, F2.sign ℂ (toF z ⬝ᵥ u) = 0 := by
      linear_combination hshift + hneg
    simpa using h2

/-- **The basis state `|0…0⟩⟨0…0|` is the average of the phase-point operators `A(0, z)`.** -/
theorem sum_ppoB_zero :
    ∑ z : Q → Bool, ppoB 0 z = (2 : ℂ) ^ Fintype.card Q • Matrix.single 0 0 1 := by
  ext u v
  rw [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply]
  simp only [ppoB, toF_zero, ppo_apply, add_zero]
  by_cases hv : v = 0
  · subst hv
    simp only [↓reduceIte, smul_eq_mul]
    rw [sum_sg_dot]
    by_cases hu : u = 0
    · simp [hu]
    · simp [hu, Ne.symm hu]
  · simp [hv, Ne.symm hv]

/-! ### Pauli operators -/

/-- The matrix of the Pauli operator `X^a Z^b`. -/
noncomputable def pmat (a b : Q → F2) : Matrix (Q → F2) (Q → F2) ℂ :=
  Pauli.toMatrix (⟨a, b, 0⟩ : Pauli Q)

theorem pmat_apply (a b t s : Q → F2) :
    pmat a b t s = if t = s + a then F2.sign ℂ (b ⬝ᵥ s) else 0 := by
  rw [pmat, Pauli.toMatrix_apply]
  simp [F2.sign]

/-- `X^0 Z^0` is the identity. -/
theorem pmat_zero_zero : pmat (0 : Q → F2) 0 = 1 := by
  rw [pmat]
  exact map_one _

/-- The Pauli operator `X^a Z^b` applied to a vector: a shift by `a` and the sign of `b`. -/
theorem pmat_mulVec_apply (a b : Q → F2) (v : (Q → F2) → ℂ) (σ : Q → F2) :
    (pmat a b *ᵥ v) σ = F2.sign ℂ (b ⬝ᵥ (σ + a)) * v (σ + a) := by
  simp only [mulVec, dotProduct, pmat_apply, ite_mul, zero_mul]
  rw [Finset.sum_eq_single (σ + a)]
  · rw [ite_eq_left (by rw [add_assoc, F2.vec_add_self, add_zero])]
  · intro t _ ht
    exact ite_eq_right fun h => ht (by rw [h, add_assoc, F2.vec_add_self, add_zero])
  · simp

/-- The Pauli operator `X^a` applied to a vector is a shift by `a`. -/
theorem pmat_zero_mulVec_apply (a : Q → F2) (v : (Q → F2) → ℂ) (σ : Q → F2) :
    (pmat a 0 *ᵥ v) σ = v (σ + a) := by
  rw [pmat_mulVec_apply, zero_dotProduct, F2.sign_zero, one_mul]

theorem pmat_mul_apply (a b : Q → F2) (N : Matrix (Q → F2) (Q → F2) ℂ) (u v : Q → F2) :
    (pmat a b * N) u v = F2.sign ℂ (b ⬝ᵥ (u + a)) * N (u + a) v := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (u + a)]
  · rw [pmat_apply, ite_eq_left (by rw [add_assoc, F2.vec_add_self, add_zero])]
  · intro k _ hk
    rw [pmat_apply, ite_eq_right, zero_mul]
    intro h
    exact hk (by rw [h, add_assoc, F2.vec_add_self, add_zero])
  · simp

theorem mul_pmat_conjTranspose_apply (a b : Q → F2) (N : Matrix (Q → F2) (Q → F2) ℂ)
    (u v : Q → F2) : (N * (pmat a b)ᴴ) u v = N u (v + a) * F2.sign ℂ (b ⬝ᵥ (v + a)) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (v + a)]
  · rw [conjTranspose_apply, pmat_apply, ite_eq_left (by rw [add_assoc, F2.vec_add_self, add_zero]),
      star_sg]
  · intro k _ hk
    rw [conjTranspose_apply, pmat_apply, ite_eq_right, star_zero, mul_zero]
    intro h
    exact hk (by rw [h, add_assoc, F2.vec_add_self, add_zero])
  · simp

/-- **The product of two Pauli matrices**:
`X^a Z^b X^{a'} Z^{b'} = (-1)^{b · a'} X^{a + a'} Z^{b + b'}`. -/
theorem pmat_mul_pmat (a b a' b' : Q → F2) :
    pmat a b * pmat a' b' = F2.sign ℂ (b ⬝ᵥ a') • pmat (a + a') (b + b') := by
  ext u v
  rw [pmat_mul_apply, Matrix.smul_apply, pmat_apply, pmat_apply, smul_eq_mul]
  have hiff : u + a = v + a' ↔ u = v + (a + a') := by
    constructor <;> intro h <;> funext q <;> have h' := congrFun h q <;>
      simp only [Pi.add_apply] at h' ⊢ <;> revert h' <;> generalize u q = x₁ <;>
      generalize a q = x₂ <;> generalize v q = x₃ <;> generalize a' q = x₄ <;>
      revert x₁ x₂ x₃ x₄ <;> decide
  by_cases h : u + a = v + a'
  · rw [ite_eq_left h, ite_eq_left (hiff.mp h), h, dotProduct_add, F2.sign_add, add_dotProduct,
      F2.sign_add]
    ring
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (hiff.mpr h')), mul_zero, mul_zero]

/-- Conjugating by two Pauli operators in turn is conjugating by their product: the sign of the
product cancels. -/
theorem pmat_conj_pmat_conj (a b a' b' : Q → F2) (ρ : Matrix (Q → F2) (Q → F2) ℂ) :
    pmat a b * (pmat a' b' * ρ * (pmat a' b')ᴴ) * (pmat a b)ᴴ =
      pmat (a + a') (b + b') * ρ * (pmat (a + a') (b + b'))ᴴ := by
  have h : pmat a b * (pmat a' b' * ρ * (pmat a' b')ᴴ) * (pmat a b)ᴴ =
      pmat a b * pmat a' b' * ρ * (pmat a b * pmat a' b')ᴴ := by
    rw [conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [h, pmat_mul_pmat, Matrix.smul_mul, Matrix.smul_mul, conjTranspose_smul, Matrix.mul_smul,
    smul_smul, star_sg, F2.sign_mul_self, one_smul]

theorem mul_pmat_apply (a b : Q → F2) (N : Matrix (Q → F2) (Q → F2) ℂ) (u v : Q → F2) :
    (N * pmat a b) u v = N u (v + a) * F2.sign ℂ (b ⬝ᵥ v) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (v + a)]
  · rw [pmat_apply, ite_eq_left rfl]
  · intro k _ hk
    rw [pmat_apply, ite_eq_right, mul_zero]
    intro h
    exact hk h
  · simp

/-- **Pauli covariance**: `X^a Z^b` conjugates `A(x, z)` to `A(x + a, z + b)`. -/
theorem pmat_conj_ppo (a b x z : Q → F2) :
    pmat a b * ppo x z * (pmat a b)ᴴ = ppo (x + a) (z + b) := by
  ext u v
  rw [mul_pmat_conjTranspose_apply, pmat_mul_apply, ppo_apply, ppo_apply]
  by_cases hv : v + a = x
  · have hv' : v = x + a := by rw [← hv, add_assoc, F2.vec_add_self, add_zero]
    rw [ite_eq_left hv, ite_eq_left hv', hv, ← F2.sign_add, ← F2.sign_add]
    congr 1
    simp only [dotProduct_add, add_dotProduct]
    abel
  · rw [ite_eq_right hv,
      ite_eq_right fun h => hv (by rw [h, add_assoc, F2.vec_add_self, add_zero])]
    simp

/-- Pauli covariance, for bit vectors. -/
theorem pmat_conj_ppoB (a b x z : Q → Bool) :
    pmat (toF a) (toF b) * ppoB x z * (pmat (toF a) (toF b))ᴴ = ppoB (x + a) (z + b) := by
  rw [ppoB, pmat_conj_ppo, ← toF_add, ← toF_add]

theorem pmat_conjTranspose (a b : Q → F2) : (pmat a b)ᴴ = F2.sign ℂ (a ⬝ᵥ b) • pmat a b := by
  ext u v
  rw [conjTranspose_apply, Matrix.smul_apply, pmat_apply, pmat_apply, smul_eq_mul]
  by_cases h : v = u + a
  · have h' : u = v + a := by rw [h, add_assoc, F2.vec_add_self, add_zero]
    rw [ite_eq_left h, ite_eq_left h', star_sg, h, dotProduct_add, F2.sign_add, dotProduct_comm a b,
      ← mul_assoc, mul_comm (F2.sign ℂ (b ⬝ᵥ a)), mul_assoc, F2.sign_mul_self, mul_one]
  · rw [ite_eq_right h, ite_eq_right fun h' => h (by rw [h', add_assoc, F2.vec_add_self,
      add_zero]), star_zero, mul_zero]

/-! ### The `CNOT` -/

/-- The action of the `CNOT` from `c` to `t` on bit strings. -/
def cmap (c t : Q) (s : Q → F2) : Q → F2 :=
  Function.update s t (s t + s c)

omit [Fintype Q] in
theorem cmap_eq (c t : Q) (s : Q → F2) : cmap c t s = s + Pi.single t (s c) := by
  funext q
  by_cases h : q = t
  · subst h; simp [cmap]
  · simp [cmap, h]

omit [Fintype Q] in
theorem cmap_cmap {c t : Q} (h : c ≠ t) (s : Q → F2) : cmap c t (cmap c t s) = s := by
  have hc : (s + Pi.single t (s c) : Q → F2) c = s c := by simp [h]
  rw [cmap_eq, cmap_eq, hc, add_assoc, ← Pi.single_add, F2.add_self, Pi.single_zero, add_zero]

omit [Fintype Q] in
theorem cmap_add (c t : Q) (s s' : Q → F2) : cmap c t (s + s') = cmap c t s + cmap c t s' := by
  rw [cmap_eq, cmap_eq, cmap_eq]
  funext q
  simp only [Pi.add_apply, Pi.single_apply]
  split_ifs <;> abel

theorem dot_cmap (c t : Q) (z y : Q → F2) :
    z ⬝ᵥ cmap c t y = Function.update z c (z c + z t) ⬝ᵥ y := by
  have hz : Function.update z c (z c + z t) = z + Pi.single c (z t) := by
    funext q
    by_cases h : q = c
    · subst h; simp
    · simp [h]
  rw [cmap_eq, hz, dotProduct_add, add_dotProduct, dotProduct_single, single_dotProduct,
    mul_comm]

theorem cnot_mul_apply {c t : Q} (h : c ≠ t) (N : Matrix (Q → F2) (Q → F2) ℂ) (u v : Q → F2) :
    (Clifford.cnot c t * N) u v = N (cmap c t u) v := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (cmap c t u)]
  · rw [show Clifford.cnot c t u (cmap c t u) = 1 from ite_eq_left (cmap_cmap h u).symm,
      one_mul]
  · intro k _ hk
    rw [Clifford.cnot, Matrix.of_apply, ite_eq_right, zero_mul]
    intro he
    apply hk
    have he' : u = cmap c t k := he
    rw [he', cmap_cmap h]
  · simp

theorem mul_cnot_conjTranspose_apply {c t : Q} (h : c ≠ t) (N : Matrix (Q → F2) (Q → F2) ℂ)
    (u v : Q → F2) : (N * (Clifford.cnot c t)ᴴ) u v = N u (cmap c t v) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (cmap c t v)]
  · rw [conjTranspose_apply,
      show Clifford.cnot c t v (cmap c t v) = 1 from ite_eq_left (cmap_cmap h v).symm,
      star_one, mul_one]
  · intro k _ hk
    rw [conjTranspose_apply, Clifford.cnot, Matrix.of_apply, ite_eq_right, star_zero, mul_zero]
    intro he
    apply hk
    have he' : v = cmap c t k := he
    rw [he', cmap_cmap h]
  · simp

/-- **`CNOT` covariance**: the `CNOT` from `c` to `t` conjugates `A(x, z)` to `A(x', z')`, with
`x'_t = x_t + x_c` and `z'_c = z_c + z_t`. -/
theorem cnot_conj_ppo {c t : Q} (h : c ≠ t) (x z : Q → F2) :
    Clifford.cnot c t * ppo x z * (Clifford.cnot c t)ᴴ =
      ppo (cmap c t x) (Function.update z c (z c + z t)) := by
  ext u v
  rw [mul_cnot_conjTranspose_apply h, cnot_mul_apply h, ppo_apply, ppo_apply]
  by_cases hv : cmap c t v = x
  · have hv' : v = cmap c t x := by rw [← hv, cmap_cmap h]
    rw [ite_eq_left hv, ite_eq_left hv', ← dot_cmap, cmap_add, cmap_cmap h]
  · rw [ite_eq_right hv, ite_eq_right fun h' => hv (by rw [h', cmap_cmap h])]

/-- `CNOT` covariance, for bit vectors. -/
theorem cnot_conj_ppoB {c t : Q} (h : c ≠ t) (x z : Q → Bool) :
    Clifford.cnot c t * ppoB x z * (Clifford.cnot c t)ᴴ =
      ppoB (Function.update x t (x t + x c)) (Function.update z c (z c + z t)) := by
  unfold ppoB
  rw [cnot_conj_ppo h, toF_update, toF_update, bf_add, bf_add]
  rfl

/-! ### Measurement projections -/

theorem toMatrix_signed (b : F2) (a c : Q → F2) :
    Pauli.toMatrix (Pauli.signed b (⟨a, c, 0⟩ : Pauli Q)) = F2.sign ℂ b • pmat a c := by
  ext u v
  rw [Pauli.toMatrix_apply, Matrix.smul_apply, pmat_apply, smul_eq_mul]
  simp only [Pauli.signed, zero_add]
  rcases F2.eq_zero_or_eq_one b with rfl | rfl
  · split_ifs <;> simp [F2.sign]
  · split_ifs
    · simp [F2.sign, show (2 : ZMod 4).val = 2 from rfl, show (1 : ZMod 2).val = 1 from rfl]
    · simp

/-- The projection of the measurement of `X` on `q` with outcome `(-1)^b`. -/
theorem measProj_X (q : Q) (b : F2) :
    Pauli.measProj (Pauli.X q) b = (1 / 2 : ℂ) • (1 + F2.sign ℂ b • pmat (Pi.single q 1) 0) := by
  rw [Pauli.measProj, ← toMatrix_signed]
  rfl

/-- The projection of the measurement of `Z` on `q` with outcome `(-1)^b`. -/
theorem measProj_Z (q : Q) (b : F2) :
    Pauli.measProj (Pauli.Z q) b = (1 / 2 : ℂ) • (1 + F2.sign ℂ b • pmat 0 (Pi.single q 1)) := by
  rw [Pauli.measProj, ← toMatrix_signed]
  rfl

/-- A projection onto an eigenspace of `Z` on the qubit `q` absorbs a `Z` on `q`, with its
eigenvalue. -/
theorem measProjZ_mul_Z (q : Q) (b : F2) :
    Pauli.measProj (Pauli.Z q) b * pmat 0 (Pi.single q 1) =
      F2.sign ℂ b • Pauli.measProj (Pauli.Z q) b := by
  rw [measProj_Z, Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul,
    pmat_mul_pmat, dotProduct_zero, F2.sign_zero, one_smul, F2.vec_add_self, F2.vec_add_self,
    pmat_zero_zero]
  rcases F2.eq_zero_or_eq_one b with rfl | rfl <;> simp <;> module

theorem pmat_single_conjTranspose (q : Q) : (pmat (Pi.single q 1) 0)ᴴ = pmat (Pi.single q 1) 0 :=
  by rw [pmat_conjTranspose, dotProduct_zero, F2.sign_zero, one_smul]

theorem pmat_single_conjTranspose' (q : Q) : (pmat 0 (Pi.single q 1))ᴴ = pmat 0 (Pi.single q 1) :=
  by rw [pmat_conjTranspose, zero_dotProduct, F2.sign_zero, one_smul]

theorem measProj_X_conjTranspose (q : Q) (b : F2) :
    (Pauli.measProj (Pauli.X q) b)ᴴ = Pauli.measProj (Pauli.X q) b := by
  rw [measProj_X, conjTranspose_smul, conjTranspose_add, conjTranspose_one, conjTranspose_smul,
    pmat_single_conjTranspose, star_sg]
  norm_num

theorem measProj_Z_conjTranspose (q : Q) (b : F2) :
    (Pauli.measProj (Pauli.Z q) b)ᴴ = Pauli.measProj (Pauli.Z q) b := by
  rw [measProj_Z, conjTranspose_smul, conjTranspose_add, conjTranspose_one, conjTranspose_smul,
    pmat_single_conjTranspose', star_sg]
  norm_num

theorem pmatX_mul_ppo (q : Q) (x z : Q → F2) :
    pmat (Pi.single q 1) 0 * ppo x z = F2.sign ℂ (z q) • ppo x z := by
  ext u v
  rw [Matrix.smul_apply, pmat_mul_apply, ppo_apply, ppo_apply, zero_dotProduct, F2.sign_zero,
    one_mul,
    smul_eq_mul]
  split_ifs
  · rw [← F2.sign_add, add_right_comm, dotProduct_add, dotProduct_single, mul_one, add_comm]
  · simp

theorem ppo_mul_pmatX (q : Q) (x z : Q → F2) :
    ppo x z * pmat (Pi.single q 1) 0 = F2.sign ℂ (z q) • ppo (x + Pi.single q 1) z := by
  ext u v
  rw [Matrix.smul_apply, mul_pmat_apply, ppo_apply, ppo_apply, zero_dotProduct, F2.sign_zero,
    mul_one,
    smul_eq_mul]
  by_cases hv : v + Pi.single q 1 = x
  · have hv' : v = x + Pi.single q 1 := by rw [← hv, add_assoc, F2.vec_add_self, add_zero]
    rw [ite_eq_left hv, ite_eq_left hv', ← add_assoc u x, dotProduct_add z (u + x),
      dotProduct_single, mul_one, F2.sign_add]
    linear_combination (-F2.sign ℂ (z ⬝ᵥ (u + x))) * F2.sign_mul_self (R := ℂ) (z q)
  · rw [ite_eq_right hv, ite_eq_right fun h => hv (by rw [h, add_assoc, F2.vec_add_self,
      add_zero]), mul_zero]

theorem ppo_mul_pmatZ (q : Q) (x z : Q → F2) :
    ppo x z * pmat 0 (Pi.single q 1) = F2.sign ℂ (x q) • ppo x z := by
  ext u v
  rw [Matrix.smul_apply, mul_pmat_apply, ppo_apply, ppo_apply, add_zero, smul_eq_mul,
    single_dotProduct, one_mul]
  split_ifs with hv
  · rw [hv, mul_comm]
  · simp

theorem pmatZ_mul_ppo (q : Q) (x z : Q → F2) :
    pmat 0 (Pi.single q 1) * ppo x z = F2.sign ℂ (x q) • ppo x (z + Pi.single q 1) := by
  ext u v
  rw [Matrix.smul_apply, pmat_mul_apply, ppo_apply, ppo_apply, add_zero, smul_eq_mul,
    single_dotProduct, one_mul]
  split_ifs
  · rw [add_dotProduct, single_dotProduct, one_mul, Pi.add_apply, F2.sign_add, F2.sign_add]
    linear_combination (-(F2.sign ℂ (u q) * F2.sign ℂ (z ⬝ᵥ (u + x)))) * F2.sign_mul_self (R :=
      ℂ)  (x q)
  · simp

/-- **The `Z` measurement**: the projection of the outcome `(-1)^b` maps `A(x, z)` to `0` unless
`b = x_q`, and then to the average of `A(x, z)` over the two values of `z_q`. -/
theorem measProjZ_conj_ppo (q : Q) (b : F2) (x z : Q → F2) :
    Pauli.measProj (Pauli.Z q) b * ppo x z * Pauli.measProj (Pauli.Z q) b =
      if x q = b then (1 / 2 : ℂ) • (ppo x z + ppo x (z + Pi.single q 1)) else 0 := by
  have hA : ppo x z * Pauli.measProj (Pauli.Z q) b =
      ((1 / 2 : ℂ) * (1 + F2.sign ℂ b * F2.sign ℂ (x q))) • ppo x z := by
    rw [measProj_Z, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul,
      ppo_mul_pmatZ, smul_smul]
    module
  have hB : Pauli.measProj (Pauli.Z q) b * ppo x z =
      (1 / 2 : ℂ) • (ppo x z + (F2.sign ℂ b * F2.sign ℂ (x q)) • ppo x (z + Pi.single q 1)) := by
    rw [measProj_Z, Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul,
      pmatZ_mul_ppo, smul_smul]
  rw [Matrix.mul_assoc, hA, Matrix.mul_smul, hB, smul_smul]
  by_cases h : x q = b
  · rw [ite_eq_left h, ← h, F2.sign_mul_self]
    module
  · have hb : F2.sign ℂ b * F2.sign ℂ (x q) = -1 := by rw [← F2.sign_add,
      F2.add_eq_one_of_ne (Ne.symm h), F2.sign_one]
    rw [ite_eq_right h, hb]
    norm_num

/-- **The `X` measurement**: the projection of the outcome `(-1)^b` maps `A(x, z)` to `0` unless
`b = z_q`, and then to the average of `A(x, z)` over the two values of `x_q`. -/
theorem measProjX_conj_ppo (q : Q) (b : F2) (x z : Q → F2) :
    Pauli.measProj (Pauli.X q) b * ppo x z * Pauli.measProj (Pauli.X q) b =
      if z q = b then (1 / 2 : ℂ) • (ppo x z + ppo (x + Pi.single q 1) z) else 0 := by
  have hA : Pauli.measProj (Pauli.X q) b * ppo x z =
      ((1 / 2 : ℂ) * (1 + F2.sign ℂ b * F2.sign ℂ (z q))) • ppo x z := by
    rw [measProj_X, Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul,
      pmatX_mul_ppo, smul_smul]
    module
  have hB : ppo x z * Pauli.measProj (Pauli.X q) b =
      (1 / 2 : ℂ) • (ppo x z + (F2.sign ℂ b * F2.sign ℂ (z q)) • ppo (x + Pi.single q 1) z) := by
    rw [measProj_X, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul,
      ppo_mul_pmatX, smul_smul]
  rw [hA, Matrix.smul_mul, hB, smul_smul]
  by_cases h : z q = b
  · rw [ite_eq_left h, ← h, F2.sign_mul_self]
    module
  · have hb : F2.sign ℂ b * F2.sign ℂ (z q) = -1 := by rw [← F2.sign_add,
      F2.add_eq_one_of_ne (Ne.symm h), F2.sign_one]
    rw [ite_eq_right h, hb]
    norm_num

end CSSTower
