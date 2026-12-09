/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AFTJointSurface
import FTQCLean.FT.AFTFoldGates

/-!
# Concrete layers of joint-frame circuits

Zhou et al., arXiv:2406.17653v2, Definition of the transversal realization and of the
surface-code realization.

## Part 1: generic lemmas on carried check products
-/

open Matrix Pauli Finset

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace AFT

namespace JointCircuit

variable {B : ℕ} {ι κ Lg : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype Lg] [DecidableEq Lg] (C : JointCircuit B ι κ Lg)

/-- **The symplectic vector of a carried check product** (Zhou et al., arXiv:2406.17653v2, SI
Section *Algorithmic fault tolerance*): a list of gates acting on the fold coordinates by an
involution `A` carries the product of the checks with coefficients `K` to an operator whose
symplectic vector is that of the product with coefficients `Aᵀ K`. -/
theorem toSymp_apply_checkOp (g : List (CliffordGate (Fin B × ι)))
    (A : Matrix (Fin B × Bool) (Fin B × Bool) F2)
    (hlay : ∀ V, (CliffordCircuit.apply g (ofSymp (foldSymp C.σ V))).toSymp =
      foldSymp C.σ (A * V))
    (hinv : A * A = 1) (K : Matrix (Fin B × Bool) κ F2) :
    (CliffordCircuit.apply g (C.checkOp K)).toSymp = C.checkSymp (Aᵀ * K) := by
  refine C.eq_of_form_foldSymp fun W => ?_
  have h1 := PauliAut.form_toSymp_apply (CliffordCircuit.toPauliAut g)
    (GenPauli.ofSymp (foldSymp C.σ (A * W))) (C.checkOp K)
  rw [CliffordCircuit.toPauliAut_apply, CliffordCircuit.toPauliAut_apply, hlay,
    ← Matrix.mul_assoc, hinv, Matrix.one_mul, GenPauli.toSymp_ofSymp, checkOp,
    GenPauli.toSymp_ofSymp, form_foldSymp_checkSymp] at h1
  rw [show C.checkOp K = ofSymp (C.checkSymp K) from rfl, h1, form_foldSymp_checkSymp,
    trace_mul_transpose_mul]
  simp only [Matrix.mul_assoc]

/-- A carried check product with trivial phase is the check product of `Aᵀ K`. (2406.17653 SI
§B) -/
theorem apply_checkOp_of_phase (g : List (CliffordGate (Fin B × ι)))
    (A : Matrix (Fin B × Bool) (Fin B × Bool) F2)
    (hlay : ∀ V, (CliffordCircuit.apply g (ofSymp (foldSymp C.σ V))).toSymp =
      foldSymp C.σ (A * V))
    (hinv : A * A = 1) (K : Matrix (Fin B × Bool) κ F2)
    (hph : (CliffordCircuit.apply g (C.checkOp K)).phase = 0) :
    CliffordCircuit.apply g (C.checkOp K) = C.checkOp (Aᵀ * K) := by
  have h := C.toSymp_apply_checkOp g A hlay hinv K
  ext1
  · exact congrArg Symp.x h
  · exact congrArg Symp.z h
  · exact hph

/-- A list of gates acts multiplicatively. (2406.17653 SI §B) -/
theorem apply_mul (g : List (CliffordGate (Fin B × ι))) (P Q : Pauli (Fin B × ι)) :
    CliffordCircuit.apply g (P * Q) = CliffordCircuit.apply g P * CliffordCircuit.apply g Q := by
  rw [← CliffordCircuit.toPauliAut_apply, ← CliffordCircuit.toPauliAut_apply,
    ← CliffordCircuit.toPauliAut_apply, map_mul]

/-- A list of gates fixes the identity. (2406.17653 SI §B) -/
theorem apply_one (g : List (CliffordGate (Fin B × ι))) :
    CliffordCircuit.apply g (1 : Pauli (Fin B × ι)) = 1 := by
  rw [← CliffordCircuit.toPauliAut_apply, map_one]

/-- Every coefficient matrix is the sum of its entries times the unit matrices. (2406.17653 SI
§B) -/
theorem sum_smul_unitK (K : Matrix (Fin B × Bool) κ F2) :
    ∑ x : (Fin B × Bool) × κ, K x.1 x.2 • unitK x.1 x.2 = K := by
  ext v j
  rw [Matrix.sum_apply, Finset.sum_eq_single (v, j)]
  · simp [unitK]
  · rintro ⟨v', j'⟩ - h
    have : ¬ (v = v' ∧ j = j') := fun hh => h (by rw [hh.1, hh.2])
    simp [unitK, this]
  · simp

/-- **Carried check products from carried checks** (Zhou et al., arXiv:2406.17653v2, SI Section
*Algorithmic fault tolerance*): for a fold-symmetric CSS code, a list of gates acting on the fold
coordinates by an involution `A` carries every product of checks to the product of checks with
coefficients `Aᵀ K`, with trivial phase, as soon as it carries every single check to an operator
with trivial phase. -/
theorem apply_checkOp_of_unit_phase (hC : C.IsCSS) (g : List (CliffordGate (Fin B × ι)))
    (A : Matrix (Fin B × Bool) (Fin B × Bool) F2)
    (hlay : ∀ V, (CliffordCircuit.apply g (ofSymp (foldSymp C.σ V))).toSymp =
      foldSymp C.σ (A * V))
    (hinv : A * A = 1)
    (hph : ∀ v j, (CliffordCircuit.apply g (C.checkOp (unitK v j))).phase = 0)
    (K : Matrix (Fin B × Bool) κ F2) :
    CliffordCircuit.apply g (C.checkOp K) = C.checkOp (Aᵀ * K) := by
  rw [← sum_smul_unitK K]
  refine Finset.sum_induction _
    (fun K => CliffordCircuit.apply g (C.checkOp K) = C.checkOp (Aᵀ * K)) ?_ ?_ ?_
  · intro K K' h h'
    rw [← C.checkOp_mul hC, apply_mul, h, h', C.checkOp_mul hC, Matrix.mul_add]
  · rw [checkOp_zero, apply_one, Matrix.mul_zero, checkOp_zero]
  · rintro ⟨v, j⟩ -
    rcases F2.eq_zero_or_eq_one (K v j) with h | h
    · rw [h, zero_smul, checkOp_zero, apply_one, Matrix.mul_zero, checkOp_zero]
    · rw [h, one_smul]
      exact C.apply_checkOp_of_phase g A hlay hinv _ (hph v j)

end JointCircuit

/-! ### The layers and their block matrices -/

/-- **The transversal layers of a joint-frame circuit** (Zhou et al., arXiv:2406.17653v2,
transversal and surface-code realizations): transversal `CNOT` from block `c` to block `t`, fold
`H` on block `b` (transversal `H` followed by the reflection), fold `S` on block `b`. -/
inductive JLayer (B : ℕ) where
  /-- Transversal `CNOT` with control block `c` and target block `t`. -/
  | cnot (c t : Fin B) (h : c ≠ t) : JLayer B
  /-- Fold `H` on block `b`. -/
  | foldH (b : Fin B) : JLayer B
  /-- Fold `S` on block `b`. -/
  | foldS (b : Fin B) : JLayer B

namespace JLayer

variable {B : ℕ}

/-- **The action of a layer on the fold coordinates** (module docstring of `FT/AFTJoint.lean`):
`CNOT` from `c` to `t` adds `V (c, false)` to `V (t, false)` and `V (t, true)` to `V (c, true)`;
fold `H` on `b` exchanges `V (b, false)` and `V (b, true)`; fold `S` on `b` adds `V (b, false)` to
`V (b, true)`. -/
def act {α : Type*} : JLayer B → Matrix (Fin B × Bool) α F2 → Matrix (Fin B × Bool) α F2
  | cnot c t _, V => Matrix.of fun v q => V v q + (if v = (t, false) then V (c, false) q else 0) +
      (if v = (c, true) then V (t, true) q else 0)
  | foldH b, V => Matrix.of fun v q => if v.1 = b then V (b, !v.2) q else V v q
  | foldS b, V => Matrix.of fun v q => V v q + if v = (b, true) then V (b, false) q else 0

/-- **The block matrix of a layer** on the virtual blocks: its action on the identity. -/
def lay (L : JLayer B) : Matrix (Fin B × Bool) (Fin B × Bool) F2 :=
  L.act 1

/-- The block matrix acts by `act`. (2406.17653 SI §B) -/
theorem lay_mul {α : Type*} [Fintype α] (L : JLayer B) (V : Matrix (Fin B × Bool) α F2) :
    L.lay * V = L.act V := by
  ext v q
  cases L with
  | cnot c t h =>
    simp only [lay, act, Matrix.mul_apply, Matrix.of_apply, add_mul, Finset.sum_add_distrib,
      ite_mul, zero_mul, Matrix.one_apply, one_mul]
    simp
  | foldH b =>
    simp only [lay, act, Matrix.mul_apply, Matrix.of_apply, ite_mul, Matrix.one_apply, one_mul,
      zero_mul]
    split_ifs <;> simp
  | foldS b =>
    simp only [lay, act, Matrix.mul_apply, Matrix.of_apply, add_mul, Finset.sum_add_distrib,
      ite_mul, zero_mul, Matrix.one_apply, one_mul]
    simp

/-- The action of a layer is an involution. (2406.17653 SI §B) -/
theorem act_act {α : Type*} (L : JLayer B) (V : Matrix (Fin B × Bool) α F2) :
    L.act (L.act V) = V := by
  ext v q
  cases L with
  | cnot c t h =>
    have h1 : ((t, false) : Fin B × Bool) ≠ (c, true) := by simp
    have h2 : ((c, false) : Fin B × Bool) ≠ (t, false) := by simp [h]
    have h3 : ((c, false) : Fin B × Bool) ≠ (c, true) := by simp
    have h4 : ((t, true) : Fin B × Bool) ≠ (t, false) := by simp
    have h5 : ((t, true) : Fin B × Bool) ≠ (c, true) := by simp [Ne.symm h]
    simp only [act, Matrix.of_apply, h2, h3, h4, h5, ite_false, add_zero]
    by_cases hv : v = (t, false)
    · subst hv; simp [h1, add_assoc, CharTwo.add_self_eq_zero]
    · by_cases hv' : v = (c, true)
      · subst hv'; simp [add_assoc, CharTwo.add_self_eq_zero]
      · simp [hv, hv']
  | foldH b =>
    obtain ⟨b', s⟩ := v
    simp only [act, Matrix.of_apply]
    by_cases hv : b' = b
    · subst hv; simp
    · simp [hv]
  | foldS b =>
    simp only [act, Matrix.of_apply]
    by_cases hv : v = (b, true)
    · subst hv; simp [add_assoc, CharTwo.add_self_eq_zero]
    · simp [hv]

/-- **The block matrix of a layer squares to the identity.** (2406.17653 SI §B) -/
theorem lay_mul_self (L : JLayer B) : L.lay * L.lay = 1 := by
  rw [lay_mul, lay, act_act]

end JLayer

end AFT
