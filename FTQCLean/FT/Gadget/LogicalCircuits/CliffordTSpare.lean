/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Gadget.LogicalCircuits.CliffordWordInput

/-!
# Two ancilla blocks appended to a register of logical blocks

Gottesman (arXiv:1310.2984, Section 6, l.447–449 and l.573–583) performs the `π/8` gate by a
gadget that couples a data qubit to ancilla blocks holding a magic state and then measures the
ancillas. This file supplies the calculus of a register of `M + 2` blocks of logical qubits `K`
whose last two blocks are such ancillas.

* A vector of the register is a pair of vectors of the first `M` blocks and of the last two
  (`CliffordWord.spareJoin`); the mixed-basis read-out vector of the register is the product of
  the read-out vectors of the two parts (`CliffordWord.mixedVec_spare`), and the Born law of the
  register is the Born law of the first `M` blocks in the state conditioned on the read-out
  vector of the last two (`CliffordWord.spareCond`, `CliffordWord.mixedBorn_spare`).
* A logical Clifford step of the first `M` blocks lifts to the register
  (`CliffordWord.CliffStep.liftSpare`); a lifted circuit is the circuit tensored with the
  identity on the last two blocks (`CliffordWord.cliffWord_map_liftSpare`).
* A Pauli frame `X^a Z^b` shifts the outcome of the read-out by the read-out of its point
  (`CliffordWord.mixedBorn_pmat_conj`).
-/

open Finset Matrix CSSTower CSSInput PhaseTeleport

namespace CliffordWord

section Join

variable {M : ℕ} {K : Type} [Fintype K] [DecidableEq K]

/-- The vector of the register of `M + 2` blocks with restriction `a` to the first `M` blocks
and `s` to the last two. -/
def spareJoin (a : Fin M × K → F2) (s : Fin 2 × K → F2) : Fin (M + 2) × K → F2 :=
  fun p => Sum.elim a s (spareSplit M K p)

omit [Fintype K] [DecidableEq K] in
@[simp] theorem spareJoin_castAdd (a : Fin M × K → F2) (s : Fin 2 × K → F2) (i : Fin M)
    (q : K) : spareJoin a s (Fin.castAdd 2 i, q) = a (i, q) := by
  simp [spareJoin]

omit [Fintype K] [DecidableEq K] in
@[simp] theorem spareJoin_natAdd (a : Fin M × K → F2) (s : Fin 2 × K → F2) (j : Fin 2)
    (q : K) : spareJoin a s (Fin.natAdd M j, q) = s (j, q) := by
  simp [spareJoin]

omit [Fintype K] [DecidableEq K] in
theorem spareJoin_left (a : Fin M × K → F2) (s : Fin 2 × K → F2) :
    (fun p : Fin M × K => spareJoin a s (Fin.castAdd 2 p.1, p.2)) = a := by
  funext p
  simp

omit [Fintype K] [DecidableEq K] in
theorem spareJoin_right (a : Fin M × K → F2) (s : Fin 2 × K → F2) :
    (fun p : Fin 2 × K => spareJoin a s (Fin.natAdd M p.1, p.2)) = s := by
  funext p
  simp

omit [Fintype K] [DecidableEq K] in
theorem spareJoin_restrict (u : Fin (M + 2) × K → F2) :
    spareJoin (fun p => u (Fin.castAdd 2 p.1, p.2)) (fun p => u (Fin.natAdd M p.1, p.2)) = u := by
  funext ⟨i, q⟩
  obtain ⟨i', rfl⟩ | ⟨j, rfl⟩ := exists_castAdd_or_natAdd i <;> simp

omit [Fintype K] [DecidableEq K] in
theorem spareJoin_inj {a a' : Fin M × K → F2} {s s' : Fin 2 × K → F2} :
    spareJoin a s = spareJoin a' s' ↔ a = a' ∧ s = s' := by
  constructor
  · intro h
    exact ⟨by rw [← spareJoin_left a s, h, spareJoin_left],
      by rw [← spareJoin_right a s, h, spareJoin_right]⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- A sum over the vectors of the register of `M + 2` blocks is a double sum over their
restrictions to the first `M` and the last two blocks. -/
theorem sum_spareJoin {R : Type} [AddCommMonoid R] (f : (Fin (M + 2) × K → F2) → R) :
    ∑ u, f u = ∑ a, ∑ s, f (spareJoin a s) := by
  rw [← Fintype.sum_prod_type']
  refine (Fintype.sum_equiv (Equiv.mk (fun u : Fin (M + 2) × K → F2 =>
    ((fun p : Fin M × K => u (Fin.castAdd 2 p.1, p.2)),
      (fun p : Fin 2 × K => u (Fin.natAdd M p.1, p.2))))
    (fun as => spareJoin as.1 as.2) (fun u => spareJoin_restrict u)
    (fun as => by simp only [spareJoin_left, spareJoin_right])) _ _ fun u => ?_)
  simp only [Equiv.coe_fn_mk, spareJoin_restrict]

omit [Fintype K] [DecidableEq K] in
theorem regTensor_apply_spareJoin (σ : Matrix (Fin M × K → F2) (Fin M × K → F2) ℂ)
    (τ : Matrix (Fin 2 × K → F2) (Fin 2 × K → F2) ℂ) (a b : Fin M × K → F2)
    (s t : Fin 2 × K → F2) :
    regTensor σ τ (spareJoin a s) (spareJoin b t) = σ a b * τ s t := by
  rw [regTensor_apply, spareJoin_left, spareJoin_left, spareJoin_right, spareJoin_right]

/-- **Inserting a vector of the last two blocks**: the matrix sending a vector `x` of the first
`M` blocks to the product vector `x ⊗ v` of the register of `M + 2` blocks. -/
noncomputable def spareIns (v : (Fin 2 × K → F2) → ℂ) :
    Matrix (Fin (M + 2) × K → F2) (Fin M × K → F2) ℂ :=
  Matrix.of fun u a => if (fun p : Fin M × K => u (Fin.castAdd 2 p.1, p.2)) = a then
    v (fun p => u (Fin.natAdd M p.1, p.2)) else 0

theorem spareIns_mulVec (v : (Fin 2 × K → F2) → ℂ) (x : (Fin M × K → F2) → ℂ)
    (u : Fin (M + 2) × K → F2) :
    (spareIns v *ᵥ x) u = x (fun p => u (Fin.castAdd 2 p.1, p.2)) *
      v (fun p => u (Fin.natAdd M p.1, p.2)) := by
  simp only [mulVec, dotProduct, spareIns, of_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  ring

omit [DecidableEq K] in
@[simp] theorem spareIns_spareJoin (v : (Fin 2 × K → F2) → ℂ) (a b : Fin M × K → F2)
    (s : Fin 2 × K → F2) : spareIns v (spareJoin a s) b = if a = b then v s else 0 := by
  simp only [spareIns, of_apply, spareJoin_left, spareJoin_right]

/-- **A gate on the first `M` blocks commutes with inserting a vector of the last two.** -/
theorem regTensor_one_mul_spareIns (B : Matrix (Fin M × K → F2) (Fin M × K → F2) ℂ)
    (v : (Fin 2 × K → F2) → ℂ) :
    regTensor B 1 * spareIns v = spareIns v * B := by
  ext u a
  rw [Matrix.mul_apply, Matrix.mul_apply, sum_spareJoin]
  conv_lhs => rw [← spareJoin_restrict u]
  simp only [regTensor_apply_spareJoin, spareIns, of_apply, spareJoin_left, spareJoin_right,
    Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  simp [Finset.sum_ite_eq', mul_comm]

/-- **A product state with a pure state of the last two blocks** is the conjugation by the
insertion of the vector. -/
theorem regTensor_vecMulVec (X : Matrix (Fin M × K → F2) (Fin M × K → F2) ℂ)
    (m : (Fin 2 × K → F2) → ℂ) :
    regTensor X (vecMulVec m (star m)) = spareIns m * X * (spareIns m)ᴴ := by
  ext u w
  conv_lhs => rw [← spareJoin_restrict u, ← spareJoin_restrict w]
  have hs : ∀ (P : Prop) [Decidable P] (c : ℂ), star (if P then c else 0) =
      if P then star c else 0 := fun P _ c => by split_ifs <;> simp
  rw [regTensor_apply_spareJoin, Matrix.mul_apply]
  simp only [Matrix.mul_apply, spareIns, conjTranspose_apply, of_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, hs, mul_ite, mul_zero, vecMulVec_apply,
    Pi.star_apply]
  ring

/-- **The conditional state of the first `M` blocks** given the vector `v` of the last two:
`(⟨v| ⊗ 1) X (|v⟩ ⊗ 1)`. -/
noncomputable def spareCond (v : (Fin 2 × K → F2) → ℂ)
    (X : Matrix (Fin (M + 2) × K → F2) (Fin (M + 2) × K → F2) ℂ) :
    Matrix (Fin M × K → F2) (Fin M × K → F2) ℂ :=
  (spareIns v)ᴴ * X * spareIns v

/-- **Conditioning commutes with a gate on the first `M` blocks.** -/
theorem spareCond_regTensor_conj (v : (Fin 2 × K → F2) → ℂ)
    (A : Matrix (Fin M × K → F2) (Fin M × K → F2) ℂ)
    (X : Matrix (Fin (M + 2) × K → F2) (Fin (M + 2) × K → F2) ℂ) :
    spareCond v (regTensor A 1 * X * (regTensor A 1)ᴴ) = A * spareCond v X * Aᴴ := by
  have h : (regTensor A 1)ᴴ * spareIns v = spareIns v * Aᴴ := by
    rw [conjTranspose_regTensor, conjTranspose_one, regTensor_one_mul_spareIns]
  have h' : (spareIns v)ᴴ * regTensor A 1 = A * (spareIns v)ᴴ := by
    rw [← conjTranspose_conjTranspose (regTensor A 1), ← conjTranspose_mul, h,
      conjTranspose_mul, conjTranspose_conjTranspose]
  simp only [spareCond, Matrix.mul_assoc]
  rw [h, ← Matrix.mul_assoc (spareIns v)ᴴ, h']
  simp only [Matrix.mul_assoc]

omit [DecidableEq K] in
/-- A sum over the qubits of the register of `M + 2` blocks splits into the qubits of the first
`M` blocks and those of the last two. -/
theorem sum_qubit_spare {R : Type} [AddCommMonoid R] (g : Fin (M + 2) × K → R) :
    ∑ p, g p = ∑ p : Fin M × K, g (Fin.castAdd 2 p.1, p.2) +
      ∑ p : Fin 2 × K, g (Fin.natAdd M p.1, p.2) := by
  rw [Fintype.sum_prod_type, Fin.sum_univ_add, Fintype.sum_prod_type, Fintype.sum_prod_type]

omit [Fintype K] [DecidableEq K] in
theorem forall_qubit_spare (P : Fin (M + 2) × K → Prop) :
    (∀ p, P p) ↔ (∀ p : Fin M × K, P (Fin.castAdd 2 p.1, p.2)) ∧
      ∀ p : Fin 2 × K, P (Fin.natAdd M p.1, p.2) := by
  refine ⟨fun h => ⟨fun p => h _, fun p => h _⟩, fun h ⟨i, q⟩ => ?_⟩
  obtain ⟨i', rfl⟩ | ⟨j, rfl⟩ := exists_castAdd_or_natAdd i
  exacts [h.1 (i', q), h.2 (j, q)]

/-- **The mixed basis vector of the register of `M + 2` blocks** is the product of the mixed basis
vectors of the first `M` blocks and of the last two. -/
theorem mixedVec_spare (bas : Fin (M + 2) → Bool) (y : Fin (M + 2) → (K → F2) × (K → F2)) :
    mixedVec bas y = spareIns (mixedVec (fun j => bas (Fin.natAdd M j)) fun j => y (Fin.natAdd M j))
      *ᵥ mixedVec (fun i => bas (Fin.castAdd 2 i)) fun i => y (Fin.castAdd 2 i) := by
  funext u
  rw [spareIns_mulVec]
  conv_lhs => rw [← spareJoin_restrict u]
  set a := fun p : Fin M × K => u (Fin.castAdd 2 p.1, p.2)
  set s := fun p : Fin 2 × K => u (Fin.natAdd M p.1, p.2)
  have hcard : #(univ.filter fun p : Fin (M + 2) × K => bas p.1 = true) =
      #(univ.filter fun p : Fin M × K => bas (Fin.castAdd 2 p.1) = true) +
        #(univ.filter fun p : Fin 2 × K => bas (Fin.natAdd M p.1) = true) := by
    simp only [Finset.card_filter]
    exact sum_qubit_spare _
  have hdot : readZ bas y ⬝ᵥ spareJoin a s =
      readZ (fun i => bas (Fin.castAdd 2 i)) (fun i => y (Fin.castAdd 2 i)) ⬝ᵥ a +
        readZ (fun j => bas (Fin.natAdd M j)) (fun j => y (Fin.natAdd M j)) ⬝ᵥ s := by
    simp only [dotProduct]
    rw [sum_qubit_spare]
    simp [readZ]
  have hsq : ∀ m n : ℕ, (((Real.sqrt ((2 : ℝ) ^ (m + n)))⁻¹ : ℝ) : ℂ) =
      (((Real.sqrt ((2 : ℝ) ^ m))⁻¹ : ℝ) : ℂ) * (((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) : ℂ) := by
    intro m n
    rw [pow_add, Real.sqrt_mul (by positivity), mul_inv]
    push_cast
    rfl
  unfold mixedVec
  simp only [forall_qubit_spare (M := M) (K := K), spareJoin_castAdd, spareJoin_natAdd,
    Prod.mk.eta]
  by_cases h2 : ∀ p : Fin M × K, bas (Fin.castAdd 2 p.1) = false →
      a p = (y (Fin.castAdd 2 p.1)).1 p.2
  · by_cases h3 : ∀ p : Fin 2 × K, bas (Fin.natAdd M p.1) = false →
        s p = (y (Fin.natAdd M p.1)).1 p.2
    · rw [ite_eq_left ⟨h2, h3⟩, ite_eq_left h2, ite_eq_left h3, hcard, hsq, hdot, F2.sign_add]
      ring
    · rw [ite_eq_right fun h => h3 h.2, ite_eq_right h3, mul_zero]
  · rw [ite_eq_right fun h => h2 h.1, ite_eq_right h2, zero_mul]

/-- **The Born law of the register of `M + 2` blocks conditioned on the last two**: the
probability of `y` is that of the restriction of `y` to the first `M` blocks in the state
conditioned on the mixed basis vector of the last two, for the outcomes whose components on the
last two blocks are read by their bases, and `0` for the others. -/
theorem mixedBorn_spare (X : Matrix (Fin (M + 2) × K → F2) (Fin (M + 2) × K → F2) ℂ)
    (bas : Fin (M + 2) → Bool) (y : Fin (M + 2) → (K → F2) × (K → F2)) :
    mixedBorn X bas y =
      if ∀ j : Fin 2, LogicalCSS.selPair (bas (Fin.natAdd M j)) (y (Fin.natAdd M j)) =
          y (Fin.natAdd M j) then
        mixedBorn (spareCond (mixedVec (fun j => bas (Fin.natAdd M j))
          fun j => y (Fin.natAdd M j)) X) (fun i => bas (Fin.castAdd 2 i))
          (fun i => y (Fin.castAdd 2 i))
      else 0 := by
  have hsel : (∀ i, LogicalCSS.selPair (bas i) (y i) = y i) ↔
      (∀ i : Fin M, LogicalCSS.selPair (bas (Fin.castAdd 2 i)) (y (Fin.castAdd 2 i)) =
        y (Fin.castAdd 2 i)) ∧
      ∀ j : Fin 2, LogicalCSS.selPair (bas (Fin.natAdd M j)) (y (Fin.natAdd M j)) =
        y (Fin.natAdd M j) :=
    ⟨fun h => ⟨fun i => h _, fun j => h _⟩, fun h i =>
      Fin.addCases (motive := fun i => LogicalCSS.selPair (bas i) (y i) = y i) h.1 h.2 i⟩
  unfold mixedBorn
  simp only [hsel]
  by_cases h2 : ∀ j : Fin 2, LogicalCSS.selPair (bas (Fin.natAdd M j)) (y (Fin.natAdd M j)) =
      y (Fin.natAdd M j)
  · rw [ite_eq_left h2]
    refine if_congr ⟨fun h => h.1, fun h => ⟨h, h2⟩⟩ ?_ rfl
    rw [mixedVec_spare, spareCond, star_mulVec, ← dotProduct_mulVec, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, Matrix.mul_assoc]
  · simp [h2]

end Join

section Lift

variable {M : ℕ} {K : Type} [Fintype K] [DecidableEq K]

omit [Fintype K] [DecidableEq K] in
theorem castAdd_ne_natAdd_qubit (p : Fin M × K) (j : Fin 2) (q : K) :
    (Fin.castAdd 2 p.1, p.2) ≠ (Fin.natAdd M j, q) := fun e => by
  have := congrArg (fun r => r.1.val) e
  simp only [Fin.val_castAdd, Fin.val_natAdd] at this
  omega

/-- **A step of a logical Clifford circuit on the first `M` of `M + 2` blocks.** -/
def CliffStep.liftSpare : CliffStep M K → CliffStep (M + 2) K
  | .cnot c t h => .cnot (Fin.castAdd 2 c.1, c.2) (Fin.castAdd 2 t.1, t.2) fun e =>
      h (Prod.ext_iff.2 ⟨Fin.castAdd_injective _ _ (Prod.ext_iff.1 e).1, (Prod.ext_iff.1 e).2⟩)
  | .had q => .had (Fin.castAdd 2 q.1, q.2)
  | .phase q => .phase (Fin.castAdd 2 q.1, q.2)

omit [Fintype K] in
theorem update_spareJoin_castAdd (a : Fin M × K → F2) (s : Fin 2 × K → F2) (p : Fin M × K)
    (x : F2) :
    Function.update (spareJoin a s) (Fin.castAdd 2 p.1, p.2) x =
      spareJoin (Function.update a p x) s := by
  funext ⟨i, q⟩
  obtain ⟨i', rfl⟩ | ⟨j, rfl⟩ := exists_castAdd_or_natAdd i
  · have e : ((Fin.castAdd 2 i', q) = (Fin.castAdd 2 p.1, p.2)) ↔ ((i', q) = p) := by
      simp [Prod.ext_iff]
    rw [Function.update_apply, spareJoin_castAdd, spareJoin_castAdd, Function.update_apply]
    exact if_congr e rfl rfl
  · rw [Function.update_of_ne (castAdd_ne_natAdd_qubit p j q).symm]
    simp

omit [Fintype K] in
theorem update_spareJoin_natAdd (a : Fin M × K → F2) (s : Fin 2 × K → F2) (j : Fin 2) (q : K)
    (x : F2) :
    Function.update (spareJoin a s) (Fin.natAdd M j, q) x =
      spareJoin a (Function.update s (j, q) x) := by
  funext ⟨i, q'⟩
  obtain ⟨i', rfl⟩ | ⟨j', rfl⟩ := exists_castAdd_or_natAdd i
  · rw [Function.update_of_ne (castAdd_ne_natAdd_qubit (i', q') j q)]
    simp
  · have e : ((Fin.natAdd M j', q') = (Fin.natAdd M j, q)) ↔ ((j', q') = (j, q)) := by
      simp [Prod.ext_iff]
    rw [Function.update_apply, spareJoin_natAdd, spareJoin_natAdd, Function.update_apply]
    exact if_congr e rfl rfl

/-- A one-qubit gate on a qubit of the first `M` blocks is the gate on the register of the first
`M` blocks, tensored with the identity on the last two. -/
theorem onSite_castAdd (p : Fin M × K) (U : Matrix F2 F2 ℂ) :
    Qubit.onSite (Fin.castAdd 2 p.1, p.2) U = regTensor (Qubit.onSite p U) 1 := by
  rw [← blockGate_onSite, blockGate_castAdd, blockGate_onSite]

/-- A CNOT between two qubits of the first `M` blocks is the CNOT on the register of the first
`M` blocks, tensored with the identity on the last two. -/
theorem cnot_castAdd (c t : Fin M × K) :
    Clifford.cnot (Fin.castAdd 2 c.1, c.2) (Fin.castAdd 2 t.1, t.2) =
      regTensor (Clifford.cnot c t) 1 := by
  ext u w
  conv_lhs => rw [← spareJoin_restrict u, ← spareJoin_restrict w]
  conv_rhs => rw [← spareJoin_restrict u, ← spareJoin_restrict w]
  rw [regTensor_apply_spareJoin]
  simp only [Clifford.cnot, of_apply, spareJoin_castAdd, update_spareJoin_castAdd,
    spareJoin_inj, Matrix.one_apply, ite_and, mul_ite, mul_one, mul_zero]
  split_ifs <;> simp_all

/-- **A lifted step is the step on the first `M` blocks, tensored with the identity.** -/
theorem toMatrix_liftSpare (s : CliffStep M K) :
    CliffordGate.toMatrix s.liftSpare.gate = regTensor (CliffordGate.toMatrix s.gate) 1 := by
  cases s with
  | cnot c t h => exact cnot_castAdd c t
  | had q => exact onSite_castAdd q _
  | phase q => exact onSite_castAdd q _

/-- **A lifted circuit is the circuit on the first `M` blocks, tensored with the identity on the
last two.** -/
theorem cliffWord_map_liftSpare (C : List (CliffStep M K)) :
    cliffWord (C.map CliffStep.liftSpare) = regTensor (cliffWord C) 1 := by
  induction C with
  | nil => exact regTensor_one_one.symm
  | cons s C ih =>
    simp only [List.map_cons, cliffWord, CliffordCircuit.toMatrix] at ih ⊢
    rw [ih, toMatrix_liftSpare, regTensor_mul, Matrix.mul_one]

end Lift

section Frame

variable {B : ℕ} {K : Type} [Fintype K] [DecidableEq K]

omit [Fintype K] [DecidableEq K] in
/-- The read-out of the blocks is additive in the point. -/
theorem readOut_blkOf_add (bas : Fin B → Bool) (p p' : Symp (Fin B × K) F2) :
    readOut bas (FTQCLean.Tower.blockFrame (p + p')) = readOut bas (FTQCLean.Tower.blockFrame p)
      + readOut bas (FTQCLean.Tower.blockFrame p') := by
  funext i
  by_cases h : bas i <;> ext k <;> simp [readOut, LogicalCSS.selPair, FTQCLean.Tower.blockFrame, h]

/-- **A Pauli frame shifts the outcome by its read-out**: the Born law of `P σ P†`,
`P = X^a Z^b`, at `y` is the Born law of `σ` at `y` plus the read-out of the point `(a | b)`. -/
theorem mixedBorn_pmat_conj (σ : Matrix (Fin B × K → F2) (Fin B × K → F2) ℂ)
    (bas : Fin B → Bool) (f : Symp (Fin B × K) F2) (y : Fin B → (K → F2) × (K → F2)) :
    mixedBorn (pmat (Symp.x f) (Symp.z f) * σ * (pmat (Symp.x f) (Symp.z f))ᴴ) bas y =
      mixedBorn σ bas (y + readOut bas (FTQCLean.Tower.blockFrame f)) := by
  rw [← ppPush_readOut, ← ppPush_readOut]
  unfold ppPush
  congr 1
  have hx : Symp.x (bpt (ofF (Symp.x f)) (ofF (Symp.z f))) = toF (ofF (Symp.x f)) := rfl
  have hz : Symp.z (bpt (ofF (Symp.x f)) (ofF (Symp.z f))) = toF (ofF (Symp.z f)) := rfl
  rw [← bpt_ofF f, hx, hz]
  simp only [ppCoef_pmat_conj]
  rw [← sum_add_right (fun x z => if readOut bas (FTQCLean.Tower.blockFrame (bpt x z)) =
    y + readOut bas (FTQCLean.Tower.blockFrame (bpt (ofF (Symp.x f)) (ofF (Symp.z f)))) then
      ppCoef σ x z else 0) (ofF (Symp.x f)) (ofF (Symp.z f))]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => ?_
  simp only [bpt_add, readOut_blkOf_add, add_left_inj]

end Frame

end CliffordWord
