/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.PermutationChannel
import FTQCLean.Machine.Transport.CatArray

/-!
# Norm and substitution laws of a permutation-cat round

The input is a fresh zero auxiliary register beside arbitrary data.
After the factory, a joint unitary contacts data and tips. All tips
are measured in X, all other auxiliary qubits in Z. The resulting
instrument preserves probability if every operation is isometric and
cannot increase it when chosen factors are contractions. This is the
norm step of a coherent threshold proof at elementary gate cuts.
-/

open Finset Matrix Equiv ConstantOverheadCSS PermutationCat AmplitudeMasks
open PermutationCat.Quantum (MassBound)
open scoped ComplexOrder MatrixOrder

namespace AtomArray.Transport.Cat.Amplitude

noncomputable section

section Unitary

variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ} {full : Prop}

theorem gram_zeroOp (m : FlatCircuit I) (h : m.numMeas = 0) :
    (zeroOp m)ᴴ * zeroOp m = 1 := by
  induction m with
  | nil => simp [zeroOp_nil]
  | cons i m ih =>
    cases i with
    | mpp => simp at h
    | gate g =>
      have hg : g.toMatrixᴴ * g.toMatrix = 1 :=
        Matrix.mem_unitaryGroup_iff'.mp g.toMatrix_mem_unitaryGroup
      rw [zeroOp_gate, Matrix.conjTranspose_mul, Matrix.mul_assoc,
        ← Matrix.mul_assoc (zeroOp m)ᴴ, ih h, Matrix.one_mul, hg]

theorem dot_zeroOp (m : FlatCircuit I) (h : m.numMeas = 0) (x : (I → F2) → ℂ) :
    star (zeroOp m *ᵥ x) ⬝ᵥ zeroOp m *ᵥ x = star x ⬝ᵥ x := by
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, gram_zeroOp m h, one_mulVec]

/-- Each error factor can contract even if the underlying gate is unitary. -/
theorem bound_cascade (L : Fin n → FlatCircuit I) (E : Fin n → Quantum.Op I)
    (hg : ∀ j, (L j).numMeas = 0) (hn : ∀ j, (E j)ᴴ * E j ≤ 1)
    (he : full → ∀ j, (E j)ᴴ * E j = 1) (v : (I → F2) → ℂ) :
    MassBound full (star (cascade L E v) ⬝ᵥ cascade L E v) (star v ⬝ᵥ v) := by
  induction n generalizing v with
  | zero => exact MassBound.of_eq rfl
  | succ n ih =>
    rw [cascade_succ]
    refine (ih _ _ (fun j => hg j.succ) (fun j => hn j.succ)
      (fun h j => he h j.succ) _).trans ?_
    exact (MassBound.gram (hn 0) (fun h => he h 0) _).trans
      (MassBound.of_eq (dot_zeroOp _ (hg 0) v))

variable {η : ℝ}

theorem cascade_input (L : Fin n → FlatCircuit I) (E : Fin n → Quantum.Op I)
    {v : Mode → (I → F2) → ℂ} (hv : Split v η) :
    Split (fun m => cascade L E (v m)) η := by
  induction n generalizing v with
  | zero => exact hv
  | succ n ih =>
    simp_rw [cascade_succ]
    apply ih
    rw [Split] at hv ⊢
    rw [hv, mulVec_add, mulVec_smul, mulVec_add, mulVec_smul]

theorem cascade_step (L : Fin n → FlatCircuit I) (E : Mode → Fin n → Quantum.Op I)
    {j : Fin n} (h : Split (fun m => E m j) η)
    (h' : ∀ i, i ≠ j → ∀ m, E m i = E .actual i) (x : (I → F2) → ℂ) :
    Split (fun m => cascade L (E m) x) η := by
  induction n generalizing x with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    simp_rw [cascade_succ]
    cases j using Fin.cases with
    | zero =>
      have he (m) : (fun i : Fin n => E m i.succ) = fun i => E .actual i.succ :=
        funext fun i => h' _ (Fin.succ_ne_zero i) _
      simp_rw [he]
      apply cascade_input
      rw [Split] at h ⊢
      rw [h, add_mulVec, smul_mulVec]
    | succ j =>
      simp_rw [h' 0 (Fin.succ_ne_zero j).symm]
      exact ih _ (fun m i => E m i.succ) h
        (fun i hi => h' i.succ (fun he => hi (Fin.succ_injective _ he))) _

end Unitary

section Factory

variable {U : Type} [Fintype U] [DecidableEq U] {s : ℕ} {full : Prop}
  (p : Fin (s + 1) → Perm U) (τ : Perm (Fin s))

def prepared (E : Faults U s) : (W U s → F2) → ℂ :=
  cascade (pulse p τ) E.step (E.init *ᵥ (zeroOp start *ᵥ vacuum))

theorem bound_prepared (E : Faults U s)
    (hi : E.initᴴ * E.init ≤ 1) (hi' : full → E.initᴴ * E.init = 1)
    (he : ∀ j, (E.step j)ᴴ * E.step j ≤ 1)
    (he' : full → ∀ j, (E.step j)ᴴ * E.step j = 1) :
    MassBound full (star (prepared p τ E) ⬝ᵥ prepared p τ E) 1 := by
  have hg (j) : (pulse p τ j).numMeas = 0 := by
    rw [Cat.Array.pulse_eq, numMeas_controlled]
  refine (bound_cascade _ _ hg he he' _).trans ((MassBound.gram hi hi' _).trans ?_)
  apply MassBound.of_eq
  have h : (start (V := U) (s := s)).numMeas = 0 := by
    rw [start, FlatCircuit.numMeas_append, numMeas_hadamards, numMeas_controlled]
  rw [dot_zeroOp _ h]
  simp [dotProduct, vacuum_apply]

end Factory

section Measure

open Contacts

variable {Q U R : Type} [Fintype Q] [Fintype U] [Fintype R]
  [DecidableEq Q] [DecidableEq U] [DecidableEq R]
  (M : Quantum.Op (Wire Q U R)) (x : (U ⊕ R → F2) → ℂ) (v : (Q → F2) → ℂ)

theorem dot_input :
    let w := input (fun z u => x (Sum.elim u z)) v
    star w ⬝ᵥ w = (star x ⬝ᵥ x) * (star v ⬝ᵥ v) := by
  dsimp only
  unfold dotProduct
  rw [← (sumArrowEquivProdArrow Q (U ⊕ R) F2).symm.sum_comp, Fintype.sum_prod_type,
    Finset.mul_sum]
  refine sum_congr rfl fun d _ => ?_
  rw [Finset.sum_mul]
  refine sum_congr rfl fun y _ => ?_
  have hy : Sum.elim (fun i => y (.inl i)) (fun i => y (.inr i)) = y := by
    funext i
    cases i <;> rfl
  change star (x _ * v d) * (x _ * v d) = star (x y) * x y * (star (v d) * v d)
  erw [hy, star_mul]
  ring

theorem dot_measure (w : (Wire Q U R → F2) → ℂ) :
    mass (fun y : U ⊕ R → F2 =>
      measure (fun i => y (.inl i)) (fun i => y (.inr i)) w) = star w ⬝ᵥ w := by
  rw [← dot_zeroOp _ (numMeas_hadamards (xSites Q U R)) w]
  unfold mass dotProduct
  rw [← (sumArrowEquivProdArrow Q (U ⊕ R) F2).symm.sum_comp, Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl fun d _ => sum_congr rfl fun y _ => ?_
  have hy : (sumArrowEquivProdArrow Q (U ⊕ R) F2).symm (d, y) =
      wires d (fun i => y (.inl i)) (fun i => y (.inr i)) := by
    funext i
    rcases i with q | i | i <;> rfl
  rw [Pi.star_apply, Pi.star_apply, hy, xSites_measure]

theorem contract_apply (χ : (R → F2) → (U → F2) → ℂ) (y : U → F2) (z : R → F2) :
    contract χ y z M *ᵥ v = measure y z (M *ᵥ input χ v) := by
  have h : input χ v = ∑ d, v d • input χ (Pi.single d 1) := by
    funext s
    simp only [input, Pi.single_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_ite,
      mul_one, mul_zero, sum_ite_eq, mem_univ, ite_true]
    rw [mul_comm]
  funext d
  rw [h, mulVec_sum]
  simp only [Matrix.mulVec, dotProduct, contract, Matrix.of_apply,
    ConstantOverheadCSS.measure, Finset.sum_apply, mul_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  refine sum_congr rfl fun e _ => sum_congr rfl fun w _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

theorem bound_contract {full : Prop}
    (hx : MassBound full (star x ⬝ᵥ x) 1)
    (hm : Mᴴ * M ≤ 1) (he : full → Mᴴ * M = 1) :
    MassBound full (mass fun y : U ⊕ R → F2 =>
      contract (fun z d => x (Sum.elim d z)) (fun i => y (.inl i))
        (fun i => y (.inr i)) M *ᵥ v) (star v ⬝ᵥ v) := by
  simp_rw [contract_apply]
  rw [dot_measure]
  refine (MassBound.gram hm he _).trans ?_
  rw [dot_input]
  exact ⟨mul_le_of_le_one_left (dotProduct_star_self_nonneg v) hx.le,
    fun h => by rw [hx.eq h, one_mul]⟩

variable {η : ℝ}

theorem contract_split (χ : (R → F2) → (U → F2) → ℂ) (y : U → F2) (z : R → F2)
    {E : Mode → Quantum.Op (Wire Q U R)} (he : Split E η) :
    Split (fun m => contract χ y z (E m)) η := by
  rw [Split] at he ⊢
  rw [he, contract_add, contract_smul]

theorem prepared_split (y : U → F2) (z : R → F2)
    {E : Mode → (U ⊕ R → F2) → ℂ} (he : Split E η) :
    Split (fun m => contract (fun r d => E m (Sum.elim d r)) y z M) η := by
  have hi (v : (Q → F2) → ℂ) :
      Split (fun m => input (fun r d => E m (Sum.elim d r)) v) η := by
    unfold Split at he ⊢
    funext s
    simp only [input, he, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc]
  rw [Split]
  ext d e
  have h := hi (Pi.single e 1)
  unfold Split at h
  simp only [contract, Matrix.of_apply, h, mulVec_add, mulVec_smul,
    ConstantOverheadCSS.measure, Pi.add_apply,
    Pi.smul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, mul_add, sum_add_distrib,
    Finset.mul_sum]
  congr 1
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

end Measure

section Layers

open scoped Matrix.Norms.L2Operator

variable {I L : Type} [Fintype I] [DecidableEq I] {η : ℝ}

/-- Local unitary perturbations in a specified order. The region may
depend on the location, and different perturbations may overlap. -/
structure Layer (S : L → Finset I) (η : ℝ) where
  order : List L
  once : order.Nodup
  all : ∀ l, l ∈ order
  U : L → Quantum.Op I
  supported : ∀ l, (U l).IsSupportedOn (S l)
  unitary : ∀ l, (U l)ᴴ * U l = 1
  small : ∀ l, ‖U l - 1‖ ≤ η

namespace Layer

variable {S : L → Finset I} (E : Layer S η)

def eval (a : L → Mode) : Quantum.Op I :=
  ordered (fun l => piece (E.U l) η) E.order a

theorem expands : Expands E.eval η :=
  fun l _ ha => ordered_split _ (piece_split (E.small l)) ha E.once (E.all l)

theorem gram (a : L → Mode) : (E.eval a)ᴴ * E.eval a ≤ 1 :=
  ordered_le (fun l => piece (E.U l) η) E.order
    (fun l => piece_le (E.unitary l) (E.small l)) a

theorem full : (E.eval fun _ => .actual)ᴴ * E.eval (fun _ => .actual) = 1 :=
  ordered_full (fun l => piece (E.U l) η) E.order E.unitary

/-- The mixed product is supported on the union of nonideal regions.
This only uses support of the actual errors, including the identity part. -/
theorem support {a : L → Mode} {Z : Finset I} (h : ∀ l, a l ≠ .ideal → S l ⊆ Z) :
    (E.eval a).IsSupportedOn Z := by
  suffices hb : ∀ s, (ordered (fun l => piece (E.U l) η) s a).IsSupportedOn Z from hb _
  intro s
  induction s with
  | nil => exact Matrix.isSupportedOn_one _
  | cons i s ih =>
    suffices hi : (piece (E.U i) η (a i)).IsSupportedOn Z from hi.mul ih
    by_cases he : a i = .ideal
    · rw [he]
      exact Matrix.isSupportedOn_one _
    have hu := (E.supported i).mono (h i he)
    cases a i with
    | actual => exact hu
    | ideal => exact Matrix.isSupportedOn_one _
    | fault => exact (hu.sub (Matrix.isSupportedOn_one _)).smul _

/-- Any ordering of the supported errors works. Here choose a fixed
enumeration for convenience. -/
def of_unitary [Fintype L] (U : L → Quantum.Op I)
    (hs : ∀ l, (U l).IsSupportedOn (S l)) (hu : ∀ l, (U l)ᴴ * U l = 1)
    (hn : ∀ l, ‖U l - 1‖ ≤ η) : Layer S η :=
  ⟨univ.toList, nodup_toList _, fun _ => mem_toList.mpr (mem_univ _), U, hs, hu, hn⟩

def ideal [Fintype L] (S : L → Finset I) (hη : 0 ≤ η) : Layer S η :=
  of_unitary (fun _ => 1) (fun _ => Matrix.isSupportedOn_one _)
    (fun _ => by simp) (fun _ => by simpa using hη)

end Layer

end Layers

end

end AtomArray.Transport.Cat.Amplitude
