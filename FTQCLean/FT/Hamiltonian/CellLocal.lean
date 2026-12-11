/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.CellMat

/-!
# Operators on some register cells, some qubits and the bath

During one time step of the Hamiltonian model of Definition 15.2, the terms of the Hamiltonian
that belong to the faulty locations of the step, with the bath Hamiltonian and the coupling at
their qubits, act only on the cells and the qubits of these locations and on the bath. This file
introduces the closed algebra `cqloc L H C S` of the operators acting only on the cells of `C`,
the qubits of `S` and the bath, and proves that such an operator, on states whose cells of `C`
are clear, is a finite sum of products of location operators with local qubit matrices, times
bath operators: the form of a faulty location in `QCoh.fault_step`.

## Main definitions

* `QHam.ent O p p'`: the entry of an operator between two configurations, a bath operator.
* `QHam.IsCellLocal C S O`, `QHam.cqloc L H C S`: the operators acting only on the cells of `C`,
  the qubits of `S` and the bath, and their algebra.

## Main statements

* `QHam.isClosed_cqloc`: the algebra is closed.
* `QHam.cellMat_mem_cqloc`, `QHam.qloc_le_cqloc`: it contains the operators of matrices on a cell
  of `C` and the qubits of `S`, and the operators on the qubits of `S` and the bath.
* `QHam.commute_cellMat_of_mem_cqloc`: it commutes with the operators on another cell and
  disjoint qubits.
* `QHam.exists_sum_slotOp_of_mem_cqloc`: on states with clear cells, an operator on the cells and
  qubits of several locations and the bath is a sum of products of location operators.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3, proof of Theorem 15.5 (p. 309: the faulty locations of a fault path are replaced
by operators on their qubits and the bath).
-/

open Matrix Finset

namespace QHam

open QCoh CSSTower HTower STower CoherentTower

variable {L Q : Type} [Fintype L] [DecidableEq L] [Fintype Q] [DecidableEq Q]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- **The entry of an operator between two configurations** of register and qubits: the bath
operator `⟨p| O |p'⟩`. -/
noncomputable def ent (O : CoherentTower.Op (Cfg L Q) H) (p p' : Cfg L Q) : H →L[ℂ] H :=
  PiLp.proj (𝕜 := ℂ) 2 (fun _ : Cfg L Q => H) p ∘L O ∘L injP p'

/-- The entries are additive. -/
theorem ent_add (O O' : CoherentTower.Op (Cfg L Q) H) (p p' : Cfg L Q) :
    ent (O + O') p p' = ent O p p' + ent O' p p' := by
  simp only [ent, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]

/-- The entry of an operator applied to a bath vector. -/
theorem ent_apply (O : CoherentTower.Op (Cfg L Q) H) (p p' : Cfg L Q) (h : H) :
    ent O p p' h = O (injP p' h) p := rfl

/-- A state is the sum of its components. -/
theorem eq_sum_injP (Ψ : StateSp (Cfg L Q) H) : Ψ = ∑ p', injP p' (Ψ p') := by
  ext q
  simp [injP_apply]

/-- An operator is the matrix of its entries. -/
theorem apply_eq_sum_ent (O : CoherentTower.Op (Cfg L Q) H) (Ψ : StateSp (Cfg L Q) H)
    (p : Cfg L Q) : O Ψ p = ∑ p', ent O p p' (Ψ p') := by
  conv_lhs => rw [eq_sum_injP Ψ]
  simp [ent_apply]

/-- The entries of a product: the matrix product of the entries. -/
theorem ent_mul (O O' : CoherentTower.Op (Cfg L Q) H) (p p' : Cfg L Q) :
    ent (O * O') p p' = ∑ w, ent O p w ∘L ent O' w p' := by
  ext h
  rw [ent_apply, _root_.sum_apply, mul_apply_eq_comp, apply_eq_sum_ent]
  rfl

/-- The entries of a scalar: the scalar on the diagonal and `0` elsewhere. -/
theorem ent_algebraMap (c : ℂ) (p p' : Cfg L Q) :
    ent (algebraMap ℂ (CoherentTower.Op (Cfg L Q) H) c) p p' =
      if p = p' then c • ContinuousLinearMap.id ℂ H else 0 := by
  ext h
  rw [ent_apply, Algebra.algebraMap_eq_smul_one]
  split_ifs with hp <;> simp [injP_apply, hp]

/-- **An operator acting only on the cells of `C`, the qubits of `S` and the bath**: its entries
vanish between configurations that differ at another cell or another qubit, and between
configurations that agree there they depend only on the values at the cells of `C` and the qubits
of `S`. -/
def IsCellLocal (C : Finset L) (S : Finset Q) (O : CoherentTower.Op (Cfg L Q) H) : Prop :=
  (∀ p p' : Cfg L Q, ((∃ l ∉ C, p.1 l ≠ p'.1 l) ∨ ∃ q ∉ S, p.2 q ≠ p'.2 q) → ent O p p' = 0) ∧
    ∀ p p' r r' : Cfg L Q,
      (∀ l ∈ C, p.1 l = r.1 l ∧ p'.1 l = r'.1 l) → (∀ q ∈ S, p.2 q = r.2 q ∧ p'.2 q = r'.2 q) →
      (∀ l ∉ C, p.1 l = p'.1 l ∧ r.1 l = r'.1 l) → (∀ q ∉ S, p.2 q = p'.2 q ∧ r.2 q = r'.2 q) →
      ent O p p' = ent O r r'

/-- The sum of two such operators is one. -/
theorem IsCellLocal.add {C : Finset L} {S : Finset Q} {O O' : CoherentTower.Op (Cfg L Q) H}
    (hO : IsCellLocal C S O) (hO' : IsCellLocal C S O') : IsCellLocal C S (O + O') := by
  refine ⟨fun p p' h => ?_, fun p p' r r' h1 h2 h3 h4 => ?_⟩
  · rw [ent_add, hO.1 p p' h, hO'.1 p p' h, add_zero]
  · rw [ent_add, ent_add, hO.2 p p' r r' h1 h2 h3 h4, hO'.2 p p' r r' h1 h2 h3 h4]

omit [Fintype Q] [DecidableEq Q] in
/-- Two qubit configurations that agree on `S` with two others, while each pair agrees outside
`S`, are related by the same translation vanishing on `S`. -/
theorem f2_add_eq_of_agree {S : Finset Q} {x x' y y' : Q → F2}
    (h1 : ∀ q ∈ S, x q = y q ∧ x' q = y' q) (h2 : ∀ q ∉ S, x q = x' q ∧ y q = y' q) :
    y' + (x + y) = x' := by
  funext q
  simp only [Pi.add_apply]
  by_cases hq : q ∈ S
  · rw [(h1 q hq).1, ← (h1 q hq).2, CharTwo.add_self_eq_zero, add_zero]
  · rw [← (h2 q hq).2, ← (h2 q hq).1]
    generalize x q = a
    generalize y q = b
    revert a b
    decide

omit [Fintype Q] [DecidableEq Q] in
/-- A local matrix has the same entries at two pairs of configurations that agree on `S` and
each agree outside `S`. -/
theorem _root_.QCoh.IsLocalMat.apply_eq_of_agree {S : Finset Q} {M : Matrix (Q → F2) (Q → F2) ℂ}
    (hM : IsLocalMat S M) {x x' y y' : Q → F2}
    (h1 : ∀ q ∈ S, x q = y q ∧ x' q = y' q) (h2 : ∀ q ∉ S, x q = x' q ∧ y q = y' q) :
    M x x' = M y y' := by
  have h := hM.2 y y' (x + y) fun q hq => by
    simp only [Pi.add_apply, (h1 q hq).1, CharTwo.add_self_eq_zero]
  rw [f2_add_add_cancel, f2_add_eq_of_agree h1 h2] at h
  exact h

/-- An entry of an operator acting only on the cells of `C` and the qubits of `S` vanishes
between configurations that do not agree outside them. -/
theorem IsCellLocal.ent_eq_zero {C : Finset L} {S : Finset Q} {O : CoherentTower.Op (Cfg L Q) H}
    (hO : IsCellLocal C S O) {p p' : Cfg L Q}
    (h : ¬ ((∀ l ∉ C, p.1 l = p'.1 l) ∧ ∀ q ∉ S, p.2 q = p'.2 q)) : ent O p p' = 0 := by
  refine hO.1 p p' ?_
  by_contra h'
  push Not at h'
  exact h h'

/-- The translation of configurations that keeps the cells of `C` and the qubits of `S` and adds
`p + r` elsewhere: it carries a configuration agreeing with `p` outside `C` and `S` to one agreeing
with `r` there. -/
def shiftCfg (C : Finset L) (S : Finset Q) (p r w : Cfg L Q) : Cfg L Q :=
  (fun l => if l ∈ C then w.1 l else xor (w.1 l) (xor (p.1 l) (r.1 l)),
    fun q => if q ∈ S then w.2 q else w.2 q + (p.2 q + r.2 q))

omit [Fintype L] [Fintype Q] in
/-- The translation is an involution. -/
theorem shiftCfg_involutive (C : Finset L) (S : Finset Q) (p r : Cfg L Q) :
    Function.Involutive (shiftCfg C S p r) := by
  intro w
  ext l
  · by_cases hl : l ∈ C <;> simp [shiftCfg, hl]
  · by_cases hq : l ∈ S
    · simp [shiftCfg, hq]
    · simp only [shiftCfg, hq, ite_false]
      rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]

/-- The product of two such operators is one. -/
theorem IsCellLocal.mul {C : Finset L} {S : Finset Q} {O O' : CoherentTower.Op (Cfg L Q) H}
    (hO : IsCellLocal C S O) (hO' : IsCellLocal C S O') : IsCellLocal C S (O * O') := by
  refine ⟨fun p p' h => ?_, fun p p' r r' h1 h2 h3 h4 => ?_⟩
  · rw [ent_mul]
    refine sum_eq_zero fun w _ => ?_
    rcases h with ⟨l, hl, hne⟩ | ⟨q, hq, hne⟩
    · by_cases hw : p.1 l = w.1 l
      · rw [hO'.1 w p' (Or.inl ⟨l, hl, fun h => hne (hw.trans h)⟩),
          ContinuousLinearMap.comp_zero]
      · rw [hO.1 p w (Or.inl ⟨l, hl, hw⟩), ContinuousLinearMap.zero_comp]
    · by_cases hw : p.2 q = w.2 q
      · rw [hO'.1 w p' (Or.inr ⟨q, hq, fun h => hne (hw.trans h)⟩),
          ContinuousLinearMap.comp_zero]
      · rw [hO.1 p w (Or.inr ⟨q, hq, hw⟩), ContinuousLinearMap.zero_comp]
  · rw [ent_mul, ent_mul]
    refine Fintype.sum_equiv (shiftCfg_involutive C S p r).toPerm _ _ fun w => ?_
    simp only [Function.Involutive.coe_toPerm]
    by_cases hw : (∀ l ∉ C, p.1 l = w.1 l) ∧ ∀ q ∉ S, p.2 q = w.2 q
    · have hs1 : ∀ l ∉ C, (shiftCfg C S p r w).1 l = r.1 l := fun l hl => by
        simp only [shiftCfg, hl, ite_false, ← hw.1 l hl]
        cases p.1 l <;> cases r.1 l <;> rfl
      have hs2 : ∀ q ∉ S, (shiftCfg C S p r w).2 q = r.2 q := fun q hq => by
        simp only [shiftCfg, hq, ite_false, ← hw.2 q hq]
        rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
      rw [hO.2 p w r (shiftCfg C S p r w) (fun l hl => ⟨(h1 l hl).1, by simp [shiftCfg, hl]⟩)
          (fun q hq => ⟨(h2 q hq).1, by simp [shiftCfg, hq]⟩)
          (fun l hl => ⟨hw.1 l hl, (hs1 l hl).symm⟩) (fun q hq => ⟨hw.2 q hq, (hs2 q hq).symm⟩),
        hO'.2 w p' (shiftCfg C S p r w) r' (fun l hl => ⟨by simp [shiftCfg, hl], (h1 l hl).2⟩)
          (fun q hq => ⟨by simp [shiftCfg, hq], (h2 q hq).2⟩)
          (fun l hl => ⟨(hw.1 l hl).symm.trans (h3 l hl).1, (hs1 l hl).trans (h3 l hl).2⟩)
          (fun q hq => ⟨(hw.2 q hq).symm.trans (h4 q hq).1, (hs2 q hq).trans (h4 q hq).2⟩)]
    · rw [hO.ent_eq_zero hw, ContinuousLinearMap.zero_comp, hO.ent_eq_zero (p := r),
        ContinuousLinearMap.zero_comp]
      refine fun h => hw ⟨fun l hl => ?_, fun q hq => ?_⟩
      · have h' := h.1 l hl
        simp only [shiftCfg, hl, ite_false] at h'
        revert h'
        cases p.1 l <;> cases r.1 l <;> cases w.1 l <;> decide
      · have h' := h.2 q hq
        simp only [shiftCfg, hq, ite_false] at h'
        revert h'
        generalize p.2 q = a
        generalize r.2 q = b
        generalize w.2 q = c
        revert a b c
        decide


omit [Fintype L] [DecidableEq L] [Fintype Q] [DecidableEq Q] in
/-- Two pairs of functions that agree with each other on `C`, while each pair agrees outside `C`,
are both equal pairs or both unequal pairs. -/
theorem eq_iff_eq_of_agree {α β : Type*} {C : Finset α} {a a' c c' : α → β}
    (h1 : ∀ x ∈ C, a x = c x ∧ a' x = c' x) (h2 : ∀ x ∉ C, a x = a' x ∧ c x = c' x) :
    a = a' ↔ c = c' := by
  simp only [funext_iff]
  refine forall_congr' fun x => ?_
  by_cases hx : x ∈ C
  · rw [(h1 x hx).1, (h1 x hx).2]
  · exact iff_of_true (h2 x hx).1 (h2 x hx).2

/-- The scalars are such operators. -/
theorem isCellLocal_algebraMap (C : Finset L) (S : Finset Q) (c : ℂ) :
    IsCellLocal C S (algebraMap ℂ (CoherentTower.Op (Cfg L Q) H) c) := by
  refine ⟨fun p p' h => ?_, fun p p' r r' h1 h2 h3 h4 => ?_⟩
  · rw [ent_algebraMap, ite_eq_right]
    rintro rfl
    rcases h with ⟨l, -, h⟩ | ⟨q, -, h⟩ <;> exact h rfl
  · have key : p = p' ↔ r = r' := by
      rw [Prod.ext_iff, Prod.ext_iff, eq_iff_eq_of_agree h1 h3, eq_iff_eq_of_agree h2 h4]
    simp only [ent_algebraMap, key]

variable (L H) in
/-- **The algebra of the operators acting only on the cells of `C`, the qubits of `S` and the
bath** (the identity on the other cells and the other qubits). -/
noncomputable def cqloc (C : Finset L) (S : Finset Q) :
    Subalgebra ℂ (CoherentTower.Op (Cfg L Q) H) where
  carrier := {O | IsCellLocal C S O}
  mul_mem' := IsCellLocal.mul
  add_mem' := IsCellLocal.add
  algebraMap_mem' := isCellLocal_algebraMap C S

/-- Membership in `cqloc` is the entrywise condition. -/
theorem mem_cqloc {C : Finset L} {S : Finset Q} {O : CoherentTower.Op (Cfg L Q) H} :
    O ∈ cqloc L H C S ↔ IsCellLocal C S O :=
  Iff.rfl

/-- The algebra grows with the cells and the qubits. -/
theorem cqloc_mono {C C' : Finset L} {S S' : Finset Q} (hC : C ⊆ C') (hS : S ⊆ S') :
    cqloc L H C S ≤ cqloc L H C' S' := by
  intro O hO
  refine ⟨fun p p' h => hO.1 p p' ?_, fun p p' r r' h1 h2 h3 h4 => ?_⟩
  · rcases h with ⟨l, hl, h⟩ | ⟨q, hq, h⟩
    · exact Or.inl ⟨l, fun h' => hl (hC h'), h⟩
    · exact Or.inr ⟨q, fun h' => hq (hS h'), h⟩
  by_cases hpp : (∀ l ∉ C, p.1 l = p'.1 l) ∧ ∀ q ∉ S, p.2 q = p'.2 q
  · refine hO.2 p p' r r' (fun l hl => h1 l (hC hl)) (fun q hq => h2 q (hS hq))
      (fun l hl => ⟨hpp.1 l hl, ?_⟩) (fun q hq => ⟨hpp.2 q hq, ?_⟩)
    · by_cases hl' : l ∈ C'
      · rw [← (h1 l hl').1, ← (h1 l hl').2]
        exact hpp.1 l hl
      · exact (h3 l hl').2
    · by_cases hq' : q ∈ S'
      · rw [← (h2 q hq').1, ← (h2 q hq').2]
        exact hpp.2 q hq
      · exact (h4 q hq').2
  · rw [hO.ent_eq_zero hpp, hO.ent_eq_zero]
    refine fun h => hpp ⟨fun l hl => ?_, fun q hq => ?_⟩
    · by_cases hl' : l ∈ C'
      · rw [(h1 l hl').1, (h1 l hl').2]
        exact h.1 l hl
      · exact (h3 l hl').1
    · by_cases hq' : q ∈ S'
      · rw [(h2 q hq').1, (h2 q hq').2]
        exact h.2 q hq
      · exact (h4 q hq').1

/-- An entry depends continuously on the operator. -/
theorem continuous_ent (p p' : Cfg L Q) :
    Continuous fun O : CoherentTower.Op (Cfg L Q) H => ent O p p' :=
  continuous_const.clm_comp (continuous_id.clm_comp continuous_const)

/-- **The algebra is closed.** -/
theorem isClosed_cqloc (C : Finset L) (S : Finset Q) :
    IsClosed (cqloc L H C S : Set (CoherentTower.Op (Cfg L Q) H)) := by
  change IsClosed {O | IsCellLocal C S O}
  simp only [IsCellLocal, Set.ofPred_and, Set.ofPred_forall]
  refine (isClosed_iInter fun p => isClosed_iInter fun p' => isClosed_iInter fun _ =>
    isClosed_eq (continuous_ent p p') continuous_const).inter
    (isClosed_iInter fun p => isClosed_iInter fun p' => isClosed_iInter fun r =>
      isClosed_iInter fun r' => isClosed_iInter fun _ => isClosed_iInter fun _ =>
        isClosed_iInter fun _ => isClosed_iInter fun _ =>
          isClosed_eq (continuous_ent p p') (continuous_ent r r'))

/-- The entries of the operator of a matrix on the cell `l` and the qubits: the entry of the
matrix between registers that agree outside `l`, and `0` otherwise. -/
theorem ent_cellMat (l : L) (k : Matrix (Bool × (Q → F2)) (Bool × (Q → F2)) ℂ) (p p' : Cfg L Q) :
    ent (cellMat (H := H) l k) p p' =
      (if Function.update p.1 l (p'.1 l) = p'.1 then k (p.1 l, p.2) (p'.1 l, p'.2) else 0) •
        ContinuousLinearMap.id ℂ H := by
  ext h
  rw [ent_apply, cellMat_apply, sum_eq_single (p'.1 l, p'.2)]
  · by_cases hu : Function.update p.1 l (p'.1 l) = p'.1 <;> simp [injP_apply, hu, Prod.ext_iff]
  · intro c _ hc
    rw [injP_apply, ite_eq_right, smul_zero]
    intro he
    refine hc (Prod.ext_iff.mpr ⟨?_, by rw [← he]⟩)
    rw [← he]
    simp
  · simp

/-- **The operator of a matrix on a cell of `C` whose blocks are local on `S`** lies in the
algebra. -/
theorem cellMat_mem_cqloc {l : L} {C : Finset L} {S : Finset Q} (hl : l ∈ C)
    {k : Matrix (Bool × (Q → F2)) (Bool × (Q → F2)) ℂ}
    (hk : ∀ b b', IsLocalMat S (cellBlock k b b')) :
    cellMat l k ∈ cqloc L H C S := by
  refine ⟨fun p p' h => ?_, fun p p' r r' h1 h2 h3 h4 => ?_⟩
  · rw [ent_cellMat]
    rcases h with ⟨l', hl', h⟩ | ⟨q, hq, h⟩
    · rw [ite_eq_right, zero_smul]
      intro he
      have hll : l' ≠ l := fun e => hl' (e ▸ hl)
      exact h (by simpa [Function.update_of_ne hll] using congrFun he l')
    · have hz : k (p.1 l, p.2) (p'.1 l, p'.2) = 0 :=
        (hk (p.1 l) (p'.1 l)).1 p.2 p'.2 ⟨q, hq, h⟩
      rw [hz, ite_self, zero_smul]
  · have key : Function.update p.1 l (p'.1 l) = p'.1 ↔
        Function.update r.1 l (r'.1 l) = r'.1 := by
      refine eq_iff_eq_of_agree (C := C) (fun x hx => ?_) (fun x hx => ?_)
      · by_cases hxl : x = l
        · subst hxl
          simp [(h1 x hx).2]
        · simp [Function.update_of_ne hxl, h1 x hx]
      · have hxl : x ≠ l := fun e => hx (e ▸ hl)
        simp [Function.update_of_ne hxl, h3 x hx]
    have hv : k (p.1 l, p.2) (p'.1 l, p'.2) = k (r.1 l, r.2) (r'.1 l, r'.2) := by
      rw [(h1 l hl).1, (h1 l hl).2]
      exact (hk (r.1 l) (r'.1 l)).apply_eq_of_agree h2 h4
    simp only [ent_cellMat, key, hv]

omit [Fintype Q] [DecidableEq Q] in
/-- A local operator-valued matrix has the same entries at two pairs of configurations that agree
on `S` and each agree outside `S`. -/
theorem _root_.QCoh.IsLocalW.apply_eq_of_agree {S : Finset Q}
    {W : Matrix (Q → F2) (Q → F2) (H →L[ℂ] H)} (hW : IsLocalW S W) {x x' y y' : Q → F2}
    (h1 : ∀ q ∈ S, x q = y q ∧ x' q = y' q) (h2 : ∀ q ∉ S, x q = x' q ∧ y q = y' q) :
    W x x' = W y y' := by
  have h := hW.2 y y' (x + y) fun q hq => by
    simp only [Pi.add_apply, (h1 q hq).1, CharTwo.add_self_eq_zero]
  rw [f2_add_add_cancel, f2_add_eq_of_agree h1 h2] at h
  exact h

/-- The entries of an operator-valued matrix acting on qubits and bath: its entry between the
qubit configurations when the registers agree, and `0` otherwise. -/
theorem ent_qbW (W : Matrix (Q → F2) (Q → F2) (H →L[ℂ] H)) (p p' : Cfg L Q) :
    ent (qbW L W) p p' = if p.1 = p'.1 then W p.2 p'.2 else 0 := by
  ext h
  rw [ent_apply, qbW_apply]
  by_cases hp : p.1 = p'.1 <;> simp [injP_apply, hp, Prod.ext_iff, apply_ite]

/-- **The operators on the qubits of `S` and the bath** lie in the algebra, for every set of
cells. -/
theorem qloc_le_cqloc (C : Finset L) (S : Finset Q) : qloc L H S ≤ cqloc L H C S := by
  intro O hO
  obtain ⟨W, hW, rfl⟩ := mem_qloc.mp hO
  refine ⟨fun p p' h => ?_, fun p p' r r' h1 h2 h3 h4 => ?_⟩
  · rw [ent_qbW]
    rcases h with ⟨l, -, h⟩ | ⟨q, hq, h⟩
    · rw [ite_eq_right fun e => h (congrFun e l)]
    · rw [hW.1 p.2 p'.2 ⟨q, hq, h⟩, ite_self]
  · simp only [ent_qbW, eq_iff_eq_of_agree h1 h3, hW.apply_eq_of_agree h2 h4]

/-- Two operators with the same entries are equal. -/
theorem ent_ext {O O' : CoherentTower.Op (Cfg L Q) H} (h : ∀ p p', ent O p p' = ent O' p p') :
    O = O' := by
  ext Ψ p
  rw [apply_eq_sum_ent, apply_eq_sum_ent]
  simp only [h]

/-- **Operators on different cells and disjoint qubits commute**: the operator of a matrix on a
cell outside `C` with blocks local on `S` commutes with every operator on the cells of `C`, the
qubits of a set disjoint from `S`, and the bath. -/
theorem commute_cellMat_of_mem_cqloc {l : L} {C : Finset L} {S S' : Finset Q} (hl : l ∉ C)
    (hS : Disjoint S S') {k : Matrix (Bool × (Q → F2)) (Bool × (Q → F2)) ℂ}
    (hk : ∀ b b', IsLocalMat S (cellBlock k b b')) {O : CoherentTower.Op (Cfg L Q) H}
    (hO : O ∈ cqloc L H C S') : Commute (cellMat l k) O := by
  have hO' : IsCellLocal C S' O := hO
  have hlC : ∀ x ∈ C, x ≠ l := fun x hx e => hl (e ▸ hx)
  have hSS : ∀ q ∈ S, q ∉ S' := fun q hq => disjoint_left.mp hS hq
  refine ent_ext fun p p' => ?_
  set w₁ : Cfg L Q :=
    (Function.update p.1 l (p'.1 l), fun q => if q ∈ S then p'.2 q else p.2 q) with hw₁
  set w₂ : Cfg L Q :=
    (Function.update p'.1 l (p.1 l), fun q => if q ∈ S then p.2 q else p'.2 q) with hw₂
  have hL : ∑ w, ent (cellMat l k) p w ∘L ent O w p' = ent (cellMat l k) p w₁ ∘L ent O w₁ p' := by
    refine Fintype.sum_eq_single w₁ fun w hw => ?_
    rw [ent_cellMat, ContinuousLinearMap.smul_comp, ContinuousLinearMap.id_comp]
    split_ifs with hu
    · by_cases hwl : w.1 l = p'.1 l
      · have h2 : w.2 ≠ w₁.2 := fun e => hw (Prod.ext (by rw [← hu, hwl]) e)
        obtain ⟨q, hq⟩ := Function.ne_iff.mp h2
        by_cases hqS : q ∈ S
        · simp only [hw₁, hqS, ite_true] at hq
          rw [hO'.1 w p' (Or.inr ⟨q, hSS q hqS, hq⟩), smul_zero]
        · simp only [hw₁, hqS, ite_false] at hq
          have hz : k (p.1 l, p.2) (w.1 l, w.2) = 0 :=
            (hk (p.1 l) (w.1 l)).1 p.2 w.2 ⟨q, hqS, fun e => hq e.symm⟩
          rw [hz, zero_smul]
      · rw [hO'.1 w p' (Or.inl ⟨l, hl, hwl⟩), smul_zero]
    · rw [zero_smul]
  have hR : ∑ w, ent O p w ∘L ent (cellMat l k) w p' = ent O p w₂ ∘L ent (cellMat l k) w₂ p' := by
    refine Fintype.sum_eq_single w₂ fun w hw => ?_
    rw [ent_cellMat, ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id]
    split_ifs with hu
    · by_cases hwl : w.1 l = p.1 l
      · have h1 : w.1 = w₂.1 := by
          rw [hw₂, ← hu, Function.update_idem, ← hwl, Function.update_eq_self]
        have h2 : w.2 ≠ w₂.2 := fun e => hw (Prod.ext h1 e)
        obtain ⟨q, hq⟩ := Function.ne_iff.mp h2
        by_cases hqS : q ∈ S
        · simp only [hw₂, hqS, ite_true] at hq
          rw [hO'.1 p w (Or.inr ⟨q, hSS q hqS, fun e => hq e.symm⟩), smul_zero]
        · simp only [hw₂, hqS, ite_false] at hq
          have hz : k (w.1 l, w.2) (p'.1 l, p'.2) = 0 :=
            (hk (w.1 l) (p'.1 l)).1 w.2 p'.2 ⟨q, hqS, hq⟩
          rw [hz, zero_smul]
      · rw [hO'.1 p w (Or.inl ⟨l, hl, fun e => hwl e.symm⟩), smul_zero]
    · rw [zero_smul]
  change ent (cellMat l k * O) p p' = ent (O * cellMat l k) p p'
  rw [ent_mul, ent_mul, hL, hR, ent_cellMat, ent_cellMat, ContinuousLinearMap.smul_comp,
    ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id]
  have hv : k (p.1 l, p.2) (w₁.1 l, w₁.2) = k (w₂.1 l, w₂.2) (p'.1 l, p'.2) := by
    have a : w₁.1 l = p'.1 l := by simp [hw₁]
    have b : w₂.1 l = p.1 l := by simp [hw₂]
    rw [a, b]
    exact (hk (p.1 l) (p'.1 l)).apply_eq_of_agree (x := p.2) (x' := w₁.2) (y := w₂.2)
      (y' := p'.2) (fun q hq => by simp [hw₁, hw₂, hq]) (fun q hq => by simp [hw₁, hw₂, hq])
  have hu₁ : Function.update p.1 l (w₁.1 l) = w₁.1 := by simp [hw₁]
  have hu₂ : Function.update w₂.1 l (p'.1 l) = p'.1 := by simp [hw₂]
  rw [ite_eq_left hu₁, ite_eq_left hu₂, hv]
  congr 1
  by_cases hA : (∀ x ∉ C, x ≠ l → p.1 x = p'.1 x) ∧ ∀ q ∉ S', q ∉ S → p.2 q = p'.2 q
  · refine hO'.2 w₁ p' p w₂
      (fun x hx => by simp [hw₁, hw₂, Function.update_of_ne (hlC x hx)])
      (fun q hq => by simp [hw₁, hw₂, show q ∉ S from fun h => hSS q h hq])
      (fun x hx => ?_) (fun q hq => ?_)
    · by_cases hxl : x = l
      · subst hxl
        simp [hw₁, hw₂]
      · simp [hw₁, hw₂, Function.update_of_ne hxl, hA.1 x hx hxl]
    · by_cases hqS : q ∈ S
      · simp [hw₁, hw₂, hqS]
      · simp [hw₁, hw₂, hqS, hA.2 q hq hqS]
  · have h₁ : ent O w₁ p' = 0 := hO'.ent_eq_zero fun h =>
      hA ⟨fun x hx hxl => by simpa [hw₁, Function.update_of_ne hxl] using h.1 x hx,
        fun q hq hqS => by simpa [hw₁, hqS] using h.2 q hq⟩
    have h₂ : ent O p w₂ = 0 := hO'.ent_eq_zero fun h =>
      hA ⟨fun x hx hxl => by simpa [hw₂, Function.update_of_ne hxl] using h.1 x hx,
        fun q hq hqS => by simpa [hw₂, hqS] using h.2 q hq⟩
    rw [h₁, h₂]

omit [Fintype Q] in
/-- Two configurations have the same restriction to `T` iff they agree on `T`. -/
theorem restr_eq_restr_iff {T : Finset Q} {x u : Q → F2} :
    restr T x = restr T u ↔ ∀ q ∈ T, x q = u q := by
  simp only [restr, funext_iff]
  refine forall_congr' fun q => ?_
  by_cases hq : q ∈ T <;> simp [hq]

/-- The entries of the matrix unit of the restrictions of `u` and `v` to `T`. -/
theorem unitM_restr_apply (T : Finset Q) (u v x y : Q → F2) :
    unitM T (restr T u) (restr T v) x y =
      if (∀ q ∈ T, x q = u q ∧ y q = v q) ∧ ∀ q ∉ T, x q = y q then 1 else 0 := by
  simp only [unitM, restr_eq_restr_iff, forall_and, and_assoc]

/-- **A product of matrix units on disjoint sets of qubits** is the matrix unit on their union,
with the cell factors of the locations. -/
theorem prod_ite_unitM_apply (xs : List (L × Finset Q))
    (hdisj : xs.Pairwise fun x y => Disjoint x.2 y.2) (b c : L → Bool) (u v x y : Q → F2) :
    (xs.map fun e => if b e.1 = c e.1 then unitM e.2 (restr e.2 u) (restr e.2 v) else 0).prod
        x y =
      if (∀ e ∈ xs, b e.1 = c e.1) ∧ (∀ q ∈ xs.toFinset.biUnion Prod.snd, x q = u q ∧ y q = v q) ∧
        ∀ q ∉ xs.toFinset.biUnion Prod.snd, x q = y q then 1 else 0 := by
  induction xs generalizing x with
  | nil =>
    by_cases h : x = y
    · subst h
      simp
    · rw [List.map_nil, List.prod_nil, one_apply_ne h, ite_eq_right]
      exact fun h' => h (funext fun q => h'.2.2 q (by simp))
  | cons e xs ih =>
    rw [List.pairwise_cons] at hdisj
    rw [List.map_cons, List.prod_cons, Matrix.mul_apply]
    by_cases hb : b e.1 = c e.1
    · have hU : ∀ q, q ∈ (e :: xs).toFinset.biUnion Prod.snd ↔
          q ∈ e.2 ∨ q ∈ xs.toFinset.biUnion Prod.snd := by
        intro q
        simp
      have hdj : ∀ q ∈ xs.toFinset.biUnion Prod.snd, q ∉ e.2 := by
        intro q hq hqe
        obtain ⟨a, ha, hqa⟩ := mem_biUnion.mp hq
        exact disjoint_left.mp (hdisj.1 a (List.mem_toFinset.mp ha)) hqe hqa
      set w₀ : Q → F2 := fun q => if q ∈ e.2 then v q else x q with hw₀
      rw [sum_eq_single w₀]
      · simp only [hb, ite_true, unitM_restr_apply, ih hdisj.2, ite_zero_mul_ite_zero, mul_one]
        congr 1
        refine propext ⟨fun ⟨⟨hA, hA'⟩, hB, hC, hD⟩ => ⟨?_, fun q hq => ?_, fun q hq => ?_⟩,
          fun ⟨hB, hP, hR⟩ => ⟨⟨fun q hq => ⟨(hP q ((hU q).2 (Or.inl hq))).1, by simp [hw₀, hq]⟩,
            fun q hq => by simp [hw₀, hq]⟩, fun e' he' => hB e' (List.mem_cons_of_mem _ he'),
            fun q hq => ?_, fun q hq => ?_⟩⟩
        · intro e' he'
          rcases List.mem_cons.mp he' with rfl | he'
          · exact hb
          · exact hB e' he'
        · rcases (hU q).1 hq with hq | hq
          · have hy := hD q fun h => hdj q h hq
            simp only [hw₀, hq, ite_true] at hy
            exact ⟨(hA q hq).1, hy.symm⟩
          · have hx := (hC q hq).1
            simp only [hw₀, hdj q hq, ite_false] at hx
            exact ⟨hx, (hC q hq).2⟩
        · have hq1 : q ∉ e.2 := fun h => hq ((hU q).2 (Or.inl h))
          have hq2 : q ∉ xs.toFinset.biUnion Prod.snd := fun h => hq ((hU q).2 (Or.inr h))
          have hy := hD q hq2
          simp only [hw₀, hq1, ite_false] at hy
          exact hy
        · have hP' := hP q ((hU q).2 (Or.inr hq))
          simp only [hw₀, hdj q hq, ite_false]
          exact hP'
        · by_cases hqe : q ∈ e.2
          · simp only [hw₀, hqe, ite_true]
            exact (hP q ((hU q).2 (Or.inl hqe))).2.symm
          · simp only [hw₀, hqe, ite_false]
            exact hR q fun h => ((hU q).1 h).elim hqe hq
      · intro w _ hw
        simp only [hb, ite_true]
        rw [unitM_restr_apply, ite_eq_right, zero_mul]
        intro h
        refine hw (funext fun q => ?_)
        by_cases hq : q ∈ e.2
        · simp [hw₀, hq, (h.1 q hq).2]
        · simp [hw₀, hq, (h.2 q hq).symm]
      · simp
    · simp only [hb, ite_false, Matrix.zero_apply, zero_mul, sum_const_zero]
      rw [ite_eq_right]
      exact fun h => hb (h.1 e List.mem_cons_self)

/-- **A product of location operators with the identity on the bath** reads the state with the
cells of the locations cleared, with the product of the matrices of the locations as
coefficients. -/
theorem prod_slotOp_apply (xs : List (L × Finset Q)) (hnd : (xs.map Prod.fst).Nodup)
    (M : L → Bool → Matrix (Q → F2) (Q → F2) ℂ) (Ψ : StateSp (Cfg L Q) H) (p : Cfg L Q) :
    (xs.map fun x => slotOp x.1 (M x.1) fun _ => ContinuousLinearMap.id ℂ H).prod Ψ p =
      ∑ z, (xs.map fun x => M x.1 (p.1 x.1)).prod p.2 z •
        Ψ (fun l => if l ∈ xs.map Prod.fst then false else p.1 l, z) := by
  induction xs generalizing p with
  | nil =>
    rw [sum_eq_single p.2]
    · simp
    · intro z _ hz
      simp only [List.map_nil, List.prod_nil]
      rw [one_apply_ne (Ne.symm hz), zero_smul]
    · simp
  | cons e xs ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rw [List.map_cons, List.prod_cons, mul_apply_eq_comp, slotOp_apply]
    simp only [ih hnd.2, ContinuousLinearMap.id_apply]
    have hM : (xs.map fun x => M x.1 (Function.update p.1 e.1 false x.1)) =
        xs.map fun x => M x.1 (p.1 x.1) := by
      refine List.map_congr_left fun x hx => ?_
      have hxe : x.1 ≠ e.1 := fun h => hnd.1 (h ▸ List.mem_map_of_mem hx)
      rw [Function.update_of_ne hxe]
    have hc : (fun l => if l ∈ xs.map Prod.fst then false else Function.update p.1 e.1 false l) =
        fun l => if l ∈ (e :: xs).map Prod.fst then false else p.1 l := by
      funext l
      by_cases hl : l ∈ xs.map Prod.fst
      · simp [hl]
      · by_cases hle : l = e.1
        · subst hle
          simp
        · simp [hl, hle]
    simp only [hM, hc, smul_sum, smul_smul]
    rw [sum_comm]
    simp only [List.map_cons, List.prod_cons, Matrix.mul_apply, sum_smul]

/-- A qubit-bath product with the identity on the qubits acts by its bath operator on every
component. -/
theorem qbOp_one_apply (E : H →L[ℂ] H) (Φ : StateSp (Cfg L Q) H) (p : Cfg L Q) :
    qbOp L 1 E Φ p = E (Φ p) := by
  rw [qbOp_apply, sum_eq_single p.2]
  · simp
  · intro y _ hy
    rw [one_apply_ne (Ne.symm hy), zero_smul]
  · simp

/-- **An operator on the cells and qubits of several locations and the bath is, on states with
clear cells, a sum of products of location operators.** For locations with distinct cells and
disjoint sets of qubits, every operator on these cells, these qubits and the bath agrees on the
states whose cells are clear with a finite sum of products of location operators with local
matrices, followed by bath operators. -/
theorem exists_sum_slotOp_of_mem_cqloc (xs : List (L × Finset Q))
    (hnd : (xs.map Prod.fst).Nodup) (hdisj : xs.Pairwise fun x y => Disjoint x.2 y.2)
    {O : CoherentTower.Op (Cfg L Q) H}
    (hO : O ∈ cqloc L H (xs.map Prod.fst).toFinset (xs.toFinset.biUnion Prod.snd)) :
    ∃ (ι : Type) (_ : Fintype ι) (E : ι → H →L[ℂ] H)
      (M : ι → L → Bool → Matrix (Q → F2) (Q → F2) ℂ),
      (∀ i, ∀ x ∈ xs, ∀ b, IsLocalMat x.2 (M i x.1 b)) ∧
      ∀ Ψ : StateSp (Cfg L Q) H, (∀ p : Cfg L Q, (∃ x ∈ xs, p.1 x.1 = true) → Ψ p = 0) →
        O Ψ = ∑ i, qbOp L 1 (E i)
          ((xs.map fun x => slotOp x.1 (M i x.1) fun _ => ContinuousLinearMap.id ℂ H).prod Ψ) := by
  set C := (xs.map Prod.fst).toFinset with hC
  set U := xs.toFinset.biUnion Prod.snd with hU
  have hO' : IsCellLocal C U O := hO
  have hmemC : ∀ l, l ∈ C ↔ l ∈ xs.map Prod.fst := fun l => List.mem_toFinset
  let T : L → Finset Q := fun l => (xs.toFinset.filter fun e => e.1 = l).biUnion Prod.snd
  have hT : ∀ x ∈ xs, T x.1 = x.2 := by
    intro x hx
    have h : (xs.toFinset.filter fun e => e.1 = x.1) = {x} := by
      ext e
      simp only [mem_filter, List.mem_toFinset, mem_singleton]
      refine ⟨fun ⟨he, h1⟩ => List.inj_on_of_nodup_map hnd he hx h1, fun h => ?_⟩
      subst h
      exact ⟨hx, rfl⟩
    simp only [T, h, singleton_biUnion]
  let s : Finset ((L → Bool) × (Q → F2) × (Q → F2)) :=
    (univ.filter fun c : L → Bool => ∀ l ∉ C, c l = false) ×ˢ (supF U ×ˢ supF U)
  let E : s → H →L[ℂ] H := fun i => ent O (i.val.1, i.val.2.1) (fun _ => false, i.val.2.2)
  let M : s → L → Bool → Matrix (Q → F2) (Q → F2) ℂ := fun i l b =>
    if b = i.val.1 l then unitM (T l) (restr (T l) i.val.2.1) (restr (T l) i.val.2.2) else 0
  refine ⟨s, inferInstance, E, M, fun i x hx b => ?_, fun Ψ hΨ => ?_⟩
  · simp only [M, hT x hx]
    split_ifs
    · exact isLocalMat_unitM _ _ _
    · exact isLocalMat_zero _
  ext p
  set clr : L → Bool := fun l => if l ∈ xs.map Prod.fst then false else p.1 l with hclr
  have hcoef : ∀ (i : s) z, (xs.map fun x => M i x.1 (p.1 x.1)).prod p.2 z =
      if (∀ e ∈ xs, p.1 e.1 = i.val.1 e.1) ∧ (∀ q ∈ U, p.2 q = i.val.2.1 q ∧ z q = i.val.2.2 q) ∧
        ∀ q ∉ U, p.2 q = z q then 1 else 0 := by
    intro i z
    have h : (xs.map fun x => M i x.1 (p.1 x.1)) = xs.map fun e =>
        if p.1 e.1 = i.val.1 e.1 then unitM e.2 (restr e.2 i.val.2.1) (restr e.2 i.val.2.2)
        else 0 :=
      List.map_congr_left fun x hx => by simp only [M, hT x hx]
    rw [h, prod_ite_unitM_apply xs hdisj]
  have key : ∀ z, ∑ i : s, ((xs.map fun x => M i x.1 (p.1 x.1)).prod p.2 z) • E i =
      ent O p (clr, z) := by
    intro z
    by_cases hz : ∀ q ∉ U, p.2 q = z q
    · set c₀ : L → Bool := fun l => if l ∈ C then p.1 l else false with hc₀
      have hi0 : (c₀, restr U p.2, restr U z) ∈ s := by
        simp only [s, mem_product, mem_filter, mem_univ, true_and, restr_mem_supF, and_true]
        intro l hl
        simp [hc₀, hl]
      have hcells : ∀ e ∈ xs, p.1 e.1 = c₀ e.1 := fun e he => by
        simp [hc₀, (hmemC e.1).2 (List.mem_map_of_mem he)]
      rw [Fintype.sum_eq_single ⟨_, hi0⟩]
      · rw [hcoef, ite_eq_left ⟨hcells, fun q hq => by simp [restr, hq], hz⟩, one_smul]
        refine (hO'.2 p (clr, z) _ _ (fun l hl => ⟨by simp [hc₀, hl], ?_⟩)
          (fun q hq => by simp [restr, hq]) (fun l hl => ⟨?_, by simp [hc₀, hl]⟩)
          (fun q hq => ⟨hz q hq, by simp [restr, hq]⟩)).symm
        · exact ite_eq_left ((hmemC l).1 hl)
        · exact (ite_eq_right fun h => hl ((hmemC l).2 h)).symm
      · intro i hi
        rw [hcoef, ite_eq_right, zero_smul]
        intro h
        refine hi (Subtype.ext ?_)
        have hmem := i.property
        simp only [s, mem_product, mem_filter, mem_univ, true_and] at hmem
        refine Prod.ext (funext fun l => ?_) (Prod.ext (funext fun q => ?_) (funext fun q => ?_))
        · by_cases hl : l ∈ C
          · obtain ⟨e, he, rfl⟩ := List.mem_map.mp ((hmemC l).1 hl)
            exact ((h.1 e he).symm.trans (hcells e he))
          · simp [hc₀, hl, hmem.1 l hl]
        · by_cases hq : q ∈ U
          · simp [restr, hq, (h.2.1 q hq).1]
          · simp [restr, hq, mem_supF.mp hmem.2.1 q hq]
        · by_cases hq : q ∈ U
          · simp [restr, hq, (h.2.1 q hq).2]
          · simp [restr, hq, mem_supF.mp hmem.2.2 q hq]
    · push Not at hz
      obtain ⟨q, hq, hne⟩ := hz
      rw [hO'.1 p (clr, z) (Or.inr ⟨q, hq, hne⟩)]
      refine sum_eq_zero fun i _ => ?_
      rw [hcoef, ite_eq_right (fun h => hne (h.2.2 q hq)), zero_smul]
  have hL : O Ψ p = ∑ z, ent O p (clr, z) (Ψ (clr, z)) := by
    rw [apply_eq_sum_ent, Fintype.sum_prod_type, sum_eq_single clr]
    · intro a _ ha
      obtain ⟨l, hl⟩ := Function.ne_iff.mp ha
      by_cases hlx : l ∈ xs.map Prod.fst
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hlx
        have hc : clr x.1 = false := ite_eq_left hlx
        have hal : a x.1 = true := by simpa [hc] using hl
        refine sum_eq_zero fun z _ => ?_
        rw [hΨ (a, z) ⟨x, hx, hal⟩, map_zero]
      · have hlC : l ∉ C := fun h => hlx ((hmemC l).1 h)
        refine sum_eq_zero fun z _ => ?_
        have hc : clr l = p.1 l := ite_eq_right hlx
        have hpa : p.1 l ≠ a l := fun e => hl (by rw [hc, e])
        rw [hO'.1 p (a, z) (Or.inl ⟨l, hlC, hpa⟩), _root_.zero_apply]
    · simp
  rw [hL, WithLp.ofLp_sum, Finset.sum_apply]
  simp only [qbOp_one_apply, prod_slotOp_apply xs hnd, map_sum, map_smul]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [← key z, _root_.sum_apply]
  simp only [_root_.smul_apply]
  rfl

end QHam
