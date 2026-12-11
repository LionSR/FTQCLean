/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.Hamiltonian.CellMat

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

-- SKEL unit=g15.ham_cellops size=S route=Ψ = ∑ p', injP p' (Ψ p') (ext, injP_apply), then
--   linearity of O and of the projection
/-- An operator is the matrix of its entries. -/
theorem apply_eq_sum_ent (O : CoherentTower.Op (Cfg L Q) H) (Ψ : StateSp (Cfg L Q) H)
    (p : Cfg L Q) : O Ψ p = ∑ p', ent O p p' (Ψ p') := by
  sorry

-- SKEL unit=g15.ham_cellops size=S route=ext h; apply_eq_sum_ent for O at the vector
--   O' (injP p' h)
/-- The entries of a product: the matrix product of the entries. -/
theorem ent_mul (O O' : CoherentTower.Op (Cfg L Q) H) (p p' : Cfg L Q) :
    ent (O * O') p p' = ∑ w, ent O p w ∘L ent O' w p' := by
  sorry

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

-- SKEL unit=g15.ham_cellops size=M route=ent_mul. Vanishing: a middle configuration differs from
--   p or from p' where they differ. Dependence: reindex the middle configurations by replacing
--   the values outside C and S by those of r (an involution-free bijection built from
--   Function.update or piecewise; terms not agreeing with p outside vanish on both sides)
/-- The product of two such operators is one. -/
theorem IsCellLocal.mul {C : Finset L} {S : Finset Q} {O O' : CoherentTower.Op (Cfg L Q) H}
    (hO : IsCellLocal C S O) (hO' : IsCellLocal C S O') : IsCellLocal C S (O * O') := by
  sorry

-- SKEL unit=g15.ham_cellops size=S route=the entries of c • 1 are c • id on the diagonal and 0
--   elsewhere (injP_apply); two configurations agreeing outside C, S are equal iff they agree
--   on C and S
/-- The scalars are such operators. -/
theorem isCellLocal_algebraMap (C : Finset L) (S : Finset Q) (c : ℂ) :
    IsCellLocal C S (algebraMap ℂ (CoherentTower.Op (Cfg L Q) H) c) := by
  sorry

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

-- SKEL unit=g15.ham_cellops size=S route=vanishing is inherited; for the dependence split on
--   whether p and p' agree outside the smaller sets: if not, both entries vanish (r, r' differ
--   at the same place); if so, the smaller condition applies
/-- The algebra grows with the cells and the qubits. -/
theorem cqloc_mono {C C' : Finset L} {S S' : Finset Q} (hC : C ⊆ C') (hS : S ⊆ S') :
    cqloc L H C S ≤ cqloc L H C' S' := by
  sorry

-- SKEL unit=g15.ham_cellops size=S route=as QCoh.isClosed_qloc: O ↦ ent O p p' is continuous
--   (compositions with fixed continuous linear maps); the set is an intersection of closed sets
/-- **The algebra is closed.** -/
theorem isClosed_cqloc (C : Finset L) (S : Finset Q) :
    IsClosed (cqloc L H C S : Set (CoherentTower.Op (Cfg L Q) H)) := by
  sorry

-- SKEL unit=g15.ham_cellops size=M route=entries of cellMat l k from cellMat_apply and
--   injP_apply: k (p.1 l, p.2) (p'.1 l, p'.2) • id if p.1 and p'.1 agree outside l, else 0;
--   then the two clauses of IsLocalMat for the blocks (the second clause with z = x + x')
/-- **The operator of a matrix on a cell of `C` whose blocks are local on `S`** lies in the
algebra. -/
theorem cellMat_mem_cqloc {l : L} {C : Finset L} {S : Finset Q} (hl : l ∈ C)
    {k : Matrix (Bool × (Q → F2)) (Bool × (Q → F2)) ℂ}
    (hk : ∀ b b', IsLocalMat S (cellBlock k b b')) :
    cellMat l k ∈ cqloc L H C S := by
  sorry

-- SKEL unit=g15.ham_cellops size=S route=mem_qloc: O = qbW L W with W local on S; the entries
--   of qbW L W are W p.2 p'.2 if p.1 = p'.1 and 0 otherwise (qbW_apply, injP_apply); the
--   second clause of IsLocalW with z = the difference outside S
/-- **The operators on the qubits of `S` and the bath** lie in the algebra, for every set of
cells. -/
theorem qloc_le_cqloc (C : Finset L) (S : Finset Q) : qloc L H S ≤ cqloc L H C S := by
  sorry

-- SKEL unit=g15.ham_cellops size=M route=ContinuousLinearMap.ext, then compare components with
--   apply_eq_sum_ent and cellMat_apply: both sides are sums over a cell value, a qubit
--   configuration on S and a configuration of O; the entries of O do not see the cell l and the
--   qubits of S (second clause of IsCellLocal), the blocks of k do not see the qubits outside S
/-- **Operators on different cells and disjoint qubits commute**: the operator of a matrix on a
cell outside `C` with blocks local on `S` commutes with every operator on the cells of `C`, the
qubits of a set disjoint from `S`, and the bath. -/
theorem commute_cellMat_of_mem_cqloc {l : L} {C : Finset L} {S S' : Finset Q} (hl : l ∉ C)
    (hS : Disjoint S S') {k : Matrix (Bool × (Q → F2)) (Bool × (Q → F2)) ℂ}
    (hk : ∀ b b', IsLocalMat S (cellBlock k b b')) {O : CoherentTower.Op (Cfg L Q) H}
    (hO : O ∈ cqloc L H C S') : Commute (cellMat l k) O := by
  sorry

-- SKEL unit=g15.ham_cellops size=L route=index set: triples (c, u, v) of a register value on the
--   labels of xs and two qubit configurations on the union U of the sets (as a subtype or a
--   product of supF, as in QCoh.exists_sum_vec); E i = ent O (c, u) (0, v); M i l b = unitM S_l
--   (restr S_l u) (restr S_l v) if b = c l and 0 otherwise. Components by apply_eq_sum_ent: on Ψ
--   only p' with clear cells of xs and p'.2 = p.2 outside U contribute, and there ent O p p'
--   depends on p.1 on the labels and on p.2, p'.2 on U. The product of the location operators,
--   by induction on xs (slotOp_apply), reads Ψ at the cleared cells with the product of the
--   matrices; a product of unitM on disjoint sets is unitM on the union. Empty list: one bath
--   operator, ι = Unit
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
  sorry

end QHam
