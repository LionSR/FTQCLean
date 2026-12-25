/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Clifford.Gate

/-!
# Products of commuting two-qubit gates

Controlled-NOT gates commute when no qubit is the control of one and the target of another;
controlled-`Z` gates always commute. The action of a product of such gates on a Pauli operator is
the sum of the changes made by the single gates (`PauliAut.noncommProd_cnot_apply`,
`PauliAut.noncommProd_cz_apply`). Transversal gates are products of this kind.
-/

namespace PauliAut

open Pauli

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]

theorem cnot_apply_eq {c t : ι} (h : c ≠ t) (P : Pauli ι) :
    cnot c t h P = ⟨P.x + Pi.single t (P.x c), P.z + Pi.single c (P.z t), P.phase⟩ := by
  ext i
  · by_cases hi : i = t <;> simp_all [cnotFun]
  · by_cases hi : i = c <;> simp_all [cnotFun]
  · rfl

theorem cz_apply_eq {a b : ι} (h : a ≠ b) (P : Pauli ι) :
    cz a b h P = ⟨P.x, P.z + Pi.single a (P.x b) + Pi.single b (P.x a),
      P.phase + F2.toPhase (P.x a * P.x b)⟩ := by
  ext i
  · rfl
  · by_cases ha : i = a <;> by_cases hb : i = b <;> simp_all [czFun, h.symm]
  · rfl

/-- The controlled-`Z` automorphism is symmetric in its two qubits. -/
theorem cz_comm (a b : ι) (h : a ≠ b) : cz a b h = cz b a h.symm := by
  refine ext fun P => ?_
  rw [cz_apply_eq, cz_apply_eq, mul_comm, add_right_comm]

/-- Two controlled-NOT gates commute if neither target is the control of the other. -/
theorem commute_cnot {c t c' t' : ι} (h : c ≠ t) (h' : c' ≠ t') (h₁ : c ≠ t') (h₂ : c' ≠ t) :
    Commute (cnot c t h) (cnot c' t' h') := by
  refine ext fun P => ?_
  simp only [mul_apply, cnot_apply_eq, Pi.add_apply, Pi.single_eq_of_ne h₁,
    Pi.single_eq_of_ne h₂, Pi.single_eq_of_ne h₁.symm, Pi.single_eq_of_ne h₂.symm, add_zero]
  exact GenPauli.ext (add_right_comm _ _ _) (add_right_comm _ _ _) rfl

/-- Any two controlled-`Z` automorphisms commute. -/
theorem commute_cz (a b c d : ι) (hab : a ≠ b) (hcd : c ≠ d) :
    Commute (cz a b hab) (cz c d hcd) := by
  refine ext fun P => ?_
  simp only [mul_apply, cz_apply_eq]
  exact GenPauli.ext rfl (by dsimp only; abel) (add_right_comm _ _ _)

/-- The controlled-`Z` automorphism associated with an unordered pair of vertices `e : Sym2 ι`
(and the identity if `e` is a diagonal pair). -/
def czEdge (e : Sym2 ι) : PauliAut ι :=
  Sym2.lift ⟨fun a b => if h : a ≠ b then cz a b h else 1, fun a b => by
    dsimp only
    split_ifs with h1 h2 h3
    · exact cz_comm a b h1
    · exact absurd h1.symm h2
    · exact absurd h3.symm h1
    · rfl⟩ e

/-- On an off-diagonal pair `s(a, b)`, `czEdge` is `PauliAut.cz a b`. -/
@[simp] theorem czEdge_mk_of_ne {a b : ι} (h : a ≠ b) : czEdge s(a, b) = cz a b h := by
  simp [czEdge, h]

@[simp] theorem czEdge_mk_self (a : ι) : czEdge s(a, a) = 1 := by
  simp [czEdge]

/-- Any two `czEdge` automorphisms commute. -/
theorem commute_czEdge (e₁ e₂ : Sym2 ι) : Commute (czEdge e₁) (czEdge e₂) := by
  refine Sym2.ind (fun a b => ?_) e₁
  refine Sym2.ind (fun c d => ?_) e₂
  by_cases hab : a = b
  · subst hab; simp
  · by_cases hcd : c = d
    · subst hcd; simp
    · simp only [czEdge_mk_of_ne hab, czEdge_mk_of_ne hcd]
      exact commute_cz a b c d hab hcd

/-- **A product of controlled-NOT gates** with controls `c j` and targets `t j`, where no control is
a target, adds the bit `x (c j)` at `t j` and the bit `z (t j)` at `c j`, for every gate `j`. -/
theorem noncommProd_cnot_apply (c t : κ → ι) (h : ∀ i j, c i ≠ t j) (S : Finset κ)
    (hcomm : (S : Set κ).Pairwise fun i j => Commute (cnot (c i) (t i) (h i i))
      (cnot (c j) (t j) (h j j))) (P : Pauli ι) :
    S.noncommProd (fun j => cnot (c j) (t j) (h j j)) hcomm P =
      ⟨P.x + ∑ j ∈ S, Pi.single (t j) (P.x (c j)), P.z + ∑ j ∈ S, Pi.single (c j) (P.z (t j)),
        P.phase⟩ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha, mul_apply, ih, cnot_apply_eq]
    simp only [Finset.sum_insert ha, Pi.add_apply, Finset.sum_apply, Pi.single_eq_of_ne (h _ _),
      Pi.single_eq_of_ne (h _ _).symm, Finset.sum_const_zero, add_zero]
    exact GenPauli.ext (by dsimp only; abel) (by dsimp only; abel) rfl

/-- **A product of controlled-`Z` gates** on the pairs `a j`, `b j` adds the bit `x (b j)` to `z`
at `a j` and the bit `x (a j)` at `b j`, for every gate `j`. -/
theorem noncommProd_cz_apply (a b : κ → ι) (h : ∀ j, a j ≠ b j) (S : Finset κ)
    (hcomm : (S : Set κ).Pairwise fun i j => Commute (cz (a i) (b i) (h i))
      (cz (a j) (b j) (h j))) (P : Pauli ι) :
    S.noncommProd (fun j => cz (a j) (b j) (h j)) hcomm P =
      ⟨P.x, P.z + ∑ j ∈ S, (Pi.single (a j) (P.x (b j)) + Pi.single (b j) (P.x (a j))),
        P.phase + F2.toPhase (∑ j ∈ S, P.x (a j) * P.x (b j))⟩ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hi, mul_apply, ih, cz_apply_eq,
      Finset.sum_insert hi, Finset.sum_insert hi, map_add]
    exact GenPauli.ext rfl (by dsimp only; abel) (by dsimp only; abel)

end PauliAut
