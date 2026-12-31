/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Tableau.Run
import FTQCLean.FT.Tower.Noiseless.Rect

/-!
# Soundness of the tableau run

If every operator of a list `S` fixes `ψ` at the record `τ`, every operator of the run of a flat
circuit fixes the image of `ψ` under the branch operator `Noiseless.posOp` of the circuit at `τ`
(`Tableau.run_sound`). Every operator fixes the zero vector, so this holds for every record,
including the records of probability zero.

For a fragment on the qubits `Q`, a matrix `A : (Q → F₂) → (R → F₂) → ℂ` with columns indexed by
the configurations of *reference* qubits `R` is read as the vector `vec A` on `Q ⊕ R` (the
Choi–Jamiołkowski picture), and the fragment acts on the qubits `Q` only
(`Tableau.frag_sound`). A logical operator intertwining the matrix with an operator on the
reference qubits is then a stabilizer of `vec A`.

Source: Gottesman, *Surviving as a Quantum Computer in a Classical World*, Procedure 6.4 and
Section 6.2.3 (the Gottesman–Knill update rules).

## Main statements

* `FTQCLean.Tower.Tableau.stepI_sound`, `FTQCLean.Tower.Tableau.run_sound`.
* `FTQCLean.Tower.Tableau.vec_mul`: the action of an operator on `Q` on `vec A`.
* `FTQCLean.Tower.Tableau.frag_sound`: soundness for a fragment, in the Choi picture.
-/

open Finset Matrix FTQCLean.Semantics

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace FTQCLean.Tower.Tableau

open Noiseless

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- The measured Pauli operator of an instruction is Hermitian. -/
def HermInstr : CircuitInstr Q → Prop
  | .gate _ => True
  | .mpp M => M.IsHermitian

theorem form_eq_one_of_anti {M p : Pauli Q} (h : anti M p = true) :
    Symp.form p.toSymp M.toSymp = 1 := by
  have h' : Symp.form p.toSymp M.toSymp ≠ 0 := by simpa [anti] using h
  rcases F2.eq_zero_or_eq_one (Symp.form p.toSymp M.toSymp) with h0 | h1
  · exact absurd h0 h'
  · exact h1

theorem form_eq_zero_of_not_anti {M p : Pauli Q} (h : anti M p = false) :
    Symp.form p.toSymp M.toSymp = 0 := by
  simpa [anti] using h

theorem measStep_sound (M : Pauli Q) (hM : M.IsHermitian) (l : ℕ) (τ : ℕ → F2)
    (S : List (SPauli Q)) (ψ : (Q → F2) → ℂ) (hS : ∀ e ∈ S, e.Fixes τ ψ) :
    ∀ e ∈ measStep M l S, e.Fixes τ (Pauli.measProj M (τ l) *ᵥ ψ) := by
  set Pm := Pauli.measProj M (τ l)
  have hcomm : ∀ e ∈ S, anti M e.p = false → e.Fixes τ (Pm *ᵥ ψ) := by
    intro e he ha
    have h := measProj_mul_toMatrix M e.p (τ l)
    rw [form_eq_zero_of_not_anti ha, add_zero] at h
    unfold SPauli.Fixes
    rw [mulVec_mulVec, ← h, ← mulVec_mulVec, hS e he, mulVec_smul]
  have hnew : SPauli.Fixes ⟨M, [l]⟩ τ (Pm *ᵥ ψ) := by
    have h1 := measProj_mul_toMatrix M M (τ l)
    rw [Symp.form_self, add_zero] at h1
    have h2 := Pauli.measProj_mul_toMatrix_self hM (τ l)
    unfold SPauli.Fixes
    simp only [sgnBit_singleton]
    rw [mulVec_mulVec, ← h1, h2, Matrix.smul_mulVec, neg_one_pow_val]
  have hprod : ∀ e ∈ S, ∀ g ∈ S, anti M e.p = true → anti M g.p = true →
      (e.mul g).Fixes τ (Pm *ᵥ ψ) := by
    intro e he g hg hae hag
    have hef := (hS e he).mul (hS g hg)
    have h1 := measProj_mul_toMatrix M e.p (τ l)
    have h2 := measProj_mul_toMatrix M g.p (τ l + 1)
    rw [form_eq_one_of_anti hae] at h1
    rw [form_eq_one_of_anti hag, add_assoc, (F2.add_self 1), add_zero] at h2
    have h3 : Pm * Pauli.toMatrix (e.mul g).p = Pauli.toMatrix (e.mul g).p * Pm := by
      simp only [SPauli.mul, map_mul]
      rw [← Matrix.mul_assoc, h1, Matrix.mul_assoc, h2, Matrix.mul_assoc]
    unfold SPauli.Fixes at hef ⊢
    rw [mulVec_mulVec, ← h3, ← mulVec_mulVec, hef, mulVec_smul]
  intro e he
  cases hfind : S.find? (fun e => anti M e.p) with
  | none =>
    simp only [measStep, hfind] at he
    rcases List.mem_append.1 he with he | he
    · have h0 := List.find?_eq_none.1 hfind e he
      exact hcomm e he (by simpa using h0)
    · rw [List.mem_singleton.1 he]; exact hnew
  | some g =>
    simp only [measStep, hfind] at he
    have hgS : g ∈ S := List.mem_of_find?_eq_some hfind
    have hga := List.find?_some hfind
    beta_reduce at hga
    rcases List.mem_append.1 he with he | he
    · rcases List.mem_append.1 he with he | he
      · obtain ⟨he, ha⟩ := List.mem_filter.1 he
        exact hcomm e he (by simpa using ha)
      · obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
        obtain ⟨he', ha⟩ := List.mem_filter.1 he'
        exact hprod e' he' g hgS ha hga
    · rw [List.mem_singleton.1 he]; exact hnew

/-- **Soundness of one instruction.** -/
theorem stepI_sound (i : CircuitInstr Q) (hi : HermInstr i) (l : ℕ) (τ : ℕ → F2)
    (S : List (SPauli Q)) (ψ : (Q → F2) → ℂ) (hS : ∀ e ∈ S, e.Fixes τ ψ) :
    ∀ e ∈ stepI i l S, e.Fixes τ (instrMat i (τ l) *ᵥ ψ) := by
  cases i with
  | gate g =>
    intro e he
    obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
    simp only [instrMat]
    split_ifs
    · have h := CliffordGate.toMatrix_mul_toMatrix g e'.p
      unfold SPauli.Fixes
      rw [mulVec_mulVec, ← h, ← mulVec_mulVec, hS e' he', mulVec_smul]
    · rw [zero_mulVec]; exact SPauli.fixes_zero _ τ
  | mpp M => exact measStep_sound M hi l τ S ψ hS

/-- **Soundness of the tableau run** of a flat circuit, for its branch operator `posOp` with the
outcomes of the positions `k, k + 1, …`. -/
theorem run_sound (c : FlatCircuit Q) (hc : ∀ i ∈ c, HermInstr i) (k : ℕ) (τ : ℕ → F2)
    (S : List (SPauli Q)) (ψ : (Q → F2) → ℂ) (hS : ∀ e ∈ S, e.Fixes τ ψ) :
    ∀ e ∈ run c k S, e.Fixes τ (posOp c (fun n => τ (n + k)) *ᵥ ψ) := by
  induction c generalizing k S ψ with
  | nil => simpa [posOp] using hS
  | cons i c ih =>
    have h1 := stepI_sound i (hc i (by simp)) k τ S ψ hS
    have h2 := ih (fun i' h => hc i' (by simp [h])) (k + 1) _ _ h1
    have e : (fun n => τ (n + 1 + k)) = fun n => τ (n + (k + 1)) := by
      funext n; congr 1; omega
    simp only [run, posOp, ← mulVec_mulVec, zero_add, e]
    exact h2

/-! ### Fragments in the Choi picture -/

variable {R : Type} [Fintype R] [DecidableEq R]

/-- A matrix with columns indexed by the reference qubits `R`, as a vector on `Q ⊕ R`. -/
def vec (A : Matrix (Q → F2) (R → F2) ℂ) : (Q ⊕ R → F2) → ℂ :=
  fun z => A (fun q => z (.inl q)) (fun r => z (.inr r))

/-- **An operator on `Q` acts on `vec A` by left multiplication.** -/
theorem vec_mul (M : Matrix (Q → F2) (Q → F2) ℂ) (A : Matrix (Q → F2) (R → F2) ℂ) :
    vec (M * A) = ManyBody.placeAlong (X := fun _ : Q ⊕ R => F2) Function.Embedding.inl M *ᵥ
      vec A := by
  funext z
  simp only [vec, Matrix.mul_apply, mulVec, dotProduct, ManyBody.placeAlong_apply]
  rw [← (Equiv.sumArrowEquivProdArrow Q R F2).symm.sum_comp, Fintype.sum_prod_type]
  rw [Finset.sum_comm, Finset.sum_eq_single (fun r => z (.inr r))]
  · refine sum_congr rfl fun y _ => ?_
    rw [ite_eq_left]
    · rfl
    · rintro (v | v) hv
      · exact absurd rfl (hv v)
      · rfl
  · intro x _ hx
    refine sum_eq_zero fun y _ => ?_
    rw [ite_eq_right, zero_mul]
    intro h
    apply hx
    funext r
    exact (h (.inr r) fun u => Sum.inl_ne_inr).symm
  · simp

/-- **The flat circuit of a fragment on `Q`**, acting on `Q ⊕ R`: the instructions of its
operations in time order. -/
def fragCirc (P : Frag Q) (R : Type) [DecidableEq R] : FlatCircuit (Q ⊕ R) :=
  P.order.map fun l => ((P.op l).map Function.Embedding.inl).instr

/-- The record of a fragment read by positions. -/
def posRec (P : Frag Q) (τ : P.Loc → F2) : ℕ → F2 :=
  fun n => if h : n < P.order.length then τ P.order[n] else 0

theorem hermInstr_op {Q' : Type} [Fintype Q'] [DecidableEq Q'] (o : Op Q') :
    HermInstr (Q := Q') o.instr := by
  rcases o with ⟨k, q⟩
  cases k <;> first | trivial | exact Pauli.isHermitian_Z _ | exact Pauli.isHermitian_X _

/-- The branch operator of a fragment, placed on `Q ⊕ R`, is the branch operator of its flat
circuit. -/
theorem placeAlong_locOp (P : Frag Q) (τ : P.Loc → F2) :
    ManyBody.placeAlong (X := fun _ : Q ⊕ R => F2) Function.Embedding.inl (P.locOp τ) =
      posOp (fragCirc P R) (posRec P τ) := by
  rw [Frag.locOp, placeAlong_list_prod]
  rw [fragCirc, show posRec P τ = fun n => if h : n < P.order.length then τ P.order[n] else 0
    from rfl, Frag.posOp_map]
  congr 2
  refine List.map_congr_left fun l _ => ?_
  exact (Op.locMat_map Function.Embedding.inl (P.op l) (τ l)).symm

/-- **Soundness of the tableau run of a fragment, in the Choi picture**: a corollary of
`Tableau.run_sound` for the flat circuit of the fragment. -/
theorem frag_sound (P : Frag Q) (τ : P.Loc → F2) (S : List (SPauli (Q ⊕ R)))
    (A : Matrix (Q → F2) (R → F2) ℂ) (hA : ∀ e ∈ S, e.Fixes (posRec P τ) (vec A)) :
    ∀ e ∈ run (fragCirc P R) 0 S, e.Fixes (posRec P τ) (vec (P.locOp τ * A)) := by
  rw [vec_mul, placeAlong_locOp]
  have h := run_sound (fragCirc P R) (fun i h => by
    obtain ⟨l, -, rfl⟩ := List.mem_map.1 h
    exact hermInstr_op _) 0 (posRec P τ) S _ hA
  simpa using h

end FTQCLean.Tower.Tableau
