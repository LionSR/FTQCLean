/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.CoherentNoise.Pure

/-!
# The ideal outcome distribution of a circuit as a sum over its records

A circuit over an alphabet of gates (`Kit.ACircuit`) with measurements has a noiseless run for
every record `o` of outcomes. Its operator `K_o` is the product of the Kraus operators of the
outcomes, chosen by the noiseless classical memory. This file proves that the ideal state is the
sum of the projectors onto the vectors `K_o ψ`, `ψ` the input state, so the ideal outcome
distribution is the sum of `‖K_o ψ (σ)‖ ^ 2` over the records and the configurations with the given
readout.

## Main definitions

* `Kit.ACircuit.withInput`: the same circuit with another input state.
* `Kit.ACircuit.recOp`: the operator `K_o` of the noiseless run with the record `o`.

## Main statements

* `Kit.ACircuit.ideal_eq_sum`: the ideal outcome distribution as a sum over the records.
* `Kit.ACircuit.sum_norm_recOp_mulVec_sq`: the Born weights of all records sum to `1`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3, eqs. (15.59)-(15.60), (15.97)-(15.104).
-/

open Finset Matrix

namespace HilbertMB

open HilbertStrip

namespace Kit

variable {Lb : Type} [Fintype Lb] [DecidableEq Lb] {A : Alphabet Lb}

/-! ### The runs without faults -/

/-- The run through two lists of locations in sequence is the product of the runs. -/
theorem Prog.pathOp_append {V Mm : Type} [Fintype V] [DecidableEq V] {n : ℕ} (P : Prog A V Mm n)
    (F : Finset (Fin (n + 2)))
    (U : ∀ i, Matrix (Fin (A.ar (P.sh i)) → Lb) (Fin (A.ar (P.sh i)) → Lb) ℂ)
    (o : ∀ i, A.O (P.sh i)) : ∀ (l l' : List (Fin (n + 2))) (m : Mm),
    P.pathOp F U o (l ++ l') m =
      P.pathOp F U o l' (P.data.memL (fun i => A.vis _ (o i)) l m) * P.pathOp F U o l m
  | [], _, _ => (Matrix.mul_one _).symm
  | i :: l, l', m => by
    rw [List.cons_append, Prog.pathOp, Prog.pathOp, Prog.pathOp_append P F U o l l',
      Matrix.mul_assoc]
    rfl

namespace ACircuit

variable {n : ℕ} {B M Out : Type} [Fintype B] [DecidableEq B] (C : ACircuit A n B M Out)

/-- **The circuit with the input state `ψ`.** -/
abbrev withInput (ψ : (B → Lb) → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1) : ACircuit A n B M Out where
  prog := C.prog
  input := ψ
  input_norm := hψ
  m0 := C.m0
  read := C.read

/-- **The operator of the noiseless run with the record `o`**: the product of the Kraus operators
of the outcomes. -/
noncomputable def recOp (o : C.Rec) : Matrix (B → Lb) (B → Lb) ℂ :=
  C.prog.pathOp ∅ (fun _ => 1) o (List.finRange (n + 2)) C.m0

/-- The final state of a record is its operator applied to the input. -/
theorem idealVec_eq (o : C.Rec) : C.idealVec o = C.recOp o *ᵥ C.input := rfl

/-- The memory after the first `k` locations for the record `o`. -/
def runMem (o : C.Rec) (k : ℕ) : M :=
  C.prog.data.memL (C.visR o) ((List.finRange (n + 2)).take k) C.m0

/-- The unnormalized state after the first `k` locations for the record `o`. -/
noncomputable def runVec (o : C.Rec) (k : ℕ) : (B → Lb) → ℂ :=
  C.prog.pathOp ∅ (fun _ => 1) o ((List.finRange (n + 2)).take k) C.m0 *ᵥ C.input

/-- The first `k` locations have an index less than `k`. -/
theorem lt_of_mem_take_finRange {k : ℕ} {i : Fin (n + 2)}
    (hi : i ∈ (List.finRange (n + 2)).take k) : i.val < k := by
  obtain ⟨j, hj, hij⟩ := List.mem_take_iff_getElem.1 hi
  rw [List.getElem_finRange] at hij
  rw [← hij]
  exact lt_of_lt_of_le hj (min_le_left _ _)

/-- The first `k + 1` locations are the first `k` and the location `k`. -/
theorem take_succ_finRange {k : ℕ} (hk : k < n + 2) : (List.finRange (n + 2)).take (k + 1) =
    (List.finRange (n + 2)).take k ++ [⟨k, hk⟩] := by
  have hfr : (List.finRange (n + 2))[k]? = some ⟨k, hk⟩ := by
    rw [List.getElem?_eq_getElem (by rw [List.length_finRange]; exact hk)]
    simp
  rw [List.take_add_one, hfr]
  rfl

/-- The memory after `k` locations depends only on the outcomes of these locations. -/
theorem runMem_congr {o o' : C.Rec} {k : ℕ} (h : ∀ j, j.val < k → o j = o' j) :
    C.runMem o k = C.runMem o' k :=
  LocData.memL_congr _ (fun i hi => congrArg (A.vis _) (h i (lt_of_mem_take_finRange hi))) _

/-- The state after `k` locations depends only on the outcomes of these locations. -/
theorem runVec_congr {o o' : C.Rec} {k : ℕ} (h : ∀ j, j.val < k → o j = o' j) :
    C.runVec o k = C.runVec o' k :=
  congrArg (· *ᵥ C.input) (Prog.pathOp_congr _ _
    (fun i hi => ⟨rfl, h i (lt_of_mem_take_finRange hi)⟩) _)

/-- The memory after one more location. -/
theorem runMem_succ (o : C.Rec) {k : ℕ} (hk : k < n + 2) :
    C.runMem o (k + 1) = C.cm.upd ⟨k, hk⟩ (C.runMem o k) (o ⟨k, hk⟩) := by
  rw [runMem, take_succ_finRange hk]
  exact LocData.memL_append _ _ _ _ _

/-- The state after one more location. -/
theorem runVec_succ (o : C.Rec) {k : ℕ} (hk : k < n + 2) :
    C.runVec o (k + 1) = C.cm.gate ⟨k, hk⟩ (C.runMem o k) (o ⟨k, hk⟩) *ᵥ C.runVec o k := by
  rw [runVec, take_succ_finRange hk, Prog.pathOp_append, ← mulVec_mulVec]
  refine congrArg (· *ᵥ C.runVec o k) ?_
  rw [Prog.pathOp, Prog.pathOp, Matrix.one_mul, ite_eq_right (notMem_empty _)]
  rfl

section Ideal

variable [Fintype M] [DecidableEq M]

/-- **The ideal state is the sum of the projectors onto the noiseless runs**: after `k` locations,
over the records that agree with a given record `o₀` from the location `k` on. -/
theorem idealState_eq_sum (o₀ : C.Rec) : ∀ k ≤ n + 2, ∀ m, C.cm.idealState k m =
    ∑ o : C.Rec with ∀ j, k ≤ j.val → o j = o₀ j,
      if C.runMem o k = m then vecMulVec (C.runVec o k) (star (C.runVec o k)) else 0
  | 0, _, m => by
    have h : (univ.filter fun o : C.Rec => ∀ j, 0 ≤ j.val → o j = o₀ j) = {o₀} := by
      ext o
      simp [funext_iff]
    have h0 : C.runVec o₀ 0 = C.input := one_mulVec _
    have h1 : C.cm.idealState 0 = Pi.single C.m0 C.cm.inState := CKFam.step_one _
    rw [h, sum_singleton, h0, h1, Pi.single_apply]
    exact if_congr eq_comm rfl rfl
  | k + 1, hk, m' => by
    have hN : C.cm.idealN k = C.cm.idealLoc ⟨k, hk⟩ := dite_eq_left hk
    have ha : ∀ a : A.O (C.prog.sh ⟨k, hk⟩), (∑ m, if C.cm.upd ⟨k, hk⟩ m a = m' then
        C.cm.gate ⟨k, hk⟩ m a * C.cm.idealState k m * (C.cm.gate ⟨k, hk⟩ m a)ᴴ else 0) =
        ∑ o : C.Rec with ∀ j, k ≤ j.val → o j = o₀ j,
          if C.cm.upd ⟨k, hk⟩ (C.runMem o k) a = m' then
            vecMulVec (C.cm.gate ⟨k, hk⟩ (C.runMem o k) a *ᵥ C.runVec o k)
              (star (C.cm.gate ⟨k, hk⟩ (C.runMem o k) a *ᵥ C.runVec o k)) else 0 := by
      intro a
      simp only [idealState_eq_sum o₀ k (Nat.le_of_succ_le hk), Matrix.mul_sum, Matrix.sum_mul]
      refine (sum_congr rfl fun m _ => ite_sum_zero _ _ _).trans ?_
      rw [sum_comm]
      refine sum_congr rfl fun o _ => ?_
      rw [sum_eq_single (C.runMem o k) (fun m _ hm => ?_) fun h => absurd (mem_univ _) h]
      · refine if_congr Iff.rfl ?_ rfl
        rw [ite_eq_left rfl, mul_vecMulVec, vecMulVec_mul, star_mulVec]
      · rw [ite_eq_right (Ne.symm hm), Matrix.mul_zero, Matrix.zero_mul, ite_self]
    rw [CMCircuit.idealState_succ, hN]
    change ∑ m, ∑ a : A.O (C.prog.sh ⟨k, hk⟩), (if C.cm.upd ⟨k, hk⟩ m a = m' then
      C.cm.gate ⟨k, hk⟩ m a * C.cm.idealState k m * (C.cm.gate ⟨k, hk⟩ m a)ᴴ else 0) = _
    rw [sum_comm, sum_congr rfl fun a _ => ha a, ← sum_product']
    refine sum_nbij' (fun x => Function.update x.2 ⟨k, hk⟩ x.1)
      (fun o => (o ⟨k, hk⟩, Function.update o ⟨k, hk⟩ (o₀ ⟨k, hk⟩))) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨a, o⟩ h
      have h' := (mem_filter.1 (mem_product.1 h).2).2
      refine mem_filter.2 ⟨mem_univ _, fun j hj => ?_⟩
      have hne : j ≠ ⟨k, hk⟩ := fun e => absurd hj (by rw [e]; exact Nat.not_succ_le_self k)
      exact (Function.update_of_ne hne _ _).trans (h' j (Nat.le_of_succ_le hj))
    · intro o h
      have h' := (mem_filter.1 h).2
      refine mem_product.2 ⟨mem_univ _, mem_filter.2 ⟨mem_univ _, fun j hj => ?_⟩⟩
      by_cases hne : j = ⟨k, hk⟩
      · subst hne
        exact Function.update_self _ _ _
      · refine (Function.update_of_ne hne _ _).trans (h' j ?_)
        exact Nat.lt_of_le_of_ne hj fun e => hne (Fin.ext e.symm)
    · rintro ⟨a, o⟩ h
      have h' := (mem_filter.1 (mem_product.1 h).2).2
      refine Prod.ext (Function.update_self _ _ _) ?_
      change Function.update (Function.update o ⟨k, hk⟩ a) ⟨k, hk⟩ (o₀ ⟨k, hk⟩) = o
      rw [Function.update_idem, ← h' ⟨k, hk⟩ le_rfl, Function.update_eq_self]
    · intro o _
      change Function.update (Function.update o ⟨k, hk⟩ _) ⟨k, hk⟩ (o ⟨k, hk⟩) = o
      rw [Function.update_idem, Function.update_eq_self]
    · rintro ⟨a, o⟩ -
      have hj : ∀ j : Fin (n + 2), j.val < k → Function.update o ⟨k, hk⟩ a j = o j := fun j hj =>
        Function.update_of_ne (fun e => absurd hj (by rw [e]; exact lt_irrefl k)) _ _
      change _ = if C.runMem (Function.update o ⟨k, hk⟩ a) (k + 1) = m' then _ else _
      rw [C.runMem_succ _ hk, C.runVec_succ _ hk, Function.update_self, C.runMem_congr hj,
        C.runVec_congr hj]

variable [DecidableEq Out]

/-- **The ideal outcome distribution is the sum of the Born weights of the noiseless runs** over
the records and the configurations with the given readout. -/
theorem ideal_eq_sum (out : Out) :
    C.cm.ideal out = ∑ x with C.readR x = out, ‖(C.recOp x.1 *ᵥ C.input) x.2‖ ^ 2 := by
  have o₀ : C.Rec := fun j => (C.nonempty_O j).some
  have ht : (List.finRange (n + 2)).take (n + 2) = List.finRange (n + 2) :=
    List.take_of_length_le List.length_finRange.le
  have hu : (univ.filter fun o : C.Rec => ∀ j, n + 2 ≤ j.val → o j = o₀ j) = univ :=
    filter_eq_self.2 fun o _ j hj => absurd j.isLt (Nat.not_lt.2 hj)
  have hd : ∀ m σ, (C.cm.idealState (n + 2) m σ σ).re =
      ∑ o : C.Rec, if C.runMem o (n + 2) = m then ‖(C.recOp o *ᵥ C.input) σ‖ ^ 2 else 0 := by
    intro m σ
    rw [C.idealState_eq_sum o₀ (n + 2) le_rfl, hu, Matrix.sum_apply, Complex.re_sum]
    refine sum_congr rfl fun o _ => ?_
    split_ifs
    · rw [vecMulVec_apply, Pi.star_apply, Complex.star_def, Complex.mul_conj,
        Complex.normSq_eq_norm_sq, Complex.ofReal_re, runVec, ht]
      rfl
    · rfl
  unfold CMCircuit.ideal
  simp only [hd, sum_filter, Fintype.sum_prod_type, ite_sum_zero]
  rw [sum_comm, sum_comm (s := (univ : Finset C.Rec))]
  refine sum_congr rfl fun σ _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun o _ => ?_
  rw [sum_eq_single (C.runMem o (n + 2)) (fun m _ hm => ?_) fun h => absurd (mem_univ _) h,
    ite_eq_left rfl]
  · refine if_congr ?_ rfl rfl
    rw [runMem, ht]
    rfl
  · rw [ite_eq_right (Ne.symm hm), ite_self]

end Ideal

/-- **The Born weights of all records sum to one.** -/
theorem sum_norm_recOp_mulVec_sq [Finite M] [Finite Out] :
    ∑ o, ∑ σ, ‖(C.recOp o *ᵥ C.input) σ‖ ^ 2 = 1 := by
  classical
  cases nonempty_fintype M
  cases nonempty_fintype Out
  have h := C.cm.isProbDist_ideal.sum_eq_one
  simp only [C.ideal_eq_sum] at h
  rw [← Fintype.sum_prod_type']
  exact (sum_fiberwise univ C.readR fun x => ‖(C.recOp x.1 *ᵥ C.input) x.2‖ ^ 2).symm.trans h

end ACircuit

end Kit

end HilbertMB
