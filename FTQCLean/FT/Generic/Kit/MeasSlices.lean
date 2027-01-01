/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.Kit.MeasProgram
import FTQCLean.FT.Generic.Kit.KitFT

/-!
# Kraus operators of a program with faults as combinations of runs (Section 15.3.1)

In a realization of a program with an environment, every Kraus operator of the program between
two states of the environment is a combination of the operators of runs of the program with
faults: an ideal location acts by its gate, and a faulty location by an arbitrary operator on the
registers of its qubits
(Gottesman, Section 15.3.1, the expansion of the faults of a gadget). All these runs have
the record of the realization.

## Main statements

* `KitMeas.esl_op_mem`: the slices of a location are combinations of steps.
* `KitMeas.esl_pOp_mem`: the slices of a Kraus operator of a program are combinations of runs
  with at most as many faults as faulty locations.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.1, 10.10, 10.11; Section 15.3.1 (pp. 286–291).
-/

open Finset Matrix
open scoped Kronecker

namespace HilbertMB

namespace KitMeas

open HilbertStrip MemEC MemTower SteaneCh SteaneKit Kit EnvSlice

variable {u : Prop} {Rd V Bc Mm : Type} {rdL : F2 → Rd} [Fintype V] [DecidableEq V] {n : ℕ}
  {P : List (MLoc V Bc)}
  {rd : Mm → ℕ → F2} {wr : (ℕ → F2) → Mm} {θ : Bc → F2} {C : Type} [DecidableEq C] {p : V → C}

/-- **The operators of the runs with at most `s` faults** that start with the record `r` at the
location `l` and end with the record `r'`, and their combinations; `p` gives the register of every
qubit. -/
def runSpan (p : V → C) (θ : Bc → F2) (l : ℕ) (P : List (MLoc V Bc)) (s : ℕ) (r r' : ℕ → F2) :
    Submodule ℂ (Matrix (V → F2) (V → F2) ℂ) :=
  Submodule.span ℂ {M | ∃ s' ≤ s, MRun p θ l P s' r r' M}

/-- **A memory holds the records of `N` outcomes** (Gottesman, Definition 10.1, the classical
memory): `rd` reads what `wr` stored, and reads `0` beyond `N` outcomes. -/
def Stores (rd : Mm → ℕ → F2) (wr : (ℕ → F2) → Mm) (N : ℕ) : Prop :=
  (∀ x : ℕ → F2, (∀ i, N ≤ i → x i = 0) → rd (wr x) = x) ∧ ∀ m i, N ≤ i → rd m i = 0

omit [Fintype V] [DecidableEq V] in
/-- The update of the memory by a location of the program. -/
theorem mprog_upd_vis (hP : Fits u P) (hn : P.length = n + 2) (θ : Bc → F2) (i : Fin (n + 2))
    (m : Mm) (o : SSh.O (shOf (opOf i (getL P hn i)) (injOK_getL hP hn i))) :
    (mprog rdL hP hn rd wr θ).upd i m (SSh.vis _ o) =
      wr ((opOf i (getL P hn i)).upd (θ, clr i (rd m)) (toO _ (injOK_getL hP hn i) o)).2 :=
  (congrArg wr (updOf_opOf_congr _ _ (injOK_getL hP hn i) 0 θ _ _)).trans
    (congrArg (fun x => wr x.2) (updOf_vis _ (injOK_getL hP hn i) (θ, clr i (rd m)) o))

variable {Out R : Type} [Fintype R] [DecidableEq R] {F : Finset (Fin (n + 2))} {hP : Fits u P}
  {hn : P.length = n + 2} {ψ : (V → F2) → ℂ} {hψ : star ψ ⬝ᵥ ψ = 1} {m0 : Mm}
  {read : Mm → (V → F2) → Out}

/-- **The slices of a location are combinations of steps** (Gottesman, Definition 10.1): an
ideal location applies its gate, a faulty one an arbitrary operator on the registers of its
qubits. -/
theorem esl_op_mem {N : ℕ} (hN : n + 2 ≤ N) (hrw : Stores rd wr N)
    (r : ((mprog rdL hP hn rd wr θ).cm ψ hψ m0 read).ViewRealization R F)
    (hloc : ∀ i m k, RegLocal (r.op i (((mprog rdL hP hn rd wr θ).cm ψ hψ m0 read).gate i m) k)
      (spread p ((mprog rdL hP hn rd wr θ).blk i))) (i : Fin (n + 2)) (m : Mm)
    (k : r.I i) (e e' : R) :
    esl e e' (r.op i (((mprog rdL hP hn rd wr θ).cm ψ hψ m0 read).gate i m) k) ∈
      Submodule.span ℂ {B | MStep p θ i (getL P hn i) (if i ∈ F then 1 else 0) (clr i (rd m))
        (rd (((mprog rdL hP hn rd wr θ).cm ψ hψ m0 read).upd i m
          (r.outc i (((mprog rdL hP hn rd wr θ).cm ψ hψ m0 read).gate i m) k))) B} := by
  have hu : rd (((mprog rdL hP hn rd wr θ).cm ψ hψ m0 read).upd i m
      (r.outc i (((mprog rdL hP hn rd wr θ).cm ψ hψ m0 read).gate i m) k)) =
      ((opOf i (getL P hn i)).upd (θ, clr i (rd m)) (toO _ (injOK_getL hP hn _)
        (r.outc i (((mprog rdL hP hn rd wr θ).cm ψ hψ m0 read).gate i m) k))).2 :=
    (congrArg rd (mprog_upd_vis hP hn θ i m _)).trans (hrw.1 _ fun j hj => by
      have h0 : clr i (rd m) j = 0 := by
        rw [clr]
        split_ifs
        · rfl
        · exact hrw.2 m j hj
      rcases upd_opOf_snd i (getL P hn i) (θ, clr i (rd m)) (toO _ (injOK_getL hP hn _)
        (r.outc i (((mprog rdL hP hn rd wr θ).cm ψ hψ m0 read).gate i m) k)) with h | ⟨-, b, h⟩
      · rw [h]
        exact h0
      · rw [h, Function.update_of_ne (by omega)]
        exact h0)
  rw [hu]
  by_cases hi : i ∈ F
  · rw [ite_eq_left hi]
    refine Submodule.subset_span (.fault ?_ (upd_opOf_snd _ _ _ _))
    have h := hloc i m k e e'
    rwa [show (mprog rdL hP hn rd wr θ).blk i = (getL P hn i).wires from (map_posOf _
      (injOK_getL hP hn _) (cxNe_getL hP hn i)).trans (supp_opOf _ _)] at h
  · rw [ite_eq_right hi]
    obtain ⟨A, hA, -⟩ := r.ideal i hi m
    rw [show r.op i _ k = _ from hA k, esl_kron]
    refine Submodule.smul_mem _ _ (Submodule.subset_span (.ok ?_))
    have h := ideal_opOf i (getL P hn i) θ (clr i (rd m)) (toO _ (injOK_getL hP hn _)
      (r.outc i (((mprog rdL hP hn rd wr θ).cm ψ hψ m0 read).gate i m) k))
    have hg : ((mprog rdL hP hn rd wr θ).cm ψ hψ m0 read).gate i m
        (r.outc i (((mprog rdL hP hn rd wr θ).cm ψ hψ m0 read).gate i m) k) = _ :=
      lift_gate_shOf _ (injOK_getL hP hn _) (cxNe_getL hP hn i)
        (θ, clr i (rd m)) _
    rw [← hg] at h
    exact h

/-- The faulty locations from `l` on are those after `l` and possibly `l`. -/
theorem card_filter_succ_le (F : Finset (Fin (n + 2))) (l : ℕ) (hl : l < n + 2) :
    (if (⟨l, hl⟩ : Fin (n + 2)) ∈ F then 1 else 0) + #{i ∈ F | l + 1 ≤ i.val} ≤
      #{i ∈ F | l ≤ i.val} := by
  split_ifs with h
  · rw [add_comm, ← card_insert_of_notMem (s := {i ∈ F | l + 1 ≤ i.val}) (a := ⟨l, hl⟩)
      fun h' => Nat.not_succ_le_self l (mem_filter.1 h').2]
    refine card_le_card fun i hi => ?_
    rcases mem_insert.1 hi with rfl | hi
    · exact mem_filter.2 ⟨h, le_rfl⟩
    · exact mem_filter.2 ⟨(mem_filter.1 hi).1, Nat.le_of_succ_le (mem_filter.1 hi).2⟩
  · rw [Nat.zero_add]
    exact card_le_card fun i hi =>
      mem_filter.2 ⟨(mem_filter.1 hi).1, Nat.le_of_succ_le (mem_filter.1 hi).2⟩

/-- **The slices of a Kraus operator of the locations from `l` on are combinations of runs**. -/
theorem esl_pOp_drop_mem {N : ℕ} (hN : n + 2 ≤ N) (hrw : Stores rd wr N)
    (r : ((mprog rdL hP hn rd wr θ).cm ψ hψ m0 read).ViewRealization R F)
    (hloc : ∀ i m k, RegLocal (r.op i (((mprog rdL hP hn rd wr θ).cm ψ hψ m0 read).gate i m) k)
      (spread p ((mprog rdL hP hn rd wr θ).blk i))) :
    ∀ (L : List (Fin (n + 2))) (l : ℕ), l ≤ n + 2 → L = (List.finRange (n + 2)).drop l →
      ∀ (m : Mm) (w : r.PIdx L) (e e' : R), esl e e' (r.pOp L m w) ∈
        runSpan p θ l (P.drop l) #{i ∈ F | l ≤ i.val} (if L = [] then rd m else clr l (rd m))
          (rd (((mprog rdL hP hn rd wr θ).cm ψ hψ m0 read).runMem L m (r.pOut L m w)))
  | [], l, hl, hL, m, w, e, e' => by
    have h1 : n + 2 ≤ l := Nat.sub_eq_zero_iff_le.1 (by simpa using (congrArg List.length hL).symm)
    rw [List.drop_eq_nil_of_le (hn.trans_le h1), ite_eq_left rfl]
    change esl e e' (1 : Matrix ((V → F2) × R) ((V → F2) × R) ℂ) ∈ _
    rw [← one_kronecker_one, esl_kron]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, Nat.zero_le _, .nil _ _⟩)
  | x :: L, l, hl, hL, m, (k, w), e, e' => by
    have hl' : l < n + 2 := by
      by_contra h
      rw [List.drop_eq_nil_of_le (by simpa using h)] at hL
      exact List.cons_ne_nil _ _ hL
    rw [List.drop_eq_getElem_cons (by simpa using hl'), List.getElem_finRange] at hL
    obtain ⟨hx, hL'⟩ := List.cons.inj hL
    obtain rfl : x = ⟨l, hl'⟩ := hx
    rw [ite_eq_right (List.cons_ne_nil _ _),
      List.drop_eq_getElem_cons (l := P) (i := l) (by rw [hn]; exact hl')]
    change esl e e' (r.pOp _ _ w * r.op _ _ k) ∈ _
    rw [esl_mul]
    refine Submodule.sum_mem _ fun f _ => ?_
    have h1 := esl_pOp_drop_mem hN hrw r hloc L (l + 1) hl' hL'
      (((mprog rdL hP hn rd wr θ).cm ψ hψ m0 read).upd ⟨l, hl'⟩ m
        (r.outc ⟨l, hl'⟩ (((mprog rdL hP hn rd wr θ).cm ψ hψ m0 read).gate ⟨l, hl'⟩ m) k)) w e f
    have h2 := esl_op_mem hN hrw r hloc _ m k f e'
    rw [clr, ite_eq_right (Nat.succ_ne_zero l), ite_self] at h1
    have h3 := Submodule.mul_mem_mul h1 h2
    rw [runSpan, Submodule.span_mul_span] at h3
    refine Submodule.span_le.2 ?_ h3
    rintro _ ⟨M₂, ⟨s₂, hs₂, hM₂⟩, M₁, hM₁, rfl⟩
    exact Submodule.subset_span
      ⟨_, (Nat.add_le_add_left hs₂ _).trans (card_filter_succ_le F l hl'), .cons hM₁ hM₂⟩

/-- **The slices of a Kraus operator of a program are combinations of runs** with at most as
many faults as faulty locations, which start with the record `0` and end with the record of the
realization (Gottesman, Section 15.3.1). -/
theorem esl_pOp_mem {N : ℕ} (hN : n + 2 ≤ N) (hrw : Stores rd wr N)
    (r : ((mprog rdL hP hn rd wr θ).cm ψ hψ m0 read).ViewRealization R F)
    (hloc : ∀ i m k, RegLocal (r.op i (((mprog rdL hP hn rd wr θ).cm ψ hψ m0 read).gate i m) k)
      (spread p ((mprog rdL hP hn rd wr θ).blk i))) (m : Mm) (w : r.PIdx (List.finRange (n + 2)))
    (e e' : R) :
    esl e e' (r.pOp (List.finRange (n + 2)) m w) ∈ runSpan p θ 0 P #F 0
      (rd (((mprog rdL hP hn rd wr θ).cm ψ hψ m0 read).runMem (List.finRange (n + 2)) m
        (r.pOut (List.finRange (n + 2)) m w))) := by
  have h := esl_pOp_drop_mem hN hrw r hloc _ 0 (Nat.zero_le _) (List.drop_zero).symm m w e e'
  rwa [List.drop_zero, ite_eq_right (by simp [List.finRange_succ]), clr, ite_eq_left rfl,
    filter_true_of_mem fun _ _ => Nat.zero_le _] at h

end KitMeas

end HilbertMB
