/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.NearestNeighbor.Routed.Regroup

/-!
# The blocks of a routed circuit as locations of the original circuit

Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.2.2 (L14262–14355), with Definitions 10.2, 10.3 (faults are CP maps with an environment)
and Lemma 14.5 (block-local faults).

A realization of the routed circuit `QSpec.rconv` is grouped by data qubit (`lregEquiv`): the
register of `(q, none)` stays, the registers of the ancillas of `q` and all environments of `(q, o)`
form the environment of `q`. This file defines the families of Kraus operators of the pieces: the
prefix (`QSpec.rpre`), the first location of a block (`QSpec.rfirst`) and its later locations
(`QSpec.rrest`); and shows that an ideal routed gate is the `CNOT` on the data qubits times an
operator on the environment.

## Main definitions

* `QSpec.rcvt`: the outcome of a location read from its block.
* `QSpec.rfirst`, `QSpec.rrest`, `QSpec.rpre`: the pieces of the blocks and the prefix.
* `QSpec.renv`: the initial environment of the blocks.

## Main statements

* `QSpec.listComp_rconv`: the locations of the routed circuit, applied block by block.
* `QSpec.lreg_rpre_app`: the prefix changes the environment of the input only.
* `QSpec.exists_lreg_eq_cxQ`: the ideal routed gate, regrouped.
-/

open Finset
open scoped Kronecker Matrix ComplexOrder

namespace HilbertMB

namespace MemTower

open HilbertStrip SteaneCh MemEC

variable {Q : Type} [Fintype Q] [DecidableEq Q] {R K : ℕ}

variable {Eb : Type} [Fintype Eb] [DecidableEq Eb]

omit [Fintype Q] in
/-- **The block of a location which is not a `CNOT`** is the location placed on the data
qubits. -/
theorem rblock_of_not_cx (rt : Routes Q R K) {a : QK Q} (ha : ¬∃ x y, a = .cx x y) :
    rblock rt a = [conv (fun q => ((q, none) : LQ Q R)) lres a.op] := by
  cases a with
  | cx x y => exact absurd ⟨x, y, rfl⟩ ha
  | _ => rfl

omit [Fintype Q] [DecidableEq Q] in
/-- **A routed gate** is the preparation of its path, then the `CNOT`s of `walkU`. -/
theorem routeKs_eq_append (rt : Routes Q R K) (a b : Q) :
    routeKs rt a b = (routePath rt a b).tail.map QK.prep ++
      walkU ((a, none) : LQ Q R) (routePath rt a b) (b, none) := by
  simp [routeKs, walkU, List.append_assoc]

namespace QSpec

variable {n : ℕ} {Out : Type}

/-- The first location of the block of `j`. -/
def rt0 (A : QSpec Q n Out) (rt : Routes Q R K) (j : Fin (n + 2)) :
    Fin (A.rblockI rt j.succ).length :=
  ⟨0, length_rblock_pos rt (A.kind j)⟩

/-- A location of the block of `j` other than the first comes from a `CNOT`. -/
theorem exists_cx_of_pos (A : QSpec Q n Out) (rt : Routes Q R K) {j : Fin (n + 2)}
    {t : Fin (A.rblockI rt j.succ).length} (ht : 0 < t.val) : ∃ x y, A.kind j = .cx x y := by
  by_contra hc
  have h := t.isLt
  change t.val < (rblock rt (A.kind j)).length at h
  rw [rblock_of_not_cx rt hc, List.length_singleton] at h
  omega

/-- **The locations of a routed `CNOT`, and the later locations of a block, are
fixed**: preparations and `CNOT`s. -/
theorem fixed_rEq (A : QSpec Q n Out) (rt : Routes Q R K) {j : Fin (n + 2)}
    (t : Fin (A.rblockI rt j.succ).length) (h : (∃ x y, A.kind j = .cx x y) ∨ 0 < t.val) :
    (∀ m, (A.rconv rt).circuit.gate (A.rEq rt ⟨j.succ, t⟩) m =
        (A.rconv rt).circuit.gate (A.rEq rt ⟨j.succ, t⟩) 0) ∧
      ∀ m o, (A.rconv rt).circuit.upd (A.rEq rt ⟨j.succ, t⟩) m o = m := by
  obtain ⟨x, y, hxy⟩ := h.elim id (A.exists_cx_of_pos rt)
  have hmem := A.rconv_kind_mem_succ rt j t
  rw [hxy] at hmem
  refine QK.fixed_of_prep_or_cx ?_
  rcases routeKs_cases hmem with ⟨z, -, hz⟩ | ⟨z, z', -, -, -, hz⟩ | ⟨z, -, hz⟩
  · exact Or.inl ⟨z, hz⟩
  · exact Or.inr ⟨z, z', hz⟩
  · exact Or.inr ⟨_, z, hz⟩

/-- The locations of the block of a location which is not a `CNOT` are that location on the data
qubits. -/
theorem rconv_kind_of_not_cx (A : QSpec Q n Out) (rt : Routes Q R K) {j : Fin (n + 2)}
    (hc : ¬∃ x y, A.kind j = .cx x y) (t : Fin (A.rblockI rt j.succ).length) :
    (A.rconv rt).kind (A.rEq rt ⟨j.succ, t⟩) =
      conv (fun q => ((q, none) : LQ Q R)) lres (A.kind j).op := by
  have hmem := A.rconv_kind_mem_succ rt j t
  rw [rblock_of_not_cx rt hc] at hmem
  exact List.mem_singleton.1 hmem

/-- **The instrument selected at a location of the block of `j`** depends on the memory only
through the instrument selected at `j`. -/
theorem gate_rEq_congr (A : QSpec Q n Out) (rt : Routes Q R K) {j : Fin (n + 2)}
    (t : Fin (A.rblockI rt j.succ).length) {m₁ m₂ : LQ Q R → F2}
    (h : A.circuit.gate j (lres m₁) = A.circuit.gate j (lres m₂)) :
    (A.rconv rt).circuit.gate (A.rEq rt ⟨j.succ, t⟩) m₁ =
      (A.rconv rt).circuit.gate (A.rEq rt ⟨j.succ, t⟩) m₂ := by
  by_cases hc : ∃ x y, A.kind j = .cx x y
  · have hf := (A.fixed_rEq rt t (Or.inl hc)).1
    rw [hf m₁, hf m₂]
  · have hk := A.rconv_kind_of_not_cx rt hc t
    have hι : Function.Injective fun q => ((q, none) : LQ Q R) :=
      fun _ _ h => congrArg Prod.fst h
    funext o
    change ((A.rconv rt).kind _).op.gate m₁ o = ((A.rconv rt).kind _).op.gate m₂ o
    rw [toO_gate hι hk m₁ o, toO_gate hι hk m₂ o]
    exact congrArg (fun g : A.circuit.O j → Matrix (Q → F2) (Q → F2) ℂ =>
      liftI (fun q => ((q, none) : LQ Q R)) (g (toO hk o))) h

open scoped Classical in
/-- **The outcome of the location `j` read from that of a location of its block.** -/
noncomputable def rcvt (A : QSpec Q n Out) (rt : Routes Q R K) (j : Fin (n + 2))
    (t : Fin (A.rblockI rt j.succ).length)
    (o : (A.rconv rt).circuit.O (A.rEq rt ⟨j.succ, t⟩)) : A.circuit.O j :=
  if h : (A.rconv rt).kind (A.rEq rt ⟨j.succ, t⟩) =
      conv (fun q => ((q, none) : LQ Q R)) lres (A.kind j).op then toO h o
  else defO (A.kind j).op

/-- The outcome read at a location of the block of a location which is not a `CNOT`. -/
theorem rcvt_of_not_cx (A : QSpec Q n Out) (rt : Routes Q R K) {j : Fin (n + 2)}
    (hc : ¬∃ x y, A.kind j = .cx x y) (t : Fin (A.rblockI rt j.succ).length)
    (o : (A.rconv rt).circuit.O (A.rEq rt ⟨j.succ, t⟩)) :
    A.rcvt rt j t o = toO (A.rconv_kind_of_not_cx rt hc t) o :=
  dite_eq_left _

/-- **The memory update at a location of the block of `j`**, on the data slots, is that of `j`
with the outcome read by `rcvt`. -/
theorem lres_upd (A : QSpec Q n Out) (rt : Routes Q R K) {j : Fin (n + 2)}
    (t : Fin (A.rblockI rt j.succ).length) (m : LQ Q R → F2)
    (o : (A.rconv rt).circuit.O (A.rEq rt ⟨j.succ, t⟩)) :
    lres ((A.rconv rt).circuit.upd (A.rEq rt ⟨j.succ, t⟩) m o) =
      A.circuit.upd j (lres m) (A.rcvt rt j t o) := by
  by_cases hc : ∃ x y, A.kind j = .cx x y
  · obtain ⟨x, y, hxy⟩ := hc
    rw [(A.fixed_rEq rt t (Or.inl ⟨x, y, hxy⟩)).2]
    exact (QK.upd_of_eq_cx hxy _ _).symm
  · have hk := A.rconv_kind_of_not_cx rt hc t
    rw [A.rcvt_of_not_cx rt hc t o]
    exact toO_upd hk (lensOK_op _) m o

omit [DecidableEq Eb] in
/-- **The input of the routed circuit, regrouped**: the input of the circuit on the data
qubits, the ancillas in `|0⟩` in the environment. -/
theorem lreg_inState_kronecker (A : QSpec Q n Out) (rt : Routes Q R K)
    (E : Matrix (LQ Q R → Eb) (LQ Q R → Eb) ℂ) :
    lreg ((A.rconv rt).circuit.inState ⊗ₖ E) = A.circuit.inState ⊗ₖ envM lzero E := by
  have hl : ∀ σ : LQ Q R → F2, lInput (R := R) A.input σ =
      A.input (lres σ) * lzv (lanes σ) := by
    intro σ
    unfold lInput
    by_cases h' : lanes σ = 0
    · rw [ite_eq_left (show ∀ (q : Q) (l : Lane R), σ (q, some l) = 0 from
        fun q l => congrFun (congrFun h' q) l), lzv, h', Pi.single_eq_same, mul_one]
    · rw [ite_eq_right (show ¬∀ (q : Q) (l : Lane R), σ (q, some l) = 0 from
        fun h'' => h' (funext fun q => funext fun l => h'' q l)), lzv,
        Pi.single_eq_of_ne h', mul_zero]
  refine lreg_kronecker (fun σ σ' => ?_) E
  change lInput A.input σ * star (lInput A.input σ') = A.input (lres σ) *
    star (A.input (lres σ')) * (lzv (lanes σ) * star (lzv (lanes σ')))
  rw [hl σ, hl σ', star_mul']
  ring

/-- **The blocks of the routed circuit, in order**: the locations of the block `i` are
`rEq ⟨i, t⟩`. -/
theorem filter_rEq (A : QSpec Q n Out) (rt : Routes Q R K) (i : Fin (n + 3)) :
    ((List.finRange (A.rn rt + 2)).filter fun y => ((A.rEq rt).symm y).1.val = i.val) =
      (List.finRange (A.rblockI rt i).length).map fun t => A.rEq rt ⟨i, t⟩ := by
  have hinj : Function.Injective fun t : Fin (A.rblockI rt i).length => A.rEq rt ⟨i, t⟩ :=
    fun s t h => eq_of_heq (Sigma.mk.inj_iff.1 ((A.rEq rt).injective h)).2
  refine List.Perm.eq_of_pairwise (le := (· < ·)) (fun a b _ _ h1 h2 => absurd (h1.trans h2)
    (lt_irrefl a)) ((List.pairwise_lt_finRange _).filter _) ?_ ?_
  · rw [List.pairwise_map]
    refine (List.pairwise_lt_finRange _).imp fun {s t} hst => ?_
    exact (A.rEq_lt_iff rt).2 (Or.inr ⟨rfl, hst⟩)
  · refine (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _)
      ((List.nodup_finRange _).map hinj)).2 fun y => ?_
    simp only [List.mem_filter, List.mem_finRange, true_and, List.mem_map, decide_eq_true_eq]
    constructor
    · intro h
      obtain ⟨⟨i', t⟩, rfl⟩ := (A.rEq rt).surjective y
      rw [Equiv.symm_apply_apply] at h
      obtain rfl := Fin.ext h
      exact ⟨t, rfl⟩
    · rintro ⟨t, rfl⟩
      rw [Equiv.symm_apply_apply]

/-- **The locations of the routed circuit, applied in order**: the prefix, then the blocks
in the order of the original circuit. -/
theorem listComp_rconv {α : Type*} (A : QSpec Q n Out) (rt : Routes Q R K)
    (T : Fin (A.rn rt + 2) → α → α) :
    listComp T (List.finRange (A.rn rt + 2)) =
      listComp (fun j : Fin (n + 2) => listComp T
        ((List.finRange (A.rblockI rt j.succ).length).map fun t => A.rEq rt ⟨j.succ, t⟩))
          (List.finRange (n + 2)) ∘
        listComp T ((List.finRange (A.rblockI rt 0).length).map fun t =>
          A.rEq rt ⟨0, t⟩) := by
  rw [listComp_finRange_regroup T (fun y => ((A.rEq rt).symm y).1.val)
    (fun y => ((A.rEq rt).symm y).1.isLt) fun a b hab hba => absurd hba (not_lt.2 ?_),
    List.range_succ_eq_map, listComp_cons, ← List.map_coe_finRange_eq_range, List.map_map,
    listComp_map]
  · exact congrArg₂ (· ∘ ·) (congrArg (fun F => listComp F (List.finRange (n + 2)))
      (funext fun j => congrArg (listComp T) (filter_rEq A rt j.succ)))
      (congrArg (listComp T) (filter_rEq A rt 0))
  · have h := (A.rEq_lt_iff rt (p := (A.rEq rt).symm a) (p' := (A.rEq rt).symm b)).1
      (by rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply])
    rcases h with h | ⟨h, -⟩
    · exact Nat.le_of_lt h
    · rw [h]

section Real

variable {A : QSpec Q n Out} {rt : Routes Q R K} {F' : Finset (Fin (A.rn rt + 2))}
  (rr : (A.rconv rt).circuit.ViewLocalRealization (A.rconv rt).blk Eb F')

/-- **The location `y` of the routed circuit** with the instrument selected at the memory
`0`, as a family of Kraus operators. -/
noncomputable def rfix (y : Fin (A.rn rt + 2)) : KFam ((LQ Q R → F2) × (LQ Q R → Eb)) :=
  ⟨rr.I y, rr.op y ((A.rconv rt).circuit.gate y 0)⟩

/-- **The later locations of the block of `j`**, applied in order, as one family. -/
noncomputable def rrest (j : Fin (n + 2)) : KFam ((LQ Q R → F2) × (LQ Q R → Eb)) :=
  KFam.ofList (((List.finRange (A.rblockI rt j.succ).length).tail).map fun t =>
    rfix rr (A.rEq rt ⟨j.succ, t⟩))

/-- **The first location of the block of `j`**, with the instrument it selects at a memory
selecting `g` at `j`. -/
noncomputable def rfirst (j : Fin (n + 2)) (g : A.circuit.O j → Matrix (Q → F2) (Q → F2) ℂ) :
    KFam ((LQ Q R → F2) × (LQ Q R → Eb)) :=
  ⟨rr.I (A.rEq rt ⟨j.succ, A.rt0 rt j⟩),
    rr.op _ ((A.rconv rt).circuit.gate _ (A.lmOf R j g))⟩

/-- **The prefix**, applied in order, as one family. -/
noncomputable def rpre : KFam ((LQ Q R → F2) × (LQ Q R → Eb)) :=
  KFam.ofList ((List.finRange (A.rblockI rt 0).length).map fun t =>
    rfix rr (A.rEq rt ⟨0, t⟩))

/-- A location of the routed circuit is trace preserving. -/
theorem isTP_rfix (y : Fin (A.rn rt + 2)) : (rfix rr y).IsTP :=
  rr.tp y 0

/-- The later locations of a block are trace preserving. -/
theorem isTP_rrest (j : Fin (n + 2)) : (rrest rr j).IsTP := by
  refine KFam.isTP_ofList fun F hF => ?_
  obtain ⟨t, -, rfl⟩ := List.mem_map.1 hF
  exact isTP_rfix rr _

/-- The first location of a block is trace preserving. -/
theorem isTP_rfirst (j : Fin (n + 2)) (g : A.circuit.O j → Matrix (Q → F2) (Q → F2) ℂ) :
    (rfirst rr j g).IsTP :=
  rr.tp _ _

/-- The prefix is trace preserving. -/
theorem isTP_rpre : (rpre rr).IsTP := by
  refine KFam.isTP_ofList fun F hF => ?_
  obtain ⟨t, -, rfl⟩ := List.mem_map.1 hF
  exact isTP_rfix rr _

/-- **The prefix acts on the ancillas only.** -/
theorem isBlockLocal_rpre (k : (rpre rr).idx) :
    IsBlockLocal ((rpre rr).op k) (univ.filter fun x : LQ Q R => x.2 ≠ none) := by
  refine KFam.isBlockLocal_ofList (fun F hF k => ?_) k
  obtain ⟨t, -, rfl⟩ := List.mem_map.1 hF
  obtain ⟨q, l, hz⟩ := A.rconv_kind_zero rt t
  refine (rr.loc_local _ 0 k).mono fun x hx => ?_
  rw [QSpec.blk, hz] at hx
  simp only [QK.supp, QK.op, MemEC.QOp.supp, Finset.mem_singleton] at hx
  subst hx
  simp

/-- The environment operator of a Kraus operator of the prefix. -/
noncomputable def rpreB (k : (rpre rr).idx) : Matrix (Q → LEb R Eb) (Q → LEb R Eb) ℂ :=
  Matrix.of fun ε ε' => lreg ((rpre rr).op k) (0, ε) (0, ε')

/-- A Kraus operator of the prefix, regrouped, acts on the environment only. -/
theorem lreg_rpre (k : (rpre rr).idx) : lreg ((rpre rr).op k) = 1 ⊗ₖ rpreB rr k :=
  lreg_eq_one_kronecker (isBlockLocal_rpre rr k) fun _ hx => (mem_filter.1 hx).2

/-- **The initial environment of the blocks**: the effect of the prefix on the ancillas in `|0⟩`
and the initial environment. -/
noncomputable def renv : Matrix (Q → LEb R Eb) (Q → LEb R Eb) ℂ :=
  (KFam.mk (rpre rr).idx (rpreB rr)).app (envM lzero rr.env)

/-- **The prefix applied to the input, regrouped**: the input of the circuit, and the initial
environment of the blocks. -/
theorem lreg_rpre_app :
    lreg ((rpre rr).app ((A.rconv rt).circuit.inState ⊗ₖ rr.env)) =
      A.circuit.inState ⊗ₖ renv rr := by
  rw [lreg_app, lreg_inState_kronecker, renv, KFam.app, KFam.app, HilbertExRec.kronecker_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  change lreg ((rpre rr).op k) * _ * (lreg ((rpre rr).op k))ᴴ = _
  rw [lreg_rpre rr k, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

/-- The initial environment of the blocks is positive semidefinite. -/
theorem posSemidef_renv : (renv rr).PosSemidef :=
  KFam.posSemidef_app _ (((Matrix.posSemidef_vecMulVec_self_star _).kronecker
    rr.env_psd).submatrix _)

/-- The initial environment of the blocks has trace one. -/
theorem trace_renv : (renv rr).trace = 1 := by
  have h := congrArg Matrix.trace (lreg_rpre_app rr)
  rw [trace_lreg, KFam.trace_app (isTP_rpre rr), Matrix.trace_kronecker,
    Matrix.trace_kronecker, CMCircuit.inState_trace, CMCircuit.inState_trace, rr.env_trace,
    one_mul, one_mul] at h
  exact h.symm

omit [Fintype Eb] [DecidableEq Eb] in
/-- The locations of the block of a location outside `rbad` are outside the fault path. -/
theorem rEq_notMem_of_notMem_rbad {j : Fin (n + 2)} (hj : j ∉ A.rbad rt F')
    (t : Fin (A.rblockI rt j.succ).length) : A.rEq rt ⟨j.succ, t⟩ ∉ F' := fun h =>
  hj (mem_filter.2 ⟨mem_univ _, _, h, A.rpar_rEq_succ rt j t⟩)

/-- **The ideal routed gate, regrouped**: a Kraus operator of the block of an ideal `CNOT` from
`a` to `b` is the `CNOT` on the data qubits times an operator on the environment. -/
theorem exists_lreg_eq_cxQ {j : Fin (n + 2)} (hj : j ∉ A.rbad rt F') {a b : Q}
    (hab : A.kind j = .cx a b) (g : A.circuit.O j → Matrix (Q → F2) (Q → F2) ℂ)
    (p : (rfirst rr j g).idx × (rrest rr j).idx) :
    ∃ B, ((lmap (rrest rr j)).comp (lmap (rfirst rr j g))).op p = cxQ a b ⊗ₖ B := by
  set path := routePath rt a b with hpath
  have hL : A.rblockI rt j.succ = path.tail.map QK.prep ++ walkU ((a, none) : LQ Q R) path
      (b, none) := by
    change rblock rt (A.kind j) = _
    rw [hab]
    exact routeKs_eq_append rt a b
  have hpos : 0 < (A.rblockI rt j.succ).length := length_rblock_pos rt (A.kind j)
  have hfix := (A.fixed_rEq rt (A.rt0 rt j) (Or.inl ⟨a, b, hab⟩)).1
  have hl : rfix rr (A.rEq rt ⟨j.succ, A.rt0 rt j⟩) ::
      ((List.finRange (A.rblockI rt j.succ).length).tail.map fun t =>
        rfix rr (A.rEq rt ⟨j.succ, t⟩)) =
      (List.finRange (A.rblockI rt j.succ).length).map fun t =>
        rfix rr (A.rEq rt ⟨j.succ, t⟩) := by
    conv_rhs => rw [finRange_eq_cons_tail hpos, List.map_cons]
    rfl
  have hw := walk_ops (a := a) (b := b) hL ?_ ?_ ?_
    (fun t => rfix rr (A.rEq rt ⟨j.succ, t⟩)) ?_ ?_ hl (p.1, p.2)
  · obtain ⟨B, hB⟩ := hw
    refine ⟨B, ?_⟩
    rw [← hB]
    change lreg ((rrest rr j).op p.2) * lreg (rr.op _ _ p.1) = lreg ((rrest rr j).op p.2 *
      rr.op _ _ p.1)
    rw [map_mul, hfix]
  · intro c hc
    simp only [hpath, routePath, List.tail_cons, List.map_map, List.mem_map] at hc
    obtain ⟨i, -, rfl⟩ := hc
    exact ⟨_, by simp, rfl⟩
  · intro c hc
    simp only [walkU, List.mem_append, List.mem_flatMap, List.mem_reverse, swapKs,
      List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with ((⟨e, -, h | h | h⟩ | h) | ⟨e, -, h | h | h⟩) <;> exact ⟨_, _, h⟩
  · refine listComp_walkU _ _ (b, none) _ (nodup_routePath _ _ _) fun h => ?_
    exact A.valid j a b hab (fst_of_mem_routePath h)
  · intro t y hy k
    have h := rr.loc_local (A.rEq rt ⟨j.succ, t⟩) 0 k
    rw [QSpec.blk, A.rconv_kind rt, hy] at h
    exact h
  · intro t x y hy k
    obtain ⟨B, hB, -⟩ := rr.ideal _ (rEq_notMem_of_notMem_rbad hj t) 0
    have hk : (A.rconv rt).kind (A.rEq rt ⟨j.succ, t⟩) = .cx x y := by
      rw [A.rconv_kind rt]
      exact hy
    exact ⟨B k, (hB k).trans (congrArg (· ⊗ₖ B k) (QK.gate_eq_cxQ hk 0 _))⟩

end Real

end QSpec

end MemTower

end HilbertMB
