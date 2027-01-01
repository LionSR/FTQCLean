/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.CSS.Circuits.CSSUnfold
import FTQCLean.FT.Tower.SingleShotEngine.Ideal
import FTQCLean.FT.Tower.SingleShotEngine.FaultGate
import FTQCLean.FT.Tower.SingleShotEngine.FaultInject
import FTQCLean.FT.Tower.CSS.Inputs.Born

/-!
# The physical circuit of the single-shot engine with the pairs as inputs

In the physical circuit `SingleShotBlocks.Phys.Spec.circ` of one run of the single-shot engine,
the ancilla pairs of the teleported gates and the initial pairs are prepared on the qubits of
their blocks, in the round of their injection, by noiseless encoding networks followed by waits
carrying the residual errors of the towers. In Gottesman (`arXiv:1310.2984v3`, Sections 6–7) the
pairs are the outputs of separate circuits, the unencoding towers. This file removes the
encoding networks and the injection waits from the circuit and makes the pairs inputs.

The qubits of the block of a pair are reused by later pairs, so the circuit is first unfolded
(`CSSTower.unfoldL`): every qubit is renamed by the label of its most recent preparation. The
qubit `o` of pair `c` is then the fresh name `Spec.pairName c o`, prepared by the encoding
network of `c` and touched by nothing else before it. The encoding networks and injection waits
(the labels `Spec.isPair`) act only on these fresh names, so they may be run first
(`CSSTower.run_unfoldL_hoist`): the run of the engine is the run of the remaining locations
(`Spec.progJ`, the circuit `Spec.circJ`) from the point reached by the pairs alone
(`Spec.pairProg`).

## Main statements

* `SingleShotBlocks.Phys.Spec.filter_unfoldL_prog`: the encoding networks and injection waits
  of the unfolded program are `Spec.pairProg`, the encoding networks of the pairs on their fresh
  names, round after round.
* `SingleShotBlocks.Phys.Spec.run_prog_r_eq_progJ`: the record of a run of the program is the
  record of the run of `Spec.progJ` from the point reached by `Spec.pairProg`, for every basis,
  fault pattern and tape.
* `SingleShotBlocks.Phys.Spec.bf_pairX`, `Spec.bf_pairZ`, `Spec.pairX_of_ne`, `Spec.pairZ_of_ne`:
  that point: on the qubits of pair `c`, the point of its encoding network plus the faults of its
  injection waits; `0` elsewhere.
* `SingleShotBlocks.Phys.Spec.circJ`, `Spec.ext_record_circ`, `Spec.outcome_circ_eq`: the
  circuit without the encoding networks and injection waits, on the fresh names; the record and
  the outcome of the physical circuit are its record and outcome from the point of the pairs
  (`CSSInput.grecord`).
* `CSSTower.Circuit.withProg`: a circuit with its program replaced by a permutation of it (the
  engine read in another order, as in `Spec.frameRecP` and `Spec.towerLawP`).

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
Quantum Inf. Comput. 14, 1338–1372 (2014), `arXiv:1310.2984v3`, Sections 6–7.
-/

open Finset CSSTower CSSTower.BlockProg SingleShotBlocks.Phys

/-! ### Unfolding an encoding network -/

namespace CSSTower

section Enc

variable {R L Q' : Type} [DecidableEq R] [Fintype Q'] [DecidableEq Q']

/-- The embedding `a ↦ (e a, lp a)`: the qubit `e a` in the lifetime started by the preparation
labelled `lp a`. -/
def tagEmb (e : Q' ↪ R) (lp : Q' → L) : Q' ↪ R × Option L :=
  ⟨fun a => (e a, some (lp a)), fun _ _ h => e.injective (congrArg Prod.fst h)⟩

/-- **The unfolding of an encoding network followed by waits on its qubits** is the encoding
network and the waits on the lifetimes it starts, whatever the lifetimes before it. -/
theorem unfoldFrom_encProg_waitProg {V : LinearCode F2 Q'} (D : FTQCLean.Tower.PivotBasis V)
    (e : Q' ↪ R) (lp : Q' → L) (lc : D.pairs → L) (lw : Q' → L) (cur : R → Option L) :
    unfoldFrom cur (encProg D e lp lc ++ waitProg lw e (univ : Finset Q').toList) =
      encProg D (tagEmb e lp) lp lc ++ waitProg lw (tagEmb e lp) (univ : Finset Q').toList := by
  have hcur : ∀ a, curAfter cur ((univ : Finset Q').toList.map fun a => (lp a, Op.prep (e a)))
      (e a) = some (lp a) :=
    fun a => curAfter_map_prep lp e.injective (nodup_toList _) cur (mem_toList.2 (mem_univ a))
  have hnp : ∀ x ∈ cnotProg lc (fun pr => e pr.val.1) (fun pr => e pr.val.2)
      (fun pr => e.injective.ne (FTQCLean.Tower.PivotBasis.fst_ne_snd D pr.property))
      (univ : Finset D.pairs).toList ++ waitProg lw e (univ : Finset Q').toList,
      ∀ q, x.2 ≠ .prep q := by
    intro x hx q
    rcases List.mem_append.1 hx with hx | hx <;> obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx <;>
      simp
  rw [encProg, encProg, List.append_assoc, List.append_assoc, unfoldFrom_append]
  rw [(unfoldFrom_of_noPrep hnp _).1]
  simp only [prepProg, cnotProg, waitProg]
  rw [unfoldFrom_map_prep, List.map_append, List.map_map, List.map_map]
  congr 2
  · refine List.map_congr_left fun pr _ => ?_
    simp only [Function.comp_apply, Op.tagged, hcur]
    rfl
  · refine List.map_congr_left fun a _ => ?_
    simp only [Function.comp_apply, Op.tagged, hcur]
    rfl

end Enc

namespace Circuit

variable {Out : Type}

/-- **A circuit with a permuted program**: the circuit `C` with its program replaced by a
permutation `P` of it; qubits, labels, bases and read-out unchanged. -/
abbrev withProg (C : Circuit Out) (P : List (C.L × Op C.Q)) (h : C.prog.Perm P) : Circuit Out where
  Q := C.Q
  L := C.L
  prog := P
  nodup := (h.map Prod.fst).nodup_iff.1 C.nodup
  complete l := (h.map Prod.fst).mem_iff.1 (C.complete l)
  basis := C.basis
  readout := C.readout

end Circuit

end CSSTower

namespace SingleShotBlocks.Phys.Spec

variable {B T Nt Ni : ℕ} {Q CX CZ : Type} [Fintype Q] [DecidableEq Q]
  (E : Spec B T Nt Ni Q CX CZ)

/-! ### The pairs on fresh names -/

/-- **The labels of the pairs**: the preparations and `CNOT`s of the encoding networks and the
injection waits. -/
def isPair : E.Lab → Bool
  | .inr (.inl _) => true
  | .inr (.inr (.inl _)) => true
  | .inr (.inr (.inr (.inl _))) => true
  | _ => false

/-- The names of the qubits of the unfolded circuit: a qubit and the label of the preparation
that started its current lifetime. -/
abbrev Name : Type := Qubit B T Q CX CZ × Option E.Lab

/-- **The fresh name of qubit `o` of pair `c`**: its qubit in the lifetime started by its
preparation in the encoding network of `c`. -/
def pairName (c : Fin (Nt + Ni)) : Q ⊕ Q ↪ E.Name :=
  tagEmb (E.pairEmb c) (E.lEP c)

/-- The encoding network of pair `c` and its injection waits, on the fresh names of `c`. -/
noncomputable def pairSegJ (c : Fin (Nt + Ni)) : List (E.Lab × Op E.Name) :=
  encProg (E.enc c) (E.pairName c) (E.lEP c) (fun pr => E.lEC c pr.val) ++
    waitProg (E.lI c) (E.pairName c) (univ : Finset (Q ⊕ Q)).toList

/-- The encoding networks and injection waits of the pairs injected in round `t`, on their fresh
names. -/
noncomputable def injSegJ (t : Fin T) : List (E.Lab × Op E.Name) :=
  (List.finRange (Nt + Ni)).flatMap fun c => if E.pairRound c = t then E.pairSegJ c else []

/-- **The pairs**: the encoding networks and injection waits of all pairs, on their fresh names,
round after round. -/
noncomputable def pairProg : List (E.Lab × Op E.Name) :=
  (List.range T).flatMap fun t => if h : t < T then E.injSegJ ⟨t, h⟩ else []

variable [Fintype CX] [DecidableEq CX] [Fintype CZ] [DecidableEq CZ] {Out : Type}

/-- **The engine without the pairs**: the unfolded program without the encoding networks and
injection waits. -/
noncomputable def progJ : List (E.Lab × Op E.Name) :=
  (unfoldL E.prog).filter fun x => !E.isPair x.1

variable {E}

omit [Fintype CX] [DecidableEq CX] [Fintype CZ] [DecidableEq CZ] in
theorem isPair_of_mem_injSeg {t : Fin T} {x : E.Lab × Op (Qubit B T Q CX CZ)}
    (hx : x ∈ E.injSeg t) : E.isPair x.1 = true := by
  obtain ⟨c, -, ⟨o, ho⟩ | ⟨pr, ho⟩ | ⟨o, ho⟩⟩ := fst_injSeg hx <;> rw [ho] <;> rfl

omit [DecidableEq CX] [DecidableEq CZ] in
/-- The labels of a round outside its injections are not labels of the pairs. -/
theorem isPair_of_mem_roundProg {t : Fin T} {x : E.Lab × Op (Qubit B T Q CX CZ)}
    (hx : x ∈ E.readSeg t ∨ x ∈ E.cnotSeg t ∨ x ∈ E.linkSeg t ∨ x ∈ E.gwaitSeg t ∨
      x ∈ E.extSeg t) :
    E.isPair x.1 = false := by
  rcases hx with hx | hx | hx | hx | hx
  · obtain ⟨i, q, -, hq⟩ := fst_readSeg hx
    rw [hq]
    rfl
  · obtain ⟨k, q, -, hq⟩ := fst_cnotSeg hx
    rw [hq]
    rfl
  · obtain ⟨k, e, q, -, hq⟩ := fst_linkSeg hx
    rw [hq]
    rfl
  · obtain ⟨i, q, -, -, -, hq⟩ := fst_gwaitSeg hx
    rw [hq]
    rfl
  · obtain ⟨i, -, ⟨q, J, -, hq⟩ | ⟨a, j, hq⟩⟩ := fst_extSeg hx <;> rw [hq] <;> rfl

variable (E)

omit [Fintype CX] [Fintype CZ] in
theorem filter_unfoldFrom_injSeg (t : Fin T) (cur : Qubit B T Q CX CZ → Option E.Lab) :
    (unfoldFrom cur (E.injSeg t)).filter (fun x => E.isPair x.1) = E.injSegJ t := by
  refine filter_unfoldFrom_flatMap _ _ _ (fun c cur => ?_) _ cur
  split_ifs
  · rw [filter_unfoldFrom_eq_self _ (fun x hx => ?_), unfoldFrom_encProg_waitProg]
    · rfl
    · rcases List.mem_append.1 hx with hx | hx
      · rcases List.mem_append.1 hx with hx | hx <;>
          obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx <;> rfl
      · obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx
        rfl
  · rfl

theorem filter_unfoldFrom_roundProg (t : Fin T) (cur : Qubit B T Q CX CZ → Option E.Lab) :
    (unfoldFrom cur (E.roundProg t)).filter (fun x => E.isPair x.1) = E.injSegJ t := by
  simp only [roundProg, filter_unfoldFrom_append, filter_unfoldFrom_injSeg]
  rw [filter_unfoldFrom_eq_nil _ fun x hx => isPair_of_mem_roundProg (Or.inl hx),
    filter_unfoldFrom_eq_nil _ fun x hx => isPair_of_mem_roundProg (Or.inr (Or.inl hx)),
    filter_unfoldFrom_eq_nil _ fun x hx => isPair_of_mem_roundProg (Or.inr (Or.inr (Or.inl hx))),
    filter_unfoldFrom_eq_nil _ fun x hx =>
      isPair_of_mem_roundProg (Or.inr (Or.inr (Or.inr (Or.inl hx)))),
    filter_unfoldFrom_eq_nil _ fun x hx =>
      isPair_of_mem_roundProg (Or.inr (Or.inr (Or.inr (Or.inr hx))))]
  simp

/-- **The pairs of the unfolded program**: its encoding networks and injection waits are those
of `Spec.pairProg`, on the fresh names of the pairs. -/
theorem filter_unfoldL_prog :
    (unfoldL E.prog).filter (fun x => E.isPair x.1) = E.pairProg := by
  rw [unfoldL, prog, filter_unfoldFrom_append, filter_unfoldFrom_append,
    filter_unfoldFrom_eq_nil (P := E.initSeg) _ fun x hx => ?_,
    filter_unfoldFrom_eq_nil (P := E.finalSeg) _ fun x hx => ?_,
    roundsUpTo, filter_unfoldFrom_flatMap _ _
      (fun t => if h : t < T then E.injSegJ ⟨t, h⟩ else []) (fun t cur => ?_)]
  · simp [pairProg]
  · split_ifs
    · exact E.filter_unfoldFrom_roundProg _ cur
    · rfl
  · obtain ⟨i, -, hq⟩ := List.mem_flatMap.1 hx
    split_ifs at hq
    · obtain ⟨q, -, rfl⟩ := List.mem_map.1 hq
      rfl
    · simp at hq
  · obtain ⟨iq, -, rfl⟩ := List.mem_map.1 hx
    rfl

/-- **The pairs act on fresh lifetimes**: every encoding network prepares the qubits of its pair
before acting on them, and its injection waits follow it. -/
theorem freshOK_prog (fr : Qubit B T Q CX CZ → Bool) : FreshOK E.isPair fr E.prog := by
  have hnp : ∀ (P : List (E.Lab × Op (Qubit B T Q CX CZ))),
      (∀ x ∈ P, E.isPair x.1 = false) → ∀ fr, FreshOK E.isPair fr P :=
    fun P h fr => freshOK_of_forall _ fr h
  have hinj : ∀ t : Fin T, ∀ fr, FreshOK E.isPair fr (E.injSeg t) := by
    intro t
    refine freshOK_flatMap_of_forall _ fun c _ fr => ?_
    split_ifs
    · rw [encProg, List.append_assoc]
      refine freshOK_prep_append _ (fun x hx => ?_) (fun x hx => ?_) fr
      · obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx
        exact ⟨rfl, _, rfl⟩
      · rcases List.mem_append.1 hx with hx | hx <;> obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx
        · refine ⟨rfl, trivial, fun q => by simp, fun q hq => ?_⟩
          simp only [Op.supp, List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl <;>
            exact ⟨_, List.mem_map.2 ⟨_, mem_toList.2 (mem_univ _), rfl⟩, rfl⟩
        · refine ⟨rfl, trivial, fun q => by simp, fun q hq => ?_⟩
          simp only [Op.supp, List.mem_singleton] at hq
          subst hq
          exact ⟨_, List.mem_map.2 ⟨a, mem_toList.2 (mem_univ _), rfl⟩, rfl⟩
    · trivial
  refine freshOK_append_of_forall _ (freshOK_append_of_forall _ (hnp _ fun x hx => ?_)
    (freshOK_flatMap_of_forall _ fun t _ fr => ?_)) (hnp _ fun x hx => ?_) fr
  · obtain ⟨iq, -, rfl⟩ := List.mem_map.1 hx
    rfl
  · split_ifs
    · refine freshOK_append_of_forall _ (freshOK_append_of_forall _ (freshOK_append_of_forall _
        (freshOK_append_of_forall _ (freshOK_append_of_forall _ (hnp _ fun x hx => ?_)
        (hinj _)) (hnp _ fun x hx => ?_)) (hnp _ fun x hx => ?_)) (hnp _ fun x hx => ?_))
        (hnp _ fun x hx => ?_) fr
      · exact isPair_of_mem_roundProg (Or.inl hx)
      · exact isPair_of_mem_roundProg (Or.inr (Or.inl hx))
      · exact isPair_of_mem_roundProg (Or.inr (Or.inr (Or.inl hx)))
      · exact isPair_of_mem_roundProg (Or.inr (Or.inr (Or.inr (Or.inl hx))))
      · exact isPair_of_mem_roundProg (Or.inr (Or.inr (Or.inr (Or.inr hx))))
    · trivial
  · obtain ⟨i, -, hq⟩ := List.mem_flatMap.1 hx
    split_ifs at hq
    · obtain ⟨q, -, rfl⟩ := List.mem_map.1 hq
      rfl
    · simp at hq

/-! ### The record of the engine from the point of the pairs -/

/-- The names have decidable equality. -/
instance instDecidableEqName : DecidableEq E.Name :=
  letI : DecidableEq (Qubit B T Q CX CZ) := inferInstance
  letI : DecidableEq E.Lab := E.instDecidableEqLab
  inferInstanceAs (DecidableEq (Qubit B T Q CX CZ × Option E.Lab))

/-- **The record of a run of the engine is the record of the run of `Spec.progJ` from the point
reached by the pairs alone**, for every basis, fault pattern and tape. -/
theorem run_prog_r_eq_progJ (β : E.Lab → Bool) (F : E.Lab → PF) (ω : E.Lab → Bool) :
    (run β E.prog F ω 0).r = (run β E.progJ F ω (run β E.pairProg F ω 0)).r := by
  rw [run_r_eq_filter E.isPair E.nodup_prog (E.freshOK_prog fun _ => false) β F ω 0, liftSt_zero,
    filter_unfoldL_prog]
  rfl

omit [Fintype CX] [Fintype CZ] in
/-- The pairs write no record. -/
theorem run_pairProg_r (β : E.Lab → Bool) (F : E.Lab → PF) (ω : E.Lab → Bool)
    (s : PSt E.Name E.Lab) : (run β E.pairProg F ω s).r = s.r := by
  refine CSSLine.run_r_of_noMeas β F ω s fun x hx => ?_
  obtain ⟨t, -, hx⟩ := List.mem_flatMap.1 hx
  split_ifs at hx
  · obtain ⟨c, -, hx⟩ := List.mem_flatMap.1 hx
    split_ifs at hx
    · rcases List.mem_append.1 hx with hx | hx
      · rcases List.mem_append.1 hx with hx | hx <;>
          obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx <;> trivial
      · obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx
        trivial
    · simp at hx
  · simp at hx

/-- **The X picture of the point of the pairs**: the bits reached by the encoding networks and
injection waits, with the faults `F` and the tape `ω`. -/
noncomputable def pairX (F : E.Lab → Fault) (ω : E.Lab → Bool) : E.Name → Bool :=
  (run E.basis E.pairProg (fun l => (F l).1) ω 0).v

/-- **The Z picture of the point of the pairs.** -/
noncomputable def pairZ (F : E.Lab → Fault) (ω : E.Lab → Bool) : E.Name → Bool :=
  (run (fun l => !E.basis l) E.pairProg (fun l => (F l).2) ω 0).v

omit [Fintype CX] [DecidableEq CX] [Fintype CZ] [DecidableEq CZ] in
theorem pairName_apply (c : Fin (Nt + Ni)) (o : Q ⊕ Q) :
    E.pairName c o = (E.pairEmb c o, some (E.lEP c o)) := rfl

omit [Fintype CX] [DecidableEq CX] [Fintype CZ] [DecidableEq CZ] in
/-- Fresh names of distinct pairs are distinct. -/
theorem eq_of_pairName_eq {c c' : Fin (Nt + Ni)} {o o' : Q ⊕ Q}
    (h : E.pairName c o = E.pairName c' o') : c = c' ∧ o = o' := by
  have h2 := congrArg Prod.snd h
  simp only [pairName_apply, Option.some.injEq, lEP, Sum.inr.injEq, Sum.inl.injEq,
    Prod.mk.injEq] at h2
  exact h2

omit [Fintype CX] [DecidableEq CX] [Fintype CZ] [DecidableEq CZ] in
/-- The encoding network and the injection waits of pair `c` act on its fresh names. -/
theorem supp_pairSegJ {c : Fin (Nt + Ni)} {x : E.Lab × Op E.Name} (hx : x ∈ E.pairSegJ c)
    {n : E.Name} (hn : n ∈ x.2.supp) : ∃ o, n = E.pairName c o := by
  rcases List.mem_append.1 hx with hx | hx
  · rcases List.mem_append.1 hx with hx | hx <;> obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx
    · simp only [Op.supp, List.mem_singleton] at hn
      exact ⟨a, hn⟩
    · simp only [Op.supp, List.mem_cons, List.not_mem_nil, or_false] at hn
      rcases hn with rfl | rfl
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
  · obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx
    simp only [Op.supp, List.mem_singleton] at hn
    exact ⟨a, hn⟩

omit [Fintype CX] [DecidableEq CX] [Fintype CZ] [DecidableEq CZ] in
/-- The pairs act on their fresh names only. -/
theorem supp_pairProg {x : E.Lab × Op E.Name} (hx : x ∈ E.pairProg) {n : E.Name}
    (hn : n ∈ x.2.supp) : ∃ c o, n = E.pairName c o := by
  obtain ⟨t, -, hx⟩ := List.mem_flatMap.1 hx
  split_ifs at hx
  · obtain ⟨c, -, hx⟩ := List.mem_flatMap.1 hx
    split_ifs at hx
    · obtain ⟨o, ho⟩ := E.supp_pairSegJ hx hn
      exact ⟨c, o, ho⟩
    · simp at hx
  · simp at hx

omit [Fintype CX] [Fintype CZ] in
/-- **The pairs run alone on the fresh names of pair `c`**: there they act as the encoding
network and the injection waits of `c`. -/
theorem run_pairProg_v (β : E.Lab → Bool) (F : E.Lab → PF) (ω : E.Lab → Bool)
    (s : PSt E.Name E.Lab) (c : Fin (Nt + Ni)) (o : Q ⊕ Q) :
    (run β E.pairProg F ω s).v (E.pairName c o) = (run β (E.pairSegJ c) F ω s).v
      (E.pairName c o) := by
  have ht := E.pairRound_lt c
  rw [pairProg, run_flatMap_v_local (U := fun t => {n | ∃ c o, E.pairRound c = t ∧
      n = E.pairName c o}) ?_ ?_ List.nodup_range s (List.mem_range.2 ht) _ ⟨c, o, rfl, rfl⟩,
    dite_eq_left ht, injSegJ, run_flatMap_v_local (U := fun c => Set.range (E.pairName c)) ?_ ?_
      (List.nodup_finRange _) s (List.mem_finRange c) _ ⟨o, rfl⟩, ite_eq_left rfl]
  · intro c' x hx n hn
    split_ifs at hx
    · obtain ⟨o', ho'⟩ := E.supp_pairSegJ hx hn
      exact ⟨o', ho'.symm⟩
    · simp at hx
  · rintro a b hab n ⟨o₁, rfl⟩ ⟨o₂, h⟩
    exact hab (E.eq_of_pairName_eq h).1.symm
  · intro t x hx n hn
    split_ifs at hx with h
    · obtain ⟨c', -, hx⟩ := List.mem_flatMap.1 hx
      split_ifs at hx with h'
      · obtain ⟨o', ho'⟩ := E.supp_pairSegJ hx hn
        exact ⟨c', o', h', ho'⟩
      · simp at hx
    · simp at hx
  · rintro a b hab n ⟨c₁, o₁, h₁, rfl⟩ ⟨c₂, o₂, h₂, h⟩
    obtain ⟨rfl, -⟩ := E.eq_of_pairName_eq h
    exact hab (h₁.symm.trans h₂)

omit [Fintype CX] [Fintype CZ] in
/-- **The point of the pairs outside the fresh names of the pairs is `0`.** -/
theorem run_pairProg_v_of_ne (β : E.Lab → Bool) (F : E.Lab → PF) (ω : E.Lab → Bool)
    (s : PSt E.Name E.Lab) {n : E.Name} (hn : ∀ c o, n ≠ E.pairName c o) :
    (run β E.pairProg F ω s).v n = s.v n :=
  BlockProg.run_v_of_notMem _ _ _ _ _ fun x hx hnx => by
    obtain ⟨c, o, rfl⟩ := E.supp_pairProg hx hnx
    exact hn c o rfl

omit [Fintype CX] [Fintype CZ] in
theorem pairX_of_ne (F : E.Lab → Fault) (ω : E.Lab → Bool) {n : E.Name}
    (hn : ∀ c o, n ≠ E.pairName c o) : E.pairX F ω n = false :=
  E.run_pairProg_v_of_ne _ _ _ 0 hn

omit [Fintype CX] [Fintype CZ] in
theorem pairZ_of_ne (F : E.Lab → Fault) (ω : E.Lab → Bool) {n : E.Name}
    (hn : ∀ c o, n ≠ E.pairName c o) : E.pairZ F ω n = false :=
  E.run_pairProg_v_of_ne _ _ _ 0 hn

omit [Fintype CX] [Fintype CZ] in
/-- **The X picture of the point of pair `c`**: the `X` part of the point of its encoding network
plus the `X` faults of its injection waits (Gottesman `arXiv:1310.2984v3`, §7: the pairs come
with the residual errors of their towers). -/
theorem bf_pairX {F : E.Lab → Fault} (hF : E.EncFree F) (ω : E.Lab → Bool)
    (c : Fin (Nt + Ni)) (o : Q ⊕ Q) :
    F2.ofBool (E.pairX F ω (E.pairName c o)) = Symp.x (E.pairPt ω c) o + F2.ofBool (F (E.lI c
      o)).1.1.1 := by
  rw [pairX, E.run_pairProg_v, pairSegJ, run_append,
    bf_run_waitProg (E.pairName c).injective (nodup_toList _) _ (mem_toList.2 (mem_univ o)),
    run_congr (F' := 0) (ω' := ω) (fun x hx => ⟨rfl, ?_, rfl⟩)]
  · have h := toF_run_encProg_x (E.enc c) E.basis ω (e := E.pairName c) (E.encBasis c) 0 o
    rw [toF_apply] at h
    rw [h]
    rfl
  · rcases List.mem_append.1 hx with hx | hx <;> obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx
    · simp [hF.1]
    · simp [hF.2]

omit [Fintype CX] [Fintype CZ] in
/-- **The Z picture of the point of pair `c`**: the `Z` part of the point of its encoding network
plus the `Z` faults of its injection waits. -/
theorem bf_pairZ {F : E.Lab → Fault} (hF : E.EncFree F) (ω : E.Lab → Bool)
    (c : Fin (Nt + Ni)) (o : Q ⊕ Q) :
    F2.ofBool (E.pairZ F ω (E.pairName c o)) = Symp.z (E.pairPt ω c) o + F2.ofBool (F (E.lI c
      o)).2.1.1 := by
  rw [pairZ, E.run_pairProg_v, pairSegJ, run_append,
    bf_run_waitProg (E.pairName c).injective (nodup_toList _) _ (mem_toList.2 (mem_univ o)),
    run_congr (F' := 0) (ω' := ω) (fun x hx => ⟨rfl, ?_, rfl⟩)]
  · have h := toF_run_encProg_z (E.enc c) E.basis ω (e := E.pairName c) (E.encBasis c) 0 o
    rw [toF_apply] at h
    rw [h]
    rfl
  · rcases List.mem_append.1 hx with hx | hx <;> obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx
    · simp [hF.1]
    · simp [hF.2]

/-! ### The circuit with the pairs as inputs -/

/-- **The labels of the engine without the pairs**: the labels occurring in `Spec.progJ`. -/
noncomputable def labsJ : Finset E.Lab :=
  (E.progJ.map Prod.fst).toFinset

theorem mem_labsJ {y : E.Lab × Op E.Name} (hy : y ∈ E.progJ) : y.1 ∈ E.labsJ :=
  List.mem_toFinset.2 (List.mem_map_of_mem hy)

/-- The program `Spec.progJ` on the labels of the circuit. -/
noncomputable def circProgJ : List (E.labsJ × Op E.Name) :=
  E.progJ.pmap (fun y (h : y.1 ∈ E.labsJ) => ((⟨y.1, h⟩ : E.labsJ), y.2)) fun _ => E.mem_labsJ

theorem nodup_progJ : (E.progJ.map Prod.fst).Nodup := by
  refine List.Sublist.nodup ?_ (nodup_unfoldL E.nodup_prog)
  exact List.Sublist.map _ List.filter_sublist

theorem labsJ_subset {l : E.Lab} (hl : l ∈ E.labsJ) : l ∈ E.labs := by
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hl)
  obtain ⟨x, hx, g, rfl⟩ := mem_unfoldL (List.mem_filter.1 hy).1
  exact E.mem_labs hx

/-- **The engine with the pairs as inputs** (Gottesman `arXiv:1310.2984v3`, Sections 6–7), with
the classical read-out `rdo` of the record on all labels: the CSS circuit on the names of the
unfolded engine with the program `Spec.progJ` (the engine without the encoding networks and
injection waits of the pairs) and the bases `Spec.basis`. The fresh names `Spec.pairName c o` of
the pairs are never prepared: they are the inputs. -/
noncomputable def circJ (rdo : (E.Lab → Bool) → Out) : Circuit Out where
  Q := E.Name
  L := E.labsJ
  prog := E.circProgJ
  nodup := by
    refine List.Nodup.of_map Subtype.val ?_
    rw [List.map_map]
    convert E.nodup_progJ using 1
    simp [circProgJ, List.map_pmap]
  complete l := by
    obtain ⟨y, hy, hyl⟩ := List.mem_map.mp (List.mem_toFinset.mp l.property)
    refine List.mem_map.mpr ⟨(l, y.2), List.mem_pmap.mpr ⟨y, hy, ?_⟩, rfl⟩
    congr 1
    exact Subtype.ext hyl
  basis l := E.basis l.val
  readout r := rdo (CSSLine.ext r)

/-- **The run of `Spec.circJ` is the run of `Spec.progJ`**, read on the labels of the circuit,
from an initial point with an empty record. -/
theorem run_circProgJ_r (β : E.Lab → Bool) (F : E.Lab → PF) (ω : E.Lab → Bool)
    (x₀ : E.Name → Bool) (l : E.labsJ) :
    (run (fun l : E.labsJ => β l.val) E.circProgJ (fun l => F l.val) (fun l => ω l.val)
      ⟨x₀, 0⟩).r l =
      (run β E.progJ F ω ⟨x₀, 0⟩).r l.val := by
  have h := CSSLine.relS_run_pmap (fun l : E.labsJ => β l.val) (fun l => F l.val) (fun l => ω l.val)
    E.progJ (fun _ => E.mem_labsJ) (s := ⟨x₀, 0⟩) (s₀ := ⟨x₀, 0⟩)
    ⟨rfl, fun _ => rfl⟩
  refine (h.2 l).trans ?_
  exact congrArg (fun s : PSt E.Name E.Lab => s.r l.val) (run_congr (fun x hx =>
    ⟨by simp [CSSLine.ext, E.mem_labsJ hx], by simp [CSSLine.ext, E.mem_labsJ hx],
      by simp [CSSLine.ext, E.mem_labsJ hx]⟩) _)

/-- The run of the physical program read through the circuit `Spec.circ`, with faults and tape on
all labels. -/
theorem record_circ_eq (rdo : (E.Lab → Bool) → Out) (F : E.Lab → Fault) (ω : E.Lab → Bool)
    (l : (E.circ rdo).L) : (E.circ rdo).record (fun l => F l.val) (fun l => ω l.val) l =
      if E.basis l.val then (run (fun l => !E.basis l) E.prog (fun l => (F l).2) ω 0).r l.val
      else (run E.basis E.prog (fun l => (F l).1) ω 0).r l.val := by
  rw [record_circ]
  refine if_congr Iff.rfl ?_ ?_ <;>
    exact congrArg (fun s : PSt (Qubit B T Q CX CZ) E.Lab => s.r l.val)
      (run_congr (fun x hx => ⟨rfl, by simp [CSSLine.ext, E.mem_labs hx],
        by simp [CSSLine.ext, E.mem_labs hx]⟩) _)

/-- **The record of the physical circuit is the record of the engine with the pairs as inputs**
(`Spec.circJ`) run from the point of the pairs (`Spec.pairX`, `Spec.pairZ`), for every fault
pattern `F` and tape `ω` on all labels; the cells of the labels of the pairs read `false` on
both sides. -/
theorem ext_record_circ (rdo : (E.Lab → Bool) → Out) (F : E.Lab → Fault)
    (ω : E.Lab → Bool) :
    CSSLine.ext ((E.circ rdo).record (fun l => F l.val) (fun l => ω l.val)) =
      CSSLine.ext (CSSInput.grecord (E.circJ rdo) (E.pairX F ω) (E.pairZ F ω)
        (fun l => F l.val) (fun l => ω l.val)) := by
  have hpt : ∀ (b : E.Lab → Bool) (G : E.Lab → PF),
      run b E.pairProg G ω 0 = ⟨(run b E.pairProg G ω 0).v, 0⟩ :=
    fun b G => PSt.ext rfl (E.run_pairProg_r b G ω 0)
  have hJ : ∀ (b : E.Lab → Bool) (G : E.Lab → PF) (l : E.Lab),
      (run b E.prog G ω 0).r l = (run b E.progJ G ω ⟨(run b E.pairProg G ω 0).v, 0⟩).r l :=
    fun b G l => by rw [E.run_prog_r_eq_progJ b G ω, ← hpt]
  funext l
  by_cases hl : l ∈ E.labs
  · have hL : CSSLine.ext ((E.circ rdo).record (fun l => F l.val) (fun l => ω l.val)) l =
        (E.circ rdo).record (fun l => F l.val) (fun l => ω l.val) ⟨l, hl⟩ := by
      simp [CSSLine.ext, hl]
    refine hL.trans ((E.record_circ_eq rdo F ω ⟨l, hl⟩).trans ?_)
    simp only [hJ]
    by_cases hlJ : l ∈ E.labsJ
    · simp only [CSSLine.ext, hlJ, ↓reduceDIte, CSSInput.grecord, CSSInput.grec,
        CSSInput.grun]
      rw [← E.run_circProgJ_r _ _ _ _ ⟨l, hlJ⟩, ← E.run_circProgJ_r _ _ _ _ ⟨l, hlJ⟩]
      rfl
    · have hn : l ∉ E.progJ.map Prod.fst := fun h => hlJ (List.mem_toFinset.2 h)
      simp only [CSSLine.ext, hlJ, ↓reduceDIte, BlockProg.run_r_of_notMem _ _ _ _ _ hn]
      split_ifs <;> rfl
  · have hlJ : l ∉ E.labsJ := fun h => hl (E.labsJ_subset h)
    simp [CSSLine.ext, hl, hlJ]

/-- **The outcome of the physical circuit is the outcome of the engine with the pairs as
inputs**, run from the point of the pairs. -/
theorem outcome_circ_eq (rdo : (E.Lab → Bool) → Out) (F : E.Lab → Fault)
    (ω : E.Lab → Bool) :
    (E.circ rdo).outcome (fun l => F l.val) (fun l => ω l.val) =
      (E.circJ rdo).readout (CSSInput.grecord (E.circJ rdo) (E.pairX F ω) (E.pairZ F ω)
        (fun l => F l.val) (fun l => ω l.val)) := by
  change rdo _ = rdo _
  rw [ext_record_circ]

end SingleShotBlocks.Phys.Spec
