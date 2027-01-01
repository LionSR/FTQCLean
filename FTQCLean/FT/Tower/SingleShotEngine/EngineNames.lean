/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.SingleShotEngine.Clock.SchedProtocol

/-!
# The names the engine acts on

Gottesman (`arXiv:1310.2984v3`, line 113 of the source, assumption *Fresh ancilla qubits*)
introduces new physical qubits by a preparation location at any point of the computation. The
physical program of the engine (`SingleShotBlocks.Phys.Spec.prog`) reuses the data qubits of the
blocks: every block is filled by the encoding network of a pair (its preparations `Spec.lEP`) when
the pair is injected, and the unfolding (`CSSTower.unfoldL`) gives every lifetime of a qubit its
own name. Before the rounds, the program also prepares every data qubit once (`Spec.l0`); these
preparations are bookkeeping for the preparation-before-use property of the program.

This file shows that the initial preparations are inert: in the program `Spec.progJ` of the engine
with the pairs as inputs, the lifetime started by an initial preparation is touched by that
preparation only. Every other operation acts on the fresh names of the pairs (`Spec.pairName`) or
on syndrome ancillas.

## Main statements

* `CSSTower.exists_le_of_mem_supp_unfoldFrom_of_prep`: in the unfolding of a program whose
  locations on a qubit are ordered by a rank, a location acts on a lifetime of that qubit started
  no earlier (in rank) than any preparation of the qubit of smaller rank than the location: a
  later preparation of a qubit ends a lifetime.
* `SingleShotBlocks.Phys.Spec.live_of_mem_supp_prog`: a counted operation of `Spec.prog` acting on
  a data qubit of block `i` forces block `i` to be live: in round `t` for an engine cell of round
  `t`, in round `b - 1` for a read-out location at the round boundary `b` (the transversal
  measurements and the boundary waits at a boundary `b < T`, `Spec.readSeg`, and the final
  read-outs at `b = T`, `Spec.finalSeg`).
* `SingleShotBlocks.Phys.Spec.name_cases_of_mem_progJ`: every name an operation of `Spec.progJ`
  acts on is a fresh name of a pair, a syndrome ancilla, or the lifetime started by an initial
  preparation, and then the operation is that preparation.
* `SingleShotBlocks.Phys.Spec.eq_l0_of_mem_supp_progJ`: only the initial preparation acts on the
  lifetime it starts.
* `SingleShotBlocks.Phys.Spec.eq_of_mem_supp_progJ_of_fst_eq`: one operation of `Spec.progJ`
  acts on at most one lifetime of each qubit.

## Not covered

That faults at the initial preparations leave the record unchanged (this needs a statement about
runs, not about names). The second case of `Spec.name_cases_of_mem_progJ` says only that the qubit
is an ancilla; that every operation on an ancilla acts on the one lifetime started by its
preparation at the first step of its slot is `Spec.eq_ancName_of_mem_supp_progJ`
(`FTQCLean.FT.Tower.SingleShotEngine.Clock.Complete`). The initial preparations
are not physical preparations of code qubits of the source: the code qubits of a block are
prepared by the encoding network of its pair.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
Quantum Inf. Comput. 14, 1338–1372 (2014), `arXiv:1310.2984v3`, line 113 (fresh qubits are
introduced by a preparation location) and Sections 5–7.
-/

open Finset CSSTower CSSTower.BlockProg CSSTower.ExtProg SingleShotCirc SingleShotSpace

/-! ### Lifetimes ended by a later preparation -/

namespace CSSTower

variable {Q L : Type} [DecidableEq Q]

/-- **The lifetime a location of the unfolding acts on**: a location of the unfolding of `P` acts
on the lifetime `(q, o)` with `o` the current lifetime of `q` before `P`, or with `o = some l` for
a preparation of `q` labelled `l` in `P`. -/
theorem eq_cur_or_mem_of_mem_supp_unfoldFrom {P : List (L × Op Q)} {cur : Q → Option L}
    {y : L × Op (Q × Option L)} (hy : y ∈ unfoldFrom cur P) {q : Q} {o : Option L}
    (hn : (q, o) ∈ y.2.supp) : o = cur q ∨ ∃ l, o = some l ∧ (l, Op.prep q) ∈ P := by
  have hnext : ∀ (cur : Q → Option L) (x : L × Op Q),
      nextCur cur x.1 x.2 q = cur q ∨ (x.2 = Op.prep q ∧ nextCur cur x.1 x.2 q = some x.1) := by
    rintro cur ⟨l', op⟩
    cases op with
    | prep p =>
      by_cases hq : q = p
      · subst hq
        exact Or.inr ⟨rfl, by simp [nextCur]⟩
      · exact Or.inl (by simp [nextCur, Function.update_of_ne hq])
    | _ => exact Or.inl rfl
  have hmem : ∀ (x : L × Op Q) (P : List (L × Op Q)), x.2 = Op.prep q →
      (x.1, Op.prep q) ∈ x :: P := fun x P hx => by
    rw [← hx]
    exact List.mem_cons_self
  induction P generalizing cur with
  | nil => simp at hy
  | cons x P ih =>
    rcases List.mem_cons.1 hy with rfl | hy
    · simp only [Op.supp_tagged, List.mem_map, Prod.mk.injEq] at hn
      obtain ⟨q', -, rfl, rfl⟩ := hn
      rcases hnext cur x with h | ⟨hx, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨x.1, h, hmem x P hx⟩
    · rcases ih hy with h | ⟨l, h, hl⟩
      · rcases hnext cur x with h' | ⟨hx, h'⟩
        · exact Or.inl (h.trans h')
        · exact Or.inr ⟨x.1, h.trans h', hmem x P hx⟩
      · exact Or.inr ⟨l, h, List.mem_cons_of_mem _ hl⟩

/-- **A later preparation of a qubit ends a lifetime**: in the unfolding of a program `P` whose
locations acting on the qubit `q` are ordered by a rank `rk` of their labels, a location acting on
a lifetime `(q, o)` of `q` acts on a lifetime started by a preparation of rank at least that of
any preparation of `q` in `P` of rank smaller than the location. In particular no location acts on
a lifetime `(q, some l)` once a preparation of `q` of rank strictly between that of `l` and that
of the location has occurred. -/
theorem exists_le_of_mem_supp_unfoldFrom_of_prep (rk : L → ℕ) {P : List (L × Op Q)} {q : Q}
    (hP : P.Pairwise fun x y => q ∈ x.2.supp → q ∈ y.2.supp → rk x.1 ≤ rk y.1)
    {cur : Q → Option L} {y : L × Op (Q × Option L)} (hy : y ∈ unfoldFrom cur P)
    {o : Option L} (hn : (q, o) ∈ y.2.supp) {l' : L} (hl' : (l', Op.prep q) ∈ P)
    (h : rk l' < rk y.1) : ∃ l, o = some l ∧ rk l' ≤ rk l := by
  have hpq : q ∈ (Op.prep q).supp := List.mem_singleton_self q
  induction P generalizing cur with
  | nil => simp at hy
  | cons x P ih =>
    rw [List.pairwise_cons] at hP
    rcases List.mem_cons.1 hy with rfl | hy
    · exfalso
      have hqx : q ∈ x.2.supp := by
        rw [Op.supp_tagged, List.mem_map] at hn
        obtain ⟨r, hr, he⟩ := hn
        rwa [← (Prod.mk.inj he).1]
      rcases List.mem_cons.1 hl' with hx | hl'
      · subst hx
        exact lt_irrefl _ h
      · exact absurd (hP.1 _ hl' hqx hpq) (not_le.2 h)
    · rcases List.mem_cons.1 hl' with hx | hl'
      · subst hx
        rcases eq_cur_or_mem_of_mem_supp_unfoldFrom hy hn with ho | ⟨l, ho, hl⟩
        · exact ⟨l', by simpa [nextCur] using ho, le_rfl⟩
        · exact ⟨l, ho, hP.1 _ hl hpq hpq⟩
      · exact ih hP.2 hy hl'

end CSSTower

namespace SingleShotBlocks.Phys.Spec

variable {B T Nt Ni : ℕ} {Q CX CZ : Type} [Fintype Q] [DecidableEq Q]
  [Fintype CX] [DecidableEq CX] [Fintype CZ] [DecidableEq CZ]
  (E : Spec B T Nt Ni Q CX CZ)

/-! ### The order of the program inside a round -/

/-- **The order of the program inside a round**: `0` for the initial preparations, and
`4 t + k + 1` for a label of round `t` (`Spec.timeRank`) in the segment `k` of its round
(`Spec.labKind`: `0` read-out locations, that is transversal measurements and boundary waits,
`1` labels of the pairs, `2` gate step, `3` extraction). -/
def fineRank : E.Lab → ℕ
  | .inr (.inr (.inr (.inr _))) => 0
  | l => 4 * E.timeRank l + E.labKind l + 1

omit [DecidableEq CX] [DecidableEq CZ] in
/-- The order of round `t`: its read-out locations, the labels of its pairs, its gate step and its
extraction are at `4 t + 1`, `4 t + 2`, `4 t + 3` and `4 t + 4`. -/
theorem pairwise_roundProg_fineRank (t : Fin T) :
    (E.roundProg t).Pairwise (fun x y => E.fineRank x.1 ≤ E.fineRank y.1) ∧
      ∀ x ∈ E.roundProg t, 4 * t + 1 ≤ E.fineRank x.1 ∧ E.fineRank x.1 ≤ 4 * t + 4 := by
  have step : ∀ (A C : List (E.Lab × Op (Qubit B T Q CX CZ))) (r : ℕ),
      A.Pairwise (fun x y => E.fineRank x.1 ≤ E.fineRank y.1) → (∀ x ∈ A, E.fineRank x.1 ≤ r) →
      (∀ x ∈ C, E.fineRank x.1 = r) →
      (A ++ C).Pairwise (fun x y => E.fineRank x.1 ≤ E.fineRank y.1) ∧
        ∀ x ∈ A ++ C, E.fineRank x.1 ≤ r := fun A C r hA hAr hC =>
    ⟨List.pairwise_append.2 ⟨hA, List.pairwise_of_forall_mem_list fun x hx y hy => by
      rw [hC x hx, hC y hy], fun x hx y hy => by rw [hC y hy]; exact hAr x hx⟩,
      fun x hx => (List.mem_append.1 hx).elim (hAr x) fun hx => (hC x hx).le⟩
  have hR : ∀ x ∈ E.readSeg t, E.fineRank x.1 = 4 * t + 1 := fun x hx => by
    obtain ⟨i, q, -, hq⟩ := fst_readSeg hx
    rw [hq]
    rfl
  have hI : ∀ x ∈ E.injSeg t, E.fineRank x.1 = 4 * t + 2 := fun x hx => by
    obtain ⟨c, hc, ⟨o, ho⟩ | ⟨pr, ho⟩ | ⟨o, ho⟩⟩ := fst_injSeg hx <;> rw [ho] <;>
      simp [fineRank, lEP, lEC, lI, timeRank, labKind, hc]
  have hG : ∀ i q, E.fineRank (E.cellD t i q E.gateJ) = 4 * t + 3 := fun i q => by
    simp [fineRank, cellD, timeRank, labKind, gateJ]
  have hC : ∀ x ∈ E.cnotSeg t, E.fineRank x.1 = 4 * t + 3 := fun x hx => by
    obtain ⟨k, q, -, hq⟩ := fst_cnotSeg hx
    rw [hq, hG]
  have hL : ∀ x ∈ E.linkSeg t, E.fineRank x.1 = 4 * t + 3 := fun x hx => by
    obtain ⟨k, e, q, -, hq⟩ := fst_linkSeg hx
    rw [hq, hG]
  have hW : ∀ x ∈ E.gwaitSeg t, E.fineRank x.1 = 4 * t + 3 := fun x hx => by
    obtain ⟨i, q, -, -, -, hq⟩ := fst_gwaitSeg hx
    rw [hq, hG]
  have hX : ∀ x ∈ E.extSeg t, E.fineRank x.1 = 4 * t + 4 := fun x hx => by
    obtain ⟨i, -, ⟨q, J, hJ, hq⟩ | ⟨a, j, hq⟩⟩ := fst_extSeg hx <;> rw [hq]
    · simp [fineRank, cellD, timeRank, labKind, hJ.ne]
    · simp [fineRank, cellA, timeRank, labKind]
  have h1 := step [] _ _ List.Pairwise.nil (by simp) hR
  have h2 := step _ _ (4 * t + 2) h1.1 (fun x hx => (h1.2 x hx).trans (by omega)) hI
  have h3 := step _ _ (4 * t + 3) h2.1 (fun x hx => (h2.2 x hx).trans (by omega)) hC
  have h4 := step _ _ (4 * t + 3) h3.1 h3.2 hL
  have h5 := step _ _ (4 * t + 3) h4.1 h4.2 hW
  have h6 := step _ _ (4 * t + 4) h5.1 (fun x hx => (h5.2 x hx).trans (by omega)) hX
  simp only [List.nil_append] at h6
  refine ⟨h6.1, fun x hx => ⟨?_, h6.2 x hx⟩⟩
  simp only [roundProg, List.mem_append] at hx
  rcases hx with ((((hx | hx) | hx) | hx) | hx) | hx
  · rw [hR x hx]
  · rw [hI x hx]
    omega
  · rw [hC x hx]
    omega
  · rw [hL x hx]
    omega
  · rw [hW x hx]
    omega
  · rw [hX x hx]
    omega

omit [DecidableEq CX] [DecidableEq CZ] in
/-- The first `n` rounds are ordered, below `4 n`. -/
theorem pairwise_roundsUpTo_fineRank (n : ℕ) :
    (E.roundsUpTo n).Pairwise (fun x y => E.fineRank x.1 ≤ E.fineRank y.1) ∧
      ∀ x ∈ E.roundsUpTo n, E.fineRank x.1 ≤ 4 * n := by
  induction n with
  | zero => simp [roundsUpTo]
  | succ n ih =>
    rw [E.roundsUpTo_succ]
    split_ifs with h
    · have hr := E.pairwise_roundProg_fineRank ⟨n, h⟩
      refine ⟨List.pairwise_append.2 ⟨ih.1, hr.1, fun x hx y hy => ?_⟩, fun x hx => ?_⟩
      · have := ih.2 x hx
        have := (hr.2 y hy).1
        simp only at this
        omega
      · rcases List.mem_append.1 hx with hx | hx
        · have := ih.2 x hx
          omega
        · have := (hr.2 x hx).2
          simp only at this
          omega
    · simp only [List.append_nil]
      exact ⟨ih.1, fun x hx => (ih.2 x hx).trans (by omega)⟩

omit [DecidableEq CX] [DecidableEq CZ] in
/-- **The program is ordered by `Spec.fineRank`.** -/
theorem pairwise_prog_fineRank :
    E.prog.Pairwise fun x y => E.fineRank x.1 ≤ E.fineRank y.1 := by
  have hinit : ∀ x ∈ E.initSeg, E.fineRank x.1 = 0 := fun x hx => by
    obtain ⟨iq, -, rfl⟩ := List.mem_map.1 hx
    rfl
  have hfin : ∀ x ∈ E.finalSeg, E.fineRank x.1 = 4 * T + 1 := fun x hx => by
    obtain ⟨i, q, rfl⟩ := E.eq_of_mem_finalSeg hx
    simp [fineRank, lR, timeRank, labKind]
  have hr := E.pairwise_roundsUpTo_fineRank T
  refine List.pairwise_append.2 ⟨List.pairwise_append.2 ⟨List.pairwise_of_forall_mem_list
    fun x hx y hy => by rw [hinit x hx, hinit y hy], hr.1,
      fun x hx y _ => by rw [hinit x hx]; exact Nat.zero_le _⟩,
    List.pairwise_of_forall_mem_list fun x hx y hy => by rw [hfin x hx, hfin y hy],
    fun x hx y hy => ?_⟩
  rw [hfin y hy]
  rcases List.mem_append.1 hx with hx | hx
  · rw [hinit x hx]
    exact Nat.zero_le _
  · have := hr.2 x hx
    omega

/-! ### The preparations of the data qubits -/

omit [DecidableEq CX] [DecidableEq CZ] in
/-- **The preparations of a data qubit**: the initial preparation, or the preparation of a qubit
of a pair by its encoding network. -/
theorem prep_cases_of_mem_prog {l : E.Lab} {iq : Fin B × Q}
    (h : (l, Op.prep (.inl iq)) ∈ E.prog) :
    l = E.l0 iq ∨ ∃ c o, l = E.lEP c o ∧ E.pairEmb c o = .inl iq := by
  rcases List.mem_append.1 h with h | h
  · rcases List.mem_append.1 h with h | h
    · obtain ⟨iq', -, he⟩ := List.mem_map.1 h
      simp only [Prod.mk.injEq, Op.prep.injEq, Sum.inl.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact Or.inl rfl
    · obtain ⟨t, -, h⟩ := List.mem_flatMap.1 h
      split_ifs at h with ht
      · simp only [roundProg, List.mem_append] at h
        rcases h with ((((h | h) | h) | h) | h) | h
        · obtain ⟨i, q, ⟨-, he⟩ | ⟨-, he⟩⟩ := E.mem_readSeg h <;> simp at he
        · simp only [injSeg, List.mem_flatMap, List.mem_finRange, true_and] at h
          obtain ⟨c, h⟩ := h
          split_ifs at h
          · simp only [encProg, prepProg, cnotProg, waitProg, List.mem_append, List.mem_map,
              Prod.mk.injEq] at h
            rcases h with (⟨o, -, rfl, he⟩ | ⟨pr, -, -, he⟩) | ⟨o, -, -, he⟩
            · exact Or.inr ⟨c, o, rfl, Op.prep.inj he⟩
            · cases he
            · cases he
          · simp at h
        · obtain ⟨k, q, -, -, hs⟩ := E.eq_of_mem_cnotSeg h
          simp [Op.supp] at hs
        · obtain ⟨k, e, q, -, -, hs⟩ := E.eq_of_mem_linkSeg h
          simp [Op.supp] at hs
        · simp only [gwaitSeg, List.mem_flatMap, List.mem_finRange, true_and] at h
          obtain ⟨i, h⟩ := h
          split_ifs at h
          · obtain ⟨q, -, he⟩ := List.mem_map.1 h
            simp at he
          · simp at h
        · obtain ⟨i, -, h⟩ := List.mem_flatMap.1 h
          split_ifs at h
          · rw [extBlk, List.mem_append, List.mem_append] at h
            rcases h with (h | h) | h
            · obtain ⟨J, -, h⟩ := List.mem_flatMap.1 h
              obtain ⟨q, hJ, he⟩ := E.eq_of_mem_idleStep h
              simp at he
            · obtain ⟨j, -, hj⟩ := mem_progUpTo _ _ _ _ h
              rcases mem_layer _ _ _ _ hj with ⟨a, q, -, -, he⟩ | ⟨a, -, he⟩ | ⟨q, -, he⟩
              · simp at he
              · have hs := congrArg Op.supp (Prod.mk.inj he).2
                rw [supp_ancOp] at hs
                simp [Op.supp, slotQubits] at hs
              · simp at he
            · obtain ⟨J, -, h⟩ := List.mem_flatMap.1 h
              obtain ⟨q, hJ, he⟩ := E.eq_of_mem_idleStep h
              simp at he
          · simp at h
      · simp at h
  · obtain ⟨i, q, he⟩ := E.eq_of_mem_finalSeg h
    simp at he

omit [DecidableEq CX] [DecidableEq CZ] in
/-- The encoding network of pair `c` prepares its qubit `o`. -/
theorem lEP_prep_mem_prog (c : Fin (Nt + Ni)) (o : Q ⊕ Q) :
    (E.lEP c o, Op.prep (E.pairEmb c o)) ∈ E.prog := by
  have ht := E.pairRound_lt c
  have hinj : (E.lEP c o, Op.prep (E.pairEmb c o)) ∈ E.injSeg ⟨E.pairRound c, ht⟩ := by
    refine List.mem_flatMap.2 ⟨c, List.mem_finRange c, ?_⟩
    rw [ite_eq_left rfl]
    exact List.mem_append_left _ (List.mem_append_left _
      (List.mem_map.2 ⟨o, mem_toList.2 (mem_univ o), rfl⟩))
  refine List.mem_append_left _ (List.mem_append_right _
    (List.mem_flatMap.2 ⟨E.pairRound c, List.mem_range.2 ht, ?_⟩))
  rw [dite_eq_left ht]
  simp only [roundProg, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hinj))))

omit [Fintype CX] [DecidableEq CX] [Fintype CZ] [DecidableEq CZ] in
/-- **A live block holds a pair injected earlier**: every data qubit of a block live in round `t`
is a qubit of a pair injected in a round no later than `t`. -/
theorem exists_pair_of_liveN {t : ℕ} {i : Fin B} (h : E.liveN t i = true) (q : Q) :
    ∃ c o, E.pairRound c ≤ t ∧ E.pairEmb c o = .inl (i, q) := by
  obtain ⟨t', ht', c, rfl, hc⟩ := E.exists_bornAt_le h
  rcases hc with rfl | rfl
  · exact ⟨c, .inl q, ht', rfl⟩
  · exact ⟨c, .inr q, ht', rfl⟩

/-! ### Operations on the data qubits of a block need the block live -/

omit [DecidableEq CX] [DecidableEq CZ] in
/-- **A counted operation on a data qubit of a block needs the block live**: a counted operation
of `Spec.prog` (an engine cell or a read-out) acting on the data qubit `(i, q)` is an engine cell
of a round `t` in which block `i` is live, or a read-out at a round boundary `b > 0` with block `i`
live in round `b - 1`. For a transversal measurement at a boundary `b < T` (`Spec.measSeg`),
block `i` is in the transversal `CNOT` of round `b - 1`; for a boundary wait at `b < T`
(`Spec.bwSeg`), block `i` carries a code block across the boundary `b`; for a final read-out
(`b = T`, `Spec.finalSeg`), block `i` is live in the last round `T - 1`. -/
theorem live_of_mem_supp_prog {y : E.Lab × Op (Qubit B T Q CX CZ)} (hy : y ∈ E.prog)
    (hc : E.Counted y.1) {i : Fin B} {q : Q}
    (hq : (.inl (i, q) : Qubit B T Q CX CZ) ∈ y.2.supp) :
    (∃ l : EngineLoc Q (CX ⊕ CZ) B T E.S₀ E.s, y.1 = .inl (.inl l) ∧ E.liveN l.1 i = true) ∨
      ∃ r : RLoc (Fin B) Q T, y.1 = .inl (.inr r) ∧ 0 < (r.1 : ℕ) ∧
        E.liveN (r.1 - 1) i = true := by
  rcases List.mem_append.1 hy with hy | hy
  · rcases List.mem_append.1 hy with hy | hy
    · obtain ⟨iq, -, rfl⟩ := List.mem_map.1 hy
      exact absurd hc (E.not_counted_l0 iq)
    · obtain ⟨t, -, hy⟩ := List.mem_flatMap.1 hy
      split_ifs at hy with ht
      · simp only [roundProg, List.mem_append] at hy
        rcases hy with ((((hy | hy) | hy) | hy) | hy) | hy
        · obtain ⟨i', q', ⟨⟨k, hk, hkt, hi⟩, rfl⟩ | ⟨hw, rfl⟩⟩ := E.mem_readSeg hy
          swap
          · simp only [Op.supp, List.mem_singleton, Sum.inl.injEq, Prod.mk.injEq] at hq
            obtain ⟨rfl, rfl⟩ := hq
            exact Or.inr ⟨(Fin.castSucc ⟨t, ht⟩, i, q), rfl, hw.1, hw.2.1⟩
          simp only [Op.supp, List.mem_singleton, Sum.inl.injEq, Prod.mk.injEq] at hq
          obtain ⟨rfl, rfl⟩ := hq
          have hkt' : E.chain.start + E.chain.period * k + 2 = t := hkt
          have hv : ((Fin.castSucc ⟨t, ht⟩ : Fin (T + 1)) : ℕ) = t := rfl
          refine Or.inr ⟨(Fin.castSucc ⟨t, ht⟩, i, q), rfl, by rw [hv]; omega, ?_⟩
          rw [hv, show t - 1 = E.chain.start + E.chain.period * k + 1 by omega]
          rcases hi with rfl | rfl
          exacts [hk.2.1, hk.2.2]
        · obtain ⟨c, hc'⟩ := hc
          have hp := isPair_of_mem_injSeg hy
          simp [hc', isPair] at hp
        · obtain ⟨k, q', hk, hl, hs⟩ := E.eq_of_mem_cnotSeg hy
          rw [hs] at hq
          simp only [List.mem_cons, Sum.inl.injEq, Prod.mk.injEq, List.not_mem_nil,
            or_false] at hq
          refine Or.inl ⟨(⟨t, ht⟩, _, .inl (q', E.gateJ)), hl, ?_⟩
          rcases hq with ⟨rfl, -⟩ | ⟨rfl, -⟩
          exacts [hk.2.1, hk.2.2]
        · obtain ⟨k, e, q', he, hl, hs⟩ := E.eq_of_mem_linkSeg hy
          rw [hs] at hq
          simp only [List.mem_cons, Sum.inl.injEq, Prod.mk.injEq, List.not_mem_nil,
            or_false] at hq
          refine Or.inl ⟨(⟨t, ht⟩, _, .inl (q', E.gateJ)), hl, ?_⟩
          rcases hq with ⟨rfl, -⟩ | ⟨rfl, -⟩
          exacts [he.2.2.1, he.2.2.2]
        · simp only [gwaitSeg, List.mem_flatMap, List.mem_finRange, true_and] at hy
          obtain ⟨i', hy⟩ := hy
          split_ifs at hy with hw
          · obtain ⟨q', -, rfl⟩ := List.mem_map.1 hy
            simp only [Op.supp, List.mem_singleton, Sum.inl.injEq, Prod.mk.injEq] at hq
            obtain ⟨rfl, rfl⟩ := hq
            exact Or.inl ⟨(⟨t, ht⟩, i, .inl (q, E.gateJ)), rfl, hw.1⟩
          · simp at hy
        · obtain ⟨i', -, hy⟩ := List.mem_flatMap.1 hy
          split_ifs at hy with hw
          · have hlab : ∀ z, ∃ w, E.slotLab ⟨t, ht⟩ i' z = .inl (.inl (⟨t, ht⟩, i', w)) :=
              fun z => by rcases z with ⟨a, j⟩ | ⟨q, j⟩ <;> exact ⟨_, rfl⟩
            have hidle : ∀ J, y ∈ E.idleStep ⟨t, ht⟩ i' J → ∃ l : EngineLoc Q (CX ⊕ CZ) B T
                E.S₀ E.s, y.1 = .inl (.inl l) ∧ E.liveN l.1 i = true := fun J h => by
              obtain ⟨q', hJ, rfl⟩ := E.eq_of_mem_idleStep h
              simp only [Op.supp, List.mem_singleton, Sum.inl.injEq, Prod.mk.injEq] at hq
              obtain ⟨rfl, rfl⟩ := hq
              exact ⟨_, rfl, hw⟩
            rw [extBlk, List.mem_append, List.mem_append] at hy
            rcases hy with (hy | hy) | hy
            · obtain ⟨J, -, hy⟩ := List.mem_flatMap.1 hy
              exact Or.inl (hidle J hy)
            · obtain ⟨j, -, hj⟩ := mem_progUpTo _ _ _ _ hy
              rcases mem_layer _ _ _ _ hj with ⟨a, q', -, -, rfl⟩ | ⟨a, -, rfl⟩ | ⟨q', -, rfl⟩
              · simp only [Op.supp, slotQubits, List.mem_cons, reduceCtorEq, Sum.inl.injEq,
                  Prod.mk.injEq, List.not_mem_nil, or_false, false_or] at hq
                obtain ⟨rfl, rfl⟩ := hq
                obtain ⟨w, hw'⟩ := hlab (.anc a j)
                exact Or.inl ⟨_, hw', hw⟩
              · rw [supp_ancOp] at hq
                simp [slotQubits] at hq
              · simp only [Op.supp, slotQubits, List.mem_singleton, Sum.inl.injEq,
                  Prod.mk.injEq] at hq
                obtain ⟨rfl, rfl⟩ := hq
                obtain ⟨w, hw'⟩ := hlab (.dat q j)
                exact Or.inl ⟨_, hw', hw⟩
            · obtain ⟨J, -, hy⟩ := List.mem_flatMap.1 hy
              exact Or.inl (hidle _ hy)
          · simp at hy
      · simp at hy
  · obtain ⟨i', -, hy⟩ := List.mem_flatMap.1 hy
    split_ifs at hy with hend
    · obtain ⟨q', -, rfl⟩ := List.mem_map.1 hy
      simp only [Op.supp, List.mem_singleton, Sum.inl.injEq, Prod.mk.injEq] at hq
      obtain ⟨rfl, rfl⟩ := hq
      exact Or.inr ⟨(Fin.last T, i, q), rfl, hend.1, hend.2⟩
    · simp at hy

/-! ### The names of the engine -/

/-- **The names of the engine**: an operation of `Spec.progJ` acts on fresh names of pairs
(`Spec.pairName`), on syndrome ancillas, or it is an initial preparation acting on the lifetime it
starts. -/
theorem name_cases_of_mem_progJ {x : E.Lab × Op E.Name} (hx : x ∈ E.progJ) {n : E.Name}
    (hn : n ∈ x.2.supp) :
    (∃ c o, n = E.pairName c o) ∨ (∃ a, n.1 = .inr a) ∨
      ∃ iq, x = (E.l0 iq, .prep (.inl iq, some (E.l0 iq))) ∧ n = (.inl iq, some (E.l0 iq)) := by
  obtain ⟨hxu, hp⟩ := List.mem_filter.1 hx
  obtain ⟨x₀, hx₀, g, rfl⟩ := mem_unfoldL hxu
  obtain ⟨r, o⟩ := n
  rcases r with ⟨i, q⟩ | a
  swap
  · exact Or.inr (Or.inl ⟨a, rfl⟩)
  have hcases := E.lab_cases_of_mem_prog hx₀
  rcases hcases with ⟨iq, rfl⟩ | hcases
  · have h0 := snd_eq_of_mem_unfoldFrom_prep hxu (n := (.inl iq, g (.inl iq))) rfl
    simp only [Op.tagged, Op.supp, List.mem_singleton, Prod.mk.injEq] at hn h0
    obtain ⟨hiq, rfl⟩ := hn
    rw [Sum.inl.inj hiq]
    refine Or.inr (Or.inr ⟨iq, ?_, ?_⟩) <;> simp [Op.tagged, h0]
  have hc : E.Counted x₀.1 := by
    rcases hcases with ⟨b, i', q', hb, -⟩ | ⟨l, hl⟩ | hpair
    · exact ⟨_, hb⟩
    · exact ⟨_, hl⟩
    · simp [hpair] at hp
  have hq : (.inl (i, q) : Qubit B T Q CX CZ) ∈ x₀.2.supp := by
    rw [Op.supp_tagged, List.mem_map] at hn
    obtain ⟨r, hr, he⟩ := hn
    rw [(Prod.mk.inj he).1] at hr
    exact hr
  have hlEP : ∀ c o, E.fineRank (E.lEP c o) = 4 * E.pairRound c + 2 := fun _ _ => rfl
  obtain ⟨c, o', hlt, hemb⟩ : ∃ c o', E.fineRank (E.lEP c o') < E.fineRank x₀.1 ∧
      E.pairEmb c o' = .inl (i, q) := by
    rcases E.live_of_mem_supp_prog hx₀ hc hq with ⟨l, hl, hlive⟩ | ⟨r, hr, hr0, hlive⟩
    · obtain ⟨c, o', hle, hemb⟩ := E.exists_pair_of_liveN hlive q
      refine ⟨c, o', ?_, hemb⟩
      rw [hlEP, hl]
      obtain ⟨t, i', z⟩ := l
      have hk : 2 ≤ E.labKind (.inl (.inl (t, i', z))) := by
        rcases z with ⟨q, J⟩ | ⟨a, j⟩ <;> simp only [labKind] <;> (try split_ifs) <;> omega
      have hf : E.fineRank (.inl (.inl (t, i', z))) =
          4 * t + E.labKind (.inl (.inl (t, i', z))) + 1 := rfl
      rw [hf]
      simp only at hle
      omega
    · obtain ⟨c, o', hle, hemb⟩ := E.exists_pair_of_liveN hlive q
      refine ⟨c, o', ?_, hemb⟩
      rw [hlEP, hr]
      have hf : E.fineRank (.inl (.inr r)) = 4 * r.1 + 1 := rfl
      rw [hf]
      omega
  have hprep : (E.lEP c o', Op.prep (.inl (i, q))) ∈ E.prog := hemb ▸ E.lEP_prep_mem_prog c o'
  obtain ⟨l, rfl, hrk⟩ :=
    exists_le_of_mem_supp_unfoldFrom_of_prep E.fineRank
      (E.pairwise_prog_fineRank.imp fun h _ _ => h) hxu hn hprep hlt
  rcases eq_or_mem_of_mem_supp_unfoldFrom hxu hn with h | h
  · simp at h
  rcases E.prep_cases_of_mem_prog h with rfl | ⟨c', o'', rfl, he⟩
  · rw [hlEP] at hrk
    exact absurd hrk (by simp [fineRank, l0])
  · exact Or.inl ⟨c', o'', by rw [pairName_apply, he]⟩

/-- **The initial preparations are inert**: only the initial preparation of a data qubit acts on
the lifetime it starts; no other operation of `Spec.progJ` touches it. -/
theorem eq_l0_of_mem_supp_progJ {x : E.Lab × Op E.Name} (hx : x ∈ E.progJ)
    {iq : Fin B × Q} (hn : (Sum.inl iq, some (E.l0 iq)) ∈ x.2.supp) : x.1 = E.l0 iq := by
  rcases E.name_cases_of_mem_progJ hx hn with ⟨c, o, h⟩ | ⟨a, h⟩ | ⟨iq', rfl, h⟩
  · rw [pairName_apply] at h
    simp [lEP, l0] at h
  · simp at h
  · simp only [Prod.mk.injEq, Sum.inl.injEq] at h
    rw [h.1]

/-- **One operation acts on one lifetime of each qubit**: two names that an operation of
`Spec.progJ` acts on and that name the same physical qubit are equal (the unfolded program tags
every qubit of an operation with its current lifetime, `CSSTower.mem_unfoldL`). -/
theorem eq_of_mem_supp_progJ_of_fst_eq {x : E.Lab × Op E.Name} (hx : x ∈ E.progJ)
    {n n' : E.Name} (hn : n ∈ x.2.supp) (hn' : n' ∈ x.2.supp) (h : n.1 = n'.1) : n = n' := by
  obtain ⟨x₀, -, g, rfl⟩ := mem_unfoldL (List.mem_filter.1 hx).1
  simp only [Op.supp_tagged, List.mem_map] at hn hn'
  obtain ⟨r, -, rfl⟩ := hn
  obtain ⟨r', -, rfl⟩ := hn'
  obtain rfl : r = r' := h
  rfl

end SingleShotBlocks.Phys.Spec
