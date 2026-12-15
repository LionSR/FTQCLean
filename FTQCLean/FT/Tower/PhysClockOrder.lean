/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.PhysTimeRank
import FTQCLean.FT.HGPSingleShotPhysProtocol
import FTQCLean.FT.HGPSingleShotCliffordTTower

/-!
# The injection of a pair on the clock of the protocol

Gottesman (`arXiv:1310.2984v3`, line 95 of the source) counts locations so that every qubit is in
some location at every time step. In the protocol of `FTQCLean.FT.HGPSingleShotProtocol` the
last time step of the tower preparing pair `c` is `t₀ = (c' + 1) P (s S₀ + 2)`,
`c' = finAddFlip c` its protocol step, the first time step of the protocol step in which the pair
is injected (`SingleShotCSS.CSSProtocol.Guarantee.tower_end`,
`SingleShotCSS.CSSProtocol.MenuGuarantee.tower_end`).
This file states what the physical program of the engine (`SingleShotBlocks.Phys.Spec.progJ`, the
engine with the pairs as inputs) does with the qubit `o` of pair `c` (its fresh name
`Spec.pairName c o`) around that time step, and that the output qubit `o` of the tower, followed
by the pair qubit `o` in the engine, has a location at every time step.

* In the injection round `t = Spec.pairRound c` the program has no read-out, no transversal `CNOT`
  of a gate and no transversal `CNOT` of a link (these act in rounds `2`, `1` and `3` modulo the
  period, and `t` is `0` modulo the period).
* The first location of the program acting on the pair qubit is the wait of the gate step of round
  `t` on it (`Spec.pairCell c o`, the engine cell of index `s S₀`); nothing before it acts on the
  pair qubit (`Spec.exists_progJ_eq_pairCell`).
* The effect of that cell, in the location model of the engine, is the placement of the pair
  (`Spec.injPl c o`, equal to `TeleChain.pl` for the ancilla pair of a gate and to `initPl` for an
  initial pair), the engine index `0` of round `t` (`Spec.effXE_pairCell`, `Spec.effZE_pairCell`).
* On the clock of the protocol (`SingleShotSpace.clockLayout`) this cell is at offset `1` of its
  round, the time step `t₀ + 1`; every location of the tower is at `t₀` or before; every location
  of the program acting on the pair qubit is at `t₀ + 1` or later
  (`SingleShotCSS.CSSProtocol.time_pairName`).
* The schedule of the tower is wait complete for its output qubits, so every output qubit has a
  location of the tower at every time step from its first location to `t₀`
  (`SingleShotCSS.CSSProtocol.located_pairName` for the Steane towers of the protocol,
  `SingleShotCSS.CSSProtocol.menu_located_pairName` for the towers of a menu with wait-complete
  schedules).

So the output qubit `o` of the tower has a location at every time step up to `t₀`, and the pair
qubit `o` in the engine has its first location at `t₀ + 1`: with the engine placed on the output
qubits, there is a location at every time step. On the clock the output qubit of the tower and
the qubit of the receiving block are different qubits (summands `Σ k, (X k).Q` and `Fin B × Q` of
the qubit type of `SingleShotSpace.clockLayout`); the program `Spec.progJ` names the pair qubit
`Spec.pairName c o`, a fresh lifetime of the data qubit of the receiving block. The engine uses
the output qubits in place: placed on them, it acts on no qubit of the receiving blocks, whose
only lifetimes are the inert initial preparations, and operations at one time step act on
disjoint qubits (`SingleShotCSS.CSSProtocol.menuLayout_inPlace`, `Spec.placeQ_ne_inl`,
`Spec.eq_l0_of_mem_supp_progJ`). This is the source's use of prepared qubits where they are
(Gottesman `arXiv:1310.2984v3`, lines 113, 124, 441, 445 and 449): no location moves a qubit.

At the time step `t₀` the clock also has, on the qubit of the receiving block, the read-out
location of the round boundary `t` (`SingleShotCSS.CSSProtocol.layout_time_readout_pairRound`);
this read-out is counted among the locations of the protocol but is not a location of the program
(`Spec.lR_pairRound_notMem`): no transversal measurement takes place at that boundary. For the
receiving blocks of a well-formed schedule, which are not live before the injection
(`Spec.liveN_pred_eq_false_of_bornAt`), it is an over-count of locations, harmless for upper
bounds. It is not harmless at the other read-out cells of the boundary: a block that is live
across a round boundary and not measured there has, at the read-out time step, no location of the
program on its data qubits (`Spec.BoundaryWaitCell`, `Spec.exists_progJ_of_boundaryWaitCell`).
Such a time step is a wait without noise, weaker noise than the source's model (line 95), in
which every wait is a location; it is in the protocol's favour and is not repaired
(`docs/paper-gaps/gottesman_unencoding.tex`). The placement of the errors of the pair at the
engine index `0` is the gate step at offset `1`: the clock puts the engine index `0` (`ExtLoc`
index `0`, the gate step) at offset `1` and the extraction step `0` (engine index `1`) at offset
`2` (`SingleShotSpace.dataOffset`).

## Main statements

* `SingleShotBlocks.Phys.Spec.exists_progJ_eq_pairCell`: the first location of `Spec.progJ` on the
  pair qubit is the gate-step wait `Spec.pairCell c o`.
* `SingleShotBlocks.Phys.Spec.effXE_pairCell`, `Spec.effZE_pairCell`: its effects are the
  placement of the pair.
* `SingleShotBlocks.Phys.Spec.pairRound_le_of_mem_progJ`: every location of `Spec.progJ` acting on
  the pair qubit is a counted engine cell of round `t` or later, or a read-out after boundary `t`.
* `SingleShotCSS.CSSProtocol.time_pairName`: the time steps on the clock of the protocol.
* `SingleShotCSS.CSSProtocol.located_pairName`, `SingleShotCSS.CSSProtocol.menu_located_pairName`:
  a location at every time step from the first location of the output qubit in its tower to the
  first location of the engine on the pair qubit.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
Quantum Inf. Comput. 14, 1338–1372 (2014), `arXiv:1310.2984v3`, line 95 and Sections 6–7.
-/

open Finset CSSTower CSSTower.BlockProg SingleShotCirc SingleShotSpace

/-! ### Lifetimes in an unfolding -/

namespace CSSTower

variable {Q L : Type} [DecidableEq Q]

/-- **A lifetime is started by a preparation**: a location of the unfolding of `P` acting on the
lifetime `(q, l)` acts on a lifetime current before `P`, or `P` prepares `q` with the label `l`. -/
theorem eq_or_mem_of_mem_supp_unfoldFrom {P : List (L × Op Q)} {cur : Q → Option L}
    {y : L × Op (Q × Option L)} (hy : y ∈ unfoldFrom cur P) {q : Q} {l : L}
    (hn : (q, some l) ∈ y.2.supp) : cur q = some l ∨ (l, Op.prep q) ∈ P := by
  have hnext : ∀ (cur : Q → Option L) (x : L × Op Q),
      nextCur cur x.1 x.2 q = some l → cur q = some l ∨ x = (l, Op.prep q) := by
    rintro cur ⟨l', op⟩ h
    cases op with
    | prep p =>
      by_cases hq : q = p
      · subst hq
        simp only [nextCur, Function.update_self, Option.some.injEq] at h
        exact Or.inr (by rw [h])
      · simp only [nextCur, Function.update_of_ne hq] at h
        exact Or.inl h
    | _ => exact Or.inl h
  induction P generalizing cur with
  | nil => simp at hy
  | cons x P ih =>
    rcases List.mem_cons.1 hy with rfl | hy
    · simp only [Op.supp_tagged, List.mem_map, Prod.mk.injEq] at hn
      obtain ⟨q', -, rfl, h⟩ := hn
      exact (hnext cur x h).imp id fun e => by rw [← e]; exact List.mem_cons_self
    · rcases ih hy with h | h
      · exact (hnext cur x h).imp id fun e => by rw [← e]; exact List.mem_cons_self
      · exact Or.inr (List.mem_cons_of_mem _ h)

/-- A preparation in the unfolding starts the lifetime of its own label. -/
theorem snd_eq_of_mem_unfoldFrom_prep {P : List (L × Op Q)} {cur : Q → Option L}
    {y : L × Op (Q × Option L)} (hy : y ∈ unfoldFrom cur P) {n : Q × Option L}
    (hn : y.2 = .prep n) : n.2 = some y.1 := by
  induction P generalizing cur with
  | nil => simp at hy
  | cons x P ih =>
    rcases List.mem_cons.1 hy with rfl | hy
    · obtain ⟨l, op⟩ := x
      cases op with
      | prep q =>
        simp only [nextCur, Op.tagged, Function.update_self, Op.prep.injEq] at hn
        rw [← hn]
      | cnot a b h => simp [Op.tagged] at hn
      | meas q => simp [Op.tagged] at hn
      | wait q => simp [Op.tagged] at hn
    · exact ih hy

/-- The current lifetimes after two programs. -/
theorem curAfter_append (cur : Q → Option L) (A B : List (L × Op Q)) :
    curAfter cur (A ++ B) = curAfter (curAfter cur A) B := by
  simp [curAfter, List.foldl_append]

end CSSTower

/-! ### Wait-complete schedules up to their last time step -/

namespace FTQCLean.Tower.Frag.Sched

variable {Q : Type} [DecidableEq Q] {P : Frag Q} {σ : P.Sched}

/-- **An output qubit is located up to the last time step of its schedule** (Gottesman
`arXiv:1310.2984v3`, l.95): in a wait-complete schedule run from the time step `st`, an output
qubit acted on by `l₀` has a location at every time step `u` from that of `l₀` to the last time
step `st + depth - 1` of the schedule. -/
theorem IsWaitComplete.exists_add_time_eq {out : Finset Q} (h : σ.IsWaitComplete out) {q : Q}
    (hq : q ∈ out) {l₀ : P.Loc} (hl₀ : q ∈ (P.op l₀).support) {st u : ℕ}
    (h₁ : st + σ.time l₀ ≤ u) (h₂ : u < st + σ.depth) :
    ∃ l, q ∈ (P.op l).support ∧ st + σ.time l = u := by
  rcases h₁.eq_or_lt with h₁ | h₁
  · exact ⟨l₀, hl₀, h₁⟩
  · obtain ⟨l, hl, ht⟩ := h.exists_time_eq_of_mem_out hq hl₀ (t := u - st) (by omega) (by omega)
    exact ⟨l, hl, by omega⟩

end FTQCLean.Tower.Frag.Sched

namespace SingleShotBlocks.Phys.Spec

variable {B T Nt Ni : ℕ} {Q CX CZ : Type} [Fintype Q] [DecidableEq Q]
  (E : Spec B T Nt Ni Q CX CZ) (c : Fin (Nt + Ni))

/-! ### The injection round -/

/-- The injection round of a pair is a multiple of the period of the chain. -/
theorem pairRound_mod_period : E.pairRound c % E.chain.period = 0 := by
  induction c using Fin.addCases with
  | left k => simp only [pairRound, Fin.append_left, TeleChain.start_add_mul, Nat.mul_mod_right]
  | right j => simp only [pairRound, Fin.append_right, Nat.mul_mod_right]

/-- A round `start + period k + r` with `0 < r < period` is not an injection round. -/
theorem ne_pairRound {k : ℕ} {r : ℕ} (hr : 0 < r) (hr' : r < E.chain.period) :
    E.chain.start + E.chain.period * k + r ≠ E.pairRound c := fun h => by
  have h0 := E.pairRound_mod_period c
  have h1 : (E.chain.start + E.chain.period * k + r) % E.chain.period = r := by
    rw [TeleChain.start, ← mul_add, Nat.mul_add_mod, Nat.mod_eq_of_lt hr']
  rw [h] at h1
  omega

/-- No transversal `CNOT` of a gate acts in an injection round (it acts in the second round of a
step). -/
theorem not_cnotAt_pairRound (k : Fin Nt) : ¬ E.CnotAt (E.pairRound c) k := fun h =>
  E.ne_pairRound c one_pos (by have := E.chain.four_le_period; omega) h.1

/-- No transversal `CNOT` of a link acts in an injection round (it acts in the fourth round of a
step). -/
theorem not_linkAt_pairRound (k : Fin Nt) (e : Fin B × Fin B) :
    ¬ E.LinkAt (E.pairRound c) k e := fun h =>
  E.ne_pairRound c (by omega) (by have := E.chain.four_le_period; omega) h.1

/-- No block is measured transversally at the boundary of an injection round (the measurements
of a step are at the start of its third round). -/
theorem not_readAt_pairRound (i : Fin B) : ¬ E.ReadAt (E.pairRound c) i := fun ⟨_, _, h, _⟩ =>
  E.ne_pairRound c (by omega) (by have := E.chain.four_le_period; omega) h

/-- The block of qubit `o` of pair `c`. -/
def pairBlock (o : Q ⊕ Q) : Fin B :=
  Sum.elim (fun _ => E.pairFst c) (fun _ => E.pairSnd c) o

theorem pairEmb_eq (o : Q ⊕ Q) : E.pairEmb c o = .inl (E.pairBlock c o, Sum.elim id id o) := by
  cases o <;> rfl

theorem liveN_pairBlock (o : Q ⊕ Q) : E.liveN (E.pairRound c) (E.pairBlock c o) = true := by
  cases o
  exacts [E.liveN_pairFst c, E.liveN_pairSnd c]

/-- **The gate-step cell of qubit `o` of pair `c`**: the engine cell of index `s S₀` (the gate
step) of the data qubit of the receiving block in the injection round `Spec.pairRound c`. -/
def pairCell (o : Q ⊕ Q) : EngineLoc Q (CX ⊕ CZ) B T E.S₀ E.s :=
  (⟨E.pairRound c, E.pairRound_lt c⟩, E.pairBlock c o, .inl (Sum.elim id id o, E.gateJ))

variable [Fintype CX] [DecidableEq CX] [Fintype CZ] [DecidableEq CZ]

omit [Fintype CX] [DecidableEq CX] [Fintype CZ] [DecidableEq CZ] in
/-- **No transversal measurement at the boundary of an injection round**: the read-out time step
of an injection round consists of boundary waits only. -/
theorem measSeg_pairRound : E.measSeg ⟨E.pairRound c, E.pairRound_lt c⟩ = [] :=
  List.flatMap_eq_nil_iff.2 fun i _ => ite_eq_right (E.not_readAt_pairRound c i)

omit [Fintype CX] [DecidableEq CX] [Fintype CZ] [DecidableEq CZ] in
/-- **No boundary wait on a block of a pair at its injection round**: the block of qubit `o` of
pair `c` starts a code block at the boundary `pairRound c`, so it does not carry one across it. -/
theorem not_waitAt_pairBlock (o : Q ⊕ Q) : ¬ E.WaitAt (E.pairRound c) (E.pairBlock c o) :=
  fun h => h.2.2.2 ⟨c, rfl, by cases o <;> simp [pairBlock]⟩

omit [Fintype CX] [DecidableEq CX] [Fintype CZ] [DecidableEq CZ] in
/-- **No transversal `CNOT` of a gate in an injection round.** -/
theorem cnotSeg_pairRound : E.cnotSeg ⟨E.pairRound c, E.pairRound_lt c⟩ = [] :=
  List.flatMap_eq_nil_iff.2 fun k _ => ite_eq_right (E.not_cnotAt_pairRound c k)

omit [Fintype CX] [DecidableEq CX] [Fintype CZ] [DecidableEq CZ] in
/-- **No transversal `CNOT` of a link in an injection round.** -/
theorem linkSeg_pairRound : E.linkSeg ⟨E.pairRound c, E.pairRound_lt c⟩ = [] :=
  E.linkSeg_eq_nil (E.not_linkAt_pairRound c)

omit [DecidableEq CX] [DecidableEq CZ] in
/-- **The labels of the program**: an initial preparation, a read-out location (after the last
round, of a block measured transversally at its boundary, or the boundary wait of a qubit of a
block that carries a code block across a boundary before the last), an engine cell, or a label of
the pairs. -/
theorem lab_cases_of_mem_prog {x : E.Lab × Op (Qubit B T Q CX CZ)} (hx : x ∈ E.prog) :
    (∃ iq, x = (E.l0 iq, Op.prep (.inl iq))) ∨
      (∃ b i q, x.1 = E.lR b i q ∧ ((b : ℕ) = T ∨ E.ReadAt b i ∨
        ((b : ℕ) < T ∧ E.WaitAt b i ∧ x.2 = .wait (.inl (i, q))))) ∨
      (∃ l, x.1 = .inl (.inl l)) ∨ E.isPair x.1 = true := by
  rcases List.mem_append.1 hx with hx | hx
  · rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨iq, -, rfl⟩ := List.mem_map.1 hx
      exact Or.inl ⟨iq, rfl⟩
    · obtain ⟨t, -, hx⟩ := List.mem_flatMap.1 hx
      split_ifs at hx with h
      · simp only [roundProg, List.mem_append] at hx
        rcases hx with ((((hx | hx) | hx) | hx) | hx) | hx
        · obtain ⟨i, q, ⟨hr, rfl⟩ | ⟨hr, rfl⟩⟩ := E.mem_readSeg hx
          · exact Or.inr (Or.inl ⟨_, i, q, rfl, Or.inr (Or.inl hr)⟩)
          · exact Or.inr (Or.inl ⟨_, i, q, rfl, Or.inr (Or.inr ⟨h, hr, rfl⟩)⟩)
        · exact Or.inr (Or.inr (Or.inr (isPair_of_mem_injSeg hx)))
        · obtain ⟨k, q, -, hq⟩ := fst_cnotSeg hx
          exact Or.inr (Or.inr (Or.inl ⟨_, hq⟩))
        · obtain ⟨k, e, q, -, hq⟩ := fst_linkSeg hx
          exact Or.inr (Or.inr (Or.inl ⟨_, hq⟩))
        · obtain ⟨i, q, -, -, -, hq⟩ := fst_gwaitSeg hx
          exact Or.inr (Or.inr (Or.inl ⟨_, hq⟩))
        · obtain ⟨i, -, ⟨q, J, -, hq⟩ | ⟨a, j, hq⟩⟩ := fst_extSeg hx
          · exact Or.inr (Or.inr (Or.inl ⟨_, hq⟩))
          · exact Or.inr (Or.inr (Or.inl ⟨_, hq⟩))
      · simp at hx
  · obtain ⟨i, -, hx⟩ := List.mem_flatMap.1 hx
    split_ifs at hx
    · obtain ⟨q, -, rfl⟩ := List.mem_map.1 hx
      exact Or.inr (Or.inl ⟨_, i, q, rfl, Or.inl rfl⟩)
    · simp at hx

omit [DecidableEq CX] [DecidableEq CZ] in
/-- **The read-out of a block of a pair at the boundary of its injection round is not a location
of the program**: no block is measured at that boundary, and the blocks of the pair start a code
block there, so they have no boundary wait. -/
theorem lR_pairRound_notMem {x : E.Lab × Op (Qubit B T Q CX CZ)} (hx : x ∈ E.prog) (o : Q ⊕ Q)
    (q : Q) :
    x.1 ≠ E.lR ⟨E.pairRound c, by have := E.pairRound_lt c; omega⟩ (E.pairBlock c o) q := by
  intro h
  rcases E.lab_cases_of_mem_prog hx with ⟨iq, rfl⟩ | ⟨b, i', q', hb, hbT⟩ | ⟨l, hl⟩ | hp
  · simp [l0, lR] at h
  · rw [hb] at h
    simp only [lR, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, -⟩ := h
    rcases hbT with hbT | hbT | ⟨-, hbT, -⟩
    · exact absurd hbT (E.pairRound_lt c).ne
    · exact E.not_readAt_pairRound c _ hbT
    · exact E.not_waitAt_pairBlock c o hbT
  · rw [hl] at h
    simp [lR] at h
  · rw [h] at hp
    simp [lR, isPair] at hp

/-! ### The first location on a pair qubit -/

/-- **The first location of the engine on a pair qubit** (Gottesman `arXiv:1310.2984v3`,
Sections 6–7): in the program `Spec.progJ` of the engine with the pairs as inputs, the first
location acting on qubit `o` of pair `c` (the fresh name `Spec.pairName c o`) is the wait of the
gate step of the injection round on it, labelled by the engine cell `Spec.pairCell c o`; no
location before it acts on that qubit. -/
theorem exists_progJ_eq_pairCell (o : Q ⊕ Q) :
    ∃ A R, E.progJ = A ++ (.inl (.inl (E.pairCell c o)), .wait (E.pairName c o)) :: R ∧
      ∀ x ∈ A, E.pairName c o ∉ x.2.supp := by
  set t : Fin T := ⟨E.pairRound c, E.pairRound_lt c⟩ with ht
  set i₀ := E.pairBlock c o with hi₀
  set q₀ : Q := Sum.elim id id o with hq₀
  have hemb : E.pairEmb c o = .inl (i₀, q₀) := E.pairEmb_eq c o
  have hinj : E.injSeg t = (encProg (E.enc c) (E.pairEmb c) (E.lEP c)
      (fun pr => E.lEC c pr.val) ++
        waitProg (E.lI c) (E.pairEmb c) (univ : Finset (Q ⊕ Q)).toList) := by
    unfold injSeg
    rw [flatMap_eq_of_unique (List.nodup_finRange _) (List.mem_finRange c) fun c' _ hc' =>
      ite_eq_right fun h => hc' (E.pairRound_injective h), ite_eq_left rfl]
  have hcond : E.live t i₀ = true ∧ ¬ E.InCnot t i₀ ∧ ¬ E.InLink t i₀ :=
    ⟨E.liveN_pairBlock c o, fun ⟨k, hk, _⟩ => E.not_cnotAt_pairRound c k hk,
      fun ⟨k, e, he, _⟩ => E.not_linkAt_pairRound c k e he⟩
  -- the program up to the gate-step wait on the pair qubit
  obtain ⟨F, hgw, hF₀, hF⟩ : ∃ F : Fin B → List (E.Lab × Op (Qubit B T Q CX CZ)),
      E.gwaitSeg t = (List.finRange B).flatMap F ∧
      F i₀ = waitProg (fun q => E.cellD t i₀ q E.gateJ) (fun q => .inl (i₀, q))
        (univ : Finset Q).toList ∧
      ∀ i, ∀ x ∈ F i, ∃ q, x.2 = .wait (.inl (i, q)) :=
    ⟨fun i => if E.live t i = true ∧ ¬ E.InCnot t i ∧ ¬ E.InLink t i then
        waitProg (fun q => E.cellD t i q E.gateJ) (fun q => .inl (i, q)) (univ : Finset Q).toList
      else [], rfl, ite_eq_left hcond, fun i x hx => by
        dsimp only at hx
        split_ifs at hx
        · obtain ⟨q, -, rfl⟩ := List.mem_map.1 hx
          exact ⟨q, rfl⟩
        · simp at hx⟩
  obtain ⟨Rr, hRr⟩ : ∃ Rr, E.roundsUpTo T = E.roundsUpTo t ++ (E.roundProg t ++ Rr) := by
    have hround := E.roundsUpTo_add (t + 1) (T - (t + 1))
    rw [show (t : ℕ) + 1 + (T - (t + 1)) = T by omega, E.roundsUpTo_succ,
      dite_eq_left t.isLt] at hround
    exact ⟨_, hround.trans (List.append_assoc _ _ _)⟩
  obtain ⟨Mid, Rest, hprog, hMid⟩ : ∃ Mid Rest,
      E.prog = (E.initSeg ++ E.roundsUpTo t ++ E.bwSeg t) ++
        (E.injSeg t ++ (Mid ++ ((E.cellD t i₀ q₀ E.gateJ, Op.wait (.inl (i₀, q₀))) :: Rest))) ∧
      ∀ x ∈ Mid, (∀ r, x.2 ≠ .prep r) ∧ (.inl (i₀, q₀) : Qubit B T Q CX CZ) ∉ x.2.supp := by
    obtain ⟨L₁, L₂, hL⟩ := List.append_of_mem (List.mem_finRange i₀)
    have hL₁ : i₀ ∉ L₁ := by
      have h := List.nodup_finRange B
      rw [hL] at h
      exact fun hi => (List.nodup_middle.1 h |> List.nodup_cons.1).1 (List.mem_append_left _ hi)
    obtain ⟨M₁, M₂, hM⟩ := List.append_of_mem (mem_toList.2 (mem_univ q₀))
    have hM₁ : q₀ ∉ M₁ := by
      have h := nodup_toList (univ : Finset Q)
      rw [hM] at h
      exact fun hq => (List.nodup_middle.1 h |> List.nodup_cons.1).1 (List.mem_append_left _ hq)
    refine ⟨L₁.flatMap F ++ waitProg (fun q => E.cellD t i₀ q E.gateJ) (fun q => .inl (i₀, q)) M₁,
      waitProg (fun q => E.cellD t i₀ q E.gateJ) (fun q => .inl (i₀, q)) M₂ ++
        (L₂.flatMap F ++ (E.extSeg t ++ (Rr ++ E.finalSeg))), ?_, fun x hx => ?_⟩
    · rw [prog, hRr, roundProg, readSeg, E.measSeg_pairRound, E.cnotSeg_pairRound,
        E.linkSeg_pairRound, hgw, hL, List.flatMap_append, List.flatMap_cons, hF₀, hM]
      simp only [waitProg, List.map_append, List.map_cons, List.append_assoc, List.nil_append,
        List.cons_append]
    · rcases List.mem_append.1 hx with hx | hx
      · obtain ⟨i, hi, hx⟩ := List.mem_flatMap.1 hx
        obtain ⟨q, hq⟩ := hF i x hx
        refine ⟨fun r => by simp [hq], fun h => ?_⟩
        simp only [hq, Op.supp, List.mem_singleton, Sum.inl.injEq, Prod.mk.injEq] at h
        exact hL₁ (h.1 ▸ hi)
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
        refine ⟨fun r => by simp, fun h => ?_⟩
        simp only [Op.supp, List.mem_singleton, Sum.inl.injEq, Prod.mk.injEq] at h
        exact hM₁ (h.2 ▸ hq)
  -- the current lifetime of the pair qubit at its gate-step wait
  have hcur : curAfter (curAfter (curAfter (fun _ => none)
      (E.initSeg ++ E.roundsUpTo t ++ E.bwSeg t))
      (E.injSeg t)) Mid (.inl (i₀, q₀)) = some (E.lEP c o) := by
    rw [curAfter_of_notMem fun x hx => (hMid x hx).1 _, hinj, curAfter_append,
      curAfter_of_notMem fun x hx => ?_, encProg, curAfter_append,
      curAfter_of_notMem fun x hx => ?_, ← hemb]
    · exact curAfter_map_prep (E.lEP c) (E.pairEmb c).injective (nodup_toList _) _
        (mem_toList.2 (mem_univ o))
    · obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx
      simp
    · obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx
      simp
  have hname : E.pairName c o = (.inl (i₀, q₀), some (E.lEP c o)) := by
    rw [pairName_apply, hemb]
  have hwait : ∀ (cur : Qubit B T Q CX CZ → Option E.Lab) (l : E.Lab) (r : Qubit B T Q CX CZ),
      nextCur cur l (.wait r) = cur := fun _ _ _ => rfl
  rw [progJ, unfoldL, hprog, unfoldFrom_append _ (E.initSeg ++ E.roundsUpTo t ++ E.bwSeg t),
    unfoldFrom_append _ (E.injSeg t), unfoldFrom_append _ Mid]
  have hpc : E.isPair (E.cellD t i₀ q₀ E.gateJ) = false := rfl
  simp only [unfoldFrom_cons, hwait, Op.tagged, hcur, ← hname, List.filter_append,
    List.filter_cons, hpc, Bool.not_false, ite_true]
  rw [← List.append_assoc, ← List.append_assoc]
  refine ⟨_, _, rfl, fun x hx => ?_⟩
  · rw [List.mem_append, List.mem_append] at hx
    rw [hname]
    intro hn
    rcases hx with (hx | hx) | hx <;> obtain ⟨hx, hp⟩ := List.mem_filter.1 hx
    · rcases eq_or_mem_of_mem_supp_unfoldFrom hx hn with h | h
      · simp at h
      · rcases List.mem_append.1 h with h | h
        · rcases List.mem_append.1 h with h | h
          · obtain ⟨iq, -, h⟩ := List.mem_map.1 h
            simp [l0, lEP] at h
          · have := E.timeRank_lt_of_mem_roundsUpTo h
            exact lt_irrefl _ this
        · obtain ⟨i, q, -, h⟩ := E.mem_bwSeg h
          simp [lR, lEP] at h
    · obtain ⟨x', hx', g, rfl⟩ := mem_unfoldFrom hx
      simp [isPair_of_mem_injSeg hx'] at hp
    · obtain ⟨x', hx', g, rfl⟩ := mem_unfoldFrom hx
      simp only [Op.supp_tagged, List.mem_map, Prod.mk.injEq] at hn
      obtain ⟨r, hr, rfl, -⟩ := hn
      exact (hMid x' hx').2 hr

/-- **The locations on a pair qubit are not before its injection round**: a location of
`Spec.progJ` acting on qubit `o` of pair `c` is a counted engine cell of round `pairRound c` or
later, or a read-out location (a measurement or a boundary wait) at a round boundary after
`pairRound c` (no block is measured at the boundary `pairRound c`, the blocks of the pair have no
boundary wait there, and the initial preparations act on other lifetimes). -/
theorem pairRound_le_of_mem_progJ {x : E.Lab × Op E.Name} (hx : x ∈ E.progJ) {o : Q ⊕ Q}
    (h : E.pairName c o ∈ x.2.supp) :
    (∃ l : EngineLoc Q (CX ⊕ CZ) B T E.S₀ E.s, x.1 = .inl (.inl l) ∧ E.pairRound c ≤ l.1) ∨
      ∃ r : RLoc (Fin B) Q T, x.1 = .inl (.inr r) ∧ E.pairRound c < r.1 := by
  obtain ⟨hx, hp⟩ := List.mem_filter.1 hx
  rw [pairName_apply] at h
  rcases eq_or_le_of_mem_supp_unfoldFrom E.timeRank E.pairwise_prog hx h with hle | hle
  · simp at hle
  have hrk : E.timeRank (E.lEP c o) = E.pairRound c := rfl
  rw [hrk] at hle
  obtain ⟨x', hx', g, rfl⟩ := mem_unfoldL hx
  rcases E.lab_cases_of_mem_prog hx' with ⟨iq, rfl⟩ | ⟨b, i, q, hb, hbT⟩ | ⟨l, hl⟩ | hpair
  · have h0 := snd_eq_of_mem_unfoldFrom_prep hx (n := (.inl iq, g (.inl iq))) rfl
    simp only [Op.tagged, Op.supp, List.mem_singleton, Prod.mk.injEq] at h
    simp only at h0
    rw [← h.2] at h0
    simp [l0, lEP] at h0
  · refine Or.inr ⟨(b, (i, q)), hb, lt_of_le_of_ne ?_ fun he => ?_⟩
    · simpa [hb, timeRank, lR] using hle
    · rcases hbT with hbT | hbT | ⟨-, hbT, hop⟩
      · exact (E.pairRound_lt c).ne (he.trans hbT)
      · exact E.not_readAt_pairRound c i (he ▸ hbT)
      · simp only [hop, Op.tagged, Op.supp, List.mem_singleton, Prod.mk.injEq] at h
        have hi : i = E.pairBlock c o := by
          rw [E.pairEmb_eq c o] at h
          exact (Prod.mk.inj (Sum.inl.inj h.1)).1.symm
        exact E.not_waitAt_pairBlock c o (hi ▸ he ▸ hbT)
  · refine Or.inl ⟨l, hl, ?_⟩
    simpa [hl, timeRank] using hle
  · simp [hpair] at hp

omit [DecidableEq CZ] in
/-- **The effect of the gate-step cell of a pair qubit is the placement of the pair** in the `X`
sector: the engine index `0` of the injection round on the qubit (`Spec.injPl`, equal to
`TeleChain.pl` and `initPl`). -/
theorem effXE_pairCell (o : Q ⊕ Q) : E.effXE (E.pairCell c o) = {E.injPl c o} := by
  have hc : ¬ E.InCnot (E.pairRound c) (E.pairBlock c o) :=
    fun ⟨k, hk, _⟩ => E.not_cnotAt_pairRound c k hk
  have hl : ¬ E.InLink (E.pairRound c) (E.pairBlock c o) :=
    fun ⟨k, e, he, _⟩ => E.not_linkAt_pairRound c k e he
  have hlive : E.live ⟨E.pairRound c, E.pairRound_lt c⟩ (E.pairBlock c o) = true :=
    E.liveN_pairBlock c o
  have hb : Sum.elim (fun _ => E.pairFst c) (fun _ => E.pairSnd c) o = E.pairBlock c o := rfl
  simp [pairCell, PhysEff.eff, hlive, gateJ, PhysEff.gateEff,
    E.partner_eq_none (t := ⟨E.pairRound c, E.pairRound_lt c⟩) hc hl,
    E.isTgt_eq_false (t := ⟨E.pairRound c, E.pairRound_lt c⟩) hc hl, injPl, hb]

omit [DecidableEq CX] in
/-- **The effect of the gate-step cell of a pair qubit is the placement of the pair** in the `Z`
sector. -/
theorem effZE_pairCell (o : Q ⊕ Q) : E.effZE (E.pairCell c o) = {E.injPl c o} := by
  have hc : ¬ E.InCnot (E.pairRound c) (E.pairBlock c o) :=
    fun ⟨k, hk, _⟩ => E.not_cnotAt_pairRound c k hk
  have hl : ¬ E.InLink (E.pairRound c) (E.pairBlock c o) :=
    fun ⟨k, e, he, _⟩ => E.not_linkAt_pairRound c k e he
  have hlive : E.live ⟨E.pairRound c, E.pairRound_lt c⟩ (E.pairBlock c o) = true :=
    E.liveN_pairBlock c o
  have hb : Sum.elim (fun _ => E.pairFst c) (fun _ => E.pairSnd c) o = E.pairBlock c o := rfl
  simp [pairCell, PhysEff.eff, hlive, gateJ, PhysEff.gateEff,
    E.partner_eq_none (t := ⟨E.pairRound c, E.pairRound_lt c⟩) hc hl,
    E.isTgt_eq_false (t := ⟨E.pairRound c, E.pairRound_lt c⟩) hc hl, injPl, hb]

end SingleShotBlocks.Phys.Spec

/-! ### The injection on the clock of the protocol -/

namespace SingleShotCSS.CSSProtocol

open HGPSSF FTQCLean.Tower

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
  {H : Matrix κ ι F2} {B Nt Ni : ℕ} (Pr : CSSProtocol H B Nt Ni)
  (hinj : Function.Injective (Sum.elim Pr.init₁ Pr.init₂)) (d : Pr.PhysData)

/-- **The injection round of a pair**: pair `c` is injected in round `period c'` of the engine,
`c' = finAddFlip c` the protocol step of its tower; this is the first round of protocol step
`c' + 1`. -/
theorem pairRound_physSpec (c : Fin (Nt + Ni)) :
    (Pr.physSpec hinj d).pairRound c = Pr.period * (finAddFlip c : ℕ) := by
  induction c using Fin.addCases with
  | left k =>
    simp [SingleShotBlocks.Phys.Spec.pairRound, physSpec, chain, SingleShotBlocks.TeleChain.start,
      finAddFlip_apply_castAdd, mul_add]
  | right j => simp [SingleShotBlocks.Phys.Spec.pairRound, physSpec, chain, finAddFlip_apply_natAdd]

/-- An engine cell of round `t` is at a time step after the first time step
`(period + t) (s S₀ + 2)` of the round on the clock of the protocol. -/
theorem le_layout_time_engine (l : EngineLoc (Qb κ ι) ((κ × ι) ⊕ (ι × κ)) B Pr.rounds Pr.S₀ Pr.s) :
    (Pr.period + (l.1 : ℕ)) * (Pr.s * Pr.S₀ + 2) + 1 ≤
      Pr.layout.time (Pr.protocolLocEquiv (.inl (.inl l))) := by
  rcases l with ⟨t, i, ⟨q, J⟩ | ⟨a, j⟩⟩
  · have := one_le_dataOffset (Pr.s * Pr.S₀) J
    simp [protocolLocEquiv, jointLocEquiv, clockLayout]
    omega
  · simp [protocolLocEquiv, jointLocEquiv, clockLayout]
    omega

/-- The gate-step cell of round `t` is at the time step `(period + t) (s S₀ + 2) + 1` on the clock
of the protocol, offset `1` of round `t` (`SingleShotSpace.dataOffset`). -/
theorem layout_time_gateStep (t : Fin Pr.rounds) (i : Fin B) (q : Qb κ ι) :
    Pr.layout.time (Pr.protocolLocEquiv (.inl (.inl (t, i, .inl (q, Fin.last _))))) =
      (Pr.period + (t : ℕ)) * (Pr.s * Pr.S₀ + 2) + 1 := by
  simp [protocolLocEquiv, jointLocEquiv, clockLayout, dataOffset]

/-- The read-out of the round boundary `b` is at the time step `(period + b) (s S₀ + 2)` on the
clock of the protocol, offset `0` of round `b`. -/
theorem layout_time_readout (r : RLoc (Fin B) (Qb κ ι) Pr.rounds) :
    Pr.layout.time (Pr.protocolLocEquiv (.inl (.inr r))) =
      (Pr.period + (r.1 : ℕ)) * (Pr.s * Pr.S₀ + 2) := by
  simp [protocolLocEquiv, jointLocEquiv, clockLayout]

/-- The read-out of the boundary of the injection round of pair `c` is at the time step
`(c' + 1) period (s S₀ + 2)` on the clock, `c' = finAddFlip c`. -/
theorem layout_time_readout_pairRound (c : Fin (Nt + Ni)) (i : Fin B) (q : Qb κ ι) :
    Pr.layout.time (Pr.protocolLocEquiv (.inl (.inr
      (⟨(Pr.physSpec hinj d).pairRound c, by have := (Pr.physSpec hinj d).pairRound_lt c; omega⟩,
        (i, q))))) = ((finAddFlip c : ℕ) + 1) * (Pr.period * (Pr.s * Pr.S₀ + 2)) := by
  rw [layout_time_readout]
  simp only [pairRound_physSpec]
  ring

/-- **The injection on the clock of the protocol** (Gottesman `arXiv:1310.2984v3`, line 95 and
Sections 6–7): write `t₀ = (c' + 1) period (s S₀ + 2)`, `c' = finAddFlip c` the protocol step of
the tower of pair `c`. Under the guarantee `tower_end` of the protocol,
* every location of the tower of pair `c` is at the time step `t₀` or before;
* every location of the program `Spec.progJ` of the engine acting on qubit `o` of pair `c` is a
  counted location at a time step after `t₀`;
* the first of them, the gate-step wait `Spec.pairCell c o`
  (`Spec.exists_progJ_eq_pairCell`), is at the time step `t₀ + 1`. -/
theorem time_pairName {space : ℝ} {C : ℕ} {C' : ℝ} {sc K' : ℕ} {pT ε : ℝ}
    (G : Pr.Guarantee space C C' sc K' pT ε) (c : Fin (Nt + Ni)) (o : Qb κ ι ⊕ Qb κ ι) :
    (∀ l, Pr.layout.time (.inr (.inr ⟨finAddFlip c, l⟩)) ≤
        ((finAddFlip c : ℕ) + 1) * (Pr.period * (Pr.s * Pr.S₀ + 2))) ∧
      (∀ x ∈ (Pr.physSpec hinj d).progJ, (Pr.physSpec hinj d).pairName c o ∈ x.2.supp →
        ∃ l, x.1 = .inl l ∧ ((finAddFlip c : ℕ) + 1) * (Pr.period * (Pr.s * Pr.S₀ + 2)) <
          Pr.layout.time (Pr.protocolLocEquiv (.inl l))) ∧
      Pr.layout.time (Pr.protocolLocEquiv (.inl (.inl ((Pr.physSpec hinj d).pairCell c o)))) =
        ((finAddFlip c : ℕ) + 1) * (Pr.period * (Pr.s * Pr.S₀ + 2)) + 1 := by
  have hK : ((finAddFlip c : ℕ) + 1) * (Pr.period * (Pr.s * Pr.S₀ + 2)) =
      (Pr.period + Pr.period * (finAddFlip c : ℕ)) * (Pr.s * Pr.S₀ + 2) := by ring
  refine ⟨fun l => ?_, fun x hx h => ?_, ?_⟩
  · have h1 := G.tower_end (finAddFlip c)
    have h2 := (Steane.towerSched (Pr.prep (finAddFlip (finAddFlip c))).X Pr.level).time_lt_depth l
    simp only [clockLayout, windowLayout]
    omega
  · rcases (Pr.physSpec hinj d).pairRound_le_of_mem_progJ c hx h with ⟨l, hl, hle⟩ | ⟨r, hr, hlt⟩
    · refine ⟨.inl l, hl, ?_⟩
      have h1 := Pr.le_layout_time_engine l
      rw [pairRound_physSpec] at hle
      have h2 := Nat.mul_le_mul_right (Pr.s * Pr.S₀ + 2)
        (Nat.add_le_add_left hle Pr.period)
      refine lt_of_lt_of_le ?_ h1
      omega
    · refine ⟨.inr r, hr, ?_⟩
      refine lt_of_lt_of_le ?_ (Pr.layout_time_readout r).ge
      rw [pairRound_physSpec] at hlt
      have h2 := Nat.mul_le_mul_right (Pr.s * Pr.S₀ + 2)
        (show Pr.period + Pr.period * (finAddFlip c : ℕ) + 1 ≤ Pr.period + (r.1 : ℕ) by omega)
      rw [Nat.add_mul, one_mul] at h2
      omega
  · refine (Pr.layout_time_gateStep _ _ _).trans ?_
    rw [Fin.val_mk, pairRound_physSpec, hK]

/-- **No time step without a location between a tower and the engine** (Gottesman
`arXiv:1310.2984v3`, line 95: every qubit is in some location at every time step; Sections 6–7).
Write `t₀ = (c' + 1) period (s S₀ + 2)`, `c' = finAddFlip c`, and `q` for the output qubit `o` of
the Steane tower of protocol step `c'` (the tower of pair `c`), a qubit of the summand
`Σ k, (tower k).Q` of the clock. Under the guarantee `tower_end` of the protocol:
* some location of the tower acts on `q`;
* from the time step of any location of the tower acting on `q` to `t₀`, at every time step some
  counted location of the clock (`layout`) acts on `q`: the schedule `Steane.towerSched` is wait
  complete for the output qubits (`Steane.isWaitComplete_towerSched`) and its last time step is
  `t₀`;
* the first location of the program `Spec.progJ` acting on the pair qubit `Spec.pairName c o` is
  the gate-step wait `Spec.pairCell c o` (no location before it acts on that qubit), and it is at
  the time step `t₀ + 1`.

So once the output qubit `o` of the tower is identified with the pair qubit `Spec.pairName c o`,
the qubit has a location at every time step from its first location in the tower on. That
identification is a convention: on the clock `q` and the data qubit of the receiving block are
distinct qubits, the program names the pair qubit by the lifetime of that data qubit started by
pair `c`, the two are matched by the index `o` of the output map of the tower, and no location
effects the transfer. The clock also counts, at `t₀`, a read-out location on the data qubit of the
receiving block that is not a location of the program (`Spec.lR_pairRound_notMem`). -/
theorem located_pairName {space : ℝ} {C : ℕ} {C' : ℝ} {sc K' : ℕ} {pT ε : ℝ}
    (G : Pr.Guarantee space C C' sc K' pT ε) (c : Fin (Nt + Ni)) (o : Qb κ ι ⊕ Qb κ ι) :
    (∃ l₀ : (Pr.tower (finAddFlip c)).Loc,
        (Steane.tower (Pr.prep (finAddFlip (finAddFlip c))).X Pr.level).out o ∈
          ((Pr.tower (finAddFlip c)).frag.op l₀).support) ∧
      (∀ l₀ : (Pr.tower (finAddFlip c)).Loc,
        (Steane.tower (Pr.prep (finAddFlip (finAddFlip c))).X Pr.level).out o ∈
          ((Pr.tower (finAddFlip c)).frag.op l₀).support →
        ∀ u, Pr.layout.time (.inr (.inr ⟨finAddFlip c, l₀⟩)) ≤ u →
          u ≤ ((finAddFlip c : ℕ) + 1) * (Pr.period * (Pr.s * Pr.S₀ + 2)) →
          ∃ l, Sum.inr (Sum.inr ⟨finAddFlip c,
              (Steane.tower (Pr.prep (finAddFlip (finAddFlip c))).X Pr.level).out o⟩) ∈
            Pr.layout.qubits l ∧ Pr.layout.time l = u) ∧
      (∃ A R, (Pr.physSpec hinj d).progJ =
          A ++ (.inl (.inl ((Pr.physSpec hinj d).pairCell c o)),
            .wait ((Pr.physSpec hinj d).pairName c o)) :: R ∧
        ∀ x ∈ A, (Pr.physSpec hinj d).pairName c o ∉ x.2.supp) ∧
      Pr.layout.time (Pr.protocolLocEquiv (.inl (.inl ((Pr.physSpec hinj d).pairCell c o)))) =
        ((finAddFlip c : ℕ) + 1) * (Pr.period * (Pr.s * Pr.S₀ + 2)) + 1 := by
  have hX := (Pr.prep (finAddFlip (finAddFlip c))).isTowerPrep
  refine ⟨(Steane.isSound_steaneLevW hX.wellFormed hX.out_mem hX.not_isMeas (S := ⊤)
      (fun _ _ => Submodule.mem_top) Pr.level).out_mem o, fun l₀ hl₀ u h₁ h₂ => ?_,
    (Pr.physSpec hinj d).exists_progJ_eq_pairCell c o, (Pr.time_pairName hinj d G c o).2.2⟩
  have hend := G.tower_end (finAddFlip c)
  obtain ⟨l, hl, hlt⟩ := (Steane.isWaitComplete_towerSched (Pr.prep (finAddFlip (finAddFlip c))).X
    Pr.level).exists_add_time_eq
    (mem_map_of_mem _ (mem_univ o)) hl₀ (st := Pr.towerStart (finAddFlip c)) h₁ (by omega)
  exact ⟨.inr (.inr ⟨finAddFlip c, l⟩), mem_map_of_mem _ (mem_map_of_mem _ hl), hlt⟩

/-- **No time step without a location between a menu tower and the engine** (Gottesman
`arXiv:1310.2984v3`, line 95; Sections 6–7): the statement of `located_pairName` for the towers of
a menu (`menuLayout`) whose schedules are wait complete for their output qubits. Let `t` be a menu
tower, `c = menuSlot t` the slot of its pair, `t₀ = (menuStep t + 1) period (s S₀ + 2)` the first
time step of the protocol step in which pair `c` is injected, and `q` the output qubit `o` of
tower `t`. From the time step of any location of the tower acting on `q` to `t₀`, at every time
step some counted location of the menu acts on `q` (`MenuGuarantee.out_located`); the first
location of the program `Spec.progJ` acting on the pair qubit `Spec.pairName c o` is the gate-step
wait `Spec.pairCell c o`, at the time step `t₀ + 1` of the clock of the menu. The identification
of `q` with `Spec.pairName c o` is the convention described at `located_pairName`. -/
theorem menu_located_pairName {alt : Fin Nt → PairPrep H}
    {Zs : Fin (Nt + Ni) → PairTower Unit (Qb κ ι)} {C : ℕ} {C' : ℝ}
    (h : Pr.MenuGuarantee alt Zs C C')
    (hwc : ∀ t, (Pr.menuPT alt Zs t).sched.IsWaitComplete (univ.map (Pr.menuPT alt Zs t).out.out))
    (t : Fin (Nt + Ni + Nt)) (o : Qb κ ι ⊕ Qb κ ι) :
    (∀ l₀ : (Pr.menuTowers alt Zs t).Loc,
        (Pr.menuPT alt Zs t).out.out o ∈ ((Pr.menuTowers alt Zs t).frag.op l₀).support →
        ∀ u, (Pr.menuLayout alt Zs).time (.inr (.inr ⟨t, l₀⟩)) ≤ u →
          u ≤ ((menuStep Nt Ni t : ℕ) + 1) * (Pr.period * (Pr.s * Pr.S₀ + 2)) →
          ∃ l, Sum.inr (Sum.inr ⟨t, (Pr.menuPT alt Zs t).out.out o⟩) ∈
            (Pr.menuLayout alt Zs).qubits l ∧ (Pr.menuLayout alt Zs).time l = u) ∧
      (∃ A R, (Pr.physSpec hinj d).progJ =
          A ++ (.inl (.inl ((Pr.physSpec hinj d).pairCell (menuSlot Nt Ni t) o)),
            .wait ((Pr.physSpec hinj d).pairName (menuSlot Nt Ni t) o)) :: R ∧
        ∀ x ∈ A, (Pr.physSpec hinj d).pairName (menuSlot Nt Ni t) o ∉ x.2.supp) ∧
      (Pr.menuLayout alt Zs).time (.inl ((Pr.physSpec hinj d).pairCell (menuSlot Nt Ni t) o)) =
        ((menuStep Nt Ni t : ℕ) + 1) * (Pr.period * (Pr.s * Pr.S₀ + 2)) + 1 := by
  refine ⟨fun l₀ hl₀ u h₁ h₂ => ?_, (Pr.physSpec hinj d).exists_progJ_eq_pairCell _ o, ?_⟩
  · rcases h₁.eq_or_lt with h₁ | h₁
    · exact ⟨.inr (.inr ⟨t, l₀⟩), mem_map_of_mem _ (mem_map_of_mem _ hl₀), h₁⟩
    · exact MenuGuarantee.out_located Pr h hwc t o l₀ hl₀ h₁ h₂
  · have hsS : (Pr.physSpec hinj d).s * (Pr.physSpec hinj d).S₀ = Pr.s * Pr.S₀ := rfl
    simp [clockLayout, dataOffset, SingleShotBlocks.Phys.Spec.pairCell,
      SingleShotBlocks.Phys.Spec.gateJ, pairRound_physSpec, menuStep, hsS]
    ring

end SingleShotCSS.CSSProtocol
