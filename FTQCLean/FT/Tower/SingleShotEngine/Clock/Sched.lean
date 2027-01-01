/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.SingleShotEngine.Clock.Order

/-!
# The clock of the protocol is a schedule of the engine program

Gottesman (`arXiv:1310.2984v3`, line 95 of the source) works in the basic model in which the
gates of one time step act in parallel on disjoint qubits. The depth of the protocol of
`FTQCLean.FT.ConstantOverhead.HGP.Protocol` is read off its clock (`SingleShotSpace.clockLayout`):
the counted engine locations of round `t` at the time steps `(P₀ + t) (s S₀ + 2) + o`, with the
offset `o = 0` for the read-outs, `1` for the gate step and `2, …, s S₀ + 1` for the steps of the
staggered extraction. This file shows that this clock is a schedule of the program
`SingleShotBlocks.Phys.Spec.prog` of the engine, the program whose records are analysed.

* `Spec.clockTime P₀`: the time step of a label on the clock with the engine starting at round
  `P₀` (the counted labels, engine cells and read-outs, as in `SingleShotSpace.clockLayout`; all
  other labels at `0`).
* `Spec.clockTime_mem_window`: a counted label of round `t` is inside the `s S₀ + 2` time steps of
  round `t`.
* `Spec.clockTime_le`: every label is on the clock no later than the read-out at the end of the
  last round.
* `Spec.pairwise_prog_clockTime`: **the clock is a schedule of the engine program**: for two
  counted operations of the program acting on a common qubit (a qubit of the program supports
  `Op.supp`, both qubits of a `CNOT`), the earlier one in program order is at a strictly smaller
  time step.
* `Spec.clockTime_ne_of_shared`: two distinct counted operations of the program at one time step
  act on disjoint qubits.

The support of an operation, not the qubit the clock layout assigns to its label, is what is
compared: a transversal `CNOT` carries the label of the gate-step cell of its control block but
also acts on the target block, and a `CNOT` of the extraction carries the label of an ancilla
cell but also acts on a data qubit. The partner block of a transversal `CNOT` (the first ancilla
block of a gate, the target block of a link) has no operation of its own at the gate step: the
waits of the gate step skip the blocks of the `CNOT`s, and its cell is acted on by that `CNOT`
only (`Spec.existsUnique_progJ_of_partnerCell`, `Spec.cell_trichotomy`).

Not covered here: the locations of the towers (scheduled by `SingleShotSpace.windowLayout`), and
the fault-free operations of the pairs (the encoding networks, the injection waits) and the
initial preparations, which carry no counted label (their time step on the clock is set to `0`);
the injection is placed on the clock by `SingleShotCSS.CSSProtocol.time_pairName`.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
Quantum Inf. Comput. 14, 1338–1372 (2014), `arXiv:1310.2984v3`, line 95 (the basic model: gates
of one time step in parallel on disjoint qubits) and Sections 5–7.
-/

open Finset CSSTower CSSTower.BlockProg CSSTower.ExtProg ExtractionSchedule SingleShotCirc
  SingleShotSpace

namespace SingleShotBlocks.Phys.Spec

variable {B T Nt Ni : ℕ} {Q CX CZ : Type} [Fintype Q] [DecidableEq Q]
  (E : Spec B T Nt Ni Q CX CZ)

/-! ### The clock time of a label -/

/-- **The clock time of a label**, with the engine starting at round `P₀` of the clock: the data
cell of round `t` at step `J` at `(P₀ + t) (s S₀ + 2) + dataOffset (s S₀) J` (offset `1` for the
gate step, `J + 2` for the extraction step `J`), the ancilla cell of block `i` at step `j` of its
slot at `(P₀ + t) (s S₀ + 2) + 2 + slot i · S₀ + j`, the read-out of the boundary `b` at
`(P₀ + b) (s S₀ + 2)`, as in `SingleShotSpace.clockLayout`; the labels that are not counted at
`0`. -/
def clockTime (P₀ : ℕ) : E.Lab → ℕ
  | .inl (.inl (t, _, .inl (_, j))) =>
      (P₀ + t) * (E.s * E.S₀ + 2) + dataOffset (E.s * E.S₀) j
  | .inl (.inl (t, i, .inr (_, j))) => (P₀ + t) * (E.s * E.S₀ + 2) + 2 + E.slot i * E.S₀ + j
  | .inl (.inr (b, _, _)) => (P₀ + b) * (E.s * E.S₀ + 2)
  | .inr _ => 0

/-- **A counted label**: an engine cell or a read-out, the labels carrying the faults and counted
among the locations of the protocol. -/
def Counted (l : E.Lab) : Prop :=
  ∃ c, l = .inl c

/-- The clock time of a data cell. -/
@[simp]
theorem clockTime_cellD (P₀ : ℕ) (t : Fin T) (i : Fin B) (q : Q) (J : Fin (E.s * E.S₀ + 1)) :
    E.clockTime P₀ (E.cellD t i q J) =
      (P₀ + t) * (E.s * E.S₀ + 2) + dataOffset (E.s * E.S₀) J :=
  rfl

/-- The clock time of an ancilla cell. -/
@[simp]
theorem clockTime_cellA (P₀ : ℕ) (t : Fin T) (i : Fin B) (a : CX ⊕ CZ) (j : Fin E.S₀) :
    E.clockTime P₀ (E.cellA t i a j) = (P₀ + t) * (E.s * E.S₀ + 2) + 2 + E.slot i * E.S₀ + j :=
  rfl

/-- The clock time of a read-out. -/
@[simp]
theorem clockTime_lR (P₀ : ℕ) (b : Fin (T + 1)) (i : Fin B) (q : Q) :
    E.clockTime P₀ (E.lR b i q) = (P₀ + b) * (E.s * E.S₀ + 2) :=
  rfl

/-- **Every label is on the clock no later than the last read-out**: with the engine starting at
round `P₀`, the clock time of a label is at most the time step `(P₀ + T) (s S₀ + 2)` of the
read-out at the end of the last round. -/
theorem clockTime_le (P₀ : ℕ) (l : E.Lab) : E.clockTime P₀ l ≤ (P₀ + T) * (E.s * E.S₀ + 2) := by
  rcases l with (⟨t, i, ⟨q, J⟩ | ⟨a, j⟩⟩ | ⟨b, i, q⟩) | l
  · have h₁ := dataOffset_lt (E.s * E.S₀) J
    have h₂ := Nat.mul_le_mul_right (E.s * E.S₀ + 2) (show P₀ + t + 1 ≤ P₀ + T by omega)
    rw [add_one_mul] at h₂
    simp only [clockTime]
    omega
  · have h₁ := slot_mul_add_lt (E.slot i).isLt j.isLt
    have h₂ := Nat.mul_le_mul_right (E.s * E.S₀ + 2) (show P₀ + t + 1 ≤ P₀ + T by omega)
    rw [add_one_mul] at h₂
    simp only [clockTime]
    omega
  · exact Nat.mul_le_mul_right _ (by omega)
  · exact Nat.zero_le _

/-- A preparation of an encoding network is not counted. -/
@[simp]
theorem not_counted_lEP (c : Fin (Nt + Ni)) (o : Q ⊕ Q) : ¬ E.Counted (E.lEP c o) := by
  rintro ⟨_, h⟩
  cases h

/-- A `CNOT` of an encoding network is not counted. -/
@[simp]
theorem not_counted_lEC (c : Fin (Nt + Ni)) (pr : (Q ⊕ Q) × (Q ⊕ Q)) :
    ¬ E.Counted (E.lEC c pr) := by
  rintro ⟨_, h⟩
  cases h

/-- An injection wait is not counted. -/
@[simp]
theorem not_counted_lI (c : Fin (Nt + Ni)) (o : Q ⊕ Q) : ¬ E.Counted (E.lI c o) := by
  rintro ⟨_, h⟩
  cases h

/-- An initial preparation is not counted. -/
@[simp]
theorem not_counted_l0 (iq : Fin B × Q) : ¬ E.Counted (E.l0 iq) := by
  rintro ⟨_, h⟩
  cases h

/-- The gate step is at offset `1` of its round. -/
theorem clockTime_cellD_gateJ (P₀ : ℕ) (t : Fin T) (i : Fin B) (q : Q) :
    E.clockTime P₀ (E.cellD t i q E.gateJ) = (P₀ + t) * (E.s * E.S₀ + 2) + 1 := by
  simp [gateJ, dataOffset]

/-- The extraction step `J` is at offset `J + 2` of its round. -/
theorem clockTime_cellD_of_lt (P₀ : ℕ) (t : Fin T) (i : Fin B) (q : Q)
    (J : Fin (E.s * E.S₀ + 1)) (hJ : (J : ℕ) < E.s * E.S₀) :
    E.clockTime P₀ (E.cellD t i q J) = (P₀ + t) * (E.s * E.S₀ + 2) + J + 2 := by
  simp [dataOffset, hJ, add_assoc]

/-- Step `j` of the slot of block `i` is at offset `2 + slot i · S₀ + j` of its round, for the
ancilla cells and for the waits of the idle data qubits alike. -/
theorem clockTime_slotLab (P₀ : ℕ) (t : Fin T) (i : Fin B) (y : ExtProg.Lab (CX ⊕ CZ) Q E.S₀) :
    E.clockTime P₀ (E.slotLab t i y) =
      (P₀ + t) * (E.s * E.S₀ + 2) + 2 + E.slot i * E.S₀ + y.step := by
  rcases y with ⟨a, j⟩ | ⟨q, j⟩
  · rfl
  · simp only [slotLab]
    rw [clockTime_cellD_of_lt _ _ _ _ _ _ (slot_mul_add_lt (E.slot i).isLt j.isLt)]
    simp only [ExtProg.Lab.step]
    omega

/-- **The window of a counted label**: a counted label of round `t` (`Spec.timeRank`) is inside
the `s S₀ + 2` time steps of round `t` on the clock. -/
theorem clockTime_mem_window {l : E.Lab} (h : E.Counted l) (P₀ : ℕ) :
    (P₀ + E.timeRank l) * (E.s * E.S₀ + 2) ≤ E.clockTime P₀ l ∧
      E.clockTime P₀ l < (P₀ + E.timeRank l + 1) * (E.s * E.S₀ + 2) := by
  obtain ⟨c, rfl⟩ := h
  rw [add_one_mul]
  rcases c with ⟨t, i, ⟨q, j⟩ | ⟨a, j⟩⟩ | ⟨b, i, q⟩
  · have := dataOffset_lt (E.s * E.S₀) j
    simp only [clockTime, timeRank]
    omega
  · have := slot_mul_add_lt (E.slot i).isLt j.isLt
    simp only [clockTime, timeRank]
    omega
  · simp only [clockTime, timeRank]
    omega

/-! ### Clock order of two operations -/

/-- **Clock order of two operations**: if both carry counted labels and act on a common qubit,
the first is at a strictly smaller time step than the second. -/
def ClockBefore (P₀ : ℕ) (x y : E.Lab × Op (Qubit B T Q CX CZ)) : Prop :=
  E.Counted x.1 → E.Counted y.1 → ∀ q ∈ x.2.supp, q ∈ y.2.supp →
    E.clockTime P₀ x.1 < E.clockTime P₀ y.1

variable {E}

/-- Two programs in clock order, every counted label of the first before the time step `c` and
every counted label of the second at `c` or later, concatenate to a program in clock order. -/
theorem pairwise_clockBefore_append {P₀ c : ℕ} {P P' : List (E.Lab × Op (Qubit B T Q CX CZ))}
    (h : P.Pairwise (E.ClockBefore P₀)) (h' : P'.Pairwise (E.ClockBefore P₀))
    (hP : ∀ x ∈ P, E.Counted x.1 → E.clockTime P₀ x.1 < c)
    (hP' : ∀ y ∈ P', E.Counted y.1 → c ≤ E.clockTime P₀ y.1) :
    (P ++ P').Pairwise (E.ClockBefore P₀) :=
  List.pairwise_append.2 ⟨h, h', fun x hx y hy cx cy _ _ _ =>
    (hP x hx cx).trans_le (hP' y hy cy)⟩

/-- A program with distinct labels in which operations on a common qubit have the same label
acts on pairwise disjoint qubits, hence is in clock order. -/
theorem pairwise_clockBefore_of_nodup {P₀ : ℕ} {P : List (E.Lab × Op (Qubit B T Q CX CZ))}
    (hP : (P.map Prod.fst).Nodup)
    (h : ∀ x ∈ P, ∀ y ∈ P, ∀ r ∈ x.2.supp, r ∈ y.2.supp → x.1 = y.1) :
    P.Pairwise (E.ClockBefore P₀) :=
  (List.pairwise_map.1 hP).imp_of_mem fun hx hy hne _ _ r hr hr' =>
    absurd (h _ hx _ hy r hr hr') hne

/-- A program acting on pairwise disjoint qubits is in clock order. -/
theorem pairwise_clockBefore_of_suppDisj {P₀ : ℕ} {P : List (E.Lab × Op (Qubit B T Q CX CZ))}
    (h : P.Pairwise SuppDisj) : P.Pairwise (E.ClockBefore P₀) :=
  h.imp fun hd _ _ r hr hr' => absurd hr' (hd r hr)

/-- A program without counted labels is in clock order. -/
theorem pairwise_clockBefore_of_not_counted {P₀ : ℕ}
    {P : List (E.Lab × Op (Qubit B T Q CX CZ))} (h : ∀ x ∈ P, ¬ E.Counted x.1) :
    P.Pairwise (E.ClockBefore P₀) :=
  List.pairwise_of_forall_mem_list fun x hx _ _ cx => absurd cx (h x hx)

variable (E)

/-! ### The operations of the segments -/

/-- The operations of the transversal `CNOT` of a gate. -/
theorem eq_of_mem_cnotSeg {t : Fin T} {x : E.Lab × Op (Qubit B T Q CX CZ)}
    (hx : x ∈ E.cnotSeg t) :
    ∃ k q, E.CnotAt t k ∧ x.1 = E.cellD t (E.chain.gate k).data q E.gateJ ∧
      x.2.supp = [.inl ((E.chain.gate k).data, q), .inl ((E.chain.gate k).anc₁, q)] := by
  simp only [cnotSeg, List.mem_flatMap, List.mem_finRange, true_and] at hx
  obtain ⟨k, hx⟩ := hx
  split_ifs at hx with h
  · obtain ⟨q, -, rfl⟩ := List.mem_map.1 hx
    exact ⟨k, q, h, rfl, rfl⟩
  · simp at hx

/-- The operations of the transversal `CNOT` of a link. -/
theorem eq_of_mem_linkSeg {t : Fin T} {x : E.Lab × Op (Qubit B T Q CX CZ)}
    (hx : x ∈ E.linkSeg t) :
    ∃ k e q, E.LinkAt t k e ∧ x.1 = E.cellD t e.1 q E.gateJ ∧
      x.2.supp = [.inl (e.1, q), .inl (e.2, q)] := by
  simp only [linkSeg, List.mem_flatMap, List.mem_finRange, mem_toList, mem_univ, true_and] at hx
  obtain ⟨k, e, hx⟩ := hx
  split_ifs at hx with h
  · obtain ⟨q, -, rfl⟩ := List.mem_map.1 hx
    exact ⟨k, e, q, h, rfl, rfl⟩
  · simp at hx

/-- The waits of the gate step. -/
theorem eq_of_mem_gwaitSeg {t : Fin T} {x : E.Lab × Op (Qubit B T Q CX CZ)}
    (hx : x ∈ E.gwaitSeg t) :
    ∃ i q, ¬ E.InCnot t i ∧ ¬ E.InLink t i ∧ x.1 = E.cellD t i q E.gateJ ∧
      x.2.supp = [.inl (i, q)] := by
  simp only [gwaitSeg, List.mem_flatMap, List.mem_finRange, true_and] at hx
  obtain ⟨i, hx⟩ := hx
  split_ifs at hx with h
  · obtain ⟨q, -, rfl⟩ := List.mem_map.1 hx
    exact ⟨i, q, h.2.1, h.2.2, rfl, rfl⟩
  · simp at hx

/-- The waits of an extraction step outside the slot. -/
theorem eq_of_mem_idleStep {t : Fin T} {i : Fin B} {J : ℕ}
    {x : E.Lab × Op (Qubit B T Q CX CZ)} (hx : x ∈ E.idleStep t i J) :
    ∃ q, ∃ h : J < E.s * E.S₀,
      x = (E.cellD t i q ⟨J, by omega⟩, .wait (.inl (i, q))) := by
  unfold idleStep at hx
  split_ifs at hx with h
  · obtain ⟨q, -, rfl⟩ := List.mem_map.1 hx
    exact ⟨q, h, rfl⟩
  · simp at hx

/-- **The owner of a qubit at the gate step**: the block `i` whose gate-step cell labels the
operation acting on data block `j` at the gate step of round `t`: the data block of the gate
whose transversal `CNOT` acts on `j`, the control block of the link whose transversal `CNOT`
acts on `j`, or `j` itself when it waits. -/
def GateOwner (t : Fin T) (j i : Fin B) : Prop :=
  (∃ k, E.CnotAt t k ∧ (E.chain.gate k).data = i ∧
      (j = (E.chain.gate k).data ∨ j = (E.chain.gate k).anc₁)) ∨
    (∃ k e, E.LinkAt t k e ∧ e.1 = i ∧ (j = e.1 ∨ j = e.2)) ∨
    (¬ E.InCnot t j ∧ ¬ E.InLink t j ∧ j = i)

/-- **One owner per block and gate step**: a block is in at most one transversal `CNOT` of a
round (one gate or one link, never both), and a block in none waits. -/
theorem GateOwner.unique {t : Fin T} {j i i' : Fin B} (h : E.GateOwner t j i)
    (h' : E.GateOwner t j i') : i = i' := by
  rcases h with ⟨k, hk, rfl, hj⟩ | ⟨k, e, he, rfl, hj⟩ | ⟨hc, hl, rfl⟩ <;>
    rcases h' with ⟨k', hk', rfl, hj'⟩ | ⟨k', e', he', rfl, hj'⟩ | ⟨hc', hl', rfl⟩
  · rw [E.cnotAt_unique hk hk']
  · exact absurd he' (E.not_linkAt_of_cnotAt hk)
  · exact absurd ⟨k, hk, hj.elim (fun h => Or.inl h.symm) fun h => Or.inr h.symm⟩ hc'
  · exact absurd he (E.not_linkAt_of_cnotAt hk')
  · rw [(E.linkAt_unique he he').2]
  · exact absurd ⟨k, e, he, hj.elim (fun h => Or.inl h.symm) fun h => Or.inr h.symm⟩ hl'
  · exact absurd ⟨k', hk', hj'.elim (fun h => Or.inl h.symm) fun h => Or.inr h.symm⟩ hc
  · exact absurd ⟨k', e', he', hj'.elim (fun h => Or.inl h.symm) fun h => Or.inr h.symm⟩ hl
  · rfl

/-- **The operations of the gate step**: the gate-step cell of block `i` and qubit `q`, acting on
qubits `q` of blocks owned by `i`. -/
theorem exists_gateOwner {t : Fin T} {x : E.Lab × Op (Qubit B T Q CX CZ)}
    (hx : x ∈ E.cnotSeg t ++ E.linkSeg t ++ E.gwaitSeg t) :
    ∃ i q, x.1 = E.cellD t i q E.gateJ ∧
      ∀ r ∈ x.2.supp, ∃ j, r = .inl (j, q) ∧ E.GateOwner t j i := by
  rcases List.mem_append.1 hx with hx | hx
  · rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨k, q, hk, hl, hs⟩ := E.eq_of_mem_cnotSeg hx
      refine ⟨_, q, hl, fun r hr => ?_⟩
      rw [hs, List.mem_pair] at hr
      rcases hr with rfl | rfl
      · exact ⟨_, rfl, Or.inl ⟨k, hk, rfl, Or.inl rfl⟩⟩
      · exact ⟨_, rfl, Or.inl ⟨k, hk, rfl, Or.inr rfl⟩⟩
    · obtain ⟨k, e, q, he, hl, hs⟩ := E.eq_of_mem_linkSeg hx
      refine ⟨_, q, hl, fun r hr => ?_⟩
      rw [hs, List.mem_pair] at hr
      rcases hr with rfl | rfl
      · exact ⟨_, rfl, Or.inr (Or.inl ⟨k, e, he, rfl, Or.inl rfl⟩)⟩
      · exact ⟨_, rfl, Or.inr (Or.inl ⟨k, e, he, rfl, Or.inr rfl⟩)⟩
  · obtain ⟨i, q, hc, hl', hl, hs⟩ := E.eq_of_mem_gwaitSeg hx
    refine ⟨i, q, hl, fun r hr => ?_⟩
    rw [hs, List.mem_singleton] at hr
    exact ⟨i, hr, Or.inr (Or.inr ⟨hc, hl', rfl⟩)⟩

/-- **Operations of the gate step on a common qubit have the same label.** -/
theorem eq_of_mem_gateStep {t : Fin T} {x y : E.Lab × Op (Qubit B T Q CX CZ)}
    (hx : x ∈ E.cnotSeg t ++ E.linkSeg t ++ E.gwaitSeg t)
    (hy : y ∈ E.cnotSeg t ++ E.linkSeg t ++ E.gwaitSeg t) {r : Qubit B T Q CX CZ}
    (hr : r ∈ x.2.supp) (hr' : r ∈ y.2.supp) : x.1 = y.1 := by
  obtain ⟨i, q, hl, hs⟩ := E.exists_gateOwner hx
  obtain ⟨i', q', hl', hs'⟩ := E.exists_gateOwner hy
  obtain ⟨j, rfl, hj⟩ := hs r hr
  obtain ⟨j', he, hj'⟩ := hs' _ hr'
  simp only [Sum.inl.injEq, Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  rw [hl, hl', GateOwner.unique E hj hj']

/-! ### The extraction -/

/-- The waits of the idle steps `f J`, `J < n`, of block `i` for an increasing `f` are in clock
order. -/
theorem pairwise_idle (P₀ : ℕ) (t : Fin T) (i : Fin B) {f : ℕ → ℕ} (hf : StrictMono f)
    (n : ℕ) :
    ((List.range n).flatMap fun J => E.idleStep t i (f J)).Pairwise (E.ClockBefore P₀) := by
  have hclk : ∀ J, ∀ x ∈ E.idleStep t i J,
      E.clockTime P₀ x.1 = (P₀ + t) * (E.s * E.S₀ + 2) + J + 2 := fun J x hx => by
    obtain ⟨q, h, rfl⟩ := E.eq_of_mem_idleStep hx
    exact E.clockTime_cellD_of_lt P₀ t i q _ h
  refine List.pairwise_flatMap.2 ⟨fun J _ => pairwise_clockBefore_of_nodup
    (E.nodup_idleStep t i (f J)) fun x hx y hy r hr hr' => ?_,
    (List.pairwise_lt_range (n := n)).imp fun hJ x hx y hy _ _ _ _ _ => ?_⟩
  · obtain ⟨q, h, rfl⟩ := E.eq_of_mem_idleStep hx
    obtain ⟨q', h', rfl⟩ := E.eq_of_mem_idleStep hy
    simp only [Op.supp, List.mem_singleton] at hr hr'
    rw [hr] at hr'
    simp only [Sum.inl.injEq, Prod.mk.injEq, true_and] at hr'
    rw [hr']
  · rw [hclk _ x hx, hclk _ y hy]
    have := hf hJ
    omega

variable [Fintype CX] [Fintype CZ]

/-- **The slot of block `i` is in clock order**: steps of the slot at increasing time steps, and
the operations of one step on disjoint qubits (`CSSTower.ExtProg.pairwise_layer`). -/
theorem pairwise_slotProg (P₀ : ℕ) (t : Fin T) (i : Fin B) :
    (slotProg (cssH E.HX E.HZ) (cssτ E.τX E.τZ) (E.slotLab t i) (slotQubits t i)).Pairwise
      (E.ClockBefore P₀) := by
  have hclk : ∀ j : Fin E.S₀, ∀ x ∈ layer (cssH E.HX E.HZ) (cssτ E.τX E.τZ) (E.slotLab t i)
      (slotQubits t i) j, E.clockTime P₀ x.1 =
        (P₀ + t) * (E.s * E.S₀ + 2) + 2 + E.slot i * E.S₀ + j := fun j x hx => by
    obtain ⟨y, hy, hxy⟩ := exists_step_of_mem_layer hx
    rw [hxy, clockTime_slotLab, hy]
  rw [slotProg, progUpTo]
  refine List.pairwise_flatMap.2 ⟨fun k _ => ?_,
    (List.pairwise_lt_range (n := E.S₀)).imp fun hk x hx y hy _ _ _ _ _ => ?_⟩
  · split_ifs with h
    · exact pairwise_clockBefore_of_suppDisj
        ((pairwise_layer E.evenOrder.sched.valid (E.slotLab_injective t i) _).imp And.left)
    · exact List.Pairwise.nil
  · rename_i k k'
    split_ifs at hx hy with h h'
    · rw [hclk _ x hx, hclk _ y hy]
      simp only
      omega
    · simp at hy
    · simp at hx
    · simp at hx

/-- **The extraction of block `i` is in clock order**: the idle steps before its slot, its slot,
the idle steps after its slot. -/
theorem pairwise_extBlk (P₀ : ℕ) (t : Fin T) (i : Fin B) :
    (E.extBlk t i).Pairwise (E.ClockBefore P₀) := by
  have hσ := add_one_mul (E.slot i : ℕ) E.S₀
  set b := (P₀ + (t : ℕ)) * (E.s * E.S₀ + 2)
  have hidle : ∀ J, ∀ x ∈ E.idleStep t i J, E.clockTime P₀ x.1 = b + J + 2 := fun J x hx => by
    obtain ⟨q, h, rfl⟩ := E.eq_of_mem_idleStep hx
    exact E.clockTime_cellD_of_lt P₀ t i q _ h
  have hslot : ∀ x ∈ slotProg (cssH E.HX E.HZ) (cssτ E.τX E.τZ) (E.slotLab t i)
      (slotQubits t i), b + 2 + E.slot i * E.S₀ ≤ E.clockTime P₀ x.1 ∧
        E.clockTime P₀ x.1 < b + 2 + (E.slot i + 1) * E.S₀ := fun x hx => by
    obtain ⟨j, -, hj⟩ := mem_progUpTo _ _ _ _ hx
    obtain ⟨y, hy, hxy⟩ := exists_step_of_mem_layer hj
    rw [hxy, clockTime_slotLab, hy]
    have := j.isLt
    omega
  refine pairwise_clockBefore_append (c := b + 2 + (E.slot i + 1) * E.S₀)
    (pairwise_clockBefore_append (c := b + 2 + E.slot i * E.S₀)
      (E.pairwise_idle P₀ t i (f := fun J => J) strictMono_id _) (E.pairwise_slotProg P₀ t i)
      (fun x hx _ => ?_) fun x hx _ => (hslot x hx).1)
    (E.pairwise_idle P₀ t i (fun _ _ h => Nat.add_lt_add_left h _) _) (fun x hx _ => ?_)
    fun x hx _ => ?_
  · obtain ⟨J, hJ, hx⟩ := List.mem_flatMap.1 hx
    rw [hidle J x hx]
    have := List.mem_range.1 hJ
    omega
  · rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨J, hJ, hx⟩ := List.mem_flatMap.1 hx
      rw [hidle J x hx]
      have := List.mem_range.1 hJ
      have := Nat.mul_le_mul_right E.S₀ (show (E.slot i : ℕ) ≤ E.slot i + 1 by omega)
      omega
    · exact (hslot x hx).2
  · obtain ⟨J, -, hx⟩ := List.mem_flatMap.1 hx
    rw [hidle _ x hx]
    omega

/-- **The extraction of round `t` is in clock order**: the extraction of distinct blocks acts on
disjoint qubits. -/
theorem pairwise_extSeg (P₀ : ℕ) (t : Fin T) : (E.extSeg t).Pairwise (E.ClockBefore P₀) := by
  have hmem : ∀ i, ∀ x ∈ (if E.live t i = true then E.extBlk t i else []), x ∈ E.extBlk t i :=
    fun i x hx => by
      split_ifs at hx
      · exact hx
      · simp at hx
  refine List.pairwise_flatMap.2 ⟨fun i _ => ?_, (List.nodup_finRange B).pairwise_of_forall_ne
    fun i _ i' _ hii x hx y hy _ _ r hr hr' => ?_⟩
  · split_ifs
    · exact E.pairwise_extBlk P₀ t i
    · exact List.Pairwise.nil
  · exfalso
    rcases E.supp_extBlk_blockQ (hmem i x hx) hr with ⟨q, rfl⟩ | ⟨a, rfl⟩ <;>
      rcases E.supp_extBlk_blockQ (hmem i' y hy) hr' with ⟨q', h⟩ | ⟨a', h⟩ <;>
      simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq] at h
    · exact hii h.1
    · exact hii h.2.1

/-! ### One round -/

/-- **One round is in clock order** (the form with `Spec.ClockBefore`). -/
theorem pairwise_roundProg_clockBefore (P₀ : ℕ) (t : Fin T) :
    (E.roundProg t).Pairwise (E.ClockBefore P₀) := by
  set b := (P₀ + (t : ℕ)) * (E.s * E.S₀ + 2)
  have hR : ∀ x ∈ E.readSeg t, E.clockTime P₀ x.1 = b := fun x hx => by
    obtain ⟨i, q, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ := E.mem_readSeg hx <;> simp [b]
  have hI : ∀ x ∈ E.injSeg t, ¬ E.Counted x.1 := fun x hx => by
    obtain ⟨c, -, ⟨o, h⟩ | ⟨pr, h⟩ | ⟨o, h⟩⟩ := fst_injSeg hx <;> simp [h]
  have hG : ∀ x ∈ E.cnotSeg t ++ E.linkSeg t ++ E.gwaitSeg t, E.clockTime P₀ x.1 = b + 1 :=
    fun x hx => by
      obtain ⟨i, q, hl, -⟩ := E.exists_gateOwner hx
      rw [hl, clockTime_cellD_gateJ]
  have hX : ∀ x ∈ E.extSeg t, b + 2 ≤ E.clockTime P₀ x.1 := fun x hx => by
    obtain ⟨i, -, ⟨q, J, hJ, h⟩ | ⟨a, j, h⟩⟩ := fst_extSeg hx
    · rw [h, clockTime_cellD_of_lt _ _ _ _ _ _ hJ]
      omega
    · rw [h, clockTime_cellA]
      omega
  have heq : E.roundProg t = (E.readSeg t ++ E.injSeg t) ++
      (E.cnotSeg t ++ E.linkSeg t ++ E.gwaitSeg t) ++ E.extSeg t := by
    simp only [roundProg, List.append_assoc]
  have hnd := E.nodup_roundProg t
  rw [heq] at hnd
  have hRI : (E.readSeg t ++ E.injSeg t).Pairwise (E.ClockBefore P₀) :=
    pairwise_clockBefore_append (c := b + 1)
      (pairwise_clockBefore_of_nodup (E.nodup_readSeg t) fun x hx y hy r hr hr' => by
        obtain ⟨i, q, ⟨h₁, rfl⟩ | ⟨h₁, rfl⟩⟩ := E.mem_readSeg hx <;>
          obtain ⟨i', q', ⟨h₂, rfl⟩ | ⟨h₂, rfl⟩⟩ := E.mem_readSeg hy <;>
          simp only [Op.supp, List.mem_singleton] at hr hr' <;>
          rw [hr] at hr' <;>
          simp only [Sum.inl.injEq, Prod.mk.injEq] at hr' <;>
          obtain ⟨rfl, rfl⟩ := hr'
        · rfl
        · exact absurd h₂ (E.not_waitAt_of_readAt h₁)
        · exact absurd h₁ (E.not_waitAt_of_readAt h₂)
        · rfl)
      (pairwise_clockBefore_of_not_counted hI) (fun x hx _ => by rw [hR x hx]; omega)
      fun y hy cy => absurd cy (hI y hy)
  have hGp : (E.cnotSeg t ++ E.linkSeg t ++ E.gwaitSeg t).Pairwise (E.ClockBefore P₀) :=
    pairwise_clockBefore_of_nodup
      (hnd.sublist ((List.infix_append _ _ _).sublist.map Prod.fst))
      fun x hx y hy r hr hr' => E.eq_of_mem_gateStep hx hy hr hr'
  rw [heq]
  refine pairwise_clockBefore_append (c := b + 2)
    (pairwise_clockBefore_append (c := b + 1) hRI hGp ?_ fun y hy _ => (hG y hy).ge)
    (E.pairwise_extSeg P₀ t) ?_ fun y hy _ => hX y hy
  · intro x hx cx
    rcases List.mem_append.1 hx with hx | hx
    · rw [hR x hx]
      omega
    · exact absurd cx (hI x hx)
  · intro x hx cx
    rcases List.mem_append.1 hx with hx | hx
    · rcases List.mem_append.1 hx with hx | hx
      · rw [hR x hx]
        omega
      · exact absurd cx (hI x hx)
    · rw [hG x hx]
      omega

/-- **One round of the engine is scheduled by the clock**: for two counted operations of round
`t` acting on a common qubit, the earlier one in program order is at a strictly smaller time
step. -/
theorem pairwise_roundProg_clockTime (P₀ : ℕ) (t : Fin T) :
    (E.roundProg t).Pairwise fun x y => E.Counted x.1 → E.Counted y.1 →
      ∀ q ∈ x.2.supp, q ∈ y.2.supp → E.clockTime P₀ x.1 < E.clockTime P₀ y.1 :=
  E.pairwise_roundProg_clockBefore P₀ t

/-! ### The program -/

/-- The first `n` rounds are in clock order. -/
theorem pairwise_roundsUpTo_clockBefore (P₀ n : ℕ) :
    (E.roundsUpTo n).Pairwise (E.ClockBefore P₀) := by
  induction n with
  | zero => simp [roundsUpTo]
  | succ n ih =>
    rw [E.roundsUpTo_succ]
    refine pairwise_clockBefore_append (c := (P₀ + n) * (E.s * E.S₀ + 2)) ih ?_
      (fun x hx cx => ?_) fun y hy cy => ?_
    · split_ifs with h
      · exact E.pairwise_roundProg_clockBefore P₀ _
      · exact List.Pairwise.nil
    · have h1 := (E.clockTime_mem_window cx P₀).2
      have h2 := Nat.mul_le_mul_right (E.s * E.S₀ + 2)
        (show P₀ + E.timeRank x.1 + 1 ≤ P₀ + n by
          have := E.timeRank_lt_of_mem_roundsUpTo hx
          omega)
      omega
    · split_ifs at hy with h
      · have h1 := (E.clockTime_mem_window cy P₀).1
        rwa [E.timeRank_of_mem_roundProg hy] at h1
      · simp at hy

/-- **The clock is a schedule of the engine program** (the form with `Spec.ClockBefore`). -/
theorem pairwise_prog_clockBefore (P₀ : ℕ) : E.prog.Pairwise (E.ClockBefore P₀) := by
  have hinit : ∀ x ∈ E.initSeg, ¬ E.Counted x.1 := fun x hx => by
    obtain ⟨iq, -, rfl⟩ := List.mem_map.1 hx
    exact E.not_counted_l0 iq
  have hfin : ∀ y ∈ E.finalSeg, E.clockTime P₀ y.1 = (P₀ + T) * (E.s * E.S₀ + 2) :=
    fun y hy => by
      obtain ⟨i, q, rfl⟩ := E.eq_of_mem_finalSeg hy
      simp
  refine pairwise_clockBefore_append (c := (P₀ + T) * (E.s * E.S₀ + 2))
    (pairwise_clockBefore_append (c := 0) (pairwise_clockBefore_of_not_counted hinit)
      (E.pairwise_roundsUpTo_clockBefore P₀ T) (fun x hx cx => absurd cx (hinit x hx))
      fun _ _ _ => Nat.zero_le _)
    (pairwise_clockBefore_of_nodup E.nodup_finalSeg fun x hx y hy r hr hr' => ?_)
    (fun x hx cx => ?_) fun y hy _ => (hfin y hy).ge
  · obtain ⟨i, q, rfl⟩ := E.eq_of_mem_finalSeg hx
    obtain ⟨i', q', rfl⟩ := E.eq_of_mem_finalSeg hy
    simp only [Op.supp, List.mem_singleton] at hr hr'
    rw [hr] at hr'
    simp only [Sum.inl.injEq, Prod.mk.injEq] at hr'
    rw [hr'.1, hr'.2]
  · rcases List.mem_append.1 hx with hx | hx
    · exact absurd cx (hinit x hx)
    · have h1 := (E.clockTime_mem_window cx P₀).2
      have h2 := Nat.mul_le_mul_right (E.s * E.S₀ + 2)
        (show P₀ + E.timeRank x.1 + 1 ≤ P₀ + T by
          have := E.timeRank_lt_of_mem_roundsUpTo hx
          omega)
      omega

/-- **The clock is a schedule of the engine program** (Gottesman `arXiv:1310.2984v3`, line 95:
the gates of one time step act in parallel on disjoint qubits): for two counted operations of
the program of the engine acting on a common qubit, the earlier one in program order is at a
strictly smaller time step of the clock. -/
theorem pairwise_prog_clockTime (P₀ : ℕ) :
    E.prog.Pairwise fun x y => E.Counted x.1 → E.Counted y.1 →
      ∀ q ∈ x.2.supp, q ∈ y.2.supp → E.clockTime P₀ x.1 < E.clockTime P₀ y.1 :=
  E.pairwise_prog_clockBefore P₀

/-- **Operations at one time step act on disjoint qubits**: two distinct counted operations of
the program of the engine acting on a common qubit are at different time steps of the clock. -/
theorem clockTime_ne_of_shared (P₀ : ℕ) {x y : E.Lab × Op (Qubit B T Q CX CZ)}
    (hx : x ∈ E.prog) (hy : y ∈ E.prog) (hxy : x ≠ y) (cx : E.Counted x.1)
    (cy : E.Counted y.1) {q : Qubit B T Q CX CZ} (hqx : q ∈ x.2.supp) (hqy : q ∈ y.2.supp) :
    E.clockTime P₀ x.1 ≠ E.clockTime P₀ y.1 := by
  let S : E.Lab × Op (Qubit B T Q CX CZ) → E.Lab × Op (Qubit B T Q CX CZ) → Prop :=
    fun x y => E.ClockBefore P₀ x y ∨ E.ClockBefore P₀ y x
  have : Std.Symm S := ⟨fun _ _ h => h.symm⟩
  rcases ((E.pairwise_prog_clockBefore P₀).imp (S := S) Or.inl).forall hx hy hxy with h | h
  · exact (h cx cy q hqx hqy).ne
  · exact (h cy cx q hqy hqx).ne'

end SingleShotBlocks.Phys.Spec
