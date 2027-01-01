/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.SingleShotEngine.Clock.Sched

/-!
# The clock of the protocol is a schedule of the engine with the pairs as inputs

Gottesman (`arXiv:1310.2984v3`, line 95 of the source) works in the basic model in which the
gates of one time step act in parallel on disjoint qubits.
`FTQCLean.FT.Tower.SingleShotEngine.Clock.Sched` shows that the clock `Spec.clockTime` is a schedule
of the program `Spec.prog` of the engine on its counted labels. This file carries the statement to
the program `Spec.progJ`, the engine with the pairs as inputs (the program of the circuit
`Spec.circJ`), and reads it on the clocks of the protocol, `SingleShotCSS.CSSProtocol.layout` and
`SingleShotCSS.CSSProtocol.menuLayout`.

The program `Spec.progJ` has, besides the counted engine cells and read-outs, only the initial
preparations of the data qubits in `|0⟩` (`Spec.eq_l0_of_mem_progJ`): the encoding networks and
injection waits of the pairs are not in it. The initial preparations carry no time step of the
protocol clocks; `Spec.clockTime` puts them at `0`, and they stand at the start of the program.
They are inert: the lifetime an initial preparation starts is touched by no other operation
(`Spec.eq_l0_of_mem_supp_progJ`), and faults there would not change the law of the composite
(`Spec.towerLawPF_eq_towerLawP`).

## Main statements

* `CSSTower.pairwise_unfoldFrom_fst`: a relation between the labels of two locations on a common
  qubit, holding along a program, holds along its unfolding for locations on names with a common
  qubit.
* `SingleShotBlocks.Phys.Spec.pairwise_progJ_clockTime_fst`,
  `SingleShotBlocks.Phys.Spec.pairwise_progJ_clockTime`: along `Spec.progJ`, of two operations on
  names with a common qubit (in particular on a common name) the earlier one is at a time step not
  later than the later one, and at a strictly smaller time step when both are counted.
* `SingleShotBlocks.Phys.Spec.clockTime_pos`: once the engine starts at a positive round, the
  counted labels are at positive time steps.
* `SingleShotBlocks.Phys.Spec.disjoint_fst_of_clockTime_eq`,
  `SingleShotBlocks.Phys.Spec.disjoint_of_clockTime_eq`: once the engine starts at a positive
  round `P₀` of the clock, two distinct operations of `Spec.progJ` at one time step act on
  disjoint qubits, hence on disjoint names; the time step `0` holds exactly the initial
  preparations.
* `SingleShotCSS.CSSProtocol.layout_time_eq_clockTime`,
  `SingleShotCSS.CSSProtocol.menuLayout_time_eq_clockTime`: on the engine cells and read-outs both
  protocol clocks are `Spec.clockTime` with the engine starting at round `period`.
* `SingleShotCSS.CSSProtocol.pairwise_progJ_layout_time`,
  `SingleShotCSS.CSSProtocol.pairwise_progJ_menuLayout_time`: the schedule statement on the two
  protocol clocks.

## Not covered

The locations of the towers (scheduled by `SingleShotSpace.windowLayout`; their order relative to
the engine on the clock of a menu is `SingleShotCSS.CSSProtocol.menu_time_pairName`), the
relation of the cells of the clock to the qubits of the operations
(`FTQCLean.FT.Tower.SingleShotEngine.Clock.Cells`), and the classical computation of the protocol
(decoding, the choice of corrections and of bases), which has no time step on the clock.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
Quantum Inf. Comput. 14, 1338–1372 (2014), `arXiv:1310.2984v3`, line 95 (the basic model: gates
of one time step in parallel on disjoint qubits) and Sections 5–7.
-/

open Finset CSSTower CSSTower.BlockProg SingleShotCirc SingleShotSpace

namespace CSSTower

variable {Q L : Type} [DecidableEq Q]

/-- **Transfer of a schedule to the unfolding, on qubits**: if a relation `R` holds for the labels
of every two locations of `P`, in program order, that act on a common qubit, then it holds for the
labels of every two locations of the unfolding of `P`, in program order, that act on names with a
common qubit (possibly in different lifetimes). -/
theorem pairwise_unfoldFrom_fst {R : L → L → Prop} {P : List (L × Op Q)}
    (h : P.Pairwise fun x y => (∃ q ∈ x.2.supp, q ∈ y.2.supp) → R x.1 y.1)
    (cur : Q → Option L) :
    (unfoldFrom cur P).Pairwise fun x y =>
      (∃ n ∈ x.2.supp, ∃ n' ∈ y.2.supp, n.1 = n'.1) → R x.1 y.1 := by
  induction P generalizing cur with
  | nil => simp
  | cons x P ih =>
    rw [List.pairwise_cons] at h
    rw [unfoldFrom_cons, List.pairwise_cons]
    refine ⟨fun y' hy' ⟨n, hnx, n', hny, he⟩ => ?_, ih h.2 _⟩
    obtain ⟨y, hy, g, rfl⟩ := mem_unfoldFrom hy'
    rw [Op.supp_tagged, List.mem_map] at hnx hny
    obtain ⟨q, hq, rfl⟩ := hnx
    obtain ⟨q', hq', rfl⟩ := hny
    have hqq : q = q' := he
    subst hqq
    exact h.1 y hy ⟨q, hq, hq'⟩

end CSSTower

namespace SingleShotBlocks.Phys.Spec

variable {B T Nt Ni : ℕ} {Q CX CZ : Type} [Fintype Q] [DecidableEq Q]
  [Fintype CX] [DecidableEq CX] [Fintype CZ] [DecidableEq CZ]
  (E : Spec B T Nt Ni Q CX CZ)

/-! ### The schedule on the program with the pairs as inputs -/

omit [DecidableEq CX] [DecidableEq CZ] in
/-- **The operations of the program outside the pairs after the initial preparations are
counted.** -/
theorem counted_of_mem_rounds_finalSeg {y : E.Lab × Op (Qubit B T Q CX CZ)}
    (hy : y ∈ E.roundsUpTo T ++ E.finalSeg) (hp : E.isPair y.1 = false) : E.Counted y.1 := by
  have hprog : E.prog = E.initSeg ++ (E.roundsUpTo T ++ E.finalSeg) := List.append_assoc _ _ _
  have hy' : y ∈ E.prog := by
    rw [hprog]
    exact List.mem_append_right _ hy
  rcases E.lab_cases_of_mem_prog hy' with ⟨iq, rfl⟩ | ⟨b, i, q, hb, -⟩ | ⟨l, hl⟩ | hp'
  · have hnd := E.nodup_prog
    rw [hprog, List.map_append] at hnd
    have h0 : (E.l0 iq, Op.prep (.inl iq)) ∈ E.initSeg :=
      List.mem_map.2 ⟨iq, mem_toList.2 (mem_univ _), rfl⟩
    exact absurd rfl ((List.nodup_append.1 hnd).2.2 _ (List.mem_map_of_mem h0) _
      (List.mem_map_of_mem hy))
  · exact ⟨_, hb⟩
  · exact ⟨_, hl⟩
  · rw [hp] at hp'
    exact absurd hp' Bool.false_ne_true

omit [DecidableEq CX] [DecidableEq CZ] in
/-- **The clock on the program outside the pairs**: of two operations of `Spec.prog` outside the
pairs acting on a common qubit, the earlier one is at a time step not later than the later one,
and at a strictly smaller time step when both are counted. -/
theorem pairwise_prog_clockTime_le (P₀ : ℕ) :
    E.prog.Pairwise fun x y => (∃ q ∈ x.2.supp, q ∈ y.2.supp) →
      E.isPair x.1 = false → E.isPair y.1 = false →
        E.clockTime P₀ x.1 ≤ E.clockTime P₀ y.1 ∧
          (E.Counted x.1 → E.Counted y.1 → E.clockTime P₀ x.1 < E.clockTime P₀ y.1) := by
  have hprog : E.prog = E.initSeg ++ (E.roundsUpTo T ++ E.finalSeg) := List.append_assoc _ _ _
  have h0 : ∀ x ∈ E.initSeg, E.clockTime P₀ x.1 = 0 ∧ ¬ E.Counted x.1 := fun x hx => by
    obtain ⟨iq, -, rfl⟩ := List.mem_map.1 hx
    exact ⟨rfl, E.not_counted_l0 iq⟩
  have hP := E.pairwise_prog_clockBefore P₀
  rw [hprog, List.pairwise_append] at hP
  rw [hprog, List.pairwise_append]
  refine ⟨List.pairwise_of_forall_mem_list fun x hx y hy _ _ _ => ?_,
    hP.2.1.imp_of_mem fun hx hy hxy ⟨q, hqx, hqy⟩ px py => ?_, fun x hx y _ _ _ _ => ?_⟩
  · rw [(h0 x hx).1, (h0 y hy).1]
    exact ⟨le_rfl, fun cx => absurd cx (h0 x hx).2⟩
  · have h := hxy (E.counted_of_mem_rounds_finalSeg hx px)
      (E.counted_of_mem_rounds_finalSeg hy py) q hqx hqy
    exact ⟨h.le, fun _ _ => h⟩
  · rw [(h0 x hx).1]
    exact ⟨Nat.zero_le _, fun cx => absurd cx (h0 x hx).2⟩

/-- **The clock is a schedule of the engine with the pairs as inputs, on physical qubits**
(Gottesman `arXiv:1310.2984v3`, line 95): of two operations of `Spec.progJ` acting on names with a
common qubit, the earlier one in program order is at a time step not later than the later one,
and at a strictly smaller time step when both are counted. -/
theorem pairwise_progJ_clockTime_fst (P₀ : ℕ) :
    E.progJ.Pairwise fun x y => (∃ n ∈ x.2.supp, ∃ n' ∈ y.2.supp, n.1 = n'.1) →
      E.clockTime P₀ x.1 ≤ E.clockTime P₀ y.1 ∧
        (E.Counted x.1 → E.Counted y.1 → E.clockTime P₀ x.1 < E.clockTime P₀ y.1) := by
  have h := (pairwise_unfoldFrom_fst (R := fun l l' => E.isPair l = false →
      E.isPair l' = false → E.clockTime P₀ l ≤ E.clockTime P₀ l' ∧
        (E.Counted l → E.Counted l' → E.clockTime P₀ l < E.clockTime P₀ l'))
    (E.pairwise_prog_clockTime_le P₀) fun _ => none).filter (fun x => !E.isPair x.1)
  refine h.imp_of_mem fun hx hy hr hn => hr hn ?_ ?_
  · simpa using (List.mem_filter.1 hx).2
  · simpa using (List.mem_filter.1 hy).2

/-- **The clock is a schedule of the engine with the pairs as inputs** (Gottesman
`arXiv:1310.2984v3`, line 95): of two operations of `Spec.progJ` acting on a common name, the
earlier one in program order is at a time step not later than the later one, and at a strictly
smaller time step when both are counted. The only operations that are not counted are the
initial preparations (`Spec.eq_l0_of_mem_progJ`), at the time step `0`. This is the case of a
common name of `Spec.pairwise_progJ_clockTime_fst`. -/
theorem pairwise_progJ_clockTime (P₀ : ℕ) :
    E.progJ.Pairwise fun x y => (∃ n ∈ x.2.supp, n ∈ y.2.supp) →
      E.clockTime P₀ x.1 ≤ E.clockTime P₀ y.1 ∧
        (E.Counted x.1 → E.Counted y.1 → E.clockTime P₀ x.1 < E.clockTime P₀ y.1) :=
  (E.pairwise_progJ_clockTime_fst P₀).imp fun h ⟨n, hx, hy⟩ => h ⟨n, hx, n, hy, rfl⟩

/-- **The operations of `Spec.progJ` that are not counted are the initial preparations** of the
data qubits in `|0⟩`. -/
theorem eq_l0_of_mem_progJ {x : E.Lab × Op E.Name} (hx : x ∈ E.progJ) (hc : ¬ E.Counted x.1) :
    ∃ iq o, x = (E.l0 iq, .prep (.inl iq, o)) := by
  obtain ⟨hx, hp⟩ := List.mem_filter.1 hx
  obtain ⟨x₀, hx₀, g, rfl⟩ := mem_unfoldL hx
  rcases E.lab_cases_of_mem_prog hx₀ with ⟨iq, rfl⟩ | ⟨b, i, q, hb, -⟩ | ⟨l, hl⟩ | hp'
  · exact ⟨iq, _, rfl⟩
  · exact absurd ⟨_, hb⟩ hc
  · exact absurd ⟨_, hl⟩ hc
  · simp [hp'] at hp

omit [Fintype CX] [DecidableEq CX] [Fintype CZ] [DecidableEq CZ] in
/-- **The counted labels are after the time step `0`**: with the engine starting at a positive
round `P₀` of the clock, every counted label (an engine cell or a read-out) is at a positive time
step, in fact at `P₀ (s S₀ + 2)` or later; the time step `0` is left to the initial preparations
of the data qubits in `|0⟩`, which are not counted. -/
theorem clockTime_pos {P₀ : ℕ} (hP₀ : 0 < P₀) {l : E.Lab} (h : E.Counted l) :
    0 < E.clockTime P₀ l := by
  have h₁ := (E.clockTime_mem_window h P₀).1
  have h₂ : 0 < (P₀ + E.timeRank l) * (E.s * E.S₀ + 2) := Nat.mul_pos (by omega) (by omega)
  omega

/-- **Distinct counted operations of `Spec.progJ` at one time step act on disjoint physical
qubits**: the qubits of their names (the first components) are disjoint, so the two operations do
not act on two lifetimes of one qubit either. -/
theorem disjoint_fst_of_clockTime_eq_of_counted {P₀ : ℕ} {x y : E.Lab × Op E.Name}
    (hx : x ∈ E.progJ) (hy : y ∈ E.progJ) (hxy : x ≠ y) (cx : E.Counted x.1)
    (cy : E.Counted y.1) (ht : E.clockTime P₀ x.1 = E.clockTime P₀ y.1) :
    (x.2.supp.map Prod.fst).Disjoint (y.2.supp.map Prod.fst) := by
  intro r hrx hry
  obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hrx
  obtain ⟨n', hn', he⟩ := List.mem_map.1 hry
  let S : E.Lab × Op E.Name → E.Lab × Op E.Name → Prop := fun x y =>
    (∃ n ∈ x.2.supp, ∃ n' ∈ y.2.supp, n.1 = n'.1) → E.Counted x.1 → E.Counted y.1 →
      E.clockTime P₀ x.1 ≠ E.clockTime P₀ y.1
  have : Std.Symm S := ⟨fun _ _ h hn c c' => (h (by
    obtain ⟨n, h₁, n', h₂, he⟩ := hn
    exact ⟨n', h₂, n, h₁, he.symm⟩) c' c).symm⟩
  have hS := (E.pairwise_progJ_clockTime_fst P₀).imp (S := S) fun h hn c c' =>
    ((h hn).2 c c').ne
  exact hS.forall hx hy hxy ⟨n, hn, n', hn', he.symm⟩ cx cy ht

/-- **Operations at one time step act on disjoint physical qubits** (Gottesman
`arXiv:1310.2984v3`, line 95): with the engine starting at a positive round `P₀` of the clock, two
distinct operations of `Spec.progJ` at the same time step act on disjoint qubits (the first
components of their names). The time step `0` holds exactly the initial preparations, on distinct
data qubits. -/
theorem disjoint_fst_of_clockTime_eq {P₀ : ℕ} (hP₀ : 0 < P₀) {x y : E.Lab × Op E.Name}
    (hx : x ∈ E.progJ) (hy : y ∈ E.progJ) (hxy : x ≠ y)
    (ht : E.clockTime P₀ x.1 = E.clockTime P₀ y.1) :
    (x.2.supp.map Prod.fst).Disjoint (y.2.supp.map Prod.fst) := by
  by_cases cx : E.Counted x.1 <;> by_cases cy : E.Counted y.1
  · exact E.disjoint_fst_of_clockTime_eq_of_counted hx hy hxy cx cy ht
  · obtain ⟨iq, o, rfl⟩ := E.eq_l0_of_mem_progJ hy cy
    exact absurd ht (E.clockTime_pos hP₀ cx).ne'
  · obtain ⟨iq, o, rfl⟩ := E.eq_l0_of_mem_progJ hx cx
    exact absurd ht (E.clockTime_pos hP₀ cy).ne
  · intro r hrx hry
    obtain ⟨iq, o, rfl⟩ := E.eq_l0_of_mem_progJ hx cx
    obtain ⟨iq', o', rfl⟩ := E.eq_l0_of_mem_progJ hy cy
    simp only [Op.supp, List.map_cons, List.map_nil, List.mem_singleton] at hrx hry
    have hiq : iq = iq' := by
      have h := hrx.symm.trans hry
      simpa using h
    subst hiq
    exact hxy (List.inj_on_of_nodup_map E.nodup_progJ hx hy rfl)

/-- **Operations at one time step act on disjoint names** (Gottesman `arXiv:1310.2984v3`,
line 95): with the engine starting at a positive round `P₀` of the clock, two distinct operations
of `Spec.progJ` at the same time step act on disjoint names, since they act on disjoint qubits
(`Spec.disjoint_fst_of_clockTime_eq`). -/
theorem disjoint_of_clockTime_eq {P₀ : ℕ} (hP₀ : 0 < P₀) {x y : E.Lab × Op E.Name}
    (hx : x ∈ E.progJ) (hy : y ∈ E.progJ) (hxy : x ≠ y)
    (ht : E.clockTime P₀ x.1 = E.clockTime P₀ y.1) : x.2.supp.Disjoint y.2.supp :=
  fun _ hnx hny => E.disjoint_fst_of_clockTime_eq hP₀ hx hy hxy ht (List.mem_map_of_mem hnx)
    (List.mem_map_of_mem hny)

end SingleShotBlocks.Phys.Spec

/-! ### The clocks of the protocol -/

namespace SingleShotCSS.CSSProtocol

open HGPSSF FTQCLean.Tower

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
  {H : Matrix κ ι F2} {B Nt Ni : ℕ} (Pr : CSSProtocol H B Nt Ni)
  (hinj : Function.Injective (Sum.elim Pr.init₁ Pr.init₂)) (d : Pr.PhysData)

/-- **The clock of the protocol on the engine** is `Spec.clockTime` with the engine starting at
round `period`: the time step of a counted label (an engine cell or a read-out) on
`CSSProtocol.layout`. -/
theorem layout_time_eq_clockTime
    (c : EngineLoc (Qb κ ι) ((κ × ι) ⊕ (ι × κ)) B Pr.rounds Pr.S₀ Pr.s ⊕
      RLoc (Fin B) (Qb κ ι) Pr.rounds) :
    Pr.layout.time (Pr.protocolLocEquiv (.inl c)) =
      (Pr.physSpec hinj d).clockTime Pr.period (.inl c) := by
  rcases c with ⟨t, i, ⟨q, J⟩ | ⟨a, j⟩⟩ | ⟨b, i, q⟩ <;> rfl

/-- **The clock of a menu on the engine** is `Spec.clockTime` with the engine starting at round
`period`: the time step of a counted label on `CSSProtocol.menuLayout`. -/
theorem menuLayout_time_eq_clockTime (alt : Fin Nt → PairPrep H)
    (Zs : Fin (Nt + Ni) → PairTower Unit (Qb κ ι))
    (c : EngineLoc (Qb κ ι) ((κ × ι) ⊕ (ι × κ)) B Pr.rounds Pr.S₀ Pr.s ⊕
      RLoc (Fin B) (Qb κ ι) Pr.rounds) :
    (Pr.menuLayout alt Zs).time (Equiv.sumAssoc _ _ _ (.inl c)) =
      (Pr.physSpec hinj d).clockTime Pr.period (.inl c) := by
  rcases c with ⟨t, i, ⟨q, J⟩ | ⟨a, j⟩⟩ | ⟨b, i, q⟩ <;> rfl

/-- **The clock of the protocol is a schedule of the engine with the pairs as inputs**
(Gottesman `arXiv:1310.2984v3`, line 95): of two counted operations of `Spec.progJ` acting on a
common name, the earlier one in program order is at a strictly smaller time step of
`CSSProtocol.layout`. -/
theorem pairwise_progJ_layout_time :
    (Pr.physSpec hinj d).progJ.Pairwise fun x y => ∀ c c', x.1 = .inl c → y.1 = .inl c' →
      (∃ n ∈ x.2.supp, n ∈ y.2.supp) →
        Pr.layout.time (Pr.protocolLocEquiv (.inl c)) <
          Pr.layout.time (Pr.protocolLocEquiv (.inl c')) :=
  ((Pr.physSpec hinj d).pairwise_progJ_clockTime Pr.period).imp fun h c c' hc hc' hn => by
    rw [Pr.layout_time_eq_clockTime hinj d, Pr.layout_time_eq_clockTime hinj d, ← hc, ← hc']
    exact (h hn).2 ⟨c, hc⟩ ⟨c', hc'⟩

/-- **The clock of a menu is a schedule of the engine with the pairs as inputs** (Gottesman
`arXiv:1310.2984v3`, line 95): of two counted operations of `Spec.progJ` acting on a common name,
the earlier one in program order is at a strictly smaller time step of `CSSProtocol.menuLayout`. -/
theorem pairwise_progJ_menuLayout_time (alt : Fin Nt → PairPrep H)
    (Zs : Fin (Nt + Ni) → PairTower Unit (Qb κ ι)) :
    (Pr.physSpec hinj d).progJ.Pairwise fun x y => ∀ c c', x.1 = .inl c → y.1 = .inl c' →
      (∃ n ∈ x.2.supp, n ∈ y.2.supp) →
        (Pr.menuLayout alt Zs).time (Equiv.sumAssoc _ _ _ (.inl c)) <
          (Pr.menuLayout alt Zs).time (Equiv.sumAssoc _ _ _ (.inl c')) :=
  ((Pr.physSpec hinj d).pairwise_progJ_clockTime Pr.period).imp fun h c c' hc hc' hn => by
    rw [Pr.menuLayout_time_eq_clockTime hinj d, Pr.menuLayout_time_eq_clockTime hinj d, ← hc,
      ← hc']
    exact (h hn).2 ⟨c, hc⟩ ⟨c', hc'⟩

end SingleShotCSS.CSSProtocol
