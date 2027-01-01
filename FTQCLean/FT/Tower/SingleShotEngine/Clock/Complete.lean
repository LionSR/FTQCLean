/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.SingleShotEngine.Clock.Partition

/-!
# The engine has a location on every live qubit at every time step

Gottesman (`arXiv:1310.2984v3`, line 95 of the source) counts as a location "just a time step in
which a qubit experiences nothing except perhaps some noise (a *wait* location)", subject to the
noise of every location. This file shows that the program `Spec.progJ` of the engine (the engine
with the pairs as inputs) leaves no time step of the clock (`Spec.clockTime`, as in
`SingleShotSpace.clockLayout`) without a counted location on a qubit that is in use.

* **Data qubits.** The data qubit of qubit `o` of pair `c` carries the lifetime `Spec.pairName c o`
  from the injection round `Spec.pairRound c` on. At every time step after the read-out time step
  of that round, up to any operation on the lifetime, a counted operation of `Spec.progJ` acts on
  the lifetime (`Spec.exists_progJ_of_lt_of_le`), and so between any two operations on it
  (`Spec.exists_counted_op_between`). The first operation on the lifetime is the gate-step wait
  of its injection round, the time step right after that read-out time step
  (`Spec.exists_progJ_eq_pairCell`, `SingleShotCSS.CSSProtocol.time_pairName`). In the proof the
  operation at a time step is the operation labelled by the cell of the qubit there, or a `CNOT`
  labelled by another cell when that cell is a partner cell (`Spec.cell_trichotomy`); at the
  read-out time step of a round boundary strictly inside the lifetime the cell is the read-out
  cell of a boundary wait (`Spec.WaitAt`).
* **Syndrome ancillas.** An ancilla of the engine is the qubit of one check of one block in one
  round. Its only preparation in the program is at the first step of the slot of the block in
  that round (`Spec.eq_cellA_of_mem_supp_prog`), so every operation of `Spec.progJ` on it acts on
  the one lifetime `Spec.ancName` started there (`Spec.eq_ancName_of_mem_supp_progJ`). If an
  operation acts on the ancilla, then every operation on that lifetime is labelled by an ancilla
  cell of the slot, the first one is its preparation, the last one is its measurement at the last
  step of the slot, and at every step of the slot the operation labelled by the ancilla cell of
  that step acts on the lifetime (`Spec.exists_progJ_anc`): the slot steps are consecutive time
  steps of the clock.

## Main statements

* `SingleShotBlocks.Phys.Spec.exists_progJ_of_lt_of_le`: a location on a data lifetime at every
  time step after the read-out time step of its injection round up to any operation on it.
* `SingleShotBlocks.Phys.Spec.exists_counted_op_between`: a location on a data lifetime at every
  time step between two operations on it.
* `SingleShotBlocks.Phys.Spec.eq_ancName_of_mem_supp_progJ`: an ancilla has one lifetime.
* `SingleShotBlocks.Phys.Spec.exists_progJ_anc`: a location on the lifetime of an ancilla at every
  step of its slot, from its preparation to its measurement.

## Not covered

* An ancilla whose block is not live in its round is never acted on, and has no lifetime in the
  program; the clock still counts its cells, as idle cells (`Spec.IdleCell`).
* The end of a data lifetime is not treated here.
  `FTQCLean.FT.Tower.SingleShotEngine.Clock.LifetimeEnd` shows that for a well-formed schedule
  (`SingleShotBlocks.IsWellScheduled`) the last operation on a data lifetime is a measurement (a
  transversal measurement, `Spec.ReadAt`, or the final read-out of a block live at the end,
  `Spec.EndLive`), and that a counted operation acts on the lifetime at every time step from its
  first location to that measurement (`Spec.exists_meas_last_pairName`);
  `FTQCLean.FT.Tower.SingleShotEngine.Clock.LifetimeProtocol` states this on the clock of a menu
  (`SingleShotCSS.CSSProtocol.menu_exists_meas_last_pairName`) and proves it with no hypothesis for
  the protocols of compiled logical Clifford+T circuits
  (`SingleShotCSSFamily.ctTeleProtocol_menu_exists_meas_last_pairName`). The program itself allows
  lifetimes that end otherwise: in a schedule that is not well formed a lifetime ends when a new
  pair is injected into a live block, and a block stops being live without a transversal measurement
  when the transversal `CNOT` of its gate did not act.
* The qubits of the towers are not treated here: their schedules are wait complete for their
  output qubits (`SingleShotCSS.CSSProtocol.located_pairName`,
  `SingleShotCSS.CSSProtocol.menu_located_pairName`), and the other qubits of a tower are
  discarded at their last location.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
Quantum Inf. Comput. 14, 1338–1372 (2014), `arXiv:1310.2984v3`, line 95 (the basic model: a
time step in which a qubit experiences only noise is a wait location) and Sections 5–7.
-/

open Finset CSSTower CSSTower.ExtProg ExtractionSchedule SingleShotCirc SingleShotSpace

namespace SingleShotBlocks.Phys.Spec

variable {B T Nt Ni : ℕ} {Q CX CZ : Type} [Fintype Q] [DecidableEq Q]
  [Fintype CX] [DecidableEq CX] [Fintype CZ] [DecidableEq CZ]
  (E : Spec B T Nt Ni Q CX CZ)

/-! ### Liveness between a round and a later live round -/

omit [Fintype CX] [DecidableEq CX] [Fintype CZ] [DecidableEq CZ] in
/-- **A block live in a later round was live before, unless it received a new pair**: if block `i`
is live in round `b`, `t ≤ b`, and block `i` receives no pair in a round `t'` with
`t < t' ≤ b`, then block `i` is live in round `t`. -/
theorem liveN_of_liveN_of_not_bornAt {t b : ℕ} {i : Fin B} (hb : E.liveN b i = true)
    (htb : t ≤ b) (hborn : ∀ t', t < t' → t' ≤ b → ¬ E.BornAt t' i) : E.liveN t i = true := by
  by_contra h
  rw [Bool.not_eq_true] at h
  have key : ∀ m, t + m ≤ b → E.liveN (t + m) i = false := by
    intro m
    induction m with
    | zero => exact fun _ => h
    | succ m ih =>
      intro hm
      have h1 := ih (by omega)
      have h2 := hborn (t + m + 1) (by omega) (by omega)
      rw [← add_assoc]
      simp [liveN, h1, h2]
  have h' := key (b - t) (by omega)
  rw [Nat.add_sub_cancel' htb, hb] at h'
  cases h'

/-! ### Clock times of the counted labels -/

omit [Fintype CX] [DecidableEq CX] [Fintype CZ] [DecidableEq CZ] in
/-- **An engine cell of round `t` is strictly inside round `t` on the clock**: after the read-out
time step `(P₀ + t) (s S₀ + 2)` and before that of round `t + 1`. -/
theorem clockTime_engine_lt (P₀ : ℕ) (l : EngineLoc Q (CX ⊕ CZ) B T E.S₀ E.s) :
    (P₀ + l.1) * (E.s * E.S₀ + 2) < E.clockTime P₀ (.inl (.inl l)) ∧
      E.clockTime P₀ (.inl (.inl l)) < (P₀ + l.1 + 1) * (E.s * E.S₀ + 2) := by
  rw [add_one_mul]
  rcases l with ⟨t, i, ⟨q, J⟩ | ⟨a, j⟩⟩
  · have h1 := one_le_dataOffset (E.s * E.S₀) J
    have h2 := dataOffset_lt (E.s * E.S₀) J
    simp only [clockTime]
    omega
  · have h := slot_mul_add_lt (E.slot i).isLt j.isLt
    simp only [clockTime]
    omega

omit [Fintype CX] [DecidableEq CX] [Fintype CZ] [DecidableEq CZ] in
/-- **A preparation of a pair precedes, in the order of the program, every counted label after the
read-out time step of its injection round**: if a counted label `l` is at a time step after
`(P₀ + pairRound c) (s S₀ + 2)` on the clock, the preparation `Spec.lEP c o` of the encoding
network of pair `c` has smaller rank `Spec.fineRank`. -/
theorem fineRank_lEP_lt (P₀ : ℕ) (c : Fin (Nt + Ni)) (o : Q ⊕ Q) {l : E.Lab} (hl : E.Counted l)
    (h : (P₀ + E.pairRound c) * (E.s * E.S₀ + 2) < E.clockTime P₀ l) :
    E.fineRank (E.lEP c o) < E.fineRank l := by
  obtain ⟨d, rfl⟩ := hl
  rcases d with l | ⟨b, i, q⟩
  · have hr := Nat.lt_of_mul_lt_mul_right (a := E.s * E.S₀ + 2)
      (h.trans (E.clockTime_engine_lt P₀ l).2)
    replace hr : E.pairRound c < l.1 + 1 := by omega
    rcases l with ⟨t, i, ⟨q, J⟩ | ⟨a, j⟩⟩
    · simp only [fineRank, lEP, timeRank, labKind] at hr ⊢
      split_ifs <;> omega
    · simp only [fineRank, lEP, timeRank, labKind] at hr ⊢
      omega
  · have hr : E.pairRound c < b := by
      have h' := Nat.lt_of_mul_lt_mul_right (a := E.s * E.S₀ + 2) (h.trans_eq rfl)
      omega
    simp only [fineRank, lEP, timeRank, labKind]
    omega

/-- **An operation on a pair qubit is counted and after the read-out time step of the injection
round**: an operation of `Spec.progJ` acting on the fresh name `Spec.pairName c o` is a counted
label at a time step after `(P₀ + pairRound c) (s S₀ + 2)` on the clock
(`Spec.pairRound_le_of_mem_progJ`). -/
theorem counted_of_mem_progJ_pairName (P₀ : ℕ) {x : E.Lab × Op E.Name} (hx : x ∈ E.progJ)
    {c : Fin (Nt + Ni)} {o : Q ⊕ Q} (h : E.pairName c o ∈ x.2.supp) :
    E.Counted x.1 ∧ (P₀ + E.pairRound c) * (E.s * E.S₀ + 2) < E.clockTime P₀ x.1 := by
  rcases E.pairRound_le_of_mem_progJ c hx h with ⟨l, hl, hle⟩ | ⟨r, hr, hlt⟩
  · refine ⟨⟨_, hl⟩, ?_⟩
    rw [hl]
    have h1 := (E.clockTime_engine_lt P₀ l).1
    have h2 := Nat.mul_le_mul_right (E.s * E.S₀ + 2) (Nat.add_le_add_left hle P₀)
    omega
  · refine ⟨⟨_, hr⟩, ?_⟩
    rw [hr]
    obtain ⟨b, i, q⟩ := r
    exact Nat.mul_lt_mul_of_pos_right (Nat.add_lt_add_left hlt P₀) (by omega)

/-- **An operation on a data qubit lies in a round in which its block is live**: a counted
operation of `Spec.progJ` acting on a name of the data qubit `(i, q)` is, on the clock, after the
read-out time step of a round `t < T` in which block `i` is live and no later than the read-out
time step of round `t + 1` (`Spec.live_of_mem_supp_prog`). -/
theorem exists_liveN_of_mem_progJ (P₀ : ℕ) {z : E.Lab × Op E.Name} (hz : z ∈ E.progJ)
    (cz : E.Counted z.1) {n : E.Name} (hn : n ∈ z.2.supp) {i : Fin B} {q : Q}
    (hq : n.1 = .inl (i, q)) :
    ∃ t < T, E.liveN t i = true ∧ (P₀ + t) * (E.s * E.S₀ + 2) < E.clockTime P₀ z.1 ∧
      E.clockTime P₀ z.1 ≤ (P₀ + t + 1) * (E.s * E.S₀ + 2) := by
  obtain ⟨x₀, hx₀, g, rfl⟩ := mem_unfoldL (List.mem_filter.1 hz).1
  rw [Op.supp_tagged, List.mem_map] at hn
  obtain ⟨r, hr, rfl⟩ := hn
  simp only at hq cz
  subst hq
  rcases E.live_of_mem_supp_prog hx₀ cz hr with ⟨l, hl, hlive⟩ | ⟨r, hr, h0, hlive⟩
  · have hc := E.clockTime_engine_lt P₀ l
    simp only [hl]
    exact ⟨l.1, l.1.isLt, hlive, hc.1, hc.2.le⟩
  · simp only [hr]
    obtain ⟨b, i', q'⟩ := r
    have hbT := b.isLt
    have hb : P₀ + (b - 1 : ℕ) + 1 = P₀ + b := by simp only at h0; omega
    refine ⟨b - 1, by simp only at h0; omega, hlive, ?_, ?_⟩
    · simp only [clockTime]
      exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    · simp only [clockTime, hb, le_refl]

/-! ### Cells hosting an operation -/

/-- **A cell that is not idle is acted on at its time step**: some counted operation of
`Spec.progJ` at the time step of the cell acts on a name of its qubit, the operation labelled by
the cell for an operation cell, the `CNOT` of a partner cell otherwise (`Spec.cell_trichotomy`). -/
theorem exists_progJ_of_not_idleCell (P₀ : ℕ)
    {d : EngineLoc Q (CX ⊕ CZ) B T E.S₀ E.s ⊕ RLoc (Fin B) Q T} (h : ¬ E.IdleCell d) :
    ∃ y ∈ E.progJ, E.Counted y.1 ∧ E.clockTime P₀ y.1 = E.clockTime P₀ (.inl d) ∧
      ∃ n ∈ y.2.supp, n.1 = E.cellQ d := by
  rcases E.cell_trichotomy d with ⟨hop, -, -⟩ | ⟨-, hp, -⟩ | ⟨-, -, hi⟩
  · obtain ⟨y, ⟨hy, hyd⟩, -⟩ := E.existsUnique_progJ_of_opCell hop
    exact ⟨y, hy, ⟨d, hyd⟩, by rw [hyd], (E.exists_cell_of_mem_progJ P₀ hy hyd).1⟩
  · obtain ⟨y, hy, ⟨c₀, hc₀, -, ht⟩, -, hn, -⟩ := E.existsUnique_progJ_of_partnerCell P₀ hp
    exact ⟨y, hy, ⟨c₀, hc₀⟩, by rw [hc₀, ht], hn⟩
  · exact absurd hi h

/-! ### Data qubits -/

/-- **A location on a data lifetime at every time step from its injection on** (Gottesman
`arXiv:1310.2984v3`, line 95: a time step in which a qubit experiences only noise is a wait
location): if an operation `x'` of `Spec.progJ` acts on the fresh name `Spec.pairName c o` of
qubit `o` of pair `c`, then at every time step `u` of the clock after the read-out time step
`(P₀ + pairRound c) (s S₀ + 2)` of the injection round and no later than the time step of `x'`,
a counted operation of `Spec.progJ` acts on `Spec.pairName c o`. -/
theorem exists_progJ_of_lt_of_le (P₀ : ℕ) {c : Fin (Nt + Ni)} {o : Q ⊕ Q}
    {x' : E.Lab × Op E.Name} (hx' : x' ∈ E.progJ) (hs' : E.pairName c o ∈ x'.2.supp) {u : ℕ}
    (h1 : (P₀ + E.pairRound c) * (E.s * E.S₀ + 2) < u) (h2 : u ≤ E.clockTime P₀ x'.1) :
    ∃ y ∈ E.progJ, E.Counted y.1 ∧ E.pairName c o ∈ y.2.supp ∧ E.clockTime P₀ y.1 = u := by
  obtain ⟨cx', -⟩ := E.counted_of_mem_progJ_pairName P₀ hx' hs'
  rcases h2.eq_or_lt with h2 | h2
  · exact ⟨x', hx', cx', hs', h2.symm⟩
  set i := E.pairBlock c o
  set q := (Sum.elim id id o : Q)
  have he : E.pairEmb c o = .inl (i, q) := E.pairEmb_eq c o
  -- the round of `x'`, in which block `i` is live
  obtain ⟨t₂, ht₂, hl₂, hx₁, hx₂⟩ := E.exists_liveN_of_mem_progJ P₀ hx' cx' hs'
    (by rw [pairName_apply, he])
  -- no new pair on block `i` up to round `t₂`
  have hnoborn : ∀ t', E.pairRound c < t' → t' ≤ t₂ → ¬ E.BornAt t' i := by
    rintro t' h₁ h₂ ⟨c'', rfl, hc''⟩
    obtain ⟨o'', he''⟩ : ∃ o'', E.pairEmb c'' o'' = E.pairEmb c o := by
      rw [he]
      rcases hc'' with h | h
      · exact ⟨.inl q, by rw [E.pairEmb_eq, ← h]; rfl⟩
      · exact ⟨.inr q, by rw [E.pairEmb_eq, ← h]; rfl⟩
    have hlt := E.fineRank_lEP_lt P₀ c'' o'' cx' (lt_of_le_of_lt
      (Nat.mul_le_mul_right (E.s * E.S₀ + 2) (Nat.add_le_add_left h₂ P₀)) hx₁)
    have := E.pairRound_le_of_fineRank_lt hx' hs' he'' hlt
    omega
  have hlive : ∀ t, E.pairRound c ≤ t → t ≤ t₂ → E.liveN t i = true := fun t h₁ h₂ =>
    E.liveN_of_liveN_of_not_bornAt hl₂ h₂ fun t' h h' => hnoborn t' (by omega) h'
  -- the round `a` and the offset `r` of `u`
  have hK0 : 0 < E.s * E.S₀ + 2 := by omega
  obtain ⟨a, r, hu, hrK⟩ : ∃ a r, u = (P₀ + a) * (E.s * E.S₀ + 2) + r ∧ r < E.s * E.S₀ + 2 := by
    have hP₀ : P₀ ≤ u / (E.s * E.S₀ + 2) := (Nat.le_div_iff_mul_le hK0).2
      (le_trans (Nat.mul_le_mul_right _ (Nat.le_add_right P₀ _)) h1.le)
    refine ⟨u / (E.s * E.S₀ + 2) - P₀, u % (E.s * E.S₀ + 2), ?_, Nat.mod_lt u hK0⟩
    rw [Nat.add_sub_cancel' hP₀]
    exact (Nat.div_add_mod' u _).symm
  have ha₂ : a ≤ t₂ := by
    have : P₀ + a < P₀ + t₂ + 1 := Nat.lt_of_mul_lt_mul_right (a := E.s * E.S₀ + 2) (by omega)
    omega
  have ha₁ : E.pairRound c ≤ a := by
    have : P₀ + E.pairRound c < P₀ + a + 1 :=
      Nat.lt_of_mul_lt_mul_right (a := E.s * E.S₀ + 2) (by rw [add_one_mul]; omega)
    omega
  have haT : a < T := lt_of_le_of_lt ha₂ ht₂
  -- the cell of the data qubit at the time step `u` is not idle
  obtain ⟨d, hdq, hdt, hd⟩ : ∃ d : EngineLoc Q (CX ⊕ CZ) B T E.S₀ E.s ⊕ RLoc (Fin B) Q T,
      E.cellQ d = .inl (i, q) ∧ E.clockTime P₀ (.inl d) = u ∧ ¬ E.IdleCell d := by
    rcases Nat.eq_zero_or_pos r with hr0 | hr0
    · -- the read-out time step: a boundary wait
      have hca : E.pairRound c < a := by
        have : P₀ + E.pairRound c < P₀ + a :=
          Nat.lt_of_mul_lt_mul_right (a := E.s * E.S₀ + 2) (by omega)
        omega
      have hl₀ := hlive (a - 1) (by omega) (by omega)
      have hla := hlive a ha₁ ha₂
      have hborn := hnoborn a hca ha₂
      have hkill : ¬ E.KillAt a i := by
        intro hk
        have h' : E.liveN (a - 1 + 1) i = false := by
          simp [liveN, Nat.sub_add_cancel (show 1 ≤ a by omega), hborn, hk]
        rw [Nat.sub_add_cancel (show 1 ≤ a by omega), hla] at h'
        cases h'
      have ha0 : 0 < a := by omega
      refine ⟨.inr (⟨a, by omega⟩, i, q), rfl, by simp only [clockTime]; omega, ?_⟩
      rintro ⟨-, hw, -⟩
      exact hw haT ⟨ha0, hl₀, hkill, hborn⟩
    · -- a step of round `a`: the block is live
      obtain ⟨J, hJ⟩ : ∃ J : Fin (E.s * E.S₀ + 1), dataOffset (E.s * E.S₀) J = r := by
        rcases Nat.lt_or_ge r 2 with h | h
        · exact ⟨Fin.last _, by simp [dataOffset]; omega⟩
        · refine ⟨⟨r - 2, by omega⟩, ?_⟩
          have h' : r - 2 < E.s * E.S₀ := by omega
          simp only [dataOffset, h', ↓reduceIte]
          omega
      refine ⟨.inl (⟨a, haT⟩, i, .inl (q, J)), rfl, by simp only [clockTime, hJ]; omega, ?_⟩
      intro hidle
      have h' : E.live ⟨a, haT⟩ i = false := hidle
      rw [live, hlive a ha₁ ha₂] at h'
      cases h'
  obtain ⟨y, hy, cy, hyt, n, hn, hnq⟩ := E.exists_progJ_of_not_idleCell P₀ hd
  rw [hdt] at hyt
  rw [hdq] at hnq
  -- the name is the lifetime of pair `c`
  rcases E.name_cases_of_mem_progJ hy hn with ⟨c', o', rfl⟩ | ⟨a', ha'⟩ | ⟨iq, rfl, -⟩
  · have he' : E.pairEmb c' o' = .inl (i, q) := by rw [← hnq, pairName_apply]
    have hc₁ := E.pairRound_le_of_fineRank_lt hy hn (he.trans he'.symm)
      (E.fineRank_lEP_lt P₀ c o cy (by rw [hyt]; exact h1))
    have hc₂ := E.pairRound_le_of_fineRank_lt hx' hs' (he'.trans he.symm)
      (E.fineRank_lEP_lt P₀ c' o' cx'
        ((E.counted_of_mem_progJ_pairName P₀ hy hn).2.trans (hyt ▸ h2)))
    obtain rfl := E.pairRound_injective (le_antisymm hc₂ hc₁)
    obtain rfl := (E.pairEmb c').injective (he'.trans he.symm)
    exact ⟨y, hy, cy, hn, hyt⟩
  · rw [hnq] at ha'
    cases ha'
  · exact absurd cy (E.not_counted_l0 iq)

/-- **No time step without a location between two operations on a data lifetime** (Gottesman
`arXiv:1310.2984v3`, line 95: a time step in which a qubit experiences only noise is a wait
location): if two operations `x` and `x'` of `Spec.progJ` act on the fresh name
`Spec.pairName c o` of qubit `o` of pair `c`, then at every time step `u` of the clock from that
of `x` to that of `x'` a counted operation of `Spec.progJ` acts on `Spec.pairName c o`. -/
theorem exists_counted_op_between (P₀ : ℕ) {c : Fin (Nt + Ni)} {o : Q ⊕ Q}
    {x x' : E.Lab × Op E.Name} (hx : x ∈ E.progJ) (hx' : x' ∈ E.progJ)
    (hs : E.pairName c o ∈ x.2.supp) (hs' : E.pairName c o ∈ x'.2.supp) {u : ℕ}
    (h1 : E.clockTime P₀ x.1 ≤ u) (h2 : u ≤ E.clockTime P₀ x'.1) :
    ∃ y ∈ E.progJ, E.Counted y.1 ∧ E.pairName c o ∈ y.2.supp ∧ E.clockTime P₀ y.1 = u :=
  E.exists_progJ_of_lt_of_le P₀ hx' hs'
    (lt_of_lt_of_le (E.counted_of_mem_progJ_pairName P₀ hx hs).2 h1) h2

/-! ### Syndrome ancillas -/

omit [DecidableEq CX] [DecidableEq CZ] in
/-- **The operations on a syndrome ancilla**: an operation of `Spec.prog` acting on the ancilla of
check `a` of block `i` in round `t` is an operation of the slot of block `i` in round `t`, block
`i` being live in round `t`. It is labelled by the ancilla cell `Spec.cellA t i a j` of a step `j`
of the slot, and it is either the operation of the ancilla at a step without `CNOT`
(`CSSTower.ExtProg.ancOp`: the preparation at step `0`, the measurement at step `S₀ - 1`, a wait
otherwise) or a `CNOT` from the ancilla at a step strictly between the first and the last. -/
theorem eq_cellA_of_mem_supp_prog {x : E.Lab × Op (Qubit B T Q CX CZ)} (hx : x ∈ E.prog)
    {t : Fin T} {i : Fin B} {a : CX ⊕ CZ}
    (ha : (.inr (t, i, a) : Qubit B T Q CX CZ) ∈ x.2.supp) :
    E.live t i = true ∧ ∃ j : Fin E.S₀, x.1 = E.cellA t i a j ∧
      (x.2 = ancOp (slotQubits t i) j a ∨
        (0 < (j : ℕ) ∧ (j : ℕ) + 1 < E.S₀ ∧ ∃ r h, x.2 = .cnot (.inr (t, i, a)) r h)) := by
  have hS := E.evenOrder.sched
  rcases List.mem_append.1 hx with hx | hx
  · rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨iq, -, rfl⟩ := List.mem_map.1 hx
      simp [Op.supp] at ha
    · obtain ⟨t', -, hx⟩ := List.mem_flatMap.1 hx
      split_ifs at hx with ht
      · simp only [roundProg, List.mem_append] at hx
        rcases hx with ((((hx | hx) | hx) | hx) | hx) | hx
        · obtain ⟨i', q, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ := E.mem_readSeg hx <;> simp [Op.supp] at ha
        · obtain ⟨c, o, -, h⟩ := E.supp_injSeg hx ha
          rw [E.pairEmb_eq] at h
          cases h
        · obtain ⟨k, q, -, hs⟩ := E.mem_cnotSeg hx
          rw [hs] at ha
          simp at ha
        · obtain ⟨k, e, q, -, -, hs⟩ := E.eq_of_mem_linkSeg hx
          rw [hs] at ha
          simp at ha
        · obtain ⟨i', q, -, -, -, hs⟩ := E.eq_of_mem_gwaitSeg hx
          rw [hs] at ha
          simp at ha
        · obtain ⟨i', -, hx⟩ := List.mem_flatMap.1 hx
          split_ifs at hx with hlive
          · rw [extBlk, List.mem_append, List.mem_append] at hx
            rcases hx with (hx | hx) | hx
            · obtain ⟨J, -, hx⟩ := List.mem_flatMap.1 hx
              obtain ⟨q, _, rfl⟩ := E.eq_of_mem_idleStep hx
              simp [Op.supp] at ha
            · obtain ⟨j, -, hj⟩ := mem_progUpTo _ _ _ _ hx
              rcases mem_layer _ _ _ _ hj with ⟨a', q, hH, hτ, rfl⟩ | ⟨a', -, rfl⟩ | ⟨q, -, rfl⟩
              · simp only [Op.supp, slotQubits, List.mem_cons, Sum.inr.injEq, Prod.mk.injEq,
                  reduceCtorEq, List.not_mem_nil, or_false] at ha
                obtain ⟨rfl, rfl, rfl⟩ := ha
                refine ⟨hlive, j, rfl, Or.inr ⟨?_, ?_, _, _, rfl⟩⟩
                · rw [← hτ]
                  exact hS.pos _ q hH
                · rw [← hτ]
                  exact hS.last _ q hH
              · rw [supp_ancOp] at ha
                simp only [slotQubits, List.mem_singleton, Sum.inr.injEq, Prod.mk.injEq] at ha
                obtain ⟨rfl, rfl, rfl⟩ := ha
                exact ⟨hlive, j, rfl, Or.inl rfl⟩
              · simp [Op.supp, slotQubits] at ha
            · obtain ⟨J, -, hx⟩ := List.mem_flatMap.1 hx
              obtain ⟨q, _, rfl⟩ := E.eq_of_mem_idleStep hx
              simp [Op.supp] at ha
          · simp at hx
      · simp at hx
  · obtain ⟨i', q, rfl⟩ := E.eq_of_mem_finalSeg hx
    simp [Op.supp] at ha

omit [Fintype CX] [DecidableEq CX] [Fintype CZ] [DecidableEq CZ] in
/-- **The operation of an ancilla at a step without `CNOT` is a preparation only at the first
step.** -/
theorem eq_zero_of_ancOp_eq_prep {t : Fin T} {i : Fin B} {a : CX ⊕ CZ} {j : Fin E.S₀}
    {r : Qubit B T Q CX CZ} (h : ancOp (slotQubits t i) j a = .prep r) : (j : ℕ) = 0 := by
  unfold ancOp at h
  split_ifs at h with h₀
  exact h₀

/-- **The lifetime of a syndrome ancilla**: the ancilla of check `a` of block `i` in round `t` in
the lifetime started by its preparation at the first step of its slot, labelled by the ancilla
cell `Spec.cellA t i a 0`. -/
def ancName (t : Fin T) (i : Fin B) (a : CX ⊕ CZ) : E.Name :=
  (.inr (t, i, a), some (E.cellA t i a (firstStep E.evenOrder.two_le)))

/-- **A syndrome ancilla has one lifetime** (Gottesman `arXiv:1310.2984v3`, line 113: a fresh
qubit is introduced by a preparation location): every name of the ancilla of check `a` of block
`i` in round `t` that an operation of `Spec.progJ` acts on is `Spec.ancName t i a`, the lifetime
started by the preparation of the ancilla at the first step of its slot. The only preparation of
the ancilla in the program is that one (`Spec.eq_cellA_of_mem_supp_prog`), and every other
operation on the ancilla is at a later time step of the clock. -/
theorem eq_ancName_of_mem_supp_progJ {x : E.Lab × Op E.Name} (hx : x ∈ E.progJ) {n : E.Name}
    (hn : n ∈ x.2.supp) {t : Fin T} {i : Fin B} {a : CX ⊕ CZ} (ha : n.1 = .inr (t, i, a)) :
    n = E.ancName t i a := by
  obtain ⟨hxu, -⟩ := List.mem_filter.1 hx
  obtain ⟨x₀, hx₀, g, rfl⟩ := mem_unfoldL hxu
  obtain ⟨r, o⟩ := n
  simp only at ha
  subst ha
  have hq : (.inr (t, i, a) : Qubit B T Q CX CZ) ∈ x₀.2.supp := by
    rw [Op.supp_tagged, List.mem_map] at hn
    obtain ⟨r, hr, he⟩ := hn
    rwa [← (Prod.mk.inj he).1]
  obtain ⟨hlive, j, hj, -⟩ := E.eq_cellA_of_mem_supp_prog hx₀ hq
  -- the preparation of the ancilla at the first step of its slot
  have hna : ¬ AncBusy (cssH E.HX E.HZ) (cssτ E.τX E.τZ) (firstStep E.evenOrder.two_le) a :=
    fun ⟨q, hH, hτ⟩ => by
      have h := E.evenOrder.sched.pos a q hH
      rw [hτ, firstStep_val] at h
      exact lt_irrefl 0 h
  have hop : ancOp (slotQubits (Q := Q) t i) (firstStep E.evenOrder.two_le) a =
      .prep (.inr (t, i, a)) := by
    simp [ancOp, slotQubits]
  have hprep : (E.cellA t i a (firstStep E.evenOrder.two_le), Op.prep (.inr (t, i, a))) ∈ E.prog :=
    hop ▸ E.mem_prog_of_mem_extBlk hlive (E.mem_extBlk_of_mem_layer
      (mem_layer_anc _ _ (E.slotLab t i) (slotQubits t i) hna))
  -- every preparation of the ancilla is that one
  have hprep' : ∀ l, (l, Op.prep (.inr (t, i, a))) ∈ E.prog →
      l = E.cellA t i a (firstStep E.evenOrder.two_le) := fun l hl => by
    obtain ⟨-, j', hj', h⟩ := E.eq_cellA_of_mem_supp_prog hl (List.mem_singleton_self _)
    simp only at hj' h
    subst hj'
    rcases h with h | ⟨_, _, _, _, h⟩
    · rw [show j' = firstStep E.evenOrder.two_le from Fin.ext (E.eq_zero_of_ancOp_eq_prep h.symm)]
    · cases h
  have hname : ∀ l, o = some l → (l, Op.prep (.inr (t, i, a))) ∈ E.prog →
      ((.inr (t, i, a) : Qubit B T Q CX CZ), o) = E.ancName t i a := fun l ho hl => by
    rw [ho, hprep' l hl]
    rfl
  by_cases hj0 : (j : ℕ) = 0
  · -- the operation is the preparation
    have hj0' : j = firstStep E.evenOrder.two_le := Fin.ext hj0
    rw [hj0'] at hj
    have he : x₀ = (E.cellA t i a (firstStep E.evenOrder.two_le), Op.prep (.inr (t, i, a))) :=
      List.inj_on_of_nodup_map E.nodup_prog hx₀ hprep hj
    subst he
    have h0 := snd_eq_of_mem_unfoldFrom_prep hxu (n := (.inr (t, i, a), g (.inr (t, i, a)))) rfl
    simp only [Op.tagged, Op.supp, List.mem_singleton, Prod.mk.injEq] at hn h0
    exact hname _ (hn.2.trans h0) hprep
  · -- a later operation: the lifetime started by the preparation
    have hpair : ∀ y ∈ E.prog, (.inr (t, i, a) : Qubit B T Q CX CZ) ∈ y.2.supp →
        E.isPair y.1 = false := fun y hy hqy => by
      obtain ⟨-, j', hj', -⟩ := E.eq_cellA_of_mem_supp_prog hy hqy
      rw [hj']
      rfl
    have hP : E.prog.Pairwise fun y z => (.inr (t, i, a) : Qubit B T Q CX CZ) ∈ y.2.supp →
        (.inr (t, i, a) : Qubit B T Q CX CZ) ∈ z.2.supp →
          E.clockTime 0 y.1 ≤ E.clockTime 0 z.1 :=
      (E.pairwise_prog_clockTime_le 0).imp_of_mem fun hy hz h hqy hqz =>
        (h ⟨_, hqy, hqz⟩ (hpair _ hy hqy) (hpair _ hz hqz)).1
    have hlt : E.clockTime 0 (E.cellA t i a (firstStep E.evenOrder.two_le)) <
        E.clockTime 0 (x₀.1, x₀.2.tagged g).1 := by
      simp only [hj, clockTime_cellA, firstStep_val]
      omega
    obtain ⟨l, rfl, -⟩ := exists_le_of_mem_supp_unfoldFrom_of_prep _ hP hxu hn hprep hlt
    rcases eq_or_mem_of_mem_supp_unfoldFrom hxu hn with h | h
    · simp at h
    · exact hname l rfl h

/-- **A location on a syndrome ancilla at every step of its slot, and one lifetime from its
preparation to its measurement** (Gottesman `arXiv:1310.2984v3`, line 95: a time step in which a
qubit experiences only noise is a wait location; line 113: a fresh qubit is introduced by a
preparation location). If an operation `x` of `Spec.progJ` acts on a name `n` of the ancilla of
check `a` of block `i` in round `t`, then:
* `n` is the lifetime `Spec.ancName t i a` started at the first step of the slot of block `i` in
  round `t`;
* every operation of `Spec.progJ` on `n` is labelled by the ancilla cell `Spec.cellA t i a j` of
  a step `j` of that slot (a counted label);
* the preparation of `n`, labelled by `Spec.cellA t i a 0`, is an operation of `Spec.progJ`, and
  no operation before it acts on `n`;
* the measurement of `n`, labelled by `Spec.cellA t i a (S₀ - 1)`, is an operation of
  `Spec.progJ`, and no operation after it acts on `n`;
* at every step `j` of the slot, the operation of `Spec.progJ` labelled by `Spec.cellA t i a j`
  acts on `n`.
The steps of a slot are consecutive time steps of the clock (`Spec.clockTime_cellA`). -/
theorem exists_progJ_anc {x : E.Lab × Op E.Name} (hx : x ∈ E.progJ) {n : E.Name}
    (hn : n ∈ x.2.supp) {t : Fin T} {i : Fin B} {a : CX ⊕ CZ} (ha : n.1 = .inr (t, i, a)) :
    n = E.ancName t i a ∧
      (∀ y ∈ E.progJ, n ∈ y.2.supp → ∃ j : Fin E.S₀, y.1 = E.cellA t i a j) ∧
      (∃ A R, E.progJ = A ++ (E.cellA t i a (firstStep E.evenOrder.two_le), .prep n) :: R ∧
        ∀ y ∈ A, n ∉ y.2.supp) ∧
      (∃ A R, E.progJ = A ++ (E.cellA t i a (lastStep E.evenOrder.two_le), .meas n) :: R ∧
        ∀ y ∈ R, n ∉ y.2.supp) ∧
      ∀ j : Fin E.S₀, ∃ y ∈ E.progJ, y.1 = E.cellA t i a j ∧ n ∈ y.2.supp := by
  have hnA := E.eq_ancName_of_mem_supp_progJ hx hn ha
  have hfst : ∀ (op : Op (Qubit B T Q CX CZ)) (g : Qubit B T Q CX CZ → Option E.Lab) (m : E.Name),
      m ∈ (op.tagged g).supp → m.1 ∈ op.supp ∧ m = (m.1, g m.1) := fun op g m hm => by
    rw [Op.supp_tagged, List.mem_map] at hm
    obtain ⟨r, hr, rfl⟩ := hm
    exact ⟨hr, rfl⟩
  -- every operation on `n` is an operation of the slot
  have hlab : ∀ y ∈ E.progJ, n ∈ y.2.supp →
      E.live t i = true ∧ ∃ j : Fin E.S₀, y.1 = E.cellA t i a j := fun y hy hny => by
    obtain ⟨y₀, hy₀, g, rfl⟩ := mem_unfoldL (List.mem_filter.1 hy).1
    obtain ⟨hq, -⟩ := hfst _ _ _ hny
    rw [ha] at hq
    obtain ⟨hl, j, hj, -⟩ := E.eq_cellA_of_mem_supp_prog hy₀ hq
    exact ⟨hl, j, hj⟩
  have hlive := (hlab x hx hn).1
  -- at every step of the slot an operation acts on `n`
  have hstep : ∀ j : Fin E.S₀, ∃ y₀ ∈ E.prog, ∃ g, (y₀.1, y₀.2.tagged g) ∈ E.progJ ∧
      y₀.1 = E.cellA t i a j ∧ n ∈ (y₀.2.tagged g).supp := fun j => by
    obtain ⟨y, ⟨hy, hyc⟩, -⟩ :=
      E.existsUnique_progJ_of_opCell (c := .inl (t, i, .inr (a, j))) hlive
    obtain ⟨m, hm, hm1⟩ := (E.exists_cell_of_mem_progJ 0 hy hyc).1
    obtain ⟨y₀, hy₀, g, rfl⟩ := mem_unfoldL (List.mem_filter.1 hy).1
    refine ⟨y₀, hy₀, g, hy, hyc, ?_⟩
    rwa [hnA, ← E.eq_ancName_of_mem_supp_progJ hy hm hm1]
  -- at the first and the last step the operation on `n` is that of the ancilla without `CNOT`
  have hform : ∀ j : Fin E.S₀, ((j : ℕ) = 0 ∨ (j : ℕ) + 1 = E.S₀) →
      ∃ g : Qubit B T Q CX CZ → Option E.Lab,
        (E.cellA t i a j, (ancOp (slotQubits t i) j a).tagged g) ∈ E.progJ ∧
          n = (.inr (t, i, a), g (.inr (t, i, a))) := fun j hj => by
    obtain ⟨y₀, hy₀, g, hy, hyc, hn'⟩ := hstep j
    obtain ⟨hq, hn2⟩ := hfst _ _ _ hn'
    rw [ha] at hq hn2
    obtain ⟨-, j', hj', h⟩ := E.eq_cellA_of_mem_supp_prog hy₀ hq
    obtain rfl : j' = j := by
      rw [hyc] at hj'
      simp only [cellA, Sum.inl.injEq, Prod.mk.injEq, Sum.inr.injEq, true_and] at hj'
      exact hj'.symm
    rcases h with h | ⟨h1, h2, -⟩
    · refine ⟨g, ?_, hn2⟩
      rwa [hyc, h] at hy
    · omega
  have h2 := E.evenOrder.two_le
  have hpw := E.pairwise_progJ_clockTime 0
  refine ⟨hnA, fun y hy hny => (hlab y hy hny).2, ?_, ?_, fun j => ?_⟩
  · -- the preparation, first on `n`
    obtain ⟨g, hmem, hn2⟩ := hform (firstStep h2) (Or.inl rfl)
    have hop : ancOp (slotQubits (Q := Q) t i) (firstStep h2) a = .prep (.inr (t, i, a)) := by
      simp [ancOp, slotQubits]
    rw [hop] at hmem
    simp only [Op.tagged] at hmem
    rw [← hn2] at hmem
    obtain ⟨A, R, hAR⟩ := List.append_of_mem hmem
    refine ⟨A, R, hAR, fun y hy hny => ?_⟩
    obtain ⟨j, hj⟩ := (hlab y (hAR ▸ List.mem_append_left _ hy) hny).2
    rw [hAR] at hpw
    have h := (List.pairwise_append.1 hpw).2.2 y hy _ List.mem_cons_self
      ⟨n, hny, List.mem_singleton_self n⟩
    have h' := h.2 ⟨_, hj⟩ ⟨_, rfl⟩
    rw [hj, clockTime_cellA, clockTime_cellA, firstStep_val] at h'
    omega
  · -- the measurement, last on `n`
    obtain ⟨g, hmem, hn2⟩ := hform (lastStep h2) (Or.inr (by simp; omega))
    have hop : ancOp (slotQubits (Q := Q) t i) (lastStep h2) a = .meas (.inr (t, i, a)) := by
      unfold ancOp
      split_ifs with h0 h1
      · simp only [lastStep_val] at h0
        omega
      · rfl
      · simp only [lastStep_val] at h1
        omega
    rw [hop] at hmem
    simp only [Op.tagged] at hmem
    rw [← hn2] at hmem
    obtain ⟨A, R, hAR⟩ := List.append_of_mem hmem
    refine ⟨A, R, hAR, fun y hy hny => ?_⟩
    obtain ⟨j, hj⟩ := (hlab y (hAR ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hy)) hny).2
    rw [hAR] at hpw
    have h := (List.pairwise_cons.1 (List.pairwise_append.1 hpw).2.1).1 y hy
      ⟨n, List.mem_singleton_self n, hny⟩
    have h' := h.2 ⟨_, rfl⟩ ⟨_, hj⟩
    rw [hj, clockTime_cellA, clockTime_cellA, lastStep_val] at h'
    have := j.isLt
    omega
  · obtain ⟨y₀, -, g, hy, hyc, hn'⟩ := hstep j
    exact ⟨_, hy, hyc, hn'⟩

end SingleShotBlocks.Phys.Spec
