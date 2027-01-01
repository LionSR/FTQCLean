/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.SingleShotEngine.Clock.Complete

/-!
# The end of a data lifetime of the engine

Gottesman (`arXiv:1310.2984v3`, line 95 of the source) counts as a location every time step in
which a qubit experiences only noise. `FTQCLean.FT.Tower.SingleShotEngine.Clock.Complete` shows that
a counted operation of the program `Spec.progJ` of the engine (the engine with the pairs as inputs)
acts on the lifetime `Spec.pairName c o` of qubit `o` of pair `c` at every time step from its first
location to any later operation on it. This file describes the end of that lifetime.

For a well-formed schedule (`SingleShotBlocks.IsWellScheduled`) every data lifetime ends with a
measurement: its last operation, in the order of the clock `Spec.clockTime`, is the transversal
measurement of its block at a round boundary `b < T` (`Spec.ReadAt`), or the final read-out of
its block at `b = T`, the block being live at the end (`Spec.EndLive`). So a counted operation
acts on the lifetime at every time step from its first location to its measurement, and at no
later time step (`Spec.exists_meas_last_pairName`).

The well-formedness is used through its clause on the gates, and both halves of that clause are
needed by the program.

* **The ancilla blocks of a gate are free when the gate starts.** Otherwise the ancilla pair of
  the gate is injected into a live block: the encoding network of the pair prepares the block
  afresh, the old lifetime ends with its last extraction step, and it is never measured. Under
  the clause no pair is injected into a live block
  (`Spec.liveN_pred_eq_false_of_bornAt`); for the initial pairs this holds in every run.
* **The data block of a gate is occupied when the gate starts.** Then the data block is live
  when the gate starts (`Spec.DataLive`, `Spec.dataLive_of_schedOcc`), the transversal `CNOT` of
  every gate acts (`Spec.cnotAt_of_dataLive`), and every block that stops being live is measured
  transversally (`Spec.readAt_of_killAt`). Otherwise the first ancilla block of the gate stops
  being live at the third round of the gate without a measurement, and its lifetime ends with its
  last extraction step.

The clause on the links of a schedule is not used: a link acts only between live blocks
(`Spec.LinkAt`) and ends no lifetime.

## Main statements

* `SingleShotBlocks.Phys.Spec.readAt_of_killAt`: when the data block of every gate is live when
  the gate starts, every transversal measurement of the program is performed.
* `SingleShotBlocks.Phys.Spec.exists_meas_last_pairName`: for a well-formed schedule, every data
  lifetime has a last operation, a measurement, and a counted operation acts on it at every time
  step from its first location to that measurement.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
Quantum Inf. Comput. 14, 1338–1372 (2014), `arXiv:1310.2984v3`, line 95 (the basic model: a
time step in which a qubit experiences only noise is a wait location) and Sections 5–7.
-/

open Finset CSSTower SingleShotCirc SingleShotSpace

namespace SingleShotBlocks.Phys.Spec

variable {B T Nt Ni : ℕ} {Q CX CZ : Type} [Fintype Q] [DecidableEq Q]
  [Fintype CX] [DecidableEq CX] [Fintype CZ] [DecidableEq CZ]
  (E : Spec B T Nt Ni Q CX CZ)

omit [Fintype CX] [DecidableEq CX] [Fintype CZ] [DecidableEq CZ] in
/-- **Every transversal measurement of the program is performed** when the data block of every
gate is live when the gate starts (`Spec.DataLive`): a block that stops being live at the round
boundary `t` (`Spec.KillAt`, the third round of a gate) is measured there (`Spec.ReadAt`), the
transversal `CNOT` of the gate having acted (`Spec.cnotAt_of_dataLive`; Gottesman
`arXiv:1310.2984v3`, §6). -/
theorem readAt_of_killAt (hd : E.DataLive) {t : ℕ} {i : Fin B} (h : E.KillAt t i) :
    E.ReadAt t i := by
  obtain ⟨k, hk, hi⟩ := h
  exact ⟨k, E.cnotAt_of_dataLive hd k, hk, hi⟩

omit [DecidableEq CX] [DecidableEq CZ] in
/-- The transversal measurement of qubit `q` of a block measured at the boundary `b < T`. -/
theorem meas_mem_prog {b : ℕ} (hbT : b < T) {i : Fin B} (hr : E.ReadAt b i) (q : Q) :
    (E.lR (Fin.castSucc ⟨b, hbT⟩) i q, Op.meas (.inl (i, q) : Qubit B T Q CX CZ)) ∈ E.prog := by
  refine E.mem_prog_of_mem_roundProg (t := ⟨b, hbT⟩) ?_
  simp only [roundProg, readSeg, List.mem_append]
  refine Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
    (List.mem_flatMap.2 ⟨i, List.mem_finRange i, ?_⟩))))))
  rw [ite_eq_left hr]
  exact List.mem_map.2 ⟨q, mem_toList.2 (mem_univ q), rfl⟩

omit [DecidableEq CX] [DecidableEq CZ] in
/-- The final read-out of qubit `q` of a block live at the end. -/
theorem finalMeas_mem_prog {i : Fin B} (hend : E.EndLive i) (q : Q) :
    (E.lR (Fin.last T) i q, Op.meas (.inl (i, q) : Qubit B T Q CX CZ)) ∈ E.prog := by
  refine List.mem_append_right _ (List.mem_flatMap.2 ⟨i, List.mem_finRange i, ?_⟩)
  rw [ite_eq_left hend]
  exact List.mem_map.2 ⟨q, mem_toList.2 (mem_univ q), rfl⟩

/-- **A data lifetime ends with a measurement, and it has a location at every time step up to
it** (Gottesman `arXiv:1310.2984v3`, line 95: a time step in which a qubit experiences only noise
is a wait location; Sections 5–7). For a well-formed schedule
(`SingleShotBlocks.IsWellScheduled`), the lifetime `Spec.pairName c o` of qubit `o` of pair `c`,
on the qubit `q = Sum.elim id id o` of the block `i = Spec.pairBlock c o`, has an operation `x`
of `Spec.progJ` that
* is the measurement of the lifetime, labelled by the read-out of `(i, q)` at a round boundary
  `b` after the injection round: the transversal measurement of block `i` at `b < T`
  (`Spec.ReadAt`), or the final read-out at `b = T` with block `i` live at the end
  (`Spec.EndLive`);
* is the last operation on the lifetime: every operation of `Spec.progJ` on it is at a time step
  of the clock `Spec.clockTime P₀` no later than that of `x`;
* closes a run of locations: at every time step `u` after the read-out time step
  `(P₀ + pairRound c) (s S₀ + 2)` of the injection round and up to the time step of `x`, a counted
  operation of `Spec.progJ` acts on the lifetime (`Spec.exists_progJ_of_lt_of_le`).
The first location on the lifetime is at the time step right after that read-out time step
(`Spec.exists_progJ_eq_pairCell`). -/
theorem exists_meas_last_pairName
    (hw : IsWellScheduled E.chain.gate E.chain.link E.init₁ E.init₂) (P₀ : ℕ)
    (c : Fin (Nt + Ni)) (o : Q ⊕ Q) :
    ∃ x ∈ E.progJ, x.2 = Op.meas (E.pairName c o) ∧
      (∃ b : Fin (T + 1), x.1 = E.lR b (E.pairBlock c o) (Sum.elim id id o) ∧
        E.pairRound c < b ∧
        (((b : ℕ) < T ∧ E.ReadAt b (E.pairBlock c o)) ∨
          ((b : ℕ) = T ∧ E.EndLive (E.pairBlock c o)))) ∧
      (∀ y ∈ E.progJ, E.pairName c o ∈ y.2.supp →
        E.clockTime P₀ y.1 ≤ E.clockTime P₀ x.1) ∧
      ∀ u, (P₀ + E.pairRound c) * (E.s * E.S₀ + 2) < u → u ≤ E.clockTime P₀ x.1 →
        ∃ y ∈ E.progJ, E.Counted y.1 ∧ E.pairName c o ∈ y.2.supp ∧ E.clockTime P₀ y.1 = u := by
  classical
  set i := E.pairBlock c o with hi
  set q : Q := Sum.elim id id o with hq
  have he : E.pairEmb c o = .inl (i, q) := E.pairEmb_eq c o
  have ht₀T := E.pairRound_lt c
  have hd : E.DataLive := E.dataLive_of_schedOcc fun k => (hw.2.1 k).1
  have hK0 : 0 < E.s * E.S₀ + 2 := by omega
  have hnq : (E.pairName c o).1 = .inl (i, q) := by rw [pairName_apply, he]
  -- the rounds through which block `i` stays live from the injection round on
  let Pl : ℕ → Prop := fun t => ∀ t', E.pairRound c ≤ t' → t' ≤ t → E.liveN t' i = true
  have hP0 : Pl (E.pairRound c) := fun t' h₁ h₂ => by
    rw [le_antisymm h₂ h₁]
    exact E.liveN_pairBlock c o
  set t₁ := Nat.findGreatest Pl (T - 1) with ht₁
  have ht₀₁ : E.pairRound c ≤ t₁ := Nat.le_findGreatest (by omega) hP0
  have ht₁T : t₁ ≤ T - 1 := Nat.findGreatest_le _
  have hP1 : Pl t₁ := Nat.findGreatest_spec (P := Pl) (m := E.pairRound c) (by omega) hP0
  -- every operation on the lifetime is no later than the end of round `t₁`
  have hlast : ∀ y ∈ E.progJ, E.pairName c o ∈ y.2.supp →
      E.clockTime P₀ y.1 ≤ (P₀ + t₁ + 1) * (E.s * E.S₀ + 2) := by
    intro y hy hs
    obtain ⟨cy, -⟩ := E.counted_of_mem_progJ_pairName P₀ hy hs
    obtain ⟨t₂, ht₂, -, h₁, h₂⟩ := E.exists_liveN_of_mem_progJ P₀ hy cy hs hnq
    have hPt₂ : Pl t₂ := by
      intro t h₃ h₄
      have hu₁ := Nat.mul_le_mul_right (E.s * E.S₀ + 2) (Nat.add_le_add_left h₃ P₀)
      have hu₂ := Nat.mul_le_mul_right (E.s * E.S₀ + 2) (Nat.add_le_add_left h₄ P₀)
      obtain ⟨z, hz, cz, hzs, hzt⟩ := E.exists_progJ_of_lt_of_le P₀ hy hs
        (u := (P₀ + t) * (E.s * E.S₀ + 2) + 1) (by omega) (by omega)
      obtain ⟨t', -, hl, h₅, h₆⟩ := E.exists_liveN_of_mem_progJ P₀ hz cz hzs hnq
      rw [hzt] at h₅ h₆
      have e₁ : P₀ + t' ≤ P₀ + t :=
        Nat.le_of_mul_le_mul_right
          (show (P₀ + t') * (E.s * E.S₀ + 2) ≤ (P₀ + t) * (E.s * E.S₀ + 2) by omega) hK0
      have e₂ : P₀ + t < P₀ + t' + 1 :=
        Nat.lt_of_mul_lt_mul_right (a := E.s * E.S₀ + 2) (by omega)
      obtain rfl : t' = t := by omega
      exact hl
    have ht₂₁ : t₂ ≤ t₁ := Nat.le_findGreatest (by omega) hPt₂
    have := Nat.mul_le_mul_right (E.s * E.S₀ + 2) (show P₀ + t₂ + 1 ≤ P₀ + t₁ + 1 by omega)
    omega
  -- a measurement of the qubit `(i, q)` after the injection round and no later than the boundary
  -- `t₁ + 1` acts on the lifetime
  have hname : ∀ (b : Fin (T + 1)) (g : E.Name), E.pairRound c < b → (b : ℕ) ≤ t₁ + 1 →
      (E.lR b i q, Op.meas g) ∈ E.progJ → g.1 = .inl (i, q) → g = E.pairName c o := by
    intro b g hb hb' hx hg
    have hn : g ∈ (Op.meas g).supp := List.mem_singleton_self g
    rcases E.name_cases_of_mem_progJ hx hn with ⟨c', o', rfl⟩ | ⟨a, ha⟩ | ⟨iq, h, -⟩
    · have he' : E.pairEmb c' o' = .inl (i, q) := by rw [← hg, pairName_apply]
      have h₁ := E.pairRound_le_of_fineRank_lt hx hn (he.trans he'.symm)
        (by simp only [fineRank, lR, lEP, timeRank, labKind]; omega)
      have h₂ : E.pairRound c' < b := by
        rcases E.pairRound_le_of_mem_progJ c' hx hn with ⟨l, hl, -⟩ | ⟨r, hr, hlt⟩
        · cases hl
        · simp only [lR, Sum.inl.injEq, Sum.inr.injEq] at hr
          rwa [← hr] at hlt
      have h₃ : E.pairRound c' = E.pairRound c := by
        by_contra hne
        have hborn : E.BornAt (E.pairRound c') i := by
          refine ⟨c', rfl, ?_⟩
          have hb := (Prod.mk.inj (Sum.inl.inj ((E.pairEmb_eq c' o').symm.trans he'))).1
          rcases o' with q' | q'
          exacts [Or.inl hb, Or.inr hb]
        have h₄ := E.liveN_pred_eq_false_of_bornAt hw hborn (by omega)
        rw [hP1 _ (by omega) (by omega)] at h₄
        cases h₄
      obtain rfl := E.pairRound_injective h₃
      obtain rfl := (E.pairEmb c').injective (he'.trans he.symm)
      rfl
    · rw [hg] at ha
      cases ha
    · cases congrArg Prod.fst h
  -- the measurement ending the lifetime
  obtain ⟨b, hbT, hbt, hcase, hmem⟩ : ∃ b : Fin (T + 1), E.pairRound c < b ∧
      (b : ℕ) = t₁ + 1 ∧ (((b : ℕ) < T ∧ E.ReadAt b i) ∨ ((b : ℕ) = T ∧ E.EndLive i)) ∧
      (E.lR b i q, Op.meas (.inl (i, q) : Qubit B T Q CX CZ)) ∈ E.prog := by
    rcases Nat.lt_or_ge t₁ (T - 1) with h | h
    · -- block `i` stops being live at the boundary `t₁ + 1 < T`: it is measured there
      have hnot : ¬ Pl (t₁ + 1) := Nat.findGreatest_is_greatest (Nat.lt_succ_self _) (by omega)
      have hdead : E.liveN (t₁ + 1) i = false := by
        by_contra hl
        rw [Bool.not_eq_false] at hl
        refine hnot fun t' h₁ h₂ => ?_
        rcases Nat.lt_or_ge t' (t₁ + 1) with h₃ | h₃
        · exact hP1 t' h₁ (by omega)
        · rwa [show t' = t₁ + 1 by omega]
      have hkill : E.KillAt (t₁ + 1) i := by
        by_contra hk
        rw [E.liveN_succ (hP1 t₁ ht₀₁ le_rfl) hk] at hdead
        cases hdead
      have hr := E.readAt_of_killAt hd hkill
      exact ⟨Fin.castSucc ⟨t₁ + 1, by omega⟩, by simp only [Fin.val_castSucc]; omega, rfl,
        Or.inl ⟨by simp only [Fin.val_castSucc]; omega, hr⟩, E.meas_mem_prog (by omega) hr q⟩
    · -- block `i` is live up to the last round
      have hend : E.EndLive i := ⟨by omega, hP1 (T - 1) (by omega) (by omega)⟩
      exact ⟨Fin.last T, by simp only [Fin.val_last]; omega, by simp only [Fin.val_last]; omega,
        Or.inr ⟨rfl, hend⟩, E.finalMeas_mem_prog hend q⟩
  obtain ⟨g, hg⟩ := E.exists_tagged_mem_progJ hmem ⟨_, rfl⟩
  have hg' : (E.lR b i q, Op.meas (E.pairName c o)) ∈ E.progJ := by
    have h := hname b ((.inl (i, q) : Qubit B T Q CX CZ), g (.inl (i, q))) hbT hbt.le hg rfl
    rw [← h]
    exact hg
  have hs' : E.pairName c o ∈ (Op.meas (E.pairName c o)).supp := List.mem_singleton_self _
  have htx : E.clockTime P₀ (E.lR b i q) = (P₀ + t₁ + 1) * (E.s * E.S₀ + 2) := by
    rw [clockTime_lR, hbt, add_assoc]
  refine ⟨_, hg', rfl, ⟨b, rfl, hbT, hcase⟩, fun y hy hs => ?_,
    fun u h₁ h₂ => E.exists_progJ_of_lt_of_le P₀ hg' hs' h₁ h₂⟩
  rw [htx]
  exact hlast y hy hs

end SingleShotBlocks.Phys.Spec
