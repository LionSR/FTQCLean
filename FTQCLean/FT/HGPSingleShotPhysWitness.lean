/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.HGPSingleShotPhysProtocol

/-!
# Non-vacuity of the bound of the physical circuit

`SingleShotCSSFamily.constant_overhead_protocol_phys` concludes `CSSProtocol.PhysBound`, a bound in
total variation between the law of the controller's read-outs of the physical circuit and the Born
law of the logical circuit (Gottesman `arXiv:1310.2984v3`, Theorem 1 and §§5–7). `PhysBound` is
quantified over many premises: liveness of the data blocks (`DataLive`), stopped decoders, a
read-out `rd` with logical actions `Me`, a product `Wlog` of logical subspaces, residual subspaces
`Sp0` of the initial towers, and read-out points live at the end. This file shows that all of
them hold at once for a natural class of protocols, and states the bound with every premise
discharged.

## The class of protocols

* The schedule is well formed (`SingleShotBlocks.IsWellScheduled`, decidable): the initial blocks
  are distinct, and every gate starts on a data block occupied in the schedule
  (`SingleShotBlocks.schedOcc`) and on two free ancilla blocks.
* The gates are arbitrary logical CSS gates (`HGPCSSGate`), with at least one gate.
* Every initial pair is a pair of logical CSS states of one block (`SingleShotCSS.pairCode`,
  `SingleShotCSS.IsLogicalCSS`: `C_X ≤ V ≤ C_Z^⊥`), for instance logical basis states.
* The read-out points are at the end, on blocks occupied at the end of the schedule.

## The data

* Decoders: `SingleShotCSS.ssfDecS`, `SingleShotCSS.ssfDecS₁`, terminal runs of the small-set-flip
  decoder (`SingleShot.exists_terminal`).
* Read-out: `SingleShotCSS.logRead`, the class in the logical `X` space `C_Z^⊥ / C_X`
  (`SingleShotCSS.LogX`) of the `X` part. Every logical CSS gate acts on it by the invertible map
  `SingleShotCSS.logMe` (`logRead_frame`); invertibility follows from the commutation form of the
  frame pair, so no logical basis is needed.
* Logical subspaces: `SingleShotCSS.CSSProtocol.initLog`, the read-outs of the points of the
  initial pairs; they satisfy `hW` for initial pairs of independent blocks (`mem_pi_initLog_iff`).
* Residual subspaces: `SingleShotCSS.CSSProtocol.initSp`, the points of the CSS states of the
  initial pairs (`initSp_spec`, `outFrame_mem_initSp`).
* Liveness: `SingleShotBlocks.Phys.Spec.liveN_mul_add_iff` computes the live blocks of the physical
  circuit from `schedOcc`, giving `DataLive` and liveness at the end; `liveRun_of_schedOcc` gives
  liveness in the logical run.

## Main statements

* `SingleShotCSS.CSSProtocol.explicitPhysBound_of_physBound`: `PhysBound` gives the bound with
  every premise discharged (`ExplicitPhysBound`).
* `SingleShotCSSFamily.constant_overhead_protocol_phys_explicit`: the constant-overhead protocol
  satisfies `ExplicitPhysBound` for the class above.
* `SingleShotBlocks.exists_isWellScheduled`: on four or more blocks there is a schedule of the
  class with one gate and one initial pair, and a block occupied at the end.
* `SingleShotCSS.CSSProtocol.rd_eq_zero_of_hW_identity`, `not_hW_logRead_of_identity`: with an
  initial encoded Bell pair, `hW` forces the read-out to vanish on every logical operator; so
  `PhysBound` is vacuous for such protocols with the logical read-out. The product hypothesis
  `hW` is what restricts the initial pairs to pairs of independent blocks.

**Scope restriction:** the class covered is the one above: well-formed schedules with at least
one gate, logical CSS gates, initial pairs that are pairs of logical CSS states of one block, the
logical read-out `logRead` in the `Z` basis, and read-out points at the end on occupied blocks.
Initial encoded Bell pairs are excluded by the obstruction above. The existence of a schedule of
the class needs at least four blocks, which `constant_overhead_protocol_phys` does not state for
its number of blocks `B`, and `Nt + Ni ≤ W ^ βt` needs `βt ≥ 1` for `Nt, Ni ≥ 1`. The other
restrictions of `FTQCLean/FT/HGPSingleShotPhysProtocol.lean` apply; see
`docs/paper-gaps/gottesman_unencoding.tex`.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
Quantum Inf. Comput. 14, 1338–1372 (2014), `arXiv:1310.2984v3`, Theorem 1 and §§5–7.
-/

open Finset Matrix

namespace SingleShotBlocks

/-- **The occupied blocks of a schedule**: block `i` is occupied at the start when it holds a
half of an initial pair `(i₁ j, i₂ j)`; step `k` occupies its output block `anc₂` and frees its
data block and its first ancilla block. A block is occupied when `schedOcc` is `1`. -/
def schedOcc {B Nt Ni : ℕ} (tele : Fin Nt → TeleGate B) (i₁ i₂ : Fin Ni → Fin B) :
    ℕ → Fin B → F2
  | 0 => fun i => if ∃ j, i₁ j = i ∨ i₂ j = i then 1 else 0
  | k + 1 =>
    if h : k < Nt then fun i =>
      if i = (tele ⟨k, h⟩).anc₂ then 1
      else if i = (tele ⟨k, h⟩).data ∨ i = (tele ⟨k, h⟩).anc₁ then 0
      else schedOcc tele i₁ i₂ k i
    else schedOcc tele i₁ i₂ k

/-- **A well-formed schedule** of teleported gates on initial pairs: the initial blocks are
distinct, and every gate starts on an occupied data block and on two free ancilla blocks
(`schedOcc`). -/
def IsWellScheduled {B Nt Ni : ℕ} (tele : Fin Nt → TeleGate B) (i₁ i₂ : Fin Ni → Fin B) : Prop :=
  Function.Injective (Sum.elim i₁ i₂) ∧
    ∀ k : Fin Nt, schedOcc tele i₁ i₂ k (tele k).data = 1 ∧
      schedOcc tele i₁ i₂ k (tele k).anc₁ = 0 ∧ schedOcc tele i₁ i₂ k (tele k).anc₂ = 0

/-- Well-formedness of a schedule is decidable. -/
instance instDecidableIsWellScheduled {B Nt Ni : ℕ} (tele : Fin Nt → TeleGate B)
    (i₁ i₂ : Fin Ni → Fin B) : Decidable (IsWellScheduled tele i₁ i₂) := by
  unfold IsWellScheduled
  infer_instance

/-- In a well-formed schedule the initial blocks avoid the ancilla blocks of the first gate. -/
theorem IsWellScheduled.init_ne {B Nt Ni : ℕ} {tele : Fin Nt → TeleGate B}
    {i₁ i₂ : Fin Ni → Fin B} (h : IsWellScheduled tele i₁ i₂) (hNt : 0 < Nt) (j : Fin Ni) :
    i₁ j ≠ (tele ⟨0, hNt⟩).anc₁ ∧ i₁ j ≠ (tele ⟨0, hNt⟩).anc₂ ∧
      i₂ j ≠ (tele ⟨0, hNt⟩).anc₁ ∧ i₂ j ≠ (tele ⟨0, hNt⟩).anc₂ := by
  obtain ⟨-, h₁, h₂⟩ := h.2 ⟨0, hNt⟩
  have h10 : (1 : F2) ≠ 0 := by decide
  have key : ∀ i, schedOcc tele i₁ i₂ 0 i = 0 → i₁ j ≠ i ∧ i₂ j ≠ i := fun i hi =>
    ⟨fun e => h10 (by rw [← hi]; exact (ite_eq_left ⟨j, Or.inl e⟩).symm),
      fun e => h10 (by rw [← hi]; exact (ite_eq_left ⟨j, Or.inr e⟩).symm)⟩
  exact ⟨(key _ h₁).1, (key _ h₂).1, (key _ h₁).2, (key _ h₂).2⟩

/-- One step of `schedOcc`. -/
theorem schedOcc_succ {B Nt Ni : ℕ} (tele : Fin Nt → TeleGate B) (i₁ i₂ : Fin Ni → Fin B) {k : ℕ}
    (hk : k < Nt) (i : Fin B) :
    schedOcc tele i₁ i₂ (k + 1) i =
      if i = (tele ⟨k, hk⟩).anc₂ then 1
      else if i = (tele ⟨k, hk⟩).data ∨ i = (tele ⟨k, hk⟩).anc₁ then 0
      else schedOcc tele i₁ i₂ k i := by
  simp [schedOcc, hk]

namespace Phys.Spec

variable {B T Nt Ni : ℕ} {Q CX CZ : Type} [Fintype Q] [DecidableEq Q]
  (E : Spec B T Nt Ni Q CX CZ)

/-- Division with remainder by `p` is unique. -/
theorem mul_add_inj {p a b r s : ℕ} (hr : r < p) (hs : s < p) (h : p * a + r = p * b + s) :
    a = b ∧ r = s := by
  have hp : 0 < p := by omega
  have h1 : (p * a + r) / p = a := by rw [Nat.mul_add_div hp, Nat.div_eq_of_lt hr, add_zero]
  have h2 : (p * b + s) / p = b := by rw [Nat.mul_add_div hp, Nat.div_eq_of_lt hs, add_zero]
  have hab : a = b := by rw [← h1, ← h2, h]
  subst hab
  exact ⟨rfl, by omega⟩

/-- One round of `liveN`. -/
theorem liveN_succ_iff (t : ℕ) (i : Fin B) :
    E.liveN (t + 1) i = true ↔
      E.BornAt (t + 1) i ∨ (E.liveN t i = true ∧ ¬ E.KillAt (t + 1) i) := by
  simp [liveN]

/-- The pairs are injected on the initial blocks at round `0` and on the ancilla blocks of gate
`k` at round `period · k`. -/
theorem bornAt_iff (t : ℕ) (i : Fin B) :
    E.BornAt t i ↔ (t = 0 ∧ ∃ j, E.init₁ j = i ∨ E.init₂ j = i) ∨
      ∃ k : Fin Nt, E.chain.period * k = t ∧
        ((E.chain.gate k).anc₁ = i ∨ (E.chain.gate k).anc₂ = i) := by
  constructor
  · rintro ⟨c, hc, h⟩
    induction c using Fin.addCases with
    | left k =>
      exact Or.inr ⟨k, by simpa [pairRound] using hc, by simpa [pairFst, pairSnd] using h⟩
    | right j =>
      exact Or.inl ⟨by simpa [pairRound] using hc.symm, j, by simpa [pairFst, pairSnd] using h⟩
  · rintro (⟨rfl, j, h⟩ | ⟨k, hk, h⟩)
    · exact ⟨Fin.natAdd Nt j, by simp [pairRound], by simpa [pairFst, pairSnd] using h⟩
    · exact ⟨Fin.castAdd Ni k, by simpa [pairRound] using hk, by simpa [pairFst, pairSnd] using h⟩

/-- No pair is injected strictly inside a step. -/
theorem not_bornAt_mul_add {k r : ℕ} (hr0 : 0 < r) (hr : r < E.chain.period) (i : Fin B) :
    ¬ E.BornAt (E.chain.period * k + r) i := by
  rw [bornAt_iff]
  rintro (⟨h, -⟩ | ⟨k', hk', -⟩)
  · omega
  · have := (mul_add_inj (p := E.chain.period) (r := 0) E.chain.period_pos hr
      (by rw [add_zero]; exact hk')).2
    omega

/-- The pairs injected at the start of step `k`. -/
theorem bornAt_mul_iff {k : ℕ} (hk : k < Nt) (i : Fin B) :
    E.BornAt (E.chain.period * k) i ↔ (k = 0 ∧ ∃ j, E.init₁ j = i ∨ E.init₂ j = i) ∨
      ((E.chain.gate ⟨k, hk⟩).anc₁ = i ∨ (E.chain.gate ⟨k, hk⟩).anc₂ = i) := by
  have hp := E.chain.period_pos
  rw [bornAt_iff]
  constructor
  · rintro (⟨h, hj⟩ | ⟨k', hk', h⟩)
    · exact Or.inl ⟨by simpa [hp.ne'] using h, hj⟩
    · have := (mul_add_inj (p := E.chain.period) (a := k') (b := k) (r := 0) (s := 0) hp hp
        (by rw [add_zero, add_zero]; exact hk')).1
      have e : k' = ⟨k, hk⟩ := Fin.ext this
      exact Or.inr (e ▸ h)
  · rintro (⟨rfl, hj⟩ | h)
    · exact Or.inl ⟨by simp, hj⟩
    · exact Or.inr ⟨⟨k, hk⟩, rfl, h⟩

/-- The transversal measurements inside step `k` happen at its third round. -/
theorem killAt_mul_add_iff {k r : ℕ} (hk : k < Nt) (hr : r < E.chain.period) (i : Fin B) :
    E.KillAt (E.chain.period * k + r) i ↔
      r = 2 ∧ ((E.chain.gate ⟨k, hk⟩).data = i ∨ (E.chain.gate ⟨k, hk⟩).anc₁ = i) := by
  have h3 := E.chain.three_le_period
  constructor
  · rintro ⟨k', hk', h⟩
    obtain ⟨e1, e2⟩ := mul_add_inj (by omega) hr hk'
    have e : k' = ⟨k, hk⟩ := Fin.ext e1
    exact ⟨e2.symm, e ▸ h⟩
  · rintro ⟨rfl, h⟩
    exact ⟨⟨k, hk⟩, rfl, h⟩

/-- The condition of `liveN_mul_add_iff`: in round `r` of step `k`, block `i` is occupied at the
start of the step or receives the ancilla pair of the step, and it is not measured at the third
round of the step. -/
def LiveIn (k : ℕ) (hk : k < Nt) (r : ℕ) (i : Fin B) : Prop :=
  (schedOcc E.chain.gate E.init₁ E.init₂ k i = 1 ∨ i = (E.chain.gate ⟨k, hk⟩).anc₁ ∨
    i = (E.chain.gate ⟨k, hk⟩).anc₂) ∧
  ¬ (2 ≤ r ∧ (i = (E.chain.gate ⟨k, hk⟩).data ∨ i = (E.chain.gate ⟨k, hk⟩).anc₁))

/-- One round inside a step for `liveN_mul_add_iff`. -/
theorem liveN_mul_add_succ_iff {k : ℕ} (hk : k < Nt) {r : ℕ} (hr : r + 1 < E.chain.period)
    (i : Fin B) (ih : E.liveN (E.chain.period * k + r) i = true ↔ E.LiveIn k hk r i) :
    E.liveN (E.chain.period * k + (r + 1)) i = true ↔ E.LiveIn k hk (r + 1) i := by
  have hK := E.killAt_mul_add_iff hk hr i
  have hb := E.not_bornAt_mul_add (k := k) (by omega) hr i
  rw [← add_assoc] at hK hb ⊢
  rw [liveN_succ_iff, ih, hK]
  unfold LiveIn
  constructor
  · rintro (h | ⟨⟨h1, h2⟩, h4⟩)
    · exact absurd h hb
    · refine ⟨h1, fun ⟨h5, h6⟩ => ?_⟩
      rcases Nat.lt_or_ge r 2 with h7 | h7
      · exact h4 ⟨by omega, h6.imp Eq.symm Eq.symm⟩
      · exact h2 ⟨h7, h6⟩
  · rintro ⟨h1, h2⟩
    exact Or.inr ⟨⟨h1, fun ⟨h5, h6⟩ => h2 ⟨by omega, h6⟩⟩,
      fun ⟨h5, h6⟩ => h2 ⟨by omega, h6.imp Eq.symm Eq.symm⟩⟩

/-- `liveN_mul_add_iff` inside step `k` from its first round. -/
theorem liveN_mul_add_iff_of_zero {k : ℕ} (hk : k < Nt)
    (h0 : ∀ i, E.liveN (E.chain.period * k + 0) i = true ↔ E.LiveIn k hk 0 i) :
    ∀ r, r < E.chain.period → ∀ i,
      (E.liveN (E.chain.period * k + r) i = true ↔ E.LiveIn k hk r i) := by
  intro r
  induction r with
  | zero => exact fun _ => h0
  | succ r ih => exact fun hr i => E.liveN_mul_add_succ_iff hk hr i (ih (by omega) i)

/-- **The live blocks inside a step**: in round `r` of step `k`, a block is live when it is
occupied at the start of the step or receives the ancilla pair of the step, and it has not been
measured at the third round of the step. -/
theorem liveN_mul_add_iff : ∀ (k : ℕ) (hk : k < Nt) (r : ℕ), r < E.chain.period → ∀ i : Fin B,
    (E.liveN (E.chain.period * k + r) i = true ↔ E.LiveIn k hk r i) := by
  have h3 := E.chain.three_le_period
  have h10 : (1 : F2) ≠ 0 := by decide
  intro k
  induction k with
  | zero =>
    intro hk
    refine E.liveN_mul_add_iff_of_zero hk fun i => ?_
    have := E.bornAt_mul_iff hk i
    simp only [mul_zero, add_zero] at this ⊢
    simp only [liveN, decide_eq_true_eq, this, LiveIn, schedOcc]
    constructor
    · rintro (⟨-, hj⟩ | h)
      · exact ⟨Or.inl (by simp [hj]), by omega⟩
      · exact ⟨Or.inr (h.imp Eq.symm Eq.symm), by omega⟩
    · rintro ⟨h | h, -⟩
      · refine Or.inl ⟨trivial, ?_⟩
        by_contra hn
        exact h10 (by rw [← h]; simp [hn])
      · exact Or.inr (h.imp Eq.symm Eq.symm)
  | succ k ihk =>
    intro hk
    refine E.liveN_mul_add_iff_of_zero hk fun i => ?_
    have hk' : k < Nt := by omega
    have hprev := ihk hk' (E.chain.period - 1) (by omega) i
    have e : E.chain.period * (k + 1) + 0 = E.chain.period * k + (E.chain.period - 1) + 1 := by
      rw [add_zero, Nat.mul_succ]
      omega
    have hb := E.bornAt_mul_iff hk i
    have hK : ¬ E.KillAt (E.chain.period * (k + 1)) i := by
      rintro ⟨k', hk'', -⟩
      have := (mul_add_inj (p := E.chain.period) (a := k') (b := k + 1) (r := 2) (s := 0)
        (by omega) E.chain.period_pos (by rw [add_zero]; exact hk'')).2
      omega
    rw [add_zero] at e
    rw [add_zero, e, liveN_succ_iff, ← e, hb, hprev]
    simp only [LiveIn, hK, not_false_eq_true, and_true, schedOcc_succ _ _ _ hk']
    have hda₁ := (E.chain.gate ⟨k, hk'⟩).data_ne_anc₁
    have hda₂ := (E.chain.gate ⟨k, hk'⟩).data_ne_anc₂
    have ha₁₂ := (E.chain.gate ⟨k, hk'⟩).anc₁_ne_anc₂
    by_cases h2 : i = (E.chain.gate ⟨k, hk'⟩).anc₂
    · subst h2
      simp [hda₂.symm, ha₁₂.symm, show ¬ (2 ≤ E.chain.period - 1 ∧ False) by simp]
    · by_cases h1 : i = (E.chain.gate ⟨k, hk'⟩).data ∨ i = (E.chain.gate ⟨k, hk'⟩).anc₁
      · have h2le : 2 ≤ E.chain.period - 1 := by omega
        simp only [h2, h1, ite_true, ite_false]
        simp [h2le, eq_comm, h10.symm]
      · have hn1 : ¬ i = (E.chain.gate ⟨k, hk'⟩).anc₁ := fun h => h1 (Or.inr h)
        simp only [h2, h1, ite_false]
        simp only [hn1, eq_comm (a := i), or_false, false_or, not_and, and_false, not_false_eq_true,
          and_true, false_and, add_eq_zero, one_ne_zero]
        tauto

/-- **The data block of every gate is live when the gate starts** as soon as it is occupied in the
schedule (`schedOcc`). -/
theorem dataLive_of_schedOcc (h : ∀ k : Fin Nt, schedOcc E.chain.gate E.init₁ E.init₂ k
    (E.chain.gate k).data = 1) : E.DataLive := by
  intro k
  have := (E.liveN_mul_add_iff k k.isLt 0 E.chain.period_pos (E.chain.gate k).data).2
    ⟨Or.inl (h k), by omega⟩
  rwa [add_zero] at this

/-- **A block occupied after the last step is live at the end of the run**, when the run has the
`period · Nt` rounds of the chain and at least one step. -/
theorem endLive_of_schedOcc (hT : T = E.chain.period * Nt) (hNt : 0 < Nt) {i : Fin B}
    (h : schedOcc E.chain.gate E.init₁ E.init₂ Nt i = 1) : E.EndLive i := by
  have h3 := E.chain.three_le_period
  have hk : Nt - 1 < Nt := by omega
  have hP : 0 < E.chain.period * Nt := Nat.mul_pos E.chain.period_pos hNt
  have e : T - 1 = E.chain.period * (Nt - 1) + (E.chain.period - 1) := by
    have : E.chain.period * Nt = E.chain.period * (Nt - 1) + E.chain.period := by
      rw [← Nat.mul_succ]
      congr 1
      omega
    omega
  refine ⟨by omega, ?_⟩
  rw [e, E.liveN_mul_add_iff (Nt - 1) hk _ (by omega)]
  have h10 : (0 : F2) ≠ 1 := by decide
  have hs := schedOcc_succ E.chain.gate E.init₁ E.init₂ hk i
  rw [show Nt - 1 + 1 = Nt by omega, h] at hs
  unfold LiveIn
  by_cases h2 : i = (E.chain.gate ⟨Nt - 1, hk⟩).anc₂
  · have e2 := (E.chain.gate ⟨Nt - 1, hk⟩).data_ne_anc₂
    have e1 := (E.chain.gate ⟨Nt - 1, hk⟩).anc₁_ne_anc₂
    refine ⟨Or.inr (Or.inr h2), fun ⟨_, h4⟩ => ?_⟩
    rcases h4 with h4 | h4
    · exact e2 (h4.symm.trans h2)
    · exact e1 (h4.symm.trans h2)
  · by_cases h1 : i = (E.chain.gate ⟨Nt - 1, hk⟩).data ∨ i = (E.chain.gate ⟨Nt - 1, hk⟩).anc₁
    · rw [ite_eq_right h2, ite_eq_left h1] at hs
      exact absurd hs.symm h10
    · rw [ite_eq_right h2, ite_eq_right h1] at hs
      exact ⟨Or.inl hs.symm, fun ⟨_, h4⟩ => h1 h4⟩

end Phys.Spec

namespace TeleChain

variable {B T : ℕ}

/-- **The occupied blocks are alive in the logical run** when the data block of every gate is
occupied when the gate starts. -/
theorem liveRun_of_schedOcc {Nt Ni : ℕ} (C : TeleChain B T Nt) (i₁ i₂ : Fin Ni → Fin B)
    (hd : ∀ k : Fin Nt, schedOcc C.gate i₁ i₂ k (C.gate k).data = 1) :
    ∀ n i, schedOcc C.gate i₁ i₂ n i = 1 → C.liveRun n i = 1 := by
  intro n
  induction n with
  | zero => intro i _; rfl
  | succ n ih =>
    intro i hi
    by_cases hn : n < Nt
    · rw [schedOcc_succ _ _ _ hn] at hi
      simp only [liveRun] at ih ⊢
      rw [blockRun_succ _ _ _ hn]
      by_cases h2 : i = (C.gate ⟨n, hn⟩).anc₂
      · rw [ite_eq_left h2]
        exact ih _ (hd ⟨n, hn⟩)
      · rw [ite_eq_right h2] at hi ⊢
        by_cases h1 : i = (C.gate ⟨n, hn⟩).data ∨ i = (C.gate ⟨n, hn⟩).anc₁
        · rw [ite_eq_left h1] at hi
          exact absurd hi (by decide)
        · rw [ite_eq_right h1] at hi ⊢
          exact ih i hi
    · simp only [schedOcc, hn, dite_false] at hi
      simp only [liveRun, blockRun, hn, dite_false] at ih ⊢
      exact ih i hi

end TeleChain

end SingleShotBlocks

namespace SingleShotCSS

open SingleShotBlocks SingleShotBlocks.Phys HGPSSF CircuitMemory FTQCLean FTQCLean.Tower

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
  {H : Matrix κ ι F2}

/-! ### The logical read-out in the `Z` basis -/

/-- **The logical `X` space of `hgp H H`**: the `X`-type operators commuting with the `Z`
stabilizers modulo the `X` stabilizers, `C_Z^⊥ / C_X`. A measurement of every qubit of a block in
the `Z` basis reveals the class of the `X` part of its frame in this space. -/
abbrev LogX (H : Matrix κ ι F2) : Type :=
  ↥(hgpEngineCode H).C_Z.dual ⧸ (hgpEngineCode H).C_X.comap (hgpEngineCode H).C_Z.dual.subtype

/-- The logical `X` space is finite. -/
noncomputable instance instFintypeLogX : Fintype (LogX H) :=
  haveI : Finite (LogX H) := Finite.of_surjective _ (Submodule.mkQ_surjective _)
  Fintype.ofFinite _

/-- Equality in the logical `X` space is decidable (classically). -/
noncomputable instance instDecidableEqLogX : DecidableEq (LogX H) :=
  Classical.decEq _

/-- A projection of all `X`-type operators onto `C_Z^⊥`, along a chosen complement. -/
noncomputable def logProj (H : Matrix κ ι F2) :
    (Qb κ ι → F2) →ₗ[F2] ↥(hgpEngineCode H).C_Z.dual :=
  Submodule.projectionOnto _ _
    (Classical.choose_spec (Submodule.exists_isCompl (hgpEngineCode H).C_Z.dual))

/-- The projection fixes `C_Z^⊥`. -/
theorem logProj_of_mem {c : Qb κ ι → F2} (hc : c ∈ (hgpEngineCode H).C_Z.dual) :
    logProj H c = ⟨c, hc⟩ :=
  Submodule.projectionOnto_apply_of_mem_left _ hc

/-- **The logical read-out in the `Z` basis**: the class in `C_Z^⊥ / C_X` of the projection of the
`X` part of a Pauli point. On points of zero syndrome it is the class of the `X` part itself. -/
noncomputable def logRead (H : Matrix κ ι F2) : Symp (Qb κ ι) F2 →ₗ[F2] LogX H :=
  Submodule.mkQ _ ∘ₗ logProj H ∘ₗ Symp.x

/-- On a point whose `X` part lies in `C_Z^⊥`, the read-out is the class of the `X` part. -/
theorem logRead_of_mem {v : Symp (Qb κ ι) F2} (hv : Symp.x v ∈ (hgpEngineCode H).C_Z.dual) :
    logRead H v = Submodule.Quotient.mk ⟨Symp.x v, hv⟩ := by
  simp only [logRead, LinearMap.coe_comp, Function.comp_apply, logProj_of_mem hv,
    Submodule.mkQ_apply]

/-- The read-out vanishes on the stabilizers. -/
theorem logRead_stab : ∀ s ∈ hgpSympStab H, logRead H s = 0 := by
  intro s hs
  have hx := (CSSCode.mem_sympStab.1 (show s ∈ (hgpEngineCode H).sympStab from hs)).1
  rw [logRead_of_mem ((hgpEngineCode H).orth hx), Submodule.Quotient.mk_eq_zero]
  exact hx

/-- The read-out sees only the `X` part. -/
theorem logRead_x (v : Symp (Qb κ ι) F2) : logRead H v = logRead H (Symp.mk (Symp.x v) 0) :=
  rfl

/-- **The logical action of a logical CSS gate in the `Z` basis**: `Lx` on `C_Z^⊥ / C_X`. -/
noncomputable def logAct (G : HGPCSSGate H) : LogX H →ₗ[F2] LogX H :=
  Submodule.mapQ _ _ (G.Lx.restrict G.isFramePair.x_log) fun _ hc =>
    Submodule.mem_comap.2 (Submodule.mem_comap.2
      (G.isFramePair.x_stab _ (Submodule.mem_comap.1 hc)))

/-- The logical action on a class. -/
theorem logAct_mk (G : HGPCSSGate H) (c : ↥(hgpEngineCode H).C_Z.dual) :
    logAct G (Submodule.Quotient.mk c) =
      Submodule.Quotient.mk ⟨G.Lx c, G.isFramePair.x_log _ c.2⟩ :=
  rfl

/-- The logical action of a logical CSS gate is injective: if `Lx c ∈ C_X` then `c` pairs to `0`
with every `a ∈ C_X^⊥`, since `Lx c ⬝ Lz a = c ⬝ a` and `Lz a ∈ C_X^⊥`; so `c ∈ C_X^⊥⊥ = C_X`. -/
theorem logAct_injective (G : HGPCSSGate H) : Function.Injective (logAct G) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  induction a using Submodule.Quotient.induction_on with
  | _ c =>
  rw [logAct_mk, Submodule.Quotient.mk_eq_zero] at ha
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.subtype_apply,
    ← LinearCode.dual_dual (hgpEngineCode H).C_X]
  refine LinearCode.mem_dual.2 fun a haa => ?_
  have hf := G.isFramePair.form c c.2 a haa
  have h0 : G.Lx c ⬝ᵥ G.Lz a = 0 := LinearCode.mem_dual.1 (G.lz_dual a haa) _ ha
  rw [dotProduct_comm, ← hf, h0]

/-- **The logical action of a logical CSS gate**, as an invertible linear map. -/
noncomputable def logMe (G : HGPCSSGate H) : LogX H ≃ₗ[F2] LogX H :=
  LinearEquiv.ofInjectiveEndo (logAct G) (logAct_injective G)

/-- **Every logical CSS gate acts on the read-out by its logical action** on points of zero
syndrome: this is the hypothesis `hM` of `CSSProtocol.PhysBound` for `logRead` and `logMe`. -/
theorem logRead_frame (G : HGPCSSGate H) (v : Symp (Qb κ ι) F2)
    (hv : hgpSympCheck H *ᵥ v = 0) : logRead H (G.frame v) = logMe G (logRead H v) := by
  have hx : Symp.x v ∈ (hgpEngineCode H).C_Z.dual :=
    (hgpHX_mulVec_eq_zero_iff_mem_dual H _).1 (hgpHX_mulVec_x_of_hgpSympCheck hv)
  have hfx : Symp.x (G.frame v) = G.Lx (Symp.x v) := by
    simp [HGPCSSGate.frame, cssFrame_apply]
  have hx' : Symp.x (G.frame v) ∈ (hgpEngineCode H).C_Z.dual := by
    rw [hfx]
    exact G.isFramePair.x_log _ hx
  rw [logRead_of_mem hx', logRead_of_mem hx, logMe, LinearEquiv.coe_ofInjectiveEndo, logAct_mk]
  congr 1

/-! ### Product initial pairs -/

section Pair

variable {Q : Type} [Fintype Q]

/-- **The CSS code of two independent blocks**: the `X` words whose first block lies in `V₁` and
whose second block lies in `V₂`. Its CSS state is the product of the CSS states of `V₁` and
`V₂`. -/
def pairCode (V₁ V₂ : LinearCode F2 Q) : LinearCode F2 (Q ⊕ Q) :=
  V₁.comap fstBlock ⊓ V₂.comap sndBlock

/-- The dot product of two words on two blocks, block by block. -/
theorem dotProduct_eq_fst_add_snd (x z : Q ⊕ Q → F2) :
    x ⬝ᵥ z = fstBlock x ⬝ᵥ fstBlock z + sndBlock x ⬝ᵥ sndBlock z := by
  simp only [dotProduct, Fintype.sum_sum_type]
  rfl

/-- The dual of the code of two independent blocks is the code of the two duals. -/
theorem mem_dual_pairCode {V₁ V₂ : LinearCode F2 Q} {z : Q ⊕ Q → F2} :
    z ∈ (pairCode V₁ V₂).dual ↔ fstBlock z ∈ V₁.dual ∧ sndBlock z ∈ V₂.dual := by
  constructor
  · intro hz
    refine ⟨LinearCode.mem_dual.2 fun a ha => ?_, LinearCode.mem_dual.2 fun a ha => ?_⟩
    · have h := LinearCode.mem_dual.1 hz (Sum.elim a 0)
        ⟨show fstBlock (Sum.elim a 0) ∈ V₁ from ha, show sndBlock (Sum.elim a 0) ∈ V₂ from
          V₂.zero_mem⟩
      rwa [dotProduct_eq_fst_add_snd, show sndBlock (Sum.elim a (0 : Q → F2)) = 0 from rfl,
        zero_dotProduct, add_zero] at h
    · have h := LinearCode.mem_dual.1 hz (Sum.elim 0 a)
        ⟨show fstBlock (Sum.elim 0 a) ∈ V₁ from V₁.zero_mem,
          show sndBlock (Sum.elim 0 a) ∈ V₂ from ha⟩
      rwa [dotProduct_eq_fst_add_snd, show fstBlock (Sum.elim (0 : Q → F2) a) = 0 from rfl,
        zero_dotProduct, zero_add] at h
  · rintro ⟨h1, h2⟩
    refine LinearCode.mem_dual.2 fun x hx => ?_
    rw [dotProduct_eq_fst_add_snd, LinearCode.mem_dual.1 h1 _ hx.1,
      LinearCode.mem_dual.1 h2 _ hx.2, add_zero]

/-- A point of the CSS state of two independent blocks is a pair of points of the two CSS
states. -/
theorem mem_cssPhase_pairCode {V₁ V₂ : LinearCode F2 Q} {p : Symp (Q ⊕ Q) F2} :
    p ∈ BlockCSS.cssPhase (pairCode V₁ V₂) ↔
      halfL p ∈ BlockCSS.cssPhase V₁ ∧ halfR p ∈ BlockCSS.cssPhase V₂ := by
  simp only [BlockCSS.mem_cssPhase, mem_dual_pairCode]
  exact ⟨fun ⟨⟨a, b⟩, c, d⟩ => ⟨⟨a, c⟩, b, d⟩, fun ⟨⟨a, c⟩, b, d⟩ => ⟨⟨a, b⟩, c, d⟩⟩

/-- The point of two blocks with the first block of `a` and the second block of `b`. -/
def pairGlue (a b : Symp (Q ⊕ Q) F2) : Symp (Q ⊕ Q) F2 :=
  Symp.mk (Sum.elim (fstBlock (Symp.x a)) (sndBlock (Symp.x b)))
    (Sum.elim (fstBlock (Symp.z a)) (sndBlock (Symp.z b)))

omit [Fintype Q] in
/-- The first block of `pairGlue a b` is that of `a`. -/
theorem halfL_pairGlue (a b : Symp (Q ⊕ Q) F2) : halfL (pairGlue a b) = halfL a := by
  funext q
  rcases q with q | q <;> rfl

omit [Fintype Q] in
/-- The second block of `pairGlue a b` is that of `b`. -/
theorem halfR_pairGlue (a b : Symp (Q ⊕ Q) F2) : halfR (pairGlue a b) = halfR b := by
  funext q
  rcases q with q | q <;> rfl

omit [Fintype Q] in
/-- The first block of `pairSymp p` is `halfL p`. -/
theorem fstBlock_pairSymp_eq_halfL (p : Symp (Q ⊕ Q) F2) : fstBlock (pairSymp p) = halfL p := by
  funext q
  rcases q with q | q <;> rfl

omit [Fintype Q] in
/-- The second block of `pairSymp p` is `halfR p`. -/
theorem sndBlock_pairSymp_eq_halfR (p : Symp (Q ⊕ Q) F2) : sndBlock (pairSymp p) = halfR p := by
  funext q
  rcases q with q | q <;> rfl

end Pair

/-! ### The initial errors of distinct initial blocks -/

section InitBlock

variable {B Ni : ℕ} {i₁ i₂ : Fin Ni → Fin B} {V : Type*} [AddCommMonoid V]

/-- For distinct initial blocks, the first block `i₁ j₀` of a pair holds `f₁ j₀`. -/
theorem initBlock_eq_left (hinj : Function.Injective (Sum.elim i₁ i₂)) (f₁ f₂ : Fin Ni → V)
    {j₀ : Fin Ni} {i : Fin B} (h : i₁ j₀ = i) : initBlock i₁ i₂ f₁ f₂ i = f₁ j₀ := by
  rw [initBlock, Finset.sum_eq_single j₀]
  · rw [ite_eq_left h, ite_eq_right fun h' => Sum.inl_ne_inr (hinj (a₁ := .inl j₀) (a₂ := .inr j₀)
      (h.trans h'.symm)), add_zero]
  · intro j _ hj
    rw [ite_eq_right fun h' => hj (Sum.inl_injective (hinj (a₁ := .inl j) (a₂ := .inl j₀)
      (h'.trans h.symm))), ite_eq_right fun h' => Sum.inr_ne_inl
      (hinj (a₁ := .inr j) (a₂ := .inl j₀) (h'.trans h.symm)), add_zero]
  · exact fun h' => absurd (Finset.mem_univ _) h'

/-- For distinct initial blocks, the second block `i₂ j₀` of a pair holds `f₂ j₀`. -/
theorem initBlock_eq_right (hinj : Function.Injective (Sum.elim i₁ i₂)) (f₁ f₂ : Fin Ni → V)
    {j₀ : Fin Ni} {i : Fin B} (h : i₂ j₀ = i) : initBlock i₁ i₂ f₁ f₂ i = f₂ j₀ := by
  rw [initBlock, Finset.sum_eq_single j₀]
  · rw [ite_eq_left h, ite_eq_right fun h' => Sum.inl_ne_inr (hinj (a₁ := .inl j₀) (a₂ := .inr j₀)
      (h'.trans h.symm)), zero_add]
  · intro j _ hj
    rw [ite_eq_right fun h' => Sum.inl_ne_inr (hinj (a₁ := .inl j) (a₂ := .inr j₀)
      (h'.trans h.symm)), ite_eq_right fun h' => hj (Sum.inr_injective (hinj (a₁ := .inr j)
      (a₂ := .inr j₀) (h'.trans h.symm))), add_zero]
  · exact fun h' => absurd (Finset.mem_univ _) h'

/-- A block of no initial pair holds `0`. -/
theorem initBlock_eq_zero (f₁ f₂ : Fin Ni → V) {i : Fin B}
    (h : ∀ j, i₁ j ≠ i ∧ i₂ j ≠ i) : initBlock i₁ i₂ f₁ f₂ i = 0 :=
  Finset.sum_eq_zero fun j _ => by rw [ite_eq_right (h j).1, ite_eq_right (h j).2, add_zero]

end InitBlock

/-! ### The logical subspaces and the residual subspaces of the initial pairs -/

namespace CSSProtocol

variable {B Nt Ni : ℕ} (Pr : CSSProtocol H B Nt Ni) {O : Type} [AddCommGroup O] [Module F2 O]

/-- **The read-out of block `i` of the initial points**: `rd` of the initial error of block `i`
(`initBlock`) for points `p j` of the initial pairs. -/
def initRead (rd : Symp (Qb κ ι) F2 →ₗ[F2] O) (i : Fin B) :
    (Fin Ni → Symp (Qb κ ι ⊕ Qb κ ι) F2) →ₗ[F2] O :=
  rd ∘ₗ ∑ j, ((if Pr.init₁ j = i then halfL else 0) + (if Pr.init₂ j = i then halfR else 0)) ∘ₗ
    LinearMap.proj j

/-- `initRead` is `rd` of `initBlock`. -/
theorem initRead_apply (rd : Symp (Qb κ ι) F2 →ₗ[F2] O) (i : Fin B)
    (p : Fin Ni → Symp (Qb κ ι ⊕ Qb κ ι) F2) :
    Pr.initRead rd i p =
      rd (initBlock Pr.init₁ Pr.init₂ (fun j => halfL (p j)) (fun j => halfR (p j)) i) := by
  rw [initRead, LinearMap.comp_apply, LinearMap.sum_apply, initBlock]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.proj_apply]
  split_ifs <;> simp

/-- **The points of the initial pairs**: one point of the CSS state of every initial pair. -/
def initPhase : Submodule F2 (Fin Ni → Symp (Qb κ ι ⊕ Qb κ ι) F2) :=
  Submodule.pi Set.univ fun j => BlockCSS.cssPhase (Pr.initCode j)

/-- **The logical subspace of block `i`**: the read-outs of block `i` of the points of the initial
pairs. -/
def initLog (rd : Symp (Qb κ ι) F2 →ₗ[F2] O) (i : Fin B) : Submodule F2 O :=
  Pr.initPhase.map (Pr.initRead rd i)

/-- **The read-outs of the initial points form the product of the logical subspaces** when the
initial blocks are distinct and every initial pair is a pair of independent blocks
(`pairCode`): this is the hypothesis `hW` of `CSSProtocol.PhysBound` for `Wlog = initLog rd`. -/
theorem mem_pi_initLog_iff (rd : Symp (Qb κ ι) F2 →ₗ[F2] O)
    (hinj : Function.Injective (Sum.elim Pr.init₁ Pr.init₂))
    (hprod : ∀ j, ∃ V₁ V₂, Pr.initCode j = pairCode V₁ V₂) (y : Fin B → O) :
    y ∈ Submodule.pi Set.univ (Pr.initLog rd) ↔
      ∃ p : Fin Ni → Symp (Qb κ ι ⊕ Qb κ ι) F2,
        (∀ j, p j ∈ BlockCSS.cssPhase (Pr.initCode j)) ∧
          y = fun i => rd (initBlock Pr.init₁ Pr.init₂ (fun j => halfL (p j))
            (fun j => halfR (p j)) i) := by
  constructor
  · intro hy
    have h : ∀ i, ∃ P ∈ Pr.initPhase, Pr.initRead rd i P = y i := fun i =>
      Submodule.mem_map.1 (Submodule.mem_pi.1 hy i (Set.mem_univ i))
    choose P hP hPy using h
    have hPj : ∀ i j, P i j ∈ BlockCSS.cssPhase (Pr.initCode j) := fun i j =>
      Submodule.mem_pi.1 (hP i) j (Set.mem_univ j)
    refine ⟨fun j => pairGlue (P (Pr.init₁ j) j) (P (Pr.init₂ j) j), fun j => ?_, ?_⟩
    · obtain ⟨V₁, V₂, hV⟩ := hprod j
      have h1 := hPj (Pr.init₁ j) j
      have h2 := hPj (Pr.init₂ j) j
      rw [hV, mem_cssPhase_pairCode] at h1 h2 ⊢
      rw [halfL_pairGlue, halfR_pairGlue]
      exact ⟨h1.1, h2.2⟩
    · funext i
      rw [← hPy i, initRead_apply]
      by_cases h1 : ∃ j, Pr.init₁ j = i
      · obtain ⟨j₀, rfl⟩ := h1
        rw [initBlock_eq_left hinj _ _ rfl, initBlock_eq_left hinj _ _ rfl, halfL_pairGlue]
      · by_cases h2 : ∃ j, Pr.init₂ j = i
        · obtain ⟨j₀, rfl⟩ := h2
          rw [initBlock_eq_right hinj _ _ rfl, initBlock_eq_right hinj _ _ rfl, halfR_pairGlue]
        · have h : ∀ j, Pr.init₁ j ≠ i ∧ Pr.init₂ j ≠ i := fun j =>
            ⟨fun h => h1 ⟨j, h⟩, fun h => h2 ⟨j, h⟩⟩
          rw [initBlock_eq_zero _ _ h, initBlock_eq_zero _ _ h]
  · rintro ⟨p, hp, rfl⟩
    exact Submodule.mem_pi.2 fun i _ =>
      Submodule.mem_map.2 ⟨p, Submodule.mem_pi.2 fun j _ => hp j, Pr.initRead_apply rd i p⟩

/-- **The residual subspace of initial pair `j`**: the points of its CSS state, read as pairs of
Pauli errors. -/
def initSp (j : Fin Ni) : Submodule F2 ((Qb κ ι ⊕ Qb κ ι) ⊕ (Qb κ ι ⊕ Qb κ ι) → F2) :=
  (BlockCSS.cssPhase (Pr.initCode j)).map pairSymp.toLinearMap

/-- **The `Z`-type input errors of the preparation of an initial pair lie in `initSp`**
(`cssState_mem`): this is the hypothesis `h00` of `CSSProtocol.PhysBound`. -/
theorem outFrame_mem_initSp (j : Fin Ni) (v : Symp (cssState (Pr.initCode j)).circ.Q F2)
    (hv : Symp.x v = 0) :
    pairSymp (Symp.comap (cssState (Pr.initCode j)).out
      ((cssState (Pr.initCode j)).circ.frag.outFrame v 0)) ∈ Pr.initSp j :=
  Submodule.mem_map.2 ⟨_, cssState_mem _ v hv, rfl⟩

/-- The halves of a point of an initial pair without syndrome have no syndrome. -/
theorem hgpSympCheck_half (hsyn : Pr.InitSynFree) {j : Fin Ni} {p : Symp (Qb κ ι ⊕ Qb κ ι) F2}
    (hp : p ∈ BlockCSS.cssPhase (Pr.initCode j)) :
    hgpSympCheck H *ᵥ halfL p = 0 ∧ hgpSympCheck H *ᵥ halfR p = 0 := by
  obtain ⟨h1, h2⟩ := (hsyn j).1 _ (BlockCSS.mem_cssPhase.1 hp).1
  obtain ⟨h3, h4⟩ := (hsyn j).2 _ (BlockCSS.mem_cssPhase.1 hp).2
  rw [sumCheck_mulVec, sumCheck_mulVec]
  exact ⟨(congrArg₂ Sum.elim h1 h3).trans Sum.elim_zero_zero,
    (congrArg₂ Sum.elim h2 h4).trans Sum.elim_zero_zero⟩

/-- **The halves of the residual subspace of an initial pair have no syndrome and read out in the
logical subspaces** of the two initial blocks: this is the hypothesis `hSp0` of
`CSSProtocol.PhysBound` for `Wlog = initLog rd`, when the initial blocks are distinct and the
initial pairs have no syndrome. -/
theorem initSp_spec (rd : Symp (Qb κ ι) F2 →ₗ[F2] O)
    (hinj : Function.Injective (Sum.elim Pr.init₁ Pr.init₂)) (hsyn : Pr.InitSynFree) :
    ∀ j, ∀ v ∈ Pr.initSp j,
      hgpSympCheck H *ᵥ fstBlock v = 0 ∧ hgpSympCheck H *ᵥ sndBlock v = 0 ∧
        rd (fstBlock v) ∈ Pr.initLog rd (Pr.init₁ j) ∧
          rd (sndBlock v) ∈ Pr.initLog rd (Pr.init₂ j) := by
  intro j v hv
  obtain ⟨p, hp, rfl⟩ := Submodule.mem_map.1 hv
  rw [LinearEquiv.coe_coe, fstBlock_pairSymp_eq_halfL, sndBlock_pairSymp_eq_halfR]
  have hs : Pi.single j p ∈ Pr.initPhase := Submodule.mem_pi.2 fun j' _ => by
    by_cases h : j' = j
    · subst h
      rwa [Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne h]
      exact Submodule.zero_mem _
  obtain ⟨h1, h2⟩ := Pr.hgpSympCheck_half hsyn hp
  refine ⟨h1, h2, Submodule.mem_map.2 ⟨_, hs, ?_⟩, Submodule.mem_map.2 ⟨_, hs, ?_⟩⟩
  · rw [initRead_apply, initBlock_eq_left hinj _ _ rfl, Pi.single_eq_same]
  · rw [initRead_apply, initBlock_eq_right hinj _ _ rfl, Pi.single_eq_same]

end CSSProtocol

/-! ### Stopped decoders -/

open Relation SingleShot

/-- **A stopped small-set-flip decoder of the blocks**: from every syndrome, a run of the decoder
to a terminal state (`SingleShot.exists_terminal`). -/
noncomputable def ssfDecS (H : Matrix κ ι F2) (B : ℕ) (σ : Fin B × (κ × ι) → F2) :
    (Fin B × (κ × ι) → F2) × (Fin B × Qb κ ι → F2) :=
  Classical.choose (SingleShot.exists_terminal (bdiag (hgpHX H H)) (bgen (gen H)) 5 (σ, 0))

/-- `ssfDecS` is a terminal run of the decoder. -/
theorem ssfDecS_spec (B : ℕ) (σ : Fin B × (κ × ι) → F2) :
    ReflTransGen (Step (bdiag (hgpHX H H)) (bgen (gen H)) 5) (σ, 0) (ssfDecS H B σ) ∧
      Terminal (bdiag (hgpHX H H)) (bgen (gen H)) 5 (ssfDecS H B σ) :=
  Classical.choose_spec (SingleShot.exists_terminal _ _ 5 (σ, 0))

/-- **A stopped small-set-flip decoder of one block.** -/
noncomputable def ssfDecS₁ (H : Matrix κ ι F2) (σ : κ × ι → F2) :
    (κ × ι → F2) × (Qb κ ι → F2) :=
  Classical.choose (SingleShot.exists_terminal (hgpHX H H) (gen H) 5 (σ, 0))

/-- `ssfDecS₁` is a terminal run of the decoder. -/
theorem ssfDecS₁_spec (σ : κ × ι → F2) :
    ReflTransGen (Step (hgpHX H H) (gen H) 5) (σ, 0) (ssfDecS₁ H σ) ∧
      Terminal (hgpHX H H) (gen H) 5 (ssfDecS₁ H σ) :=
  Classical.choose_spec (SingleShot.exists_terminal _ _ 5 (σ, 0))

/-! ### Logical CSS states of one block -/

/-- **A logical CSS state of one block** of `hgp H H`: a CSS state whose `X` stabilizers `V`
contain the `X` stabilizers `C_X` of the code and lie in `C_Z^⊥`, as for a logical basis state of
the code (`V = C_X + span` of logical `X` operators). -/
def IsLogicalCSS (H : Matrix κ ι F2) (V : LinearCode F2 (Qb κ ι)) : Prop :=
  (hgpEngineCode H).C_X ≤ V ∧ V ≤ (hgpEngineCode H).C_Z.dual

namespace CSSProtocol

variable {B Nt Ni : ℕ} (Pr : CSSProtocol H B Nt Ni)

/-- **Initial pairs of two logical CSS states have no syndrome** on either block. -/
theorem initSynFree_of_pairCode (V₁ V₂ : Fin Ni → LinearCode F2 (Qb κ ι))
    (hV : ∀ j, Pr.initCode j = pairCode (V₁ j) (V₂ j)) (h₁ : ∀ j, IsLogicalCSS H (V₁ j))
    (h₂ : ∀ j, IsLogicalCSS H (V₂ j)) : Pr.InitSynFree := by
  intro j
  rw [hV j]
  refine ⟨fun y hy => ⟨(hgpHX_mulVec_eq_zero_iff_mem_dual H _).2 ((h₁ j).2 hy.1),
    (hgpHX_mulVec_eq_zero_iff_mem_dual H _).2 ((h₂ j).2 hy.2)⟩, fun z hz => ?_⟩
  obtain ⟨hz₁, hz₂⟩ := mem_dual_pairCode.1 hz
  exact ⟨(hgpHZ_mulVec_eq_zero_iff_mem_dual H _).2 (LinearCode.dual_anti (h₁ j).1 hz₁),
    (hgpHZ_mulVec_eq_zero_iff_mem_dual H _).2 (LinearCode.dual_anti (h₂ j).1 hz₂)⟩

open ComposableFT ConstantOverheadJointNoise CSSTower ExtractionSchedule SingleShotSpace
  SingleShotCirc ConstantOverheadCircuit in
-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **The bound in total variation of the physical circuit, with explicit data** (Gottesman
`arXiv:1310.2984v3`, Theorem 1 and §§5–7): for every physical circuit `Pr.physSpec hinj d`, every
set `fin` of read-out points at the end on blocks occupied at the end of the schedule
(`schedOcc`), every fault-set law `w` on the counted locations local stochastic of rate `p` and
every adversary's kernel `κP`, the law of the controller's final read-outs at `fin`, with the
stopped small-set-flip decoders `ssfDecS`, `ssfDecS₁` and the logical read-out `logRead` in the
`Z` basis, is within `ε` in total variation of the Born law, on `fin`, of the logical circuit with
the logical actions `logMe` of the gates on the logical CSS state of the product of the logical
subspaces `initLog logRead` of the initial blocks. Unlike `PhysBound`, no hypothesis on the data
of the circuit remains. -/
def ExplicitPhysBound (hinj : Function.Injective (Sum.elim Pr.init₁ Pr.init₂)) (p ε : ℝ) :
    Prop :=
  ∀ (d : Pr.PhysData) (fin : Finset (Fin (Pr.rounds + 1) × Fin B)),
    (∀ m ∈ fin, m.1 = Fin.last Pr.rounds ∧ schedOcc Pr.tele Pr.init₁ Pr.init₂ Nt m.2 = 1) →
  ∀ (w : Finset Pr.Loc → ℝ), IsLocalStochastic w (fun _ => p) →
  ∀ (κP : Finset Pr.Loc → (Pr.Cells → Fault) × TowerChoice Pr.jointTowers → ℝ),
    (∀ Ψ x, 0 ≤ κP Ψ x) → (∀ Ψ, ∑ x, κP Ψ x = 1) →
    tvDist
      ((Pr.physSpec hinj d).physLaw (fun k => cssState (Pr.code k)) (fun _ => Pr.level)
        ((Pr.physSpec hinj d).ctrl (ssfDecS H B) (ssfDecS₁ H) (fun k => (Pr.gate k).frame)
          (logRead H) fin)
        (fun Φ => w (Pr.protocolLocEquiv.finsetCongr Φ))
        (fun Φ => κP (Pr.protocolLocEquiv.finsetCongr Φ)))
      (pushforward (fun y : Fin B → LogX H => fun m : fin => y m.1.2)
        fun y => ‖LogicalCSS.permVec (Pr.chain.logicalCirc (fun j => logMe (Pr.gate j)) Nt)
          (LogicalCSS.cssVec (Submodule.pi Set.univ (Pr.initLog (logRead H)))) y‖ ^ 2) ≤ ε

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **Every premise of `PhysBound` holds for a well-formed schedule on pairs of logical CSS
states** (Gottesman `arXiv:1310.2984v3`, Theorem 1 and §§5–7): if there is a gate, the schedule
is well formed (`IsWellScheduled`: distinct initial blocks, every gate starting on an occupied
data block and two free ancilla blocks) and every initial pair is a pair of logical CSS states of
one block (`pairCode`, `IsLogicalCSS`), then `PhysBound` gives `ExplicitPhysBound`. The premises
are discharged by: `IsWellScheduled.init_ne` (initial blocks avoid the first ancilla pair),
`initSynFree_of_pairCode`, `dataLive_of_schedOcc`, `ssfDecS_spec`, `ssfDecS₁_spec`,
`logRead_stab`, `logRead_x`, `logRead_frame` (`hM` with `Me j = logMe (gate j)`),
`mem_pi_initLog_iff` (`hW` with `Wlog = initLog logRead`), `initSp_spec` and `outFrame_mem_initSp`
(`hSp0`, `h00` with `Sp0 = initSp`), `endLive_of_schedOcc` and `liveRun_of_schedOcc`. -/
theorem explicitPhysBound_of_physBound {p ε : ℝ} (hPB : Pr.PhysBound p ε) (hNt : 0 < Nt)
    (hs : IsWellScheduled Pr.tele Pr.init₁ Pr.init₂) (V₁ V₂ : Fin Ni → LinearCode F2 (Qb κ ι))
    (hV : ∀ j, Pr.initCode j = pairCode (V₁ j) (V₂ j)) (h₁ : ∀ j, IsLogicalCSS H (V₁ j))
    (h₂ : ∀ j, IsLogicalCSS H (V₂ j)) : Pr.ExplicitPhysBound hs.1 p ε := by
  intro d fin hfin w hw κP hκ0 hκ1
  have hd : (Pr.physSpec hs.1 d).DataLive :=
    (Pr.physSpec hs.1 d).dataLive_of_schedOcc fun k => (hs.2 k).1
  exact hPB hNt (hs.init_ne hNt) hs.1 (Pr.initSynFree_of_pairCode V₁ V₂ hV h₁ h₂) d hd
    (ssfDecS H B) (ssfDecS_spec B) (ssfDecS₁ H) ssfDecS₁_spec (LogX H) (logRead H) logRead_stab
    logRead_x (fun j => logMe (Pr.gate j)) (fun j v hv => logRead_frame _ v hv)
    (Pr.initLog (logRead H))
    (Pr.mem_pi_initLog_iff (logRead H) hs.1 fun j => ⟨V₁ j, V₂ j, hV j⟩) Pr.initSp
    (Pr.initSp_spec (logRead H) hs.1 (Pr.initSynFree_of_pairCode V₁ V₂ hV h₁ h₂))
    Pr.outFrame_mem_initSp fin
    (fun m hm => ⟨(hfin m hm).1, (Pr.physSpec hs.1 d).endLive_of_schedOcc rfl hNt (hfin m hm).2⟩)
    (fun m hm => Pr.chain.liveRun_of_schedOcc Pr.init₁ Pr.init₂ (fun k => (hs.2 k).1) Nt m.2
      (hfin m hm).2)
    w hw κP hκ0 hκ1

end CSSProtocol

end SingleShotCSS

/-! ### Non-vacuity: a schedule of the class, and the obstruction for initial Bell pairs -/

namespace SingleShotBlocks

/-- **A well-formed schedule exists on four blocks**: one initial pair on blocks `0`, `1` and one
gate teleporting block `0` through an ancilla pair on blocks `2`, `3`; block `3` is occupied at
the end. -/
theorem exists_isWellScheduled {B : ℕ} (hB : 4 ≤ B) :
    ∃ (tele : Fin 1 → TeleGate B) (i₁ i₂ : Fin 1 → Fin B),
      IsWellScheduled tele i₁ i₂ ∧ schedOcc tele i₁ i₂ 1 ⟨3, by omega⟩ = 1 := by
  let g : TeleGate B :=
    { data := ⟨0, by omega⟩, anc₁ := ⟨2, by omega⟩, anc₂ := ⟨3, by omega⟩
      data_ne_anc₁ := by simp [Fin.ext_iff]
      data_ne_anc₂ := by simp [Fin.ext_iff]
      anc₁_ne_anc₂ := by simp [Fin.ext_iff] }
  refine ⟨fun _ => g, fun _ => ⟨0, by omega⟩, fun _ => ⟨1, by omega⟩, ⟨?_, fun k => ?_⟩, ?_⟩
  · rintro (a | a) (b | b) h
    · exact congrArg Sum.inl (Subsingleton.elim a b)
    · simp [Fin.ext_iff] at h
    · simp [Fin.ext_iff] at h
    · exact congrArg Sum.inr (Subsingleton.elim a b)
  · obtain rfl : k = 0 := Subsingleton.elim _ _
    simp [schedOcc, g, Fin.ext_iff]
  · simp [schedOcc, g]

end SingleShotBlocks

namespace SingleShotCSS

open SingleShotBlocks SingleShotBlocks.Phys HGPSSF CircuitMemory FTQCLean FTQCLean.Tower

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
  {H : Matrix κ ι F2}

/-- The `X` stabilizers of `hgp H H` form a logical CSS state of one block (the logical `|0…0⟩`
state in the `Z` basis). -/
theorem isLogicalCSS_C_X : IsLogicalCSS H (hgpEngineCode H).C_X :=
  ⟨le_rfl, (hgpEngineCode H).orth⟩

/-- `C_Z^⊥` is a logical CSS state of one block (the logical `|+…+⟩` state). -/
theorem isLogicalCSS_C_Z_dual : IsLogicalCSS H (hgpEngineCode H).C_Z.dual :=
  ⟨(hgpEngineCode H).orth, le_rfl⟩

/-- In a module over `F2` every element is its own negative. -/
theorem add_self_F2 {O : Type} [AddCommGroup O] [Module F2 O] (b : O) : b + b = 0 := by
  rw [← two_smul F2 b, show (2 : F2) = 0 from rfl, zero_smul]

/-- The `X` words of the encoded Bell pair have the same logical class on the two blocks. -/
theorem fst_add_snd_mem_of_mem_identity_anc {x : Qb κ ι ⊕ Qb κ ι → F2}
    (hx : x ∈ (HGPCSSGate.identity H).anc) :
    fstBlock x + sndBlock x ∈ (hgpEngineCode H).C_X := by
  rw [← LinearCode.dual_dual (hgpEngineCode H).C_X]
  refine LinearCode.mem_dual.2 fun c hc => ?_
  have hg : Sum.elim c c ∈ graphStab (hgpHZ H H) (hgpEngineCode H).C_Z
      (HGPCSSGate.identity H).Lz :=
    ⟨(hgpHZ_mulVec_eq_zero_iff_mem_dual H c).2 hc,
      (show c + c ∈ (hgpEngineCode H).C_Z by rw [add_self_F2]; exact Submodule.zero_mem _)⟩
  have h := LinearCode.mem_dual.1 hx _ hg
  rw [dotProduct_eq_fst_add_snd] at h
  rwa [dotProduct_add]

/-- **On a point of the encoded Bell pair, a read-out vanishing on the stabilizers and seeing only
the `X` part takes the same value on the two blocks.** -/
theorem rd_halfL_eq_halfR_of_identity {O : Type} [AddCommGroup O] [Module F2 O]
    (rd : Symp (Qb κ ι) F2 →ₗ[F2] O) (hrd : ∀ s ∈ hgpSympStab H, rd s = 0)
    (hrdx : ∀ v, rd v = rd (Symp.mk (Symp.x v) 0)) {q : Symp (Qb κ ι ⊕ Qb κ ι) F2}
    (hq : q ∈ BlockCSS.cssPhase (HGPCSSGate.identity H).anc) : rd (halfL q) = rd (halfR q) := by
  have hx := fst_add_snd_mem_of_mem_identity_anc (BlockCSS.mem_cssPhase.1 hq).1
  have hs : Symp.mk (fstBlock (Symp.x q) + sndBlock (Symp.x q)) 0 ∈ hgpSympStab H :=
    (CSSCode.mem_sympStab (C := hgpEngineCode H)).2 ⟨hx, Submodule.zero_mem _⟩
  have h0 := hrd _ hs
  rw [show (0 : Qb κ ι → F2) = 0 + 0 from (add_zero 0).symm, ← Symp.mk_add, map_add] at h0
  rw [hrdx (halfL q), hrdx (halfR q)]
  calc rd (Symp.mk (Symp.x (halfL q)) 0)
      = rd (Symp.mk (Symp.x (halfL q)) 0) + (rd (Symp.mk (Symp.x (halfR q)) 0) +
          rd (Symp.mk (Symp.x (halfR q)) 0)) := by rw [add_self_F2, add_zero]
    _ = rd (Symp.mk (Symp.x (halfR q)) 0) := by
        rw [← add_assoc]
        exact (congrArg (· + rd (Symp.mk (Symp.x (halfR q)) 0)) h0).trans (zero_add _)

namespace CSSProtocol

variable {B Nt Ni : ℕ} (Pr : CSSProtocol H B Nt Ni)

/-- **Obstruction: an initial encoded Bell pair forces the read-out to be blind to every logical
operator.** If initial pair `j₀` is the encoded Bell pair (the ancilla pair of the identity, as
in `initSynFree_of_eq_anc`), the initial blocks are distinct, and `rd` vanishes on the
stabilizers and sees only the `X` part (`hrd`, `hrdx` of `PhysBound`), then any family `Wlog`
satisfying the product hypothesis `hW` of `PhysBound` forces `rd (X^l) = 0` for every `X`-type
operator `l` commuting with the `Z` stabilizers. The read-outs of two blocks of a Bell pair are
equal, so their set is the diagonal, which is a product only when it is zero. -/
theorem rd_eq_zero_of_hW_identity {O : Type} [AddCommGroup O] [Module F2 O]
    (rd : Symp (Qb κ ι) F2 →ₗ[F2] O) (hrd : ∀ s ∈ hgpSympStab H, rd s = 0)
    (hrdx : ∀ v, rd v = rd (Symp.mk (Symp.x v) 0))
    (hinj : Function.Injective (Sum.elim Pr.init₁ Pr.init₂)) (j₀ : Fin Ni)
    (hj : Pr.initCode j₀ = (HGPCSSGate.identity H).anc) (Wlog : Fin B → Submodule F2 O)
    (hW : ∀ y : Fin B → O, y ∈ Submodule.pi Set.univ Wlog ↔
      ∃ p : Fin Ni → Symp (Qb κ ι ⊕ Qb κ ι) F2,
        (∀ j, p j ∈ BlockCSS.cssPhase (Pr.initCode j)) ∧
          y = fun i => rd (initBlock Pr.init₁ Pr.init₂ (fun j => halfL (p j))
            (fun j => halfR (p j)) i))
    {l : Qb κ ι → F2} (hl : l ∈ (hgpEngineCode H).C_Z.dual) : rd (Symp.mk l 0) = 0 := by
  set q₀ : Symp (Qb κ ι ⊕ Qb κ ι) F2 := Symp.mk (Sum.elim l l) 0 with hq₀
  have hq₀m : q₀ ∈ BlockCSS.cssPhase (Pr.initCode j₀) := by
    rw [hj]
    refine BlockCSS.mem_cssPhase.2 ⟨LinearCode.mem_dual.2 fun a ha => ?_, Submodule.zero_mem _⟩
    have h := LinearCode.mem_dual.1 hl _ ha.2
    rw [dotProduct_eq_fst_add_snd]
    rw [add_dotProduct] at h
    rw [add_comm]
    exact h
  set p₀ : Fin Ni → Symp (Qb κ ι ⊕ Qb κ ι) F2 := Pi.single j₀ q₀ with hp₀d
  have hp₀ : ∀ j, p₀ j ∈ BlockCSS.cssPhase (Pr.initCode j) := fun j => by
    by_cases h : j = j₀
    · subst h
      rwa [hp₀d, Pi.single_eq_same]
    · rw [hp₀d, Pi.single_eq_of_ne h]
      exact Submodule.zero_mem _
  have hy₀ := (hW _).2 ⟨_, hp₀, rfl⟩
  have hne : Pr.init₂ j₀ ≠ Pr.init₁ j₀ := fun h =>
    Sum.inr_ne_inl (hinj (a₁ := .inr j₀) (a₂ := .inl j₀) h)
  have hy₁ : Function.update (0 : Fin B → O) (Pr.init₁ j₀)
      (rd (Symp.mk l 0)) ∈ Submodule.pi Set.univ Wlog := by
    refine Submodule.mem_pi.2 fun i _ => ?_
    by_cases h : i = Pr.init₁ j₀
    · subst h
      have := Submodule.mem_pi.1 hy₀ (Pr.init₁ j₀) (Set.mem_univ _)
      have hh : halfL q₀ = Symp.mk l 0 := by
        funext q
        rcases q with q | q <;> rfl
      rw [initBlock_eq_left hinj _ _ rfl, hp₀d, Pi.single_eq_same, hh] at this
      rw [Function.update_self]
      exact this
    · rw [Function.update_of_ne h]
      exact Submodule.zero_mem _
  obtain ⟨p, hp, hpy⟩ := (hW _).1 hy₁
  have e1 := congrFun hpy (Pr.init₁ j₀)
  have e2 := congrFun hpy (Pr.init₂ j₀)
  rw [Function.update_self, initBlock_eq_left hinj _ _ rfl] at e1
  rw [Function.update_of_ne hne, initBlock_eq_right hinj _ _ rfl] at e2
  have hpj := hp j₀
  rw [hj] at hpj
  rw [e1, rd_halfL_eq_halfR_of_identity rd hrd hrdx hpj, ← e2]
  rfl

/-- **With an initial encoded Bell pair, no family `Wlog` satisfies, with the logical read-out,
the hypothesis `hW` of `PhysBound`**, as soon as `hgp H H` has a logical `X` operator `l`
(`l ∈ C_Z^⊥`, `l ∉ C_X`). So `PhysBound`, instantiated with `logRead`, is vacuous for protocols
whose initial pairs include an encoded Bell pair (`initSynFree_of_eq_anc`); only the read-outs
blind to every logical operator escape `rd_eq_zero_of_hW_identity`. -/
theorem not_hW_logRead_of_identity (hinj : Function.Injective (Sum.elim Pr.init₁ Pr.init₂))
    (j₀ : Fin Ni) (hj : Pr.initCode j₀ = (HGPCSSGate.identity H).anc) {l : Qb κ ι → F2}
    (hl : l ∈ (hgpEngineCode H).C_Z.dual) (hl' : l ∉ (hgpEngineCode H).C_X) :
    ¬ ∃ Wlog : Fin B → Submodule F2 (LogX H), ∀ y : Fin B → LogX H,
      y ∈ Submodule.pi Set.univ Wlog ↔
        ∃ p : Fin Ni → Symp (Qb κ ι ⊕ Qb κ ι) F2,
          (∀ j, p j ∈ BlockCSS.cssPhase (Pr.initCode j)) ∧
            y = fun i => logRead H (initBlock Pr.init₁ Pr.init₂ (fun j => halfL (p j))
              (fun j => halfR (p j)) i) := by
  rintro ⟨Wlog, hW⟩
  have h := Pr.rd_eq_zero_of_hW_identity (logRead H) logRead_stab logRead_x hinj j₀ hj Wlog hW hl
  rw [logRead_of_mem (v := Symp.mk l 0) hl, Submodule.Quotient.mk_eq_zero] at h
  exact hl' h

end CSSProtocol

end SingleShotCSS

namespace SingleShotCSSFamily

open SingleShotCSS SingleShotBlocks HGPSSF FTQCLean FTQCLean.Tower

variable {κ ι : ℕ → Type} [∀ m, Fintype (κ m)] [∀ m, Fintype (ι m)]
  [∀ m, DecidableEq (κ m)] [∀ m, DecidableEq (ι m)] {D : ℕ} {R : ℝ}

-- The location spaces are nested sums of products.
set_option synthInstance.maxSize 4096 in
/-- **The constant-overhead protocol with the law of its physical circuit, every premise
discharged** (Gottesman `arXiv:1310.2984v3`, Theorem 1 and §§5–7). With the stagger period `s`,
the threshold `pT` and the constants of `constant_overhead_protocol_phys`: for every number
`W ≥ W₀` of logical qubits there are a code `hgp H_m H_m` and `B` blocks with `W ≤ B k_m` and
`B N ≤ η / R · W` such that for every well-formed schedule (`IsWellScheduled`) of `Nt ≥ 1`
logical CSS gates `G` on blocks `tele` and `Ni` initial pairs on blocks `(i₁ j, i₂ j)` with
`Nt + Ni ≤ W ^ βt`, whose initial pairs are pairs of logical CSS states `V₁ j`, `V₂ j` of one
block, the protocol has data for its physical circuit, satisfies `PhysGuarantee`, and at every
rate `p ≤ pT` satisfies `ExplicitPhysBound`: the law of the controller's read-outs of the physical
circuit, on any set of read-out points at the end on occupied blocks, is within `ε` in total
variation of the Born law of the logical circuit, for every local stochastic law of rate `p` on
the counted locations and every adversary's kernel. -/
theorem constant_overhead_protocol_phys_explicit (F : SingleShotCSSFamily κ ι D R) {η : ℝ}
    (hη : 1 < η) (βt : ℕ) :
    ∃ (s : ℕ) (hs : 0 < s) (pT : ℝ), 0 < pT ∧ ∀ ε : ℝ, 0 < ε →
      ∃ (C : ℕ) (C' : ℝ) (W₀ : ℕ), ∀ W ≥ W₀, ∃ m B : ℕ,
        W ≤ B * (CSSCode.hgp (F.H m) (F.H m)).toStabCode.numLogical ∧
        ((B * Fintype.card (Qb (κ m) (ι m)) : ℕ) : ℝ) ≤ η / R * W ∧
        ∀ Nt Ni : ℕ, Nt + Ni ≤ W ^ βt → 0 < Nt →
        ∀ (tele : Fin Nt → TeleGate B) (G : Fin Nt → HGPCSSGate (F.H m)) (i₁ i₂ : Fin Ni → Fin B)
          (V₁ V₂ : Fin Ni → LinearCode F2 (Qb (κ m) (ι m)))
          (hsched : IsWellScheduled tele i₁ i₂),
          (∀ j, IsLogicalCSS (F.H m) (V₁ j)) → (∀ j, IsLogicalCSS (F.H m) (V₂ j)) →
          Nonempty (F.protocol s hs (2 * (D + D + D - 1) + 2) βt W m B Nt Ni tele G i₁ i₂
            fun j => pairCode (V₁ j) (V₂ j)).PhysData ∧
          (F.protocol s hs (2 * (D + D + D - 1) + 2) βt W m B Nt Ni tele G i₁ i₂
            fun j => pairCode (V₁ j) (V₂ j)).PhysGuarantee
            (η / R * W) (C * (Nat.log 2 W + 1) ^ 13) (C' * W * ((Nat.log 2 W + 1 : ℕ) : ℝ) ^ 13)
            (2 * D) (2 * (D + D + D - 1) + 2) pT ε ∧
          ∀ p, p ≤ pT → (F.protocol s hs (2 * (D + D + D - 1) + 2) βt W m B Nt Ni tele G i₁ i₂
            fun j => pairCode (V₁ j) (V₂ j)).ExplicitPhysBound hsched.1 p ε := by
  obtain ⟨s, hs, pT, hpT, h⟩ := F.constant_overhead_protocol_phys hη βt
  refine ⟨s, hs, pT, hpT, fun ε hε => ?_⟩
  obtain ⟨C, C', W₀, h2⟩ := h ε hε
  refine ⟨C, C', W₀, fun W hW => ?_⟩
  obtain ⟨m, B, h3, h4, h5⟩ := h2 W hW
  refine ⟨m, B, h3, h4, fun Nt Ni hNi hNt tele G i₁ i₂ V₁ V₂ hsched h₁ h₂ => ?_⟩
  obtain ⟨hd, g⟩ := h5 Nt Ni hNi tele G i₁ i₂ fun j => pairCode (V₁ j) (V₂ j)
  exact ⟨hd, g, fun p hp => CSSProtocol.explicitPhysBound_of_physBound _ (g.physBound p hp) hNt
    hsched V₁ V₂ (fun _ => rfl) h₁ h₂⟩

end SingleShotCSSFamily
