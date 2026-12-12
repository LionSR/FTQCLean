/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.PhysIdealBell

/-!
# The physical circuit of the single-shot engine without faults: the noiseless run

The ideal points `SingleShotBlocks.Phys.Spec.idealPt` of the physical circuit follow the gate
steps round by round. Gottesman (`arXiv:1310.2984v3`, Sections 5–6) describes the same evolution
gate by gate: the noiseless run `SingleShotBlocks.TeleChain.idealRun` of the chain, started from
the points of the initial pairs and fed with the second halves of the ancilla pairs. This file
identifies the two and expresses the read-outs of a run without faults through the noiseless run.

## Main definitions

* `Spec.tapeAncL ω k`, `Spec.tapeAncR ω k`: the two halves of the point of the ancilla pair of
  gate `k` prepared from the tape `ω`.
* `Spec.tapeInit ω`: the points of the initial pairs prepared from the tape, placed on their
  blocks (`SingleShotBlocks.initBlock`).
* `Spec.physBellRec ω k`, `Spec.physFinalRec ω i`: the Bell record of gate `k` and the final
  record of block `i` of the run without faults on the tape `ω`.

## Main statements

* `Spec.idealPt_eq_idealRun_checkpoint`: at the start `period k` of gate `k`, every live block
  other than the ancilla blocks of gate `k` holds its point in the noiseless run after `k` steps.
* `Spec.idealPt_last_eq_idealRun`: a block live in the last round holds its point in the
  noiseless run after all `Nt` steps.
* `Spec.physBellRec_add_idealRec_mem`: **the Bell records of gate `k`** of a run without faults
  are the noiseless Bell record `idealRec` up to an element of the stabilizer group `Spec.stab`.
* `Spec.physFinalRec_add_idealRun_mem`: **the final records** of a block live at the end are the
  `X` part of its noiseless point after `Nt` steps, up to a stabilizer.

The hypotheses are `Spec.InjDisj`, `Spec.LinkLive` (the two blocks of every link are live in its
round), `HX HZᵀ = 0` for the `Z` picture, and, for the Bell records of gate `k`, that its
transversal `CNOT` acts (`Spec.CnotAt`). This file adds no restriction beyond
the scope restriction of `FTQCLean.FT.Tower.PhysCircuit`.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
Quantum Inf. Comput. 14, 1338–1372 (2014), `arXiv:1310.2984v3`, Sections 5–6.
-/

open Finset CSSTower CSSTower.BlockProg CSSTower.ExtProg ExtractionSchedule
  SingleShotSpace SingleShotCirc
open scoped Matrix

namespace SingleShotBlocks.Phys

namespace Spec

variable {B T Nt Ni : ℕ} {Q CX CZ : Type} [Fintype Q] [DecidableEq Q]
  (E : Spec B T Nt Ni Q CX CZ)

/-! ### The tape quantities -/

/-- The first half of the point of the ancilla pair of gate `k`, prepared from the tape. -/
noncomputable def tapeAncL (ω : E.Lab → Bool) (k : Fin Nt) : Symp Q F2 :=
  halfL (E.pairPt ω (Fin.castAdd Ni k))

/-- The second half of the point of the ancilla pair of gate `k`, prepared from the tape. -/
noncomputable def tapeAncR (ω : E.Lab → Bool) (k : Fin Nt) : Symp Q F2 :=
  halfR (E.pairPt ω (Fin.castAdd Ni k))

/-- The points of the initial pairs, prepared from the tape and placed on their blocks. -/
noncomputable def tapeInit (ω : E.Lab → Bool) : Fin B → Symp Q F2 :=
  initBlock E.init₁ E.init₂ (fun j => halfL (E.pairPt ω (Fin.natAdd Nt j)))
    (fun j => halfR (E.pairPt ω (Fin.natAdd Nt j)))

theorem pairRound_castAdd (k : Fin Nt) :
    E.pairRound (Fin.castAdd Ni k) = E.chain.period * k := by
  simp [pairRound]

theorem pairRound_natAdd (j : Fin Ni) : E.pairRound (Fin.natAdd Nt j) = 0 := by
  simp [pairRound]

theorem pairFst_castAdd (k : Fin Nt) :
    E.pairFst (Fin.castAdd Ni k) = (E.chain.gate k).anc₁ := by
  simp [pairFst]

theorem pairSnd_castAdd (k : Fin Nt) :
    E.pairSnd (Fin.castAdd Ni k) = (E.chain.gate k).anc₂ := by
  simp [pairSnd]

theorem pairFst_natAdd (j : Fin Ni) : E.pairFst (Fin.natAdd Nt j) = E.init₁ j := by
  simp [pairFst]

theorem pairSnd_natAdd (j : Fin Ni) : E.pairSnd (Fin.natAdd Nt j) = E.init₂ j := by
  simp [pairSnd]

/-! ### Births and transversal `CNOT`s between two gates -/

/-- A block is born in round `0` with an initial pair, or in round `period m` as an ancilla block
of gate `m`. -/
theorem bornAt_cases {s : ℕ} {i : Fin B} (h : E.BornAt s i) :
    (s = 0 ∧ ∃ j, E.init₁ j = i ∨ E.init₂ j = i) ∨
      ∃ m : Fin Nt, s = E.chain.period * m ∧
        ((E.chain.gate m).anc₁ = i ∨ (E.chain.gate m).anc₂ = i) := by
  obtain ⟨c, rfl, hi⟩ := h
  induction c using Fin.addCases with
  | left k =>
    rw [pairFst_castAdd, pairSnd_castAdd] at hi
    exact Or.inr ⟨k, E.pairRound_castAdd k, hi⟩
  | right j =>
    rw [pairFst_natAdd, pairSnd_natAdd] at hi
    exact Or.inl ⟨E.pairRound_natAdd j, j, hi⟩

theorem not_between_period_mul {k m : ℕ} (h1 : E.chain.period * k < E.chain.period * m)
    (h2 : E.chain.period * m < E.chain.period * (k + 1)) : False := by
  have := Nat.lt_of_mul_lt_mul_left h1
  have := Nat.lt_of_mul_lt_mul_left h2
  omega

/-- No block is born strictly between the starts of two consecutive gates. -/
theorem not_bornAt_between {k s : ℕ} (h1 : E.chain.period * k < s)
    (h2 : s < E.chain.period * (k + 1)) (i : Fin B) : ¬ E.BornAt s i := by
  intro hb
  obtain ⟨m, rfl⟩ := E.exists_of_bornAt hb
  exact E.not_between_period_mul h1 h2

/-- No transversal `CNOT` acts after the second round of gate `k` and up to the start of gate
`k + 1`. -/
theorem not_cnotAt_between {k s : ℕ} (h1 : E.chain.period * k + 1 < s)
    (h2 : s ≤ E.chain.period * (k + 1)) (k' : Fin Nt) : ¬ E.CnotAt s k' := by
  intro hc
  rw [← hc.1] at h1 h2
  exact E.not_between_period_mul (k := k) (m := k') (by omega) (by omega)

/-- No link acts in a round `period k + r` with `r ≠ 3`, `r < period`. -/
theorem not_linkAt_of_ne_three {k r : ℕ} (hr : r < E.chain.period) (h3 : r ≠ 3) (k' : Fin Nt)
    (e : Fin B × Fin B) : ¬ E.LinkAt (E.chain.period * k + r) k' e := fun hl =>
  h3 (E.eq_of_period_mul_add hr (by have := E.chain.four_le_period; omega) hl.1.symm).1

/-- No link acts after the fourth round of gate `k` and up to the start of gate `k + 1`. -/
theorem not_linkAt_between {k s : ℕ} (h1 : E.chain.period * k + 3 < s)
    (h2 : s ≤ E.chain.period * (k + 1)) (k' : Fin Nt) (e : Fin B × Fin B) :
    ¬ E.LinkAt s k' e := by
  intro hc
  rw [← hc.1] at h1 h2
  exact E.not_between_period_mul (k := k) (m := k') (by omega) (by omega)

/-- A block involved in no transversal `CNOT` of round `t` receives nothing from them. -/
theorem cnotAdd_eq_zero {t : ℕ} (p : Fin B → Symp Q F2) {i : Fin B}
    (h : ∀ k, E.CnotAt t k → (E.chain.gate k).anc₁ ≠ i ∧ (E.chain.gate k).data ≠ i)
    (h' : ∀ k e, E.LinkAt t k e → e.1 ≠ i ∧ e.2 ≠ i) :
    E.cnotAdd t p i = 0 := by
  refine (congrArg₂ (· + ·) (sum_eq_zero fun k _ => ?_)
    (sum_eq_zero fun k _ => sum_eq_zero fun e _ => ?_)).trans (add_zero 0)
  · by_cases hk : E.CnotAt t k
    · obtain ⟨h1, h2⟩ := h k hk
      simp [hk, h1, h2]
    · simp [hk]
  · by_cases hk : E.LinkAt t k e
    · obtain ⟨h1, h2⟩ := h' k e hk
      simp [hk, h1, h2]
    · simp [hk]

/-- **The ideal point is constant on an interval without births and transversal `CNOT`s** of the
block; the block is then live at the start of the interval and not measured inside it. -/
theorem idealPt_descent (ω : E.Lab → Bool) {i : Fin B} (a : ℕ) :
    ∀ b, a ≤ b → E.liveN b i = true → (∀ s, a < s → s ≤ b → ¬ E.BornAt s i) →
      (∀ s k, a < s → s ≤ b → E.CnotAt s k →
        (E.chain.gate k).anc₁ ≠ i ∧ (E.chain.gate k).data ≠ i) →
      (∀ s k e, a < s → s ≤ b → E.LinkAt s k e → e.1 ≠ i ∧ e.2 ≠ i) →
      E.liveN a i = true ∧ E.idealPt ω b i = E.idealPt ω a i ∧
        ∀ s, a < s → s ≤ b → ¬ E.KillAt s i := by
  intro b hab
  induction b, hab using Nat.le_induction with
  | base => exact fun hl _ _ _ => ⟨hl, rfl, fun s h1 h2 => absurd h2 (by omega)⟩
  | succ b hab ih =>
    intro hl hb hc hc'
    have hnb := hb (b + 1) (by omega) le_rfl
    obtain ⟨t', ht', hl', hk⟩ := E.liveN_pred_of_not_bornAt hl hnb
    obtain rfl : b = t' := by omega
    obtain ⟨h1, h2, h3⟩ := ih hl' (fun s h1 h2 => hb s h1 (by omega))
      (fun s k h1 h2 => hc s k h1 (by omega)) (fun s k e h1 h2 => hc' s k e h1 (by omega))
    refine ⟨h1, ?_, fun s hs1 hs2 => ?_⟩
    · rw [E.idealPt_succ_of_not_bornAt ω hnb,
        E.cnotAdd_eq_zero _ (fun k hk => hc (b + 1) k (by omega) le_rfl hk)
          (fun k e hk => hc' (b + 1) k e (by omega) le_rfl hk), add_zero, h2]
    · rcases Nat.lt_or_ge s (b + 1) with h | h
      · exact h3 s hs1 (by omega)
      · obtain rfl : s = b + 1 := by omega
        exact hk

/-! ### The noiseless run of the chain -/

theorem idealRun_zero {V : Type*} [AddCommGroup V] [Module F2 V]
    (lk : Fin B × Fin B → (Fin B → V) → Fin B → V) (π0 : Fin B → V) (u₂ : Fin Nt → V) :
    E.chain.idealRun lk π0 u₂ 0 = π0 :=
  rfl

theorem idealRun_succ {V : Type*} [AddCommGroup V] [Module F2 V]
    (lk : Fin B × Fin B → (Fin B → V) → Fin B → V) (π0 : Fin B → V)
    (u₂ : Fin Nt → V) {k : ℕ} (hk : k < Nt) :
    E.chain.idealRun lk π0 u₂ (k + 1) = E.chain.linkApply lk ⟨k, hk⟩ fun i =>
      if i = (E.chain.gate ⟨k, hk⟩).anc₂ then u₂ ⟨k, hk⟩
      else if i = (E.chain.gate ⟨k, hk⟩).data ∨ i = (E.chain.gate ⟨k, hk⟩).anc₁ then 0
      else E.chain.idealRun lk π0 u₂ k i :=
  E.chain.blockRun_succ _ _ _ hk

/-- The second ancilla block of gate `k` holds the second half of its pair after the transversal
`CNOT`. -/
theorem idealPt_anc₂ (hd : E.InjDisj) (ω : E.Lab → Bool) (k : Fin Nt) :
    E.idealPt ω (E.chain.period * k) (E.chain.gate k).anc₂ = E.tapeAncR ω k := by
  have hi : E.pairFst (Fin.castAdd Ni k) = (E.chain.gate k).anc₂ ∨
      E.pairSnd (Fin.castAdd Ni k) = (E.chain.gate k).anc₂ := Or.inr (E.pairSnd_castAdd k)
  have h := E.bornPt_eq hd ω hi
  rw [E.pairRound_castAdd, E.pairFst_castAdd,
    ite_eq_right_iff.2 fun h => absurd h (E.chain.gate k).anc₁_ne_anc₂] at h
  rw [E.idealPt_of_bornAt ω ⟨Fin.castAdd Ni k, E.pairRound_castAdd k, hi⟩, h]
  rfl

/-- The first ancilla block of gate `k` holds the first half of its pair when it is born. -/
theorem idealPt_anc₁ (hd : E.InjDisj) (ω : E.Lab → Bool) (k : Fin Nt) :
    E.idealPt ω (E.chain.period * k) (E.chain.gate k).anc₁ = E.tapeAncL ω k := by
  have hi : E.pairFst (Fin.castAdd Ni k) = (E.chain.gate k).anc₁ ∨
      E.pairSnd (Fin.castAdd Ni k) = (E.chain.gate k).anc₁ := Or.inl (E.pairFst_castAdd k)
  have h := E.bornPt_eq hd ω hi
  rw [E.pairRound_castAdd, E.pairFst_castAdd, ite_eq_left_iff.2 fun h => absurd rfl h] at h
  rw [E.idealPt_of_bornAt ω ⟨Fin.castAdd Ni k, E.pairRound_castAdd k, hi⟩, h]
  rfl

/-- **The teleported gate of step `k`**: if the live blocks at the start of gate `k`, other than
its ancilla blocks, hold their noiseless points after `k` steps, then in the third round of gate
`k`, before its link, every live block holds its point in the noiseless run after the gate of step
`k` and before its link. -/
theorem idealPt_eq_beforeLink (hd : E.InjDisj) (ω : E.Lab → Bool) {k : ℕ} (hk : k < Nt)
    (hR : ∀ i, E.liveN (E.chain.period * k) i = true → i ≠ (E.chain.gate ⟨k, hk⟩).anc₁ →
      i ≠ (E.chain.gate ⟨k, hk⟩).anc₂ →
      E.idealPt ω (E.chain.period * k) i =
        E.chain.idealRun TeleChain.linkSymp (E.tapeInit ω) (E.tapeAncR ω) k i)
    {i : Fin B} (hl : E.liveN (E.chain.period * k + 2) i = true) :
    E.idealPt ω (E.chain.period * k + 2) i =
      if i = (E.chain.gate ⟨k, hk⟩).anc₂ then E.tapeAncR ω ⟨k, hk⟩
      else if i = (E.chain.gate ⟨k, hk⟩).data ∨ i = (E.chain.gate ⟨k, hk⟩).anc₁ then 0
      else E.chain.idealRun TeleChain.linkSymp (E.tapeInit ω) (E.tapeAncR ω) k i := by
  have hp := E.chain.four_le_period
  have hnb : ∀ r, 0 < r → r < E.chain.period → ¬ E.BornAt (E.chain.period * k + r) i :=
    fun r h0 hr => E.not_bornAt_between (k := k) (by omega) (by rw [mul_add]; omega) i
  obtain ⟨t', ht', hl1, hkill⟩ := E.liveN_pred_of_not_bornAt hl (hnb 2 (by omega) (by omega))
  obtain rfl : E.chain.period * k + 1 = t' := by omega
  obtain ⟨t'', ht'', hl0, -⟩ := E.liveN_pred_of_not_bornAt hl1 (hnb 1 (by omega) (by omega))
  obtain rfl : E.chain.period * k = t'' := by omega
  have hd' : (E.chain.gate ⟨k, hk⟩).data ≠ i := fun h => hkill ⟨⟨k, hk⟩, rfl, Or.inl h⟩
  have ha' : (E.chain.gate ⟨k, hk⟩).anc₁ ≠ i := fun h => hkill ⟨⟨k, hk⟩, rfl, Or.inr h⟩
  have hz2 : E.cnotAdd (E.chain.period * k + 1 + 1) (E.idealPt ω (E.chain.period * k + 1)) i =
      0 := E.cnotAdd_eq_zero _ (fun k' hc => absurd hc (E.not_cnotAt_between (k := k) (by omega)
        (by rw [mul_add]; omega) k'))
      (fun k' e hc => absurd hc (E.not_linkAt_of_ne_three (k := k) (r := 2) (by omega) (by omega)
        k' e))
  have hz1 : E.cnotAdd (E.chain.period * k + 1) (E.idealPt ω (E.chain.period * k)) i = 0 :=
    E.cnotAdd_eq_zero _ (fun k' hc => by
      obtain rfl : k' = ⟨k, hk⟩ :=
        Fin.ext (Nat.eq_of_mul_eq_mul_left E.chain.period_pos (by have := hc.1; omega) :
          (k' : ℕ) = k)
      exact ⟨ha', hd'⟩)
      (fun k' e hc => absurd hc (E.not_linkAt_of_ne_three (k := k) (r := 1) (by omega) (by omega)
        k' e))
  rw [E.idealPt_succ_of_not_bornAt ω (hnb 2 (by omega) (by omega)), hz2, add_zero,
    E.idealPt_succ_of_not_bornAt ω (hnb 1 (by omega) (by omega)), hz1, add_zero]
  by_cases h2 : i = (E.chain.gate ⟨k, hk⟩).anc₂
  · rw [ite_eq_left_iff.2 fun h => absurd h2 h, h2]
    exact E.idealPt_anc₂ hd ω ⟨k, hk⟩
  · have h01 : ¬ (i = (E.chain.gate ⟨k, hk⟩).data ∨ i = (E.chain.gate ⟨k, hk⟩).anc₁) :=
      fun h => h.elim (fun h => hd' h.symm) fun h => ha' h.symm
    rw [ite_eq_right_iff.2 fun h => absurd h h2, ite_eq_right_iff.2 fun h => absurd h h01]
    exact hR i hl0 (fun h => ha' h.symm) h2

/-- **One step of the noiseless run**: if the live blocks at the start of gate `k`, other than
its ancilla blocks, hold their noiseless points after `k` steps, and the two blocks of every link
are live in its round, then from the fourth round of gate `k` (after its link) up to the start of
gate `k + 1` every live block not born in between holds its noiseless point after `k + 1` steps.
-/
theorem idealPt_eq_idealRun_succ (hd : E.InjDisj) (hL : E.LinkLive) (ω : E.Lab → Bool) {k : ℕ}
    (hk : k < Nt)
    (hR : ∀ i, E.liveN (E.chain.period * k) i = true → i ≠ (E.chain.gate ⟨k, hk⟩).anc₁ →
      i ≠ (E.chain.gate ⟨k, hk⟩).anc₂ →
      E.idealPt ω (E.chain.period * k) i =
        E.chain.idealRun TeleChain.linkSymp (E.tapeInit ω) (E.tapeAncR ω) k i)
    {t : ℕ} (ht1 : E.chain.period * k + 3 ≤ t) (ht2 : t ≤ E.chain.period * (k + 1)) {i : Fin B}
    (hl : E.liveN t i = true) (hb : ∀ s, E.chain.period * k < s → s ≤ t → ¬ E.BornAt s i) :
    E.idealPt ω t i =
      E.chain.idealRun TeleChain.linkSymp (E.tapeInit ω) (E.tapeAncR ω) (k + 1) i := by
  obtain ⟨hl3, he3, -⟩ := E.idealPt_descent ω (i := i) (E.chain.period * k + 3) t ht1
    hl (fun s h1 h2 => hb s (by omega) h2)
    (fun s k' h1 h2 hc => absurd hc (E.not_cnotAt_between (k := k) (by omega) (by omega) k'))
    (fun s k' e h1 h2 hc => absurd hc (E.not_linkAt_between h1 (by omega) k' e))
  have hnb : ∀ j, ¬ E.BornAt (E.chain.period * k + 3) j := fun j =>
    E.not_bornAt_between (k := k) (by omega)
      (by have := E.chain.four_le_period; rw [mul_add]; omega) j
  have hpre : ∀ j, E.liveN (E.chain.period * k + 3) j = true →
      E.liveN (E.chain.period * k + 2) j = true := fun j hj => by
    obtain ⟨t', ht', hj', -⟩ := E.liveN_pred_of_not_bornAt hj (hnb j)
    obtain rfl : E.chain.period * k + 2 = t' := by omega
    exact hj'
  have hA := fun j (hj : E.liveN (E.chain.period * k + 3) j = true) =>
    E.idealPt_eq_beforeLink hd ω hk hR (hpre j hj)
  rw [he3, E.idealPt_succ_of_not_bornAt ω (hnb i), E.idealRun_succ _ _ _ hk]
  rcases hlk : E.chain.link ⟨k, hk⟩ with _ | e
  · rw [E.chain.linkApply_of_none _ hlk, E.cnotAdd_eq_zero _ (fun k' hc => absurd hc
      (E.not_cnotAt_between (k := k) (by omega) (by omega) k')) (fun k' e hc => by
        obtain rfl : k' = ⟨k, hk⟩ :=
          Fin.ext (E.eq_of_period_mul_add (r := 3) (r' := 3)
            (by have := E.chain.four_le_period; omega) (by have := E.chain.four_le_period; omega)
            hc.1).2
        exact absurd (hlk.symm.trans hc.2.1) (by simp)), add_zero]
    exact hA i hl3
  · have hke := E.linkAt_of_linkLive hL hlk
    rw [E.chain.linkApply_of_some _ hlk, E.cnotAdd_of_linkAt hke, hA i hl3, hA e.1 hke.2.2.1,
      hA e.2 hke.2.2.2]
    have hne := E.chain.link_ne ⟨k, hk⟩ e hlk
    by_cases h1 : e.1 = i <;> by_cases h2 : e.2 = i
    · exact absurd (h1.trans h2.symm) hne
    · subst h1
      refine Symp.ext_xz (funext fun q => ?_) (funext fun q => ?_) <;>
        simp [TeleChain.linkSymp, TeleChain.linkAdd, TeleChain.linkPair, hne, hne.symm]
    · subst h2
      refine Symp.ext_xz (funext fun q => ?_) (funext fun q => ?_) <;>
        simp [TeleChain.linkSymp, TeleChain.linkAdd, TeleChain.linkPair, hne, hne.symm]
    · refine Symp.ext_xz (funext fun q => ?_) (funext fun q => ?_) <;>
        simp [TeleChain.linkSymp, TeleChain.linkAdd, TeleChain.linkPair, h1, h2, Ne.symm h1,
          Ne.symm h2]

/-- A block born in round `0` holds the point of its initial pair, which is its noiseless point
before the first step, unless it is an ancilla block of the first gate. -/
theorem idealPt_zero_eq_tapeInit (hd : E.InjDisj) (ω : E.Lab → Bool) {i : Fin B}
    (hb : E.BornAt 0 i) (hex : ∀ h : 0 < Nt,
      i ≠ (E.chain.gate ⟨0, h⟩).anc₁ ∧ i ≠ (E.chain.gate ⟨0, h⟩).anc₂) :
    E.idealPt ω 0 i = E.tapeInit ω i := by
  rw [E.idealPt_of_bornAt ω hb]
  obtain ⟨c, hc0, hi⟩ := hb
  induction c using Fin.addCases with
  | left k =>
    rw [E.pairRound_castAdd] at hc0
    have hk0 : (k : ℕ) = 0 := (Nat.mul_eq_zero.1 hc0).resolve_left E.chain.period_pos.ne'
    have hN : 0 < Nt := Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt
    obtain rfl : k = ⟨0, hN⟩ := Fin.ext hk0
    rw [E.pairFst_castAdd, E.pairSnd_castAdd] at hi
    obtain ⟨h1, h2⟩ := hex hN
    exact (hi.elim (fun h => h1 h.symm) fun h => h2 h.symm).elim
  | right j =>
    have h := E.bornPt_eq hd ω hi
    rw [hc0] at h
    rw [h, tapeInit, initBlock, sum_eq_single j]
    · rw [E.pairFst_natAdd, E.pairSnd_natAdd] at hi
      rw [E.pairFst_natAdd]
      by_cases h1 : E.init₁ j = i
      · have h2 : E.init₂ j ≠ i := fun h2 => E.init_ne j (h1.trans h2.symm)
        simp [h1, h2]
      · have h2 : E.init₂ j = i := hi.resolve_left h1
        simp [h1, h2]
    · intro j' _ hj'
      have hne : ∀ c', E.pairRound c' = 0 → (E.pairFst c' = i ∨ E.pairSnd c' = i) →
          c' = Fin.natAdd Nt j :=
        fun c' h0 hi' => hd c' _ i (h0.trans hc0.symm) hi' hi
      have hj : Fin.natAdd Nt j' ≠ Fin.natAdd Nt j := fun h =>
        hj' (Fin.ext (by simpa using congrArg Fin.val h))
      have h1 : E.init₁ j' ≠ i := fun h1 => hj (hne _ (E.pairRound_natAdd j')
        (Or.inl ((E.pairFst_natAdd j').trans h1)))
      have h2 : E.init₂ j' ≠ i := fun h2 => hj (hne _ (E.pairRound_natAdd j')
        (Or.inr ((E.pairSnd_natAdd j').trans h2)))
      simp [h1, h2]
    · simp

/-- **The checkpoints of the noiseless run** (Gottesman `arXiv:1310.2984v3`, Sections 5–6): at
the start `period k` of gate `k`, every live block other than the ancilla blocks of gate `k`
holds its point in the noiseless run of the chain after `k` steps. -/
theorem idealPt_eq_idealRun_checkpoint (hd : E.InjDisj) (hL : E.LinkLive) (ω : E.Lab → Bool) :
    ∀ k ≤ Nt, ∀ i, E.liveN (E.chain.period * k) i = true →
      (∀ h : k < Nt, i ≠ (E.chain.gate ⟨k, h⟩).anc₁ ∧ i ≠ (E.chain.gate ⟨k, h⟩).anc₂) →
      E.idealPt ω (E.chain.period * k) i =
        E.chain.idealRun TeleChain.linkSymp (E.tapeInit ω) (E.tapeAncR ω) k i := by
  intro k
  induction k with
  | zero =>
    intro _ i hl hex
    rw [mul_zero] at hl ⊢
    have hb : E.BornAt 0 i := by simpa [liveN] using hl
    rw [E.idealRun_zero]
    exact E.idealPt_zero_eq_tapeInit hd ω hb hex
  | succ k ih =>
    intro hk i hl hex
    have hp := E.chain.four_le_period
    have hm : E.chain.period * (k + 1) = E.chain.period * k + E.chain.period := by ring
    refine E.idealPt_eq_idealRun_succ hd hL ω (by omega)
      (fun i hl ha1 ha2 => ih (by omega) i hl fun _ => ⟨ha1, ha2⟩) (by omega) le_rfl hl
      fun s h1 h2 hb => ?_
    rcases Nat.lt_or_ge s (E.chain.period * (k + 1)) with h | h
    · exact E.not_bornAt_between h1 h i hb
    · obtain rfl : s = E.chain.period * (k + 1) := by omega
      rcases E.bornAt_cases hb with ⟨h0, -⟩ | ⟨m, hm', hi⟩
      · omega
      · have hmk : (m : ℕ) = k + 1 := (Nat.eq_of_mul_eq_mul_left E.chain.period_pos hm').symm
        have hm1 : k + 1 < Nt := hmk ▸ m.isLt
        obtain ⟨h1, h2⟩ := hex hm1
        rw [show m = ⟨k + 1, hm1⟩ from Fin.ext hmk] at hi
        exact hi.elim (fun h => h1 h.symm) fun h => h2 h.symm

/-- **The last round** (Gottesman `arXiv:1310.2984v3`, Section 6): a block live in the last
round holds its point in the noiseless run of the chain after all `Nt` steps. -/
theorem idealPt_last_eq_idealRun (hd : E.InjDisj) (hL : E.LinkLive) (ω : E.Lab → Bool)
    (hT : 0 < T) {i : Fin B}
    (hl : E.liveN (T - 1) i = true) :
    E.idealPt ω (T - 1) i =
      E.chain.idealRun TeleChain.linkSymp (E.tapeInit ω) (E.tapeAncR ω) Nt i := by
  have hp := E.chain.four_le_period
  have hle := E.chain.period_mul_le
  rcases Nat.lt_or_ge (T - 1) (E.chain.period * Nt) with h | h
  · have hN : 0 < Nt := Nat.pos_of_ne_zero fun h0 => by
      have : E.chain.period * Nt = 0 := Nat.mul_eq_zero.2 (Or.inr h0)
      omega
    have hm : E.chain.period * (Nt - 1 + 1) = E.chain.period * (Nt - 1) + E.chain.period := by
      ring
    have e : Nt - 1 + 1 = Nt := Nat.sub_add_cancel hN
    rw [e] at hm
    have hR := E.idealPt_eq_idealRun_succ hd hL ω (k := Nt - 1) (by omega)
      (fun i hl ha1 ha2 => E.idealPt_eq_idealRun_checkpoint hd hL ω (Nt - 1) (by omega) i hl
        fun _ => ⟨ha1, ha2⟩) (t := T - 1) (by omega) (by rw [e]; omega) hl
      (fun s h1 h2 => E.not_bornAt_between h1 (by rw [e]; omega) i)
    rwa [e] at hR
  · obtain ⟨hl1, he1, -⟩ := E.idealPt_descent ω (i := i) (E.chain.period * Nt) (T - 1) h hl
      (fun s h1 _ hb => by
        rcases E.bornAt_cases hb with ⟨h0, -⟩ | ⟨m, hm, -⟩
        · omega
        · have := Nat.mul_le_mul_left E.chain.period m.isLt.le
          omega)
      (fun s k h1 _ hc => by
        have := Nat.mul_le_mul_left E.chain.period (show (k : ℕ) + 1 ≤ Nt from k.isLt)
        rw [mul_add, mul_one] at this
        have := hc.1
        omega)
      (fun s k e h1 _ hc => by
        have := Nat.mul_le_mul_left E.chain.period (show (k : ℕ) + 1 ≤ Nt from k.isLt)
        rw [mul_add, mul_one] at this
        have := hc.1
        omega)
    rw [he1]
    exact E.idealPt_eq_idealRun_checkpoint hd hL ω Nt le_rfl i hl1 fun h => absurd h (lt_irrefl _)

/-! ### The read-outs through the noiseless run -/

variable [Fintype CX] [DecidableEq CX] [Fintype CZ] [DecidableEq CZ]

/-- **The Bell record of gate `k` of a run without faults**: the `Z` measurement of its first
ancilla block, read in the `X` picture, and the `X` measurement of its data block, read in the `Z`
picture. -/
noncomputable def physBellRec (ω : E.Lab → Bool) (k : Fin Nt) : Symp Q F2 :=
  Symp.mk (fun q => bf ((run E.basis E.prog 0 ω 0).r
      (E.lR (E.bellRound k).castSucc (E.chain.gate k).anc₁ q)))
    (fun q => bf ((run (fun l => !E.basis l) E.prog 0 ω 0).r
      (E.lR (E.bellRound k).castSucc (E.chain.gate k).data q)))

/-- **The final record of block `i` of a run without faults**: its final `Z` measurement, read in
the `X` picture, as the `X` part of a point. -/
noncomputable def physFinalRec (ω : E.Lab → Bool) (i : Fin B) : Symp Q F2 :=
  Symp.mk (fun q => bf ((run E.basis E.prog 0 ω 0).r (E.lR (Fin.last T) i q))) 0

/-- **The Bell records without faults are the noiseless Bell records** (Gottesman
`arXiv:1310.2984v3`, Section 6), up to an element of the stabilizer group: the record of gate `k`
plus `idealRec` of the tape quantities lies in `Spec.stab`. -/
theorem physBellRec_add_idealRec_mem (hd : E.InjDisj) (hL : E.LinkLive)
    (hcomm : ∀ c c', ∑ q, E.HX c q * E.HZ c' q = 0) (ω : E.Lab → Bool) {k : Fin Nt}
    (hc : E.CnotAt (E.chain.period * k + 1) k) :
    E.physBellRec ω k +
        E.chain.idealRec TeleChain.linkSymp (E.tapeInit ω) (E.tapeAncL ω) (E.tapeAncR ω) k ∈
      E.stab := by
  have hdata : E.idealPt ω (E.chain.period * k) (E.chain.gate k).data =
      E.chain.idealRun TeleChain.linkSymp (E.tapeInit ω) (E.tapeAncR ω) k
        (E.chain.gate k).data := by
    obtain ⟨t', ht', hl0, -⟩ :=
      E.liveN_pred_of_not_bornAt hc.2.1 (E.not_bornAt_of_cnotAt hc _)
    obtain rfl : E.chain.period * k = t' := by omega
    exact E.idealPt_eq_idealRun_checkpoint hd hL ω k k.isLt.le _ hl0
      fun _ => ⟨(E.chain.gate k).data_ne_anc₁, (E.chain.gate k).data_ne_anc₂⟩
  have hx := E.bellRec_anc_add_mem hd ω hc
  have hz := E.bellRec_data_add_mem hd hcomm ω hc
  rw [E.idealPt_cnot_anc₁ ω hc, E.idealPt_anc₁ hd ω k, hdata] at hx
  rw [E.idealPt_cnot_data ω hc, E.idealPt_anc₁ hd ω k, hdata] at hz
  refine E.mem_stab.2 ⟨?_, ?_⟩
  · convert hx using 1
    simp only [physBellRec, TeleChain.idealRec, map_add, Symp.x_mk]
    abel
  · convert hz using 1
    simp only [physBellRec, TeleChain.idealRec, map_add, Symp.z_mk]

/-- **The final records without faults are the noiseless final points** (Gottesman
`arXiv:1310.2984v3`, Section 6): for a block live at the end, the `X` part of its final record
plus the `X` part of its noiseless point after all `Nt` steps lies in the span of `HZ`. -/
theorem physFinalRec_add_idealRun_mem (hd : E.InjDisj) (hL : E.LinkLive) (ω : E.Lab → Bool)
    {i : Fin B}
    (hr : E.EndLive i) :
    Symp.x (E.physFinalRec ω i) +
      Symp.x (E.chain.idealRun TeleChain.linkSymp (E.tapeInit ω) (E.tapeAncR ω) Nt i) ∈
        LinearCode.ofGenerator E.HZ := by
  have h := E.finalRec_add_mem hd ω hr
  rw [E.idealPt_last_eq_idealRun hd hL ω hr.1 hr.2] at h
  exact h

end Spec

end SingleShotBlocks.Phys
