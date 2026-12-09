/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AFTMidSurface
import FTQCLean.FT.AFTSkeleton

/-!
# Mid-circuit logical measurements in the Born-rule record model

Zhou et al., arXiv:2406.17653v2, SI Definition *decoding strategy*, SI Theorem 10 and SI Lemma
*transversal*: blocks are measured transversally while other blocks continue, and fresh blocks
are prepared later. `FT/AFTMidCircuit.lean` treats such a circuit in the frame (sector) record
model. Here the record model is derived from the stabilizer simulation of a physical circuit, as
`FT/AFTJoint.lean` does for circuits measured at the end.

## The physical circuit

A joint-frame circuit `C` (`AFT.JointCircuit`) with **lifetimes** (`AFT.JointCircuit.Lifetimes`):
block `b` is prepared before round `birth b` and measured transversally after round `death b`,
and every layer acts only on blocks alive across it. The physical circuit
(`AFT.JointCircuit.Lifetimes.ops`) is the circuit `C.ops` with the fault locations outside the
lifetimes removed (`AFT.LOp.keepFaults`): before its preparation and after its measurement a
block is idle and noiseless, so its transversal measurement, which the circuit performs at the
end, has the outcome law of a measurement right after round `death b`, and its preparation at the
start is a preparation right before round `birth b`. The check rounds of an idle block are
measured but read by no detector and no output.

## Main results

* `AFT.JointCircuit.Lifetimes.detLinAt_eq_zero`: **the detectors of every stage are
  deterministic**: they vanish on every fault-free record of positive Born-rule probability. The
  detectors of the schedule are sums of detectors of `C`, whose determinism is `C.DetOK`.
* `AFT.JointCircuit.Lifetimes.detLinAt_physFlip`, `AFT.JointCircuit.Lifetimes.outLinAt_physFlip`:
  the detectors and outputs of stage `τ` flipped by a fault configuration are those of the sector
  record model `AFT.MidSchedule.recordModelAt` of stage `τ`.
* `AFT.JointCircuit.Lifetimes.outLinAt_frame`: the outputs flipped by a frame configuration of
  the sector model are those of a `Z`-type stabilizer of the input, hence of a physical frame
  configuration.
* `AFT.JointCircuit.Lifetimes.stage_isLogical`: a logical fault configuration of the stage
  problem of the Born-rule record model is logical in the sector model of that stage.
* `AFT.JointCircuit.Lifetimes.tvDist_commit_born_le`: **SI Theorem 10 with the staged decoder,
  for the Born-rule law of a non-adaptive circuit with mid-circuit measurements and fresh
  blocks**: no hypothesis on the stage problems.
* `AFT.FoldCode.surface_mid_tvDist_commit_born_le`: the surface-code instance.

## The record laws

The Born-rule record law of the physical circuit is **not** the record law of the sector model
`AFT.MidSchedule.recordModelAt`: the sector model has the reference record `0`, while the physical
record has a reference record (for instance two fold-`S` layers act as the logical `Z` on a
`|+̄⟩` block, whose `X̄` outcome is then `1` with certainty) and one frame variable for every
random measurement. What is identified is what the decoder uses: the detectors and outputs flipped
by the faults, and the frame images of the sector model, which are physical frame images.

**Scope restriction (non-adaptive circuits, deferred idle measurement, noise model):** one fixed
circuit; the transversal measurement of a block is performed at the end of the circuit, the block
being idle and noiseless after its measurement time, and an idle block is prepared at the start;
single-qubit faults between layers, pivot readout errors and ideal syndrome extraction. See
`docs/paper-gaps/zhou_aft_adaptivity.tex` and `docs/paper-gaps/zhou_aft_frame_model.tex`.
-/

open Finset Matrix

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace AFT

namespace LOp

variable {ι Mech Lbl : Type*}

/-- The labelled circuit with the fault locations of the mechanisms outside `P` removed.
(2406.17653 SI §B: a block is noiseless outside its lifetime) -/
def keepFaults (P : Mech → Prop) [DecidablePred P] :
    List (LOp ι Mech Lbl) → List (LOp ι Mech Lbl)
  | [] => []
  | gate g :: ops => gate g :: keepFaults P ops
  | meas ℓ Q :: ops => meas ℓ Q :: keepFaults P ops
  | fault μ E :: ops => if P μ then fault μ E :: keepFaults P ops else keepFaults P ops

/-- Removing fault locations does not change the skeleton. (2406.17653 SI §B) -/
theorem sameSkel_keepFaults (P : Mech → Prop) [DecidablePred P] (A : List (LOp ι Mech Lbl)) :
    SameSkel A (keepFaults P A) := by
  induction A with
  | nil => exact .nil
  | cons op A ih =>
    cases op with
    | gate g => exact .gate g ih
    | meas ℓ Q => exact .meas ℓ Q ih
    | fault μ E =>
      by_cases h : P μ
      · simp only [keepFaults, h, ↓reduceIte]
        exact .faultR μ E (.faultL μ E ih)
      · simp only [keepFaults, h, ↓reduceIte]
        exact .faultL μ E ih

variable [Fintype ι] [DecidableEq ι] [Fintype Lbl] [DecidableEq Lbl]

/-- **Removed fault locations do not fire**: the forward propagation through the circuit with the
fault locations outside `P` removed is that of the whole circuit with the faults outside `P` set
to zero. (2406.17653 SI §B) -/
theorem fwdS_lflip_keepFaults (P : Mech → Prop) [DecidablePred P] (e : Mech → F2)
    (A : List (LOp ι Mech Lbl)) (s : Symp ι F2) :
    fwdS e (keepFaults P A) s = fwdS (fun μ => if P μ then e μ else 0) A s ∧
      lflip e (keepFaults P A) s = lflip (fun μ => if P μ then e μ else 0) A s := by
  induction A generalizing s with
  | nil => exact ⟨rfl, rfl⟩
  | cons op A ih =>
    cases op with
    | gate g => exact ih _
    | meas ℓ Q =>
      refine ⟨(ih s).1, ?_⟩
      change Pi.single ℓ _ + _ = Pi.single ℓ _ + _
      rw [(ih s).2]
    | fault μ E =>
      by_cases h : P μ
      · simp only [keepFaults, h, ↓reduceIte]
        change fwdS e _ (s + e μ • E.toSymp) = fwdS _ A (s + _ • E.toSymp) ∧
          lflip e _ (s + e μ • E.toSymp) = lflip _ A (s + _ • E.toSymp)
        rw [show (fun μ => if P μ then e μ else 0) μ = e μ from ite_eq_left h]
        exact ih _
      · simp only [keepFaults, h, ↓reduceIte]
        change _ = fwdS _ A (s + _ • E.toSymp) ∧ _ = lflip _ A (s + _ • E.toSymp)
        rw [show (fun μ => if P μ then e μ else 0) μ = 0 from ite_eq_right h, zero_smul, add_zero]
        exact ih s

end LOp

namespace JointCircuit

variable {B : ℕ} {ι κ Lg : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype Lg] [DecidableEq Lg] (C : JointCircuit B ι κ Lg)

/-- **Lifetimes of the blocks of a joint-frame circuit** (Zhou et al., arXiv:2406.17653v2, SI
Definition *decoding strategy*, logical measurements at intermediate times and fresh blocks):
block `b` lives from round `birth b` to round `death b ≤ T`, and every layer acts only on blocks
alive across it. -/
structure Lifetimes where
  /-- The first round of the block. -/
  birth : Fin B → ℕ
  /-- The last round of the block; its transversal measurement follows. -/
  death : Fin B → ℕ
  birth_le_death : ∀ b, birth b ≤ death b
  death_le : ∀ b, death b ≤ C.T
  /-- Layer `n` acts only on blocks alive across it. -/
  live : ∀ (n : Fin C.T) (v w : Fin B × Bool),
    C.lay n v w ≠ (1 : Matrix (Fin B × Bool) (Fin B × Bool) F2) v w →
      (birth v.1 ≤ n ∧ (n : ℕ) < death v.1) ∧ (birth w.1 ≤ n ∧ (n : ℕ) < death w.1)

namespace Lifetimes

variable {C} (lt : C.Lifetimes)

/-- **The schedule of the virtual blocks** (2406.17653 SI Definition *decoding strategy*): the
virtual sector of `C` (`AFT.JointCircuit.sector`) with the lifetimes of the blocks. -/
abbrev schedule : MidSchedule (Fin B × Bool) ι κ Lg where
  T := C.T
  check := C.H
  logical := C.zLog
  frameBlk := C.sector.frameBlk
  measBlk := C.sector.measBlk
  birth v := lt.birth v.1
  death v := lt.death v.1
  birth_le_death v := lt.birth_le_death v.1
  death_le v := lt.death_le v.1

theorem isLive : lt.schedule.IsLive C.lay := lt.live

/-- **The physical circuit with lifetimes** (module docstring): the circuit `C.ops` with the fault
locations outside the lifetimes removed. -/
noncomputable def ops : List C.JOp :=
  LOp.keepFaults lt.schedule.LiveMech C.ops

/-! ### The records of the physical circuit -/

/-- The layers of the sector of the schedule are those of `C`. (2406.17653 SI §B) -/
theorem sector_lay (n : ℕ) : (lt.schedule.sector C.lay).lay n = C.sector.lay n := rfl

/-- **The record flips of the faults of the physical circuit** are the flips of the faults
inside the lifetimes in `C`. (2406.17653 SI §B) -/
theorem push_faultFlip_ops (e : C.Mech → F2) :
    LOp.push lt.ops (FOp.faultFlip e (LOp.circ lt.ops)) = C.physFlip (lt.schedule.mask e) := by
  rw [LOp.push_faultFlip, ops, (LOp.fwdS_lflip_keepFaults _ e C.ops 0).2, ← C.lflip_ops]
  rfl

/-- The record flips of a Pauli operator inserted before the physical circuit are those of `C`.
(2406.17653 SI, frame variables) -/
theorem push_flipVec_ops (E : Pauli (Fin B × ι)) :
    LOp.push lt.ops (FOp.flipVec (LOp.circ lt.ops) E) = LOp.lflip 0 C.ops E.toSymp := by
  rw [LOp.push_flipVec, ops, (LOp.fwdS_lflip_keepFaults _ 0 C.ops _).2]
  congr 1
  funext μ
  split_ifs <;> rfl

/-! ### Deterministic detectors -/

/-- Away from the measurement of the block, the syndrome read by the schedule is the syndrome
read by `C`. (2406.17653 SI §B) -/
theorem vsynAt_eq_vsyn (z : C.sector.Meas → F2) {n : ℕ} {c : Fin B × Bool} (hn : n ≤ C.T)
    (hc : n ≠ lt.schedule.death c + 1) (j : κ) :
    lt.schedule.vsynAt z n c j = C.sector.vsyn z n c j := by
  simp [MidSchedule.vsynAt, SectorCircuit.vsyn, hc, Nat.lt_succ_of_le hn]

/-- On the row of a block not alive across layer `n`, the layer of `C` acts as the identity.
(2406.17653 SI §B) -/
theorem lay_mul_apply_of_not_step {γ : Type*} {n : ℕ} {b : Fin B × Bool}
    (hb : ¬ (lt.schedule.birth b ≤ n ∧ n < lt.schedule.death b))
    (M : Matrix (Fin B × Bool) γ F2) (j : γ) : (C.sector.lay n * M) b j = M b j :=
  MidSchedule.lay_mul_apply_of_not_step lt.isLive hb M j

/-- After the measurement of a block, the syndromes of `C` on that block are those of its last
round, when the detectors of `C` vanish. (2406.17653 SI §B) -/
theorem vsyn_eq_of_detLin {z : C.sector.Meas → F2} (hz : C.sector.detLin z = 0)
    {b : Fin B × Bool} (hm : C.sector.measBlk b = true) (j : κ) :
    ∀ k, lt.schedule.death b + 1 + k ≤ C.T + 1 →
      C.sector.vsyn z (lt.schedule.death b + 1 + k) b j =
        C.sector.vsyn z (lt.schedule.death b) b j := by
  have step : ∀ u, lt.schedule.death b < u → u ≤ C.T + 1 →
      C.sector.vsyn z u b j = C.sector.vsyn z (u - 1) b j := by
    intro u hu1 hu2
    have hact : C.sector.active u b := ⟨fun h => by omega, fun _ => hm⟩
    have h := congrFun hz (⟨u, (show u < C.T + 2 by omega)⟩, b, j)
    change C.sector.detFun z _ = 0 at h
    simp only [SectorCircuit.detFun, ite_eq_left hact, Matrix.add_apply] at h
    rw [ite_eq_right (show ¬ u = 0 by omega), lay_mul_apply_of_not_step lt (by omega)] at h
    exact eq_of_sub_eq_zero (by rwa [sub_eq_add_neg, F2.neg_eq])
  intro k
  induction k with
  | zero => intro hk; exact step _ (by omega) hk
  | succ k ih =>
    intro hk
    rw [step _ (by omega) hk, show lt.schedule.death b + 1 + (k + 1) - 1 =
      lt.schedule.death b + 1 + k by omega]
    exact ih (by omega)

/-- **The detectors of the schedule are sums of detectors of `C`** (Zhou et al.,
arXiv:2406.17653v2, SI Definition *decoding strategy*): a detector of stage `τ` away from the
measurement of its block is a detector of `C`; the detector comparing the transversal measurement
of a block with its last round is the sum of the detectors of `C` on that block after it, which
compare idle rounds. So a record on which the detectors of `C` vanish has vanishing detectors of
every stage. -/
theorem detLinAt_eq_zero_of_detLin (τ : ℕ) {z : C.sector.Meas → F2}
    (hz : C.sector.detLin z = 0) : lt.schedule.detLinAt C.lay τ z = 0 := by
  have hL := lt.isLive
  funext ⟨⟨u, hu⟩, b, j⟩
  change lt.schedule.detFunAt C.lay τ z (⟨u, hu⟩, b, j) = 0
  simp only [MidSchedule.detFunAt]
  by_cases ha : lt.schedule.ActiveAt τ u b
  · rw [ite_eq_left ha]
    obtain ⟨hb1, hb2, hb3, hb4, -⟩ := ha
    have hdT : lt.schedule.death b ≤ C.T := lt.death_le b.1
    have hST : C.sector.T = C.T := rfl
    have hLT : lt.schedule.T = C.T := rfl
    by_cases hdu : u = lt.schedule.death b + 1
    · have hm : C.sector.measBlk b = true := hb4 hdu
      have hfin := lt.vsyn_eq_of_detLin hz hm j (C.T - lt.schedule.death b) (by omega)
      rw [show lt.schedule.death b + 1 + (C.T - lt.schedule.death b) = C.T + 1 by omega] at hfin
      simp only [Matrix.add_apply]
      rw [ite_eq_right (show ¬ u = 0 by omega), sector_lay, lay_mul_apply_of_not_step lt (by omega),
        show u - 1 = lt.schedule.death b by omega,
        vsynAt_eq_vsyn lt z (n := lt.schedule.death b) (by omega) (by omega), ← hfin]
      have hv : lt.schedule.vsynAt z u b j = C.sector.vsyn z (C.T + 1) b j := by
        simp [MidSchedule.vsynAt, hdu, SectorCircuit.vsyn, MidSchedule.syn, SectorCircuit.syn]
      rw [hv]
      exact F2.add_self _
    · have hact : C.sector.active u b :=
        ⟨fun h0 => hb3 (by omega), fun hT => by omega⟩
      have h := congrFun hz (⟨u, hu⟩, b, j)
      change C.sector.detFun z _ = 0 at h
      simp only [SectorCircuit.detFun, ite_eq_left hact, Matrix.add_apply] at h
      rw [← h, Matrix.add_apply, vsynAt_eq_vsyn lt z (by omega) hdu]
      congr 1
      split_ifs with h0
      · rfl
      · rw [sector_lay]
        simp only [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun c _ => ?_
        by_cases hc0 : C.sector.lay (u - 1) b c = 0
        · rw [hc0, zero_mul, zero_mul]
        · congr 1
          rcases MidSchedule.lay_ne_zero hL (by rwa [sector_lay]) with rfl | hc
          · exact vsynAt_eq_vsyn lt z (by omega) (by omega) j
          · exact vsynAt_eq_vsyn lt z (by omega) (by omega) j
  · rw [ite_eq_right ha]

theorem sector_xErr (e : C.Mech → F2) :
    ∀ n, (lt.schedule.sector C.lay).xErr e n = C.sector.xErr e n
  | 0 => rfl
  | n + 1 => by
    rw [SectorCircuit.xErr, SectorCircuit.xErr, sector_xErr e n]
    rfl

theorem sector_vsyn (z : C.sector.Meas → F2) (n : ℕ) :
    (lt.schedule.sector C.lay).vsyn z n = C.sector.vsyn z n := rfl

theorem sector_faultFun (e : C.Mech → F2) :
    (lt.schedule.sector C.lay).faultFun e = C.sector.faultFun e := by
  funext m
  rcases m with p | p <;>
    simp only [SectorCircuit.faultFun, Sum.elim_inl, Sum.elim_inr, sector_xErr]
  rfl

theorem sector_roErr (e : C.Mech → F2) (n : ℕ) :
    (lt.schedule.sector C.lay).roErr e n = C.sector.roErr e n := rfl

/-! ### The detectors and outputs of every stage -/

/-- **The detectors of every stage are deterministic** (Zhou et al., arXiv:2406.17653v2, SI §B):
on every fault-free record of positive Born-rule probability of the physical circuit, the
detectors of stage `τ` vanish, when the detectors of `C` are deterministic. -/
theorem detLinAt_eq_zero (hdet : C.DetOK) (τ : ℕ)
    (v : Fin (FOp.nMeas (LOp.circ lt.ops)) → F2)
    (hv : FOp.probR 0 (LOp.circ lt.ops) (LOp.zeroStab (Fin B × ι)) v ≠ 0) :
    lt.schedule.detLinAt C.lay τ (C.rho (LOp.push lt.ops v)) = 0 := by
  obtain ⟨u, hu1, hu2⟩ := (LOp.sameSkel_keepFaults lt.schedule.LiveMech C.ops).exists_eq v
  refine lt.detLinAt_eq_zero_of_detLin τ ?_
  have h := hdet u (by
    have := hv
    unfold FOp.probR at this ⊢
    rwa [hu2])
  rw [detP_mulVec, detLinJ, LinearMap.comp_apply, hu1] at h
  exact h

/-- Inside the lifetime of a block, the syndromes read off the physical flips of a fault
configuration are those of the sector. (2406.17653 SI §B) -/
theorem vsynAt_rho_physFlip (e : C.Mech → F2) {u : ℕ} {c : Fin B × Bool}
    (hu : u ≤ lt.schedule.death c) (j : κ) :
    lt.schedule.vsynAt (C.rho (C.physFlip e)) u c j =
      C.sector.vsyn (C.sector.faultFun e) u c j := by
  have hdT : lt.schedule.death c ≤ C.T := lt.death_le c.1
  rw [vsynAt_eq_vsyn lt _ (by omega) (by omega)]
  have hlt : u < C.sector.T + 1 := by change u < C.T + 1; omega
  simp only [SectorCircuit.vsyn, hlt, ↓reduceDIte, Matrix.of_apply]
  rfl

/-- The transversal measurement of a measured block in the physical flips of a fault
configuration: the errors of the block right after its last round. (2406.17653 SI §B) -/
theorem rho_physFlip_mask_inr (f : C.Mech → F2) {c : Fin B × Bool}
    (hm : C.sector.measBlk c = true) (q : ι) :
    C.rho (C.physFlip (lt.schedule.mask f)) (.inr (c, q)) =
      C.sector.xErr (lt.schedule.mask f) (lt.schedule.death c + 1) c q := by
  rw [C.rho_physFlip_inr _ (c, q) hm]
  have hdT : lt.schedule.death c ≤ C.T := lt.death_le c.1
  have h := MidSchedule.xErr_mask_frozen lt.isLive f c (C.T - lt.schedule.death c)
  rw [show lt.schedule.death c + 1 + (C.T - lt.schedule.death c) = C.T + 1 by omega,
    sector_xErr, sector_xErr] at h
  change C.sector.xErr _ (C.T + 1) c q = _
  exact congrFun h q

/-- At every syndrome a detector of the schedule reads, the physical flips of a fault
configuration give the syndrome of the sector. (2406.17653 SI §B) -/
theorem vsynAt_rho_physFlip_mask (f : C.Mech → F2) {u : ℕ} {c : Fin B × Bool}
    (hu : u ≤ lt.schedule.death c + 1)
    (hm : u = lt.schedule.death c + 1 → C.sector.measBlk c = true) (j : κ) :
    lt.schedule.vsynAt (C.rho (C.physFlip (lt.schedule.mask f))) u c j =
      (lt.schedule.sector C.lay).vsyn
        ((lt.schedule.sector C.lay).faultFun (lt.schedule.mask f)) u c j := by
  have hdT : lt.schedule.death c ≤ C.T := lt.death_le c.1
  by_cases hd : u = lt.schedule.death c + 1
  · rw [(lt.schedule.sector C.lay).vsyn_faultFun _ (show u ≤ C.T + 1 by omega)]
    have hro := MidSchedule.roErr_mask lt.schedule C.lay f u c j
    rw [ite_eq_right (by omega)] at hro
    rw [Matrix.add_apply, hro, add_zero]
    simp only [MidSchedule.vsynAt, MidSchedule.syn, SectorCircuit.syn, Matrix.mul_apply,
      Matrix.of_apply, lt.rho_physFlip_mask_inr f (hm hd), hd, sector_xErr, ↓reduceIte]
  · rw [sector_faultFun, sector_vsyn]
    exact lt.vsynAt_rho_physFlip _ (by omega) j

/-- **The detectors of stage `τ` flipped by a fault configuration of the physical circuit are
those of the sector record model of stage `τ`** (Zhou et al., arXiv:2406.17653v2, SI §B). -/
theorem detLinAt_physFlip (τ : ℕ) (f : C.Mech → F2) :
    lt.schedule.detLinAt C.lay τ (C.rho (C.physFlip (lt.schedule.mask f))) =
      lt.schedule.detLinAt C.lay τ (lt.schedule.faultFunAt C.lay τ f) := by
  funext d
  change lt.schedule.detFunAt C.lay τ _ d = lt.schedule.detFunAt C.lay τ _ d
  rw [MidSchedule.detFunAt_faultFunAt lt.isLive]
  obtain ⟨⟨u, hu⟩, b, j⟩ := d
  by_cases ha : lt.schedule.ActiveAt τ u b
  · have hact : (lt.schedule.sector C.lay).active u b := ⟨fun _ => rfl, fun _ => rfl⟩
    simp only [MidSchedule.detFunAt, SectorCircuit.detFun, ite_eq_left ha, ite_eq_left hact,
      Matrix.add_apply]
    obtain ⟨hb1, hb2, -, hb4, -⟩ := ha
    rw [lt.vsynAt_rho_physFlip_mask f hb2 hb4 j]
    congr 1
    split_ifs with h0
    · rfl
    · simp only [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun c _ => ?_
      by_cases hc0 : (lt.schedule.sector C.lay).lay (u - 1) b c = 0
      · rw [hc0, zero_mul, zero_mul]
      · congr 1
        rcases MidSchedule.lay_ne_zero lt.isLive hc0 with rfl | hc
        · exact lt.vsynAt_rho_physFlip_mask f (by omega) (fun h => by omega) j
        · exact lt.vsynAt_rho_physFlip_mask f (by omega) (fun h => by omega) j
  · simp only [MidSchedule.detFunAt, ite_eq_right ha]

/-- **The outputs of stage `τ` flipped by a fault configuration of the physical circuit are those
of the sector record model of stage `τ`** (Zhou et al., arXiv:2406.17653v2, SI §B). -/
theorem outLinAt_physFlip (τ : ℕ) (f : C.Mech → F2) :
    lt.schedule.outLinAt τ (C.rho (C.physFlip (lt.schedule.mask f))) =
      lt.schedule.outLinAt τ (lt.schedule.faultFunAt C.lay τ f) := by
  funext o
  show (if lt.schedule.measBlk o.1 = true ∧ lt.schedule.death o.1 ≤ τ then
      ∑ q, lt.schedule.logical o.2 q * C.rho (C.physFlip (lt.schedule.mask f)) (.inr (o.1, q))
      else 0) = (if lt.schedule.measBlk o.1 = true ∧ lt.schedule.death o.1 ≤ τ then
      ∑ q, lt.schedule.logical o.2 q * lt.schedule.faultFunAt C.lay τ f (.inr (o.1, q)) else 0)
  split_ifs with h
  · refine Finset.sum_congr rfl fun q _ => ?_
    rw [lt.rho_physFlip_mask_inr f h.1 q]
    simp only [MidSchedule.faultFunAt, Sum.elim_inr, ite_eq_left h.2, sector_xErr]
  · rfl

/-! ### Frame configurations -/

/-- The frame errors of the schedule sit at the preparation of the block, and are the frame
errors `C` places at the start. (2406.17653 SI, frame variables) -/
theorem dataErr_frameEmbed (g : C.sector.Frame → F2) (m : ℕ) (c : Fin B × Bool) (q : ι) :
    (lt.schedule.sector C.lay).dataErr (lt.schedule.frameEmbed g) m c q =
      if m = lt.schedule.birth c then C.sector.dataErr (C.sector.frameEmbed g) 0 c q else 0 := by
  have hbT : lt.schedule.birth c ≤ C.T := (lt.birth_le_death c.1).trans (lt.death_le c.1)
  by_cases h : m = lt.schedule.birth c
  · subst h
    simp [SectorCircuit.dataErr, MidSchedule.frameEmbed, SectorCircuit.frameEmbed,
      show lt.schedule.birth c < C.T + 2 by omega]
  · simp [SectorCircuit.dataErr, MidSchedule.frameEmbed, h]

set_option linter.unusedSimpArgs false in
/-- **The frame errors of `C` and of the schedule** (Zhou et al., arXiv:2406.17653v2, SI, frame
variables): `C` places the frame error of a frame block at the start, the schedule at the
preparation of the block. As no layer touches a block before its preparation, the errors differ
only before the preparation, by the frame error itself. -/
theorem xErr_frameEmbed (g : C.sector.Frame → F2) (n : ℕ) (c : Fin B × Bool) (q : ι) :
    C.sector.xErr (C.sector.frameEmbed g) n c q =
      (lt.schedule.sector C.lay).xErr (lt.schedule.frameEmbed g) n c q +
        if n < lt.schedule.birth c then C.sector.dataErr (C.sector.frameEmbed g) 0 c q
        else 0 := by
  have hB : ∀ x, lt.schedule.birth x = lt.birth x.1 := fun _ => rfl
  have hD : ∀ x, lt.schedule.death x = lt.death x.1 := fun _ => rfl
  rw [← sector_xErr]
  induction n generalizing c with
  | zero =>
    change (lt.schedule.sector C.lay).dataErr _ 0 c q =
      (lt.schedule.sector C.lay).dataErr _ 0 c q + _
    rw [lt.dataErr_frameEmbed]
    by_cases hb : 0 = lt.schedule.birth c
    · rw [ite_eq_left hb, ite_eq_right (by simp only [hB, hD] at *; omega), add_zero]
      rfl
    · rw [ite_eq_right hb, ite_eq_left (by simp only [hB, hD] at *; omega), zero_add]
      rfl
  | succ n ih =>
    rw [SectorCircuit.xErr, SectorCircuit.xErr, Matrix.add_apply, Matrix.add_apply]
    have hd0 : (lt.schedule.sector C.lay).dataErr (C.sector.frameEmbed g) (n + 1) c q = 0 := by
      simp [SectorCircuit.dataErr, SectorCircuit.frameEmbed]
    have hsum : ((lt.schedule.sector C.lay).lay n *
        (lt.schedule.sector C.lay).xErr (C.sector.frameEmbed g) n) c q =
        ((lt.schedule.sector C.lay).lay n *
          (lt.schedule.sector C.lay).xErr (lt.schedule.frameEmbed g) n) c q +
        (if n < lt.schedule.birth c then C.sector.dataErr (C.sector.frameEmbed g) 0 c q
          else 0) := by
      simp only [Matrix.mul_apply, ih, mul_add, Finset.sum_add_distrib]
      congr 1
      by_cases hc : lt.schedule.birth c ≤ n ∧ n < lt.schedule.death c
      · rw [Finset.sum_eq_zero fun d _ => ?_]
        · rw [ite_eq_right (by simp only [hB, hD] at *; omega)]
        by_cases hcd : (lt.schedule.sector C.lay).lay n c d = 0
        · rw [hcd, zero_mul]
        · rcases MidSchedule.lay_ne_zero lt.isLive hcd with rfl | hd
          · rw [ite_eq_right (by simp only [hB, hD] at *; omega), mul_zero]
          · rw [ite_eq_right (by simp only [hB, hD] at *; omega), mul_zero]
      · simp_rw [MidSchedule.lay_apply_of_not_step_left lt.isLive hc, Matrix.one_apply]
        rw [Finset.sum_eq_single c (fun x _ hx => by simp [Ne.symm hx]) (by simp)]
        simp
    rw [hsum, hd0, add_zero, add_assoc, lt.dataErr_frameEmbed]
    congr 1
    rcases lt_trichotomy (n + 1) (lt.schedule.birth c) with hb | hb | hb
    · rw [ite_eq_left (by simp only [hB, hD] at *; omega), ite_eq_right (by simp only [hB, hD] at *; omega), ite_eq_left hb, zero_add]
    · rw [ite_eq_left (by simp only [hB, hD] at *; omega), ite_eq_left hb, ite_eq_right (by simp only [hB, hD] at *; omega), add_zero]
    · rw [ite_eq_right (by simp only [hB, hD] at *; omega), ite_eq_right (by simp only [hB, hD] at *; omega), ite_eq_right (by simp only [hB, hD] at *; omega), add_zero]

/-- The transversal measurement of a measured block in the physical flips of a frame
configuration of `C`: the errors of the frame configuration of the schedule right after the last
round of the block. (2406.17653 SI, frame variables) -/
theorem rho_physFlip_frameEmbed_inr (g : C.sector.Frame → F2) {c : Fin B × Bool}
    (hm : C.sector.measBlk c = true) (q : ι) :
    C.rho (C.physFlip (C.sector.frameEmbed g)) (.inr (c, q)) =
      (lt.schedule.sector C.lay).xErr (lt.schedule.frameEmbed g) (lt.schedule.death c + 1) c q := by
  rw [C.rho_physFlip_inr _ (c, q) hm]
  have hdT : lt.schedule.death c ≤ C.T := lt.death_le c.1
  have hbd : lt.schedule.birth c ≤ lt.schedule.death c := lt.birth_le_death c.1
  change C.sector.xErr _ (C.T + 1) c q = _
  rw [lt.xErr_frameEmbed, ite_eq_right (by omega), add_zero]
  have h := MidSchedule.xErr_mask_frozen lt.isLive (lt.schedule.frameEmbed g) c
    (C.T - lt.schedule.death c)
  rw [show lt.schedule.death c + 1 + (C.T - lt.schedule.death c) = C.T + 1 by omega,
    MidSchedule.mask_frameEmbed] at h
  exact congrFun h q

/-- **The outputs of a frame configuration of the sector model are those of a physical frame
configuration** (Zhou et al., arXiv:2406.17653v2, SI, frame variables): the outputs of stage `τ`
flipped by the frame configuration `g` of the schedule are those flipped in `C` by the frame
configuration `g` of its sector, which are the flips of the `Z`-type stabilizer `frameW g` of the
input (`AFT.JointCircuit.lflip_frame`). -/
theorem outLinAt_frame (τ : ℕ) (g : C.sector.Frame → F2) :
    lt.schedule.outLinAt τ (C.rho (C.physFlip (C.sector.frameEmbed g))) =
      lt.schedule.outLinAt τ (lt.schedule.faultFunAt C.lay τ (lt.schedule.frameEmbed g)) := by
  funext o
  show (if lt.schedule.measBlk o.1 = true ∧ lt.schedule.death o.1 ≤ τ then
      ∑ q, lt.schedule.logical o.2 q * C.rho (C.physFlip (C.sector.frameEmbed g)) (.inr (o.1, q))
      else 0) = (if lt.schedule.measBlk o.1 = true ∧ lt.schedule.death o.1 ≤ τ then
      ∑ q, lt.schedule.logical o.2 q *
        lt.schedule.faultFunAt C.lay τ (lt.schedule.frameEmbed g) (.inr (o.1, q)) else 0)
  split_ifs with h
  · refine Finset.sum_congr rfl fun q _ => ?_
    rw [lt.rho_physFlip_frameEmbed_inr g h.1 q]
    simp only [MidSchedule.faultFunAt, Sum.elim_inr, ite_eq_left h.2, MidSchedule.mask_frameEmbed]
  · rfl

end Lifetimes

end JointCircuit

end AFT
