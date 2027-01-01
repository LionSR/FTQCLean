/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AlgorithmicFT.Adaptive.MidSurface
import FTQCLean.FT.AlgorithmicFT.Decoder.Skeleton

/-!
# Mid-circuit logical measurements in the Born-rule record model

Zhou et al., arXiv:2406.17653v2, SI Definition *decoding strategy*, SI Theorem 10 and SI Lemma
*transversal*: blocks are measured transversally while other blocks continue, and fresh blocks
are prepared later. `FT/AlgorithmicFT/Adaptive/MidCircuit.lean` treats such a circuit in the frame
(sector) record model. Here the record model is derived from the stabilizer simulation of a physical
circuit, as `FT/AlgorithmicFT/Fold/Joint.lean` does for circuits measured at the end.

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
`docs/paper-gaps/zhou24_aft_adaptivity.tex` and `docs/paper-gaps/zhou24_aft_frame_model.tex`.
The adaptive program of `AFT.MidSchedule.MidProgram` is not covered here: its branches are
still laws of the frame record model (`AFT.SurfaceMidProgram.tvDist_le`).
-/

open Finset Matrix
open ComposableFT (tvDist)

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
  change (if lt.schedule.measBlk o.1 = true ∧ lt.schedule.death o.1 ≤ τ then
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
    · rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left hb, zero_add]
    · rw [ite_eq_left (by omega), ite_eq_left hb, ite_eq_right (by omega), add_zero]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), add_zero]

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
  change (if lt.schedule.measBlk o.1 = true ∧ lt.schedule.death o.1 ≤ τ then
      ∑ q, lt.schedule.logical o.2 q * C.rho (C.physFlip (C.sector.frameEmbed g)) (.inr (o.1, q))
      else 0) = (if lt.schedule.measBlk o.1 = true ∧ lt.schedule.death o.1 ≤ τ then
      ∑ q, lt.schedule.logical o.2 q *
        lt.schedule.faultFunAt C.lay τ (lt.schedule.frameEmbed g) (.inr (o.1, q)) else 0)
  split_ifs with h
  · refine Finset.sum_congr rfl fun q _ => ?_
    rw [lt.rho_physFlip_frameEmbed_inr g h.1 q]
    simp only [MidSchedule.faultFunAt, Sum.elim_inr, ite_eq_left h.2, MidSchedule.mask_frameEmbed]
  · rfl

/-! ### The staged decoder of the physical circuit -/

/-- **The record of the schedule read off the Born-rule record of the physical circuit**
(2406.17653 SI §B): the round outcomes, and the transversal measurement of every block in the
coordinates of its virtual block. -/
noncomputable def recMat : Matrix lt.schedule.Meas (Fin (FOp.nMeas (LOp.circ lt.ops))) F2 :=
  LOp.lmat lt.ops fun m ℓ => C.rho (Pi.single ℓ 1) m

theorem recMat_mulVec (v : Fin (FOp.nMeas (LOp.circ lt.ops)) → F2) :
    lt.recMat *ᵥ v = C.rho (LOp.push lt.ops v) := by
  funext m
  rw [recMat, LOp.lmat_mulVec]
  exact (linearMap_eq_dotProduct (LinearMap.proj m ∘ₗ C.rho) _).symm

/-- The record flips of a fault configuration of the physical circuit, read by the schedule.
(2406.17653 SI §B) -/
theorem recMat_fault (f : C.Mech → F2) :
    lt.recMat *ᵥ (LinearMap.toMatrix' (FOp.faultLin (LOp.circ lt.ops)) *ᵥ f) =
      C.rho (C.physFlip (lt.schedule.mask f)) := by
  rw [recMat_mulVec, LinearMap.toMatrix'_mulVec]
  exact congrArg C.rho (lt.push_faultFlip_ops f)

/-- The detector matrix of stage `τ`. (2406.17653 SI Definition *decoding strategy*) -/
noncomputable abbrev detMat (τ : ℕ) : Matrix lt.schedule.Det lt.schedule.Meas F2 :=
  LinearMap.toMatrix' (lt.schedule.detLinAt C.lay τ)

/-- The output matrix of stage `τ` for the logical outcomes `sel`. (2406.17653 SI Definition
*decoding strategy*) -/
noncomputable abbrev outMat {N : ℕ} (sel : Fin N → (Fin B × Bool) × Lg) (τ : ℕ) :
    Matrix (Fin N) lt.schedule.Meas F2 :=
  (LinearMap.toMatrix' (lt.schedule.outLinAt τ)).submatrix sel id

theorem outMat_mulVec {N : ℕ} (sel : Fin N → (Fin B × Bool) × Lg) (τ : ℕ)
    (z : lt.schedule.Meas → F2) :
    lt.outMat sel τ *ᵥ z = fun i => lt.schedule.outLinAt τ z (sel i) := by
  funext i
  exact congrFun (LinearMap.toMatrix'_mulVec (lt.schedule.outLinAt τ) z) (sel i)

/-- An output measured by stage `τ` is read at stage `τ` as at the end. (2406.17653 SI
Definition *decoding strategy*) -/
theorem outLinAt_of_le {τ : ℕ} (z : lt.schedule.Meas → F2) {o : (Fin B × Bool) × Lg}
    (h : lt.schedule.death o.1 ≤ τ) :
    lt.schedule.outLinAt τ z o = lt.schedule.outLinAt C.T z o := by
  have hT : lt.schedule.death o.1 ≤ C.T := lt.death_le o.1.1
  change (if lt.schedule.measBlk o.1 = true ∧ lt.schedule.death o.1 ≤ τ then
      ∑ q, lt.schedule.logical o.2 q * z (.inr (o.1, q)) else 0) =
    (if lt.schedule.measBlk o.1 = true ∧ lt.schedule.death o.1 ≤ C.T then
      ∑ q, lt.schedule.logical o.2 q * z (.inr (o.1, q)) else 0)
  by_cases hm : lt.schedule.measBlk o.1 = true
  · rw [ite_eq_left ⟨hm, h⟩, ite_eq_left ⟨hm, hT⟩]
  · rw [ite_eq_right fun h' => hm h'.1, ite_eq_right fun h' => hm h'.1]

/-- The detectors of stage `τ` vanish on the fault-free records of positive Born-rule
probability. (2406.17653 SI §B) -/
theorem detMat_mulVec_eq_zero (hdet : C.DetOK) (τ : ℕ)
    (v : Fin (FOp.nMeas (LOp.circ lt.ops)) → F2)
    (hv : FOp.probR 0 (LOp.circ lt.ops) (LOp.zeroStab (Fin B × ι)) v ≠ 0) :
    lt.detMat τ *ᵥ (lt.recMat *ᵥ v) = 0 := by
  rw [lt.recMat_mulVec, LinearMap.toMatrix'_mulVec]
  exact lt.detLinAt_eq_zero hdet τ v hv

theorem detFull_ok (hdet : C.DetOK) (v : Fin (FOp.nMeas (LOp.circ lt.ops)) → F2)
    (hv : FOp.probR 0 (LOp.circ lt.ops) (LOp.zeroStab (Fin B × ι)) v ≠ 0) :
    (lt.detMat C.T * lt.recMat) *ᵥ v = 0 := by
  rw [← mulVec_mulVec]
  exact lt.detMat_mulVec_eq_zero hdet C.T v hv

variable (L : FOp.StabLaw (LOp.circ lt.ops) (LOp.zeroStab (Fin B × ι))) (hdet : C.DetOK)
  {N : ℕ} (sel : Fin N → (Fin B × Bool) × Lg)

/-- **The Born-rule record model of the physical circuit** (Zhou et al., arXiv:2406.17653v2, SI
§B): reference record, frame flips and fault flips of the stabilizer simulation, the detectors
of the schedule and the logical outcomes `sel`. -/
noncomputable def model :
    RecordModel (Fin (FOp.nMeas (LOp.circ lt.ops))) (Fin L.k) lt.schedule.Det (Fin N) C.Mech :=
  L.recordModel (lt.detMat C.T * lt.recMat) (lt.detFull_ok hdet) (lt.outMat sel C.T * lt.recMat)

/-- **The Born-rule model of stage `τ`** (Zhou et al., arXiv:2406.17653v2, SI Definition
*decoding strategy*): the record of the schedule read off the Born-rule record, with the
detectors and the outputs of stage `τ`. -/
noncomputable def stage (τ : ℕ) :
    RecordModel lt.schedule.Meas (Fin L.k) lt.schedule.Det (Fin N) C.Mech :=
  L.stageModel (lt.detMat C.T * lt.recMat) (lt.detFull_ok hdet) (lt.outMat sel C.T * lt.recMat)
    lt.recMat (lt.detMat τ) (lt.detMat_mulVec_eq_zero hdet τ) (lt.outMat sel τ)

theorem stage_fault (τ : ℕ) (f : C.Mech → F2) :
    (lt.stage L hdet sel τ).fault *ᵥ f = C.rho (C.physFlip (lt.schedule.mask f)) := by
  change (lt.recMat * LinearMap.toMatrix' (FOp.faultLin (LOp.circ lt.ops))) *ᵥ f = _
  rw [← mulVec_mulVec, lt.recMat_fault]

/-- **A logical fault configuration of the Born-rule stage problem is logical in the sector
model of the stage** (Zhou et al., arXiv:2406.17653v2, SI Lemma *logical_error_weight*): the
detectors and outputs flipped are those of the sector model (`detLinAt_physFlip`,
`outLinAt_physFlip`), and a frame image of the sector model is a frame image of the Born-rule
record (`outLinAt_frame`). -/
theorem stage_isLogical (τ : ℕ) (f : C.Mech → F2)
    (hf : (lt.stage L hdet sel τ).problem.IsLogical f) :
    ((lt.schedule.recordModelAt C.lay lt.isLive τ).selectOut sel).problem.IsLogical f := by
  rw [RecordModel.problem_isLogical_iff, lt.stage_fault] at hf
  obtain ⟨hdz, hnl⟩ := hf
  rw [RecordModel.problem_isLogical_iff]
  refine ⟨?_, fun ⟨g, hg⟩ => hnl ?_⟩
  · change LinearMap.toMatrix' (lt.schedule.detLinAt C.lay τ) *ᵥ
      (LinearMap.toMatrix' (lt.schedule.faultLinAt C.lay τ) *ᵥ f) = 0
    rw [LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec]
    change lt.schedule.detLinAt C.lay τ (lt.schedule.faultFunAt C.lay τ f) = 0
    rw [← lt.detLinAt_physFlip]
    change lt.detMat τ *ᵥ _ = 0 at hdz
    rwa [LinearMap.toMatrix'_mulVec] at hdz
  · obtain ⟨g', hg'⟩ := L.exists_frame_eq_flipVec LOp.isStabState_zeroStab.1
      (LOp.ofZ_mem_zeroStab (C.frameW g))
    refine ⟨g', ?_⟩
    rw [RecordModel.frameLogical, ← mulVec_mulVec] at hg
    change lt.outMat sel τ *ᵥ (LinearMap.toMatrix' (lt.schedule.faultLinAt C.lay τ ∘ₗ
      lt.schedule.frameEmbed) *ᵥ g) = lt.outMat sel τ *ᵥ
        (LinearMap.toMatrix' (lt.schedule.faultLinAt C.lay τ) *ᵥ f) at hg
    rw [LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec, lt.outMat_mulVec,
      lt.outMat_mulVec] at hg
    change (lt.outMat sel τ * (lt.recMat * L.frame)) *ᵥ g' =
      lt.outMat sel τ *ᵥ C.rho (C.physFlip (lt.schedule.mask f))
    rw [← mulVec_mulVec, ← mulVec_mulVec, hg', lt.recMat_mulVec, lt.push_flipVec_ops,
      C.lflip_frame, C.lflip_ops, lt.outMat_mulVec, lt.outMat_mulVec, lt.outLinAt_frame,
      lt.outLinAt_physFlip]
    exact hg

/-- The check matrix of the Born-rule stage problem is that of the sector model of the stage.
(2406.17653 SI §B) -/
theorem stage_H_eq (τ : ℕ) :
    (lt.stage L hdet sel τ).problem.H =
      (lt.schedule.recordModelAt C.lay lt.isLive τ).problem.H := by
  ext d μ
  have h1 : ((lt.stage L hdet sel τ).det *ᵥ ((lt.stage L hdet sel τ).fault *ᵥ Pi.single μ 1)) d =
      ((lt.schedule.recordModelAt C.lay lt.isLive τ).det *ᵥ
        ((lt.schedule.recordModelAt C.lay lt.isLive τ).fault *ᵥ Pi.single μ 1)) d := by
    rw [lt.stage_fault]
    change (LinearMap.toMatrix' (lt.schedule.detLinAt C.lay τ) *ᵥ _) d =
      (LinearMap.toMatrix' (lt.schedule.detLinAt C.lay τ) *ᵥ
        (LinearMap.toMatrix' (lt.schedule.faultLinAt C.lay τ) *ᵥ _)) d
    rw [LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec,
      lt.detLinAt_physFlip]
    rfl
  rw [← RecordModel.problem_H_mulVec, ← RecordModel.problem_H_mulVec, mulVec_single_one,
    mulVec_single_one] at h1
  exact h1

/-- The non-adaptive program of the schedule with the logical outcomes `sel`, listed in the
order of their measurement times. (2406.17653 SI Definition *decoding strategy*) -/
def program (hmono : Monotone fun i => lt.schedule.death (sel i).1) :
    MidSchedule.MidProgram lt.schedule N where
  sel := sel
  death_mono := hmono
  lay _ := C.lay
  live _ := lt.isLive
  causal _ _ _ _ := rfl

variable {sel} in
open scoped Classical in
/-- **Zhou et al., arXiv:2406.17653v2, SI Theorem 10 with the staged decoder (SI Definition
*decoding strategy*), for the Born-rule law of a non-adaptive circuit with mid-circuit logical
measurements and fresh blocks** (`t = 1`, SI Lemma *transversal* and Lemma *trivial_action*, SI
Lemma *decoding_graph_degree*). Let `C` be a joint-frame circuit with deterministic detectors
(`hdet`) on a code of distance `d` for the linearly independent logical representatives `zLog`,
with checks of row weight `≤ r` and column weight `≤ c` and layers of row and column weight
`≤ a`, and let `lt` be lifetimes of its blocks. The physical circuit `lt.ops` is `C.ops` without
the fault locations outside the lifetimes. The logical outcomes `sel`, `N` of them, are listed
in the order of their measurement times; stage `j` is decoded at the measurement time of outcome
`j - 1` with the detectors and outputs measured by then, read off the Born-rule record (`recMat`),
by a minimum-weight decoder of its Born-rule stage problem. Then for reliable parities `W` and
local stochastic noise of rate `p < (121/144) p₀`, `p₀ = zhouThreshold (max c (a + 1)) (r + a)`,
the Born-rule law of the committed readout (`none` for an abort) is within
`(N + 1) · |faults| / (4 e c' r') · (p/p₀)^{d/2}` of the Born-rule law of the ideal readout of the
fault-free physical circuit, in total variation. No hypothesis on the stage problems remains:
their distance and degree are those of the sector model of the stage (`stage_isLogical`,
`stage_H_eq`).

**Scope restriction (non-adaptive circuits, deferred idle measurement, noise model):** the
circuit is fixed (no feed-forward); the transversal measurement of a block is performed at the
end of the circuit, the block being idle and noiseless after its measurement time, and a fresh
block is prepared at the start and is idle and noiseless before its first round; single-qubit
faults between layers, pivot readout errors and ideal syndrome extraction. See
`docs/paper-gaps/zhou24_aft_adaptivity.tex` and `docs/paper-gaps/zhou24_aft_frame_model.tex`. -/
theorem tvDist_commit_born_le (hmono : Monotone fun i => lt.schedule.death (sel i).1) {r₀ : ℕ}
    (W : Fin r₀ → Fin N → F2) (hW : ∀ i, W i ᵥ* (lt.model L hdet sel).frameLogical = 0)
    {d r c a : ℕ} (hd : 0 < d) (ha : 1 ≤ a) (hrow : C.H.RowWeightLe r)
    (hcol : C.H.ColWeightLe c) (hlr : ∀ n, (C.lay n).RowWeightLe a)
    (hlc : ∀ n, (C.lay n).ColWeightLe a)
    (hdist : ∀ x : ι → F2, C.H *ᵥ x = 0 → ∀ ℓ, C.zLog ℓ ⬝ᵥ x ≠ 0 → d ≤ hammingNorm x)
    (hind : LinearIndependent F2 fun ℓ => C.zLog ℓ)
    (dec : ∀ j, Decoder (lt.stage L hdet sel ((lt.program sel hmono).horizon j)).problem)
    (hdec : ∀ j ≤ N, (dec j).IsMinWeight) {w : Finset C.Mech → ℝ} {p : ℝ}
    (hw : IsLocalStochastic w (fun _ => p)) (hp0 : 0 ≤ p)
    (hp : p < (121 / 144 : ℝ) * zhouThreshold (max c (a + 1)) (r + a)) :
    tvDist
        (FOp.bornPushLaw (LOp.circ lt.ops) (LOp.zeroStab (Fin B × ι)) w F2.indicator fun v =>
          committedReadout (lt.model L hdet sel).frameLogical W fun j =>
            (lt.stage L hdet sel ((lt.program sel hmono).horizon j)).decodedOut
              (dec j).decode (lt.recMat *ᵥ v))
        (FOp.bornPushLaw (LOp.circ lt.ops) (LOp.zeroStab (Fin B × ι)) w (fun _ => 0) fun v =>
          idealReadout W ((lt.outMat sel C.T * lt.recMat) *ᵥ v)) ≤
      (N + 1) * ((Fintype.card C.Mech : ℝ) /
          (4 * Real.exp 1 * ((max c (a + 1) : ℕ) : ℝ) * ((r + a : ℕ) : ℝ)) *
        (p / zhouThreshold (max c (a + 1)) (r + a)) ^ ((d : ℝ) / 2)) := by
  have hout : ∀ j ≤ N, ∀ z, AgreeBelow j
      (lt.outMat sel ((lt.program sel hmono).horizon j) *ᵥ (lt.recMat *ᵥ z))
      ((lt.outMat sel C.T * lt.recMat) *ᵥ z) := fun j hj z i hi => by
    rw [← mulVec_mulVec, lt.outMat_mulVec, lt.outMat_mulVec]
    exact lt.outLinAt_of_le _ ((lt.program sel hmono).death_le_horizon hj i hi)
  have h := L.tvDist_commit_born_le_zhou (lt.detMat C.T * lt.recMat) (lt.detFull_ok hdet)
    (lt.outMat sel C.T * lt.recMat) W hW (fun _ => lt.recMat)
    (fun j => lt.detMat ((lt.program sel hmono).horizon j))
    (fun j => lt.detMat_mulVec_eq_zero hdet _)
    (fun j => lt.outMat sel ((lt.program sel hmono).horizon j)) hout
    (t := 1) (c := max c (a + 1)) (r := r + a) (le_max_of_le_right (by omega)) (by omega) hd
    one_pos
    (fun j _ f hf => MidSchedule.dist_spread_at lt.isLive _ hdist hind f
      (RecordModel.isLogical_of_selectOut _ sel (lt.stage_isLogical L hdet sel _ f hf)))
    (fun j _ μ => by
      have h := (lt.stage L hdet sel ((lt.program sel hmono).horizon j)).problem.degree_adjGraph_le
        (r := r + 1 + a) (c := max c (a + 1)) (fun k => ?_) (fun i => ?_) μ
      · refine le_trans ?_ (show (r + a) * max c (a + 1) ≤ 48 * max c (a + 1) * (r + a) by
          nlinarith [Nat.zero_le ((r + a) * max c (a + 1))])
        rw [show r + a = r + 1 + a - 1 by omega]
        convert h using 2
        ext x
        rw [SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
        rfl
      · rw [lt.stage_H_eq]
        exact MidSchedule.hammingNorm_row_le_at lt.isLive _ ha hrow hlr k
      · rw [lt.stage_H_eq]
        exact MidSchedule.hammingNorm_col_le_at lt.isLive _ ha hcol hlc i)
    dec hdec hw hp0 hp
  rw [show ((d + 1 - 1) / 1 : ℕ) = d by simp] at h
  exact h

end Lifetimes

end JointCircuit

namespace FoldCode

variable {B : ℕ}

/-- **Lifetimes of a surface-code circuit** (Zhou et al., arXiv:2406.17653v2, SI Definition
*decoding strategy*, surface-code realization): preparation and measurement times of the blocks
such that every layer acts on blocks alive across it. -/
def surfaceLifetimes (m : ℕ) (ls : List (JLayer B)) (pb xb : Fin B → Bool)
    (birth death : Fin B → ℕ) (hbd : ∀ b, birth b ≤ death b) (hdT : ∀ b, death b ≤ ls.length)
    (hlive : ∀ (n : Fin ls.length), ∀ b ∈ (ls.get n).blocks, birth b ≤ n ∧ (n : ℕ) < death b) :
    ((surfaceFoldCode m).circuit ls pb xb).Lifetimes where
  birth := birth
  death := death
  birth_le_death := hbd
  death_le := hdT
  live n v w hvw := by
    obtain ⟨h1, h2⟩ := (ls.get n).mem_blocks_of_lay_ne hvw
    exact ⟨hlive n _ h1, hlive n _ h2⟩

open scoped Classical in
/-- **Zhou et al., arXiv:2406.17653v2, SI Theorems 10 and 11 with the staged decoder, for the
Born-rule law of a surface-code circuit with mid-circuit logical measurements and fresh blocks**
(`d = m + 1`, checks of row weight `4` and column weight `2`, layers of row and column weight
`2`): for a sequence of transversal `CNOT`, fold `H` and fold `S` layers with lifetimes of the
blocks, logical outcomes `sel` in the order of their measurement times, reliable parities `W`,
minimum-weight decoders of the Born-rule stage problems and local stochastic noise of rate
`0 ≤ p ≤ 3.8 · 10⁻⁸`, the Born-rule law of the committed readout of the physical circuit
(`none` for an abort) is within `(N + 1) · |faults| / (72 e) · (p/p₀)^{(m+1)/2}`,
`p₀ = zhouThreshold 3 6`, of the Born-rule law of its ideal readout. No layer or stage
hypothesis remains.

**Scope restriction (non-adaptive circuits, deferred idle measurement, noise model):** as for
`AFT.JointCircuit.Lifetimes.tvDist_commit_born_le`. See
`docs/paper-gaps/zhou24_aft_adaptivity.tex` and `docs/paper-gaps/zhou24_aft_frame_model.tex`. -/
theorem surface_mid_tvDist_commit_born_le (m : ℕ) (ls : List (JLayer B)) (pb xb : Fin B → Bool)
    (lt : ((surfaceFoldCode m).circuit ls pb xb).Lifetimes)
    (L : FOp.StabLaw (LOp.circ lt.ops) (LOp.zeroStab (Fin B × SurfaceQubit m))) {N r₀ : ℕ}
    (sel : Fin N → (Fin B × Bool) × Unit)
    (hmono : Monotone fun i => lt.schedule.death (sel i).1) (W : Fin r₀ → Fin N → F2)
    (hW : ∀ i, W i ᵥ* (lt.model L (surface_detOK m ls pb xb) sel).frameLogical = 0)
    (dec : ∀ j, Decoder (lt.stage L (surface_detOK m ls pb xb) sel
      ((lt.program sel hmono).horizon j)).problem)
    (hdec : ∀ j ≤ N, (dec j).IsMinWeight)
    {w : Finset ((surfaceFoldCode m).circuit ls pb xb).Mech → ℝ} {p : ℝ}
    (hw : IsLocalStochastic w (fun _ => p)) (hp0 : 0 ≤ p) (hp : p ≤ 38 / 10 ^ 9) :
    tvDist
        (FOp.bornPushLaw (LOp.circ lt.ops) (LOp.zeroStab (Fin B × SurfaceQubit m)) w
          F2.indicator fun v =>
            committedReadout (lt.model L (surface_detOK m ls pb xb) sel).frameLogical W
              fun j => (lt.stage L (surface_detOK m ls pb xb) sel
                ((lt.program sel hmono).horizon j)).decodedOut (dec j).decode (lt.recMat *ᵥ v))
        (FOp.bornPushLaw (LOp.circ lt.ops) (LOp.zeroStab (Fin B × SurfaceQubit m)) w
          (fun _ => 0) fun v => idealReadout W ((lt.outMat sel ls.length * lt.recMat) *ᵥ v)) ≤
      (N + 1) * ((Fintype.card ((surfaceFoldCode m).circuit ls pb xb).Mech : ℝ) /
          (72 * Real.exp 1) * (p / zhouThreshold 3 6) ^ (((m + 1 : ℕ) : ℝ) / 2)) := by
  have hp' : p < (121 / 144 : ℝ) * zhouThreshold (max 2 (2 + 1)) (4 + 2) :=
    hp.trans_lt lt_zhouThreshold_three_six
  have h := lt.tvDist_commit_born_le L (surface_detOK m ls pb xb) hmono W hW
    (d := m + 1) (r := 4) (c := 2) (a := 2) (Nat.succ_pos m) (by norm_num)
    (rowWeightLe_surfaceCodeHZ m) (colWeightLe_surfaceCodeHZ m) circuit_rowWeightLe
    circuit_colWeightLe
    (fun x hx _ hl => surfaceCode_xDistance_of_zLog_dotProduct_ne_zero m hx hl)
    (linearIndependent_unit (surfaceCodeZLog_ne_zero m)) dec hdec hw hp0 hp'
  have hc : (4 * Real.exp 1 * ((max 2 (2 + 1) : ℕ) : ℝ) * ((4 + 2 : ℕ) : ℝ)) =
      72 * Real.exp 1 := by
    norm_num; ring
  rw [hc] at h
  exact h

end FoldCode

end AFT
