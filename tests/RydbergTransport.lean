/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Zoo.Iceberg
import FTQCLean.Machine.Transport.Pricing.Attempt
import FTQCLean.Machine.Transport.Pricing.BasisCost
import FTQCLean.Machine.Transport.Array.CZLimit
import FTQCLean.Machine.Transport.CodeTests.CheckCost
import FTQCLean.Machine.Transport.Array.DistanceReadout
import FTQCLean.Machine.Transport.Adaptive.FeedbackReadout
import FTQCLean.Machine.Transport.Pricing.FilterCost
import FTQCLean.Machine.Transport.Dephasing.FixedCount
import FTQCLean.Machine.Transport.Adaptive.InstrumentExtraction
import FTQCLean.Machine.Transport.Adaptive.InstrumentGate
import FTQCLean.Machine.Transport.Adaptive.InstrumentRecovery
import FTQCLean.Machine.Transport.Adaptive.InstrumentSparse
import FTQCLean.Machine.Transport.Pricing.JointRecovery
import FTQCLean.Machine.Transport.Adaptive.Latency
import FTQCLean.Machine.Transport.Pricing.MeanReadout
import FTQCLean.Machine.Transport.Dephasing.MarginalReadout
import FTQCLean.Machine.Transport.Dephasing.SharedFlags
import FTQCLean.Machine.Transport.Adaptive.ProtocolLaw
import FTQCLean.Machine.Transport.Timing.PulseReadout
import FTQCLean.Machine.Transport.Timing.SparseReadout
import FTQCLean.Machine.Transport.Trial.Readout
import FTQCLean.Machine.Transport.Network.WireVolume

/-! # Two pulses, two translated atoms and one cut -/

open AtomArray AtomArray.Transport AtomArray.Transport.PhaseNoise
open Finset Real

namespace RydbergTransportRegression

private abbrev A := Fin 4

private def params : Params where
  rGate2 := 1
  rSafe2 := 1
  minSep := 1
  tMove := 1
  tRydberg := 1
  tRaman := 1
  tMeasure := 1

private def start : Conf A :=
  ⟨![(0, 0), (1, 0), (4, 0), (5, 0)], fun _ => .entangle⟩

private def finish : A → Point := ![(0, 0), (1, 0), (5, 0), (6, 0)]
private def pulse : Op A := .rydberg [(0, 1), (2, 3)]
private def ops : List (Op A) := [pulse, .move finish 7, pulse, .wait 4]
private def left : Fin 2 ↪ A := ⟨![0, 1], by decide +kernel⟩
private def right : Fin 2 ↪ A := ⟨![2, 3], by decide +kernel⟩

example : (Schedule.run (AtomArray.Machine params A) start ops).isSome := by decide +kernel

-- The input and output each contribute two live intervals and the bulk contributes four.
example : wireIntervals left right [] ops [] = 8 := by decide +kernel

-- Eight paired endpoints, including the downstream pair after a move.
-- One predictable letter must reproduce a posterior choice of center
-- on the entire schedule, for every survival pattern and every range.
open Feedback in
example (w : Point) :
    ∃ V ∈ CenterLetter.catalog 2 8 1, ∀ (D : ℝ) (R : List (MaskedLayer A)),
      surplus params D
        (centerDensity 2 (CenterLetter.decode V (launchLog params start ops))) start ops R =
      surplus params D (centerDensity 2 {w}) start ops R := by
  have hs : (Schedule.run (AtomArray.Machine params A) start ops).isSome := by decide +kernel
  obtain ⟨tr, hr⟩ := Option.isSome_iff_exists.mp hs
  have hM : (launchLog params start ops).length ≤ 8 := by
    rw [length_launchLog hr]
    decide +kernel
  obtain ⟨V, hv, he⟩ := CenterLetter.encode 2 hM {w}
  exact ⟨V, CenterLetter.mem_catalog.mpr (by simpa using hv), surplus_congr hr he⟩

-- Width four is sharp for the smallest nontrivial member of the iceberg family.
example : survivingDemand 4 (Zoo.Iceberg.code 2).numLogical
    (Zoo.Iceberg.code 2).distance.toNat 4 0 = 4 := by
  rw [Zoo.Iceberg.numLogical_code (m := 2) (by decide), Zoo.Iceberg.distance_code (m := 2) le_rfl]
  decide +kernel

private def cut : Finset Point := {(0, 0), (1, 0), (4, 0)}

private theorem pulse_sites : coupled pulse = {0, 1, 2, 3} := by decide +kernel

-- Exactly one contact crosses. The other crossing is the wire from x=4 to x=5.
example {T : ℝ} (hT : 0 < T) :
    (SiteLaw.movingOnly A hT).networkProduct params start
      (fun e => 2 ^ crosses cut e) ops = 2 * (1 + exp (-(7 / T))) := by
  have hps (p : A → Point) : contacts p pulse = [(p 0, p 1), (p 2, p 3)] := rfl
  simp [ops, SiteLaw.networkProduct, pulse_sites, SiteLaw.linkFactor, SiteLaw.survival,
    SiteLaw.openTo, nextContact, cut, crosses, hps]
  simp [SiteLaw.movingOnly, pulse, coupled, contacts, AtomArray.Machine, start, finish]
  norm_num

-- With no contacts, even an arbitrary word of moves, measurements and local
-- gates followed by a Pauli frame can put at most half the mass on [[4,2,2]].
example {T : ℝ} (hT : 0 < T) (σ : List (Op A)) {tr : Trace (AtomArray.Machine params A)}
    (hr : Schedule.run (AtomArray.Machine params A) start σ = some tr)
    (hm : MovesWithin params start σ 1 (fun t => 2 * t ^ 1)) (hz : (σ.map czCount).sum = 0)
    (g f : A ↪ A) (a : A → F2) (F : List F2 → Outside f → Pauli A) (x : A → F2) :
    evolve (SiteLaw.movingOnly A hT).independent params start σ
      (errorTest (Zoo.Iceberg.code 2) 0 g f a F x) ≤ 1 / 2 := by
  have hk := Zoo.Iceberg.numLogical_code (m := 2) (by decide)
  have hd : (Zoo.Iceberg.code 2).DistGE 2 :=
    StabCode.le_distance_iff.mp (by rw [Zoo.Iceberg.distance_code (m := 2) le_rfl]; simp)
  obtain ⟨G, hG⟩ := (Zoo.Iceberg.code 2).exists_isBasis
  have hw : ∀ i, (G i).support.card ≤ 4 := fun i =>
    (card_le_univ _).trans (by rw [Fintype.card_fin])
  have H := ((SiteLaw.movingOnly A hT).independentSplit params).spatial_deficit (f := f)
    ((SiteLaw.movingOnly_exposes hT).power_bounded hT hm (by decide) (by decide))
    (by unfold coherentLength; positivity) hr (by decide +kernel) (by decide)
    hd le_rfl (by rw [hk]; decide) hG.isGeneratedBy hw (y := 0) le_rfl
    (by simp [spatialCost, hz])
  rw [hk, Fintype.card_fin] at H
  norm_num [blockWidth, survivingDemand] at H
  simpa [exp_neg, exp_log (by norm_num : (0 : ℝ) < 2), one_div] using
    (H.ball hG.isGeneratedBy hw 0 g a F x).entropy zero_le_one le_rfl (by norm_num)

-- The pulse on the rejected branch is real and legal. Only histories
-- without it contribute to the joint score.
private def flagged : Feedback A Bool :=
  .act (.move finish 7) fun j _ =>
    if j 2 = 0 then .stop true else .act pulse fun _ _ => .stop false

private theorem flagged_legal {T : ℝ} (hT : 0 < T) :
    Feedback.Legal ((SiteLaw.movingOnly A hT).product.reference params)
      1 (fun t => 2 * t ^ 1) start flagged := by
  refine .act (by decide +kernel) (by unfold MoveLimit; decide +kernel) fun j a => ?_
  split
  · exact .stop ..
  exact .act (by decide +kernel) trivial (fun _ _ => .stop ..)

example {T : ℝ} (hT : 0 < T) {B : Type}
    (M : B → Pauli A) (hM : (Zoo.Iceberg.code 2).IsGeneratedBy M)
    (g : A ↪ A) (f : Bool → A ↪ A) (a : A → F2)
    (report : ∀ ω, List F2 → Outside (f ω) → B → F2)
    (F : ∀ ω, List F2 → Outside (f ω) → Pauli A) :
    Feedback.accepted ((SiteLaw.movingOnly A hT).product.reference params)
      start flagged (· = true) (Feedback.extractionTest M g f a report F) ≤ 1 / 2 := by
  have hk := Zoo.Iceberg.numLogical_code (m := 2) (by decide)
  have hd : (Zoo.Iceberg.code 2).DistGE 2 :=
    StabCode.le_distance_iff.mp (by rw [Zoo.Iceberg.distance_code (m := 2) le_rfl]; simp)
  have hw : ∀ i, (M i).support.card ≤ 4 := fun i =>
    (card_le_univ _).trans (by rw [Fintype.card_fin])
  have H : Feedback.Deficit ((SiteLaw.movingOnly A hT).product.reference params)
      start flagged (· = true) (Zoo.Iceberg.code 2) f 1 := by
    refine Feedback.few_cz (flagged_legal hT) (SiteLaw.movingOnly_exposes hT)
      (by decide) (fun i j => by simp [mul_add])
      (power_envelope (by decide) (by decide) hT)
      (by unfold coherentLength; positivity) (by decide +kernel) (by decide)
      hd (by rw [hk]; decide) hM hw (l := 1) (by decide) (by decide) f _ ?_
    intro ω σ R r hp hok
    cases hp with
    | act j _ tail =>
      dsimp only at tail
      split at tail
      · cases tail
        norm_num [hk, blockWidth, survivingDemand, czCount]
      cases tail with
      | act _ _ last => cases last; contradiction
  simpa [exp_neg, exp_log (by norm_num : (0 : ℝ) < 2), one_div] using
    H.extraction hM g a report F

-- Fluorescence of atom 3 determines whether to attempt a move or to
-- execute a pulse and reject. After the move, the public flag on atom
-- 2 decides whether to keep the new layout or return to the old one.
private def row : A → Point := ![(0, 0), (1, 0), (4, 0), (5, 100)]
private def shifted : A → Point := ![(0, 0), (1, 0), (5, 0), (6, 100)]
private def readStart : Conf A := ⟨row, params.zoneOf ∘ row⟩

private def probe : Feedback A (Option Bool) :=
  .act (.measure [3]) fun _ word =>
    if word = [0] then .act (.move shifted 7) fun j _ =>
      if j 2 = 0 then .stop (some true)
      else .act (.move row 7) fun _ _ => .stop (some false)
    else .act (.rydberg [(0, 1)]) fun _ _ => .stop none

private theorem probe_legal {T : ℝ} (hT : 0 < T) :
    Feedback.Legal ((SiteLaw.movingOnly A hT).product.reference params)
      1 (fun t => 2 * t ^ 1) readStart probe := by
  refine .act (by decide +kernel) trivial fun j a => ?_
  split
  · refine .act (by decide +kernel) (by unfold MoveLimit; decide +kernel) fun i b => ?_
    split
    · exact .stop ..
    exact .act (by decide +kernel) (by unfold MoveLimit; decide +kernel) (fun _ _ => .stop ..)
  exact .act (by decide +kernel) trivial (fun _ _ => .stop ..)

private theorem probe_gates {T : ℝ} (hT : 0 < T) (ω σ R r)
    (hp : Feedback.Path ((SiteLaw.movingOnly A hT).product.reference params)
      readStart probe ω σ R r) (ho : ω ≠ none) : (σ.map czCount).sum ≤ 0 := by
  cases hp with
  | act _ _ tail =>
    dsimp only at tail
    split at tail
    · cases tail with
      | act _ _ next =>
        dsimp only at next
        split at next
        · cases next; exact le_rfl
        cases next with
        | act _ _ last => cases last; exact le_rfl
    cases tail with
    | act _ _ last => cases last; contradiction

-- The over-budget pulse can be removed without changing the score
-- on the two accepted layouts. This is exact for every leaf test.
example {T : ℝ} (hT : 0 < T) (V : Feedback.LeafTest A (Option Bool)) :
    let K := (SiteLaw.movingOnly A hT).product.reference params
    Feedback.accepted K readStart (Feedback.cap none 0 probe) (· ≠ none) V =
      Feedback.accepted K readStart probe (· ≠ none) V := by
  intro K
  unfold Feedback.accepted
  refine Feedback.collect_cap _ _ _ (by simp) ?_
  intro ω σ R r hp hgt
  exact ite_eq_right fun ho => (not_lt.mpr (probe_gates hT ω σ R r hp ho)) hgt

-- The multiscale proof applies even though two final layouts are possible.
example {T : ℝ} (hT : 0 < T) (f : Option Bool → A ↪ A) :
    Feedback.Deficit ((SiteLaw.movingOnly A hT).product.reference params)
      readStart probe (· ≠ none) (Zoo.Iceberg.code 2) f (1 / 3) := by
  have hk := Zoo.Iceberg.numLogical_code (m := 2) (by decide)
  have hd : (Zoo.Iceberg.code 2).DistGE 2 :=
    StabCode.le_distance_iff.mp (by rw [Zoo.Iceberg.distance_code (m := 2) le_rfl]; simp)
  obtain ⟨G, hG⟩ := (Zoo.Iceberg.code 2).exists_isBasis
  have hw : ∀ i, (G i).support.card ≤ 4 := fun i =>
    (card_le_univ _).trans (by rw [Fintype.card_fin])
  have hh := Feedback.placement_deficit (f := f) (probe_legal hT) (SiteLaw.movingOnly_exposes hT)
    (by decide) (travel_power_add 2 (by decide)) (power_envelope (by decide) (by decide) hT)
    (by unfold coherentLength; positivity) (by decide +kernel) (by decide)
    hd le_rfl (by rw [hk]; decide) hG.isGeneratedBy hw (ok := (· ≠ none))
    (probe_gates hT) (t := 0) (y := 0) (by
      intro ω σ R r hp ho
      have hz := Nat.eq_zero_of_le_zero (probe_gates hT ω σ R r hp ho)
      simp [Feedback.weightedLaunches, hz])
  norm_num [Feedback.placementDeficit, Feedback.centerFactor, hk, survivingDemand, blockWidth] at hh
  exact hh

-- A rank-one event on atom 2 removes the wire from x=4 to x=5.
-- The local operation may measure and prepare in any basis.
-- Only the first contact crosses the cut.
private abbrev LocalBits := ManyBody.RegionConfig (fun _ : A => F2) ({2} : Finset A)

open Matrix ManyBody in
example (v : A → F2 → ℂ) (a b : LocalBits → ℂ) (κ : SiteLaw A) :
    let U := Clifford.cz (2 : A) 3 * Clifford.cz 0 1
    let z := place {2} (vecMulVec a b) *ᵥ (U *ᵥ QuantumCircuit.productVector v)
    cutRank (sites finish cut) (U *ᵥ z) ≤ 2 := by
  intro U z
  let K := κ.independentSplit params
  let L := [K.layer start pulse 0, K.layer start (.move finish 7) (Pi.single 2 1),
    K.layer start pulse 0, K.layer start (.wait 4) 0]
  have hg (ψ : (A → F2) → ℂ) : ContactRank 1 (matchingPairs pulse) ψ (U *ᵥ ψ) := by
    unfold U
    rw [← mulVec_mulVec]
    exact (ContactRank.cz (show (0 : A) ≠ 1 by decide) ψ).append
      (ContactRank.cz (show (2 : A) ≠ 3 by decide) _)
  have ht : Trajectory 1 (QuantumCircuit.productVector v) ops L (U *ᵥ z) := by
    unfold ops L
    refine .step (φ := U *ᵥ QuantumCircuit.productVector v) ⟨_, hg _, ?_⟩ ?_
    · rw [K.mask_eq]; exact .refl _
    refine .step (φ := z) ⟨_, ContactRank.sites_only (SiteStep.refl _) _, ?_⟩ ?_
    · rw [K.mask_eq]; exact .refresh _ (rank_vecMulVec_le ..) _
    refine .step (φ := U *ᵥ z) ⟨_, hg z, ?_⟩ ?_
    · rw [K.mask_eq]; exact .refl _
    refine .step (φ := U *ᵥ z) ⟨_, ContactRank.sites_only (SiteStep.refl _) _, ?_⟩ (.done _)
    rw [K.mask_eq]; exact .refl _
  have hc : crossings (wireNetwork params start ops L) cut = 1 := by
    simp only [ops, L, wireNetwork, crossings_append]
    simp only [crossings, sum_moveLinks,
      Fin.sum_univ_four, intactEnd, MaskedLayer.intactFuture_cons, K.mask_eq, K.emits]
    simp [contacts, pulseLinks, coupled, pulse, nextContact, MaskedLayer.intactFuture,
      AtomArray.Machine, start, finish, cut, crosses, FlatCircuit.interactions, emitRydberg]
    simp [K.mask_eq, K.emits, AtomArray.Machine, FlatCircuit.interactions]
  let T := Schedule.run (AtomArray.Machine params A) start ops
  have hs : T.isSome := by decide +kernel
  have hr : Schedule.run (AtomArray.Machine params A) start ops = some (T.get hs) :=
    (Option.some_get hs).symm
  have ha : Aligned params start ops L := by
    simp [Aligned, L, K.emits, ops]
    rfl
  have hh := ht.rank_le (by decide) hr ha (p := nextContact params start ops)
    (fun _ _ => rfl) cut
  rw [hc, mul_one, pow_one] at hh
  exact hh.trans ((Nat.mul_le_mul_left _ (pays_product _ v cut)).trans_eq (Nat.mul_one _))

-- An arbitrary private outcome distribution may depend on the
-- movement flags. Neither kind of classical information can prepare
-- the code for free.
example {T : ℝ} (hT : 0 < T) {I : Type} [Fintype I]
    (p : (A → F2) → I → ℝ) (hn : ∀ j i, 0 ≤ p j i) (hs : ∀ j, ∑ i, p j i = 1)
    (z : (A → F2) → I → (A → F2) → ℂ) (f : (A → F2) × I → A ↪ A)
    (hz : ∀ j i, Delivered 1 0 [.move finish 7]
      [((SiteLaw.movingOnly A hT).product.reference params).layer start (.move finish 7) j]
      (f (j, i)) (z j i)) :
    (∑ j, (SiteLaw.movingOnly A hT).masks start (.move finish 7) j *
      ∑ i, p j i * projectionScore (Zoo.Iceberg.code 2).codeSpace (z j i)) ≤
        exp (-(1 / 6 * log 2)) := by
  let V (ω : (A → F2) × I) := projectionScore (Zoo.Iceberg.code 2).codeSpace (z ω.1 ω.2)
  let P : LeafRule A ((A → F2) × I) := fun ω σ R =>
    σ = [.move finish 7] ∧ Delivered 1 0 σ R (f ω) (z ω.1 ω.2)
  let K := (SiteLaw.movingOnly A hT).product.reference params
  have ht : Trial K 1 (fun t => 2 * t ^ 1) V start P
      (∑ j, (SiteLaw.movingOnly A hT).masks start (.move finish 7) j *
        ∑ i, p j i * V (j, i)) := by
    refine .act (o := .move finish 7) (v := fun j => ∑ i, p j i * V (j, i))
      (by decide +kernel) (by unfold MoveLimit; decide +kernel) fun j => ?_
    exact Trial.sample (p j) (hn j) (hs j) (v := fun i => V (j, i)) fun i =>
      .stop (j, i) ⟨rfl, hz j i⟩
  have hq : Trial.Projects P V f 1 0 (fun _ => (Zoo.Iceberg.code 2).codeSpace) :=
    fun _ _ _ hp _ => ⟨_, hp.2, rfl⟩
  have hd : (Zoo.Iceberg.code 2).DistGE 2 :=
    StabCode.le_distance_iff.mp (by rw [Zoo.Iceberg.distance_code (m := 2) le_rfl]; simp)
  have hh := ht.placement (fun ω => (RankScore.code _ _).nonneg)
    (SiteLaw.movingOnly_exposes hT) (by decide) (travel_power_add 2 (by decide))
    (power_envelope (by decide) (by decide) hT) (by unfold coherentLength; positivity)
    (by decide +kernel) (by decide) le_rfl (B := 0) (t := 0) (y := 0)
    (by intro ω σ R hp _ _; rw [hp.1]; exact le_rfl)
    (by intro ω σ R hp _ _; simp [hp.1, Feedback.weightedLaunches, czCount])
    (by positivity) (hq.code le_rfl hd (by decide))
  norm_num [Feedback.centerFactor, Zoo.Iceberg.numLogical_code (m := 2) (by decide)] at hh
  rw [exp_neg, ← mul_one (exp _)⁻¹, ← div_eq_inv_mul, le_div_iff₀ (exp_pos _),
    mul_comm]
  exact hh

open InstrumentTree
open scoped Matrix.Norms.Frobenius

-- After a move a private measurement outcome and the flags control
-- whether to fire a pulse. The early mass must count exactly the
-- histories on which no pulse is fired, regardless of the reference.
example {I : Type} [Fintype I] (κ : SiteLaw A)
    (M : (A → F2) → KrausFamily (A → F2) (A → F2))
    (fire : ∀ j, (M j).Index → Bool) (X : Matrix (A → F2) I ℂ) :
    let f : Bool → Fin 2 ↪ A := fun b => if b then right else left
    let p : InstrumentTree A Bool := .act (.move finish 7) M fun j i =>
      if fire j i then .act pulse M (fun _ _ => .stop true) else .stop false
    byPulse κ params f (fun y => ‖y.amplitude‖ ^ 2) 0 p start X =
      (∑ j, κ.masks start (.move finish 7) j *
        ∑ i, if fire j i then 0 else ‖(M j).op i * X‖ ^ 2) / ‖X‖ ^ 2 := by
  intro f p
  unfold byPulse byCost p
  rw [record, integrate]
  refine congrArg (· / ‖X‖ ^ 2) (sum_congr rfl fun j _ => ?_)
  refine congrArg (_ * ·) (sum_congr rfl fun i _ => ?_)
  cases h : fire j i
  · simp only [Bool.false_eq_true, ↓reduceIte, record, integrate, early]
    exact (outsideReadout_tp (f false)).sum_frobenius_sq_mul _
  simp [record, integrate, early, pulse, pulsing]

-- This controller sees the machine's measured bit. It never sees
-- the dephasing environment. One arm uses transport, the other a CZ.
private noncomputable def observed : Protocol params Bool 1 1 (fun t => 2 * t ^ 1) readStart :=
  Protocol.emit (o := .measure [3]) (by decide +kernel) trivial fun word =>
    if List.ofFn word = [0] then
      Protocol.emit (o := .move shifted 7) (by decide +kernel)
        (by unfold MoveLimit; decide +kernel) fun _ => .stop true
    else
      Protocol.emit (o := .rydberg [(0, 1)]) (by decide +kernel) trivial fun _ => .stop false

example (κ : SiteLaw A) {I : Type} [Fintype I] (X : Matrix (A → F2) I ℂ)
    (f : Bool → Fin 2 ↪ A) (F : ∀ ω, Outside (f ω) → Pauli (Fin 2))
    (Q : ∀ ω, Outside (f ω) → QCode (Fin 2 → F2)) (L : ℕ) :
    observed.byPulse κ f (projection f F Q) L X =
      InstrumentTree.byPulse κ params f (projection f F Q) L observed.refineFlags readStart X :=
  observed.byPulse_eq κ (fun ω a =>
    (Matrix.BornTest.frobenius.pre (Q ω a).projMatrix).pre (Pauli.toMatrix (F ω a))) _ _

-- The probability of returning before the first pulse must equal
-- the Born probability of the first measurement yielding zero.
example (κ : SiteLaw A) {I : Type} [Fintype I] (X : Matrix (A → F2) I ℂ)
    (f : Bool → Fin 2 ↪ A) :
    let m : FlatCircuit A := (AtomArray.Machine params A).emit readStart (.measure [3])
    observed.byPulse κ f (fun y => ‖y.amplitude‖ ^ 2) 0 X =
      (∑ i : Fin (FlatCircuit.numMeas m) → F2,
        if List.ofFn i = [0] then ‖FlatCircuit.branchOp m i * X‖ ^ 2 else 0) / ‖X‖ ^ 2 := by
  have ht (c : Conf A) (o : Op A) : (Protocol.dephase κ c o).IsTP :=
    KrausFamily.isTP_pi fun i => isTP_dephasingChannel
      (by linarith only [κ.le_one c o i]) (by linarith only [κ.nonneg c o i])
  intro m
  unfold Protocol.byPulse Protocol.byCost observed
  unfold Protocol.emit
  simp only [Protocol.mass]
  refine congrArg (· / ‖X‖ ^ 2) (sum_congr rfl fun i _ => ?_)
  by_cases h : List.ofFn i = [0]
  · rw [ite_eq_left h]
    refine Eq.trans ?_ ((ht readStart (.measure [3])).sum_frobenius_sq_mul
      (FlatCircuit.branchOp m i * X))
    refine sum_congr rfl fun b _ => ?_
    erw [ite_eq_left h]
    let c := (AtomArray.Machine params A).next readStart (.measure [3])
    let q : Protocol params Bool 1 1 (fun t => 2 * t ^ 1) c :=
      Protocol.emit (o := .move shifted 7) (by decide +kernel)
        (by unfold MoveLimit; decide +kernel) fun _ => .stop true
    refine Eq.trans ?_ (q.total κ f [.measure [3]] _)
    simp only [q, Protocol.emit, Protocol.mass, List.cons_append, List.nil_append,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, pulsing, add_zero, le_refl,
      ↓reduceIte]
    rfl
  rw [ite_eq_right h]
  refine sum_eq_zero fun b _ => ?_
  erw [ite_eq_right h]
  simp [Protocol.mass, pulsing]

-- Conditional latency is two ticks for the CZ arm and eight ticks
-- for the move arm. The zero-pulse subscore isolates the move arm.
example (κ : SiteLaw A) {I : Type} [Fintype I] (X : Matrix (A → F2) I ℂ)
    (f : Bool → Fin 2 ↪ A) (T : Result f I → ℝ) (h : observed.score κ f T X ≠ 0) :
    observed.givenPass κ f T X
      (fun σ => ((σ.map ((AtomArray.Machine params A).dur readStart)).sum : ℝ)) =
      2 + 6 * (observed.byPulse κ f T 0 X / observed.score κ f T X) := by
  unfold Protocol.score at h
  obtain ⟨hm, hn⟩ := (div_ne_zero_iff.mp h)
  unfold Protocol.givenPass Protocol.byPulse Protocol.byCost Protocol.score
  rw [div_div_div_cancel_right₀ hn, ← mul_div_assoc, add_div' _ _ _ hm, div_left_inj₀ hm]
  unfold observed Protocol.emit
  simp only [Protocol.mass, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun _ _ => ?_
  by_cases hi : List.ofFn i = [0]
  · erw [ite_eq_left hi]
    simp only [Protocol.mass, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
    change (8 : ℕ) * _ = (2 : ℝ) * _ + 6 * (if (0 : ℕ) ≤ 0 then _ else 0)
    rw [ite_eq_left le_rfl]
    push_cast
    ring
  erw [ite_eq_right hi]
  simp only [Protocol.mass, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  change (2 : ℕ) * _ = (2 : ℝ) * _ + 6 * (if (1 : ℕ) ≤ 0 then _ else 0)
  rw [ite_eq_right (by decide : ¬ (1 : ℕ) ≤ 0)]
  norm_num

-- Nontrivial Choi bound before the first pair gate. The controller
-- and target use arbitrary classical decoding of the reported bit.
example {T₂ : ℝ} (hτ : 0 < T₂) {J : Type}
    (M : J → Pauli A) (hM : (Zoo.Iceberg.code 2).IsGeneratedBy M)
    (g : A ↪ A) (a : A → F2) (f : Bool → A ↪ A)
    (s : ∀ ω, Outside (f ω) → J → F2) (F : ∀ ω, Outside (f ω) → Pauli A) :
    exp (1 / 12 * log 2) *
      observed.byCost czCount (SiteLaw.movingOnly A hτ) f (extraction M f s F) 0
        (initAncilla g a) ≤ 1 ∧
    exp (1 / 24 * log 2) *
      observed.byPulse (SiteLaw.movingOnly A hτ) f (extraction M f s F) 0
        (initAncilla g a) ≤ 1 := by
  have hd : (Zoo.Iceberg.code 2).DistGE 2 :=
    StabCode.le_distance_iff.mp (by rw [Zoo.Iceberg.distance_code (m := 2) le_rfl]; simp)
  have hw (j : J) : (M j).support.card ≤ 3 + 1 :=
    (Finset.card_le_univ _).trans (by decide)
  constructor
  · rw [observed.byCost_eq czCount _ (fun ω b => Matrix.BornTest.line
      (Pauli.frameLine M (s ω b) (F ω b)))]
    have hh := observed.valid.byGate_le (L := 0) (Z := 1) (m := 12) (l := 1)
      (T := extraction M f s F) (κ := (SiteLaw.movingOnly A hτ).product)
      hτ (SiteLaw.movingOnly_exposes hτ) (by decide) (by decide)
      (by decide +kernel) (by decide) (Seed.bell g a) (bell_ne_zero g a) le_rfl hd hM hw (by decide)
      (log_nonneg (by norm_num))
      (by norm_num [Zoo.Iceberg.numLogical_code (m := 2) (by decide)])
      (by norm_num) (by norm_num) zero_lt_one (fun ω b => MatrixScore.frame hM (s ω b) (F ω b))
      (by decide) (by decide)
    simpa only [Nat.cast_zero, mul_zero, zero_div, sub_zero, pow_zero, div_one] using hh
  rw [observed.byPulse_eq _ (fun ω b => Matrix.BornTest.line
    (Pauli.frameLine M (s ω b) (F ω b)))]
  have hk := Zoo.Iceberg.numLogical_code (m := 2) (by decide)
  have hh := observed.valid.sparse_extraction (L := 0) (κ := (SiteLaw.movingOnly A hτ).product)
    hτ (SiteLaw.movingOnly_exposes hτ)
    (by decide) (by decide) (by decide +kernel) (by decide) le_rfl hd le_rfl hM hw
    (by decide) (by rw [hk]; decide) hM g a f s F (by simp)
  norm_num [hk, max_def] at hh ⊢
  exact hh

-- Measure the two resources on precisely the histories passing
-- the framed test. With four atoms the weight parameter is three.
example {T₂ : ℝ} (hτ : 0 < T₂) {J : Type}
    (M : J → Pauli A) (hM : (Zoo.Iceberg.code 2).IsGeneratedBy M)
    (g : A ↪ A) (a : A → F2) (f : Bool → A ↪ A)
    (s : ∀ ω, Outside (f ω) → J → F2) (F : ∀ ω, Outside (f ω) → Pauli A) :
    let κ := SiteLaw.movingOnly A hτ
    let T := extraction M f s F
    let X := initAncilla g a
    let B := observed.givenPass κ f T X fun σ => 2 * ((σ.map czCount).sum : ℝ)
    let L := observed.givenPass κ f T X fun σ => ((σ.map pulsing).sum : ℝ)
    let z := meanDemand params (coherentLength 1 2 1 T₂) 1 3 4 2 B L
    exp ((2 - z) / 24 * log 2) * observed.score κ f T X ≤ 1 := by
  have hd : (Zoo.Iceberg.code 2).DistGE 2 :=
    StabCode.le_distance_iff.mp (by rw [Zoo.Iceberg.distance_code (m := 2) le_rfl]; simp)
  have hw (j : J) : (M j).support.card ≤ 3 + 1 :=
    (Finset.card_le_univ _).trans (by decide)
  have h := observed.extraction_mean (κ := (SiteLaw.movingOnly A hτ).product) hτ
    (SiteLaw.movingOnly_exposes hτ)
    (by decide) (by decide) (by decide +kernel) (by decide) le_rfl hd le_rfl hM hw
    (by decide) hM g a f s F (Resources.active params readStart)
  simpa only [Zoo.Iceberg.numLogical_code (m := 2) (by decide), A, Fintype.card_fin,
    show (8 : ℝ) * ((max 1 3 : ℕ) : ℝ) = 24 by norm_num,
    show ((2 * 2 - 2 : ℕ) : ℝ) = 2 by norm_num] using h

-- Two movers, one survivor. Both single-site visibilities are one
-- half and the joint coherence vanishes, so the flags are dependent.
open UniformSurvivors in
example :
    let μ := law ({2, 3} : Finset A) 1
    intactMass μ {2} = 1 / 2 ∧ intactMass μ {3} = 1 / 2 ∧ intactMass μ {2, 3} = 0 := by
  dsimp only
  rw [intact, intact, intact]
  have h₁ : #(({2, 3} : Finset A).powersetCard 1) = 2 := by decide +kernel
  have h₂ : #((({2, 3} : Finset A).powersetCard 1).filter ({2} ∩ {2, 3} ⊆ ·)) = 1 :=
    by decide +kernel
  have h₃ : #((({2, 3} : Finset A).powersetCard 1).filter ({3} ∩ {2, 3} ⊆ ·)) = 1 :=
    by decide +kernel
  have h₄ : #((({2, 3} : Finset A).powersetCard 1).filter ({2, 3} ∩ {2, 3} ⊆ ·)) = 0 :=
    by decide +kernel
  rw [← card_powersetCard, h₁, h₂, h₃, h₄]
  norm_num

-- Shared survival saturates both single-atom visibility bounds, yet
-- violates the product bound for the pair at every positive T₂.
example {T₂ : ℝ} (hτ : 0 < T₂) :
    let κ := SiteLaw.movingOnly A hτ
    let o := Op.move finish 7
    κ.shared.marginal.OnMovers T₂ ∧
      ¬ JointSurvival (κ.shared.masks start o) (κ.keep start o) := by
  intro κ o
  refine ⟨by rw [SiteLaw.shared_marginal]; exact SiteLaw.movingOnly_exposes hτ, fun H => ?_⟩
  have hf : κ.keep start o 2 = exp (-(7 / T₂)) ∧ κ.keep start o 3 = exp (-(7 / T₂)) := by
    simp [κ, o, SiteLaw.movingOnly, start, finish]
  have hm (i : A) (hi : i ∈ ({2, 3} : Finset A)) : κ.keep start o 2 ≤ κ.keep start o i := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> simp [hf.1, hf.2]
  have h := H {2, 3}
  rw [κ.shared_intact start o _ 2 (by simp) hm, prod_insert (by decide +kernel),
    prod_singleton, hf.1, hf.2] at h
  exact (mul_lt_of_lt_one_right (exp_pos _) (exp_lt_one_iff.mpr (by
    exact neg_neg_of_pos (by positivity : 0 < (7 : ℝ) / T₂)))).not_ge h

-- Shared thresholds still force both pulse-count bounds, including
-- the stronger one for many spare atoms and sublinear distance.
example {A' δ Ω J : Type} [Fintype A'] [DecidableEq A'] [Fintype δ] [DecidableEq δ]
    {c : Conf A'} {u v e w d : ℕ} {T₂ : ℝ} {C : StabCode δ}
    (p : Protocol params Ω 1 u (fun t => v * t ^ e) c)
    (hτ : 0 < T₂) (hu : 0 < u) (he : 0 < e) (hp : Function.Injective c.pos)
    (hd : C.DistGE d) (hd' : 2 ≤ d) (M : J → Pauli δ) (hM : C.IsGeneratedBy M)
    (hw : ∀ j, (M j).support.card ≤ w + 1) (hw' : 0 < w) (hk : 16 * w ≤ C.numLogical)
    (g : δ ↪ A') (a : A' → F2) (f : Ω → δ ↪ A')
    (s : ∀ ω, Outside (f ω) → J → F2) (F : ∀ ω, Outside (f ω) → Pauli δ) :
    let κ := (SiteLaw.movingOnly A' hτ).shared
    let X := initAncilla g a
    let T := extraction M f s F
    let L := p.expected κ X fun σ => ((σ.map pulsing).sum : ℝ)
    let R := max (contactLength params : ℝ) (coherentLength u v e (3 * T₂))
    1 / 2 ≤ p.score κ f T X →
      Nat.sqrt (d - 1) * (C.numLogical : ℝ) / 8 ≤
        (contactLength params + 2 * coherentLength u v e T₂) * Fintype.card A' * L ∧
      C.numLogical / (8 : ℝ) ≤
        60 * R * √(Fintype.card δ / (d : ℝ) * Fintype.card A') * L := by
  intro κ X T L R h
  have he' : κ.marginal.OnMovers T₂ := by
    unfold κ
    rw [SiteLaw.shared_marginal]
    exact SiteLaw.movingOnly_exposes hτ
  have hh := p.extraction_marginal κ hτ he'
    hu he hp (by decide) le_rfl hd hd' hM hw hw' hM g a f s F (Resources.capacity params c)
  dsimp only at hh
  rw [p.expected_mul, Nat.cast_one, one_mul, ← mul_assoc] at hh
  have hkw : (16 : ℝ) * w ≤ C.numLogical := by exact_mod_cast hk
  have hε : scoreFloor C.numLogical w ≤ 1 / 4 := by
    have hx : (2 : ℝ) ≤ C.numLogical / (8 * (w : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    refine (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hx)
      (log_nonneg (by norm_num : 1 ≤ (2 : ℝ))))).trans_eq ?_
    rw [neg_mul, exp_neg, two_mul, exp_add, exp_log (by norm_num)]
    norm_num
  have h₁ : C.numLogical / (2 : ℝ) ≤ ((C.numLogical - 8 * w : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat]
    linarith
  have h₂ : 1 / 4 ≤ p.score κ f T X - scoreFloor C.numLogical w := by linarith
  have ha : C.numLogical / (8 : ℝ) ≤
      ((C.numLogical - 8 * w : ℕ) : ℝ) * (p.score κ f T X - scoreFloor C.numLogical w) :=
    (show C.numLogical / (8 : ℝ) = C.numLogical / (2 : ℝ) * (1 / 4) by ring).trans_le
      (mul_le_mul h₁ h₂ (by norm_num) (by positivity))
  constructor
  · refine le_trans ?_ hh
    linarith only [mul_le_mul_of_nonneg_left ha
      (Nat.cast_nonneg (α := ℝ) (Nat.sqrt (d - 1)))]
  have hL : 0 ≤ L := by
    unfold L
    rw [p.expected_eq κ f]
    exact (p.cost_le κ X (T := fun y : Result f (δ → F2) => ‖y.amplitude‖ ^ 2)
      (fun y => ⟨by positivity, le_rfl⟩)
      (g := fun σ => ((σ.map pulsing).sum : ℝ)) (fun _ => by positivity)).1
  have ht := p.extraction_tradeoff κ hτ he'
    hu he hp (by decide) le_rfl hd hd' hM hw hw' hM g a f s F (Resources.capacity params c)
  dsimp only at ht
  rw [p.expected_mul, Nat.cast_one, mul_one] at ht
  refine ha.trans (ht.trans_eq ?_)
  change 60 * R * √(Fintype.card δ / (d : ℝ) * (Fintype.card A' * L) * L) = _
  rw [show Fintype.card δ / (d : ℝ) * (Fintype.card A' * L) * L =
      Fintype.card δ / (d : ℝ) * Fintype.card A' * L ^ 2 by ring,
    sqrt_mul (by positivity), sqrt_sq hL, ← mul_assoc]

-- The distance-only price remains informative on [[4,2,2]], where
-- the k - 8w charge vanishes. The residual has square one half.
example {T₂ : ℝ} (hτ : 0 < T₂) {J : Type}
    (M : J → Pauli A) (hM : (Zoo.Iceberg.code 2).IsGeneratedBy M)
    (g : A ↪ A) (a : A → F2) (f : Bool → A ↪ A)
    (s : ∀ ω, Outside (f ω) → J → F2) (F : ∀ ω, Outside (f ω) → Pauli A) :
    let κ := (SiteLaw.movingOnly A hτ).shared
    let X := initAncilla g a
    let T := extraction M f s F
    3 / 4 ≤ observed.score κ f T X →
      1 / 4 ≤ marginalLimit params 1 2 1 1 4 2 T₂
        (observed.expected κ X (fun σ => 2 * ((σ.map czCount).sum : ℝ)))
        (observed.expected κ X (fun σ => ((σ.map pulsing).sum : ℝ))) := by
  intro κ X T h
  have hd : (Zoo.Iceberg.code 2).DistGE 2 :=
    StabCode.le_distance_iff.mp (by rw [Zoo.Iceberg.distance_code (m := 2) le_rfl]; simp)
  have hk := Zoo.Iceberg.numLogical_code (m := 2) (by decide)
  have hh := observed.extraction_distance κ hτ
    (by unfold κ; rw [SiteLaw.shared_marginal]; exact SiteLaw.movingOnly_exposes hτ)
    (by decide) (by decide) (by decide +kernel) (by decide) le_rfl hd le_rfl
    (by rw [hk]; decide) hM g a f s F (Resources.active params readStart)
  simp only [hk, A, Fintype.card_fin, Nat.cast_ofNat,
    show 2 * 2 - 2 = (2 : ℕ) by decide,
    show max 1 (2 * 4 / 2) = (4 : ℕ) by decide] at hh
  have he : residualScore 4 2 ^ 2 = 1 / 2 := by
    rw [residualScore, sq, ← exp_add, show -(2 : ℝ) / 4 * log 2 + -2 / 4 * log 2 =
      -log 2 by ring, exp_neg, exp_log (by norm_num), one_div]
  have hl : residualScore 4 2 ≤ 5 / 7 := by nlinarith only [he]
  refine le_trans ?_ hh
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith only [hl] : 0 < 1 - residualScore 4 2)]
  change 1 / 4 * (1 - residualScore 4 2) ≤ 2 * (observed.score κ f T X - residualScore 4 2)
  linarith only [h, hl]

-- A check-energy test needs no lower bound on the probability of
-- a perfect syndrome. Keep the reference and charge both arms, using
-- only one-site visibilities under the common threshold law.
private theorem iceberg_energy
    (p : Protocol params Bool 1 1 (fun t => 2 * t ^ 1) readStart)
    {T₂ : ℝ} (hτ : 0 < T₂) {J : Type} [Fintype J] [DecidableEq J]
    (M : J → Pauli A) (hM : (Zoo.Iceberg.code 2).IsGeneratedBy M)
    (g : A ↪ A) (a : A → F2) (f : Bool → A ↪ A)
    (s : ∀ ω, Outside (f ω) → J → F2) :
    let κ := (SiteLaw.movingOnly A hτ).shared
    let X := initAncilla g a
    66 / 25 ≤ marginalLimit params 1 2 1 1 4 2 T₂
        (p.expected κ X (fun σ => 2 * ((σ.map czCount).sum : ℝ)))
        (p.expected κ X (fun σ => ((σ.map pulsing).sum : ℝ))) +
      12 * p.score κ f (wrongChecks M f s) X := by
  intro κ X
  have hd : (Zoo.Iceberg.code 2).DistGE 2 :=
    StabCode.le_distance_iff.mp (by rw [Zoo.Iceberg.distance_code (m := 2) le_rfl]; simp)
  have hw (j : J) : (M j).support.card ≤ 4 :=
    (Finset.card_le_univ _).trans (by decide)
  have hh := p.check_energy κ hτ
    (by unfold κ; rw [SiteLaw.shared_marginal]; exact SiteLaw.movingOnly_exposes hτ)
    (by decide) (by decide) (by decide +kernel) (by decide) le_rfl hd le_rfl
    hM hw (Seed.bell g a) (bell_ne_zero g a) f s (by decide) (Resources.active params readStart)
  simp only [Zoo.Iceberg.numLogical_code (m := 2) (by decide), A, Fintype.card_fin,
    show 2 * 2 - 2 = (2 : ℕ) by decide,
    show max 1 (2 * 4 / 2) = (4 : ℕ) by decide, min_self, Nat.cast_ofNat,
    Nat.cast_zero, mul_zero, add_zero] at hh
  linarith only [hh]

-- The adaptive controller may choose any report from its record.
example {T₂ : ℝ} (hτ : 0 < T₂) {J : Type} [Fintype J] [DecidableEq J]
    (M : J → Pauli A) (hM : (Zoo.Iceberg.code 2).IsGeneratedBy M)
    (g : A ↪ A) (a : A → F2) (f : Bool → A ↪ A)
    (s : ∀ ω, Outside (f ω) → J → F2) :
    let κ := (SiteLaw.movingOnly A hτ).shared
    let X := initAncilla g a
    marginalLimit params 1 2 1 1 4 2 T₂
        (observed.expected κ X (fun σ => 2 * ((σ.map czCount).sum : ℝ)))
        (observed.expected κ X (fun σ => ((σ.map pulsing).sum : ℝ))) ≤ 2 →
      4 / 75 ≤ observed.score κ f (wrongChecks M f s) X := by
  intro κ X h
  have hh := iceberg_energy observed hτ M hM g a f s
  dsimp only at hh
  linarith only [h, hh]

-- Even with arbitrary classical reporting, a zero-work experiment
-- leaves at least 11/50 check violations on average.
example {T₂ : ℝ} (hτ : 0 < T₂) {J : Type} [Fintype J] [DecidableEq J]
    (M : J → Pauli A) (hM : (Zoo.Iceberg.code 2).IsGeneratedBy M)
    (g : A ↪ A) (a : A → F2) (f : Bool → A ↪ A)
    (s : ∀ ω, Outside (f ω) → J → F2) :
    let p : Protocol params Bool 1 1 (fun t => 2 * t ^ 1) readStart := .stop true
    11 / 50 ≤ p.score (SiteLaw.movingOnly A hτ).shared f
      (wrongChecks M f s) (initAncilla g a) := by
  intro p
  have hh := iceberg_energy p hτ M hM g a f s
  have hz (C : Op A → ℕ) (x : ℝ) :
      p.expected (SiteLaw.movingOnly A hτ).shared (initAncilla g a)
        (fun σ => x * ((σ.map C).sum : ℝ)) = 0 := by
    simp [p, Protocol.expected, Protocol.mass]
  have hz' := hz pulsing 1
  simp only [one_mul] at hz'
  simp only [hz czCount 2, hz', marginalLimit, mul_zero, zero_div, sqrt_zero,
    min_self, zero_add] at hh
  linarith only [hh]

-- Observe the costs on the sixteen basis inputs, including failed
-- attempts. Use a fixed number of survivors instead of independent
-- dephasing. The success score still refers to the Bell experiment.
example {T₂ : ℝ} (hτ : 0 < T₂) {J : Type}
    (M : J → Pauli A) (hM : (Zoo.Iceberg.code 2).IsGeneratedBy M)
    (g : A ↪ A) (a : A → F2) (f : Bool → A ↪ A)
    (s : ∀ ω, Outside (f ω) → J → F2) (F : ∀ ω, Outside (f ω) → Pauli A) :
    let κ := UniformSurvivors.movingOnly A hτ
    let T := extraction M f s F
    let X := initAncilla g a
    let avg := fun C : Op A → ℕ =>
      (∑ x : A → F2, observed.expected κ (Matrix.single (fill g a x) () 1)
        (fun σ => ((σ.map C).sum : ℝ))) / 16
    attemptDemand 2 3 (observed.score κ f T X) ≤
      meanDemand params (coherentLength 1 2 1 T₂) 1 3 4 2 (2 * avg czCount) (avg pulsing) := by
  have hd : (Zoo.Iceberg.code 2).DistGE 2 :=
    StabCode.le_distance_iff.mp (by rw [Zoo.Iceberg.distance_code (m := 2) le_rfl]; simp)
  have hw (j : J) : (M j).support.card ≤ 3 + 1 :=
    (Finset.card_le_univ _).trans (by decide)
  have h := observed.extraction_counts (κ := UniformSurvivors.movingOnly A hτ) hτ
    (SiteLaw.movingOnly_exposes hτ)
    (by decide) (by decide) (by decide +kernel) (by decide) le_rfl hd le_rfl hM hw
    (by decide) hM g a f s F
  have hcard : Fintype.card (A → F2) = 16 := by
    rw [Fintype.card_fun]
    decide +kernel
  simpa only [Protocol.expected_basis, hcard, Nat.cast_ofNat,
    Zoo.Iceberg.numLogical_code (m := 2) (by decide), A, Fintype.card_fin,
    show max 1 3 = (3 : ℕ) by decide, show 2 * 2 - 2 = (2 : ℕ) by decide] using h

-- One data error and one wrong check can pass a joint test that
-- neither mechanism can pass alone. The first Z check is repeated.
open Pauli in
example :
    let G : Fin 3 → Pauli (Fin 2) := ![Pauli.Z 0, Pauli.Z 0, Pauli.Z 1]
    let t : Fin 3 → F2 := ![1, 1, 1]
    t ∈ faultWindow G 0 1 1 ∧ t ∉ faultWindow G 0 0 1 ∧ t ∉ faultWindow G 0 1 0 := by
  intro G t
  refine ⟨?_, ?_, ?_⟩
  · exact mem_image₂.mpr ⟨![0, 0, 1], mem_energyWindow.mpr (by decide +kernel),
      syndrome G (Pauli.X 0), mem_errorSyndromes.mpr
        ⟨Pauli.X 0, (GenPauli.weight_X _).le, rfl⟩, by unfold G t; decide +kernel⟩
  · rw [faultWindow_no_data, mem_energyWindow]
    unfold t
    decide +kernel
  rw [faultWindow_no_checks]
  intro h
  obtain ⟨E, hw, he⟩ := mem_errorSyndromes.mp h
  have hs (i : Fin 2) (j : Fin 3) (hj : G j = Pauli.Z i) (ht : t j = 1) : i ∈ E.support := by
    by_contra hn
    have hc : syndrome G E j = 0 := syndrome_apply_eq_zero_iff.mpr (by
      rw [hj]
      exact GenPauli.commute_of_disjoint (Set.disjoint_singleton_left.mpr hn)
        (GenPauli.Z_mem_supportedOn (Set.mem_singleton _))
        (GenPauli.mem_supportedOn_iff_support.mpr (Set.Subset.refl _)))
    rw [he, ht] at hc
    exact one_ne_zero hc
  rw [GenPauli.weight_eq_card_support] at hw
  exact (by decide : (0 : Fin 2) ≠ 1)
    (card_le_one_iff.mp hw (hs 0 0 rfl rfl) (hs 1 2 rfl rfl))

end RydbergTransportRegression
