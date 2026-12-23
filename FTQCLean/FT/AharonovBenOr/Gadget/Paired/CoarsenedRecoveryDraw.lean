/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Paired.LiveRecoveryContinuation
import FTQCLean.FT.AharonovBenOr.Foundation.Sparse

/-!
# Realized child rectangles at a native recovery boundary

A child is marked from its original microscopic occurrence draw. A marked
child has one coarse clock address. The coarse draw uses the same underlying
draw even when two children refer to the same microscopic occurrence. This
file transports the deterministic support budget, not the fault law.
-/

open Finset Matrix
open scoped BigOperators Matrix

namespace FTQCLean.AharonovBenOr

theorem tally_eq_card_filter {n : ℕ} (f : Fin n → Bool) :
    tally f = (univ.filter fun i => f i = true).card := by
  classical
  rw [card_filter]
  induction n with
  | zero => simp [tally]
  | succ n ih =>
    rw [tally, Fin.sum_univ_castSucc, ih]

/-- At each leaf, `none` pads a child rectangle without creating an
occurrence. Repeated addresses refer to one event in the same draw. -/
def ChildClock (m : ℕ) (A : Type) : ℕ → Type
  | 0 => Option A
  | r + 1 => Fin m → ChildClock m A r

namespace ChildClock

variable {m : ℕ} {A : Type} [DecidableEq A]

/-- Read the values of all leaf occurrences from one realized fault set. -/
def read (draw : Finset A) : {r : ℕ} → ChildClock m A r → Labels m r
  | 0, none => false
  | 0, some a => decide (a ∈ draw)
  | _ + 1, child => fun i => read draw (child i)

theorem read_empty {r : ℕ} (t : ChildClock m A r) :
    read ∅ t = Labels.constant false r := by
  induction r with
  | zero =>
    cases t with
    | none => rfl
    | some a => change decide (a ∈ (∅ : Finset A)) = false; simp
  | succ r ih => exact funext fun i => ih (t i)

/-- Keep exactly the coarse addresses of the nonsparse child rectangles. -/
def coarseDraw {B : Type} {n r : ℕ} (addr : Fin n ↪ B) (k : ℕ)
    (child : Fin n → ChildClock m A r) (draw : Finset A) : Finset B :=
  (univ.filter fun i => Labels.bad k (read draw (child i)) = true).map addr

@[simp]
theorem mem_coarseDraw {B : Type} {n r : ℕ} (addr : Fin n ↪ B) (k : ℕ)
    (child : Fin n → ChildClock m A r) (draw : Finset A) (i : Fin n) :
    addr i ∈ coarseDraw addr k child draw ↔ Labels.bad k (read draw (child i)) = true := by
  simp [coarseDraw]

/-- Adjacent windows can index a shared child differently. When the
child clock is the same, its flags agree on the original draw. -/
theorem mem_coarseDraw_iff_of_sharedChild {B C : Type} {n n' r k : ℕ}
    (addr : Fin n ↪ B) (addr' : Fin n' ↪ C)
    (child : Fin n → ChildClock m A r) (child' : Fin n' → ChildClock m A r)
    (draw : Finset A) {i : Fin n} {i' : Fin n'} (h : child i = child' i') :
    addr i ∈ coarseDraw addr k child draw ↔ addr' i' ∈ coarseDraw addr' k child' draw := by
  rw [mem_coarseDraw, mem_coarseDraw, h]

theorem card_coarseDraw {B : Type} {n r : ℕ} (addr : Fin n ↪ B) (k : ℕ)
    (child : Fin n → ChildClock m A r) (draw : Finset A) :
    (coarseDraw addr k child draw).card = tally fun i => Labels.bad k (read draw (child i)) := by
  rw [coarseDraw, card_map, tally_eq_card_filter]

/-- More microscopic faults can only mark additional coarse addresses.
This preserves monotonicity but does not imply a stochastic law on
those addresses. -/
theorem bad_read_mono {r k : ℕ} (t : ChildClock m A r) {f g : Finset A} (h : f ⊆ g)
    (ht : Labels.bad k (read f t) = true) : Labels.bad k (read g t) = true := by
  induction r with
  | zero =>
    cases t with
    | none => simp [read, Labels.bad] at ht
    | some a =>
      simp only [read, Labels.bad, decide_eq_true_eq] at ht ⊢
      exact h ht
  | succ r ih =>
    change decide (k < tally fun i => Labels.bad k (read f (t i))) = true at ht
    change decide (k < tally fun i => Labels.bad k (read g (t i))) = true
    rw [decide_eq_true_eq] at ht ⊢
    exact ht.trans_le (tally_mono fun i hi => ih (t i) hi)

theorem coarseDraw_mono {B : Type} {n r : ℕ} (addr : Fin n ↪ B) (k : ℕ)
    (child : Fin n → ChildClock m A r) {f g : Finset A} (h : f ⊆ g) :
    coarseDraw addr k child f ⊆ coarseDraw addr k child g := by
  intro b hb
  obtain ⟨i, hi, rfl⟩ := mem_map.mp hb
  exact (mem_coarseDraw addr k child g i).mpr (bad_read_mono (child i) h (mem_filter.mp hi).2)

/-- In a uniform tree the ordinary parent `Sparse` test is precisely
the cardinality test for the coarsened draw, not a second notion of bad. -/
theorem sparse_read_iff {B : Type} {r : ℕ} (addr : Fin m ↪ B) (k : ℕ)
    (child : ChildClock m A (r + 1)) (draw : Finset A) :
    Labels.Sparse k (read draw child) ↔ (coarseDraw addr k child draw).card ≤ k := by
  refine (Labels.sparse_succ (read draw child)).trans ?_
  change (tally fun i => Labels.bad k (read draw (child i))) ≤ k ↔
    (coarseDraw addr k child draw).card ≤ k
  exact (congrArg (fun n : ℕ => n ≤ k)
    (card_coarseDraw addr k (fun i => child i) draw).symm).to_iff

end ChildClock

namespace TwoBlockSumBoundary

open RecoveryFaultSets

variable {I A : Type} [Fintype I] [DecidableEq I] [DecidableEq A]
  {p : ℕ} [Fact p.Prime] {b s : Bool → OwnedRecovery.NativeSchedule I p}
  {order post : List I}

local notation "Clock" => (PairedClock b order ⊕ PairedClock s post)

noncomputable section

/-- The left incoming clocks can be used to charge a previous live
residual. They are not rerun. Thus the previous recovery, the next
transversal SUM, and its own early extraction share one budget. -/
theorem liveInputFits_of_cutColumns (clock : Clock ↪ A) (draw : Finset A) (j : Bool)
    {D : Finset I}
    (hD : D ⊆ (incomingMasks (pipePre clock) false draw).terminal ∪
      (incomingMasks (pipePre clock) true draw).terminal)
    (hX : draw.card ≤ (s j).ditRadius) (hZ : draw.card ≤ (s j).phaseRadius) :
    (incomingMasks (pipePost clock) j draw).InputFits (D ∪ sumDrawColumns (pipePre clock) draw)
      (s j).ditRadius (s j).phaseRadius := by
  let m := incomingMasks (pipePost clock) j draw
  have hc := pipe_earlyColumns_card_le clock j draw
  have hphase : ((D ∪ sumDrawColumns (pipePre clock) draw) ∪ m.beforePhaseTail).card ≤
      draw.card :=
    (card_le_card (union_subset_union (union_subset_union hD Subset.rfl) Subset.rfl)).trans hc
  exact ⟨(card_le_card (union_subset_union Subset.rfl m.ditExtract_subset_beforePhaseTail)).trans
    (hphase.trans hX), hphase.trans hZ⟩

/-- The prior recovery is the same at the two cuts if the flags at
each of its actual recovery occurrences agree. The two clocks may
name different SUM occurrences; those flags are deliberately irrelevant. -/
theorem successorColumns_eq_of_sharedRecovery {A' : Type} [DecidableEq A']
    {left right : List I} (old : PairedClock b left ↪ A')
    (cut : PairedClock b right ↪ A) (f : Finset A') (g : Finset A)
    (h : ∀ j (u : (b j).Clock), (pairedIncoming old).tag j u ∈ f ↔
      (pairedIncoming cut).tag j u ∈ g) :
    successorColumns old f =
      (incomingMasks cut false g).terminal ∪ (incomingMasks cut true g).terminal := by
  have hm (j : Bool) : incomingMasks old j f = incomingMasks cut j g := by
    have hd : (pairedIncoming old).draw j f = (pairedIncoming cut).draw j g := by
      ext u
      rw [OwnedRecovery.mem_draw, OwnedRecovery.mem_draw]
      exact h j u
    unfold incomingMasks
    rw [hd]
    rfl
  rw [successorColumns, hm false, hm true]

/-- A realized sparse parent draw already bounds both native
correction selectors, provided the cut support is covered by the
prior terminal footprints on the same ledger. -/
theorem liveInputFits_of_sparseChildren {A₀ : Type} [DecidableEq A₀] {m r : ℕ}
    (clock : Clock ↪ A) (addr : Fin m ↪ A) (child : ChildClock m A₀ (r + 1))
    (physical : Finset A₀) (k : ℕ) (j : Bool)
    (hs : Labels.Sparse k (ChildClock.read physical child))
    {D : Finset I}
    (hD : let f := ChildClock.coarseDraw addr k child physical
          D ⊆ (incomingMasks (pipePre clock) false f).terminal ∪
            (incomingMasks (pipePre clock) true f).terminal)
    (hX : k ≤ (s j).ditRadius) (hZ : k ≤ (s j).phaseRadius) :
    let f := ChildClock.coarseDraw addr k child physical
    (incomingMasks (pipePost clock) j f).InputFits (D ∪ sumDrawColumns (pipePre clock) f)
      (s j).ditRadius (s j).phaseRadius := by
  intro f
  have hc : f.card ≤ k := (ChildClock.sparse_read_iff addr k child physical).mp hs
  exact liveInputFits_of_cutColumns clock f j hD (hc.trans hX) (hc.trans hZ)

/-- Join the live support from a previous actual owned instrument to
the new native selectors. Only the occurrence flags at the shared
recovery are identified. The new SUM and new recovery remain distinct. -/
theorem liveInputFits_of_sharedSparseChildren {A₀ : Type} [DecidableEq A₀] {m r : ℕ}
    {oldOrder : List I} (old : PairedClock b oldOrder ↪ A)
    (clock : Clock ↪ A) (addr : Fin m ↪ A) (child : ChildClock m A₀ (r + 1))
    (physical : Finset A₀) (k : ℕ) (j : Bool) (f : Finset A)
    (hs : Labels.Sparse k (ChildClock.read physical child))
    (h : ∀ j' (u : (b j').Clock), (pairedIncoming old).tag j' u ∈ f ↔
      (pairedIncoming (pipePre clock)).tag j' u ∈ ChildClock.coarseDraw addr k child physical)
    (hX : k ≤ (s j).ditRadius) (hZ : k ≤ (s j).phaseRadius) :
    let g := ChildClock.coarseDraw addr k child physical
    (incomingMasks (pipePost clock) j g).InputFits
      (successorColumns old f ∪ sumDrawColumns (pipePre clock) g) (s j).ditRadius
      (s j).phaseRadius := by
  intro g
  apply liveInputFits_of_sparseChildren clock addr child physical k j hs _ hX hZ
  change successorColumns old f ⊆ _
  rw [successorColumns_eq_of_sharedRecovery old (pipePre clock) f g h]


section NativeContinuation

open RepeatedExtraction AddressedFaultSupport RecoveryLaneFault
open JointExtractionFault JointPhaseExtractionFault RecoveryFaultLocations

variable {Ω H T₀ J V R F : Type} [Fintype H] [Fintype T₀] [Fintype J] [Fintype V]
  {K : SUMClock I p order → Type} [∀ j, Fintype (K j)]

local notation "U" => RepeatedExtraction.Word I p
local notation "W" => WordPair I p
local notation "Q" => (ZMod p × ZMod p)
local notation "Env" => OtherPorts I p
local notation "Label" => (H × T₀) × (J × V) × (Raw I p × Raw I p)

noncomputable local instance coarseEnv : Fintype Env := inferInstance
noncomputable local instance coarseEnvPair : Fintype (Env × Env) := inferInstance
noncomputable local instance coarseLabel : Fintype Label := inferInstance

set_option maxHeartbeats 2400000 in
-- Elaborating the dependent native schedule and both rectangular Kraus families is expensive.
/-- Run the next actual owned SUM and recoveries with one realized
coarse draw. The previous physical operator and its retained outcome
are used once, as in `continuedLiveOperator_span`. No probabilistic
independence or recursive correctness of the child operators is asserted. -/
theorem continuedLiveOperator_span_of_sharedSparseChildren [Finite R]
    {A₀ : Type} [DecidableEq A₀] {m r : ℕ} {oldOrder : List I}
    (old : PairedClock b oldOrder ↪ A) (clock : Clock ↪ A)
    (addr : Fin m ↪ A) (child : ChildClock m A₀ (r + 1))
    (physical : Finset A₀) (k : ℕ) (f : Finset A) (ω : Ω)
    (hs : Labels.Sparse k (ChildClock.read physical child))
    (hshared : ∀ j (u : (b j).Clock), (pairedIncoming old).tag j u ∈ f ↔
      (pairedIncoming (pipePre clock)).tag j u ∈ ChildClock.coarseDraw addr k child physical)
    (M : ∀ j, OwnedRecoveryInstrument (s j) A Ω H T₀ J V)
    (hM : ∀ j, (M j).MatchesDraw s (incomingEmbedding (pipePost clock)) j)
    (weights : Bool → I → (ZMod p)ˣ) (bX bZ : Bool → U)
    (α : U) (hα : ∀ i, α i ≠ 0) (d : ℕ)
    (hdX : ∀ j, ((2 * (s j).ditRadius + 1 : ℕ) : ℕ∞) ≤
      ClassicalCode.minDist ((s j).ditCode : Set U))
    (hdZ : ∀ j, ((2 * (s j).phaseRadius + 1 : ℕ) : ℕ∞) ≤
      ClassicalCode.minDist ((s j).phaseCode : Set U))
    (hC : ∀ j (y : ZMod p × U), polynomialLabelKet α hα d y.1 y.2 ≠ 0 →
      y.2 ∈ (s j).ditCode)
    (hFourier : ∀ j (y : ZMod p × U),
      wordAction (weightedFourierCircuit p (weights j)).op
        (fun a => polynomialLabelKet α hα d a.1 a.2) y ≠ 0 → y.2 ∈ (s j).phaseCode)
    (hn : order.Nodup) (hall : ∀ i, i ∈ order)
    (C : F → Matrix W W ℂ) (P : F → NativeKrausPattern (addressedSUM (p := p) order) K)
    (hP : ∀ a i, (P a).marked i = true ↔
      sumEmbedding (pipePre clock) i ∈ ChildClock.coarseDraw addr k child physical)
    (hX : ∀ j, k ≤ (s j).ditRadius) (hZ : ∀ j, k ≤ (s j).phaseRadius)
    (v : R × W → ℂ) (ψ : R × Q → ℂ)
    (hprior : ∀ a, onPair (C a) v ∈
      pairSpan (successorColumns old f) (encodedPair α hα d ψ))
    (a : F) (t : (P a).Outcome × Label × Label × (Env × Env) × (Env × Env)) :
    let x := (ChildClock.coarseDraw addr k child physical, ω)
    let N j := ownedSelectedFamily (M j) (weights j) 0 0 (bX j) (bZ j) x
    onPair (continuedLiveOperator C P N a t) v ∈
      pairSpan (successorColumns (pipePost clock) x.1)
        (encodedPair α hα d (fun y => ψ (y.1, (y.2.1, y.2.2 - y.2.1)))) := by
  intro x N
  exact continuedLiveOperator_span clock M hM weights bX bZ α hα d hdX hdZ hC hFourier
    hn hall C P x hP
    (fun j => liveInputFits_of_sharedSparseChildren old clock addr child physical k j f hs
      hshared (hX j) (hZ j)) v ψ hprior a t

end NativeContinuation

end

end TwoBlockSumBoundary

end FTQCLean.AharonovBenOr
