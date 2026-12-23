/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Paired.SUMInstrument
import FTQCLean.FT.AharonovBenOr.Gadget.Paired.OwnedRecoveryOutput

/-!
# Shared input-correction and transversal SUM clock

The two recoveries and the transversal gate each have their own physical
occurrences. A single embedding into the underlying fault draw separates
ownership, but does not impose any independence on the three restrictions.
-/

open Finset Matrix
open scoped BigOperators Matrix

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary

open AddressedFaultSupport RecoveryFaultSets
open NativeKrausPattern (selected)

variable {I L : Type} [Fintype I] [DecidableEq I]
variable {p : ℕ} [Fact p.Prime]

/-- An incoming pair uses two independently specified schedules. -/
abbrev IncomingClock (s : Bool → OwnedRecovery.NativeSchedule I p) :=
  Σ i, (s i).Clock

/-- This records the actual repeated occurrences, including repeated
uses of one column at distinct times. -/
abbrev SUMClock (I : Type) [Fintype I] [DecidableEq I] (p : ℕ) [Fact p.Prime]
    (order : List I) :=
  Fin (addressedSUM (p := p) order).length

/-- The order on either local clock is unchanged by ownership. -/
abbrev PairedClock (s : Bool → OwnedRecovery.NativeSchedule I p) (order : List I) :=
  IncomingClock s ⊕ SUMClock I p order

variable {s : Bool → OwnedRecovery.NativeSchedule I p} {order : List I}

def incomingEmbedding (clock : PairedClock s order ↪ L) : IncomingClock s ↪ L :=
  ⟨fun u => clock (Sum.inl u), fun _ _ h => Sum.inl.inj (clock.injective h)⟩

def sumEmbedding (clock : PairedClock s order ↪ L) : SUMClock I p order ↪ L :=
  ⟨fun u => clock (Sum.inr u), fun _ _ h => Sum.inr.inj (clock.injective h)⟩

noncomputable def pairedIncoming (clock : PairedClock s order ↪ L) :
    OwnedRecovery (fun j => (s j).Clock) L I :=
  OwnedRecovery.ofNativeEmbedding s (incomingEmbedding clock)

theorem incoming_tag (clock : PairedClock s order ↪ L) (j : Bool) (u : (s j).Clock) :
    (pairedIncoming clock).tag j u = clock (Sum.inl ⟨j, u⟩) :=
  rfl

theorem input_sum_ne (clock : PairedClock s order ↪ L) (j : Bool) (u : (s j).Clock)
    (v : SUMClock I p order) : (pairedIncoming clock).tag j u ≠ sumEmbedding clock v := by
  intro h
  have he : clock (Sum.inl ⟨j, u⟩) = clock (Sum.inr v) := h
  have hh := clock.injective he
  cases hh

variable [DecidableEq L]

/-- The two incoming masks are computed from the same raw draw.
No terminal filter or measured record enters this definition. -/
noncomputable def incomingMasks (clock : PairedClock s order ↪ L) (j : Bool)
    (F : Finset L) : RecoveryMasks I :=
  RecoveryMasks.ofOccurrences ((pairedIncoming clock).footprint j) ((pairedIncoming clock).draw j F)

theorem incoming_good (clock : PairedClock s order ↪ L) (j : Bool) {F : Finset L}
    (h : j ∉ (pairedIncoming clock).badParents F) :
    (incomingMasks clock j F).Fits (s j).ditInput (s j).phaseInput
      (s j).ditRadius (s j).phaseRadius :=
  (RecoveryMasks.mem_certifiedPatterns.mp
    ((pairedIncoming clock).good_of_not_mem_badParents h)).2

/-- Explicitly restrict the marked draw to SUM occurrences. -/
def sumDraw (clock : PairedClock s order ↪ L) (F : Finset L) : Finset (SUMClock I p order) :=
  Finset.univ.filter fun k => sumEmbedding clock k ∈ F

@[simp] theorem mem_sumDraw (clock : PairedClock s order ↪ L) {F : Finset L}
    {k : SUMClock I p order} :
    k ∈ sumDraw clock F ↔ sumEmbedding clock k ∈ F := by
  simp [sumDraw]

/-- Later gate faults are charged by column, not by port or Kraus label. -/
def sumDrawColumns (clock : PairedClock s order ↪ L) (F : Finset L) : Finset I :=
  (sumDraw clock F).biUnion fun k => (addressedSUM (p := p) order)[k].ports.image Prod.snd

theorem sumDraw_singleton_gate (clock : PairedClock s order ↪ L) (i : SUMClock I p order) :
    sumDraw clock {sumEmbedding clock i} = {i} := by
  ext j
  rw [mem_sumDraw, mem_singleton, mem_singleton]
  exact ⟨fun h => (sumEmbedding clock).injective h, congrArg (sumEmbedding clock)⟩

theorem sumDraw_singleton_input (clock : PairedClock s order ↪ L) (b : Bool) (u : (s b).Clock) :
    sumDraw clock {(pairedIncoming clock).tag b u} = ∅ := by
  ext i
  simp only [mem_sumDraw, mem_singleton, notMem_empty, iff_false]
  exact (input_sum_ne clock b u i).symm

/-- A single SUM fault is charged to exactly one physical column,
even though it can change both addressed wires at that column. -/
theorem sumDrawColumns_singleton_gate (clock : PairedClock s order ↪ L)
    (i : SUMClock I p order) :
    ∃ h : i.val < order.length, sumDrawColumns clock {sumEmbedding clock i} = {order[i.val]} := by
  obtain ⟨h, he⟩ := addressedSUM_portColumn (p := p) order i.val i.isLt
  refine ⟨h, ?_⟩
  rw [sumDrawColumns, sumDraw_singleton_gate]
  ext j
  simp only [Finset.mem_biUnion, mem_singleton, exists_eq_left]
  change j ∈ (addressedSUM (p := p) order)[i.val].ports.image Prod.snd ↔ _
  rw [he, mem_singleton]

theorem sumDrawColumns_mono (clock : PairedClock s order ↪ L) {F G : Finset L} (h : F ⊆ G) :
    sumDrawColumns clock F ⊆ sumDrawColumns clock G := by
  apply Finset.biUnion_subset_biUnion_of_subset_left
  intro k hk
  exact (mem_sumDraw clock).mpr (h ((mem_sumDraw clock).mp hk))

theorem native_columns_from_pairedClock (clock : PairedClock s order ↪ L)
    (F : Finset L) {K : SUMClock I p order → Type} [∀ i, Fintype (K i)]
    (P : NativeKrausPattern (addressedSUM (p := p) order) K)
    (hmark : ∀ i, P.marked i = true ↔ sumEmbedding clock i ∈ F) :
    nativeSUMColumns P = sumDrawColumns clock F := by
  ext i
  simp only [nativeSUMColumns, sumDrawColumns, Finset.mem_biUnion,
    NativeKrausPattern.mem_selected, mem_sumDraw, hmark]

/-- The physical residual supplied to the clean-terminal theorem.
The same conservative column union is used for both blocks. -/
noncomputable def pairedResidual (clock : PairedClock s order ↪ L) (F : Finset L) : Finset I :=
  ((incomingMasks clock false F).terminal ∪ (incomingMasks clock true F).terminal) ∪
    sumDrawColumns clock F

theorem incomingTerminal_mono (clock : PairedClock s order ↪ L) (j : Bool) {F G : Finset L}
    (h : F ⊆ G) : (incomingMasks clock j F).terminal ⊆ (incomingMasks clock j G).terminal := by
  obtain ⟨hX, hT, hZ, hU⟩ := RecoveryMasks.ofOccurrences_mono ((pairedIncoming clock).footprint j)
    ((pairedIncoming clock).draw_mono j h)
  exact union_subset_union (union_subset_union (union_subset_union hX hT) hZ) hU

theorem pairedResidual_mono (clock : PairedClock s order ↪ L) {F G : Finset L} (h : F ⊆ G) :
    pairedResidual clock F ⊆ pairedResidual clock G :=
  union_subset_union
    (union_subset_union (incomingTerminal_mono clock false h) (incomingTerminal_mono clock true h))
    (sumDrawColumns_mono clock h)

/-- The terminal support test is separated from code distance and the
encoding support hypotheses, which do not depend on the draw. -/
def TerminalBlock.Nominal {Q : Type} (b : TerminalBlock I p)
    (C : Q → (I → ZMod p) → ℂ) : Prop :=
  b.Fits ∅ C

theorem TerminalBlock.fits_of_nominal {Q : Type} (b : TerminalBlock I p)
    {C : Q → (I → ZMod p) → ℂ} {D : Finset I} (h : b.Nominal C)
    (hX : D.card ≤ b.bitRadius) (hZ : D.card ≤ b.phaseRadius) : b.Fits D C :=
  ⟨hX, hZ, h.bitDistance, h.phaseDistance, h.bitSupport, h.phaseSupport⟩

/-- One conservative threshold on the residual is equivalent to all
four terminal cardinality tests, without shrinking the actual set. -/
def terminalBudget (c d : TerminalBlock I p) : ℕ :=
  min (min c.bitRadius c.phaseRadius) (min d.bitRadius d.phaseRadius)

theorem both_fit {Q : Type} (c d : TerminalBlock I p) {C : Q → (I → ZMod p) → ℂ}
    {D : Finset I} (hc : c.Nominal C) (hd : d.Nominal C)
    (h : D.card ≤ terminalBudget c d) : c.Fits D C ∧ d.Fits D C := by
  simp only [terminalBudget, le_min_iff] at h
  exact ⟨c.fits_of_nominal hc h.1.1 h.1.2, d.fits_of_nominal hd h.2.1 h.2.2⟩

/-- A single event for the whole rectangle; failure need not mean
logical corruption. Its definition involves only the physical draw. -/
noncomputable def PairedBad (clock : PairedClock s order ↪ L) (b : ℕ) (F : Finset L) : Prop :=
  (pairedIncoming clock).badParents F ≠ ∅ ∨ b < (pairedResidual clock F).card

theorem pairedBad_mono (clock : PairedClock s order ↪ L) (b : ℕ) {F G : Finset L} (h : F ⊆ G) :
    PairedBad clock b F → PairedBad clock b G := by
  rintro (hin | hout)
  · apply Or.inl
    intro he
    apply hin
    ext j
    simp only [notMem_empty, iff_false]
    intro hj
    have hm := (pairedIncoming clock).badParents_mono h hj
    simp only [he, notMem_empty] at hm
  · exact Or.inr (hout.trans_le (card_le_card (pairedResidual_mono clock h)))

theorem paired_good (clock : PairedClock s order ↪ L) {b : ℕ} {F : Finset L}
    (h : ¬ PairedBad clock b F) :
    (∀ j, (incomingMasks clock j F).Fits (s j).ditInput (s j).phaseInput
      (s j).ditRadius (s j).phaseRadius) ∧ (pairedResidual clock F).card ≤ b := by
  constructor
  · intro j
    apply incoming_good
    intro hj
    exact h (Or.inl (ne_empty_of_mem hj))
  · exact Nat.le_of_not_gt fun hlt => h (Or.inr hlt)

/-- Instantiate the native SUM instrument rather than just assuming
its support ledger. The supplied replacement family is complete on
each marked location of the original draw. -/
def ownedSUMPattern (clock : PairedClock s order ↪ L) (F : Finset L)
    {K : SUMClock I p order → Type} [∀ i, Fintype (K i)]
    (replacement : (i : SUMClock I p order) → K i → Matrix (WordPair I p) (WordPair I p) ℂ)
    (supported : ∀ i k, replacement i k ∈
      ManyBody.supportedOperators (fun _ : Wire I => ZMod p) (addressedSUM (p := p) order)[i].ports)
    (complete : ∀ i, sumEmbedding clock i ∈ F →
      ∑ k, (replacement i k)ᴴ * replacement i k = 1) :
    NativeKrausPattern (addressedSUM (p := p) order) K :=
  NativeKrausPattern.fromDraw (sumEmbedding clock) F replacement supported complete

@[simp] theorem ownedSUMPattern_columns (clock : PairedClock s order ↪ L) (F : Finset L)
    {K : SUMClock I p order → Type} [∀ i, Fintype (K i)] (replacement supported complete) :
    nativeSUMColumns (ownedSUMPattern clock F (K := K) replacement supported complete) =
      sumDrawColumns clock F :=
  native_columns_from_pairedClock clock F _ fun i =>
    NativeKrausPattern.fromDraw_marked (sumEmbedding clock) F replacement supported complete i

theorem actual_terminalFits_of_good {Q : Type} (clock : PairedClock s order ↪ L) {F : Finset L}
    {K : SUMClock I p order → Type} [∀ i, Fintype (K i)]
    (P : NativeKrausPattern (addressedSUM (p := p) order) K)
    (hmark : ∀ i, P.marked i = true ↔ sumEmbedding clock i ∈ F)
    (c d : TerminalBlock I p) {C : Q → (I → ZMod p) → ℂ}
    (hc : c.Nominal C) (hd : d.Nominal C)
    (h : ¬ PairedBad clock (terminalBudget c d) F) :
    let D := (incomingMasks clock false F).terminal ∪ (incomingMasks clock true F).terminal
    c.Fits (D ∪ nativeSUMColumns P) C ∧ d.Fits (D ∪ nativeSUMColumns P) C := by
  rw [native_columns_from_pairedClock clock F P hmark]
  exact both_fit c d hc hd (paired_good clock h).2

/-- For either incoming block, the exact native coverage certificate
for this clock supplies correctness budgets for every internal label,
not merely for the most likely final syndrome. -/
theorem paired_incoming_good_history {Ω A T B V : Type}
    [Fintype A] [Fintype T] [Fintype B] [Fintype V]
    (clock : PairedClock s order ↪ L) (j : Bool)
    (M : OwnedRecoveryInstrument (s j) L Ω A T B V)
    (hM : M.MatchesDraw s (incomingEmbedding clock) j)
    (e z : RepeatedExtraction.Word I p)
    (he : wordSupport e ⊆ (s j).ditInput)
    (hz : wordSupport z ⊆ (s j).phaseInput)
    {b : ℕ} {x : Finset L × Ω} (hx : ¬ PairedBad clock b x.1) (kl : A × T) (mu : B × V) :
    (historyMasks (M.ditExtract x kl.1) (M.ditTail x kl.2)
      (M.phaseExtract x kl mu.1) (M.phaseTail x kl mu.2)).Good e z
        (s j).ditRadius (s j).phaseRadius := by
  apply M.good_history s (incomingEmbedding clock) j hM e z he hz _ kl mu
  intro hj
  exact hx (Or.inl (ne_empty_of_mem hj))

section Witnesses

variable [Fintype L]

/-- Minimal conservative failures on the original clock. This is
one family of witnesses for the whole rectangle, not a product of
three marginal failure probabilities. -/
noncomputable def pairedWitnesses (clock : PairedClock s order ↪ L) (b : ℕ) :
    Finset (Finset L) := by
  classical
  exact Finset.univ.filter fun F => PairedBad clock b F ∧
    ∀ G ∈ F.powerset.erase F, ¬ PairedBad clock b G

theorem mem_pairedWitnesses (clock : PairedClock s order ↪ L) (b : ℕ) {F : Finset L} :
    F ∈ pairedWitnesses clock b ↔ PairedBad clock b F ∧
      ∀ G ⊂ F, ¬ PairedBad clock b G := by
  classical
  simp only [pairedWitnesses, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_erase, Finset.mem_powerset]
  constructor
  · rintro ⟨hb, hm⟩
    exact ⟨hb, fun G hG => hm G ⟨hG.ne, hG.subset⟩⟩
  · rintro ⟨hb, hm⟩
    exact ⟨hb, fun G hG => hm G (Finset.ssubset_iff_subset_ne.mpr ⟨hG.2, hG.1⟩)⟩

theorem pairedWitness_exists (clock : PairedClock s order ↪ L) (b : ℕ) (F : Finset L)
    (h : PairedBad clock b F) : ∃ G ∈ pairedWitnesses clock b, G ⊆ F := by
  classical
  revert h
  refine Finset.strongInductionOn F ?_
  intro F ih h
  by_cases hm : F ∈ pairedWitnesses clock b
  · exact ⟨F, hm, Subset.rfl⟩
  · have hn : ¬ ∀ G ⊂ F, ¬ PairedBad clock b G :=
      fun ha => hm ((mem_pairedWitnesses clock b).mpr ⟨h, ha⟩)
    obtain ⟨G, hG⟩ := not_forall.mp hn
    have hGF : G ⊂ F := by
      by_contra hneg
      exact hG (fun hg => (hneg hg).elim)
    have hb : PairedBad clock b G := not_not.mp fun hneg => hG (fun _ => hneg)
    obtain ⟨H, hw, hH⟩ := ih G hGF hb
    exact ⟨H, hw, hH.trans hGF.subset⟩

theorem pairedBad_iff_witness (clock : PairedClock s order ↪ L) (b : ℕ) (F : Finset L) :
    PairedBad clock b F ↔ ∃ G ∈ pairedWitnesses clock b, G ⊆ F := by
  constructor
  · exact pairedWitness_exists clock b F
  · rintro ⟨G, hg, hGF⟩
    exact pairedBad_mono clock b hGF ((mem_pairedWitnesses clock b).mp hg).1

/-- Count the exact flag using one correlated distribution of the
original draw and its external information. -/
theorem pairedBadMass_le {Ω : Type} [Fintype Ω] (a : FTQCLean.FaultRecordLaw L Ω)
    (clock : PairedClock s order ↪ L) (b : ℕ) :
    a.jointEventMass (fun F _ => PairedBad clock b F) ≤ a.budget (pairedWitnesses clock b) := by
  classical
  refine (a.jointEventMass_le_marginal _ (PairedBad clock b) (fun _ _ _ h => h)).trans ?_
  exact a.stochastic.sum_le_sum_of_exists_subset _ _ (pairedWitness_exists clock b)

/-- The good weight is the old joint law restricted to passing draws.
This is the coefficient that the coherent output assembly must retain. -/
noncomputable def pairedGoodWeight {Ω : Type} [Fintype Ω] (a : FTQCLean.FaultRecordLaw L Ω)
    (clock : PairedClock s order ↪ L) (b : ℕ) : ℝ := by
  classical
  exact ∑ x ∈ Finset.univ.filter (fun x : Finset L × Ω => ¬ PairedBad clock b x.1),
    a.pairWeight x

theorem one_sub_pairedGoodWeight {Ω : Type} [Fintype Ω] (a : FTQCLean.FaultRecordLaw L Ω)
    (clock : PairedClock s order ↪ L) (b : ℕ) :
    1 - pairedGoodWeight a clock b = a.jointEventMass (fun F _ => PairedBad clock b F) := by
  classical
  simpa only [pairedGoodWeight, not_not] using
    (a.one_sub_pairWeight (fun F _ => ¬ PairedBad clock b F))

theorem pairedGoodWeight_ge {Ω : Type} [Fintype Ω] (a : FTQCLean.FaultRecordLaw L Ω)
    (clock : PairedClock s order ↪ L) (b : ℕ) :
    1 - a.budget (pairedWitnesses clock b) ≤ pairedGoodWeight a clock b := by
  have hh := pairedBadMass_le a clock b
  rw [← one_sub_pairedGoodWeight a clock b] at hh
  linarith

end Witnesses

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary
