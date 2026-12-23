/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Paired.RecoveryError

/-!
# Unconditional physical output of the two-block SUM

The native input instruments and the SUM run on each classical draw.
The output corrections act before old and new workspaces are traced.
The ideal coefficient is the mass of passing draws, not a rescaled
conditional output.
-/

open Matrix Finset
open scoped Matrix BigOperators ComplexOrder MatrixOrder
namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary

open RepeatedExtraction RecoveryFaultSets JointExtractionFault JointPhaseExtractionFault
open QuantumCircuit

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

local notation "U" => RepeatedExtraction.Word I p
local notation "W" => WordPair I p
local notation "Env" => OtherPorts I p
local notation "E₂" => (Env × Env)
local notation "E₄" => (E₂ × E₂)

noncomputable local instance pairOutEnvFintype : Fintype Env := inferInstance
noncomputable local instance pairOutDoubleEnvFintype : Fintype E₂ := inferInstance

noncomputable section

/-- Preserve both older input registers as terminal spectators. -/
def terminalReduced {R X F : Type} [Fintype F] (i : X ≃ R × W)
    (c d : TerminalBlock I p) (v : (R × F) × W → ℂ) : Matrix X X ℂ :=
  recoveryReduced fun x (e : F × E₄) =>
    applyLocalPair c.matrix d.matrix v ((((i x).1, e.1), e.2), (i x).2)

theorem terminalReduced_posSemidef {R X F : Type} [Fintype F] (i : X ≃ R × W)
    (c d : TerminalBlock I p) (v : (R × F) × W → ℂ) :
    (terminalReduced i c d v).PosSemidef :=
  recoveryReduced_posSemidef _

/-- Both rectangles are corrected even on a bad draw. The result is a
normalized instrument, not a projection onto the passing output. -/
theorem terminalPair_jointPair {R : Type} [Fintype R]
    (c d : TerminalBlock I p) (v w : R × W → ℂ) :
    jointPair (applyLocalPair c.matrix d.matrix v) (applyLocalPair c.matrix d.matrix w) =
      jointPair v w := by
  rw [localPair_jointPair, jointPair_wireWords]
  exact sum_congr rfl fun r _ => terminalMatrices_slicePair c d v w r r

theorem terminalReduced_trace {R X F : Type} [Fintype R] [Fintype X] [Fintype F]
    (i : X ≃ R × W) (c d : TerminalBlock I p) (v : (R × F) × W → ℂ) :
    (terminalReduced i c d v).trace = jointPair v v := by
  classical
  let out := applyLocalPair c.matrix d.matrix v
  let a : X × (F × E₄) ≃ (((R × F) × E₄) × W) :=
    { toFun := fun x => ((((i x.1).1, x.2.1), x.2.2), (i x.1).2)
      invFun := fun y => (i.symm (y.1.1.1, y.2), (y.1.1.2, y.1.2))
      left_inv := by intro x; simp
      right_inv := by intro x; simp }
  let f (z : (((R × F) × E₄) × W)) := star (out z) * out z
  rw [← terminalPair_jointPair c d v v, terminalReduced, recoveryReduced_trace]
  change (∑ x : X, ∑ e : F × E₄, f (a (x, e))) = jointPair out out
  calc
    _ = ∑ z, f (a z) := (Fintype.sum_prod_type (fun z => f (a z))).symm
    _ = ∑ z, f z := Equiv.sum_comp a f
    _ = _ := Fintype.sum_prod_type f

def idealOutput {X : Type} (ψ : X → ℂ) : Matrix X X ℂ :=
  vecMulVec ψ (fun x => star (ψ x))

/-- The fault-free addressed SUM also preserves complete ket pairing. -/
theorem idealSUM_jointPair {R : Type} [Fintype R] (order : List I) (v w : R × W → ℂ) :
    jointPair (onPair (AddressedFaultSupport.eval (addressedSUM (p := p) order)) v)
      (onPair (AddressedFaultSupport.eval (addressedSUM (p := p) order)) w) = jointPair v w := by
  let G := AddressedFaultSupport.eval (addressedSUM (p := p) order)
  have hg : Gᴴ * G = 1 := Matrix.mem_unitaryGroup_iff'.mp
    (AddressedFaultSupport.eval_unitary (addressedSUM (p := p) order))
  simpa only [Fintype.sum_unique] using
    sum_onPair_jointPair (fun _ : Unit => G) (by rwa [Fintype.sum_unique]) v w

theorem idealOutput_trace {R X : Type} [Fintype R] [Fintype X]
    (i : X ≃ R × W) (ψ : R × W → ℂ) :
    (idealOutput (ψ ∘ i)).trace = jointPair ψ ψ := by
  change (∑ x, ψ (i x) * star (ψ (i x))) = jointPair ψ ψ
  simp_rw [mul_comm (ψ _)]
  let f (y : R × W) := star (ψ y) * ψ y
  calc
    _ = ∑ y, f y := Equiv.sum_comp i f
    _ = _ := Fintype.sum_prod_type f

theorem recoveryReduced_factor {X E : Type} [Fintype E] (ψ : X → ℂ) (η : E → ℂ) :
    recoveryReduced (fun x e => ψ x * η e) =
      (∑ e, η e * star (η e)) • idealOutput ψ := by
  ext x y
  simp only [recoveryReduced_apply, idealOutput, Matrix.smul_apply, smul_eq_mul, vecMulVec, sum_mul]
  apply sum_congr rfl
  intro e _
  change ψ x * η e * star (ψ y * η e) = η e * star (η e) * (ψ x * star (ψ y))
  rw [star_mul]
  ring

set_option maxHeartbeats 800000 in
-- The retained record and polynomial word types require extra elaboration.
/-- Passing terminal histories are scalar multiples of the same ideal
matrix. Keep the environment summed coherently within each ket. -/
theorem terminalReduced_factor {R X F Q : Type} [Fintype F] [Fintype Q] (i : X ≃ R × W)
    (b c : TerminalBlock I p) {C : Q → U → ℂ} {D : Finset I}
    (hb : b.Fits D C) (hc : c.Fits D C)
    (ψ : R × (Q × Q) → ℂ) {v : (R × F) × W → ℂ}
    (hv : RecordedPairSpan D (joinKets C C ψ) v) :
    ∃ a : ℂ, terminalReduced i b c v = a • idealOutput (joinKets C C ψ ∘ i) := by
  obtain ⟨η, hη⟩ := localTerminals_correctRecordedSpan
    (b.certificate hb) (c.certificate hc) Subset.rfl Subset.rfl ψ hv
  let e (w : F × E₄) := η w.1 w.2
  refine ⟨∑ w, e w * star (e w), ?_⟩
  have he (x : X) (w : F × E₄) :
      applyLocalPair b.matrix c.matrix v ((((i x).1, w.1), w.2), (i x).2) =
        joinKets C C ψ (i x) * e w := hη (i x).1 w.1 w.2.1 w.2.2 (i x).2
  simp only [terminalReduced, he]
  exact recoveryReduced_factor _ e

/-- Summation can normalize the exact ideal coefficient without
postselecting an internal operator label or assuming the correction
flags of the two blocks are independent. -/
theorem normalized_sum_of_factors {X A : Type} [Fintype X] [Fintype A]
    (F : A → Matrix X X ℂ) (ρ : Matrix X X ℂ) (hρ : ρ.trace = 1)
    (ht : (∑ a, F a).trace = 1) (hF : ∀ a, ∃ z : ℂ, F a = z • ρ) :
    ∑ a, F a = ρ := by
  classical
  choose z hz using hF
  have he : ∑ a, F a = (∑ a, z a) • ρ := by simp only [hz, sum_smul]
  rw [he, trace_smul, hρ, smul_eq_mul, mul_one] at ht
  rw [he, ht, one_smul]

section Draw

variable {R X S T J L : Type} [Fintype R]
  [Fintype S] [Fintype T] [Fintype J] [Fintype L]
  {order : List I} {K : Fin (addressedSUM (p := p) order).length → Type}
  [∀ i, Fintype (K i)]

/-- Inner sum over complete physical outcomes, including the actual
SUM outcome conditional on both incoming history and report labels. -/
def pairedDrawOutput (i : X ≃ R × W) (c d : TerminalBlock I p)
    (M : J → Matrix (S × U) U ℂ) (N : L → Matrix (T × U) U ℂ)
    (P : J → L → NativeKrausPattern (addressedSUM (p := p) order) K)
    (ψ : R × W → ℂ) : Matrix X X ℂ :=
  ∑ j, ∑ l, ∑ k : (P j l).Outcome,
    terminalReduced i c d (onPair ((P j l).operator k) (applyLocalPair (M j) (N l) ψ))

omit [Fintype R] in
theorem pairedDrawOutput_posSemidef (i : X ≃ R × W) (c d : TerminalBlock I p)
    (M : J → Matrix (S × U) U ℂ) (N : L → Matrix (T × U) U ℂ)
    (P : J → L → NativeKrausPattern (addressedSUM (p := p) order) K) (ψ : R × W → ℂ) :
    (pairedDrawOutput i c d M N P ψ).PosSemidef :=
  posSemidef_sum _ fun _ _ => posSemidef_sum _ fun _ _ =>
    posSemidef_sum _ fun _ _ => terminalReduced_posSemidef _ _ _ _

theorem pairedDrawOutput_trace [Fintype X] (i : X ≃ R × W) (c d : TerminalBlock I p)
    (M : J → Matrix (S × U) U ℂ) (N : L → Matrix (T × U) U ℂ)
    (hM : ∑ j, (M j)ᴴ * M j = 1) (hN : ∑ l, (N l)ᴴ * N l = 1)
    (P : J → L → NativeKrausPattern (addressedSUM (p := p) order) K) (ψ : R × W → ℂ) :
    (pairedDrawOutput i c d M N P ψ).trace = jointPair ψ ψ := by
  simp only [pairedDrawOutput, trace_sum, terminalReduced_trace]
  exact nativeSUM_after_complete_input M N hM hN P ψ ψ

set_option maxHeartbeats 1200000 in
-- The dependent native histories and their reindexed output need extra elaboration.
/-- The good draw produces an exact decoded density, even though
each selected native input history may have a different old ket. -/
theorem pairedDrawOutput_eq_ideal (i : X ≃ R × W) (c d : TerminalBlock I p)
    (M : J → Matrix (S × U) U ℂ) (N : L → Matrix (T × U) U ℂ)
    (hM : ∑ j, (M j)ᴴ * M j = 1) (hN : ∑ l, (N l)ᴴ * N l = 1)
    (P : J → L → NativeKrausPattern (addressedSUM (p := p) order) K)
    (α : U) (hα₀ : ∀ i, α i ≠ 0) (degree : ℕ)
    (hn : order.Nodup) (hall : ∀ u, u ∈ order)
    (ψ : R × (ZMod p × ZMod p) → ℂ)
    (hψ : jointPair (encodedPair α hα₀ degree ψ) (encodedPair α hα₀ degree ψ) = 1)
    (D : Finset I)
    (hv : ∀ j l, RecordedPairSpan D (encodedPair α hα₀ degree ψ)
      (applyLocalPair (M j) (N l) (encodedPair α hα₀ degree ψ)))
    (hc : ∀ j l, c.Fits (D ∪ nativeSUMColumns (P j l)) (polynomialLabelKet α hα₀ degree))
    (hd : ∀ j l, d.Fits (D ∪ nativeSUMColumns (P j l)) (polynomialLabelKet α hα₀ degree)) :
    let ψ' := encodedPair α hα₀ degree (fun y => ψ (y.1, (y.2.1, y.2.2 - y.2.1)))
    pairedDrawOutput i c d M N P (encodedPair α hα₀ degree ψ) = idealOutput (ψ' ∘ i) := by
  classical
  intro ψ'
  let : Fintype X := Fintype.ofEquiv (R × W) i.symm
  let ψ₀ := encodedPair α hα₀ degree ψ
  have htarget : onPair (AddressedFaultSupport.eval (addressedSUM (p := p) order)) ψ₀ = ψ' :=
    sum_encodedPair order hn hall α hα₀ degree ψ
  have hresp (j : J) (l : L) (k : (P j l).Outcome) :
      ∃ z : ℂ, terminalReduced i c d (onPair ((P j l).operator k) (applyLocalPair (M j) (N l) ψ₀)) =
        z • idealOutput (ψ' ∘ i) := by
    have hh := nativeSUM_recordedSpan (P j l) D ψ₀ (hv j l) k
    rw [htarget] at hh
    exact terminalReduced_factor i c d (hc j l) (hd j l)
      (fun y => ψ (y.1, (y.2.1, y.2.2 - y.2.1))) hh
  have htr : (idealOutput (ψ' ∘ i)).trace = 1 := by
    rw [idealOutput_trace, ← htarget, idealSUM_jointPair]
    exact hψ
  let A := Σ jl : J × L, (P jl.1 jl.2).Outcome
  let F (a : A) := terminalReduced i c d
    (onPair ((P a.1.1 a.1.2).operator a.2) (applyLocalPair (M a.1.1) (N a.1.2) ψ₀))
  have hs : ∑ a, F a = pairedDrawOutput i c d M N P ψ₀ := by
    rw [Fintype.sum_sigma, Fintype.sum_prod_type]
    rfl
  rw [← hs]
  apply normalized_sum_of_factors F _ htr
  · rw [hs, pairedDrawOutput_trace i c d M N hM hN, hψ]
  · intro a
    exact hresp a.1.1 a.1.2 a.2

end Draw


section NativeFamily

open AddressedFaultSupport RecoveryLaneFault

variable {A Ω H T J V : Type}
  [Fintype H] [Fintype T] [Fintype J] [Fintype V]
  {sched : OwnedRecovery.NativeSchedule I p}

local notation "Report" => Raw I p
local notation "Label" => (H × T) × (J × V) × (Report × Report)

/-- Use the actual pair of recovery-report selectors, not a surrogate
matrix family supplied by a stochastic transition table. -/
def ownedSelectedFamily (M : OwnedRecoveryInstrument sched A Ω H T J V)
    (weights : I → (ZMod p)ˣ) (e z bX bZ : U) (x : Finset A × Ω) (j : Label) :
    Matrix (E₂ × U) U ℂ :=
  selectedFamily (M.ditExtract x) (M.ditTail x) (M.phaseExtract x) (M.phaseTail x)
    weights e z bX bZ j

theorem ownedSelectedFamily_complete (M : OwnedRecoveryInstrument sched A Ω H T J V)
    (weights : I → (ZMod p)ˣ) (e z bX bZ : U) (x : Finset A × Ω) :
    (∑ j, (ownedSelectedFamily M weights e z bX bZ x j)ᴴ *
      ownedSelectedFamily M weights e z bX bZ x j) = 1 :=
  selectedFamily_complete _ _ _ _ weights e z bX bZ (M.ditExtract_complete x)
    (M.ditTail_complete x) (M.phaseExtract_complete x) (M.phaseTail_complete x)

variable [DecidableEq A] {s : Bool → OwnedRecovery.NativeSchedule I p} {order : List I}

/-- For any true record, the actual owned history has a coherent
local response whose support is the terminal projection of its draw.
The support premises here are for one fixed encoded family in both
code frames, and apply to all its logical labels simultaneously. -/
theorem ownedSelectedFamily_response {Q : Type}
    (clock : PairedClock s order ↪ A) (j : Bool)
    (M : OwnedRecoveryInstrument (s j) A Ω H T J V)
    (hM : M.MatchesDraw s (incomingEmbedding clock) j)
    (weights : I → (ZMod p)ˣ) (e z bX bZ : U)
    (he : wordSupport e ⊆ (s j).ditInput)
    (hz : wordSupport z ⊆ (s j).phaseInput)
    (hdX : ((2 * (s j).ditRadius + 1 : ℕ) : ℕ∞) ≤
      ClassicalCode.minDist ((s j).ditCode : Set U))
    (hdZ : ((2 * (s j).phaseRadius + 1 : ℕ) : ℕ∞) ≤
      ClassicalCode.minDist ((s j).phaseCode : Set U))
    (C : Q → U → ℂ) (hC : ∀ y : Q × U, C y.1 y.2 ≠ 0 → y.2 ∈ (s j).ditCode)
    (hFourier : ∀ y : Q × U,
      wordAction (weightedFourierCircuit p weights).op (fun x => C x.1 x.2) y ≠ 0 →
        y.2 ∈ (s j).phaseCode)
    {b : ℕ} {x : Finset A × Ω} (hx : ¬ PairedBad clock b x.1) (k : Label) :
    let D := (incomingMasks clock j x.1).terminal
    Nonempty (LocalResponse Q E₂ (SupportedLabels (p := p) D) D C
      (ownedSelectedFamily M weights e z bX bZ x k)) := by
  intro D
  have hh := paired_incoming_good_history clock j M hM e z he hz hx k.1 k.2.1
  have hD : (historyMasks (M.ditExtract x k.1.1) (M.ditTail x k.1.2)
      (M.phaseExtract x k.1 k.2.1.1) (M.phaseTail x k.1 k.2.1.2)).terminal = D :=
    congrArg RecoveryMasks.terminal (hM x k.1 k.2.1)
  rw [← hD]
  exact selectedRecovery_localResponse (M.ditExtract x k.1.1) (M.ditTail x k.1.2)
    (M.phaseExtract x k.1 k.2.1.1) (M.phaseTail x k.1 k.2.1.2)
    weights e z bX bZ k.2.2.1 k.2.2.2 hh.dit hdX hh.phase hdZ C hC hFourier

end NativeFamily

/-- Combine two certified local responses on an arbitrary entangled
logical/reference ket without choosing independently for each input label. -/
theorem pairedSpan_of_ownedResponses {R S T : Type}
    (α : U) (hα₀ : ∀ i, α i ≠ 0) (degree : ℕ)
    {D E : Finset I} {M : Matrix (S × U) U ℂ} {N : Matrix (T × U) U ℂ}
    (hM : Nonempty (LocalResponse (ZMod p) S (SupportedLabels (p := p) D) D
      (polynomialLabelKet α hα₀ degree) M))
    (hN : Nonempty (LocalResponse (ZMod p) T (SupportedLabels (p := p) E) E
      (polynomialLabelKet α hα₀ degree) N)) (ψ : R × (ZMod p × ZMod p) → ℂ) :
    RecordedPairSpan (D ∪ E) (encodedPair α hα₀ degree ψ)
      (applyLocalPair M N (encodedPair α hα₀ degree ψ)) := by
  obtain ⟨m⟩ := hM
  obtain ⟨n⟩ := hN
  exact localResponses_recordedPairSpan m n ψ



section Law

variable {R S T J L A Ω : Type} [Fintype R] [Fintype S] [Fintype T]
  [Fintype J] [Fintype L] [Fintype A] [DecidableEq A] [Fintype Ω]
  {s : Bool → OwnedRecovery.NativeSchedule I p}
  {order : List I} {K : SUMClock I p order → Type} [∀ i, Fintype (K i)]

/-- Weight the already summed quantum instrument once, using the
external fault-pattern/side-record law. -/
def pairedStochasticOutput {X : Type}
    (a : FTQCLean.FaultRecordLaw A Ω) (i : X ≃ R × W) (c d : TerminalBlock I p)
    (M : Finset A × Ω → J → Matrix (S × U) U ℂ)
    (N : Finset A × Ω → L → Matrix (T × U) U ℂ)
    (P : Finset A × Ω → J → L → NativeKrausPattern (addressedSUM (p := p) order) K)
    (ψ : R × W → ℂ) : Matrix X X ℂ :=
  ∑ x, (a.pairWeight x : ℂ) • pairedDrawOutput i c d (M x) (N x) (P x) ψ

/-- The conservative joint-good event bounds the trace norm of
the full physical output. Passing draws must have the paired
incoming span; all failing draws are handled by positivity and
normalization, not by an idealized outgoing state. -/
theorem pairedStochasticOutput_traceNorm_le_event {n : ℕ}
    (a : FTQCLean.FaultRecordLaw A Ω) (i : Fin n ≃ R × W) (c d : TerminalBlock I p)
    (clock : PairedClock s order ↪ A)
    (M : Finset A × Ω → J → Matrix (S × U) U ℂ)
    (N : Finset A × Ω → L → Matrix (T × U) U ℂ)
    (hM : ∀ x, ∑ j, (M x j)ᴴ * M x j = 1) (hN : ∀ x, ∑ l, (N x l)ᴴ * N x l = 1)
    (P : Finset A × Ω → J → L → NativeKrausPattern (addressedSUM (p := p) order) K)
    (hP : ∀ x j l k, (P x j l).marked k = true ↔ sumEmbedding clock k ∈ x.1)
    (α : U) (hα₀ : ∀ i, α i ≠ 0) (degree : ℕ)
    (hn : order.Nodup) (hall : ∀ u, u ∈ order)
    (ψ : R × (ZMod p × ZMod p) → ℂ)
    (hψ : jointPair (encodedPair α hα₀ degree ψ) (encodedPair α hα₀ degree ψ) = 1)
    (hc : c.Nominal (polynomialLabelKet α hα₀ degree))
    (hd : d.Nominal (polynomialLabelKet α hα₀ degree))
    (hv : ∀ x, ¬ PairedBad clock (terminalBudget c d) x.1 → ∀ j l,
      RecordedPairSpan
        ((incomingMasks clock false x.1).terminal ∪ (incomingMasks clock true x.1).terminal)
        (encodedPair α hα₀ degree ψ)
        (applyLocalPair (M x j) (N x l) (encodedPair α hα₀ degree ψ))) :
    let ψ' := encodedPair α hα₀ degree (fun y => ψ (y.1, (y.2.1, y.2.2 - y.2.1)))
    traceNorm (pairedStochasticOutput a i c d M N P (encodedPair α hα₀ degree ψ) -
      idealOutput (ψ' ∘ i)) ≤
      2 * a.jointEventMass (fun F _ => PairedBad clock (terminalBudget c d) F) := by
  classical
  intro ψ'
  let ψ₀ := encodedPair α hα₀ degree ψ
  let ρ := idealOutput (ψ' ∘ i)
  let ok (x : Finset A × Ω) := ¬ PairedBad clock (terminalBudget c d) x.1
  let good := Finset.univ.filter ok
  let F (x : Finset A × Ω) := (a.pairWeight x : ℂ) • pairedDrawOutput i c d (M x) (N x) (P x) ψ₀
  have hideal (x : Finset A × Ω) (hx : ok x) :
      pairedDrawOutput i c d (M x) (N x) (P x) ψ₀ = ρ := by
    have hh j l := actual_terminalFits_of_good clock (P x j l) (hP x j l) c d hc hd hx
    exact pairedDrawOutput_eq_ideal i c d (M x) (N x) (hM x) (hN x) (P x)
      α hα₀ degree hn hall ψ hψ _ (hv x hx) (fun j l => (hh j l).1) (fun j l => (hh j l).2)
  have htarget : onPair (AddressedFaultSupport.eval (addressedSUM (p := p) order)) ψ₀ = ψ' :=
    sum_encodedPair order hn hall α hα₀ degree ψ
  have hρt : ρ.trace = 1 := by
    rw [idealOutput_trace, ← htarget, idealSUM_jointPair]
    exact hψ
  change traceNorm ((∑ x, F x) - ρ) ≤ _
  rw [← one_sub_pairedGoodWeight a clock (terminalBudget c d)]
  refine recoveryTraceNorm_of_goodEvent Finset.univ good (Finset.filter_subset _ _) F ?_
    ρ (posSemidef_vecMulVec_self_star (ψ' ∘ i)) hρt ?_ _ ?_
  · intro x _
    have hh := (pairedDrawOutput_posSemidef i c d (M x) (N x) (P x) ψ₀).smul
      (α := ℝ) (a.pairWeight_nonneg x)
    exact hh
  · have hh : jointPair ψ₀ ψ₀ = 1 := hψ
    simp only [F, trace_sum, trace_smul, pairedDrawOutput_trace i c d _ _ (hM _) (hN _),
      hh, smul_eq_mul, mul_one]
    rw [← Complex.ofReal_sum, a.sum_pairWeight, Complex.ofReal_one]
  · have hh (x : Finset A × Ω) (hx : x ∈ good) : F x = (a.pairWeight x : ℂ) • ρ :=
      congrArg ((a.pairWeight x : ℂ) • ·) (hideal x (Finset.mem_filter.mp hx).2)
    rw [show (pairedGoodWeight a clock (terminalBudget c d) : ℂ) =
      ∑ x ∈ good, (a.pairWeight x : ℂ) by exact Complex.ofReal_sum _ _,
      sum_smul]
    exact sum_congr rfl hh

set_option maxHeartbeats 1200000 in
-- The four dependent report schedules require extra elaboration.
/-- Instantiate the unconditional trace bound with two realized native
input instruments. The common polynomial label family is tested in the
two code frames of each block, and both of their actual reports are
retained. The hypothesis on the SUM marks refers to the same draw. -/
theorem nativePairedOutput_traceNorm_le_witness {H T₀ J₀ V : Type}
    [Fintype H] [Fintype T₀] [Fintype J₀] [Fintype V] {n : ℕ}
    (a : FTQCLean.FaultRecordLaw A Ω) (i : Fin n ≃ R × W) (c d : TerminalBlock I p)
    (clock : PairedClock s order ↪ A)
    (M : ∀ j, OwnedRecoveryInstrument (s j) A Ω H T₀ J₀ V)
    (hM : ∀ j, (M j).MatchesDraw s (incomingEmbedding clock) j)
    (weights : Bool → I → (ZMod p)ˣ) (e z bX bZ : Bool → U)
    (he : ∀ j, wordSupport (e j) ⊆ (s j).ditInput)
    (hz : ∀ j, wordSupport (z j) ⊆ (s j).phaseInput)
    (hdX : ∀ j, ((2 * (s j).ditRadius + 1 : ℕ) : ℕ∞) ≤
      ClassicalCode.minDist ((s j).ditCode : Set U))
    (hdZ : ∀ j, ((2 * (s j).phaseRadius + 1 : ℕ) : ℕ∞) ≤
      ClassicalCode.minDist ((s j).phaseCode : Set U))
    (α : U) (hα₀ : ∀ i, α i ≠ 0) (degree : ℕ)
    (hC : ∀ j (y : ZMod p × U), polynomialLabelKet α hα₀ degree y.1 y.2 ≠ 0 →
      y.2 ∈ (s j).ditCode)
    (hFourier : ∀ j (y : ZMod p × U),
      wordAction (weightedFourierCircuit p (weights j)).op
        (fun x => polynomialLabelKet α hα₀ degree x.1 x.2) y ≠ 0 →
      y.2 ∈ (s j).phaseCode)
    (hn : order.Nodup) (hall : ∀ u, u ∈ order)
    (P : Finset A × Ω →
      ((H × T₀) × (J₀ × V) × (Raw I p × Raw I p)) →
      ((H × T₀) × (J₀ × V) × (Raw I p × Raw I p)) →
        NativeKrausPattern (addressedSUM (p := p) order) K)
    (hP : ∀ x j l k, (P x j l).marked k = true ↔ sumEmbedding clock k ∈ x.1)
    (ψ : R × (ZMod p × ZMod p) → ℂ)
    (hψ : jointPair (encodedPair α hα₀ degree ψ) (encodedPair α hα₀ degree ψ) = 1)
    (hc : c.Nominal (polynomialLabelKet α hα₀ degree))
    (hd : d.Nominal (polynomialLabelKet α hα₀ degree)) :
    let ψ' := encodedPair α hα₀ degree (fun y => ψ (y.1, (y.2.1, y.2.2 - y.2.1)))
    let f j := ownedSelectedFamily (M j) (weights j) (e j) (z j) (bX j) (bZ j)
    traceNorm (pairedStochasticOutput a i c d (f false) (f true) P (encodedPair α hα₀ degree ψ) -
      idealOutput (ψ' ∘ i)) ≤ 2 * a.budget (pairedWitnesses clock (terminalBudget c d)) := by
  intro ψ' f
  have hf j x := ownedSelectedFamily_complete (M j) (weights j) (e j) (z j) (bX j) (bZ j) x
  have hg (x : Finset A × Ω) (hx : ¬ PairedBad clock (terminalBudget c d) x.1) j k :=
    ownedSelectedFamily_response clock j (M j) (hM j) (weights j) (e j) (z j) (bX j) (bZ j)
      (he j) (hz j) (hdX j) (hdZ j) (polynomialLabelKet α hα₀ degree) (hC j) (hFourier j) hx k
  have H := pairedStochasticOutput_traceNorm_le_event a i c d clock (f false) (f true)
    (hf false) (hf true) P hP α hα₀ degree hn hall ψ hψ hc hd
    (fun x hx j l => pairedSpan_of_ownedResponses α hα₀ degree (hg x hx false j) (hg x hx true l) ψ)
  exact H.trans (mul_le_mul_of_nonneg_left (pairedBadMass_le a clock _) (by norm_num))

end Law

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary
