/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Recovery.CleanRecovery

/-!
# Stochastic faults in a good recovery

The probability of a fault pattern in the recovery circuits, and the logical output of a good event.
-/

open Matrix QuantumCircuit
open scoped Matrix BigOperators

/-!
## Stochastic fault-pattern weights in physical recovery

Each pattern means a classical choice of where faults occur. Its
conditional Kraus operators need not be unitary and can preserve
interference between different amplitudes leading to the same outcome.
This is the CP stochastic model, not the signed fault expansion.
-/

namespace FTQCLean.AharonovBenOr

open RecoveryFaultSets (jointPair)

section Weighted

variable {R A : Type*} [Fintype R] [Fintype A]

theorem jointPair_smul_smul (a b : ℂ) (v w : R × A → ℂ) :
    jointPair (a • v) (b • w) = (star a * b) * jointPair v w := by
  simp only [jointPair, slicePair, Finset.mul_sum, Pi.smul_apply, smul_eq_mul, star_mul]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro x _
  ring

theorem jointPair_sqrtWeight (p : ℝ) (hp : 0 ≤ p) (v w : R × A → ℂ) :
    jointPair ((Real.sqrt p : ℂ) • v) ((Real.sqrt p : ℂ) • w) =
      (p : ℂ) * jointPair v w := by
  rw [jointPair_smul_smul, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
    Real.mul_self_sqrt hp]

/-- Summing any event of classical patterns recovers its classical
weight provided each conditional family is complete on the input. -/
theorem conditionalPattern_jointPair_sum {P K : Type*} [Fintype K]
    (good : Finset P) (weight : P → ℝ) (hp : ∀ p ∈ good, 0 ≤ weight p)
    (v w : P → K → R × A → ℂ) (z : ℂ)
    (h : ∀ p ∈ good, ∑ k, jointPair (v p k) (w p k) = z) :
    (∑ p ∈ good, ∑ k, jointPair ((Real.sqrt (weight p) : ℂ) • v p k)
      ((Real.sqrt (weight p) : ℂ) • w p k)) = ((∑ p ∈ good, weight p : ℝ) : ℂ) * z := by
  rw [Complex.ofReal_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p hmem
  simp only [jointPair_sqrtWeight _ (hp p hmem)]
  rw [← Finset.mul_sum, h p hmem]

end Weighted

/-- Composition of stochastic Kraus families in chronological order.
The second family may depend on the first Kraus index. This
normalizes the entire executed family, including discarded labels. -/
theorem kraus_conditional_gram {A B C J K : Type*} [Fintype B] [Fintype C]
    [Fintype J] [Fintype K] [DecidableEq A] [DecidableEq B]
    (U : J → Matrix B A ℂ) (V : J → K → Matrix C B ℂ)
    (hU : ∑ j, (U j)ᴴ * U j = 1) (hV : ∀ j, ∑ k, (V j k)ᴴ * V j k = 1) :
    (∑ jk : J × K, (V jk.1 jk.2 * U jk.1)ᴴ * (V jk.1 jk.2 * U jk.1)) = 1 := by
  classical
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ j, (U j)ᴴ * (∑ k, (V j k)ᴴ * V j k) * U j := by
      apply Finset.sum_congr rfl
      intro j _
      simp only [Matrix.mul_sum, Matrix.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = 1 := by simpa only [hV, Matrix.mul_one] using hU

/-- A fixed-length circuit of complete instruments. The outcome type
can vary with the location, so a clean gate can have just one label.
Sequence index zero acts first. -/
def chronologicalKraus {A : Type*} [Fintype A] [DecidableEq A] :
    {n : ℕ} → {K : Fin n → Type*} →
    ((i : Fin n) → K i → Matrix A A ℂ) → ((i : Fin n) → K i) → Matrix A A ℂ
  | 0, _, _, _ => 1
  | n + 1, _, step, u =>
      chronologicalKraus (fun i : Fin n => step i.succ) (fun i : Fin n => u i.succ) *
        step 0 (u 0)

theorem chronologicalKraus_complete {A : Type*} [Fintype A] [DecidableEq A]
    {n : ℕ} {K : Fin n → Type*} [∀ i, Fintype (K i)]
    (step : (i : Fin n) → K i → Matrix A A ℂ)
    (h : ∀ i, ∑ k, (step i k)ᴴ * step i k = 1) :
    (∑ u : (i : Fin n) → K i, (chronologicalKraus step u)ᴴ * chronologicalKraus step u) = 1 := by
  classical
  induction n with
  | zero =>
      simp [chronologicalKraus]
  | succ n ih =>
      rw [← Equiv.sum_comp (Fin.consEquiv K)]
      simpa only [Fin.consEquiv_apply, chronologicalKraus, Fin.cons_zero, Fin.cons_succ] using
        (kraus_conditional_gram (step 0)
          (fun _ => chronologicalKraus (fun i : Fin n => step i.succ))
          (h 0) (fun _ => ih _ (fun i => h i.succ)))

section Addressed

open AddressedFaultSupport ManyBody

variable {S : Type} [Fintype S] [DecidableEq S] {X : S → Type}
  [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]

/-- Evaluating the Kraus labels is literally the existing chronological
replacement product, with the original physical ports. -/
theorem chronologicalKraus_addressed {n : ℕ} {K : Fin n → Type*}
    (step : (i : Fin n) → K i → Step X) (u : (i : Fin n) → K i) :
    chronologicalKraus (fun i k => (step i k).op) u =
      evalHistory (List.ofFn fun i => step i (u i)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [List.ofFn_succ, chronologicalKraus, evalHistory, ih]

theorem addressedKraus_complete {n : ℕ} {K : Fin n → Type*} [∀ i, Fintype (K i)]
    (step : (i : Fin n) → K i → Step X)
    (h : ∀ i, ∑ k, (step i k).opᴴ * (step i k).op = 1) :
    (∑ u : (i : Fin n) → K i,
      (evalHistory (List.ofFn fun i => step i (u i)))ᴴ *
        evalHistory (List.ofFn fun i => step i (u i))) = 1 := by
  simpa only [chronologicalKraus_addressed] using
    chronologicalKraus_complete (fun i k => (step i k).op) h

/-- The gate chronology is the same on every Kraus label, so no
extra operation or silent rescheduling is introduced by this lift. -/
theorem addressedKraus_schedule {n : ℕ} {K : Fin n → Type*}
    (step : (i : Fin n) → K i → Step X) (g : Fin n → AddressedFaultSupport.Gate X)
    (h : ∀ i k, (step i k).gate = g i) (u : (i : Fin n) → K i) :
    (List.ofFn fun i => step i (u i)).map Step.gate = List.ofFn g := by
  rw [List.map_ofFn]
  exact congrArg List.ofFn (funext fun i => h i (u i))

/-- Unmarked locations have exactly one ideal outcome. Marked locations
carry the replacement's own labels, even if a replacement is zero. -/
def PatternLabel (marked : Bool) (K : Type) : Type :=
  if marked then K else Unit

noncomputable instance patternLabelFintype (marked : Bool) (K : Type) [Fintype K] :
    Fintype (PatternLabel marked K) := by
  cases marked
  · exact inferInstanceAs (Fintype Unit)
  · exact inferInstanceAs (Fintype K)

def nativePatternStep {K : Type} (marked : Bool) (g : AddressedFaultSupport.Gate X)
    (F : K → Matrix (Config X) (Config X) ℂ)
    (hF : ∀ k, F k ∈ ManyBody.supportedOperators X g.ports) : PatternLabel marked K → Step X :=
  match marked with
  | false => fun _ => .ideal g
  | true => fun k => .replaced g (F k) (hF k)

theorem nativePatternStep_gate {K : Type} (marked : Bool) (g : AddressedFaultSupport.Gate X)
    (F : K → Matrix (Config X) (Config X) ℂ)
    (hF : ∀ k, F k ∈ ManyBody.supportedOperators X g.ports) (k : PatternLabel marked K) :
    (nativePatternStep marked g F hF k).gate = g := by
  cases marked <;> rfl

theorem nativePatternStep_complete {K : Type} [Fintype K] (marked : Bool)
    (g : AddressedFaultSupport.Gate X)
    (F : K → Matrix (Config X) (Config X) ℂ)
    (hF : ∀ k, F k ∈ ManyBody.supportedOperators X g.ports)
    (hc : marked = true → ∑ k, (F k)ᴴ * F k = 1) :
    (∑ k : PatternLabel marked K,
      (nativePatternStep marked g F hF k).opᴴ * (nativePatternStep marked g F hF k).op) = 1 := by
  cases marked with
  | false =>
      change (∑ _ : Unit, g.opᴴ * g.op) = 1
      have hg : g.opᴴ * g.op = 1 := Matrix.mem_unitaryGroup_iff'.mp g.unitary
      simp [hg]
  | true => exact hc rfl

private theorem nativePatternStep_mem_faultPorts {K : Type} (marked : Bool)
    (g : AddressedFaultSupport.Gate X)
    (F : K → Matrix (Config X) (Config X) ℂ)
    (hF : ∀ k, F k ∈ ManyBody.supportedOperators X g.ports) (k : PatternLabel marked K)
    (rest : List (Step X)) (t : S) :
    t ∈ faultPorts (nativePatternStep marked g F hF k :: rest) ↔
      (marked = true ∧ t ∈ g.ports) ∨ t ∈ faultPorts rest := by
  cases marked <;> simp [nativePatternStep, faultPorts]

/-- Every internal Kraus label has the same set of physically marked
ports. Support cancellation is not allowed to shrink the location
pattern before the sparsity check. -/
theorem nativePattern_mem_faultPorts {n : ℕ} {K : Fin n → Type}
    (marked : Fin n → Bool) (g : Fin n → AddressedFaultSupport.Gate X)
    (F : (i : Fin n) → K i → Matrix (Config X) (Config X) ℂ)
    (hF : ∀ i k, F i k ∈ ManyBody.supportedOperators X (g i).ports)
    (u : (i : Fin n) → PatternLabel (marked i) (K i)) (t : S) :
    t ∈ faultPorts (List.ofFn fun i => nativePatternStep (marked i) (g i) (F i) (hF i) (u i)) ↔
      ∃ i, marked i = true ∧ t ∈ (g i).ports := by
  induction n with
  | zero => simp [faultPorts]
  | succ n ih =>
      rw [List.ofFn_succ, nativePatternStep_mem_faultPorts, Fin.exists_fin_succ, ih]

/-- A fixed classical location pattern has normalized internal
Kraus mass when each marked replacement is a complete family. -/
theorem nativePattern_complete {n : ℕ} {K : Fin n → Type} [∀ i, Fintype (K i)]
    (marked : Fin n → Bool) (g : Fin n → AddressedFaultSupport.Gate X)
    (F : (i : Fin n) → K i → Matrix (Config X) (Config X) ℂ)
    (hF : ∀ i k, F i k ∈ ManyBody.supportedOperators X (g i).ports)
    (hc : ∀ i, marked i = true → ∑ k, (F i k)ᴴ * F i k = 1) :
    let op (u : (i : Fin n) → PatternLabel (marked i) (K i)) :=
      evalHistory (List.ofFn fun i => nativePatternStep (marked i) (g i) (F i) (hF i) (u i))
    (∑ u, (op u)ᴴ * op u) = 1 := by
  dsimp only
  exact addressedKraus_complete _ (fun i =>
    nativePatternStep_complete (marked i) (g i) (F i) (hF i) (hc i))

/-- The same closed support region works for all internal Kraus
labels of a fixed admissible pattern. The prefactor can differ with
the label, but the ideal suffix and the support proof do not. -/
theorem nativePattern_factor_of_closed {n : ℕ} {K : Fin n → Type}
    (marked : Fin n → Bool) (g : Fin n → AddressedFaultSupport.Gate X)
    (F : (i : Fin n) → K i → Matrix (Config X) (Config X) ℂ)
    (hF : ∀ i k, F i k ∈ ManyBody.supportedOperators X (g i).ports)
    (D : Finset S) (hmarked : ∀ i, marked i = true → (g i).ports ⊆ D)
    (hclosed : ∀ i, Disjoint D (g i).ports ∨ (g i).ports ⊆ D)
    (u : (i : Fin n) → PatternLabel (marked i) (K i)) :
    let steps := List.ofFn fun i => nativePatternStep (marked i) (g i) (F i) (hF i) (u i)
    ∃ V ∈ ManyBody.supportedOperators X D, evalHistory steps = V * eval (List.ofFn g) := by
  let step (i : Fin n) (k : PatternLabel (marked i) (K i)) :=
    nativePatternStep (marked i) (g i) (F i) (hF i) k
  let steps := List.ofFn fun i => step i (u i)
  have hg := addressedKraus_schedule step g (fun i k =>
    nativePatternStep_gate (marked i) (g i) (F i) (hF i) k) u
  change steps.map Step.gate = List.ofFn g at hg
  have hf : faultPorts steps ⊆ D := by
    intro t ht
    obtain ⟨i, hm, hi⟩ := (nativePattern_mem_faultPorts marked g F hF u t).mp ht
    exact hmarked i hm hi
  have hregion : historyForward steps ⊆ D := by
    apply historyForward_subset_of_closed steps hf
    intro G hG
    rw [hg] at hG
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hG
    exact hclosed i
  obtain ⟨V, hV, heq⟩ := evalHistory_factor steps
  rw [hg] at heq
  exact ⟨V, ManyBody.supportedOperators_mono hregion hV, heq⟩

/-- A located stochastic pattern attached to an existing native
schedule. The type indexes the actual gates, not a surrogate circuit. -/
structure NativeKrausPattern (gs : List (AddressedFaultSupport.Gate X)) (K : Fin gs.length → Type)
    [∀ i, Fintype (K i)] where
  marked : Fin gs.length → Bool
  replacement : (i : Fin gs.length) → K i → Matrix (Config X) (Config X) ℂ
  supported : ∀ i k, replacement i k ∈ ManyBody.supportedOperators X (gs[i]).ports
  complete : ∀ i, marked i = true → ∑ k, (replacement i k)ᴴ * replacement i k = 1

namespace NativeKrausPattern

variable {gs : List (AddressedFaultSupport.Gate X)} {K : Fin gs.length → Type} [∀ i, Fintype (K i)]
  (P : NativeKrausPattern gs K)

def Outcome : Type :=
  (i : Fin gs.length) → PatternLabel (P.marked i) (K i)

noncomputable instance : Fintype P.Outcome :=
  inferInstanceAs (Fintype ((i : Fin gs.length) → PatternLabel (P.marked i) (K i)))

def step (i : Fin gs.length) (k : PatternLabel (P.marked i) (K i)) : Step X :=
  nativePatternStep (P.marked i) gs[i] (P.replacement i) (P.supported i) k

def steps (u : P.Outcome) : List (Step X) :=
  List.ofFn fun i => P.step i (u i)

def operator (u : P.Outcome) : Matrix (Config X) (Config X) ℂ :=
  evalHistory (P.steps u)

theorem steps_schedule (u : P.Outcome) : (P.steps u).map Step.gate = gs := by
  calc
    _ = List.ofFn (fun i => gs[i]) :=
      addressedKraus_schedule P.step _ (fun i k =>
        nativePatternStep_gate (P.marked i) gs[i] (P.replacement i) (P.supported i) k) u
    _ = gs := List.ofFn_getElem

theorem operator_complete :
    (∑ u : P.Outcome, (P.operator u)ᴴ * P.operator u) = 1 :=
  nativePattern_complete P.marked (fun i => gs[i]) P.replacement P.supported P.complete

theorem steps_faultPorts (u : P.Outcome) (t : S) :
    t ∈ faultPorts (P.steps u) ↔ ∃ i : Fin gs.length, P.marked i = true ∧ t ∈ (gs[i]).ports :=
  nativePattern_mem_faultPorts P.marked (fun i => gs[i]) P.replacement P.supported u t

end NativeKrausPattern

end Addressed

namespace RecoveryFaultSets

open FeedbackGate
open AddressedFaultSupport JointExtractionFault JointPhaseExtractionFault
open RecoveryFaultLocations RecoveryLaneFault

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

local notation "W" => Word I p
local notation "Env" => OtherPorts I p
local notation "Record" => Raw I p

noncomputable local instance patternEnvFintype : Fintype Env := inferInstance

/-- Use a complete native extraction pattern as an actual history
in the existing sparse-extraction proof, retaining its exact schedule. -/
def NativeKrausPattern.extractionHistory {s : Schedule I}
    {K : Fin (RepeatedExtraction.addressedExtraction (p := p) s.visits).length → Type}
    [∀ i, Fintype (K i)]
    (P : NativeKrausPattern (RepeatedExtraction.addressedExtraction (p := p) s.visits) K)
    (u : P.Outcome) : ExtractionHistory s p :=
  ⟨P.steps u, P.steps_schedule u⟩

/-- Use a native pattern on the real private tail including waits. -/
noncomputable def NativeKrausPattern.tailHistory {C : LinearCode (ZMod p) I} {q : ℕ}
    {order : List I} {waits : List (PrivateReports.Site I p)}
    {K : Fin (tailWithWaits C q order waits).length → Type} [∀ i, Fintype (K i)]
    (P : NativeKrausPattern (tailWithWaits C q order waits) K)
    (u : P.Outcome) : TailHistory C q order waits :=
  ⟨P.steps u, P.steps_schedule u⟩

/-- A single conditional outcome of the physical two-half operation.
The first workspace is kept and reports are selected at their final
ports, after both extraction operators and both tails. -/
noncomputable def physicalPatternOutcome {R : Type}
    (B C : LinearCode (ZMod p) I) (c : I → (ZMod p)ˣ) (bX bZ : W)
    (A D : Matrix (Input I p) (Input I p) ℂ)
    (T E : Matrix (Output I p) (Output I p) ℂ) (rx rz : Record)
    (v : R × W → ℂ) : (R × Env) × Output I p → ℂ :=
  selectBothFinal rx rz
    (phaseHalfInput C c bZ D E (keepEarlierPorts (runHalfInput B bX A T v)))

/-- Every pattern contributes exactly its classical weight once its
internal Kraus outcomes and both true final reports are exhausted.
A restricted event may be any subset of externally sampled patterns,
not a subset of the conditional measurement outcomes. -/
theorem physicalPattern_event_jointPair {R P K L J M : Type}
    [Fintype R] [Fintype K] [Fintype L] [Fintype J] [Fintype M]
    (B C : LinearCode (ZMod p) I) (c : I → (ZMod p)ˣ) (bX bZ : W)
    (A : P → K → Matrix (Input I p) (Input I p) ℂ)
    (T : P → L → Matrix (Output I p) (Output I p) ℂ)
    (D : P → K × L → J → Matrix (Input I p) (Input I p) ℂ)
    (E : P → K × L → M → Matrix (Output I p) (Output I p) ℂ)
    (good : Finset P) (weight : P → ℝ) (hw : ∀ a ∈ good, 0 ≤ weight a)
    (hA : ∀ a ∈ good, ∑ k, (A a k)ᴴ * A a k = 1)
    (hT : ∀ a ∈ good, ∑ l, (T a l)ᴴ * T a l = 1)
    (hD : ∀ a ∈ good, ∀ kl, ∑ j, (D a kl j)ᴴ * D a kl j = 1)
    (hE : ∀ a ∈ good, ∀ kl, ∑ m, (E a kl m)ᴴ * E a kl m = 1)
    (v w : R × W → ℂ) :
    let ψ (a : P) (kl : K × L) (jm : J × M) (rs : Record × Record) (x : R × W → ℂ) :=
      (Real.sqrt (weight a) : ℂ) •
        physicalPatternOutcome B C c bX bZ (A a kl.1) (D a kl jm.1)
          (T a kl.2) (E a kl jm.2) rs.1 rs.2 x
    (∑ a ∈ good, ∑ kl : K × L, ∑ jm : J × M, ∑ rs : Record × Record,
      jointPair (ψ a kl jm rs v) (ψ a kl jm rs w)) =
        ((∑ a ∈ good, weight a : ℝ) : ℂ) * jointPair v w := by
  classical
  dsimp only
  rw [Complex.ofReal_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a ha
  simp only [jointPair_sqrtWeight _ (hw a ha)]
  simp_rw [← Finset.mul_sum]
  congr 1
  exact twoHalf_report_kraus_jointPair B C c bX bZ (A a) (T a) (D a) (E a)
    (hA a ha) (hT a ha) (hD a ha) (hE a ha) v w

end RecoveryFaultSets

end FTQCLean.AharonovBenOr

/-!
## Logical output of a stochastic good recovery event

A good event is decided by original physical occurrences, not by raw
measurement outcomes. Every internal Kraus label and both final
reports are kept in the event sum. Supplied clean resources and a
terminal clean recovery pair remain explicit assumptions.
-/

namespace FTQCLean.AharonovBenOr.RecoveryFaultSets

open FeedbackGate
open AddressedFaultSupport JointExtractionFault JointPhaseExtractionFault
open RecoveryFaultLocations RecoveryLaneFault

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

local notation "W" => Word I p
local notation "Env" => OtherPorts I p
local notation "Record" => Raw I p
local notation "Ports" => PrivateReports.Site I p

noncomputable local instance goodEnvFintype : Fintype Env := inferInstance

/-- The four masks refer to the extraction and the tail of each half.
Do not collapse them to a gate count: one gate may touch multiple ports. -/
structure RecoveryMasks (I : Type) where
  ditExtract : Finset I
  ditTail : Finset I
  phaseExtract : Finset I
  phaseTail : Finset I

namespace RecoveryMasks

/-- The mask before the second half's private tail. -/
def beforePhaseTail (m : RecoveryMasks I) : Finset I :=
  (m.ditExtract ∪ m.ditTail) ∪ m.phaseExtract

def terminal (m : RecoveryMasks I) : Finset I :=
  m.beforePhaseTail ∪ m.phaseTail

/-- All three physical budget tests, including nonzero input errors. -/
structure Good (m : RecoveryMasks I) (e z : W) (qX qZ : ℕ) : Prop where
  dit : phaseBudget m.ditExtract e ≤ qX
  phase : phaseBudget m.beforePhaseTail z ≤ qZ
  terminalDit : m.terminal.card ≤ qX
  terminalPhase : m.terminal.card ≤ qZ

/-- The good predicate can be checked on label-independent
overestimates of the physical masks. -/
theorem Good.of_subset {m n : RecoveryMasks I} {e z : W} {qX qZ : ℕ}
    (h : n.Good e z qX qZ) (hX : m.ditExtract ⊆ n.ditExtract)
    (hT : m.ditTail ⊆ n.ditTail) (hZ : m.phaseExtract ⊆ n.phaseExtract)
    (hU : m.phaseTail ⊆ n.phaseTail) : m.Good e z qX qZ := by
  have hp : m.beforePhaseTail ⊆ n.beforePhaseTail :=
    Finset.union_subset_union (Finset.union_subset_union hX hT) hZ
  have ht : m.terminal ⊆ n.terminal := Finset.union_subset_union hp hU
  refine ⟨?_, ?_, (Finset.card_le_card ht).trans h.terminalDit,
    (Finset.card_le_card ht).trans h.terminalPhase⟩
  · have hh := h.dit
    rw [phaseBudget_eq_card_union] at hh ⊢
    exact (Finset.card_le_card (Finset.union_subset_union (Finset.Subset.rfl) hX)).trans hh
  · have hh := h.phase
    rw [phaseBudget_eq_card_union] at hh ⊢
    exact (Finset.card_le_card (Finset.union_subset_union (Finset.Subset.rfl) hp)).trans hh

/-- With zero incoming errors both earlier tests can be
discharged by the terminal union radii. -/
theorem good_zero_iff (m : RecoveryMasks I) (qX qZ : ℕ) :
    m.Good (0 : W) 0 qX qZ ↔ m.terminal.card ≤ min qX qZ := by
  constructor
  · intro h
    exact le_min h.terminalDit h.terminalPhase
  · intro h
    have hX := h.trans (min_le_left qX qZ)
    have hZ := h.trans (min_le_right qX qZ)
    have h0 : wordSupport (0 : W) = ∅ := by ext i; simp [wordSupport]
    have hdit : m.ditExtract ⊆ m.terminal :=
      Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left)
    have hphase : m.beforePhaseTail ⊆ m.terminal := Finset.subset_union_left
    refine ⟨?_, ?_, hX, hZ⟩
    · simpa only [phaseBudget_eq_card_union, h0, Finset.empty_union] using
        (Finset.card_le_card hdit).trans hX
    · simpa only [phaseBudget_eq_card_union, h0, Finset.empty_union] using
        (Finset.card_le_card hphase).trans hZ

end RecoveryMasks

/-- The exact chronology-backed mask associated to one executed
selection of the four physical Kraus families. -/
def historyMasks {B C : LinearCode (ZMod p) I} {qX qZ : ℕ} {sX sZ : Schedule I}
    {waitsX waitsZ : List Ports} (HX : ExtractionHistory sX p)
    (TX : TailHistory B qX sX.order waitsX)
    (HZ : ExtractionHistory sZ p) (TZ : TailHistory C qZ sZ.order waitsZ) : RecoveryMasks I :=
  ⟨HX.coordinates, TX.coordinates, HZ.coordinates, TZ.coordinates⟩

/-- Extraction coordinates of an actual native pattern do not
depend on the selected internal Kraus label. -/
theorem nativeExtraction_coordinates_eq {s : Schedule I}
    {K : Fin (RepeatedExtraction.addressedExtraction (p := p) s.visits).length → Type}
    [∀ i, Fintype (K i)]
    (P : FTQCLean.AharonovBenOr.NativeKrausPattern
      (RepeatedExtraction.addressedExtraction (p := p) s.visits) K)
    (u v : P.Outcome) :
    (NativeKrausPattern.extractionHistory P u).coordinates =
      (NativeKrausPattern.extractionHistory P v).coordinates := by
  have h : faultPorts (P.steps u) = faultPorts (P.steps v) := by
    ext t
    rw [P.steps_faultPorts, P.steps_faultPorts]
  change (faultPorts (P.steps u)).image Prod.snd = (faultPorts (P.steps v)).image Prod.snd
  rw [h]

/-- In a tail, lanes are the first rather than the second port
coordinate; all wait locations are retained in the executed list. -/
theorem nativeTail_coordinates_eq {C : LinearCode (ZMod p) I} {q : ℕ}
    {order : List I} {waits : List Ports}
    {K : Fin (tailWithWaits C q order waits).length → Type} [∀ i, Fintype (K i)]
    (P : FTQCLean.AharonovBenOr.NativeKrausPattern (tailWithWaits C q order waits) K)
    (u v : P.Outcome) :
    (NativeKrausPattern.tailHistory P u).coordinates =
      (NativeKrausPattern.tailHistory P v).coordinates := by
  have h : faultPorts (P.steps u) = faultPorts (P.steps v) := by
    ext t
    rw [P.steps_faultPorts, P.steps_faultPorts]
  change (faultPorts (P.steps u)).image Prod.fst = (faultPorts (P.steps v)).image Prod.fst
  rw [h]

/-- Substitute the four actual history operators into the ambient
stochastic outcome. No projection onto a provisional raw bank is
inserted: the selector is applied only after the second full tail. -/
noncomputable def historyOutcome {R : Type}
    {B C : LinearCode (ZMod p) I} {qX qZ : ℕ} {sX sZ : Schedule I}
    {waitsX waitsZ : List Ports}
    (HX : ExtractionHistory sX p) (TX : TailHistory B qX sX.order waitsX)
    (HZ : ExtractionHistory sZ p) (TZ : TailHistory C qZ sZ.order waitsZ)
    (c : I → (ZMod p)ˣ) (bX bZ : W) (rs : Record × Record) (v : R × W → ℂ) :
    (R × Env) × Output I p → ℂ :=
  physicalPatternOutcome B C c bX bZ (evalHistory HX.steps) (evalHistory HZ.steps)
    (evalHistory TX.steps) (evalHistory TZ.steps) rs.1 rs.2 v

theorem historyOutcome_mem_stitchedWeylSpan {R : Type}
    {B C : LinearCode (ZMod p) I} {qX qZ : ℕ} {sX sZ : Schedule I}
    {waitsX waitsZ : List Ports}
    (HX : ExtractionHistory sX p) (TX : TailHistory B qX sX.order waitsX)
    (HZ : ExtractionHistory sZ p) (TZ : TailHistory C qZ sZ.order waitsZ)
    (c : I → (ZMod p)ˣ) (e z bX bZ : W)
    (hg : (historyMasks HX TX HZ TZ).Good e z qX qZ)
    (hB : ((2 * qX + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (B : Set W))
    (hC : ((2 * qZ + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set W))
    (ψ : R × W → ℂ) (hψ : ∀ y, ψ y ≠ 0 → y.2 ∈ B)
    (hF : ∀ y, wordAction (weightedFourierCircuit p c).op ψ y ≠ 0 → y.2 ∈ C)
    (rs : Record × Record) :
    historyOutcome HX TX HZ TZ c bX bZ rs (dataWeyl e z ψ) ∈
      stitchedWeylSpan (historyMasks HX TX HZ TZ).terminal ψ := by
  unfold historyOutcome physicalPatternOutcome
  rw [← dualHalfRun_eq_phaseHalfInput HZ TZ c bZ, selectBothFinal_dualHalfRun,
    runHalfInput_weyl B e z bX _ _ ψ hψ]
  exact stitched_extraction_tail_histories HX TX HZ TZ c e z bX bZ hg.dit hB hg.phase hC
    ψ hψ hF rs.1 rs.2

/-- Matrix entry after the actual terminal clean pair and trace over
both previous and both terminal workspaces. -/
noncomputable def recoveryTraceEntry {R : Type}
    (B C : LinearCode (ZMod p) I) (qX qZ : ℕ) (sX sZ : Schedule I)
    (c : I → (ZMod p)ˣ) (bTX bTZ : W) (w : (R × Env) × Output I p → ℂ)
    (r r' : R) (x x' : W) : ℂ :=
  let out := cleanWeylKet B C qX qZ sX sZ c bTX bTZ (keepBothEarlier w)
  ∑ u : Env × Env, ∑ t : Env, ∑ v : Env,
    out (((r, u), t), outputSplit.symm (x, v)) *
      star (out (((r', u), t), outputSplit.symm (x', v)))

/-- A coarse pattern weight scales the whole ket coherently. Its
terminal reduced operator has the same logical entries, with the
subnormalized branch mass, for every true report. -/
theorem weighted_history_traceEntry {R : Type} [Fintype R]
    {B C : LinearCode (ZMod p) I} {qX qZ : ℕ} {sX sZ : Schedule I}
    {waitsX waitsZ : List Ports}
    (HX : ExtractionHistory sX p) (TX : TailHistory B qX sX.order waitsX)
    (HZ : ExtractionHistory sZ p) (TZ : TailHistory C qZ sZ.order waitsZ)
    (c : I → (ZMod p)ˣ) (e z bX bZ bTX bTZ : W)
    (hg : (historyMasks HX TX HZ TZ).Good e z qX qZ)
    (hB : ((2 * qX + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (B : Set W))
    (hC : ((2 * qZ + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set W))
    (ψ : R × W → ℂ) (hψ : ∀ y, ψ y ≠ 0 → y.2 ∈ B)
    (hF : ∀ y, wordAction (weightedFourierCircuit p c).op ψ y ≠ 0 → y.2 ∈ C)
    (hunit : jointPair ψ ψ = 1) (a : ℂ) (rs : Record × Record) (r r' : R) (x x' : W) :
    let w := a • historyOutcome HX TX HZ TZ c bX bZ rs (dataWeyl e z ψ)
    recoveryTraceEntry B C qX qZ sX sZ c bTX bTZ w r r' x x' =
      jointPair w w * (ψ (r, x) * star (ψ (r', x'))) := by
  dsimp only
  exact stitchedGoodSpan_traceEntry B C qX qZ sX sZ c bTX bTZ
    (historyMasks HX TX HZ TZ).terminal hg.terminalDit hg.terminalPhase hB hC ψ hψ hF hunit _
    (Submodule.smul_mem _ a
      (historyOutcome_mem_stitchedWeylSpan HX TX HZ TZ c e z bX bZ hg hB hC ψ hψ hF rs))
    r r' x x'

/-- The incoming Weyl displacement does not alter event normalization. -/
theorem dataWeyl_jointPair {R : Type} [Fintype R]
    (e z : W) (v w : R × W → ℂ) :
    jointPair (dataWeyl e z v) (dataWeyl e z w) = jointPair v w := by
  classical
  unfold jointPair
  apply Finset.sum_congr rfl
  intro r _
  unfold slicePair
  rw [← Equiv.sum_comp (Equiv.addRight e)]
  apply Finset.sum_congr rfl
  intro x _
  change star (QuditPauli.phaseChar p (z ⬝ᵥ (x + e - e)) * v (r, x + e - e)) *
    (QuditPauli.phaseChar p (z ⬝ᵥ (x + e - e)) * w (r, x + e - e)) =
      star (v (r, x)) * w (r, x)
  rw [add_sub_cancel_right, star_mul]
  let a := z ⬝ᵥ x
  let η := QuditPauli.phaseChar p a
  have hη : star η * η = 1 := by
    change star (QuditPauli.phaseChar p a) * QuditPauli.phaseChar p a = 1
    rw [GenPauli.star_addChar, ← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]
  change (star (v (r, x)) * star η) * (η * w (r, x)) = _
  calc
    _ = (star η * η) * (star (v (r, x)) * w (r, x)) := by ring
    _ = _ := by rw [hη, one_mul]

/-- Every admissible classical pattern contributes its probability
times the same decoded logical/reference operator. This is a joint
statement about physical correctness and event normalization. -/
theorem stochasticGoodRecovery_traceEntry {R P K L J M : Type}
    [Fintype R] [Fintype K] [Fintype L] [Fintype J] [Fintype M]
    {B C : LinearCode (ZMod p) I} {qX qZ : ℕ} {sX sZ : Schedule I}
    {waitsX waitsZ : List Ports}
    (HX : P → K → ExtractionHistory sX p)
    (TX : P → L → TailHistory B qX sX.order waitsX)
    (HZ : P → K × L → J → ExtractionHistory sZ p)
    (TZ : P → K × L → M → TailHistory C qZ sZ.order waitsZ)
    (c : I → (ZMod p)ˣ) (e z bX bZ bTX bTZ : W)
    (good : Finset P) (weight : P → ℝ) (hw : ∀ a ∈ good, 0 ≤ weight a)
    (hA : ∀ a ∈ good, ∑ k, (evalHistory (HX a k).steps)ᴴ * evalHistory (HX a k).steps = 1)
    (hT : ∀ a ∈ good, ∑ l, (evalHistory (TX a l).steps)ᴴ * evalHistory (TX a l).steps = 1)
    (hD : ∀ a ∈ good, ∀ kl, ∑ j,
      (evalHistory (HZ a kl j).steps)ᴴ * evalHistory (HZ a kl j).steps = 1)
    (hE : ∀ a ∈ good, ∀ kl, ∑ m,
      (evalHistory (TZ a kl m).steps)ᴴ * evalHistory (TZ a kl m).steps = 1)
    (hg : ∀ a ∈ good, ∀ (kl : K × L) (jm : J × M),
      (historyMasks (HX a kl.1) (TX a kl.2) (HZ a kl jm.1) (TZ a kl jm.2)).Good e z qX qZ)
    (hB : ((2 * qX + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (B : Set W))
    (hC : ((2 * qZ + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set W))
    (ψ : R × W → ℂ) (hψ : ∀ y, ψ y ≠ 0 → y.2 ∈ B)
    (hF : ∀ y, wordAction (weightedFourierCircuit p c).op ψ y ≠ 0 → y.2 ∈ C)
    (hunit : jointPair ψ ψ = 1) (r r' : R) (x x' : W) :
    let w (a : P) (kl : K × L) (jm : J × M) (rs : Record × Record) :=
      (Real.sqrt (weight a) : ℂ) • historyOutcome (HX a kl.1) (TX a kl.2) (HZ a kl jm.1)
        (TZ a kl jm.2) c bX bZ rs (dataWeyl e z ψ)
    (∑ a ∈ good, ∑ kl : K × L, ∑ jm : J × M, ∑ rs : Record × Record,
      recoveryTraceEntry B C qX qZ sX sZ c bTX bTZ (w a kl jm rs) r r' x x') =
      ((∑ a ∈ good, weight a : ℝ) : ℂ) * (ψ (r, x) * star (ψ (r', x'))) := by
  classical
  intro w
  have hmass : (∑ a ∈ good, ∑ kl : K × L, ∑ jm : J × M, ∑ rs : Record × Record,
      jointPair (w a kl jm rs) (w a kl jm rs)) = ((∑ a ∈ good, weight a : ℝ) : ℂ) := by
    have H := physicalPattern_event_jointPair B C c bX bZ
      (fun a k => evalHistory (HX a k).steps) (fun a l => evalHistory (TX a l).steps)
      (fun a kl j => evalHistory (HZ a kl j).steps) (fun a kl m => evalHistory (TZ a kl m).steps)
      good weight hw hA hT hD hE (dataWeyl e z ψ) (dataWeyl e z ψ)
    rw [dataWeyl_jointPair, hunit, mul_one] at H
    exact H
  rw [← hmass]
  simp only [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro kl _
  apply Finset.sum_congr rfl
  intro jm _
  apply Finset.sum_congr rfl
  intro rs _
  exact weighted_history_traceEntry (HX a kl.1) (TX a kl.2) (HZ a kl jm.1) (TZ a kl jm.2)
    c e z bX bZ bTX bTZ (hg a ha kl jm) hB hC ψ hψ hF hunit _ rs r r' x x'

end FTQCLean.AharonovBenOr.RecoveryFaultSets
