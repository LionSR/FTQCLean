/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Recovery.HalfInputNormalization

/-!
# Stochastic fault-pattern weights in physical recovery

Each pattern means a classical choice of where faults occur. Its
conditional Kraus operators need not be unitary and can preserve
interference between different amplitudes leading to the same outcome.
This is the CP stochastic model, not the signed fault expansion.
-/

open Matrix QuantumCircuit
open scoped Matrix BigOperators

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
