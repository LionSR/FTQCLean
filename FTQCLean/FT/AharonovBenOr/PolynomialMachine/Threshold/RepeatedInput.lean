/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Basis.Threshold
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Threshold.Threshold

/-!
# Thresholds with repeated external inputs

The clean and noisy input interface of the polynomial machine, and its stochastic and general-noise
thresholds.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

open LevelReduction ReversibleArithmetic PolynomialMachine RecoveryFaultSets

noncomputable section

variable {p : ℕ} [Fact p.Prime] {I J X Y Z : Type}

local notation "κ" => ZMod p
local notation "Σp" => fieldPorts p
local notation "G₁" => polynomialAlphabet p
local notation "C₁" => cell p
local notation "∅ₚ" => vacuum p
local notation "Wₚ" => registers p

variable [Fintype I] [DecidableEq I] (f : PolynomialFrame I p)

local notation "Wd" => (I → ZMod p)
local notation "Letters" => Layout.many I (cell p)
local notation "Low" => reedSolomon f.points (f.degree + 1)
local notation "High" => reedSolomon f.points (2 * f.degree + 1)

section

variable [Nonempty I] (hp : 0 < f.degree) (hk : 0 < f.budget) (hb : f.budget = 1)

local notation "Γi" => positionsOf I
local notation "Ωb" => words Γi Σp
local notation "Pc" => polynomialCoding f hp hk

/-!
## The noisy loader meets the native polynomial cut

The output column on each external basis value is the corresponding
column of a correctable writer. This assertion also covers arbitrary
changes on the input sites allocated to damaged previous levels.
-/

omit [Nonempty I] in
theorem window_slice (a : κ) {s : Finset I} {M : Matrix Wd Unit ℂ}
    (h : M ∈ Window s (f.encodeWord * freshState a)) :
    ∃ E ∈ Window s f.encodeWord, M = E * freshState a := by
  induction h using Submodule.span_induction with
  | mem M hm =>
    obtain ⟨D, hd, rfl⟩ := hm
    exact ⟨_, Submodule.subset_span ⟨D, hd, rfl⟩, (Matrix.mul_assoc _ _ _).symm⟩
  | zero => exact ⟨0, Submodule.zero_mem _, (Matrix.zero_mul _).symm⟩
  | add M N _ _ hm hn =>
    obtain ⟨E, he, rfl⟩ := hm
    obtain ⟨F, hf, rfl⟩ := hn
    exact ⟨_, Submodule.add_mem _ he hf, (Matrix.add_mul _ _ _).symm⟩
  | smul z M _ hm =>
    obtain ⟨E, he, rfl⟩ := hm
    exact ⟨_, Submodule.smul_mem _ z he, (Matrix.smul_mul _ _ _).symm⟩

theorem linear_sector : LinearWrites Pc :=
  ⟨Submodule.zero_mem (f.sector f.budget),
    fun _ _ => (f.sector f.budget).add_mem, fun z _ => (f.sector f.budget).smul_mem z⟩

theorem loader_supplies : LevelReduction.Reader.Supplies Pc 1 f.physicalLoader.net := by
  intro n s hs T ht x a hx
  have ht' : f.physicalLoader.act n T := ⟨_, ht, rfl⟩
  obtain ⟨t, hts, hm⟩ := f.physicalLoader_window (s := s) (x := x) (a := a) ht' hs hx
  obtain ⟨E, he, hE⟩ := f.window_slice a hm
  refine ⟨E, f.window_sector (hts.trans (hs.trans hk)) he, ?_⟩
  intro y
  exact (fresh_column x T y ()).symm.trans
    ((congrArg (fun M => M y ()) hE).trans (fresh_column a E y ()))

/-!
## Common physical library including both interfaces

The maximum width covers a working recipe, a raw-input panel
and a decoder panel. The reserved daughter names are disjoint
from the operations at their respective parent.
-/

section

local instance in29Inst1 : Nonempty (positionsOf I).Carrier := inferInstanceAs (Nonempty I)

local notation "D₁" => jointScripts f hp hk hb
local notation "P₁" => jointRecipes f hp hk hb

def writeSlots := LevelReduction.Reader.slots f.physicalLoader.net 0

def actualLoader : LevelReduction.Reader G₁ Γi f.writeSlots :=
  LevelReduction.Reader.install f.physicalLoader.net 0 f.physicalLoader.timed (0 : κ)

theorem actualLoader_writes : f.actualLoader.Writes Pc 1 :=
  LevelReduction.Reader.install_writes _ _ _ _ (f.linear_sector hp hk) (f.loader_supplies hp hk)

def boundarySlots := max (D₁).slots (max f.writeSlots (f.readSlots 0))

def fullBook : Book G₁ Γi (f.boundarySlots hp hk hb) :=
  (P₁).widen (LevelReduction.widen (le_max_left _ _))

def fullLoader : LevelReduction.Reader G₁ Γi (f.boundarySlots hp hk hb) :=
  f.actualLoader.widen (LevelReduction.widen ((le_max_left _ _).trans (le_max_right _ _)))

def fullDecoder : LevelReduction.Reader G₁ Γi (f.boundarySlots hp hk hb) :=
  (f.actualReader 0).widen (LevelReduction.widen ((le_max_right _ _).trans (le_max_right _ _)))

local notation "n₁" => boundarySlots f hp hk hb
local notation "P₃" => fullBook f hp hk hb
local notation "L₃" => fullLoader f hp hk hb
local notation "R₃" => fullDecoder f hp hk hb

theorem boundary_pos : 1 ≤ n₁ := (D₁).slots_pos.trans (le_max_left _ _)

theorem full_rule : (P₃).LocalRule (Pc).cut 1 :=
  Book.LocalRule.widen _ (c := Pc) (f.joint_rule hp hk hb)

theorem full_schedule : (P₃).Schedule f.machineTime (D₁).capacity :=
  Book.Schedule.widen _ (f.joint_schedule hp hk hb)

theorem full_aligned : (P₃).Aligned (companion p) :=
  Book.Aligned.widen _ (f.aligned hp hk hb)

theorem full_writes : (L₃).Writes Pc 1 :=
  LevelReduction.Reader.Writes.widen _ (f.actualLoader_writes hp hk)

theorem full_correct : (R₃).Correct Pc 1 :=
  LevelReduction.Reader.Correct.widen _ (f.actualReader_correct hp hk 0)

end

/-!
## A fixed positive general-noise threshold for the polynomial library

Every clocked physical occurrence receives an arbitrary CPTP channel.
Only the local diamond deviations are bounded. This also covers the
channel of an approximate implementation with different internal gates.
-/

section

open SignedClock

variable {B : Ports} {O : Type} [Fintype J] [DecidableEq J] [DecidableEq O] [Fintype O]

local notation "D" => jointScripts f hp hk hb
local notation "B₁" => jointRecipes f hp hk hb

theorem coherent_threshold :
    0 < limit (D).slots ∧ ∀ ε : ℝ, 0 < ε →
      ∀ v : Net G₁ J LevelReduction.start B, v.Numbered → v.Timed →
      ∀ read : LevelReduction.Wire B Σp → O,
      let r := depth 1 v.events.length ε
      (B₁).Overhead f.machineTime (D).capacity 1 (min (ε / 2) (1 / 2)) r v ∧
      ((B₁).physical r v).Numbered ∧ ((B₁).physical r v).Timed ∧
      (B₁).CoherentAccuracy Pc r v read (limit (D).slots) ε := by
  refine ⟨limit_pos _, ?_⟩
  intro ε hε v hn ht read
  exact Book.LocalRule.coherent_threshold (c := Pc) (f.joint_rule hp hk hb)
    (f.joint_schedule hp hk hb) f.machineTime_pos (D).capacity_pos
    (D).slots_pos (by decide) v (polynomial_complete v) hn ht read hε

theorem coherent_uniform (v : X → Net G₁ J LevelReduction.start B)
    (hn : ∀ x, (v x).Numbered) (ht : ∀ x, (v x).Timed)
    (read : LevelReduction.Wire B Σp → O) {ε : ℝ} (hε : 0 < ε) :
    let r := depth 1 (Fintype.card J) ε
    ∀ x, (B₁).Overhead f.machineTime (D).capacity 1 (min (ε / 2) (1 / 2)) r (v x) ∧
      (B₁).CoherentAccuracy Pc r (v x) read (limit (D).slots) ε := by
  intro r x
  have h := (f.coherent_threshold hp hk hb).2 ε hε (v x) (hn x) (ht x) read
  dsimp only at h
  rw [(hn x).count] at h
  exact ⟨h.1, h.2.2.2⟩

end

end

section

open SignedClock

namespace Thirteen

attribute [local instance] prime
attribute [local irreducible] SignedClock.limit

/-!
## General independent local noise on the thirteen-site simulation

The bound is uniform over actual post-gate channels of a given
diamond radius and over local approximations of the gates themselves.
-/

section

theorem coherentRate_pos : 0 < (limit synchronized.slots) :=
  limit_pos synchronized.slots

variable {O : Type} {B : Ports} [Fintype J] [DecidableEq J] [Fintype O] [DecidableEq O]

theorem local_approximation (v : Net (polynomialAlphabet 17) J LevelReduction.start B)
    (hn : v.Numbered) (ht : v.Timed)
    (read : LevelReduction.Wire B (fieldPorts 17) → O) {ε : ℝ} (hε : 0 < ε) :
    let r := depth 1 v.events.length ε
    0 < (limit synchronized.slots) ∧
    secured.Overhead frame.machineTime synchronized.capacity 1 (min (ε / 2) (1 / 2)) r v ∧
    (secured.physical r v).Numbered ∧ (secured.physical r v).Timed ∧
    secured.CoherentAccuracy comparison r v read (limit synchronized.slots) ε :=
  ⟨coherentRate_pos,
    (frame.coherent_threshold positive radius Thirteen.single).2 ε hε v hn ht read⟩

theorem general_noise (v : Net (polynomialAlphabet 17) J LevelReduction.start B)
    (hn : v.Numbered) (ht : v.Timed)
    (read : LevelReduction.Wire B (fieldPorts 17) → O) {ε : ℝ} (hε : 0 < ε) :
    let r := depth 1 v.events.length ε
    0 < (limit synchronized.slots) ∧
    secured.Overhead frame.machineTime synchronized.capacity 1 (min (ε / 2) (1 / 2)) r v ∧
    (secured.physical r v).Numbered ∧ (secured.physical r v).Timed ∧
    ∀ η : ℝ, 0 ≤ η → η < (limit synchronized.slots) →
      ∀ d : PostGate (polynomialAlphabet 17) (secured.Occurrence r v), d.Within η →
        let out := secured.executed comparison r v read d.after
        IsProbDist out ∧ statDist out (v.expected read) ≤ ε := by
  intro r
  obtain ⟨hq, ho, hn, ht, h⟩ := local_approximation v hn ht read hε
  exact ⟨hq, ho, hn, ht, fun _ h₀ h₁ _ hd => Book.CoherentAccuracy.post h h₀ h₁ _ hd⟩

end

/-!
## Transfer between gate sets through the thirteen-site library

The target gate set is fixed before the input or accuracy. Its local
implementation needs one constant tolerance. The source compiler is
used at inverse-volume precision.
-/

section

variable {K H : Alphabet (fieldPorts 17)} {s₀ t₀ w₀ s₁ t₁ w₁ : ℕ} {μ ε : ℝ}
    {O : Type} {B : Ports} [DecidableEq J] [Fintype O] [DecidableEq O]

theorem translated_noise {U : Implementation (polynomialAlphabet 17) H s₁}
    (hu : U.Fits t₁ w₁) (he : U.Approximates μ)
    (hμ : 0 ≤ μ) (hq : μ < limit synchronized.slots)
    (u : Net K J LevelReduction.start B) (hn : u.events.Nodup) (ht : u.Timed)
    (read : LevelReduction.Wire B (fieldPorts 17) → O) (hε : 0 < ε)
    {L : Implementation K (polynomialAlphabet 17) s₀} (hl : L.Fits t₀ w₀)
    (ha : L.Approximates (sourceTolerance u.events.length ε)) :
    let r := depth 1 (L.compile u).events.length (ε / 2)
    let z := secured.translate L U r u
    0 < reducedRate (limit synchronized.slots) μ s₁ ∧
      z.TranslationCost u s₀ t₀ w₀ s₁ t₁ w₁ synchronized.slots
        frame.machineTime synchronized.capacity 1 (min (ε / 2 / 2) (1 / 2)) ∧
      z.Reliable (read ∘ comparison.outcome r B) (u.expected read)
        (reducedRate (limit synchronized.slots) μ s₁) ε :=
  Book.LocalRule.translation (c := comparison) (frame.joint_rule positive radius Thirteen.single)
    ready frame.machineTime_pos synchronized.capacity_pos synchronized.slots_pos (by decide)
    hu he hμ hq u hn ht hl ha (polynomial_complete _) read hε

end

end Thirteen

end

section

open PhysicalClock

/-!
## A polynomial-code threshold from external input to physical output

The machine is fixed before the supplied word, chosen report,
fault-record law and joint operations. In particular its input
count and running time are bounded in terms of the corresponding
source quantities and its volume.
-/

section

theorem polynomial_small (p : ℕ) [Fact p.Prime] : Entrance.Small (polynomialAlphabet p) := by
  intro g
  rcases g with ⟨_ | _, _⟩ | g
  · change max (Fintype.card Unit) (Fintype.card Unit) ≤ 3
    decide
  · change max (Fintype.card (Option Unit)) (Fintype.card (Option Unit)) ≤ 3
    decide
  change max (Fintype.card (Extra.input g)) (Fintype.card (Extra.output g)) ≤ 3
  have h₀ : Fintype.card LevelReduction.start ≤ 3 := by decide
  have h₁ : Fintype.card LevelReduction.one ≤ 3 := by decide
  have h₃ : Fintype.card three ≤ 3 := by decide
  cases g
  · exact max_le h₁ h₁
  · exact max_le h₃ h₃
  · exact max_le h₀ h₁
  · exact max_le h₁ h₀

variable [Nonempty I] (hp : 0 < f.degree) (hk : 0 < f.budget) (hb : f.budget = 1)

local notation "Γi" => positionsOf I
local notation "Ωb" => words Γi Σp
local notation "Pc" => polynomialCoding f hp hk

local instance in31Inst1 : Nonempty (positionsOf I).Carrier := inferInstanceAs (Nonempty I)

local notation "D₁" => jointScripts f hp hk hb
local notation "P₁" => jointRecipes f hp hk hb
local notation "n₁" => boundarySlots f hp hk hb
local notation "P₃" => fullBook f hp hk hb
local notation "L₃" => fullLoader f hp hk hb
local notation "R₃" => fullDecoder f hp hk hb

variable {A B : Ports} [Nonempty A] [Nonempty B]
    [Fintype J] [DecidableEq J]

omit [DecidableEq J] in
theorem full_bounds (u : Net G₁ J A B) (hn : u.Numbered) (ht : u.Timed)
    {ε : ℝ} (hε : 0 < ε) :
    Entrance.Bounds P₃ L₃ R₃ f.machineTime (D₁).capacity 1 ε (depth 1 (Entrance.volume u) ε) u :=
  Entrance.bounds P₃ L₃ R₃ f.machineTime_pos (D₁).capacity_pos (f.boundary_pos hp hk hb)
    (by decide) hε (polynomial_small p)
    (Entrance.cost P₃ L₃ R₃ (f.full_schedule hp hk hb) f.machineTime_pos (D₁).capacity_pos
      (f.boundary_pos hp hk hb) (by decide) ε u hn ht)

theorem full_stochastic (u : Net G₁ J A B) (hn : u.Numbered) (ht : u.Timed)
    {ε : ℝ} (hε : 0 < ε) :
    let r := depth 1 (Entrance.volume u) ε
    ∃ ho : Entrance.Bounds P₃ L₃ R₃ f.machineTime (D₁).capacity 1 ε r u,
      Fintype.card (Entrance.Occurrence P₃ L₃ R₃ r u) =
        (Entrance.executed P₃ L₃ R₃ r u).events.length ∧
      ∀ (a : LevelReduction.Wire A Σp) (O : Type) [Fintype O] [DecidableEq O]
        (g : LevelReduction.Wire B Σp → O),
        Entrance.Accuracy P₃ L₃ R₃ r u ho.timed a g (cap n₁ 1) ε := by
  intro r
  have ho := f.full_bounds hp hk hb u hn ht hε
  refine ⟨ho, Entrance.count P₃ L₃ R₃ ho.once, ?_⟩
  intro a O _ _ g
  obtain ⟨_, _, ha⟩ := Entrance.threshold P₃ L₃ R₃
    (c := Pc) (f.full_rule hp hk hb) (f.polynomial_margin hp hk)
    (f.full_writes hp hk hb) (f.full_correct hp hk hb) (f.full_aligned hp hk hb)
    (f.full_schedule hp hk hb) f.machineTime_pos (D₁).capacity_pos (f.boundary_pos hp hk hb)
    (by decide) u (polynomial_complete _) hn ht a g hε
  exact ha

end

namespace Thirteen

attribute [local instance] prime

/-!
## Polynomial stochastic threshold with repeated external input

The positive rate and both boundary circuits are fixed once for
the thirteen-site frame. No numbering, gate-local recovery rule
or noise-independence hypothesis is requested of the source.
-/

section

local instance in34Inst1 : Nonempty (positionsOf (Fin 13)).Carrier :=
  inferInstanceAs (Nonempty (Fin 13))

variable {A B : Ports} [Nonempty A] [Nonempty B]

def sourceBook := frame.fullBook positive radius Thirteen.single

def sourceLoader := frame.fullLoader positive radius Thirteen.single

def sourceDecoder := frame.fullDecoder positive radius Thirteen.single

def sourceRate : ℝ := cap (frame.boundarySlots positive radius Thirteen.single) 1

theorem sourceRate_pos : 0 < sourceRate := cap_pos _ _

theorem stochastic_basis (u : Net (polynomialAlphabet 17) J A B)
    (ht : u.Timed) {ε : ℝ} (hε : 0 < ε) :
    let z := Entrance.canonical u
    let r := depth 1 (Entrance.volume u) ε
    0 < sourceRate ∧
    ∃ ho : Entrance.Bounds sourceBook sourceLoader sourceDecoder
      frame.machineTime synchronized.capacity 1 ε r z,
      Fintype.card (Entrance.Occurrence sourceBook sourceLoader sourceDecoder r z) =
        (Entrance.executed sourceBook sourceLoader sourceDecoder r z).events.length ∧
      ∀ (a : LevelReduction.Wire A (fieldPorts 17)) (O : Type) [Fintype O] [DecidableEq O]
        (g : LevelReduction.Wire B (fieldPorts 17) → O),
        Entrance.Accuracy sourceBook sourceLoader sourceDecoder r z ho.timed a g sourceRate ε := by
  have h := frame.full_stochastic positive radius Thirteen.single (Entrance.canonical u)
    (Entrance.canonical_numbered _) ((Entrance.canonical_timed _).mpr ht) hε
  rw [Entrance.canonical_volume] at h
  exact ⟨sourceRate_pos, h⟩

theorem theorem12_polynomial (u : Net (polynomialAlphabet 17) J A B)
    (ht : u.Timed) {ε : ℝ} (hε : 0 < ε) :
    let z := Entrance.canonical u
    let r := depth 1 (Entrance.volume u) ε
    0 < sourceRate ∧
    ∃ ho : Entrance.Bounds sourceBook sourceLoader sourceDecoder
      frame.machineTime synchronized.capacity 1 ε r z,
      Fintype.card (Entrance.Occurrence sourceBook sourceLoader sourceDecoder r z) =
        (Entrance.executed sourceBook sourceLoader sourceDecoder r z).events.length ∧
      ∀ (a : LevelReduction.Wire A (fieldPorts 17)) (O : Type) [Fintype O] [DecidableEq O]
        (g : LevelReduction.Wire B (fieldPorts 17) → O),
        ∀ η : ℝ, 0 ≤ η → η < sourceRate →
        ∀ d : ∀ F : Finset (Entrance.Occurrence sourceBook sourceLoader sourceDecoder r z),
          Entrance.Joint sourceBook sourceLoader sourceDecoder r z ho.timed F,
        let out := independent η fun F =>
          Entrance.conditional sourceBook sourceLoader sourceDecoder r z ho.timed a g F (d F)
        IsProbDist out ∧ statDist out (Entrance.expected u a g) ≤ ε := by
  intro z r
  obtain ⟨h, ho, he, ha⟩ := stochastic_basis u ht hε
  refine ⟨h, ho, he, ?_⟩
  intro a O _ _ g η h₀ h₁ d
  have hx := Entrance.independent _ _ _ (ha a O g)
    h₀ (h₁.le.trans (cap_le_one _ _)) h₁.le d
  rw [Entrance.canonical_expected] at hx
  exact hx

end

/-!
## Physical stochastic threshold over the fixed field of seventeen elements

The same concrete recursive library applies to every timed and
numbered circuit over this alphabet, including internal traces.
-/

section

variable {O : Type} {B : Ports} [Fintype J] [DecidableEq J] [Fintype O] [DecidableEq O]

theorem stochastic_threshold (v : Net (polynomialAlphabet 17) J LevelReduction.start B)
    (hn : v.Numbered) (ht : v.Timed)
    (read : LevelReduction.Wire B (fieldPorts 17) → O) {ε : ℝ} (hε : 0 < ε) :
    let r := depth 1 v.events.length ε
    0 < rate ∧ recipes.Overhead frame.machineTime scripts.capacity 1 ε r v ∧
    Fintype.card (recipes.Occurrence r v) = (recipes.compile r v).events.length ∧
    ∀ (Ω : Type) [Fintype Ω] (law : FaultRecordLaw (recipes.Occurrence r v) Ω),
      (∀ j, law.rates j ≤ rate) →
      ∀ d : Finset (recipes.Occurrence r v) × Ω →
        LevelReduction.Hardware (polynomialAlphabet 17) (sites scripts.slots r J),
      IsProbDist (recipes.measured comparison r v read law d) ∧
        statDist (recipes.measured comparison r v read law d) (v.expected read) ≤ ε :=
  ⟨rate_pos, (frame.machine_total positive radius Thirteen.single).2 ε hε v
    hn ht read⟩

end

end Thirteen

end

section

open SignedClock

/-!
## Control of local diamond error on the same physical architecture

The smaller signed threshold is separate from the positive law.
All rates and all supplied words use the same fixed schedule.
-/

section

variable [Nonempty I] (hp : 0 < f.degree) (hk : 0 < f.budget) (hb : f.budget = 1)

local notation "Γi" => positionsOf I
local notation "Ωb" => words Γi Σp
local notation "Pc" => polynomialCoding f hp hk

local instance in32Inst1 : Nonempty (positionsOf I).Carrier := inferInstanceAs (Nonempty I)

local notation "D₁" => jointScripts f hp hk hb
local notation "P₁" => jointRecipes f hp hk hb
local notation "n₁" => boundarySlots f hp hk hb
local notation "P₃" => fullBook f hp hk hb
local notation "L₃" => fullLoader f hp hk hb
local notation "R₃" => fullDecoder f hp hk hb

variable {A B : Ports} [Nonempty A] [Nonempty B]
    [Fintype J] [DecidableEq J]

theorem full_coherent (u : Net G₁ J A B) (hn : u.Numbered) (ht : u.Timed)
    {ε : ℝ} (hε : 0 < ε) :
    let r := depth 1 (Entrance.volume u) ε
    Entrance.Bounds P₃ L₃ R₃ f.machineTime (D₁).capacity 1 (min (ε / 2) (1 / 2)) r u ∧
    (Entrance.physical P₃ L₃ R₃ r u).Numbered ∧ (Entrance.physical P₃ L₃ R₃ r u).Timed ∧
    ∀ (a : LevelReduction.Wire A Σp) (O : Type) [Fintype O] [DecidableEq O]
      (g : LevelReduction.Wire B Σp → O),
      Entrance.Coherent P₃ L₃ R₃ r u a g (limit n₁) ε := by
  intro r
  have hδ : 0 < min (ε / 2) (1 / 2) := by positivity
  have ho := f.full_bounds hp hk hb u hn ht hδ
  refine ⟨ho, Entrance.physical_numbered P₃ L₃ R₃ ho.once,
    (Entrance.physical_resources P₃ L₃ R₃ r u).2.2.2.mpr ho.timed, ?_⟩
  intro a O _ _ g
  obtain ⟨_, _, _, ha⟩ := Entrance.coherent_threshold P₃ L₃ R₃
    (c := Pc) (f.full_rule hp hk hb) (f.polynomial_margin hp hk)
    (f.full_writes hp hk hb) (f.full_correct hp hk hb) (f.full_aligned hp hk hb)
    (f.full_schedule hp hk hb) f.machineTime_pos (D₁).capacity_pos (f.boundary_pos hp hk hb)
    (by decide) u (polynomial_complete _) hn ht a g hε
  exact ha

end

/-!
## Polynomial threshold for local general noise

The stabilized norm measures each post-gate device relative to
identity. The local replacement variant also covers rectangular
devices. Both conclusions use the same explicitly charged circuit.
-/

namespace Thirteen

attribute [local instance] prime

local instance in35Inst1 : Nonempty (positionsOf (Fin 13)).Carrier :=
  inferInstanceAs (Nonempty (Fin 13))

variable {A B : Ports} [Nonempty A] [Nonempty B]

attribute [local irreducible] SignedClock.limit

def sourceLimit : ℝ := limit (frame.boundarySlots positive radius Thirteen.single)

theorem sourceLimit_pos : 0 < sourceLimit := limit_pos _

theorem coherent_basis (u : Net (polynomialAlphabet 17) J A B)
    (ht : u.Timed) {ε : ℝ} (hε : 0 < ε) :
    let z := Entrance.canonical u
    let r := depth 1 (Entrance.volume u) ε
    0 < sourceLimit ∧
    Entrance.Bounds sourceBook sourceLoader sourceDecoder frame.machineTime
      synchronized.capacity 1 (min (ε / 2) (1 / 2)) r z ∧
    (Entrance.physical sourceBook sourceLoader sourceDecoder r z).Numbered ∧
    (Entrance.physical sourceBook sourceLoader sourceDecoder r z).Timed ∧
    ∀ (a : LevelReduction.Wire A (fieldPorts 17)) (O : Type) [Fintype O] [DecidableEq O]
      (g : LevelReduction.Wire B (fieldPorts 17) → O),
      Entrance.Coherent sourceBook sourceLoader sourceDecoder r z a g sourceLimit ε := by
  have h := frame.full_coherent positive radius Thirteen.single (Entrance.canonical u)
    (Entrance.canonical_numbered _) ((Entrance.canonical_timed _).mpr ht) hε
  rw [Entrance.canonical_volume] at h
  exact ⟨sourceLimit_pos, h⟩

theorem theorem13_polynomial (u : Net (polynomialAlphabet 17) J A B)
    (ht : u.Timed) {ε : ℝ} (hε : 0 < ε) :
    let z := Entrance.canonical u
    let r := depth 1 (Entrance.volume u) ε
    0 < sourceLimit ∧
    Entrance.Bounds sourceBook sourceLoader sourceDecoder frame.machineTime
      synchronized.capacity 1 (min (ε / 2) (1 / 2)) r z ∧
    (Entrance.physical sourceBook sourceLoader sourceDecoder r z).Numbered ∧
    (Entrance.physical sourceBook sourceLoader sourceDecoder r z).Timed ∧
    ∀ (a : LevelReduction.Wire A (fieldPorts 17)) (O : Type) [Fintype O] [DecidableEq O]
      (g : LevelReduction.Wire B (fieldPorts 17) → O),
      ∀ η : ℝ, 0 ≤ η → η < sourceLimit →
      ∀ d : PostGate (polynomialAlphabet 17)
        (Entrance.Occurrence sourceBook sourceLoader sourceDecoder r z),
        d.Within η →
        let out := Entrance.measured sourceBook sourceLoader sourceDecoder r z a g d.after
        IsProbDist out ∧ statDist out (Entrance.expected u a g) ≤ ε := by
  intro z r
  obtain ⟨h, ho, hn, ht', ha⟩ := coherent_basis u ht hε
  refine ⟨h, ho, hn, ht', ?_⟩
  intro a O _ _ g η h₀ h₁ d hd
  have hx := ha a O g η h₀ h₁ d.after (hd.close h₀)
  rw [Entrance.canonical_expected] at hx
  exact hx

end Thirteen

end

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

/-!
## What is discarded by the clean input interface

Every clean branch reads one fixed value of the raw word. The
label is still present in this register after transversal SUM.
This gives a check on the classical nature of the input theorem.
-/

namespace FTQCLean.AharonovBenOr.PolynomialMachine

open LevelReduction ReversibleArithmetic TwoBlockSumBoundary.PolynomialFrame

noncomputable section

variable {p : ℕ} [Fact p.Prime] {I J X Y Z : Type}

local notation "κ" => ZMod p
local notation "Σp" => fieldPorts p
local notation "G₁" => polynomialAlphabet p
local notation "C₁" => cell p
local notation "∅ₚ" => vacuum p
local notation "Wₚ" => registers p

variable [Fintype I] [DecidableEq I]

local notation "Wd" => (I → ZMod p)
local notation "Letters" => Layout.many I (cell p)

variable [Nonempty I]

theorem clean_erase {B : Matrix Wd (I → κ × κ) ℂ}
    (h : (eraseRight C₁ C₁ I).act 0 B) :
    ∃ v : Wd, ∀ T : Matrix (I → κ × κ) J ℂ, B * T = rows T v := by
  obtain ⟨D, hd, rfl⟩ := (eraseBank C₁ C₁ I).quiet h
  choose v hv using fun i => release_matrix C₁ C₁ (hd i)
  refine ⟨v, ?_⟩
  intro T
  ext x j
  rw [Matrix.mul_apply, Finset.sum_eq_single (fun i => (x i, v i))]
  · rw [Matrix.piKron_apply, Finset.prod_eq_one, one_mul]
    · rfl
    intro i _
    rw [hv i]
    simp [selectRow]
  · intro y _ hy
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
    rw [Matrix.piKron_apply, Finset.prod_eq_zero (mem_univ i), zero_mul]
    rw [hv i]
    exact ite_eq_right fun he => hi (Prod.ext he.1.symm he.2.symm)
  simp

omit [Nonempty I] [Fact p.Prime] [DecidableEq I] in
theorem erased_word (v : Wd) {a : κ} (hv : v ≠ fun _ => a) (U : Matrix Wd Unit ℂ) :
    rows (besideFresh U (freshState (fun _ : I => a))) v = 0 := by
  ext x j
  change U x j * freshState (fun _ : I => a) v () = 0
  simp [freshState, hv]

end

end FTQCLean.AharonovBenOr.PolynomialMachine

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

open LevelReduction ReversibleArithmetic PolynomialMachine RecoveryFaultSets

noncomputable section

variable {p : ℕ} [Fact p.Prime] {I J X Y Z : Type}

local notation "κ" => ZMod p
local notation "Σp" => fieldPorts p
local notation "G₁" => polynomialAlphabet p
local notation "C₁" => cell p
local notation "∅ₚ" => vacuum p
local notation "Wₚ" => registers p

variable [Fintype I] [DecidableEq I] (f : PolynomialFrame I p)

local notation "Wd" => (I → ZMod p)
local notation "Letters" => Layout.many I (cell p)
local notation "Low" => reedSolomon f.points (f.degree + 1)
local notation "High" => reedSolomon f.points (2 * f.degree + 1)

/-!
## A clean loader has only one possible input label per branch

A coherent superposition of two repeated labels cannot be loaded
as though this were a quantum encoder. The two classical labels
give disjoint records in the very last physical trace.
-/

section

local notation "ZeroC" => zeroLabelCode f.points f.nz f.degree

variable [Nonempty I]

theorem physicalLoader_record {T : Matrix Wd Wd ℂ} (h : f.physicalLoader.act 0 T) :
    ∃ v : Wd, ∀ a : κ, v ≠ (fun _ => a) → T * freshState (fun _ : I => a) = 0 := by
  obtain ⟨T, ht, rfl⟩ := LevelReduction.Program.route_act h
  change f.writeWord.act 0 T at ht
  obtain ⟨P, B, hp, hb, rfl⟩ := LevelReduction.Program.seq_clean ht
  obtain ⟨v, hv⟩ := clean_erase (J := Unit) hb
  refine ⟨v, ?_⟩
  intro a ha
  have hm : Moves (writeBatch I p).program 1
      (besideFresh (freshState (fun _ : I => a)) (uniformColumn ZeroC))
      (besideFresh (f.encodeWord * freshState a) (freshState (fun _ : I => a))) := by
    rw [← f.transfer_repetition]
    exact writeBatch_moves _
  obtain ⟨c, hc⟩ := Moves.line (Moves.seq (Source.live C₁ (verified_source ZeroC) _) hm) hp
  change B * P * freshState (fun _ : I => a) = 0
  rw [Matrix.mul_assoc, hc, Matrix.mul_smul, hv, erased_word _ ha, smul_zero]

theorem loader_cross {T : Matrix Wd Wd ℂ} (h : f.physicalLoader.act 0 T)
    {a b : κ} (hab : a ≠ b) :
    T * (freshState (fun _ : I => a) * (freshState (fun _ : I => b))ᴴ) * Tᴴ = 0 := by
  obtain ⟨v, hv⟩ := f.physicalLoader_record h
  rw [← Matrix.mul_assoc, Matrix.mul_assoc _ _ Tᴴ, ← Matrix.conjTranspose_mul]
  by_cases ha : v = fun _ => a
  · have hb : v ≠ fun _ => b := by
      intro he
      exact hab (congrFun (ha.symm.trans he) (Classical.choice ‹Nonempty I›))
    rw [hv b hb, Matrix.conjTranspose_zero, Matrix.mul_zero]
  rw [hv a ha, Matrix.zero_mul]

end

/-!
## The supplied external register is a classical input

The negative control uses the entire noiseless loader channel,
including all branches of its verified factory. The procedure
destroys the off-diagonal matrix units between distinct repeated
words. An isometric quantum encoder would preserve them.
-/

section

private theorem forget_unit {Q A B : Ports} {G : Alphabet Q} (u : Script G A B) :
    u.forget = u := by
  induction u <;> simp_all only [Net.forget, Net.index]

private theorem ideal_branch {Q A B : Ports} {G : Alphabet Q} (u : Script G A B)
    (i : u.ideal.Index) : Branch u 0 (u.ideal.op i) := by
  have he := u.run_branch (fun _ => false) (G.intact Unit) i
  rw [forget_unit, Net.fired_false] at he
  exact he

variable [Nonempty I]

theorem loader_dephases {a b : κ} (hab : a ≠ b) :
    f.physicalLoader.net.ideal.map
      (freshState (fun _ : I => a) * (freshState (fun _ : I => b))ᴴ) = 0 := by
  let F : KrausFamily Wd Wd := f.physicalLoader.net.ideal
  suffices F.map (freshState (fun _ : I => a) * (freshState (fun _ : I => b))ᴴ) = 0 from this
  rw [KrausFamily.map_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  exact f.loader_cross ⟨_, ideal_branch f.physicalLoader.net i, rfl⟩ hab

omit [Nonempty I] [DecidableEq I] in
theorem encoded_cross_ne (a b : κ) : (0 : Matrix Wd Wd ℂ) ≠
    f.encodeWord * (freshState a * (freshState b)ᴴ) * f.encodeWordᴴ := by
  classical
  intro he
  have ht := congrArg (fun M : Matrix Wd Wd ℂ => f.encodeWordᴴ * M * f.encodeWord) he
  change f.encodeWordᴴ * 0 * f.encodeWord =
    f.encodeWordᴴ * (f.encodeWord * (freshState a * (freshState b)ᴴ) * f.encodeWordᴴ) *
      f.encodeWord at ht
  rw [Matrix.mul_zero, Matrix.zero_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    f.encodeWord_gram, Matrix.one_mul, Matrix.mul_assoc, f.encodeWord_gram,
    Matrix.mul_one] at ht
  have hv := congrArg (fun M : Matrix κ κ ℂ => M a b) ht
  simp [Matrix.mul_apply, freshState] at hv

theorem loader_not_quantum {a b : κ} (hab : a ≠ b) :
    f.physicalLoader.net.ideal.map
      (freshState (fun _ : I => a) * (freshState (fun _ : I => b))ᴴ) ≠
      f.encodeWord * (freshState a * (freshState b)ᴴ) * f.encodeWordᴴ := by
  rw [f.loader_dephases hab]
  exact f.encoded_cross_ne _ _

end

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
