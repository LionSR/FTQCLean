/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Run.Loader

/-!
# Theorems 12 and 13 at unit spread

One timed execution for both noise models, the substitution book given by Definition 20, and the
thresholds for a unit-spread computation code.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

/-!
## Finite replacement book, timing and physical reader made from the supplied code
-/

section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q ρ : ℕ}

open scoped ComplexOrder
open Target PhysicalClock

variable {W : SetUp Q} {ε : ℝ}

structure NativeCompiler (W : SetUp Q) (S : Ports) (k : ℕ) where
  slots : ℕ
  period : ℕ
  width : ℕ
  book : Book (alphabet W).clocked S slots
  reader : Reader (alphabet W).clocked S slots
  goodSlots : 1 ≤ slots
  goodPeriod : 1 ≤ period
  goodWidth : 1 ≤ width
  schedule : book.Schedule period width

namespace NativeCompiler

variable (D : NativeCompiler W S k)

def budget : Entrance.Budget :=
  nativeBudget W (max D.width D.reader.body.space) (D.period + D.reader.body.ticks) D.slots

def rate : ℝ := min (cap D.slots k) (SignedClock.limit D.slots)

theorem rate_pos : 0 < D.rate := lt_min (cap_pos _ _) (SignedClock.limit_pos _)

theorem rate_le : D.rate ≤ 1 := (min_le_left _ _).trans (cap_le_one _ _)

structure Compatible (h : Definition20 (alphabet W) W S q ℓ) (radius : ℕ := k) : Prop where
  localRule : D.book.LocalRule (cut h.code radius) k
  readerRule : Consistent D.reader h.code k radius
  alignment : D.book.Aligned (counterpart W)

end NativeCompiler

variable {c : Code Q S}

theorem Prepared.time_pos (L : Prepared W c k ρ) : 1 ≤ L.time :=
  (L.ticks none) ▸ (L.script none).ticks_pos

theorem Prepared.width_pos [Nonempty S] (L : Prepared W c k ρ) : 1 ≤ L.width := by
  have he : Nonempty (grid one S).Carrier := ⟨((), Classical.arbitrary S)⟩
  have hp : 1 ≤ Fintype.card (grid one S) := Fintype.card_pos_iff.mpr he
  exact hp.trans ((L.script none).output_space.trans (L.space none))

end

section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder
open Target PhysicalClock

variable {W : SetUp Q} {ε : ℝ}

/-!
## Every local compiler rule follows from Definition 20 at unit spread
-/

namespace Definition20

variable (h : Definition20 (alphabet W) W S q 1)

def assemble (L : Prepared W h.code k) : NativeCompiler W S k := by
  let _ := h.sites
  let m := Reader.slots h.finish L.count
  have hm : L.count ≤ m := by unfold m Reader.slots; omega
  have hs : 1 ≤ m := by
    have hp : 1 ≤ Fintype.card S := Fintype.card_pos_iff.mpr h.sites
    unfold m Reader.slots
    omega
  exact ⟨m, L.time, L.width, L.matched hm,
    Reader.install h.finish L.count h.finish_timed W.blank,
    hs, L.time_pos, L.width_pos, L.schedule hm h.ports⟩

theorem compatible (L : Prepared W h.code k) (hq : 2 * k ≤ q) :
    (h.assemble L).Compatible h := by
  let _ := h.universal.alphabet_size
  have hm : L.count ≤ Reader.slots h.finish L.count := by unfold Reader.slots; omega
  exact ⟨L.rule hm h.corrects h.range (by omega), h.physical_reader L.count hq,
    L.aligned hm⟩

def native (hf : W.letters.Finite) (hq : 2 * k ≤ q) : NativeCompiler W S k :=
  h.assemble (h.prepared hf hq)

theorem native_compatible (hf : W.letters.Finite) (hq : 2 * k ≤ q) :
    (h.native hf hq).Compatible h := h.compatible _ hq

end Definition20

/-!
## A single timed execution and deterministic vote before either noise experiment
-/

structure Execution (W : SetUp Q) (S B : Ports) where
  level : ℕ
  names : Ports
  rows : Rows (alphabet W).clocked names (region S level start) (region S level B)
  vote : Wire (region S level B) Q → Wire B Q

namespace Execution

variable (z : Execution W S B)

def blank : Wire (region S z.level start) Q := fun _ => W.blank

structure Simulates (u : Net (alphabet W).clocked J start B)
    (C : Entrance.Budget) (η ε : ℝ) : Prop where
  once : z.rows.net.events.Nodup
  timed : z.rows.net.Timed
  cost : C.Holds u z.rows.net u.space ε
  output : ∀ (O : Type) [Fintype O] [DecidableEq O] (f : Wire B Q → O),
    z.rows.Accurate z.blank (f ∘ z.vote) (u.expected f) η (ε / 2) ∧
    z.rows.net.LocalOutput z.blank (f ∘ z.vote) (u.expected f) η (ε / 2)

end Execution

def labelsAt (m r : ℕ) (J : Type) [Fintype J] : Ports :=
  let _ := Fintype.ofEquiv (J × Address m r) (address m r J).symm
  let _ := Classical.typeDecidableEq (sites m r J)
  Ports.of (sites m r J)

def precision (ε : ℝ) : ℝ := min ε 1 / 2 / 2

theorem precision_pos (hε : 0 < ε) : 0 < precision ε := by unfold precision; positivity

theorem signed_level (k b : ℕ) (ε : ℝ) :
    SignedClock.depth k b (min ε 1 / 2) = depth k b (precision ε) := by
  rw [SignedClock.depth, min_eq_left (by linarith [min_le_right ε (1 : ℝ)])]
  rfl

/-!
## The actual output circuit on a numbered input and its polylogarithmic bounds
-/

namespace NativeCompiler

variable (D : NativeCompiler W S k)

open Release

variable [Nonempty S] [Nonempty B] [Fintype J]
    (hk : 0 < k) (u : Net (alphabet W).clocked J start B) (hn : u.Numbered) (ht : u.Timed)

include hk hn ht in
theorem expense (ε : ℝ) :
    Cost D.book D.reader D.period D.width k (precision ε) (depth k (volume u) (precision ε)) u :=
  Release.cost D.book D.reader D.schedule D.goodPeriod D.goodWidth D.goodSlots hk _ u hn ht

def issue (ε : ℝ) : Execution W S B :=
  let r := depth k (volume u) (precision ε)
  let ho := D.expense hk u hn ht ε
  ⟨r, labelsAt D.slots r (J ⊕ B), fullTimeline D.book D.reader r u ho.timed,
    D.reader.ballot r B⟩

theorem issue_schedule (hε : 0 < ε) :
    let z := D.issue hk u hn ht ε
    z.rows.net.events.Nodup ∧ z.rows.net.Timed ∧ D.budget.Holds u z.rows.net u.space ε := by
  let ho := D.expense hk u hn ht ε
  have he := fullTimeline_spec D.book D.reader _ u ho.timed
  exact ⟨he.events.nodup_iff.mp ho.once, he.timed ho.timed,
    timed_budget hk hε D.goodWidth D.goodPeriod D.goodSlots ho⟩

end NativeCompiler

end

section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q ρ : ℕ}

open scoped ComplexOrder
open Target PhysicalClock

variable {W : SetUp Q} {ε : ℝ}

/-!
## Both experiments on one fixed execution
-/

namespace NativeCompiler

variable (D : NativeCompiler W S k)

open Release

variable [Nonempty S] [Nonempty B] [Fintype J]
    (h : Definition20 (alphabet W) W S q ℓ) (hc : D.Compatible h ρ)
    (hk : 0 < k) (hq : ρ + 1 ≤ q)
    (u : Net (alphabet W).clocked J start B) (hn : u.Numbered) (ht : u.Timed)

variable [Fintype O] [DecidableEq O] (f : Wire B Q → O)

include h hc hq in
theorem issued_law (hε : 0 < ε) :
    let z := D.issue hk u hn ht ε
    z.rows.Accurate z.blank (f ∘ z.vote) (u.expected f) D.rate (ε / 2) := by
  classical
  let _ := h.universal.alphabet_size
  let ho := D.expense hk u hn ht ε
  have hw := h.corrects.timed_law h.range hq
    hc.localRule hc.readerRule hc.alignment hk u (source_completed _) hn ho.timed
    (fun _ => W.blank) f (precision_pos hε) rfl
  intro z Ω _ law hl d
  obtain ⟨hp, he⟩ := hw Ω law (fun i => (hl i).trans (min_le_left _ _)) d
  exact ⟨hp, he.trans (by unfold precision; linarith [min_le_left ε (1 : ℝ)])⟩

include h hc hq in
theorem issued_local (hε : 0 < ε) :
    let z := D.issue hk u hn ht ε
    z.rows.net.LocalOutput z.blank (f ∘ z.vote) (u.expected f) D.rate (ε / 2) := by
  classical
  let _ := h.universal.alphabet_size
  let ho := D.expense hk u hn ht ε
  have hs := h.corrects.coherent h.range hq
    hc.localRule hc.readerRule D.schedule D.goodPeriod D.goodWidth D.goodSlots hk
    u (source_completed _) hn ht f (by positivity : 0 < min ε 1 / 2)
  dsimp only at hs
  rw [signed_level] at hs
  have hw := coherent_on_rows ho.timed (fun _ => W.blank) hs.2.2.2
  intro z η hη hr d hd
  obtain ⟨hp, he⟩ := hw η hη (lt_of_lt_of_le hr (min_le_right _ _)) d hd
  exact ⟨hp, he.trans (by linarith [min_le_left ε (1 : ℝ)])⟩

end NativeCompiler

/-!
## Canonical gate numbering and transport back to the original source
-/

section

namespace NativeCompiler

variable (D : NativeCompiler W S k)

open Release

variable [Nonempty S] [Nonempty B] [Fintype J]
    (h : Definition20 (alphabet W) W S q ℓ) (hc : D.Compatible h ρ)
    (hk : 0 < k) (hq : ρ + 1 ≤ q)
    (u : Net (alphabet W).clocked J start B) (hn : u.Numbered) (ht : u.Timed)

include h hc hq in
theorem issue_simulates (hε : 0 < ε) :
    (D.issue hk u hn ht ε).Simulates u D.budget D.rate ε := by
  obtain ⟨ho, ht', he⟩ := D.issue_schedule hk u hn ht hε
  exact ⟨ho, ht', he, fun _ _ _ f =>
    ⟨D.issued_law h hc hk hq u hn ht f hε, D.issued_local h hc hk hq u hn ht f hε⟩⟩

end NativeCompiler

open Entrance

theorem Execution.Simulates.canonical {z : Execution W S B} {C : Budget} {η : ℝ}
    {u : Net (alphabet W).clocked J start B}
    (h : z.Simulates (Entrance.canonical u) C η ε) : z.Simulates u C η ε := by
  have hc := h.cost
  rw [canonical_space] at hc
  refine ⟨h.once, h.timed, ?_, ?_⟩
  · constructor
    · simpa only [canonical_length] using hc.space
    · simpa only [canonical_length, canonical_ticks] using hc.time
    simpa only [canonical_length] using hc.size
  intro O _ _ f
  have he := h.output O f
  rwa [Net.expected, canonical_ideal] at he

end

end

section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

section

open Target PhysicalClock

variable {W : SetUp Q} {ε : ℝ}

/-!
## A direct stochastic and local coherent compiler from Definition 20

Source vertices are renumbered by occurrence. The circuit has empty
external input and uses the supplied blank procedure. All quantum
readout gates, idle gates and discards are in its physical clock.
-/

namespace Definition20

variable (h : Definition20 (alphabet W) W S q 1) (hf : W.letters.Finite)
    (hk : 0 < k) (hq : 2 * k ≤ q)

open Entrance

variable [Nonempty B] (u : Net (alphabet W).clocked J start B) (ht : u.Timed)

def protect (ε : ℝ) : Execution W S B :=
  let _ := h.sites
  (h.native hf hq).issue hk (canonical u) (canonical_numbered u) ((canonical_timed u).mpr ht) ε

theorem protect_level (ε : ℝ) :
    (h.protect hf hk hq u ht ε).level = depth k (Release.volume u) (precision ε) := by
  change depth k (Release.volume (canonical u)) (precision ε) = _
  rw [Release.volume, canonical_length]
  rfl

theorem protect_spec (hε : 0 < ε) :
    (h.protect hf hk hq u ht ε).Simulates u (h.native hf hq).budget (h.native hf hq).rate ε := by
  let _ := h.sites
  exact ((h.native hf hq).issue_simulates h (h.native_compatible hf hq) hk (by omega)
    (canonical u) (canonical_numbered u) ((canonical_timed u).mpr ht) hε).canonical

/-- A single strictly positive noise bound and a single budget for the
supplied procedures, uniform in the source circuit, error target, report
alphabet, joint fault law and location-dependent local replacements. -/
theorem native_threshold :
    let D := h.native hf hq
    0 < D.rate ∧ D.rate ≤ 1 ∧
      ∀ (J : Type) (B : Ports) [Nonempty B] (u : Net (alphabet W).clocked J start B)
        (ht : u.Timed) (ε : ℝ), 0 < ε →
        (h.protect hf hk hq u ht ε).Simulates u D.budget D.rate ε :=
  ⟨(h.native hf hq).rate_pos, (h.native hf hq).rate_le,
    fun _ _ _ u ht _ => h.protect_spec hf hk hq u ht⟩

end Definition20

section

open Entrance

/-!
## Unhalved output bounds for both experiments on the same physical wires
-/

section

variable {z : Execution W S B} {u : Net (alphabet W).clocked J start B}
    {C : Budget} {μ η : ℝ} [Fintype O] [DecidableEq O]

theorem Execution.Simulates.recorded (h : z.Simulates u C μ ε) (f : Wire B Q → O)
    {Ω : Type} [Fintype Ω] (law : FaultRecordLaw z.rows.net.Live Ω)
    (hp : ∀ i, law.rates i ≤ μ) (d : ∀ F, Ω → z.rows.Strategy F) :
    let out := z.rows.law z.blank (f ∘ z.vote) law d
    IsProbDist out ∧ variation out (u.expected f) ≤ ε :=
  (h.output O f).1.recorded law hp d

theorem Execution.Simulates.experiments (h : z.Simulates u C μ ε) (f : Wire B Q → O)
    (hμ : μ ≤ 1) (h₀ : 0 ≤ η) (hη : η < μ) :
    (∀ d : ∀ F, z.rows.Strategy F,
      let out := z.rows.sampled z.blank (f ∘ z.vote) η d
      IsProbDist out ∧ variation out (u.expected f) ≤ ε) ∧
    (∀ d : PostGate (alphabet W).clocked z.names, d.Within η →
      let out := z.rows.net.noisy d.after (density z.blank) (f ∘ z.vote)
      IsProbDist out ∧ variation out (u.expected f) ≤ ε) := by
  obtain ⟨hs, hd⟩ := h.output O f
  exact ⟨hs.sampled h₀ (hη.le.trans hμ) hη, hd.physical h₀ hη⟩

end

/-!
## Theorems 12 and 13 for the supplied unit-spread library on closed sources
-/

/-- The supplied finite self-recursive library, q ≥ 2 correctable sites,
and a closed source. The guarded schedule adds one leading recovery
relative to a single-pass gate rectangle. The second experiment is
tensor-local in space and time as in the signed expansion. -/
theorem Definition20.theorem12_13_native
    (h : Definition20 (alphabet W) W S q 1) (hf : W.letters.Finite) (hq : 2 ≤ q) :
    ∃ (μ : ℝ) (C : Budget), 0 < μ ∧
    ∀ (J : Type) (B : Ports) [Nonempty B] (u : Net (alphabet W).clocked J start B),
    u.Timed → ∀ ε : ℝ, 0 < ε →
    ∃ z : Execution W S B,
      z.level = depth 1 (Release.volume u) (precision ε) ∧
      z.rows.net.events.Nodup ∧ z.rows.net.Timed ∧ C.Holds u z.rows.net u.space ε ∧
      ∀ (O : Type) [Fintype O] [DecidableEq O] (f : Wire B Q → O)
        (η : ℝ), 0 ≤ η → η < μ →
      (∀ d : ∀ F, z.rows.Strategy F,
        let out := z.rows.sampled z.blank (f ∘ z.vote) η d
        IsProbDist out ∧ variation out (u.expected f) ≤ ε) ∧
      (∀ d : PostGate (alphabet W).clocked z.names, d.Within η →
        let out := z.rows.net.noisy d.after (density z.blank) (f ∘ z.vote)
        IsProbDist out ∧ variation out (u.expected f) ≤ ε) := by
  have hk : 0 < 1 := Nat.zero_lt_one
  have ha : 2 * 1 ≤ q := hq
  let D := h.native hf ha
  refine ⟨D.rate, D.budget, D.rate_pos, ?_⟩
  intro J B _ u ht ε hε
  have hs := h.protect_spec hf hk ha u ht hε
  exact ⟨_, h.protect_level hf hk ha u ht ε, hs.once, hs.timed, hs.cost,
    fun _ _ _ f _ => hs.experiments f D.rate_le⟩

end

end

/-!
## Combining freedom on two sets of output sites
-/

section

variable {β γ : B → Bool} {U : Space Q B A} {V : Space T B A} {D : Act Q B B}
    {a : Adapter Q T}

def unionMask (β γ : B → Bool) : B → Bool := fun i => β i || γ i

theorem closed_union (h : LeftClosed U β) (g : LeftClosed U γ) :
    LeftClosed U (unionMask β γ) := by
  intro M hm L hl
  let R : B → Mat Q Q := fun i => if β i then L i else 1
  let T : B → Mat Q Q := fun i => if β i then 1 else L i
  have hr : Allows Scalar β R := by
    intro i hi
    exact ⟨1, by simp [R, hi]⟩
  have ht : Allows Scalar γ T := by
    intro i hi
    cases hβ : β i
    · simpa only [T, hβ, Bool.false_eq_true, ite_false] using
        hl i (by simp [unionMask, hβ, hi])
    exact ⟨1, by simp [T, hβ]⟩
  have he : bank R * bank T = bank L := by
    rw [bank_mul]
    exact congrArg bank (funext fun i => by cases hβ : β i <;> simp [R, T, hβ])
  rw [← he, Matrix.mul_assoc]
  exact h (g hm ht) hr

theorem digit_pull (a : Adapter Q T) {R : B → Mat T Q}
    (ht : Allows a.cut.write β R) {M : Act Q B A} (hm : M ∈ U)
    (hd : CommutesOn U β D) :
    (a.unpack B).adjoint.map D * (bank R * M) = bank R * (D * M) := by
  apply pull_intertwining (X := T) (a.unpack_tp B)
  intro j
  let L : B → Mat Q T := fun i => a.decoder.op (j i)
  change D * (bank L * (bank R * M)) = bank L * (bank R * (D * M))
  rw [← Matrix.mul_assoc (bank L), ← Matrix.mul_assoc (bank L), bank_mul]
  exact hd hm (fun i hi => a.cut.pair ⟨_, rfl⟩ (ht i hi))

end

end

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
