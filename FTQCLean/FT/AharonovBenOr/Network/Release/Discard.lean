/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Read.RecursiveReadout
import FTQCLean.FT.AharonovBenOr.Network.Implementation.GateReplacement

/-!
# Discards and classical output processing

Circuits with trace gates and noisy decoders, their live locations, cost, and stochastic and signed
thresholds.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.Network

noncomputable section

/-!
## Letter preparation and destructive discard

Preparation is a basis column with no input wires. The discard
device traces out the complete register. Its Kraus span contains
every logical row, so there is no marginal obligation on the last
discard tick of a protected procedure.
-/

section

variable {A B C D E F Q X Y Z : Ports}

local instance rdropInst1 : IsEmpty start.Carrier := ⟨fun e => Empty.elim e⟩

def loadWord (x : Wire A Q) : Act Q A start :=
  Matrix.of fun i _ => if i = x then 1 else 0

theorem loadWord_tp (x : Wire A Q) : (KrausFamily.single (loadWord x)).IsTP := by
  rw [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect_single]
  ext i j
  rw [Subsingleton.elim i j, Matrix.one_apply_eq, Matrix.mul_apply]
  simp [loadWord]

def traceWord (Q A : Ports) : Device Q A start where
  Index := Wire A Q
  op x := Matrix.of fun _ j => if x = j then 1 else 0

theorem traceWord_tp (Q A : Ports) : (traceWord Q A).IsTP := by
  rw [KrausFamily.isTP_iff_effect_eq_one]
  ext i j
  change (∑ x : Wire A Q, ((traceWord Q A).op x)ᴴ * (traceWord Q A).op x) i j = _
  simp [Matrix.sum_apply, Matrix.mul_apply, traceWord, Matrix.one_apply, eq_comm]

theorem traceWord_span (T : Act Q start A) :
    T ∈ Submodule.span ℂ (Set.range (traceWord Q A).op) := by
  have h : T = ∑ x : Wire A Q, T default x • (traceWord Q A).op x := by
    ext i j
    rw [Subsingleton.elim i default]
    simp [Matrix.sum_apply, traceWord]
  rw [h]
  exact Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)

/-- If a gate has no output and every operator is allowed, there is nothing to prove. -/
theorem sent_of_isEmpty [IsEmpty B] (b : Boundary Q X) {D : Space Q B A} (hD : ∀ L, L ∈ D)
    (T : Matrix (Wire B X) (Wire A Q) ℂ) : T ∈ b.sent D := by
  let _ : Unique (Wire B Q) := Pi.uniqueOfIsEmpty _
  let _ : Unique (Wire B X) := Pi.uniqueOfIsEmpty _
  refine Submodule.subset_span ⟨fun i => isEmptyElim i, Matrix.of fun _ j => T default j,
    fun i => isEmptyElim i, hD _, ?_⟩
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_unique, Subsingleton.elim i default]
  change T default j = (∏ _ : B, _) * T default j
  rw [Fintype.prod_empty, one_mul]

theorem traceWord_sent (b : Boundary Q X) (T : Matrix (Wire start X) (Wire A Q) ℂ) :
    T ∈ b.sent (Submodule.span ℂ (Set.range (traceWord Q A).op)) :=
  sent_of_isEmpty b traceWord_span T

theorem discard_procedure {G : Alphabet Q} {S : Ports} {m : ℕ} {c : Coding Q S}
    {x y : Stage G m S A A} (hx : Repair c x) (hy : Repair c y) (v : Stage G m S A start) :
    Procedure c (Submodule.span ℂ (Set.range (traceWord Q A).op))
      (x.thenDo (y.thenDo v)) :=
  .repaired x y v hx hy (fun _ _ => traceWord_sent _ _) fun _ _ _ _ => traceWord_sent _ _

end

section

variable {Q A B C D E F H K S : Ports} {G : Alphabet Q} {J O : Type}

/-!
## An actual discard is not a single-line source

Keeping an unobserved output is necessary for the pure-source proof
to cover circuits with mixed intermediates.
-/

theorem trace_not_line (x y : Wire A Q) (h : x ≠ y) : ¬ SingleLine (traceWord Q A) := by
  rintro ⟨T, ht⟩
  obtain ⟨a, ha⟩ := ht x
  obtain ⟨b, hb⟩ := ht y
  let e : Wire start Q := fun z => Empty.elim z
  have aa := congrArg (fun M : Act Q start A => M e x) ha
  have ba := congrArg (fun M : Act Q start A => M e x) hb
  have bb := congrArg (fun M : Act Q start A => M e y) hb
  simp only [traceWord, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
    ite_eq_right h.symm] at aa ba bb
  rcases mul_eq_zero.mp ba.symm with h₁ | h₂
  · rw [h₁, zero_mul] at bb
    exact one_ne_zero bb
  rw [h₂, mul_zero] at aa
  exact one_ne_zero aa

section

variable {m k r : ℕ} {P : Book G S m} {c : Coding Q S}

/-!
## Adding decoder trees to a numbered source

The original source sites and terminal report names occupy
disjoint summands. The assignment is independent of the path,
noise rates, and all control outcomes.
-/

section

open SupportedChannel

variable {α : A → Bool} {β : B → Bool} {δ : C → Bool}
    {U : Space Q B A} {V : Space (words S Q) B A}

namespace Release

def leaf (J : Type) (B : Ports) : B ↪ J ⊕ B :=
  ⟨Sum.inr, fun _ _ h => Sum.inr.inj h⟩

def front (u : Net G J A B) : Net G (J ⊕ B) A B := u.index Sum.inl

theorem paid (u : Net G J A B) (hn : u.events.Nodup) (ht : u.Timed) :
    (Terminal.root G (leaf J B)).Paid (front u) := by
  refine ⟨(Net.timed_index _ _).mpr ht, ?_, ?_⟩
  · change (front u).events.Nodup
    rw [front, Net.events_index]
    exact hn.map (fun _ _ he => Sum.inl.inj he)
  intro i hi
  change Sum.inr i ∈ (front u).events at hi
  rw [front, Net.events_index] at hi
  obtain ⟨j, _, he⟩ := List.mem_map.mp hi
  cases he

theorem expected (u : Net G J start B) [DecidableEq O] (f : Wire B Q → O) :
    (front u).expected f = u.expected f := by
  rw [Net.expected, front, Net.ideal_index]
  rfl

variable (P : Book G S m) (R : Reader G S m) [Nonempty S] [Nonempty B]

def tail (r : ℕ) (_u : Net G J A B) :
    Terminal G (sites m r (J ⊕ B)) (region S r B) :=
  (Terminal.root G (leaf J B)).compile P R r

def executed (r : ℕ) (u : Net G J A B) :=
  (tail P R r u).finish (P.compile r (front u))

abbrev fullTimeline (r : ℕ) (u : Net G J A B) (ht : (executed P R r u).Timed) :=
  (tail P R r u).timeline (P.compile r (front u)) ht

theorem fullTimeline_spec (r : ℕ) (u : Net G J A B) (ht : (executed P R r u).Timed) :
    Reorders (executed P R r u) (fullTimeline P R r u ht).net :=
  Terminal.timeline_spec _ _ ht

end Release

end

section

open PhysicalClock

namespace Release

variable (P : Book G S m) (R : Reader G S m) [Nonempty S] [Nonempty B]

/-!
## Charging only the live occurrences

The released circuit includes recursive reading operations. Every
occupied leaf has its own noise variable. A padding address or
terminal name absent from the physical list cannot be struck.
-/

section

def addressed (r : ℕ) (u : Net G J A B) :=
  (executed P R r u).index (address m r (J ⊕ B))

variable [DecidableEq J]

abbrev Occurrence (r : ℕ) (u : Net G J A B) := (addressed P R r u).Live

theorem count {u : Net G J A B} (hn : (executed P R r u).events.Nodup) :
    Fintype.card (Occurrence P R r u) = (executed P R r u).events.length := by
  rw [Fintype.card_coe, addressed, Net.events_index,
    List.toFinset_card_of_nodup (hn.map (address m r (J ⊕ B)).injective), List.length_map]

def locate (r : ℕ) (u : Net G J A B) (j : (J ⊕ B) × Address m r) :
    Option (Occurrence P R r u) :=
  if h : j ∈ (addressed P R r u).events.toFinset then some ⟨j, h⟩ else none

theorem locate_iff (u : Net G J A B) (j : (J ⊕ B) × Address m r) (x : Occurrence P R r u) :
    locate P R r u j = some x ↔ j = x.val := by
  constructor
  · unfold locate
    split
    · exact fun he => congrArg Subtype.val (Option.some.inj he)
    simp
  rintro rfl
  simp [locate, x.property]

variable [Fintype J]

theorem once (r : ℕ) (u : Net G J A B) : ReuseLE (locate P R r u) 1 :=
  reuseLE_one _ fun i j a hi hj =>
    ((locate_iff P R u i a).mp hi).trans ((locate_iff P R u j a).mp hj).symm

def flags (u : Net G J A B) (F : Finset (Occurrence P R r u)) :=
  flatten m r (marks (pull (locate P R r u) F))

theorem struck (u : Net G J A B) (F : Finset (Occurrence P R r u))
    (i : sites m r (J ⊕ B)) :
    flags P R u F i = true ↔ ∃ a ∈ F, address m r (J ⊕ B) i = a.val := by
  rw [flags, physical_hit]
  exact exists_congr fun a => and_congr_right fun _ => locate_iff P R u _ a

end

/-!
## Polylogarithmic overhead including output processing

The source volume is augmented by the number of reported symbols.
The new time and space bases depend only on the fixed code and
its fixed finite decoder.
-/

section

variable {w p : ℕ}

def volume (u : Net G J A B) := u.events.length + Fintype.card B

structure Cost (w p k : ℕ) (ε : ℝ) (r : ℕ) (u : Net G J A B) : Prop where
  once : (executed P R r u).events.Nodup
  timed : (executed P R r u).Timed
  size : ((executed P R r u).events.length : ℝ) ≤
    allowance k (volume u) ε (volume u) m
  time : ((executed P R r u).ticks : ℝ) ≤
    allowance k (volume u) ε u.ticks (w + R.body.ticks)
  space : ((executed P R r u).space : ℝ) ≤
    allowance k (volume u) ε u.space (max p R.body.space)

variable [Fintype J]

omit [Nonempty B] in
theorem volume_eq (u : Net G J A B) (h : u.Numbered) : volume u = Fintype.card (J ⊕ B) := by
  rw [volume, h.count, Fintype.card_sum]

theorem cost (hs : P.Schedule w p) (hw : 1 ≤ w) (hp : 1 ≤ p) (hm : 1 ≤ m)
    (hk : 0 < k) (ε : ℝ) (u : Net G J A B) (hn : u.Numbered) (ht : u.Timed) :
    Cost P R w p k ε (depth k (volume u) ε) u := by
  let r := depth k (volume u) ε
  have h := paid u hn.once ht
  have ho := h.compile hs R r
  refine ⟨ho.once, ho.timed, ?_, ?_, ?_⟩
  · refine le_trans (Nat.cast_le.mpr (h.compile_count hs R r)) ?_
    rw [← volume_eq u hn]
    exact resource_at_depth _ hk _ _ _ hm
  · refine le_trans (Nat.cast_le.mpr (Terminal.compile_time
      (Terminal.root G (leaf J B)) (front u) hs R r)) ?_
    change (↑((front u).ticks * (w + R.body.ticks) ^ r : ℕ) : ℝ) ≤ _
    rw [front, Net.ticks_index]
    exact resource_at_depth _ hk _ _ _ (hw.trans (Nat.le_add_right _ _))
  · refine le_trans (Nat.cast_le.mpr (Terminal.compile_space
      (Terminal.root G (leaf J B)) (front u) hs R r)) ?_
    change (↑((front u).space * (max p R.body.space) ^ r : ℕ) : ℝ) ≤ _
    rw [front, Net.space_index]
    exact resource_at_depth _ hk _ _ _ (hp.trans (le_max_left _ _))

end

section

open SignedClock

/-!
## Masking the entire released circuit

The mask uses the same occupied-leaf enumeration as the stochastic
law. Masked operations are arbitrary replacements, including
replacement of preparations, waits and erasures.
-/

section

variable [DecidableEq J]

def physical (r : ℕ) (u : Net G J A B) := (addressed P R r u).packed

theorem physical_numbered {u : Net G J A B} (hn : (executed P R r u).events.Nodup) :
    (physical P R r u).Numbered := by
  apply Net.packed_numbered
  rw [addressed, Net.events_index]
  exact hn.map (address m r (J ⊕ B)).injective

theorem physical_resources (r : ℕ) (u : Net G J A B) :
    (physical P R r u).ticks = (executed P R r u).ticks ∧
    (physical P R r u).space = (executed P R r u).space ∧
    (physical P R r u).events.length = (executed P R r u).events.length ∧
    ((physical P R r u).Timed ↔ (executed P R r u).Timed) := by
  simp [physical, Net.packed, addressed, Net.events_index, Net.ticks_index, Net.space_index,
    Net.timed_index]

variable [Fintype J]

theorem masked_run (u : Net G J A B) (d : Hardware G (Occurrence P R r u))
    (F : Finset (Occurrence P R r u)) :
    let a := address m r (J ⊕ B)
    let b := (addressed P R r u).enumerate
    (physical P R r u).run (enabled (mask (fun _ => .actual) F)) d =
      (executed P R r u).run (flags P R u F) ((d.via b).via a) := by
  intro a b
  let h := flags P R u F ∘ a.symm
  have he (j) (hj : j ∈ (addressed P R r u).events) :
      enabled (mask (fun _ => .actual) F) (b j) = h j := by
    rw [Bool.eq_iff_iff, show h j = flags P R u F (a.symm j) from rfl, struck]
    rw [show address m r (J ⊕ B) (a.symm j) = j from a.apply_symm_apply j]
    conv_rhs => rw [← show (b j).val = j from Net.enumerate_val hj]
    simp [enabled, mask]
  rw [physical, Net.packed, Net.run_index _ _ _ h d he]
  exact Net.run_index _ _ _ _ _ (fun j _ => by simp [h, a])

theorem masked [Finite O] [DecidableEq O] {D : Companion G} (l : P.LocalRule c.cut k)
    (hc : c.Margin) (hr : R.Correct c k) (u : Net G J start B) (hu : Completed D (front u))
    (f : Wire B Q → O) (d : Hardware G (Occurrence P R r u))
    (F : Finset (Occurrence P R r u)) (hg : coarse (locate P R r u) k F = ∅) :
    (physical P R r u).reports d 1 (f ∘ R.ballot r B) (mask (fun _ => .actual) F) =
      u.expected f := by
  rw [Net.reports, masked_run, ← expected u]
  exact Terminal.sparse_replaced l hc hr hu (leaf J B) f ((classified _).mp hg) _

end

/-!
## A signed threshold including the noisy decoding circuit

The signed expansion uses the whole released network. The positive
probability assertion concerns the executed CPTP circuit, never an
individual signed term.
-/

section

open scoped ComplexOrder

variable [DecidableEq J] [DecidableEq O] [Fintype O]

def measured (r : ℕ) (u : Net G J start B) (f : Wire B Q → O)
    (d : Hardware G (Occurrence P R r u)) : O → ℝ :=
  (physical P R r u).noisy d 1 (f ∘ R.ballot r B)

def Coherent (r : ℕ) (u : Net G J start B) (f : Wire B Q → O) (q ε : ℝ) : Prop :=
  ∀ η : ℝ, 0 ≤ η → η < q →
    ∀ d : Hardware G (Occurrence P R r u), d.Close η →
    IsProbDist (measured P R r u f d) ∧
      totalVariationDistance (measured P R r u f d) (u.expected f) ≤ ε

variable [Fintype J] {D : Companion G} {w p : ℕ}

theorem coherent_error (l : P.LocalRule c.cut k) (hc : c.Margin) (hr : R.Correct c k)
    (hk : 0 < k) (u : Net G J start B) (hu : Completed D (front u))
    (hn : (executed P R r u).events.Nodup) (f : Wire B Q → O)
    (d : Hardware G (Occurrence P R r u)) (hd : d.Close (limit m)) :
    totalVariationDistance (measured P R r u f d) (u.expected f) ≤
      (1 / 2) * ((1 + rate m k (limit m) r) ^ Fintype.card (J ⊕ B) - 1) := by
  refine Net.noisy_error (locate P R r u) (once P R r u) hk (physical P R r u)
    (physical_numbered P R hn).once d hd 1 ?_ _ (u.expected f) (masked P R l hc hr u hu f d)
  rw [rectangularTraceNorm_eq_re_trace_of_posSemidef Matrix.PosSemidef.one,
    region_identity, Complex.one_re]

theorem coherent_threshold (l : P.LocalRule c.cut k) (hc : c.Margin) (hr : R.Correct c k)
    (hs : P.Schedule w p) (hw : 1 ≤ w) (hp : 1 ≤ p) (hm : 1 ≤ m) (hk : 0 < k)
    (u : Net G J start B) (hu : Completed D (front u)) (hn : u.Numbered) (ht : u.Timed)
    (f : Wire B Q → O) {ε : ℝ} (hε : 0 < ε) :
    let r := SignedClock.depth k (volume u) ε
    Cost P R w p k (min (ε / 2) (1 / 2)) r u ∧
      (physical P R r u).Numbered ∧ (physical P R r u).Timed ∧
      Coherent P R r u f (limit m) ε := by
  intro r
  have ho := cost P R hs hw hp hm hk (min (ε / 2) (1 / 2)) u hn ht
  refine ⟨ho, physical_numbered P R ho.once, (physical_resources P R r u).2.2.2.mpr ho.timed, ?_⟩
  intro η _ hη d hd
  refine ⟨Net.noisy_dist _ _ Matrix.PosSemidef.one ?_ _, ?_⟩
  · rw [region_identity, Complex.one_re]
  refine (coherent_error P R l hc hr hk u hu ho.once f d (hd.mono hη.le)).trans ?_
  rw [← volume_eq u hn]
  exact (mul_le_mul_of_nonneg_left (rate_at_depth m _ hk hε) (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans
    (by linarith)

end

end

/-!
## Output of the released circuit

A draw fixes all physical fault sites. On that draw every simultaneous
set of affected wires receives one joint permissible operation. The
classical function applied to the measured wires now uses the vote.
-/

section

open scoped ComplexOrder

variable [Fintype J] [DecidableEq J] [DecidableEq O]

abbrev Joint (r : ℕ) (u : Net G J A B) (ht : (executed P R r u).Timed)
    (F : Finset (Occurrence P R r u)) :=
  (fullTimeline P R r u ht).Adversary (flags P R u F)

def conditional (r : ℕ) (u : Net G J start B) (ht : (executed P R r u).Timed)
    (f : Wire B Q → O) (F : Finset (Occurrence P R r u)) (d : Joint P R r u ht F) : O → ℝ :=
  SupportedChannel.born (f ∘ R.ballot r B)
    (d.channel.map 1)

theorem conditional_dist [Fintype O] (r : ℕ) (u : Net G J start B)
    (ht : (executed P R r u).Timed) (f : Wire B Q → O)
    (F : Finset (Occurrence P R r u)) (d : Joint P R r u ht F) :
    IsProbDist (conditional P R r u ht f F d) := by
  refine SupportedChannel.born_dist _ (d.channel.map_posSemidef Matrix.PosSemidef.one) ?_
  rw [KrausFamily.trace_map d.channel_tp, region_identity, Complex.one_re]

theorem conditional_eq [Finite O] {D : Companion G} (l : P.LocalRule c.cut k)
    (hc : c.Margin) (hr : R.Correct c k) (hp : P.Aligned D)
    (u : Net G J start B) (hu : Completed D (front u))
    (ht : (executed P R r u).Timed) (f : Wire B Q → O)
    (F : Finset (Occurrence P R r u)) (d : Joint P R r u ht F)
    (hg : coarse (locate P R r u) k F = ∅) :
    conditional P R r u ht f F d = u.expected f := by
  rw [← expected u]
  exact Terminal.sparse_joint l hc hr hp hu (leaf J B) f ((classified _).mp hg) ht d

def mixture {Ω : Type} [Fintype Ω] (r : ℕ) (u : Net G J start B)
    (ht : (executed P R r u).Timed) (f : Wire B Q → O)
    (law : FaultRecordLaw (Occurrence P R r u) Ω)
    (d : ∀ F : Finset (Occurrence P R r u), Ω → Joint P R r u ht F) : O → ℝ :=
  mix law fun x => conditional P R r u ht f x.1 (d x.1 x.2)

def Accuracy [Fintype O] (r : ℕ) (u : Net G J start B)
    (ht : (executed P R r u).Timed) (f : Wire B Q → O) (q ε : ℝ) : Prop :=
  ∀ (Ω : Type) [Fintype Ω] (law : FaultRecordLaw (Occurrence P R r u) Ω),
    (∀ i, law.rates i ≤ q) →
    ∀ d, IsProbDist (mixture P R r u ht f law d) ∧
      totalVariationDistance (mixture P R r u ht f law d) (u.expected f) ≤ ε

end

/-!
## Stochastic threshold with physical output processing

The depth is determined before all stochastic path draws and joint
channels. The only final operation on the measured symbols is the
classical vote followed by the user’s requested report.
-/

section

variable [Fintype J] [DecidableEq J] [DecidableEq O] [Fintype O] {w p : ℕ}

theorem threshold {D : Companion G} (l : P.LocalRule c.cut k) (hc : c.Margin)
    (hr : R.Correct c k) (ha : P.Aligned D) (hs : P.Schedule w p)
    (hw : 1 ≤ w) (hb : 1 ≤ p) (hm : 1 ≤ m) (hk : 0 < k)
    (u : Net G J start B) (hu : Completed D (front u)) (hn : u.Numbered) (ht : u.Timed)
    (f : Wire B Q → O) {ε : ℝ} (hε : 0 < ε) :
    let r := depth k (volume u) ε
    ∃ ho : Cost P R w p k ε r u,
      Fintype.card (Occurrence P R r u) = (executed P R r u).events.length ∧
      Accuracy P R r u ho.timed f (cap m k) ε := by
  intro r
  have ho := cost P R hs hw hb hm hk ε u hn ht
  refine ⟨ho, count P R ho.once, ?_⟩
  intro Ω _ law hq d
  let out := fun x : Finset (Occurrence P R r u) × Ω =>
    conditional P R r u ho.timed f x.1 (d x.1 x.2)
  have hd (x) : IsProbDist (out x) := conditional_dist P R _ _ _ _ _ _
  have he (x : Finset (Occurrence P R r u) × Ω) (hx : coarse (locate P R r u) k x.1 = ∅) :
      out x = u.expected f :=
    conditional_eq P R l hc hr ha u hu _ _ _ _ hx
  have hh : ∀ i, law.rates i ≤ cap m k ^ 1 := by simpa only [pow_one] using hq
  refine ⟨mix_isProbDist law out hd, ?_⟩
  refine (mix_le law _ k (once P R r u) (cap_pos _ _).le (cap_le_one _ _) hh out hd
    (u.expected_dist f) he).trans ?_
  rw [← volume_eq u hn]
  exact bound_at_depth _ _ hk hε

theorem independent {u : Net G J start B} {ht : (executed P R r u).Timed}
    {f : Wire B Q → O} {ε q η : ℝ} (h : Accuracy P R r u ht f q ε)
    (h₀ : 0 ≤ η) (h₁ : η ≤ 1) (hq : η ≤ q)
    (d : ∀ F : Finset (Occurrence P R r u), Joint P R r u ht F) :
    let out := Network.independent η fun F => conditional P R r u ht f F (d F)
    IsProbDist out ∧ totalVariationDistance out (u.expected f) ≤ ε := by
  dsimp only
  rw [independent_eq h₀ h₁]
  exact h Unit (coins _ η h₀ h₁) (fun _ => hq) (fun F _ => d F)

end

end Release

end

end

/-!
## A stochastic threshold allowing intermediate trace vertices

Use the comparison circuit only for equality on sparse records.
The location set, timing and space are those of the original net.
-/

section

open PhysicalClock

variable {m k r w p : ℕ} {P : Book G S m} {c : Coding Q S}
    [DecidableEq O]

theorem Book.LocalRule.retained_output (h : P.LocalRule c.cut k) (u : Net G J start B)
    (hu : Retainable u) (f : Wire B Q → O) (a : J → Labels m r)
    (d : Hardware G (sites m r J)) (ha : ∀ j, Labels.Sparse k (a j)) :
    P.output c r u f a d = u.expected f := by
  obtain ⟨_, _, hp, e, _⟩ := hu
  exact h.output_of_extension e hp f a d ha

variable [Fintype J] [DecidableEq J] [Fintype O]

theorem Book.LocalRule.retained_accuracy {μ : ℕ} {L Ω : Type}
    [Fintype L] [DecidableEq L] [Fintype Ω] (h : P.LocalRule c.cut k)
    (u : Net G J start B) (hu : Retainable u) (f : Wire B Q → O)
    (wire : J × Address m r → Option L) (hw : ReuseLE wire μ) (law : FaultRecordLaw L Ω)
    {q : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1) (hr : ∀ a, law.rates a ≤ q ^ μ)
    (d : Finset L × Ω → Hardware G (sites m r J)) :
    totalVariationDistance (P.average c r u f wire law d) (u.expected f) ≤
      (Fintype.card J : ℝ) * bound m k q r := by
  refine mix_le law wire k hw hq hq1 hr
    (fun x => P.output c r u f (marks (pull wire x.1)) (d x))
    (fun _ => P.output_dist _ _ _ _ _ _) (u.expected_dist f) ?_
  intro x hx
  exact h.retained_output u hu f _ _ ((classified _).mp hx)

theorem Book.LocalRule.retained_threshold (h : P.LocalRule c.cut k) (hs : P.Schedule w p)
    (hw : 1 ≤ w) (hp : 1 ≤ p) (hm : 1 ≤ m) (hk : 0 < k)
    (u : Net G J start B) (hu : Retainable u) (hn : u.Numbered) (ht : u.Timed)
    (f : Wire B Q → O) {ε : ℝ} (hε : 0 < ε) :
    let r := depth k u.events.length ε
    P.Overhead w p k ε r u ∧
    Fintype.card (P.Occurrence r u) = (P.compile r u).events.length ∧
    P.Accurate c r u f (cap m k) ε := by
  intro r
  have ho := hs.overhead hw hp hm hk ε u hn ht
  refine ⟨ho, P.occurrence_count ho.once, ?_⟩
  intro Ω _ law hr d
  rw [P.measured_eq]
  refine ⟨P.average_dist _ _ _ _ _ _ _, ?_⟩
  have hs₁ : ∀ a, law.rates a ≤ cap m k ^ 1 := by simpa only [pow_one] using hr
  refine (h.retained_accuracy u hu f _ (P.locate_once r u) law
    (cap_pos _ _).le (cap_le_one _ _) hs₁ d).trans ?_
  rw [← hn.count]
  exact bound_at_depth _ _ hk hε

end

end

end

end FTQCLean.AharonovBenOr.Network
