/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Quantum.EncodedInput
import FTQCLean.FT.AharonovBenOr.Computation.Selector.Schedule
import FTQCLean.FT.AharonovBenOr.Computation.Digits.Threshold

/-!
# Comparison and readout tests for a selected circuit

The logical and the readout test on one fault record, at a closed input, and signed cancellation
on the local trajectories.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.Network.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Seam

open PhysicalClock SupportedChannel

variable {W : Target.SetUp Q} {c : Code Q S} {v : Script H S S}
    {P : Book G S m} {R : Reader G S m}

section

open SignedClock

/-!
## Two physical tests with a shared mark record
-/

section

variable [DecidableEq J] [DecidableEq O]

/-- Two possible comparisons on the same record. The first removes
the measured terminal. The second removes the protected computation.
The second comparison is linear in the two consecutive segments. It
therefore also holds when an environment crosses the cut. -/
structure Trial (u : Net G J C B) (a : Net G J B B) (D : Device Q B F) (y : Wire C Q)
    (f : Wire F Q → O) (g : Wire B Q → O) (ideal : O → ℝ)
    (first last : Finset J → Prop) : Prop where
  compare : ∀ E, first E → ∀ X, u.Supports (G.intact J) (fun j => decide (j ∈ E)) X →
    born f (D.map (X.map (Entrance.density y))) = ideal
  read : ∀ E, last E →
    ∀ L ∈ u.full (G.intact J) (fun j => decide (j ∈ E)),
    ∀ R ∈ a.full (G.intact J) (fun j => decide (j ∈ E)), R 1 = 1 →
      ∀ z, L (R (Matrix.fiberProj g z)) y y = L (D.adjoint.map (Matrix.fiberProj f z)) y y

omit [DecidableEq J] [DecidableEq O] in
theorem terminal_body [Nonempty S] [Nonempty B] (P : Book G S m) (R : Reader G S m)
    (T : Terminal G J B) (hr : 0 < r) :
    ∃ a, (T.compile P R r).body = some a := by
  induction r generalizing J B with
  | zero => omega
  | succ r ih =>
    cases r with
    | zero => exact ⟨_, rfl⟩
    | succ r => exact ih (T.expand P R) (Nat.succ_pos _)

variable [Fintype J] [DecidableEq (sites m r J)]

omit [DecidableEq O] in
theorem slot_record (E : Finset (sites m r J)) :
    flatten m r (marks (pull (slotsWire m r J) E)) = fun j => decide (j ∈ E) := by
  funext i
  rw [flatten_marks, decide_eq_decide, mem_pull]
  constructor
  · rintro ⟨j, hj, he⟩
    have e : i = j := ((address m r J).symm_apply_apply i).symm.trans (Option.some.inj he)
    rwa [e]
  exact fun hi => ⟨i, hi, congrArg some ((address m r J).symm_apply_apply i)⟩

end

/-!
## Evaluating the full replacement tests at a closed input
-/

section

variable [DecidableEq J] [Fintype J] [DecidableEq (sites m r J)] [Finite O] [DecidableEq O]
    [Nonempty S] [Nonempty B] {o : B ↪ J} {u : Net G J start B}
    {a : Net G (sites m r J) (region S r B) (region S r B)}

theorem AlignedTests.trial (h : AlignedTests c v P R u o w r)
    (ha : ((Terminal.root G o).compile P R r).body = some a)
    (y : Wire (region S r start) Q) (f : Wire B Q → O) :
    ∃ (t : Chain m w r (univ : Finset J)) (U : Finset J) (s : Chain m w r U),
      Trial (P.compile r u) a (repeatedRead c v r B) y f (f ∘ R.ballot r B)
        (u.expected f) (fun E => t.coarse (slotsWire m r J) E = ∅)
        (fun E => s.coarse (slotsWire m r J) E = ∅) := by
  obtain ⟨t, U, s, ht, hs⟩ := h
  refine ⟨t, U, s, ?_, ?_⟩
  · intro E he X hx
    rw [← slot_record E] at hx
    have hp := ht _ he X.adjoint.map hx.mem (pull_one _ hx.tp)
    funext z
    rw [Net.expected, empty_density y, ← repeated_closed c r, born, born,
      Terminal.Records.mass_at, Terminal.Records.mass_at, X.trace_map_mul,
      (repeatedEncode c r start).trace_map_mul, hp]
  intro E he L hl M hm h₁ z
  rw [← slot_record E] at hl hm
  have hM : M ∈ Network.cross
      (((Terminal.root G o).compile P R r).directions
        (flatten m r (marks (pull (slotsWire m r J) E)))) := by
    rw [Terminal.directions, ha]
    exact a.full_le _ hm
  rw [(hs _ he O f).pull_complete hM h₁ (Net.full_le _ _ hl)]

end

end

section

open Selector SignedClock RecordChronology

section

variable [DecidableEq J] [DecidableEq O] {a : Net G J B B} {D : Device Q B F}
    {y : Wire C Q} {f : Wire F Q → O} {g : Wire B Q → O} {ideal : O → ℝ}
    {first last : Finset J → Prop}

/-!
## Using the occupied prefix and suffix as distinct tests
-/

section

variable [Fintype J] {u : Net G J C B}

theorem Trial.packed (h : Trial u a D y f g ideal first last) :
    let b := u.thenDo a
    Trial (u.index b.enumerate) (a.index b.enumerate) D y f g ideal
      (fun E => first (pull (live b) E)) (fun E => last (pull (live b) E)) := by
  intro b
  have he (E : Finset b.Live) (i) (hi : i ∈ b.events) :
      decide (b.enumerate i ∈ E) = decide (i ∈ pull (live b) E) :=
    decide_eq_decide.mpr (packed_cut b E i hi)
  have hp (E : Finset b.Live) (X) (hx : (u.index b.enumerate).Supports
      (G.intact _) (fun i => decide (i ∈ E)) X) :
      u.Supports (G.intact _) (fun i => decide (i ∈ pull (live b) E)) X := by
    refine ⟨hx.tp, ?_⟩
    rw [← Net.full_index u b.enumerate (fun i => decide (i ∈ E)) _
      (fun i hi => he E i (List.mem_append.mpr (.inl hi)))]
    exact hx.mem
  refine ⟨fun E hE X hx => h.compare _ hE X (hp E _ hx), ?_⟩
  intro E hE L hl R hr h₁ z
  rw [Net.full_index u b.enumerate (fun i => decide (i ∈ E)) _
    (fun i hi => he E i (List.mem_append.mpr (.inl hi)))] at hl
  rw [Net.full_index a b.enumerate (fun i => decide (i ∈ E)) _
    (fun i hi => he E i (List.mem_append.mpr (.inr hi)))] at hr
  exact h.read _ hE L hl R hr h₁ z

omit [Fintype J] in
theorem Trial.together (h : Trial u a D y f g ideal first last) (E : Finset J)
    (ht : first E) (hs : last E) (M)
    (hm : (u.thenDo a).Accounts (G.intact _) (fun i => decide (i ∈ E)) M) :
    born g (M.map (Entrance.density y)) = ideal := by
  obtain ⟨X, hx, hp⟩ := hm.stages
  rw [← h.compare E ht X hx, ← KrausFamily.map_comp, Point.observed, Point.observed]
  funext z
  rw [Point.outcome, Point.outcome, pull_comp, cut_entry y hp fun L hl R hr h₁ =>
    h.read E hs L hl R hr h₁ z]

end

/-!
## Transferring both comparisons through the controlled permutation
-/

section

variable [Fintype J] [Nonempty S] {x : Q} {u : Net G J C (grid Q S)}
    {p : Net G J (grid Q S) B} {b : Wire S Q}

theorem Trial.selected (h : Trial (chosenRun u x b p) a D y f g ideal first last)
    (z : Stored.Relay x t) (hg : G.Bounded w) (hu : u.events.Nodup) :
    Trial (Selector.run z u p) (continueOn z S a) D (Sum.elim (z.coding S b) y)
      f g ideal
      (fun E => first (Selector.project z u hg hu E))
      (fun E => last (Selector.project z u hg hu E)) := by
  have hi (E : Finset (Names z S J)) : Stored.Hits E (fun j => decide (j ∈ E)) :=
    fun _ hj => of_decide_eq_true hj
  constructor
  · intro E he X hx
    have hh := h.compare _ he _ (supported z u hg hu b (hi E) p hx)
    rwa [KrausFamily.map_comp, feed_density] at hh
  intro E he L hl R hr h₁
  exact h.read _ he _ (run_full z u hg hu b (hi E) p hl) R (follow z u hg hu (hi E) a hr) h₁

end

/-!
## Evaluating a local submask inside either full test
-/

section

variable {u : Net G J C B} {E P : Finset J}

omit [DecidableEq O] in
theorem run_inside (u : Net G J C B) (d : Hardware G J) (h : E ⊆ P) :
    u.Supports (G.intact J) (fun j => decide (j ∈ P))
      (u.run (enabled (mask (active J) E)) d) := by
  refine (u.run_supports _ d).widen ?_ (fun _ _ _ => rfl)
  intro j hj
  have hn : j ∉ E := fun he => of_decide_eq_false hj (h he)
  simp [enabled, mask, hn]

theorem Trial.mask_read (h : Trial u a D y f g ideal first last) (d : Hardware G J)
    (hp : last P) (he : E ⊆ P) :
    (u.thenDo a).reports d (Entrance.density y) g (mask (active J) E) =
      measuredAfter u d (Entrance.density y) D f (mask (active J) E) := by
  have hr := run_inside a d he
  rw [Net.reports, Net.run, measuredAfter, ← KrausFamily.map_comp, Point.observed, Point.observed]
  funext z
  rw [Point.outcome, Point.outcome, pull_comp, pull_comp,
    h.read _ hp _ (run_inside u d he).mem _ hr.mem (pull_one _ hr.tp) z]

theorem Trial.mask_compare (h : Trial u a D y f g ideal first last) (d : Hardware G J)
    (hp : first P) (he : E ⊆ P) :
    measuredAfter u d (Entrance.density y) D f (mask (active J) E) = ideal :=
  h.compare _ hp _ (run_inside u d he)

end

end

/-!
## Cancel both comparisons on the actual local trajectory
-/

section

variable [DecidableEq J] [DecidableEq O] {a : Net G J B B} {D : Device Q B F}
    {y : Wire C Q} {f : Wire F Q → O} {g : Wire B Q → O} {ideal : O → ℝ}
    {first last : Finset J → Prop}
    [Fintype O] [Fintype J] {u : Net G J C B}
    [Fintype I] [DecidableEq I] [DecidableEq L] [Fintype L]
    {φ : Finset J → Finset I} {U V : Finset L} {δ μ : ℝ}

theorem Trial.distance (t : Chain m w r U) (s : Chain m w r V)
    (wire : L × Address m r → Option I) (hw : ReuseLE wire 1)
    (h : Trial u a D y f g ideal (fun E => t.coarse wire (φ E) = ∅)
      (fun E => s.coarse wire (φ E) = ∅))
    (hc : Converts φ δ (strength m w)) (hδ : 0 ≤ δ)
    (hn : (u.thenDo a).events.Nodup) (hd : D.IsTP) (hi : IsProbDist ideal) (hb : μ ≤ δ) :
    (u.thenDo a).LocalOutput y g ideal μ (2 * amount m w r (Fintype.card L)) := by
  intro η _ hη d he
  have hz := he.mono (hη.le.trans hb)
  have hp := Entrance.density_psd y
  have ht := Entrance.density_trace y
  refine ⟨Net.noisy_dist _ _ hp (by rw [ht, Complex.one_re]) _, ?_⟩
  let X := (u.thenDo a).reports d (Entrance.density y) g
  let Y := measuredAfter u d (Entrance.density y) D f
  have h1 : rectangularTraceNorm (Entrance.density y) = 1 := by
    rw [rectangularTraceNorm_eq_re_trace_of_posSemidef hp, ht, Complex.one_re]
  have hx := Net.inclusive_bound _ hn d hz hδ (Entrance.density y) g
  have hu : u.events.Nodup := (List.nodup_append.mp hn).1
  have hy := after_bound _ hu d hz hδ (Entrance.density y) D hd f
  rw [h1] at hx hy
  have h₁ := hc.distance s wire hw X Y hx hy (fun _ hP _ hE => h.mask_read d hP hE)
  have h₂ := hc.distance t wire hw Y (fun _ => ideal) hy (constant_bound _ hi hδ)
    (fun _ hP _ hE => h.mask_compare d hP hE)
  have ha : enabled (active J) = fun _ => true := by
    funext j
    simp [enabled, active]
  rw [Net.noisy, ← ha, two_mul]
  exact (statDist_triangle _ (Y (active J)) _).trans (add_le_add h₁ h₂)

end

/-!
## Replay both tests on the same joint physical record
-/

section

variable [DecidableEq J] [DecidableEq O] {a : Net G J B B} {D : Device Q B F}
    {y : Wire C Q} {f : Wire F Q → O} {g : Wire B Q → O} {ideal : O → ℝ}
    {first last : Finset J → Prop}
    [Fintype O] [Fintype J] {u : Net G J C B}
    [Fintype I] [DecidableEq I] [DecidableEq L] [Fintype L]
    {φ : Finset J → Finset I} {U V : Finset L} {δ μ : ℝ}
    {K : Implementation G H k} {η : ℝ}

theorem Trial.replay (t : Chain m w r U) (s : Chain m w r V)
    (wire : L × Address m r → Option I) (hw : ReuseLE wire 1)
    (h : Trial u a D y f g ideal (fun E => t.coarse wire (φ E) = ∅)
      (fun E => s.coarse wire (φ E) = ∅))
    (hc : Converts φ μ (strength m w))
    (c : K.Calibration δ) (p : K.Schedule (u.thenDo a)) (hu : (u.thenDo a).Numbered)
    (hi : IsProbDist ideal) (hδ : 0 ≤ δ) (h₁ : δ ≤ 1) (hη : 0 ≤ η)
    (he : k * η + δ ≤ μ) :
    p.rows.Accurate y g ideal η (2 * amount m w r (Fintype.card L)) :=
  c.accurate p hu y g (fun E => t.coarse wire (φ E) = ∅ ∧ s.coarse wire (φ E) = ∅)
    (fun E he => h.together E he.1 he.2) hδ h₁ hη fun law owner hb out ho h =>
    hc.parents t s law owner (fun j => (hb j).trans he) wire hw out ho hi
      fun ω hy hz => h ω ⟨hy, hz⟩

end

end

end Seam

end

end FTQCLean.AharonovBenOr.Network.ComputationCode
