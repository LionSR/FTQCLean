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

Two tests on one fault record, their extension to all marked replacements, and signed cancellation
on the local trajectories.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Seam

open PhysicalClock SupportedChannel

variable {W : Target.SetUp Q} {c : Code Q S} {v : Script H S S}
    {P : Book G S m} {R : Reader G S m}

section

open PhysicalClock SignedClock RecordChronology

/-!
## A logical test for the full marked replacement space
-/

section

variable [DecidableEq J] [Fintype J] {u : Net G J A B} {p : J → Bool}

variable [Nonempty Q] {t : Chain m w r (univ : Finset J)} {D : Companion G}

/-- A unital element of the full marked space suffices. This allows
linear comparison maps after restricting a noisy input to one basis word. -/
def Strong (c : Code Q S) (v : Script H S S) (P : Book G S m)
    (u : Net G J A B) (t : Chain m w r (univ : Finset J)) :=
  ∀ F, t.project F = ∅ → ∀ K : Pull Q (region S r A) (region S r B),
    K ∈ (P.compile r u).full (G.intact _) (flatten m r (marks F)) → K 1 = 1 →
      ∀ M : Act Q B B, (repeatedEncode c r A).adjoint.map
        (K ((repeatedRead c v r B).adjoint.map M)) = u.ideal.adjoint.map M

theorem Trimmed.strong {y : Net G J A C} {o : B → C}
    (h : Trimmed c v P y p t) (hr : RecoveryRange c v)
    (hy : y.Simple) (hs : Shadow D id o u y) (ha : P.Aligned D)
    (hu : ∀ i ∈ u.events, p i) : Strong c v P u t := by
  intro F hF K hm ht M
  have hh := hs.compile ha r
  rw [regionMap_id] at hh
  rw [← full_restrict _ (enclosed_scope P hu r)] at hm
  obtain ⟨N, hn, he⟩ := hh.full (Classical.arbitrary Q) _ hm
  obtain ⟨z, hz⟩ := h.pure hy hF (Net.full_le _ _ hn)
  have h1 := he 1
  rw [expose_id] at h1
  rw [expose_one, ht] at h1
  have hi := LinearMap.congr_fun hz 1
  rw [LinearMap.comp_apply, LinearMap.comp_apply, pull_one _ (hr.repeatedRead_tp _ _), h1,
    pull_one _ (repeatedEncode_tp _ _ _), LinearMap.smul_apply, pull_one _ y.ideal_tp] at hi
  let x : Wire A Q := fun _ => Classical.arbitrary Q
  have hu : z = 1 := by
    have hdiag := congrArg (fun Z : Act Q A A => Z x x) hi
    simpa only [Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul, mul_one] using hdiag.symm
  rw [hu, one_smul] at hz
  have hv := LinearMap.congr_fun hz (expose o M)
  have hm : Link id o u.ideal y.ideal := hs.extension.run _ _
  rwa [LinearMap.comp_apply, LinearMap.comp_apply, hr.repeated_link r (visible_injection hs),
    he, expose_id, hm, expose_id] at hv

theorem strong_recursion [Nonempty B] (hc : Corrects c q v) (hr : RecoveryRange c v)
    (hl : 1 < ℓ) (hk : ℓ ≤ q) (hp : Holds P c ℓ) (hw : Bounded G w)
    (hs : P.Schedule d b) (ha : P.Aligned D) (r : ℕ)
    (hu : Completed D u) {o : B ↪ J} (hn : (Terminal.root G o).Paid u) :
    ∃ t : Chain m w r univ, Strong c v P u t := by
  let i := Classical.arbitrary B
  let p := fun j => decide (j ≠ o i)
  have hc' (j) (hj : j ∈ u.events) : p j := by
    change decide (j ≠ o i) = true
    exact decide_eq_true fun he => hn.fresh i (he ▸ hj)
  obtain ⟨_, _, y, hy, hx⟩ := hu
  obtain ⟨z, hz, hz', hm⟩ := hide_spares hx hy (o i) (by simp [p] : p (o i) = false)
  rw [List.filter_eq_self.mpr hc'] at hm
  obtain ⟨t, ht⟩ := trimmed_recursion hc hl hk (Classical.arbitrary Q) hp hs hw r z
    (p := p) (by rw [hm]; exact hn.once)
  exact ⟨t, ht.strong hr hz' hz ha hc'⟩

end

/-!
## Logical and readout tests for all positive spreads
-/

section

variable [DecidableEq J] [Fintype J] [Nonempty S] [Nonempty B]
    {u : Net G J A B} {o : B ↪ J} {U : Finset J} {s : Chain m w r U}

def StrongTests (c : Code Q S) (v : Script H S S) (P : Book G S m) (R : Reader G S m)
    (u : Net G J A B) (o : B ↪ J) (w r : ℕ) :=
  ∃ (t : Chain m w r (univ : Finset J)) (U : Finset J) (s : Chain m w r U),
    Strong c v P u t ∧ Visible c v P R u o s

variable [Nonempty Q] {D : Companion G}

theorem standard_strong (hc : Corrects c q v) (hr : RecoveryRange c v) (hq : 2 ≤ q)
    (hp : P.LocalRule (cut c 1) 1) (hd : Consistent R c 1)
    (ha : P.Aligned D) (r : ℕ) (hu : Completed D u) (o : B ↪ J) :
    StrongTests c v P R u o 1 r := by
  obtain ⟨t, ht⟩ := ordinary m r J
  obtain ⟨_, _, y, hy, hx⟩ := hu
  refine ⟨t, univ, t, (ht.trimmed hc (by omega) hp y).strong hr hy hx ha (fun _ _ => rfl),
    fun _ hF _ _ f => ?_⟩
  exact sparse_observation hc hr hq hp hd u o f (ht.sparse hF)

theorem charged_strong (hc : Corrects c q v) (hr : RecoveryRange c v)
    (hl : 1 < ℓ) (hq : 2 * ℓ ≤ q) (hp : Holds P c ℓ) (hd : Consistent R c 1)
    (hw : Bounded G w) (h₂ : 2 ≤ w) (hs : P.Schedule d b) (ha : P.Aligned D)
    (r : ℕ) (hu : Completed D u) (hn : (Terminal.root G o).Paid u) :
    StrongTests c v P R u o w r := by
  obtain ⟨t, ht⟩ := strong_recursion hc hr hl (by omega) hp hw hs ha r hu hn
  obtain ⟨s, hg⟩ := read_recursion hc hr hl (by omega) hp hd hw h₂ hs r hn
  exact ⟨t, _, s, ht, fun _ hF _ _ f => hg.report hF f⟩

end

end

/-!
## Obtaining the two tests from the self-recursive code
-/

section

open PhysicalClock Release Target

variable (h : Definition20 (alphabet W) W S q ℓ) (hf : W.letters.Finite)
    (hl : 1 < ℓ) (hq : 2 * ℓ ≤ q)

def StrongCompiler [Nonempty S] (Y : NativeCompiler W S 1) (h : Definition20 (alphabet W) W S q ℓ)
    (w : ℕ) :=
  ∀ (I : Type) [DecidableEq I] [Fintype I] (A B : Ports) [Nonempty B]
    (u : Net (alphabet W).clocked I A B), u.events.Nodup → u.Timed → ∀ r,
      StrongTests h.code h.recovery Y.book Y.reader (front u) (Release.leaf I B) w r

include hf hq in
theorem strong_compiler :
    let _ := h.sites
    ∃ (Y : NativeCompiler W S 1) (w : ℕ), StrongCompiler Y h w := by
  let _ := h.sites
  let _ := h.universal.alphabet_size
  by_cases he : ℓ = 1
  · subst ℓ
    have hy := h.native_compatible hf hq
    refine ⟨h.native hf hq, 1, ?_⟩
    intro I _ _ A B _ u hn ht r
    exact standard_strong h.corrects h.range (by omega) hy.localRule hy.readerRule
      hy.alignment r (source_completed _) _
  have hl : 1 < ℓ := by have := h.positive; omega
  let _ := clockedFinite hf
  let L := prepared h hf hl hq
  let m := Reader.slots h.decode L.count
  have hm : L.count ≤ m := by unfold m Reader.slots; omega
  obtain ⟨w, hw⟩ := finite_width (G := (alphabet W).clocked)
  refine ⟨aligned h hf hl hq, max w 2, ?_⟩
  intro I _ _ A B _ u hn ht r
  exact charged_strong h.corrects h.range hl hq (prepared_holds h hl hq hf hm)
    (h.cool_install L.count hq) (fun g => (hw g).trans (le_max_left _ _)) (le_max_right _ _)
    (L.schedule hm h.ports) (L.aligned hm) r (source_completed _) (Release.paid u hn ht)

end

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
      ∀ z, L (R (test g z)) y y = L (D.adjoint.map (test f z)) y y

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

theorem StrongTests.trial (h : StrongTests c v P R u o w r)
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
  have hM : M ∈ LevelReduction.cross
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
    p.rows.Accurate y g ideal η (2 * amount m w r (Fintype.card L)) := by
  intro Ω _ a hr d
  let M (ω : Finset p.rows.net.Live × Ω) (V : Finset J) :=
    (p.replay (p.rows.flags ω.1) (d ω.1 ω.2)).run (c.virtual V)
  let out (ω : Finset p.rows.net.Live × Ω) (V : Finset J) :=
    born g ((M ω V).map (Entrance.density y))
  let z (ω : Finset (p.rows.net.Live ⊕ J) × Ω) := (ω.1.toLeft, ω.2)
  let b := Draw.withCoins a J δ hδ h₁
  let w (ω : Finset (p.rows.net.Live ⊕ J) × Ω) := out (z ω) ω.1.toRight
  have ho (ω) : IsProbDist (w ω) := by
    have ht := ((p.replay _ (d (z ω).1 (z ω).2)).accounts (c.virtual ω.1.toRight)).tp
    refine born_dist _ ((M (z ω) ω.1.toRight).map_posSemidef (Entrance.density_psd y)) ?_
    rw [KrausFamily.trace_map ht, Entrance.density_trace, Complex.one_re]
  have ha : p.rows.law y g a d = mix b w := by
    refine Eq.trans ?_ (Draw.withCoins_mix a hδ h₁ out).symm
    funext o
    refine sum_congr rfl fun ω _ => congrArg (a.joint ω.1 ω.2 * ·) ?_
    exact c.average hu (p.replay _ (d ω.1 ω.2)) g (Entrance.density y) o
  rw [ha]
  refine ⟨mix_isProbDist b w ho, hc.parents t s b (Draw.parent p.rows.ledger)
    (fun j => (Draw.parent_rate a _ hδ h₁ hη hr j).trans he) wire hw w ho hi ?_⟩
  intro ω hy hz
  exact h.together _ hy hz _ (c.charged p ω.1 (d ω.1.toLeft ω.2))

end

end

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
