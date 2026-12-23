/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Pulse.Comparison

/-!
# Accuracy of a run with repeated inputs and noisy readout

Joint stochastic noise and local coherent noise on one timed circuit, with a common recursion depth
for both boundary comparisons.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Seam

open PhysicalClock SupportedChannel SignedClock RecordChronology

variable {W : Target.SetUp Q} {c : Code Q S} {v : Script H S S}
    {P : Book G S m} {L R : Reader G S m}

section

open Function

/-!
## Inclusive sums for a linear experiment with a final quantum channel
-/

section

variable [DecidableEq O] [DecidableEq J] [Fintype J]

def measuredAfter (u : Net G J A B) (d : Hardware G J)
    (M : Act Q A A) (D : KrausFamily (Wire B Q) (Wire C T))
    (f : Wire C T → O) (x : J → Mode) : O → ℝ :=
  born f (D.map ((u.run (enabled x) d).map M))

theorem toggle {N : Type} [AddCommGroup N] (T : (J → Mode) → N)
    (i : J) (x : J → Mode) (F : Finset J) :
    inclusive (paths T x) (insert i F) =
      inclusive (paths T x) F - inclusive (paths T (update x i .ideal)) F := by
  unfold inclusive
  rw [← sum_sub_distrib, sum_filter, sum_filter]
  exact sum_congr rfl fun _ _ => path_insert _ _ _ _ _

theorem included (u : Net G J A B) (hu : u.events.Nodup)
    (d : Hardware G J) (M : Act Q A A) (D : KrausFamily (Wire B Q) (Wire C T))
    (f : Wire C T → O)
    (x : J → Mode) (F : Finset J) (ho : ∀ i ∈ F, i ∈ u.events) (hx : ∀ i ∈ F, x i = .actual) :
    inclusive (paths (measuredAfter u d M D f) x) F =
      born f (D.map (u.evaluate (changes d x F) M)) := by
  induction F using Finset.induction_on generalizing x with
  | empty =>
    have he : changes d x ∅ = Net.switches (enabled x) d := by
      funext j g
      simp [changes]
    rw [total, he, Net.evaluate_run]
    rfl
  | @insert i F hi ih =>
    have hv := ho i (mem_insert_self _ _)
    have hf : ∀ j ∈ F, j ∈ u.events := fun j hj => ho j (mem_insert_of_mem hj)
    have he : ∀ j ∈ F, x j = .actual := fun j hj => hx j (mem_insert_of_mem hj)
    have ht : ∀ j ∈ F, update x i .ideal j = .actual := by
      intro j hj
      rw [update_of_ne (show j ≠ i from fun h => hi (h ▸ hj)), he j hj]
    rw [toggle, ih x hf he, ih _ hf ht,
      Net.changes_insert u d hu _ _ _ hv hi (hx i (mem_insert_self _ _)),
      LinearMap.sub_apply, map_sub, read_sub]

end

/-!
## A clean quantum comparison adds no signed variation cost
-/

section

variable [DecidableEq J] [Fintype J] [DecidableEq O] [Fintype O] {η : ℝ}

omit [Fintype O] in
theorem vacant (u : Net G J A B) (d : Hardware G J)
    (M : Act Q A A) (D : KrausFamily (Wire B Q) (Wire C T))
    (f : Wire C T → O)
    (x : J → Mode) (F : Finset J) {i : J} (hi : i ∈ F)
    (hv : i ∉ u.events) : inclusive (paths (measuredAfter u d M D f) x) F = 0 := by
  let T := measuredAfter u d M D f
  have he : paths T (update x i .ideal) = paths T x := by
    funext S
    refine coefficients_congr fun U _ => ?_
    have hh : u.evaluate (Net.switches (enabled (mask (update x i .ideal) U)) d) =
        u.evaluate (Net.switches (enabled (mask x U)) d) := by
      apply Net.evaluate_eq
      intro j hj
      have hji : j ≠ i := fun h => hv (h ▸ hj)
      funext g
      simp [Net.switches, enabled, mask, hji]
    simp only [T, measuredAfter, ← Net.evaluate_run, hh]
  rw [← insert_eq_of_mem hi, toggle, he, sub_self]

theorem after_bound (u : Net G J A B) (hu : u.events.Nodup)
    (d : Hardware G J) (h : d.Close η) (hq : 0 ≤ η) (M : Act Q A A)
    (D : KrausFamily (Wire B Q) (Wire C T))
    (hd : D.IsTP) (f : Wire C T → O) :
    SignedClock.Bounded (variation O) (paths (measuredAfter u d M D f) (active J))
      (rectangularTraceNorm M) η := by
  intro F
  change (variation O).size (inclusive (paths (measuredAfter u d M D f) (active J)) F) ≤ _
  by_cases ho : ∀ j ∈ F, j ∈ u.events
  · rw [included u hu _ _ _ _ (active J) F ho (fun _ _ => rfl)]
    exact (read_variation _ _).trans ((hd.rectangularTraceNorm_map_le _).trans
      ((Net.paid_bound h hq _ F u hu ho).plain M))
  push Not at ho
  obtain ⟨i, hi, hv⟩ := ho
  rw [vacant u _ _ _ _ _ _ hi hv, (variation O).zero]
  exact mul_nonneg (pow_nonneg hq _) (rectangularTraceNorm_nonneg _)

omit [DecidableEq O] in
theorem constant_bound (J : Type) [Fintype J] [DecidableEq J]
    {v : O → ℝ} (hv : IsProbDist v) (hη : 0 ≤ η) :
    SignedClock.Bounded (variation O) (paths (fun _ => v) (active J)) 1 η := by
  intro F
  change (variation O).size (inclusive (paths (fun _ => v) (active J)) F) ≤ _
  rcases F.eq_empty_or_nonempty with rfl | hf
  · rw [total, variation_prob hv, card_empty, pow_zero, mul_one]
  have hh : inclusive (paths (fun _ => v) (active J)) F = 0 := by
    exact sum_eq_zero fun T h => coefficients_zero (hf.mono (mem_filter.mp h).2)
      (fun _ _ => rfl)
  rw [hh, (variation O).zero]
  exact mul_nonneg (pow_nonneg hη _) zero_le_one

end

end

/-!
## Every physical subdraw can use the path lemma for its ambient marked set
-/

section

def selective (d : Hardware G J) (e : J → Bool) : Hardware G J where
  replace j g := if e j then d.replace j g else G.gate g
  complete j g := by
    split
    · exact d.complete j g
    exact G.complete g

theorem enlarge {e f : J → Bool} (h : ∀ j, e j → f j)
    (u : Net G J A B) (d : Hardware G J) :
    u.run e d = u.run f (selective d e) := by
  induction u with
  | gate j g =>
    by_cases hj : e j
    · simp [Net.run, selective, hj, h j hj]
    simp [Net.run, selective, hj]
  | thenDo _ _ a b | both _ _ a b => rw [Net.run, Net.run, a, b]
  | wires _ _ _ a => rw [Net.run, Net.run, a]

open Entrance

variable [DecidableEq J] [Nonempty S] [Nonempty A] [Nonempty B]
    {u : Net G J A B} {E F : Finset (Occurrence P L R r u)}

theorem inside [Fintype J] (h : E ⊆ F) (i) :
    Entrance.flags P L R u E i → Entrance.flags P L R u F i := by
  rw [struck, struck]
  exact fun ⟨j, hj, he⟩ => ⟨j, h hj, he⟩

def working (P : Book G S m) (L : Reader G S m) (r : ℕ) (u : Net G J A B) :=
  Entrance.compile P L r (initial J A B) (front u)

omit [Nonempty A] [Nonempty B] [DecidableEq J] in
theorem part (T : Terminal G J B) (u : Net G J A B) :
    u.events.Sublist (T.finish u).events := by
  rcases T with ⟨_ | y, _⟩
  · exact .refl _
  exact List.sublist_append_left _ _

end

section

open Entrance

/-!
## Evaluating the physical prefix in the very same occurrence space
-/

section

variable [DecidableEq J] [Nonempty S] [Nonempty A] [Nonempty B] {u : Net G J A B}

def numbering (P : Book G S m) (L R : Reader G S m) (r : ℕ) (u : Net G J A B) :=
  (addressed P L R r u).enumerate ∘ address m r ((J ⊕ A) ⊕ B)

def holding (P : Book G S m) (L R : Reader G S m) (r : ℕ) (u : Net G J A B) :=
  (working P L r u).index (numbering P L R r u)

theorem reserved_name {i} (hi : i ∈ (working P L r u).events) :
    (numbering P L R r u i).val = address m r ((J ⊕ A) ⊕ B) i := by
  apply Net.enumerate_val
  rw [addressed, Net.events_index]
  exact List.mem_map.mpr ⟨i, (part (tail P R r u) _).subset hi, rfl⟩

theorem holding_once (hn : (executed P L R r u).events.Nodup) :
    (holding P L R r u).events.Nodup := by
  rw [holding, Net.events_index]
  refine List.Nodup.map_on (fun i hi j hj h => ?_)
    (hn.sublist (part (tail P R r u) _))
  apply (address m r ((J ⊕ A) ⊕ B)).injective
  rw [← reserved_name (R := R) hi, ← reserved_name (R := R) hj, h]

theorem holding_mask [Fintype J] (d : Hardware G (Occurrence P L R r u))
    (E : Finset (Occurrence P L R r u)) :
    (holding P L R r u).run (enabled (mask (active _) E)) d =
      (working P L r u).run (Entrance.flags P L R u E)
        (d.via (numbering P L R r u)) := by
  refine Net.run_index _ _ _ _ _ ?_
  intro i hi
  rw [Bool.eq_iff_iff, struck, ← reserved_name (R := R) hi]
  simp [enabled, mask, active]

end

/-!
## Exact signed cancellation separately before and after the comparison
-/

section

variable [DecidableEq J] [Fintype J] [Nonempty S] [Nonempty A] [Nonempty B]
    [Finite O] [DecidableEq O] {u : Net G J A B}
    {t : Chain m w r (gates (initial J A B))} {s : Chain m w r (gates (final J A B))}

variable {d' : Hardware G (Occurrence P L R r u)} {E F : Finset (Occurrence P L R r u)}

def intermediate (c : Code Q S) (v : Script H S S)
    (u : Net G J A B) (d : Hardware G (Occurrence P L R r u))
    (x : Wire A Q) (f : Wire B Q → O) :=
  measuredAfter (holding P L R r u) d (density (repetition S r x)) (repeatedRead c v r B) f

theorem read_masks (hs : Observed c v P R (front u) (Terminal.root _ (final J A B)) s)
    (hF : s.coarse (locate P L R r u) F = ∅) (hE : E ⊆ F)
    (x : Wire A Q) (f : Wire B Q → O) :
    (physical P L R r u).reports d' (density (repetition S r x))
      (f ∘ R.ballot r B) (mask (active _) E) =
      intermediate c v u d' x f (mask (active _) E) := by
  rw [Net.reports, intermediate, measuredAfter, holding_mask]
  unfold active
  rw [masked_run,
    enlarge (inside hE) (executed P L R r u), enlarge (inside hE) (working P L r u)]
  exact local_read hs (F := pull (locate P L R r u) F) hF L (initial J A B) x f
    (selective (d'.via (numbering P L R r u)) _)

omit [Finite O] in
theorem compare_masks (ht : Compares c v P L (front u) (initial J A B) t)
    (hF : t.coarse (locate P L R r u) F = ∅) (hE : E ⊆ F)
    (x : Wire A Q) (f : Wire B Q → O) :
    intermediate c v u d' x f (mask (active _) E) = expected u x f := by
  rw [intermediate, measuredAfter, holding_mask, enlarge (inside hE), ← expected_front u]
  exact local_compare ht (F := pull (locate P L R r u) F) hF x f _

end

/-!
## The local diamond estimate for actual hardware and repeated inputs
-/

section

variable [DecidableEq J] [Fintype J] [Nonempty S] [Nonempty A] [Nonempty B]
    [Fintype O] [DecidableEq O] {u : Net G J A B}
    {t : Chain m w r (gates (initial J A B))} {s : Chain m w r (gates (final J A B))}

theorem signed_distance [Nonempty Q] (hr : RecoveryRange c v)
    (ht : Compares c v P L (front u) (initial J A B) t)
    (hs : Observed c v P R (front u) (Terminal.root _ (final J A B)) s) (hn : u.Numbered)
    (ho : (executed P L R r u).events.Nodup) (x : Wire A Q) (f : Wire B Q → O)
    (d : Hardware G (Occurrence P L R r u)) (hd : d.Close (strength m w)) :
    statDist (measured P L R r u x f d) (expected u x f) ≤ 2 * amount m w r (volume u) := by
  let T := (physical P L R r u).reports d (density (repetition S r x)) (f ∘ R.ballot r B)
  let U := intermediate c v u d x f
  let wire := locate P L R r u
  have he : rectangularTraceNorm (density (repetition S r x)) = 1 := by
    rw [rectangularTraceNorm_eq_re_trace_of_posSemidef (density_psd _),
      density_trace, Complex.one_re]
  have hT := Net.inclusive_bound _ (physical_numbered P L R ho).once d hd
    (strength_pos m w).le (density (repetition S r x)) (f ∘ R.ballot r B)
  have hU := after_bound _ (holding_once ho) d hd (strength_pos m w).le
    (density (repetition S r x)) _ (hr.repeatedRead_tp r B) f
  rw [he] at hT hU
  have h₁ := s.distance wire (once P L R r u) T U hT hU
    (fun _ hF _ hE => read_masks hs hF hE x f)
  have h₂ := t.distance wire (once P L R r u) U (fun _ => expected u x f) hU
    (constant_bound _ (expected_dist u x f) (strength_pos m w).le)
    (fun _ hF _ hE => compare_masks ht hF hE x f)
  have hh : T (active _) = measured P L R r u x f d := by
    have hh : enabled (active (Occurrence P L R r u)) = fun _ => true := by
      funext i
      simp [enabled, active]
    unfold T
    rw [Net.reports, hh]
    rfl
  rw [← hh, volume_eq u hn, two_mul]
  exact (statDist_triangle _ (U (active _)) _).trans (add_le_add h₁ h₂)

end

end

/-!
## A common recursion depth pays for both boundary comparisons
-/

section

theorem amount_at_depth (m w v : ℕ) {ε : ℝ} (hε : 0 < ε) :
    2 * amount m w (PhysicalClock.depth 1 v (precision ε)) v ≤ ε / 2 := by
  let d := PhysicalClock.depth 1 v (precision ε)
  let a := w * m
  have hp := limit_pos a
  have hc := limit_gain a Nat.one_pos
  have hl : 2 * limit a ≤ 1 := by
    have hh := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 4) (n := a)
    rw [pow_one] at hc
    nlinarith
  have ht : 2 * ((v : ℝ) * rate a 1 (limit a) d) ≤ precision ε := by
    rw [rate_eq, ← mul_assoc, ← mul_assoc]
    apply le_trans _ (geometric_at_depth v Nat.one_pos (precision_pos hε))
    exact mul_le_mul (by nlinarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg v)])
      (pow_le_pow_left₀ (by positivity) hc _) (by positivity) (by positivity)
  have he := rate_bounds hp.le (limit_le a) (hc.trans (by norm_num)) d
  have h₁ : (v : ℝ) * rate a 1 (limit a) d ≤ 1 / 2 := by
    unfold precision at ht
    linarith [min_le_right ε (1 : ℝ)]
  have hh := (nonempty_estimate v he.1 h₁).trans ht
  change 2 * ((1 + rate a 1 (limit a) d) ^ v - 1) ≤ ε / 2
  unfold precision at hh
  linarith [min_le_left ε (1 : ℝ)]

open Entrance

variable [DecidableEq J] [Fintype J] [Nonempty S] [Nonempty A] [Nonempty B]
    [Fintype O] [DecidableEq O] {u : Net G J A B}
    {t : Chain m w r (gates (initial J A B))} {s : Chain m w r (gates (final J A B))}

theorem signed_rows [Nonempty Q] (hr : RecoveryRange c v)
    (ht : Compares c v P L (front u) (initial J A B) t)
    (hs : Observed c v P R (front u) (Terminal.root _ (final J A B)) s)
    (hn : u.Numbered) (hz : (executed P L R r u).Timed)
    (ho : (executed P L R r u).events.Nodup) (x : Wire A Q) (f : Wire B Q → O) :
    (fullTimeline P L R r u hz).net.LocalOutput (repetition S r x)
      (f ∘ R.ballot r B) (expected u x f) (strength m w) (2 * amount m w r (volume u)) := by
  apply input_on_rows hz x
  intro η _ hη d hd
  refine ⟨Net.noisy_dist _ _ (density_psd _) ?_ _, ?_⟩
  · rw [density_trace, Complex.one_re]
  exact signed_distance hr ht hs hn ho x f d (hd.mono hη.le)

end

/-!
## Bounding joint noisy rows by two events on the same occurrence set
-/

section

variable [DecidableEq J] [Fintype J] [DecidableEq (sites m r J)] [Fintype O] [DecidableEq O]
    {U V : Finset J}

def stateLaw [DecidableEq I] {Ω : Type} [Fintype Ω] (z : Rows G I A B)
    (ρ : Act Q A A) (f : Wire B Q → O)
    (p : FaultRecordLaw z.net.Live Ω) (d : ∀ F, Ω → z.Fault F) : O → ℝ :=
  mix p fun y => born f ((z.operate (z.flags y.1) (d y.1 y.2)).map ρ)

def StateBound [DecidableEq I] (z : Rows G I A B)
    (ρ : Act Q A A) (f : Wire B Q → O) (ideal : O → ℝ) (q ε : ℝ) : Prop :=
  ∀ (Ω : Type) [Fintype Ω] (p : FaultRecordLaw z.net.Live Ω), (∀ i, p.rates i ≤ q) →
    ∀ d, IsProbDist (stateLaw z ρ f p d) ∧ statDist (stateLaw z ρ f p d) ideal ≤ ε

theorem state_mixture (t : Chain m w r U) (s : Chain m w r V) (z : Rows G (sites m r J) A B)
    (ρ : Act Q A A) (hp : ρ.PosSemidef) (ht : ρ.trace.re = 1)
    (f : Wire B Q → O) {ideal : O → ℝ} (hi : IsProbDist ideal)
    (hs : ∀ F, t.project F = ∅ → s.project F = ∅ →
      ∀ d : z.Noise (flatten m r (marks F)),
      born f ((z.operate (flatten m r (marks F)) d).map ρ) = ideal) :
    StateBound z ρ f ideal (strength m w) (2 * amount m w r (Fintype.card J)) := by
  classical
  intro Ω _ law hq d
  let out := fun y : Finset z.net.Live × Ω =>
    born f ((z.operate (z.flags y.1) (d y.1 y.2)).map ρ)
  have hd (y) : IsProbDist (out y) := by
    let M := z.operate (z.flags y.1) (d y.1 y.2)
    refine born_dist _ (M.map_posSemidef hp) ?_
    rw [KrausFamily.trace_map (z.operate_tp _ _), ht]
  refine ⟨mix_isProbDist law out hd, ?_⟩
  refine le_trans ?_ (t.failures s _ (rowLocation_once z) law hq)
  refine statDist_mixture_le (fun _ => law.joint_nonneg _ _)
    (by rw [Fintype.sum_prod_type]; exact law.stochastic.sum_eq_one) hd hi _ ?_
  intro y hy
  rw [not_or, not_nonempty_iff_eq_empty, not_nonempty_iff_eq_empty] at hy
  suffices ∀ T : z.Noise (z.flags y.1),
      born f ((z.operate (z.flags y.1) T).map ρ) = ideal from
    this (d y.1 y.2)
  rw [row_marked z y.1]
  exact hs _ hy.1 hy.2

theorem mixture (t : Chain m w r U) (s : Chain m w r V) (z : Rows G (sites m r J) A B)
    (x : Wire A Q) (f : Wire B Q → O) {ideal : O → ℝ} (hi : IsProbDist ideal)
    (hs : ∀ F, t.project F = ∅ → s.project F = ∅ →
      ∀ d : z.Noise (flatten m r (marks F)),
      born f ((z.operate (flatten m r (marks F)) d).map (Entrance.density x)) = ideal) :
    z.Accurate x f ideal (strength m w) (2 * amount m w r (Fintype.card J)) :=
  state_mixture t s z (Entrance.density x) (Entrance.density_psd x)
    (by rw [Entrance.density_trace, Complex.one_re]) f hi hs

end

/-!
## Accuracy of the joint stochastic model at the actual timed rows
-/

section

open Entrance

variable [DecidableEq J] [Fintype J] [Nonempty S] [Nonempty A] [Nonempty B]
    [Fintype O] [DecidableEq O] {u : Net G J A B}
    {t : Chain m w r (gates (initial J A B))} {s : Chain m w r (gates (final J A B))}

variable [DecidableEq (sites m r ((J ⊕ A) ⊕ B))]

theorem joint_rows (ht : Compares c v P L (front u) (initial J A B) t)
    (hs : Observed c v P R (front u) (Terminal.root _ (final J A B)) s)
    (hn : u.Numbered) (hz : (executed P L R r u).Timed)
    (x : Wire A Q) (f : Wire B Q → O) :
    (fullTimeline P L R r u hz).Accurate (repetition S r x)
      (f ∘ R.ballot r B) (expected u x f) (strength m w) (2 * amount m w r (volume u)) := by
  rw [volume_eq u hn]
  refine mixture t s _ _ _ (expected_dist u x f) ?_
  intro F hF hG d
  rw [← expected_front u]
  exact joint_exact ht hs hF hG x f hz d

end

/-!
## Unconditional execution bounds from the installed physical book
-/

section

open Target Entrance

variable {h : Definition20 (alphabet W) W S q ℓ} {Y : InputCompiler W S 1}
    [Fintype J] [Nonempty A] [Nonempty B] [Nonempty S]

theorem Valid.issued (hv : Valid Y h w) (hl : 1 < ℓ) (hq : 2 * ℓ ≤ q)
    (u : Net (alphabet W).clocked J A B) (hn : u.Numbered) (ht : u.Timed)
    {ε : ℝ} (hε : 0 < ε) :
    (Y.issue Nat.one_pos u hn ht ε).Output u (strength Y.slots w) ε := by
  classical
  let _ := h.universal.alphabet_size
  let r := PhysicalClock.depth 1 (volume u) (precision ε)
  have ho := Y.expense Nat.one_pos u hn ht ε
  obtain ⟨t, s, h₁, h₂⟩ := hv.pair hl hq u hn ht r
  have hm := amount_at_depth Y.slots w (volume u) hε
  intro x O _ _ f
  constructor
  · intro Ω _ law hp d
    obtain ⟨hd, he⟩ := joint_rows h₁ h₂ hn ho.timed x f Ω law hp d
    exact ⟨hd, he.trans hm⟩
  intro η hη h' d hd
  obtain ⟨hp, he⟩ := signed_rows h.range h₁ h₂ hn ho.timed ho.once x f η hη h' d hd
  exact ⟨hp, he.trans hm⟩

end

end Seam

section

open PhysicalClock Entrance Target

variable {W : SetUp Q}

/-!
## Choosing a finite physical library uniformly for all positive spreads
-/

theorem Definition20.paired_compiler (h : Definition20 (alphabet W) W S q ℓ)
    (hf : W.letters.Finite) (hq : 2 * ℓ ≤ q)
    (D : Control (alphabet W).clocked) (hd : D.Acts h.code W.blank) :
    let _ := h.sites
    ∃ (Y : InputCompiler W S 1) (μ : ℝ), 0 < μ ∧ μ ≤ 1 ∧
      ∀ (I : Type) [Fintype I] (A B : Ports) [Nonempty A] [Nonempty B]
        (y : Net (alphabet W).clocked I A B) (hn : y.Numbered) (ht : y.Timed)
        (ε : ℝ), 0 < ε → (Y.issue Nat.one_pos y hn ht ε).Output y μ ε := by
  let _ := h.sites
  by_cases he : ℓ = 1
  · subst ℓ
    let Y := h.library D hf hq
    refine ⟨Y, Y.rate, Y.rate_pos, Y.rate_le, ?_⟩
    intro I _ A B _ _ y hn ht ε hε
    exact Y.issued_output Nat.one_pos y hn ht h (h.library_verified D hf hq hd) hq hε
  have hl : 1 < ℓ := by have := h.positive; omega
  let Y := Seam.library h D hf hl hq
  obtain ⟨w, hw⟩ := Seam.library_valid h D hf hl hq hd
  refine ⟨Y, Seam.strength Y.slots w, Seam.strength_pos _ _, Seam.strength_le _ _, ?_⟩
  intro I _ A B _ _ y hn ht ε hε
  exact hw.issued hl hq y hn ht hε

/-!
## Repeated-input probability and local coherent thresholds at the two-spread bound
-/

/-- The gate set implements itself, including the two-site input control.
The level, timing, vote and rate are all independent of the word. -/
theorem Definition20.theorem12_13_spread
    (h : Definition20 (alphabet W) W S q ℓ) (hf : W.letters.Finite)
    (hq : 2 * ℓ ≤ q)
    (D : Control (alphabet W).clocked) (hd : D.Acts h.code W.blank) :
    ∃ (μ : ℝ) (C : Budget) (E : Polylog), 0 < μ ∧
    ∀ (J : Type) (A B : Ports) [Nonempty A] [Nonempty B]
      (u : Net (alphabet W).clocked J A B), u.Timed → ∀ ε : ℝ, 0 < ε →
    ∃ z : LoadedRun W S A B,
      z.level = depth 1 (volume u) (precision ε) ∧
      z.rows.net.events.Nodup ∧ z.rows.net.Timed ∧ C.Holds u z.rows.net u.space ε ∧
      (Fintype.card (region S z.level A) : ℝ) ≤ Fintype.card A * E.cost u.events.length ε ∧
      (Fintype.card (region S z.level B) : ℝ) ≤ Fintype.card B * E.cost u.events.length ε ∧
      ∀ (x : Wire A Q) (O : Type) [Fintype O] [DecidableEq O] (f : Wire B Q → O),
        (∀ (Ω : Type) [Fintype Ω] (law : FaultRecordLaw z.rows.net.Live Ω),
          (∀ i, law.rates i ≤ μ) → ∀ d : ∀ F, Ω → z.rows.Fault F,
          let out := z.rows.law (repetition S z.level x) (f ∘ z.vote) law d
          IsProbDist out ∧ variation out (expected u x f) ≤ ε) ∧
        (∀ η : ℝ, 0 ≤ η → η < μ →
          ∀ d : PostGate (alphabet W).clocked z.names, d.Within η →
          let out := z.rows.net.noisy d.after (density (repetition S z.level x)) (f ∘ z.vote)
          IsProbDist out ∧ variation out (expected u x f) ≤ ε) := by
  let _ := h.sites
  obtain ⟨Y, μ, hp, _, hy⟩ := h.paired_compiler hf hq D hd
  let E := InputCompiler.copies W S 0 0
  refine ⟨μ, Y.budget 0 0, E, hp, ?_⟩
  intro J A B _ _ u ht ε hε
  have hn := canonical_numbered u
  have ht' := (canonical_timed u).mpr ht
  let z := Y.issue Nat.one_pos (canonical u) hn ht' ε
  have hs : z.Simulates u (Y.budget 0 0) E μ ε :=
    ⟨Y.issue_costed Nat.one_pos _ hn ht' hε (price_own u ε),
      (hy _ A B _ hn ht' ε hε).canonical⟩
  refine ⟨z, ?_, hs.once, hs.timed, hs.cost, hs.registers A, hs.registers B, ?_⟩
  · change depth 1 (volume (canonical u)) (precision ε) = _
    rw [canonical_volume]
  intro x O _ _ f
  obtain ⟨hr, hl⟩ := hs.output x O f
  exact ⟨fun _ _ law => hr.recorded law, fun _ => hl.physical⟩

/-!
## Universal source synthesis before the charged physical schedule
-/

/-- The local hardware alphabet is fixed. Each bounded source gate is
approximated by the actual finite universal-library construction. -/
theorem Definition20.theorem14_spread
    (h : Definition20 (alphabet W) W S q ℓ) (hf : W.letters.Finite)
    (hq : 2 * ℓ ≤ q)
    (D : Control (alphabet W).clocked) (hd : D.Acts h.code W.blank) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ b : ℕ, ∃ (C : Budget) (E : Polylog),
    ∀ (K : Alphabet Q), K.Bounded b →
    ∀ (J : Type) (A B : Ports) [Nonempty A] [Nonempty B]
      (u : Net K J A B), u.Timed → ∀ ε : ℝ, 0 < ε →
    ∃ z : LoadedRun W S A B,
      z.rows.net.events.Nodup ∧ z.rows.net.Timed ∧ C.Holds u z.rows.net u.space ε ∧
      (Fintype.card (region S z.level A) : ℝ) ≤ Fintype.card A * E.cost u.events.length ε ∧
      (Fintype.card (region S z.level B) : ℝ) ≤ Fintype.card B * E.cost u.events.length ε ∧
      ∀ (x : Wire A Q) (O : Type) [Fintype O] [DecidableEq O] (f : Wire B Q → O),
        (∀ (Ω : Type) [Fintype Ω] (law : FaultRecordLaw z.rows.net.Live Ω),
          (∀ i, law.rates i ≤ μ) → ∀ d : ∀ F, Ω → z.rows.Fault F,
          let out := z.rows.law (repetition S z.level x) (f ∘ z.vote) law d
          IsProbDist out ∧ variation out (expected u x f) ≤ ε) ∧
        (∀ η : ℝ, 0 ≤ η → η < μ →
          ∀ d : PostGate (alphabet W).clocked z.names, d.Within η →
          let out := z.rows.net.noisy d.after (density (repetition S z.level x)) (f ∘ z.vote)
          IsProbDist out ∧ variation out (expected u x f) ≤ ε) := by
  let _ := h.sites
  obtain ⟨Y, μ, hp, _, hy⟩ := h.paired_compiler hf hq D hd
  refine ⟨μ, hp, ?_⟩
  intro b
  obtain ⟨w, d, _, all⟩ := (clocked_complete h.universal).libraries b
  let C := (Y.budget w d).increase
  let E := (InputCompiler.copies W S w d).increase
  refine ⟨C, E, ?_⟩
  intro K hK J A B _ _ u ht ε hε
  obtain ⟨I, y, he⟩ := translate (all K hK) u ht (by positivity : 0 < min (ε / 2) 1)
  have he' : 0 < ε / 2 := by positivity
  let z := Y.issue Nat.one_pos y he.numbered he.timed (ε / 2)
  have hs : z.Simulates u C E μ ε :=
    ⟨(Y.issue_costed Nat.one_pos y he.numbered he.timed he' (price_translation he)).half hε,
      (hy I A B y he.numbered he.timed _ he').transfer he hε⟩
  refine ⟨z, hs.once, hs.timed, hs.cost, hs.registers A, hs.registers B, ?_⟩
  intro x O _ _ f
  obtain ⟨hr, hl⟩ := hs.output x O f
  exact ⟨fun _ _ law => hr.recorded law, fun _ => hl.physical⟩

end

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
