/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Basis.RepeatedInput

/-!
# Threshold with repeated inputs and classical reports

Locations, cost and laws of the circuit with its loaders and readers, and its stochastic and signed
error bounds.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F H K S : Ports} {G : Alphabet Q} {J O : Type}

variable {m k r : ℕ} {P : Book G S m} {c : Coding Q S}

section

open PhysicalClock

namespace Entrance

variable (P : Book G S m) (L R : Reader G S m) [Nonempty S] [Nonempty A] [Nonempty B]

/-!
## The hardware occurrence set of the combined computation

Addresses include both panels. Only the occupied addresses are
possible fault sites, including paid waits and discard operations.
-/

section

def addressed (r : ℕ) (u : Net G J A B) :=
  (executed P L R r u).index (address m r ((J ⊕ A) ⊕ B))

variable [DecidableEq J]

abbrev Occurrence (r : ℕ) (u : Net G J A B) := (addressed P L R r u).Live

theorem count {u : Net G J A B} (hn : (executed P L R r u).events.Nodup) :
    Fintype.card (Occurrence P L R r u) = (executed P L R r u).events.length := by
  rw [Fintype.card_coe, addressed, Net.events_index,
    List.toFinset_card_of_nodup (hn.map (address m r ((J ⊕ A) ⊕ B)).injective), List.length_map]

def locate (r : ℕ) (u : Net G J A B) (j : ((J ⊕ A) ⊕ B) × Address m r) :
    Option (Occurrence P L R r u) :=
  if h : j ∈ (addressed P L R r u).events.toFinset then some ⟨j, h⟩ else none

theorem locate_iff (u : Net G J A B) (j : ((J ⊕ A) ⊕ B) × Address m r) (x : Occurrence P L R r u) :
    locate P L R r u j = some x ↔ j = x.val := by
  constructor
  · unfold locate
    split
    · exact fun he => congrArg Subtype.val (Option.some.inj he)
    simp
  rintro rfl
  simp [locate, x.property]

variable [Fintype J]

theorem once (r : ℕ) (u : Net G J A B) : ReuseLE (locate P L R r u) 1 :=
  reuseLE_one _ fun i j a hi hj =>
    ((locate_iff P L R u i a).mp hi).trans ((locate_iff P L R u j a).mp hj).symm

def flags (u : Net G J A B) (F : Finset (Occurrence P L R r u)) :=
  flatten m r (marks (pull (locate P L R r u) F))

theorem struck (u : Net G J A B) (F : Finset (Occurrence P L R r u))
    (i : sites m r ((J ⊕ A) ⊕ B)) :
    flags P L R u F i = true ↔ ∃ a ∈ F, address m r ((J ⊕ A) ⊕ B) i = a.val := by
  rw [flags, physical_hit]
  exact exists_congr fun a => and_congr_right fun _ => locate_iff P L R u _ a

end

/-!
## Combined overhead for classical inputs and reports

The logical volume counts the source, incoming symbols and outgoing
symbols. The bases of the polylogarithms are independent of the
requested accuracy, source, word and physical noise.
-/

section

variable {w p : ℕ}

def volume (u : Net G J A B) := u.events.length + Fintype.card A + Fintype.card B

structure Cost (w p k : ℕ) (ε : ℝ) (r : ℕ) (u : Net G J A B) : Prop where
  once : (executed P L R r u).events.Nodup
  timed : (executed P L R r u).Timed
  size : ((executed P L R r u).events.length : ℝ) ≤
    allowance k (volume u) ε (volume u) m
  time : ((executed P L R r u).ticks : ℝ) ≤
    allowance k (volume u) ε u.ticks (L.body.ticks + (w + R.body.ticks))
  space : ((executed P L R r u).space : ℝ) ≤
    allowance k (volume u) ε u.space (max L.body.space (max p R.body.space))

variable [Fintype J]

omit [Nonempty A] [Nonempty B] in
theorem volume_eq (u : Net G J A B) (h : u.Numbered) : volume u = Fintype.card ((J ⊕ A) ⊕ B) := by
  rw [volume, h.count, Fintype.card_sum, Fintype.card_sum]

theorem cost (hs : P.Schedule w p) (hw : 1 ≤ w) (hp : 1 ≤ p) (hm : 1 ≤ m)
    (hk : 0 < k) (ε : ℝ) (u : Net G J A B) (hn : u.Numbered) (ht : u.Timed) :
    Cost P L R w p k ε (depth k (volume u) ε) u := by
  let r := depth k (volume u) ε
  have h := paid u hn.once ht
  have ho := h.iterate hs L R r
  refine ⟨ho.once, ho.timed, ?_, ?_, ?_⟩
  · refine le_trans (Nat.cast_le.mpr (h.compile_count hs L R r)) ?_
    rw [← volume_eq u hn]
    exact resource_at_depth _ hk _ _ _ hm
  · refine le_trans (Nat.cast_le.mpr (compile_time
      (initial J A B) (Terminal.root G (final J A B)) (front u) hs L R r)) ?_
    change (↑((front u).ticks * (L.body.ticks + (w + R.body.ticks)) ^ r : ℕ) : ℝ) ≤ _
    rw [front, Net.ticks_index]
    exact resource_at_depth _ hk _ _ _ (hw.trans
      ((Nat.le_add_right _ _).trans (Nat.le_add_left _ _)))
  · refine le_trans (Nat.cast_le.mpr (compile_space
      (initial J A B) (Terminal.root G (final J A B)) (front u) hs L R r)) ?_
    change (↑((front u).space * (max L.body.space (max p R.body.space)) ^ r : ℕ) : ℝ) ≤ _
    rw [front, Net.space_index]
    exact resource_at_depth _ hk _ _ _ (hp.trans ((le_max_left _ _).trans (le_max_right _ _)))

end

/-!
## Law on the actual input-to-output experiment

The supplied state is a normalized computational basis word repeated
through the site tree. A mark on the ensuing physical trajectory is
charged once, even when the simultaneous fault is not a product.
-/

section

open scoped ComplexOrder

omit [Nonempty A] in
theorem density_psd (x : Wire A Q) : (density x).PosSemidef :=
  (prepare x).map_posSemidef Matrix.PosSemidef.one

omit [Nonempty A] [Nonempty B] in
theorem expected_dist [Fintype O] [DecidableEq O] (u : Net G J A B)
    (a : Wire A Q) (f : Wire B Q → O) : IsProbDist (expected u a f) := by
  refine SupportedChannel.born_dist _ (u.ideal.map_posSemidef (density_psd _)) ?_
  rw [KrausFamily.trace_map u.ideal_tp, density_trace, Complex.one_re]

variable [Fintype J] [DecidableEq J] [DecidableEq O]

abbrev Joint (r : ℕ) (u : Net G J A B) (ht : (executed P L R r u).Timed)
    (F : Finset (Occurrence P L R r u)) :=
  (fullTimeline P L R r u ht).Noise (flags P L R u F)

def conditional (r : ℕ) (u : Net G J A B) (ht : (executed P L R r u).Timed)
    (a : Wire A Q) (f : Wire B Q → O)
    (F : Finset (Occurrence P L R r u)) (d : Joint P L R r u ht F) : O → ℝ :=
  SupportedChannel.born (f ∘ R.ballot r B)
    (((fullTimeline P L R r u ht).operate (flags P L R u F) d).map (density (repetition S r a)))

theorem conditional_dist [Fintype O] (r : ℕ) (u : Net G J A B)
    (ht : (executed P L R r u).Timed) (a : Wire A Q) (f : Wire B Q → O)
    (F : Finset (Occurrence P L R r u)) (d : Joint P L R r u ht F) :
    IsProbDist (conditional P L R r u ht a f F d) := by
  let M := (fullTimeline P L R r u ht).operate (flags P L R u F) d
  have hm : M.IsTP := (fullTimeline P L R r u ht).operate_tp (flags P L R u F) d
  refine SupportedChannel.born_dist _ (M.map_posSemidef (density_psd _)) ?_
  rw [KrausFamily.trace_map hm, density_trace, Complex.one_re]

theorem conditional_eq [Finite O] {D : Companion G} (l : P.LocalRule c.cut k)
    (hc : c.Margin) (hl : L.Writes c k) (hr : R.Correct c k) (hp : P.Aligned D)
    (u : Net G J A B) (hu : Completed D (front u))
    (ht : (executed P L R r u).Timed) (a : Wire A Q) (f : Wire B Q → O)
    (F : Finset (Occurrence P L R r u)) (d : Joint P L R r u ht F)
    (hg : coarse (locate P L R r u) k F = ∅) :
    conditional P L R r u ht a f F d = expected u a f := by
  rw [← expected_front u]
  exact sparse_joint l hc hl hr hp hu (initial J A B) (final J A B) a f
    ((classified _).mp hg) ht d

def mixture {Ω : Type} [Fintype Ω] (r : ℕ) (u : Net G J A B)
    (ht : (executed P L R r u).Timed) (a : Wire A Q) (f : Wire B Q → O)
    (law : FaultRecordLaw (Occurrence P L R r u) Ω)
    (d : ∀ F : Finset (Occurrence P L R r u), Ω → Joint P L R r u ht F) : O → ℝ :=
  mix law fun x => conditional P L R r u ht a f x.1 (d x.1 x.2)

def Accuracy [Fintype O] (r : ℕ) (u : Net G J A B)
    (ht : (executed P L R r u).Timed) (a : Wire A Q) (f : Wire B Q → O)
    (q ε : ℝ) : Prop :=
  ∀ (Ω : Type) [Fintype Ω] (law : FaultRecordLaw (Occurrence P L R r u) Ω),
    (∀ i, law.rates i ≤ q) →
    ∀ d, IsProbDist (mixture P L R r u ht a f law d) ∧
      statDist (mixture P L R r u ht a f law d) (expected u a f) ≤ ε

end

section

open SignedClock

/-!
## Masking the combined circuit for the signed fault expansion

This enumeration is the same as for the stochastic law. Its
operational use here permits replacement of the entire marked
vertex, including a gate acting on the raw input.
-/

section

variable [DecidableEq J]

def physical (r : ℕ) (u : Net G J A B) := (addressed P L R r u).packed

theorem physical_numbered {u : Net G J A B} (hn : (executed P L R r u).events.Nodup) :
    (physical P L R r u).Numbered := by
  apply Net.packed_numbered
  rw [addressed, Net.events_index]
  exact hn.map (address m r ((J ⊕ A) ⊕ B)).injective

theorem physical_resources (r : ℕ) (u : Net G J A B) :
    (physical P L R r u).ticks = (executed P L R r u).ticks ∧
    (physical P L R r u).space = (executed P L R r u).space ∧
    (physical P L R r u).events.length = (executed P L R r u).events.length ∧
    ((physical P L R r u).Timed ↔ (executed P L R r u).Timed) := by
  simp [physical, Net.packed, addressed, Net.events_index, Net.ticks_index, Net.space_index,
    Net.timed_index]

variable [Fintype J]

theorem masked_run (u : Net G J A B) (d : Hardware G (Occurrence P L R r u))
    (F : Finset (Occurrence P L R r u)) :
    let a := address m r ((J ⊕ A) ⊕ B)
    let b := (addressed P L R r u).enumerate
    (physical P L R r u).run (enabled (mask (fun _ => .actual) F)) d =
      (executed P L R r u).run (flags P L R u F) ((d.via b).via a) := by
  intro a b
  let h := flags P L R u F ∘ a.symm
  have he (j) (hj : j ∈ (addressed P L R r u).events) :
      enabled (mask (fun _ => .actual) F) (b j) = h j := by
    rw [Bool.eq_iff_iff, show h j = flags P L R u F (a.symm j) from rfl, struck]
    rw [show address m r ((J ⊕ A) ⊕ B) (a.symm j) = j from a.apply_symm_apply j]
    conv_rhs => rw [← show (b j).val = j from Net.enumerate_val hj]
    simp [enabled, mask]
  rw [physical, Net.packed, Net.run_index _ _ _ h d he]
  exact Net.run_index _ _ _ _ _ (fun j _ => by simp [h, a])

theorem masked [Finite O] [DecidableEq O] {D : Companion G} (l : P.LocalRule c.cut k)
    (hc : c.Margin) (hl : L.Writes c k) (hr : R.Correct c k) (hp : P.Aligned D)
    (u : Net G J A B) (hu : Completed D (front u))
    (a : Wire A Q) (f : Wire B Q → O) (d : Hardware G (Occurrence P L R r u))
    (F : Finset (Occurrence P L R r u)) (hg : coarse (locate P L R r u) k F = ∅) :
    (physical P L R r u).reports d (density (repetition S r a))
      (f ∘ R.ballot r B) (mask (fun _ => .actual) F) =
      expected u a f := by
  rw [Net.reports, masked_run, ← expected_front u]
  exact sparse_replaced l hc hl hr hp hu (initial J A B) (final J A B) a f
    ((classified _).mp hg) _

end

/-!
## The signed fault expansion for externally supplied words

The input to the diamond-norm estimate is a rank-one projector of
trace norm one. The conclusion concerns the executed channel. A
signed summand does not define a probability distribution.
-/

section

open scoped ComplexOrder

variable [DecidableEq J] [DecidableEq O] [Fintype O]

def measured (r : ℕ) (u : Net G J A B) (a : Wire A Q) (f : Wire B Q → O)
    (d : Hardware G (Occurrence P L R r u)) : O → ℝ :=
  (physical P L R r u).noisy d (density (repetition S r a)) (f ∘ R.ballot r B)

def Coherent (r : ℕ) (u : Net G J A B) (a : Wire A Q) (f : Wire B Q → O) (q ε : ℝ) : Prop :=
  ∀ η : ℝ, 0 ≤ η → η < q →
    ∀ d : Hardware G (Occurrence P L R r u), d.Close η →
    IsProbDist (measured P L R r u a f d) ∧
      statDist (measured P L R r u a f d) (expected u a f) ≤ ε

variable [Fintype J] {D : Companion G} {w p : ℕ}

theorem coherent_error (l : P.LocalRule c.cut k) (hc : c.Margin)
    (hl : L.Writes c k) (hr : R.Correct c k) (ha : P.Aligned D)
    (hk : 0 < k) (u : Net G J A B) (hu : Completed D (front u))
    (hn : (executed P L R r u).events.Nodup) (a : Wire A Q) (f : Wire B Q → O)
    (d : Hardware G (Occurrence P L R r u)) (hd : d.Close (limit m)) :
    statDist (measured P L R r u a f d) (expected u a f) ≤
      (1 / 2) * ((1 + rate m k (limit m) r) ^ Fintype.card ((J ⊕ A) ⊕ B) - 1) := by
  refine Net.noisy_error (locate P L R r u) (once P L R r u) hk (physical P L R r u)
    (physical_numbered P L R hn).once d hd (density (repetition S r a)) ?_ _ (expected u a f)
    (masked P L R l hc hl hr ha u hu a f d)
  rw [rectangularTraceNorm_eq_re_trace_of_posSemidef (density_psd _),
    density_trace, Complex.one_re]

theorem coherent_threshold (l : P.LocalRule c.cut k) (hc : c.Margin)
    (hl : L.Writes c k) (hr : R.Correct c k) (ha : P.Aligned D)
    (hs : P.Schedule w p) (hw : 1 ≤ w) (hp : 1 ≤ p) (hm : 1 ≤ m) (hk : 0 < k)
    (u : Net G J A B) (hu : Completed D (front u)) (hn : u.Numbered) (ht : u.Timed)
    (a : Wire A Q) (f : Wire B Q → O) {ε : ℝ} (hε : 0 < ε) :
    let r := SignedClock.depth k (volume u) ε
    Cost P L R w p k (min (ε / 2) (1 / 2)) r u ∧
      (physical P L R r u).Numbered ∧ (physical P L R r u).Timed ∧
      Coherent P L R r u a f (limit m) ε := by
  intro r
  have ho := cost P L R hs hw hp hm hk (min (ε / 2) (1 / 2)) u hn ht
  refine ⟨ho, physical_numbered P L R ho.once,
    (physical_resources P L R r u).2.2.2.mpr ho.timed, ?_⟩
  intro η _ hη d hd
  refine ⟨Net.noisy_dist _ _ (density_psd _) ?_ _, ?_⟩
  · rw [density_trace, Complex.one_re]
  refine (coherent_error P L R l hc hl hr ha hk u hu ho.once a f d (hd.mono hη.le)).trans ?_
  rw [← volume_eq u hn]
  exact (mul_le_mul_of_nonneg_left (rate_at_depth m _ hk hε) (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans
    (by linarith)

end

end

/-!
## The stochastic threshold through both interfaces

The same finite network serves all classical input words. On each
one, the estimate holds for every permitted distribution of faults
and every path-dependent sequence of joint output operations.
-/

section

variable [Fintype J] [DecidableEq J] [DecidableEq O] [Fintype O] {w p : ℕ}

theorem threshold {D : Companion G} (l : P.LocalRule c.cut k) (hc : c.Margin)
    (hl : L.Writes c k) (hr : R.Correct c k) (ha : P.Aligned D) (hs : P.Schedule w p)
    (hw : 1 ≤ w) (hb : 1 ≤ p) (hm : 1 ≤ m) (hk : 0 < k)
    (u : Net G J A B) (hu : Completed D (front u)) (hn : u.Numbered) (ht : u.Timed)
    (a : Wire A Q) (f : Wire B Q → O) {ε : ℝ} (hε : 0 < ε) :
    let r := depth k (volume u) ε
    ∃ ho : Cost P L R w p k ε r u,
      Fintype.card (Occurrence P L R r u) = (executed P L R r u).events.length ∧
      Accuracy P L R r u ho.timed a f (cap m k) ε := by
  intro r
  have ho := cost P L R hs hw hb hm hk ε u hn ht
  refine ⟨ho, count P L R ho.once, ?_⟩
  intro Ω _ law hq d
  let out := fun x : Finset (Occurrence P L R r u) × Ω =>
    conditional P L R r u ho.timed a f x.1 (d x.1 x.2)
  have hd (x) : IsProbDist (out x) := conditional_dist P L R _ _ _ _ _ _ _
  have he (x : Finset (Occurrence P L R r u) × Ω) (hx : coarse (locate P L R r u) k x.1 = ∅) :
      out x = expected u a f :=
    conditional_eq P L R l hc hl hr ha u hu _ a _ _ _ hx
  have hh : ∀ i, law.rates i ≤ cap m k ^ 1 := by simpa only [pow_one] using hq
  refine ⟨mix_isProbDist law out hd, ?_⟩
  refine (mix_le law _ k (once P L R r u) (cap_pos _ _).le (cap_le_one _ _) hh out hd
    (expected_dist u a f) he).trans ?_
  rw [← volume_eq u hn]
  exact bound_at_depth _ _ hk hε

theorem independent {u : Net G J A B} {ht : (executed P L R r u).Timed}
    {a : Wire A Q} {f : Wire B Q → O} {ε q η : ℝ} (h : Accuracy P L R r u ht a f q ε)
    (h₀ : 0 ≤ η) (h₁ : η ≤ 1) (hq : η ≤ q)
    (d : ∀ F : Finset (Occurrence P L R r u), Joint P L R r u ht F) :
    let out := LevelReduction.independent η fun F => conditional P L R r u ht a f F (d F)
    IsProbDist out ∧ statDist out (expected u a f) ≤ ε := by
  dsimp only
  rw [independent_eq h₀ h₁]
  exact h Unit (coins _ η h₀ h₁) (fun _ => hq) (fun F _ => d F)

end

end Entrance

end

/-!
## The simulation does not require event names from the caller

The source may give the same name to all occurrences of a
gate. Canonical numbering distinguishes the syntactic vertices
and changes neither semantics nor resources.
-/

namespace Entrance

variable (u : Net G J A B)

def canonical := (Script.tag u.forget).net.packed

theorem canonical_numbered : (canonical u).Numbered :=
  Net.packed_numbered (Script.tag u.forget).once

theorem canonical_forget : (canonical u).forget = u.forget :=
  (Net.forget_index _ _).trans (Script.tag u.forget).erases

theorem canonical_timed : (canonical u).Timed ↔ u.Timed := by
  rw [← Net.forget_timed, canonical_forget, Net.forget_timed]

theorem canonical_ticks : (canonical u).ticks = u.ticks := by
  rw [← Net.forget_ticks, canonical_forget, Net.forget_ticks]

theorem canonical_space : (canonical u).space = u.space := by
  rw [← Net.forget_space, canonical_forget, Net.forget_space]

theorem forget_length : u.forget.events.length = u.events.length := by
  rw [Net.forget, Net.events_index, List.length_map]

theorem canonical_length : (canonical u).events.length = u.events.length := by
  rw [← forget_length, canonical_forget, forget_length]

theorem canonical_volume : volume (canonical u) = volume u := by
  rw [volume, volume, canonical_length]

theorem canonical_ideal : (canonical u).ideal = u.ideal := by
  calc
    _ = (canonical u).forget.ideal := (Net.ideal_index _ _).symm
    _ = u.forget.ideal := congrArg Net.ideal (canonical_forget u)
    _ = _ := Net.ideal_index _ _

theorem canonical_expected [DecidableEq O] (x : Wire A Q) (f : Wire B Q → O) :
    expected (canonical u) x f = expected u x f := by
  rw [expected, expected, canonical_ideal]

end Entrance

/-!
## Expressing all overhead in the original source units

In a circuit whose gates touch at most three wires, both input
and output cardinalities are at most three times the volume.
The factor seven in the bound includes both endpoint trees.
The input count and the peak workspace count are distinct.
-/

section

open PhysicalClock

namespace Entrance

def Small (G : Alphabet Q) : Prop :=
  ∀ g, max (Fintype.card (G.input g)) (Fintype.card (G.output g)) ≤ 3

theorem small_space (h : Small G) (u : Net G J A B) : u.space ≤ 3 * u.events.length := by
  induction u with
  | gate _ g => rw [Net.space, Net.events, List.length_singleton, mul_one]; exact h g
  | thenDo u v hu hv =>
    rw [Net.events, List.length_append, Net.space]
    omega
  | both u v hu hv =>
    rw [Net.events, List.length_append, Net.space]
    omega
  | wires u _ _ hu => exact hu

theorem volume_bound (h : Small G) (u : Net G J A B) : volume u ≤ 7 * u.events.length := by
  unfold volume
  have h1 := (input_space u).trans (small_space h u)
  have h2 := u.output_space.trans (small_space h u)
  omega

theorem region_count (S A : Ports) (r : ℕ) :
    Fintype.card (region S r A) = Fintype.card A * Fintype.card S ^ r := by
  induction r generalizing A with
  | zero => rw [pow_zero, mul_one]; rfl
  | succ r ih =>
    rw [region, ih, pow_succ', ← mul_assoc]
    exact congrArg (· * Fintype.card S ^ r) (Fintype.card_prod A S)

variable (P : Book G S m) (L R : Reader G S m) [Nonempty S] [Nonempty A] [Nonempty B]

structure Bounds (w p k : ℕ) (ε : ℝ) (r : ℕ) (u : Net G J A B) : Prop where
  once : (executed P L R r u).events.Nodup
  timed : (executed P L R r u).Timed
  input : (Fintype.card (region S r A) : ℝ) ≤
    allowance k (7 * u.events.length) ε (Fintype.card A) (Fintype.card S)
  output : (Fintype.card (region S r B) : ℝ) ≤
    allowance k (7 * u.events.length) ε (Fintype.card B) (Fintype.card S)
  size : ((executed P L R r u).events.length : ℝ) ≤
    allowance k (7 * u.events.length) ε (7 * u.events.length) m
  time : ((executed P L R r u).ticks : ℝ) ≤
    allowance k (7 * u.events.length) ε u.ticks (L.body.ticks + (w + R.body.ticks))
  space : ((executed P L R r u).space : ℝ) ≤
    allowance k (7 * u.events.length) ε u.space (max L.body.space (max p R.body.space))

theorem bounds {w p : ℕ} (hw : 1 ≤ w) (hp : 1 ≤ p) (hm : 1 ≤ m)
    (hk : 0 < k) {ε : ℝ} (hε : 0 < ε) (h : Small G) {u : Net G J A B}
    (hc : Cost P L R w p k ε (depth k (volume u) ε) u) :
    Bounds P L R w p k ε (depth k (volume u) ε) u := by
  have hv := volume_bound h u
  have hw' := hw.trans ((Nat.le_add_right w R.body.ticks).trans (Nat.le_add_left _ L.body.ticks))
  have hp' := hp.trans ((le_max_left p R.body.space).trans (le_max_right L.body.space _))
  refine ⟨hc.once, hc.timed, ?_, ?_, hc.size.trans (allowance_mono hk hm hε hv hv),
    hc.time.trans (allowance_mono hk hw' hε hv le_rfl),
    hc.space.trans (allowance_mono hk hp' hε hv le_rfl)⟩
  · rw [region_count]
    exact (resource_at_depth _ hk _ _ _ Fintype.card_pos).trans
      (allowance_mono hk Fintype.card_pos hε hv le_rfl)
  rw [region_count]
  exact (resource_at_depth _ hk _ _ _ Fintype.card_pos).trans
    (allowance_mono hk Fintype.card_pos hε hv le_rfl)

end Entrance

end

/-!
## Reusing the slot width across different parents

A gate, a loading operation and a decoding operation never have
the same parent. Embedding each of their slot sets in the same
maximum saves a sum in the base of the threshold estimate.
-/

section

variable {n w p : ℕ} (i : Fin m ↪ Fin n)

def widen (h : m ≤ n) : Fin m ↪ Fin n :=
  ⟨fun a => ⟨a.val, a.isLt.trans_le h⟩,
    fun _ _ he => Fin.ext (congrArg (@Fin.val n) he)⟩

namespace Book

def widen (P : Book G S m) (i : Fin m ↪ Fin n) : Book G S n where
  recipe g := (P.recipe g).index i

theorem LocalRule.widen (h : P.LocalRule c.cut k) :
    (P.widen i).LocalRule c.cut k := by
  intro g a ha
  rw [Book.widen, Net.path_index]
  exact h g _ ((tally_index i a).trans ha)

theorem Aligned.widen {D : Companion G} (h : P.Aligned D) :
    (P.widen i).Aligned D := fun e => (h e).index i

theorem Schedule.widen (h : P.Schedule w p) : (P.widen i).Schedule w p where
  once g := by
    rw [Book.widen, Net.events_index]
    exact (h.once g).map i.injective
  timed g := (Net.timed_index _ _).mpr (h.timed g)
  ticks g := (Net.ticks_index _ _).trans (h.ticks g)
  space g := (Net.space_index _ _).trans_le (h.space g)

end Book

namespace Reader

def widen (L : Reader G S m) (i : Fin m ↪ Fin n) : Reader G S n where
  body := L.body.index i
  last := L.last.trans i
  fresh := by
    intro j hj
    rw [Net.events_index] at hj
    obtain ⟨a, ha, he⟩ := List.mem_map.mp hj
    exact L.fresh j (i.injective he ▸ ha)
  once := by rw [Net.events_index]; exact L.once.map i.injective
  timed := (Net.timed_index _ _).mpr L.timed
  vote := L.vote

variable {L : Reader G S m}

theorem Writes.widen (h : L.Writes c k) : (L.widen i).Writes c k := by
  intro a ha
  rw [Reader.widen, Net.path_index]
  exact h _ ((tally_index i a).trans ha)

theorem Correct.widen (h : L.Correct c k) : (L.widen i).Correct c k := by
  intro a ha
  rw [Reader.widen, Net.path_index]
  exact h _ ((tally_index i a).trans ha)

theorem install_writes (u : Script G S S) (m : ℕ) (ht : u.Timed) (q : Q)
    (hc : LinearWrites c) (hr : Supplies c k u) :
    (install u m ht q).Writes c k := by
  apply writes_of_supplies _ hc
  change Supplies c k ((Script.place u _).index (bodySlot u m)).forget
  rwa [Net.forget_index, Script.place_forget]

end Reader

end

end

end FTQCLean.AharonovBenOr.LevelReduction
