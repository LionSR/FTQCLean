/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Quantum.EncodedInput

/-!
# Diamond-norm accuracy with a reference system

Seminorms over all reference systems, inclusive diamond estimates for a recursive circuit, and
measured outputs of the unmeasured prefix of the schedule.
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

/-!
## A seminorm for every reference system and test operator
-/

section

variable {X Y Z : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype Z] [DecidableEq Z]

def amplified (Y : Type) [Fintype Y] [DecidableEq Y]
    (M : Matrix (X × Z) (X × Z) ℂ) : Gauge (Process X Y) where
  size L := rectangularTraceNorm (tensorMapIdLM L M) / rectangularTraceNorm M
  nonneg _ := div_nonneg (rectangularTraceNorm_nonneg _) (rectangularTraceNorm_nonneg _)
  zero := by
    have he : tensorMapIdLM (0 : Process X Y) M = 0 := by ext i j; rfl
    rw [he, rectangularTraceNorm_zero, zero_div]
  add_le L H := by
    have he : tensorMapIdLM (L + H) M = tensorMapIdLM L M + tensorMapIdLM H M := by
      ext i j
      rfl
    rw [he, ← add_div]
    exact div_le_div_of_nonneg_right (rectangularTraceNorm_add_le _ _)
      (rectangularTraceNorm_nonneg M)
  zsmul_le z L := by
    have he : tensorMapIdLM ((z : ℂ) • L) M = (z : ℂ) • tensorMapIdLM L M := by
      ext i j
      rfl
    rw [← Int.cast_smul_eq_zsmul ℂ, he, rectangularTraceNorm_smul, Complex.norm_intCast,
      ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast, mul_div_assoc]

theorem amplified_iff {L : Process X Y} {a : ℝ} (M : Matrix (X × Z) (X × Z) ℂ)
    (hm : M ≠ 0) :
    (amplified Y M).size L ≤ a ↔
      rectangularTraceNorm (tensorMapIdLM L M) ≤ a * rectangularTraceNorm M :=
  div_le_iff₀ ((rectangularTraceNorm_nonneg M).lt_of_ne'
    (mt (rectangularTraceNorm_eq_zero_iff M).mp hm))

omit [Fintype Z] [DecidableEq Z] in
theorem complete_bound {L : Process X Y} {a : ℝ}
    (h : ∀ (T : Type) [Fintype T] [DecidableEq T] (M : Matrix (X × T) (X × T) ℂ), M ≠ 0 →
      (amplified Y M).size L ≤ a) : Diamond L a := by
  intro T _ _ M
  by_cases hm : M = 0
  · rw [hm, map_zero, rectangularTraceNorm_zero, rectangularTraceNorm_zero, mul_zero]
  exact (amplified_iff M hm).mp (h T M hm)

end

/-!
## A stochastic mixture with an exact channel off one exceptional event
-/

section

variable {X Y Z : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

theorem sum_diamond {p : I → Process X Y} {a : I → ℝ} (s : Finset I)
    (h : ∀ i ∈ s, Diamond (p i) (a i)) : Diamond (∑ i ∈ s, p i) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty, sum_empty]
    simpa only [sub_self] using (Diamond.refl (0 : Process X Y))
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

def combine [Fintype I] (p : I → ℝ) (L : I → Process X Y) :=
  ∑ i, (p i : ℂ) • L i

theorem except_diamond [Fintype I] {p : I → ℝ} (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    {L : I → Process X Y} (hl : ∀ i, Diamond (L i) 1)
    {K : Process X Y} (hk : Diamond K 1) (bad : I → Prop) [DecidablePred bad]
    (he : ∀ i, ¬bad i → L i = K) :
    Diamond (combine p L - K) (2 * ∑ i with bad i, p i) := by
  have hf : combine p L - K = ∑ i with bad i, (p i : ℂ) • (L i - K) := by
    rw [sum_filter]
    have hv (i : I) : (if bad i then (p i : ℂ) • (L i - K) else 0) =
        (p i : ℂ) • (L i - K) := by
      split
      · rfl
      next h => rw [he i h, sub_self, smul_zero]
    simp only [hv]
    simp only [smul_sub, sum_sub_distrib, ← sum_smul, ← Complex.ofReal_sum,
      hs, Complex.ofReal_one, one_smul, combine]
  rw [hf, mul_sum]
  refine sum_diamond _ fun i _ => ?_
  simpa only [Complex.norm_real, Real.norm_of_nonneg (hp i), one_add_one_eq_two,
    mul_comm] using ((hl i).sub hk).scale (p i : ℂ)

end

/-!
## Complete maps on open circuits with two specified comparison channels
-/

section

variable {E : Device Q A C} {D : Device Q F B} {u : Net K J A B}
    {x : Rows G I C F} {η μ ε : ℝ}

def through (E : Device Q A C) (D : Device Q F B) (M : Device Q C F) :=
  D.map.comp (M.map.comp E.map)

theorem through_bound (he : E.IsTP) (hd : D.IsTP)
    {M : Device Q C F} (hm : M.IsTP) : Diamond (through E D M) 1 := by
  have hh := (Diamond.tp hm).comp (Diamond.tp he) zero_le_one
  simpa only [one_mul, through] using (Diamond.tp hd).comp hh zero_le_one

theorem through_exact {M : Device Q C F}
    (h : ∀ L, E.adjoint.map (M.adjoint.map (D.adjoint.map L)) = u.ideal.adjoint.map L) :
    through E D M = u.ideal.map := by
  have he : (D.comp (M.comp E)).adjoint.map = u.ideal.adjoint.map := by
    refine LinearMap.ext fun L => ?_
    rw [pull_comp, pull_comp, h L]
  exact LinearMap.ext fun L => by
    rw [← map_of_pull he]
    simp only [through, LinearMap.comp_apply, KrausFamily.map_comp]

variable [DecidableEq I]

def averageMap {Ω : Type} [Fintype Ω] (E : Device Q A C) (D : Device Q F B)
    (x : Rows G I C F) (p : FaultRecordLaw x.net.Live Ω) (d : ∀ s, Ω → x.Fault s) :=
  combine (fun y : Finset x.net.Live × Ω => p.joint y.1 y.2)
    fun y => through E D (x.operate (x.flags y.1) (d y.1 y.2))

structure Channel (E : Device Q A C) (D : Device Q F B) (x : Rows G I C F)
    (u : Net K J A B) (μ ε : ℝ) : Prop where
  timed : x.net.Timed
  once : x.net.events.Nodup
  joint : ∀ (Ω : Type) [Fintype Ω] (p : FaultRecordLaw x.net.Live Ω),
    (∀ i, p.rates i ≤ μ) → ∀ d,
    Diamond (averageMap E D x p d - u.ideal.map) ε
  coherent : ∀ d : Hardware G I, d.Close μ →
    Diamond (through E D (x.net.run (fun _ => true) d) - u.ideal.map) ε

theorem Channel.move (h : Channel E D x u μ η) {v : Net H L A B} {δ : ℝ}
    (he : Diamond (u.ideal.map - v.ideal.map) δ) (hp : η + δ ≤ ε) :
    Channel E D x v μ ε := by
  refine ⟨h.timed, h.once, ?_, ?_⟩
  · intro Ω _ p hq d
    exact ((h.joint Ω p hq d).triangle he).mono hp
  intro d hd
  exact ((h.coherent d hd).triangle he).mono hp

end

/-!
## The inclusive diamond estimate for a charged chain
-/

section

variable {X Y Z : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] {H : Finset J}

def Complete (T : (I → Mode) → Process X Y) (η : ℝ) :=
  ∀ F, Diamond (inclusive (paths T (active I)) F) (η ^ F.card)

theorem Chain.maps (c : Chain m w r H) (wire : J × Address m r → Option I)
    (hw : ReuseLE wire 1) {T : (I → Mode) → Process X Y} (ht : Complete T (strength m w)) :
    Diamond (∑ F with (c.coarse wire F).Nonempty, paths T (active I) F)
      (amount m w r (Fintype.card J)) := by
  refine complete_bound fun Z _ _ M hm => c.estimate wire hw ?_
  intro F
  rw [mul_one]
  exact (amplified_iff M hm).mpr (ht F Z M)

omit [Fintype J] [DecidableEq J] in
theorem Complete.constant {K : Process X Y} (hk : Diamond K 1)
    (I : Type) [Fintype I] [DecidableEq I] {η : ℝ} (hη : 0 ≤ η) :
    Complete (fun _ : I → Mode => K) η := by
  intro F
  rcases F.eq_empty_or_nonempty with rfl | hf
  · rw [total, card_empty, pow_zero]
    exact hk
  have hh : inclusive (paths (fun _ => K) (active I)) F = 0 := by
    exact sum_eq_zero fun T h => coefficients_zero (hf.mono (mem_filter.mp h).2)
      (fun _ _ => rfl)
  rw [hh]
  simpa only [sub_self] using (Diamond.refl K).mono (pow_nonneg hη F.card)

theorem Chain.comparison (c : Chain m w r H) (wire : J × Address m r → Option I)
    (hw : ReuseLE wire 1) (T : (I → Mode) → Process X Y)
    (ht : Complete T (strength m w)) {K : Process X Y} (hk : Diamond K 1)
    (he : ∀ F, c.coarse wire F = ∅ →
      ∀ E ⊆ F, T (mask (active I) E) = K) :
    Diamond (T (active I) - K) (2 * amount m w r (Fintype.card J)) := by
  rw [cancellation T (fun _ => K) (fun F => (c.coarse wire F).Nonempty)
    (fun F hF => he F (not_nonempty_iff_eq_empty.mp hF)), two_mul]
  exact (c.maps wire hw ht).sub (c.maps wire hw
    (Complete.constant hk I (strength_pos m w).le))

end

/-!
## Inclusive sums for processes with clean input and output channels
-/

section

open Function

variable [DecidableEq J] [Fintype J]

def guarded (u : Net G J A B) (d : Hardware G J) (E : Device Q C A) (D : Device Q B F)
    (x : J → Mode) : Process (Wire C Q) (Wire F Q) :=
  D.map.comp (((u.run (enabled x) d).map).comp E.map)

theorem included_maps (u : Net G J A B) (hu : u.events.Nodup)
    (d : Hardware G J) (E : Device Q C A) (D : Device Q B F)
    (x : J → Mode) (s : Finset J) (ho : ∀ i ∈ s, i ∈ u.events) (hx : ∀ i ∈ s, x i = .actual) :
    inclusive (paths (guarded u d E D) x) s =
      D.map.comp ((u.evaluate (changes d x s)).comp E.map) := by
  induction s using Finset.induction_on generalizing x with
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
      LinearMap.sub_comp, LinearMap.comp_sub]

theorem unused_maps (u : Net G J A B) (d : Hardware G J) (E : Device Q C A) (D : Device Q B F)
    (x : J → Mode) (s : Finset J) {i : J} (hi : i ∈ s)
    (hv : i ∉ u.events) : inclusive (paths (guarded u d E D) x) s = 0 := by
  let T := guarded u d E D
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
    simp only [T, guarded, ← Net.evaluate_run, hh]
  rw [← insert_eq_of_mem hi, toggle, he, sub_self]

end

/-!
## An exact decoded channel on every passing record
-/

section

variable {c : Code Q S} {v : Script H S S} {P : Book G S m}
    {u : Net G J A B} [DecidableEq J] [Fintype J] {η : ℝ}

theorem guarded_complete (hu : u.events.Nodup)
    {d : Hardware G J} (hd : d.Close η) (hη : 0 ≤ η) {E : Device Q C A} (he : E.IsTP)
    {D : Device Q B F} (hD : D.IsTP) : Complete (guarded u d E D) η := by
  intro s
  by_cases ho : ∀ i ∈ s, i ∈ u.events
  · rw [included_maps u hu d E D (active J) s ho (fun _ _ => rfl)]
    have hh := (Net.paid_bound hd hη (active J) s u hu ho).comp (Diamond.tp he) (pow_nonneg hη _)
    simpa only [one_mul, mul_one] using (Diamond.tp hD).comp hh zero_le_one
  push Not at ho
  obtain ⟨i, hi, hv⟩ := ho
  rw [unused_maps u d E D _ _ hi hv]
  simpa only [sub_self] using (Diamond.refl (D.map.comp (u.ideal.map.comp E.map))).mono
    (pow_nonneg hη s.card)

variable {t : Chain m w r (univ : Finset J)} {F : Finset (J × Address m r)}

theorem Logical.exact_map (h : Logical c v P u t) (ht : t.project F = ∅)
    {K : Device Q (region S r A) (region S r B)} (hk : K.IsTP)
    (ha : Admitted (P.compile r u) (flatten m r (marks F)) K) :
    (repeatedRead c v r B).map.comp (K.map.comp (repeatedEncode c r A).map) =
      u.ideal.map := by
  have he : ((repeatedRead c v r B).comp
      (K.comp (repeatedEncode c r A))).adjoint.map = u.ideal.adjoint.map := by
    refine LinearMap.ext fun M => ?_
    rw [pull_comp, pull_comp, h F ht K hk ha]
  exact LinearMap.ext fun M => by
    rw [← map_of_pull he]
    simp only [LinearMap.comp_apply, KrausFamily.map_comp]

end

/-!
## Exact agreement for each amplified subdraw including inactive slots
-/

section

variable [DecidableEq J] [Fintype J] {E : Device Q A C} {D : Device Q F B}
    {u : Net G J A B} {b : Net G (sites m r J) C F} {η : ℝ}
    {t : Chain m w r (univ : Finset J)}

def Agrees (E : Device Q A C) (D : Device Q F B)
    (u : Net G J A B) (b : Net G (sites m r J) C F)
    (t : Chain m w r (univ : Finset J)) :=
  ∀ s, t.project s = ∅ → ∀ M : Device Q C F, M.IsTP →
    Admitted b (flatten m r (marks s)) M → through E D M = u.ideal.map

theorem Agrees.local_bound (h : Agrees E D u b t) (he : E.IsTP) (hd : D.IsTP)
    (ht : b.Timed) (ho : b.events.Nodup) {d : Hardware G (sites m r J)}
    (hq : d.Close (strength m w)) :
    Diamond (through E D ((b.timeline ht).net.run (fun _ => true) d) - u.ideal.map)
      (2 * amount m w r (Fintype.card J)) := by
  classical
  let _ := Fintype.ofEquiv (J × Address m r) (address m r J).symm
  let T := guarded b d E D
  have hc : Complete T (strength m w) := guarded_complete ho hq (strength_pos _ _).le he hd
  have hp : ∀ s, t.coarse (slotsWire m r J) s = ∅ →
      ∀ a ⊆ s, T (mask (active _) a) = u.ideal.map := by
    intro s hs a ha
    unfold T
    rw [guarded, enlarge (inside_slots ha)]
    exact h (pull (slotsWire m r J) s) hs _ (b.run_tp _ _) (.inr ⟨_, rfl⟩)
  have ht' := t.comparison _ (slots_once m r J) T hc (Diamond.tp u.ideal_tp) hp
  have ha : enabled (active (sites m r J)) = fun _ => true := by
    funext i
    simp [enabled, active]
  unfold T guarded at ht'
  rw [ha] at ht'
  rw [through, (b.timeline_spec ht).run d]
  exact ht'

end

/-!
## Joint and signed bounds on the same recorded schedule
-/

section

variable [DecidableEq J] [Fintype J] {E : Device Q A C} {D : Device Q F B}
    {u : Net G J A B} {b : Net G (sites m r J) C F} {η : ℝ}
    {t : Chain m w r (univ : Finset J)}
    [DecidableEq (sites m r J)]

theorem Agrees.joint_bound (h : Agrees E D u b t) (he : E.IsTP) (hd : D.IsTP)
    (ht : b.Timed) {Ω : Type} [Fintype Ω] :
    let z := b.timeline ht
    ∀ p : FaultRecordLaw z.net.Live Ω, (∀ i, p.rates i ≤ strength m w) →
      ∀ d, Diamond (averageMap E D z p d - u.ideal.map)
        (2 * amount m w r (Fintype.card J)) := by
  intro z p hq d
  let L := fun y : Finset z.net.Live × Ω =>
    through E D (z.operate (z.flags y.1) (d y.1 y.2))
  have hl (y) : Diamond (L y) 1 := through_bound he hd (z.operate_tp _ _)
  have hv (y : Finset z.net.Live × Ω)
      (hy : ¬(t.coarse (rowLocation z) y.1).Nonempty) : L y = u.ideal.map := by
    suffices ∀ T : z.Noise (z.flags y.1),
        through E D (z.operate (z.flags y.1) T) = u.ideal.map from this (d y.1 y.2)
    rw [row_marked z y.1]
    intro T
    exact h (pull (rowLocation z) y.1) (not_nonempty_iff_eq_empty.mp hy) _
      (z.operate_tp _ T) (.inl (b.adversarial_mem ht _ T))
  have hh := except_diamond (p := fun y : Finset z.net.Live × Ω => p.joint y.1 y.2)
    (fun _ => p.joint_nonneg _ _) (by rw [Fintype.sum_prod_type]; exact p.stochastic.sum_eq_one)
    hl (Diamond.tp u.ideal_tp) (fun y => (t.coarse (rowLocation z) y.1).Nonempty) hv
  exact hh.mono (mul_le_mul_of_nonneg_left
    (t.failure _ (rowLocation_once z) p hq) (by norm_num))

theorem Agrees.channel (h : Agrees E D u b t) (he : E.IsTP) (hd : D.IsTP)
    (ht : b.Timed) (ho : b.events.Nodup) :
    Channel E D (b.timeline ht) u (strength m w) (2 * amount m w r (Fintype.card J)) := by
  have hs := b.timeline_spec ht
  exact ⟨hs.timed ht, hs.events.nodup_iff.mp ho, fun _ _ => h.joint_bound he hd ht,
    fun _ => h.local_bound he hd ht ho⟩

end

/-!
## The unmeasured rows are a prefix of the measured schedule
-/

section

variable {c : Code Q S} {v : Script H S S} {P : Book G S m}
    {u : Net G J A B} [DecidableEq J] [Fintype J] {η : ℝ}

def Initial (x y : Rows G J A B) : Prop :=
  x = y ∨ ∃ z : Rows G J B B, x.append z = y

omit [DecidableEq J] [Fintype J] in
theorem Initial.bound {x y : Rows G J A B} (h : Initial x y) :
    x.net.events.length ≤ y.net.events.length ∧ x.net.ticks ≤ y.net.ticks ∧
      x.net.space ≤ y.net.space := by
  rcases h with rfl | ⟨z, rfl⟩
  · exact ⟨le_rfl, le_rfl, le_rfl⟩
  have hh := x.append_spec z
  have hs : (x.append z).net.space = max x.net.space z.net.space := by
    clear hh
    induction x with
    | last => rfl
    | cons t _ a ih => simp only [Rows.append, Rows.net, Net.space, ih, max_assoc]
  rw [← hh.events.length_eq, ← hh.ticks, hs, Net.events, Net.ticks, List.length_append]
  exact ⟨Nat.le_add_right _ _, Nat.le_add_right _ _, le_max_left _ _⟩

omit [DecidableEq J] [Fintype J] in
theorem first_periods (T : Terminal G J B) (u : Net G J A B) (ht : (T.finish u).Timed) :
    ∃ h : u.Timed, Initial (u.timeline h) (T.timeline u ht) := by
  rcases T with ⟨_ | t, e⟩
  · exact ⟨ht, .inl rfl⟩
  exact ⟨ht.1, .inr ⟨t.timeline ht.2, rfl⟩⟩

end

/-!
## A physical prefix implements the logical channel up to diamond error
-/

section

variable {c : Code Q S} {v : Script H S S} {P : Book G S m}
    {u : Net G J A B} {η ε : ℝ}

abbrev EncodedMap [DecidableEq I] (x : Rows G I (region S r A) (region S r B))
    (c : Code Q S) (v : Script H S S) (u : Net K J A B) (μ ε : ℝ) :=
  Channel (repeatedEncode c r A) (repeatedRead c v r B) x u μ ε

variable [DecidableEq J] [Fintype J] [Nonempty Q]
    {t : Chain m w r (univ : Finset J)} [DecidableEq (sites m r J)]

theorem Logical.prefix (h : Logical c v P u t) (hr : RecoveryRange c v)
    (T : Terminal G (sites m r J) (region S r B))
    (ht : (T.finish (P.compile r u)).Timed)
    (ho : (T.finish (P.compile r u)).events.Nodup)
    (he : 2 * amount m w r (Fintype.card J) ≤ ε) :
    ∃ x, Initial x (T.timeline (P.compile r u) ht) ∧ EncodedMap x c v u (strength m w) ε := by
  let b := P.compile r u
  obtain ⟨hb, hp⟩ := first_periods T b ht
  have hn := ho.sublist (part T b)
  have ha : Agrees (repeatedEncode c r A) (repeatedRead c v r B) u b t :=
    fun _ hf _ hk hh => h.exact_map hf hk hh
  have hh := ha.channel (repeatedEncode_tp _ _ _) (hr.repeatedRead_tp _ _) hb hn
  exact ⟨b.timeline hb, hp, hh.move (Diamond.refl _) (by rwa [add_zero])⟩

end

/-!
## Split the very timeline used by the measured computation
-/

section

open Target Release

variable {W : SetUp Q} {Y : NativeCompiler W S 1}
    {h : Definition20 (alphabet W) W S q ℓ} {ε : ℝ} [Nonempty S] [Nonempty B]

def Implements (z : LoadedRun W S A B) (c : Code Q S) (v : Script H S S)
    (u : Net G J A B) (μ ε : ℝ) :=
  ∃ x, Initial x z.rows ∧ EncodedMap x c v u μ (ε / 2)

theorem Certified.implies (hy : Certified Y h w)
    [Fintype I] (u : Net (alphabet W).clocked I A B) (hn : u.Numbered)
    (ht : u.Timed) (hε : 0 < ε) :
    Implements (stage Y u hn ht ε) h.code h.recovery u (strength Y.slots w) ε := by
  classical
  let _ := h.universal.alphabet_size
  let r := PhysicalClock.depth 1 (volume u) (precision ε)
  let ho := expense Y u hn ht ε
  obtain ⟨t, _, _, hh, _⟩ := hy I A B u hn ht r
  have hc : 2 * amount Y.slots w r (Fintype.card (I ⊕ B)) ≤ ε / 2 := by
    rw [← volume_eq u hn]
    exact amount_at_depth Y.slots w (volume u) hε
  let T := tail Y.book Y.reader r u
  obtain ⟨x, hx, hp⟩ := hh.prefix h.range T ho.timed ho.once hc
  refine ⟨x, hx, hp.timed, hp.once, ?_, ?_⟩
  · intro Ω _ p hm d
    have hh := hp.joint Ω p hm d
    rwa [front, Net.ideal_index] at hh
  intro d hd
  have hh := hp.coherent d hd
  rwa [front, Net.ideal_index] at hh

theorem Certified.channel (hy : Certified Y h w)
    (u : Net (alphabet W).clocked J A B) (ht : u.Timed) (hε : 0 < ε) :
    Implements (output Y u ht ε) h.code h.recovery u (strength Y.slots w) ε := by
  obtain ⟨x, hx, hp⟩ := hy.implies (Entrance.canonical u) (Entrance.canonical_numbered u)
    ((Entrance.canonical_timed u).mpr ht) hε
  refine ⟨x, hx, hp.timed, hp.once, ?_, ?_⟩
  · intro Ω _ p hm d
    have hh := hp.joint Ω p hm d
    rwa [Entrance.canonical_ideal] at hh
  intro d hd
  have hh := hp.coherent d hd
  rwa [Entrance.canonical_ideal] at hh

end

/-!
## Physical resource charges for the prefix of a measured run
-/

section

open Target Entrance

variable {W : SetUp Q} {Y : NativeCompiler W S 1}
    {h : Definition20 (alphabet W) W S q ℓ} {ε : ℝ} [Nonempty S] [Nonempty B]

omit [Nonempty B] in
theorem Initial.cost {x y : Rows H I C F} (h : Initial x y)
    {u : Net G J A B} {D : Budget} (hc : D.Holds u y.net u.space ε) :
    D.Holds u x.net u.space ε := by
  obtain ⟨hl, ht, hs⟩ := h.bound
  exact ⟨(Nat.cast_le.mpr hs).trans hc.space, (Nat.cast_le.mpr ht).trans hc.time,
    (Nat.cast_le.mpr hl).trans hc.size⟩

theorem Certified.both (hy : Certified Y h w)
    (u : Net (alphabet W).clocked J A B) (ht : u.Timed) (hε : 0 < ε) :
    let z := output Y u ht ε
    let μ := strength Y.slots w
    z.level = PhysicalClock.depth 1 (Release.volume u) (precision ε) ∧
      z.Costed u Y.budget (boundary W S) ε ∧ Encoded z h.code u μ ε ∧
      ∃ x, Initial x z.rows ∧ Y.budget.Holds u x.net u.space ε ∧
        EncodedMap x h.code h.recovery u μ (ε / 2) := by
  obtain ⟨he, hc, hm⟩ := hy.schedule u ht hε
  obtain ⟨x, hx, hp⟩ := hy.channel u ht hε
  exact ⟨he, hc, hm, x, hx, hx.cost hc.cost, hp⟩

end

end Seam

/-!
## A native diamond threshold and actual measurements of the same physical prefix
-/

section

open Target Entrance

variable {W : SetUp Q}

/-- Before physical readout, the timed prefix approximates the whole channel
in diamond norm at ideal encoding and comparison boundaries. The full
timeline also satisfies the two measured bounds with the actual decoder. -/
theorem Definition20.theorem12_13_channel
    (h : Definition20 (alphabet W) W S q ℓ) (hf : W.letters.Finite)
    (hq : 2 * ℓ ≤ q) :
    ∃ (μ : ℝ) (C : Budget) (E : Polylog), 0 < μ ∧ μ ≤ 1 ∧
    ∀ (J : Type) (A B : Ports) [Nonempty B]
      (u : Net (alphabet W).clocked J A B), u.Timed → ∀ ε : ℝ, 0 < ε →
    ∃ z : LoadedRun W S A B,
      z.level = PhysicalClock.depth 1 (Release.volume u) (precision ε) ∧
      z.Costed u C E ε ∧ Seam.Encoded z h.code u μ ε ∧
      ∃ x, Seam.Initial x z.rows ∧ C.Holds u x.net u.space ε ∧
        Seam.EncodedMap x h.code h.recovery u μ (ε / 2) := by
  let _ := h.sites
  obtain ⟨Y, w, hy⟩ := Seam.certified h hf hq
  refine ⟨Seam.strength Y.slots w, Y.budget, Seam.boundary W S, Seam.strength_pos _ _,
    Seam.strength_le _ _, ?_⟩
  intro J A B _ u ht ε hε
  exact ⟨_, hy.both u ht hε⟩

end

namespace Seam

open PhysicalClock SupportedChannel SignedClock RecordChronology
open Entrance Target

/-!
## Universal input translation and the physical register charges
-/

section

variable {W : SetUp Q} {ε μ : ℝ} {Y : NativeCompiler W S 1}
    {u : Net K J A B} {y : Net (alphabet W).clocked I A B}

def compiledBudget (Y : NativeCompiler W S 1) (w d : ℕ) :=
  charges (registerPrice W w) d (max Y.width Y.reader.body.space)
    (Y.period + Y.reader.body.ticks) Y.slots 1 1 1

theorem volume_covered (h : PriceBound u y w d ε) :
    Release.volume y ≤ u.events.length * scale (registerPrice W w) d u.events.length (min ε 1) :=
  le_trans (by unfold Release.volume volume; omega) h.volume_bound

theorem compiled_charge (h : PriceBound u y w d ε)
    (hε : 0 < ε) (hb : 1 ≤ b)
    {a n : ℕ} (ha : a ≤ n * scale (registerPrice W w) d u.events.length (min ε 1)) :
    allowance 1 (Release.volume y) (precision ε) a b ≤
      n * (charge (registerPrice W w) d b 1).cost u.events.length ε := by
  have hs := overhead_bound (volume_covered h) ha (lt_min hε zero_lt_one) hb
  have ht := absorb u.events_pos hε (registerPrice W w) d b 1 n
  rw [Nat.cast_one, mul_one] at ht
  exact hs.trans ht

theorem compiled_cost [Fintype I] [Nonempty B] [Nonempty S] (Y : NativeCompiler W S 1)
    (hn : y.Numbered) (ht : y.Timed) (hε : 0 < ε) (h : PriceBound u y w d ε) :
    (stage Y y hn ht ε).Costed u (compiledBudget Y w d) (InputCompiler.copies W S w d) ε := by
  let ho := expense Y y hn ht ε
  have he := Release.fullTimeline_spec Y.book Y.reader _ y ho.timed
  have hl := register_mono W w d u.events.length (min ε 1)
  have hc := costed Y y hn ht hε
  refine ⟨hc.once, hc.timed, ?_, ?_⟩
  · have hs := (Nat.cast_le.mpr he.space).trans (ho.space.trans
      (compiled_charge h hε (Y.goodWidth.trans (le_max_left _ _))
        (h.space.trans (Nat.mul_le_mul_left _ hl))))
    have ht' := ho.time.trans (compiled_charge h hε (Y.goodPeriod.trans (Nat.le_add_right _ _))
      (h.time.trans (Nat.mul_le_mul_left _ hl)))
    have hn' := ho.size.trans (compiled_charge h hε Y.goodSlots (volume_covered h))
    rw [he.ticks] at ht'
    rw [he.events.length_eq] at hn'
    exact ⟨hs, ht', hn'⟩
  intro X
  rw [region_count]
  exact (resource_at_depth _ Nat.one_pos _ _ _ Fintype.card_pos).trans
    (compiled_charge h hε Fintype.card_pos (flat_bound _ _ _ _ _))

end

/-!
## Translation in diamond norm with an arbitrary quantum input
-/

section

variable {W : SetUp Q} {ε μ : ℝ} {Y : NativeCompiler W S 1}
    {u : Net K J A B} {y : Net (alphabet W).clocked I A B}
    {c : Code Q S} {v : Script H S S}

theorem source_mass (h : Diamond (y.ideal.map - u.ideal.map) ε)
    {ρ : Act Q A A} (hp : ρ.PosSemidef) (ht : ρ.trace.re = 1)
    [Fintype O] [DecidableEq O] (f : Wire B Q → O) :
    statDist (born f (y.ideal.map ρ)) (born f (u.ideal.map ρ)) ≤ ε / 2 := by
  change (1 / 2 : ℝ) * (SignedClock.variation O).size
    (born f (y.ideal.map ρ) - born f (u.ideal.map ρ)) ≤ _
  rw [← read_sub, show ε / 2 = 1 / 2 * ε by ring]
  have he := h.plain ρ
  rw [rectangularTraceNorm_eq_re_trace_of_posSemidef hp, ht, mul_one, LinearMap.sub_apply] at he
  exact mul_le_mul_of_nonneg_left ((read_variation _ _).trans he) (by norm_num)

theorem Encoded.translate [Fintype I] {z : LoadedRun W S A B}
    (h : Encoded z c y μ (ε / 2)) (he : Translation u y w d (min (ε / 2) 1)) :
    Encoded z c u μ ε := by
  intro ρ hp ht O _ _ f
  obtain ⟨hl, hr⟩ := h ρ hp ht O f
  have hx := source_mass he.close hp ht f
  have hb : ε / 2 / 2 + min (ε / 2) 1 / 2 ≤ ε / 2 := by
    linarith [min_le_left (ε / 2) (1 : ℝ)]
  constructor
  · intro Ω _ law hq e
    obtain ⟨hd, hs⟩ := hl Ω law hq e
    exact ⟨hd, (statDist_triangle _ _ _).trans ((add_le_add hs hx).trans hb)⟩
  intro d hd
  obtain ⟨hh, hs⟩ := hr d hd
  exact ⟨hh, (statDist_triangle _ _ _).trans ((add_le_add hs hx).trans hb)⟩

theorem EncodedMap.translate [Fintype I] [DecidableEq L]
    {x : Rows G L (region S r A) (region S r B)}
    (h : EncodedMap x c v y μ (ε / 2 / 2)) (he : Translation u y w d (min (ε / 2) 1))
    (hε : 0 < ε) : EncodedMap x c v u μ ε := by
  have hb : ε / 2 / 2 + min (ε / 2) 1 ≤ ε := by
    linarith [min_le_left (ε / 2) (1 : ℝ)]
  exact h.move he.close hb

end

end Seam

section

open PhysicalClock Entrance Target

variable {W : SetUp Q}

/-!
## Universal compilation in diamond distance and implementation of the physical vote
-/

/-- The gate compiler acts on arbitrary bounded source channels.
The initial rows of the physical computation approximate the logical
channel at ideal coding boundaries, including every reference system.
The same timeline ends with a protected measurement of the output. -/
theorem Definition20.theorem14_channel
    (h : Definition20 (alphabet W) W S q ℓ) (hf : W.letters.Finite)
    (hq : 2 * ℓ ≤ q) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ b : ℕ, ∃ (C : Budget) (E : Polylog),
    ∀ (K : Alphabet Q), K.Bounded b →
    ∀ (J : Type) (A B : Ports) [Nonempty B]
      (u : Net K J A B), u.Timed → ∀ ε : ℝ, 0 < ε →
    ∃ z : LoadedRun W S A B,
      z.Costed u C E ε ∧ Seam.Encoded z h.code u μ ε ∧
      ∃ x, Seam.Initial x z.rows ∧ C.Holds u x.net u.space ε ∧
        Seam.EncodedMap x h.code h.recovery u μ ε := by
  let _ := h.sites
  obtain ⟨Y, j, hy⟩ := Seam.certified h hf hq
  refine ⟨Seam.strength Y.slots j, Seam.strength_pos _ _, ?_⟩
  intro b
  obtain ⟨w, d, _, all⟩ := (clocked_complete h.universal).libraries b
  let C := (Seam.compiledBudget Y w d).increase
  let E := (InputCompiler.copies W S w d).increase
  refine ⟨C, E, ?_⟩
  intro K hK J A B _ u ht ε hε
  obtain ⟨I, y, he⟩ := translate (all K hK) u ht (by positivity : 0 < min (ε / 2) 1)
  have he' : 0 < ε / 2 := by positivity
  let z := Seam.stage Y y he.numbered he.timed (ε / 2)
  have hc : z.Costed u C E ε :=
    (Seam.compiled_cost Y he.numbered he.timed he' (price_translation he)).half hε
  have hm := hy.encoded y he.numbered he.timed he'
  obtain ⟨x, hx, hp⟩ := hy.implies y he.numbered he.timed he'
  exact ⟨z, hc, hm.translate he, x, hx, hx.cost hc.cost, hp.translate he hε⟩

/-!
## Universal measured outputs when the circuit prepares its own input
-/

/-- No external encoding and no input control equation. -/
theorem Definition20.theorem14_closed
    (h : Definition20 (alphabet W) W S q ℓ) (hf : W.letters.Finite)
    (hq : 2 * ℓ ≤ q) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ b : ℕ, ∃ (C : Budget) (E : Polylog),
    ∀ (K : Alphabet Q), K.Bounded b →
    ∀ (J : Type) (B : Ports) [Nonempty B]
      (u : Net K J start B), u.Timed → ∀ ε : ℝ, 0 < ε →
    ∃ z : Execution W S B,
      z.rows.net.events.Nodup ∧ z.rows.net.Timed ∧ C.Holds u z.rows.net u.space ε ∧
      (Fintype.card (region S z.level B) : ℝ) ≤ Fintype.card B * E.cost u.events.length ε ∧
      ∀ (O : Type) [Fintype O] [DecidableEq O] (f : Wire B Q → O),
        (∀ (Ω : Type) [Fintype Ω] (law : FaultRecordLaw z.rows.net.Live Ω),
          (∀ i, law.rates i ≤ μ) → ∀ d : ∀ F, Ω → z.rows.Fault F,
          let out := z.rows.law z.blank (f ∘ z.vote) law d
          IsProbDist out ∧ variation out (u.expected f) ≤ ε) ∧
        (∀ η : ℝ, 0 ≤ η → η ≤ μ →
          ∀ d : PostGate (alphabet W).clocked z.names, d.Within η →
          let out := z.rows.net.noisy d.after (density z.blank) (f ∘ z.vote)
          IsProbDist out ∧ variation out (u.expected f) ≤ ε) := by
  obtain ⟨μ, hp, all⟩ := h.theorem14_channel hf hq
  refine ⟨μ, hp, fun b => ?_⟩
  obtain ⟨C, E, ha⟩ := all b
  refine ⟨C, E, ?_⟩
  intro K hK J B _ u ht ε hε
  obtain ⟨z, hc, ho, _⟩ := ha K hK J start B u ht ε hε
  refine ⟨Seam.close z, hc.once, hc.timed, hc.cost, hc.registers B, ?_⟩
  intro O _ _ f
  have he := ho 1 Matrix.PosSemidef.one (by rw [closed_identity, Complex.one_re]) O f
  let x : Wire (region S z.level start) Q := fun _ => W.blank
  dsimp only at he
  rw [repeated_closed, ← empty_density x] at he
  constructor
  · intro Ω _ p hq d
    obtain ⟨hd, hd'⟩ := he.1 Ω p hq d
    exact ⟨hd, variation_le hd'⟩
  intro η h₀ h₁ d hd
  obtain ⟨hp', hl⟩ := he.2 d.after ((hd.close h₀).mono h₁)
  exact ⟨hp', variation_le hl⟩

end

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
