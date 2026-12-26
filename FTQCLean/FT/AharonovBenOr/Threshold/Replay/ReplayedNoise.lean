/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Threshold.Replay.Exchange
import Mathlib.Analysis.InnerProductSpace.Positive
import QICLean.Analysis.Order.DensityMatrix

/-!
# Joint faults as averages over independent replays

A decomposition of the clean transitions, the law of the auxiliary coins, and the stochastic
accuracy on a compiled schedule.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.Network

noncomputable section

variable {Q A B C D E F S : Ports} {G H K : Alphabet Q} {J O : Type}
    {s t w d m k r b : ℕ} {μ η ε δ q : ℝ}

/-!
## Varying the clean transitions of a noisy history

A track follows a run on the computation and its environment `Z`. It evaluates to the actual channel
at the installed choice of the clean transitions. Each changed occurrence acts linearly, preserves
trace and stays in the stated replacement space. A replay is a track closed at both ends. On two
consecutive circuits it keeps the cut.
-/

namespace Net

open Environment

variable {u v : Net G J A B} {w : Net G J B C} {Z : Ports} {d : Hardware G J} {h : J → Bool}
    {M : Device Q (side A Z) (side B Z)} {N : Device Q (side B Z) (side C Z)}

structure Track (u : Net G J A B) (d : Hardware G J) (h : J → Bool) (Z : Ports)
    (M : Device Q (side A Z) (side B Z)) where
  run : Hardware G J → Device Q (side A Z) (side B Z)
  original : (run d).map = M.map
  linear : SiteLinear u.events (fun e => (run e).map)
  tp : ∀ e, (run e).IsTP
  mem : ∀ e, (run e).adjoint.map ∈ ambient Z (u.full e h)

structure Replay (u : Net G J A B) (d : Hardware G J) (h : J → Bool) (M : Device Q A B) where
  run : Hardware G J → Device Q A B
  original : (run d).map = M.map
  linear : SiteLinear u.events (fun e => (run e).map)
  accounts : ∀ e, u.Accounts e h (run e)

def Track.back (r : v.Track d h Z M) (hr : Reorders u v) : u.Track d h Z M where
  run := r.run
  original := r.original
  linear := by
    have p {i} : i ∈ u.events ↔ i ∈ v.events := hr.events.mem_iff
    constructor
    · intro i j hh
      exact r.linear.congr fun k hk => hh k (p.mpr hk)
    intro i hi
    exact r.linear.blend (p.mp hi)
  tp := r.tp
  mem e := ambient_mono (hr.full e h) (r.mem e)

def Track.chain (r : u.Track d h Z M) (s : w.Track d h Z N) (hn : (u.thenDo w).events.Nodup)
    {P : Device Q (side A Z) (side C Z)} (he : P.map = N.map.comp M.map) :
    (u.thenDo w).Track d h Z P where
  run e := (s.run e).comp (r.run e)
  original := by
    rw [he, ← s.original, ← r.original]
    exact LinearMap.ext (KrausFamily.map_comp _ _)
  linear := by
    have eq (e) : ((s.run e).comp (r.run e)).map =
        (s.run e).map.comp (r.run e).map := LinearMap.ext (KrausFamily.map_comp _ _)
    simp only [eq]
    exact r.linear.pair s.linear (List.nodup_append.mp hn).2.2 cascade.flip
  tp e := (s.tp e).comp (r.tp e)
  mem e := by
    have eq : ((s.run e).comp (r.run e)).adjoint.map =
        (r.run e).adjoint.map.comp (s.run e).adjoint.map := LinearMap.ext (pull_comp _ _)
    rw [eq]
    exact ambient_comp (r.mem e) (s.mem e)

section

variable (u) (h) (q : Q)

/-- The run `M` of one layer, with the wires away from its noise taken from a clean copy at the
transitions `e`. The environment stays with the noisy copy. -/
def swapped (M : Device Q (side A Z) (side B Z)) (e : Hardware G J) :
    Device Q (side A Z) (side B Z) :=
  Switch.swapIn (Switch.stripe (u.incoming h) (fun _ : Z => true))
    (Switch.stripe (u.struck h) (fun _ : Z => true)) (fun _ => q) M
    (tensorDevice (u.powered e) (still Q Z))

/-- The exchange as a linear map on observables. -/
def swapPull (e : Hardware G J) :
    Pull Q (side A Z) (side B Z) →ₗ[ℂ] Pull Q (side A Z) (side B Z) :=
  (Switch.splice (Switch.stripe (u.incoming h) (fun _ : Z => true))
    (Switch.stripe (u.struck h) (fun _ : Z => true)) (fun _ => q)).flip
      (pullPair (u.powered e).adjoint.map (still Q Z).adjoint.map)

theorem swapped_pull (e : Hardware G J) :
    (u.swapped h q M e).adjoint.map = u.swapPull h q e M.adjoint.map := by
  rw [swapped, Switch.swapIn_pull, ← pullPair_pull]
  rfl

theorem swapPull_pair (e : Hardware G J) (L : Pull Q A B) (R : Pull Q Z Z) :
    u.swapPull h q e (pullPair L R) = pullPair (u.exchange h (fun _ => q) e L) R := by
  have he := Switch.splice_both (u.incoming h) (u.struck h) (fun _ : Z => true)
    (fun _ : Z => true) (fun _ => q) L (u.powered e).adjoint.map R (still Q Z).adjoint.map
  rw [Switch.hit _ _ _ (pull_one _ still_tp)] at he
  exact he

end

theorem swapped_mem (q : Q) (ht : u.ticks = 1) (hu : M.adjoint.map ∈ ambient Z (u.full d h))
    (e : Hardware G J) : (u.swapped h q M e).adjoint.map ∈ ambient Z (u.full e h) := by
  rw [swapped_pull]
  have h₁ : ambient Z (u.full d h) ≤ (ambient Z (u.full e h)).comap (u.swapPull h q e) := by
    refine paired_le fun L hl R _ => ?_
    change u.swapPull h q e (pullPair L R) ∈ ambient Z (u.full e h)
    rw [swapPull_pair]
    exact ambient_mem (u.full_carries h ht _ d e hl).1 _
  exact h₁ hu

theorem swapped_self (q : Q) (ht : u.ticks = 1) (hu : M.adjoint.map ∈ ambient Z (u.full d h)) :
    (u.swapped h q M d).adjoint.map = M.adjoint.map := by
  rw [swapped_pull]
  have h₂ : ambient Z (u.full d h) ≤ LinearMap.eqLocus (u.swapPull h q d) LinearMap.id := by
    refine paired_le fun L hl R _ => ?_
    change u.swapPull h q d (pullPair L R) = pullPair L R
    rw [swapPull_pair, (u.full_carries h ht _ d d hl).2 rfl]
  exact h₂ hu

theorem swapped_linear (q : Q) (hn : u.events.Nodup) :
    SiteLinear u.events fun e => (u.swapped h q M e).map := by
  let L := (KrausFamily.embed (Switch.enter
    (Switch.stripe (u.incoming h) (fun _ : Z => true)) ((fun _ => q : Wire (side A Z) Q)))).map
  let R := (Switch.leave (Switch.stripe (u.struck h) (fun _ : Z => true)) Q).map
  let P : Pull Q (side B Z) (side A Z) →ₗ[ℂ] Pull Q (side B Z) (side A Z) :=
    (cascade R).comp ((cascade.flip L).comp (weaving M.map))
  have eq (e : Hardware G J) : (u.swapped h q M e).map =
      P (weaving.flip (still Q Z).map (u.powered e).map) := by
    apply LinearMap.ext
    intro X
    change _ = R (pullPair M.map (pullPair (u.powered e).map (still Q Z).map) (L X))
    rw [swapped, Switch.swapIn, KrausFamily.map_comp, KrausFamily.map_comp, forward_product,
      forward_product]
  simp only [eq]
  exact (powered_linear hn).post (P.comp (weaving.flip (still Q Z).map))

/-- Exchange the clean transitions of one layer. -/
def trackLayer (q : Q) (ht : u.ticks = 1) (hn : u.events.Nodup)
    (hm : M.IsTP) (hu : M.adjoint.map ∈ ambient Z (u.full d h)) : u.Track d h Z M where
  run := u.swapped h q M
  original := map_of_pull (swapped_self q ht hu)
  linear := swapped_linear q hn
  tp e := Switch.swapIn_tp _ _ _ hm (((u.powered_tp e).prod still_tp).reindex _ _)
  mem := swapped_mem q ht hu

theorem closed_mem (z : Wire Z Q) (hu : M.adjoint.map ∈ ambient Z (u.full d h)) :
    ((release B Z).comp (M.comp (attach A z))).adjoint.map ∈ u.full d h := by
  rw [closed_pull]
  exact slice_mem hu _ _ _

/-- Close a track with blank environment wires at the start. -/
def Track.close (r : u.Track d h Z M) (z : Wire Z Q)
    (hs : ∀ e, u.Separate e h ((release B Z).comp ((r.run e).comp (attach A z)))) :
    u.Replay d h ((release B Z).comp (M.comp (attach A z))) where
  run e := (release B Z).comp ((r.run e).comp (attach A z))
  original := by
    apply LinearMap.ext
    intro X
    simp only [KrausFamily.map_comp, r.original]
  linear := by
    have eq (e) : ((release B Z).comp ((r.run e).comp (attach A z))).map =
        (cascade (release B Z).map).comp (cascade.flip (attach A z).map) (r.run e).map := by
      apply LinearMap.ext
      intro X
      simp only [KrausFamily.map_comp]
      rfl
    simp only [eq]
    exact r.linear.post _
  accounts e := ⟨⟨closed_tp z (r.tp e), closed_mem z (r.mem e)⟩, hs e⟩

/-- Two consecutive tracks with the same environment, closed at both ends. -/
def Track.join (r : u.Track d h Z M) (s : w.Track d h Z N) (hn : (u.thenDo w).events.Nodup)
    {P : Device Q (side A Z) (side C Z)} (he : P.map = N.map.comp M.map) (z : Wire Z Q) :
    (u.thenDo w).Replay d h ((release C Z).comp (P.comp (attach A z))) :=
  (r.chain s hn he).close z fun e => by
    refine ⟨(release B Z).comp ((r.run e).comp (attach A z)),
      ⟨closed_tp z (r.tp e), closed_mem z (r.mem e)⟩, ?_⟩
    have eq : ((s.run e).comp (r.run e)).adjoint.map =
        (r.run e).adjoint.map.comp (s.run e).adjoint.map := LinearMap.ext (pull_comp _ _)
    change (_, ((release C Z).comp (((s.run e).comp (r.run e)).comp _)).adjoint.map) ∈ _
    rw [closed_pull, closed_pull, eq]
    exact cut_slice z (r.mem e) (s.mem e) (pull_one _ (s.tp e))
      (w.full_powered e h) (pull_one _ (w.powered_tp e))

end Net

/-!
## From the physical post-gate model to whole-transition faults

A fault in any slot damages its parent transition. With no faults the
entire circuit for a transition contributes just its ideal channel.
Grouping is an inclusion of linear spaces, so noise shared across
different implementations in a tick is allowed.
-/

theorem Net.response_clean (u : Net G J A B) :
    u.response (fun _ => false) ≤ Submodule.span ℂ {u.ideal.adjoint.map} := by
  induction u with
  | gate j g => exact le_refl _
  | thenDo u v hu hv =>
    refine paired_le fun L hl R hr => ?_
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp (hu hl)
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp (hv hr)
    refine Submodule.mem_span_singleton.mpr ⟨a * b, ?_⟩
    change _ = (a • u.ideal.adjoint.map).comp (b • v.ideal.adjoint.map)
    have he : (u.thenDo v).ideal.adjoint.map =
        u.ideal.adjoint.map.comp v.ideal.adjoint.map := LinearMap.ext (pull_comp _ _)
    rw [he, LinearMap.smul_comp, LinearMap.comp_smul, smul_smul]
  | both u v hu hv =>
    refine paired_le fun L hl R hr => ?_
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp (hu hl)
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp (hv hr)
    refine Submodule.mem_span_singleton.mpr ⟨a * b, ?_⟩
    rw [map_smul weaving, LinearMap.smul_apply, map_smul, smul_smul]
    exact congrArg (fun t => (a * b) • t) (pullPair_pull u.ideal v.ideal).symm
  | wires u i o hu =>
    rintro _ ⟨L, hl, rfl⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp (hu hl)
    refine Submodule.mem_span_singleton.mpr ⟨a, ?_⟩
    rw [map_smul, realign_pull]
    rfl

namespace Implementation

variable (L : Implementation G H s)

def blocks (J : Type) : Hardware G J where
  replace _ g := (L.body g).ideal
  complete _ g := (L.body g).ideal_tp

def damage (h : J × Fin s → Bool) (j : J) := decide (∃ i, h (j,i) = true)

theorem response_blocks (u : Net G J A B) (h : J × Fin s → Bool) :
    (L.expand u).response h ≤ u.full (L.blocks J) (damage h) := by
  induction u with
  | gate j g =>
    rw [expand, Net.full]
    split
    · exact le_top
    rename_i he
    have hn (i) : h (j,i) = false :=
      Bool.eq_false_iff.mpr fun hi => he (decide_eq_true ⟨i, hi⟩)
    rw [Net.response_index _ _ _ (fun _ => false) (fun i _ => hn i)]
    exact (L.body g).response_clean
  | thenDo u v hu hv => exact paired_le fun _ hx _ hy => Net.full_seq (hu hx) (hv hy)
  | both u v hu hv => exact paired_le fun _ hx _ hy => Net.full_both (hu hx) (hv hy)
  | wires u i o hu =>
    rintro _ ⟨M, hm, rfl⟩
    exact Net.full_wires i o (hu hm)

theorem expand_reorders {L : Implementation G H s} (h : L.Fits t w)
    {u v : Net G J A B} (e : Reorders u v) :
    Reorders (L.expand u) (L.expand v) := by
  induction e with
  | refl => exact .refl _
  | trans _ _ a b => exact a.trans b
  | seq _ _ a b => exact a.seq b
  | par _ _ a b => exact a.par b
  | ports _ i o a => exact a.ports i o
  | assoc => exact .assoc _ _ _
  | swap u v a b hu hv =>
    exact .swap (L.expand u) (L.expand v) (L.expand a) (L.expand b)
      (by rw [h.ticks_expand, h.ticks_expand, hu]) (by rw [h.ticks_expand, h.ticks_expand, hv])
  | spread => exact .spread _ _ _ _

end Implementation

/-!
## A physical schedule for joint hardware faults

Group ticks of each compiled layer before appending the next one.
The schedule is chosen without seeing the faults. Reordering preserves
all occurrences and clock length and can only decrease peak space.
The proof splits the schedule at a specified terminal boundary.
-/

namespace Implementation

variable {L : Implementation G H s}

section

variable {u v : Net G J A B} {z : Net G J B C}

/-- Physical time steps for a circuit. Every noise on them, with any environment, can be tracked. -/
structure Timeline (L : Implementation G H s) (u : Net G J A B) where
  rows : Rows H (J × Fin s) A B
  orders : Reorders (L.expand u) rows.net
  track : ∀ (Z : Ports) (h : J × Fin s → Bool) (f : rows.Coupling Z h),
    u.Track (L.blocks J) (damage h) Z (rows.couple Z h f)

/-- Physical time steps for a circuit. The channel under every adversary with memory can be
replayed, and keeps the last cut of the circuit. -/
structure Schedule (L : Implementation G H s) (u : Net G J A B) where
  rows : Rows H (J × Fin s) A B
  orders : Reorders (L.expand u) rows.net
  replay : ∀ (h : J × Fin s → Bool) (f : rows.Adversary h),
    u.Replay (L.blocks J) (damage h) f.channel

def Timeline.layer (q : Q) (hl : L.Fits t w) (ht : u.Timed) (hc : u.ticks = 1)
    (hn : u.events.Nodup) : L.Timeline u where
  rows := (L.expand u).timeline (hl.timed_expand u ht)
  orders := Net.timeline_spec _ _
  track _ h f := Net.trackLayer q hc hn (Rows.couple_tp _ f)
    (Environment.ambient_mono (L.response_blocks u h)
      (Environment.ambient_mono ((Net.timeline_spec _ _).response h) (Rows.couple_mem _ f)))

def Timeline.chain (l : L.Timeline u) (r : L.Timeline z) (hn : (u.thenDo z).events.Nodup) :
    L.Timeline (u.thenDo z) where
  rows := l.rows.append r.rows
  orders := (l.orders.seq r.orders).trans (l.rows.append_spec r.rows)
  track Z h f :=
    let a := (l.rows.couple_append r.rows f).choose
    let b := (l.rows.couple_append r.rows f).choose_spec.choose
    (l.track Z h a).chain (r.track Z h b) hn (l.rows.couple_append r.rows f).choose_spec.choose_spec

def Timeline.back (p : L.Timeline v) (hl : L.Fits t w) (e : Reorders u v) : L.Timeline u where
  rows := p.rows
  orders := (expand_reorders hl e).trans p.orders
  track _ h f := (p.track _ h f).back e

def Timeline.join (l : L.Timeline u) (r : L.Timeline z) (hn : (u.thenDo z).events.Nodup) :
    L.Schedule (u.thenDo z) where
  rows := l.rows.append r.rows
  orders := (l.orders.seq r.orders).trans (l.rows.append_spec r.rows)
  replay h f :=
    let a := (l.rows.couple_append r.rows f.act).choose
    let b := (l.rows.couple_append r.rows f.act).choose_spec.choose
    (l.track _ h a).join (r.track _ h b) hn
      (l.rows.couple_append r.rows f.act).choose_spec.choose_spec f.blank

def Timeline.close (p : L.Timeline u)
    (hs : ∀ (e : Hardware G J) (h : J → Bool) (M : Device Q A B), u.Separate e h M) :
    L.Schedule u where
  rows := p.rows
  orders := p.orders
  replay h f := (p.track _ h f.act).close f.blank fun e => hs e _ _

end

def planRows (q : Q) (hl : L.Fits t w) (r : Rows G J A B) (ht : r.net.Timed)
    (hn : r.net.events.Nodup) : L.Timeline r.net := by
  induction r with
  | last a ha => exact Timeline.layer q hl ht ha hn
  | cons a ha b ih =>
    obtain ⟨hu, hv, _⟩ := List.nodup_append.mp hn
    exact (Timeline.layer q hl ht.1 ha hu).chain (ih ht.2 hv) hn

def planNet (q : Q) (hl : L.Fits t w) (u : Net G J A B) (ht : u.Timed)
    (hn : u.events.Nodup) : L.Timeline u :=
  let e := u.timeline_spec ht
  (planRows q hl (u.timeline ht) (e.timed ht) (e.events.nodup_iff.mp hn)).back hl e

def plan (q : Q) (hl : L.Fits t w) (u : Net G J A B) (ht : u.Timed)
    (hn : u.events.Nodup) : L.Schedule u := by
  cases u with
  | thenDo u v =>
    obtain ⟨hu, hv, _⟩ := List.nodup_append.mp hn
    exact (planNet q hl u ht.1 hu).join (planNet q hl v ht.2 hv) hn
  | _ => exact (planNet q hl _ ht hn).close fun _ _ _ => True.intro

end Implementation

/-!
## The physical observable is the average over virtual replacements

For a fixed fault path the installed clean channels admit an exact
convex decomposition. Linearity at their distinct occurrence numbers
allows a new independent draw in the comparison only.
-/

section

open SupportedChannel

theorem born_average [DecidableEq O] [Fintype J] (f : Wire B Q → O)
    (p : J → ℝ) (M : J → Pull Q B A) (X : Act Q A A) (o : O) :
    born f ((∑ j, (↑(p j) : ℂ) • M j) X) o = ∑ j, p j * born f (M j X) o := by
  simp only [born, mass, LinearMap.sum_apply, LinearMap.smul_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul]
  rw [sum_comm]
  simp only [← mul_sum, Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]

namespace Implementation

structure Calibration (L : Implementation G H s) (δ : ℝ) where
  residual : ∀ g, Device Q (G.input g) (G.output g)
  complete : ∀ g, (residual g).IsTP
  identity : ∀ g, (L.body g).ideal.map =
    (↑(1 - δ : ℝ) : ℂ) • (G.gate g).map + (↑δ : ℂ) • (residual g).map

variable {L : Implementation G H s}

def Calibration.alternate (c : L.Calibration δ) (J : Type) : Hardware G J where
  replace _ := c.residual
  complete _ := c.complete

variable [Fintype J] [DecidableEq J] {u : Net G J A B} {M : Device Q A B} {h : J → Bool}

def Calibration.virtual (c : L.Calibration δ) (F : Finset J) : Hardware G J :=
  (G.intact J).choose (c.alternate J) F

theorem Calibration.average [DecidableEq O] (c : L.Calibration δ) (hu : u.Numbered)
    (r : u.Replay (L.blocks J) h M) (f : Wire B Q → O) (X : Act Q A A) (o : O) :
    born f (M.map X) o = ∑ F : Finset J,
      faultWeight (fun _ => δ) F * born f ((r.run (c.virtual F)).map X) o := by
  have he := r.linear.expand (d := L.blocks J) (e := G.intact J) (k := c.alternate J)
    (δ := δ) hu.covered (fun _ => c.identity)
  rw [← r.original, he]
  exact born_average f (fun F : Finset J => faultWeight (fun _ => δ) F)
    (fun F => (r.run (c.virtual F)).map) X o

end Implementation

end

end

end FTQCLean.AharonovBenOr.Network

namespace FTQCLean.AharonovBenOr.Network.Draw

noncomputable section

variable {I J K Ω O : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype K] [DecidableEq K] [Fintype Ω] [Fintype O]
    {m k r s : ℕ} {η δ q : ℝ}

open PhysicalClock

/-!
## Adjoining auxiliary coins to a recorded physical fault path

Take the product only with the compiler's coins. The physical law can
have arbitrary correlations satisfying the local stochastic bound.
The classical record is retained.
-/

omit [DecidableEq I] [DecidableEq J] in
theorem sum_split (f : Finset (I ⊕ J) → ℝ) :
    ∑ F, f F = ∑ S : Finset I, ∑ T : Finset J, f (S.disjSum T) := by
  rw [← Fintype.sum_prod_type' (fun (S : Finset I) (T : Finset J) => f (S.disjSum T))]
  exact (Fintype.sum_equiv Finset.sumEquiv.toEquiv.symm _ _ (fun _ => rfl)).symm

theorem sum_cover (f : Finset I → ℝ) (g : Finset J → ℝ) (U : Finset (I ⊕ J)) :
    (∑ F : Finset (I ⊕ J) with U ⊆ F, f F.toLeft * g F.toRight) =
      (∑ S with U.toLeft ⊆ S, f S) * ∑ T with U.toRight ⊆ T, g T := by
  rw [sum_filter, sum_split, sum_filter, sum_filter, sum_mul]
  refine sum_congr rfl fun S _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun T _ => ?_
  simp only [subset_disjSum, toLeft_disjSum, toRight_disjSum]
  split_ifs <;> simp_all

theorem product {f : Finset I → ℝ} {g : Finset J → ℝ} {p : I → ℝ} {r : J → ℝ}
    (hf : IsLocalStochastic f p) (hg : IsLocalStochastic g r) :
    IsLocalStochastic (fun F : Finset (I ⊕ J) => f F.toLeft * g F.toRight)
      (Sum.elim p r) where
  nonneg _ := mul_nonneg (hf.nonneg _) (hg.nonneg _)
  sum_eq_one := by
    rw [sum_split]
    simp only [toLeft_disjSum, toRight_disjSum, ← mul_sum, hg.sum_eq_one, mul_one,
      hf.sum_eq_one]
  sum_superset_le U := by
    rw [sum_cover, prod_sum_eq_prod_toLeft_mul_prod_toRight]
    exact mul_le_mul (hf.sum_superset_le _) (hg.sum_superset_le _)
      (sum_nonneg fun _ _ => hg.nonneg _) (prod_nonneg fun i _ => hf.rate_nonneg i)

def withCoins (p : FaultRecordLaw I Ω) (J : Type) [Fintype J] [DecidableEq J]
    (δ : ℝ) (h₀ : 0 ≤ δ) (h₁ : δ ≤ 1) : FaultRecordLaw (I ⊕ J) Ω where
  rates := Sum.elim p.rates (fun _ => δ)
  joint F o := p.joint F.toLeft o * faultWeight (fun _ => δ) F.toRight
  joint_nonneg F o :=
    mul_nonneg (p.joint_nonneg _ _) (faultWeight_nonneg (fun _ => h₀) (fun _ => h₁) _)
  stochastic := by
    simp only [← sum_mul]
    exact product p.stochastic
      (isLocalStochastic_faultWeight (p := fun _ => δ) (fun _ => h₀) (fun _ => h₁))

omit [Fintype O] in
theorem withCoins_mix (p : FaultRecordLaw I Ω) (h₀ : 0 ≤ δ) (h₁ : δ ≤ 1)
    (out : Finset I × Ω → Finset J → O → ℝ) :
    mix (withCoins p J δ h₀ h₁) (fun x => out (x.1.toLeft, x.2) x.1.toRight) =
      mix p (fun x o => ∑ F, faultWeight (fun _ => δ) F * out x F o) := by
  funext o
  rw [mix, mix, Fintype.sum_prod_type, sum_split, Fintype.sum_prod_type]
  refine sum_congr rfl fun S _ => ?_
  rw [sum_comm]
  simp only [withCoins, toLeft_disjSum, toRight_disjSum, mul_sum, mul_assoc]

/-!
## Charging faults to their actual parent occurrences

Each occupied implementation slot has a unique parent. Add one
virtual occurrence per parent. The stochastic rate is at most the
sum of all these rates, even with arbitrary correlations across the
physical slots and a side record.
-/

theorem push (law : FaultRecordLaw I Ω) (owner : I → J)
    (hb : ∀ j, ∑ i with owner i = j, law.rates i ≤ q) :
    IsLocalStochastic (fun S => ∑ o, law.pushJoint (fun F _ => F.image owner) S o)
      (fun _ => q) := by
  classical
  let W (j : J) := (univ.filter (fun i => owner i = j)).image (fun i => ({i} : Finset I))
  apply law.pushJoint_localStochastic _ (fun _ => W)
  · intro T F _ _ hT
    have hh (j) (hj : j ∈ T) : ∃ i ∈ F, owner i = j := mem_image.mp (hT hj)
    choose f hf using hh
    let S (j) := if h : j ∈ T then ({f j h} : Finset I) else ∅
    refine ⟨S, ?_, ?_⟩
    · intro j hj
      rw [show S j = {f j hj} from dite_eq_left hj]
      exact ⟨mem_image.mpr ⟨_, mem_filter.mpr ⟨mem_univ _, (hf j hj).2⟩, rfl⟩,
        singleton_subset_iff.mpr (hf j hj).1⟩
    intro j hj k hk h
    simp only [S, dite_eq_left hj, dite_eq_left hk, disjoint_singleton]
    intro he
    exact h ((hf j hj).2.symm.trans ((congrArg owner he).trans (hf k hk).2))
  intro _ j _
  unfold FaultRecordLaw.budget W
  rw [sum_image (by intro a _ b _ he; exact singleton_injective he)]
  simpa only [prod_singleton] using hb j

omit [Fintype J] in
theorem owner_mix [Finite J] (law : FaultRecordLaw I Ω) (owner : I → J)
    (hb : ∀ j, ∑ i with owner i = j, law.rates i ≤ q)
    (wire : K × Address m r → Option J) (k : ℕ) (hw : ReuseLE wire 1)
    (hq : 0 ≤ q) (hq1 : q ≤ 1) (out : Finset I × Ω → O → ℝ)
    (hout : ∀ x, IsProbDist (out x)) {ideal : O → ℝ} (hi : IsProbDist ideal)
    (he : ∀ x, coarse wire k (x.1.image owner) = ∅ → out x = ideal) :
    statDist (mix law out) ideal ≤ Fintype.card K * bound m k q r := by
  let := Fintype.ofFinite J
  let p := law.pushLaw (fun F _ => F.image owner) (fun _ => q) (push law owner hb)
  have hs := coarse_stochastic p wire k hw hq hq1 (fun _ => (pow_one q).symm.le)
  let marked (F : Finset I) := coarse wire k (F.image owner)
  have hm : (∑ x : Finset I × Ω with (marked x.1).Nonempty, law.joint x.1 x.2) ≤
      Fintype.card K * bound m k q r := by
    rw [sum_pairs law marked Finset.Nonempty]
    simpa only [sum_const, card_univ, nsmul_eq_mul, p, marked,
      FaultRecordLaw.pushJoint_pushLaw] using hs.sum_nonempty_le
  exact (statDist_mixture_le (fun _ => law.joint_nonneg _ _)
    (by rw [Fintype.sum_prod_type]; exact law.stochastic.sum_eq_one) hout hi
    (fun x => (marked x.1).Nonempty) (fun x h => he x (not_nonempty_iff_eq_empty.mp h))).trans hm

def parent (i : I ↪ J × Fin s) : I ⊕ J → J := Sum.elim (Prod.fst ∘ i) id

theorem parent_rate (law : FaultRecordLaw I Ω) (i : I ↪ J × Fin s)
    (h₀ : 0 ≤ δ) (h₁ : δ ≤ 1) (he : 0 ≤ η) (hr : ∀ x, law.rates x ≤ η) (j : J) :
    ∑ x with parent i x = j, (withCoins law J δ h₀ h₁).rates x ≤ s * η + δ := by
  let V := univ.filter (fun x => (i x).1 = j)
  have hc : V.card ≤ s := by
    rw [← Fintype.card_fin s]
    refine card_le_card_of_injOn (fun x => (i x).2) (fun _ _ => mem_univ _) ?_
    intro x hx y hy e
    exact i.injective (Prod.ext (((mem_filter.mp hx).2).trans (mem_filter.mp hy).2.symm) e)
  have hb : ∑ x ∈ V, law.rates x ≤ (s : ℝ) * η :=
    (sum_le_sum fun x _ => hr x).trans (by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) he)
  rw [sum_filter, Fintype.sum_sum_type]
  have heq : (∑ y : J, if y = j then δ else (0 : ℝ)) = δ := by
    rw [← sum_filter, filter_eq', ite_eq_left (mem_univ _), sum_singleton]
  change (∑ a, if (i a).1 = j then law.rates a else 0) +
    (∑ y : J, if y = j then δ else (0 : ℝ)) ≤ _
  rw [heq]
  exact add_le_add (by simpa only [V, sum_filter] using hb) le_rfl

end

end FTQCLean.AharonovBenOr.Network.Draw

namespace FTQCLean.AharonovBenOr.Network

noncomputable section

variable {Q A B C D E F S : Ports} {G H K : Alphabet Q} {J O : Type}
    {s t w d m k r b : ℕ} {μ η ε δ q : ℝ}

/-!
## One ledger for actual slots and virtual replacements

Only live slots occur in the physical draw. The virtual marks appear
solely in the comparison law. Their union with the parents of the
faulty slots suffices for the same two-stage sparse theorem.
-/

section

open SupportedChannel PhysicalClock

namespace Rows

variable [DecidableEq J] (r : Rows G J A B)

def ledger : r.net.Live ↪ J := ⟨Subtype.val, Subtype.val_injective⟩

def flags (F : Finset r.net.Live) (j : J) := decide (j ∈ F.map r.ledger)

/-- One trace-preserving map per time step on the wires struck by the faults `F`. -/
abbrev Fault (F : Finset r.net.Live) := r.Noise (r.flags F)

/-- The same with an environment that persists between the time steps. -/
abbrev Strategy (F : Finset r.net.Live) := r.Adversary (r.flags F)

def law {Ω : Type} [Fintype Ω] [DecidableEq O] (x : Wire A Q) (f : Wire B Q → O)
    (p : FaultRecordLaw r.net.Live Ω) (d : ∀ F, Ω → r.Strategy F) : O → ℝ :=
  mix p fun y => born f ((d y.1 y.2).channel.map (Entrance.density x))

def Accurate [Fintype O] [DecidableEq O] (x : Wire A Q) (f : Wire B Q → O)
    (ideal : O → ℝ) (q ε : ℝ) : Prop :=
  ∀ (Ω : Type) [Fintype Ω] (p : FaultRecordLaw r.net.Live Ω), (∀ i, p.rates i ≤ q) →
    ∀ d, IsProbDist (r.law x f p d) ∧ statDist (r.law x f p d) ideal ≤ ε

end Rows

namespace Implementation

variable [DecidableEq J] {L : Implementation G H s} {u : Net G J A B}

theorem Calibration.charged (c : L.Calibration δ) (p : L.Schedule u)
    (F : Finset (p.rows.net.Live ⊕ J)) (d : p.rows.Strategy F.toLeft) :
    u.Accounts (G.intact J) (fun j => decide (j ∈ F.image (Draw.parent p.rows.ledger)))
      ((p.replay (p.rows.flags F.toLeft) d).run (c.virtual F.toRight)) := by
  refine ((p.replay _ d).accounts _).widen ?_ ?_
  · intro j hj
    apply Bool.eq_false_iff.mpr
    intro he
    obtain ⟨i, hi⟩ := of_decide_eq_true he
    obtain ⟨x, hx, eq⟩ := mem_map.mp (of_decide_eq_true hi)
    apply (of_decide_eq_false hj)
    exact mem_image.mpr ⟨Sum.inl x, mem_toLeft.mp hx, congrArg Prod.fst eq⟩
  intro j hj g
  have hh : j ∉ F.toRight :=
    fun h => of_decide_eq_false hj (mem_image.mpr ⟨Sum.inr j, mem_toRight.mp h, rfl⟩)
  simp only [virtual, Hardware.choose, ite_eq_right hh]

end Implementation

end

/-!
## The stochastic error bound on a compiled physical schedule

The physical gates are sampled only on the live occurrences. Given
the entire sample and its side record, a single arbitrary channel
acts on all struck output wires of each tick. Transfer to the
protected computation costs the sum of physical and compiler rates.
-/

section

open PhysicalClock SupportedChannel

namespace Implementation

variable [DecidableEq J] [Fintype J] [DecidableEq O] [Fintype O]
    {L : Implementation G H s} {u : Net G J A B} {I : Type} [Fintype I] [DecidableEq I]

/-- **Accuracy of a compiled schedule from its good fault sets.** Sample the faults of the
physical slots and one virtual fault per occurrence of `u`, and charge them to the occurrences.
If every channel accounted by a good set of occurrences gives the ideal distribution, a bound
`ε` on the bad sets, for all laws with rate at most `s η + δ` per occurrence, bounds the error of
the schedule. -/
theorem Calibration.accurate (c : L.Calibration δ) (p : L.Schedule u) (hu : u.Numbered)
    (x : Wire A Q) (f : Wire B Q → O) {ideal : O → ℝ} (Good : Finset J → Prop)
    (hgood : ∀ F : Finset J, Good F → ∀ M : Device Q A B,
      u.Accounts (G.intact J) (fun j => decide (j ∈ F)) M →
        born f (M.map (Entrance.density x)) = ideal)
    (hδ : 0 ≤ δ) (h₁ : δ ≤ 1) (hη : 0 ≤ η)
    (hb : ∀ {N Ω : Type} [Fintype N] [DecidableEq N] [Fintype Ω] (law : FaultRecordLaw N Ω)
      (owner : N → J), (∀ j, ∑ i with owner i = j, law.rates i ≤ s * η + δ) →
      ∀ out : Finset N × Ω → O → ℝ, (∀ y, IsProbDist (out y)) →
      (∀ y, Good (y.1.image owner) → out y = ideal) → statDist (mix law out) ideal ≤ ε) :
    p.rows.Accurate x f ideal η ε := by
  intro Ω _ a hr d
  let M (y : Finset p.rows.net.Live × Ω) (V : Finset J) :=
    (p.replay (p.rows.flags y.1) (d y.1 y.2)).run (c.virtual V)
  let out (y : Finset p.rows.net.Live × Ω) (V : Finset J) :=
    born f ((M y V).map (Entrance.density x))
  let z (y : Finset (p.rows.net.Live ⊕ J) × Ω) := (y.1.toLeft, y.2)
  let b := Draw.withCoins a J δ hδ h₁
  let w (y : Finset (p.rows.net.Live ⊕ J) × Ω) := out (z y) y.1.toRight
  have ho (y) : IsProbDist (w y) := by
    have ht := ((p.replay _ (d (z y).1 (z y).2)).accounts (c.virtual y.1.toRight)).tp
    refine born_dist _ ((M (z y) y.1.toRight).map_posSemidef (Entrance.density_psd x)) ?_
    rw [KrausFamily.trace_map ht, Entrance.density_trace, Complex.one_re]
  have ha : p.rows.law x f a d = mix b w := by
    refine Eq.trans ?_ (Draw.withCoins_mix a hδ h₁ out).symm
    funext o
    refine sum_congr rfl fun y _ => congrArg (a.joint y.1 y.2 * ·) ?_
    exact c.average hu (p.replay _ (d y.1 y.2)) f (Entrance.density x) o
  rw [ha]
  exact ⟨mix_isProbDist b w ho, hb b (Draw.parent p.rows.ledger)
    (fun j => Draw.parent_rate a _ hδ h₁ hη hr j) w ho
    fun y hy => hgood _ hy _ (c.charged p y.1 (d y.1.toLeft y.2))⟩

theorem Calibration.transfer (c : L.Calibration δ)
    (p : L.Schedule u) (hu : u.Numbered)
    (x : Wire A Q) (f : Wire B Q → O) {ideal : O → ℝ} (hi : IsProbDist ideal)
    (wire : I × Address m r → Option J) (hw : ReuseLE wire 1) (k : ℕ)
    (hgood : ∀ F : Finset J, coarse wire k F = ∅ → ∀ M : Device Q A B,
      u.Accounts (G.intact J) (fun j => decide (j ∈ F)) M →
        born f (M.map (Entrance.density x)) = ideal)
    (hδ : 0 ≤ δ) (h₁ : δ ≤ 1) (hη : 0 ≤ η) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (he : s * η + δ ≤ q) :
    p.rows.Accurate x f ideal η (Fintype.card I * bound m k q r) :=
  c.accurate p hu x f (fun F => coarse wire k F = ∅) hgood hδ h₁ hη fun law owner hb out ho h =>
    Draw.owner_mix law owner (fun j => (hb j).trans he) wire k hw hq hq1 out ho hi h

end Implementation

end

end

end FTQCLean.AharonovBenOr.Network

namespace FTQCLean.AharonovBenOr.Network.Calibrate

noncomputable section

variable {X Y Z : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {δ ε q : ℝ}

open scoped ComplexOrder MatrixOrder

/-!
## A rectangular Choi test on the port basis

Use the unnormalized maximally entangled vector with input basis as
reference. The matrix is indexed by output and reference. Factoring
a positive matrix gives the Kraus operators on the original types.
-/

def table : Process X Y →ₗ[ℂ] Matrix (Y × X) (Y × X) ℂ where
  toFun L := Matrix.of fun i j => L (Matrix.single i.2 j.2 1) i.1 j.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype X] [Fintype Y] [DecidableEq Y] in
theorem table_injective [Finite X] : Function.Injective (table (X := X) (Y := Y)) := by
  let := Fintype.ofFinite X
  intro L M he
  apply LinearMap.ext
  intro U
  have eq (i j : X) : L (Matrix.single i j 1) = M (Matrix.single i j 1) := by
    ext a b
    exact congrArg (fun T : Matrix (Y × X) (Y × X) ℂ => T (a,i) (b,j)) he
  rw [Matrix.matrix_eq_sum_single U]
  simp only [map_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have h : Matrix.single i j (U i j) = U i j • Matrix.single i j (1 : ℂ) := by
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  rw [h, map_smul, map_smul, eq]

omit [Fintype Y] [DecidableEq Y] in
theorem table_map (K : KrausFamily X Y) :
    table K.map = ∑ i, vecMulVec (fun z : Y × X => K.op i z.1 z.2)
      (star (fun z : Y × X => K.op i z.1 z.2)) := by
  ext ⟨i,j⟩ ⟨k,l⟩
  change K.map (Matrix.single j l 1) i k = _
  simp [KrausFamily.map_apply, Matrix.sum_apply, Matrix.mul_apply,
    Matrix.single_apply, ite_and, Matrix.vecMulVec_apply]

omit [Fintype Y] [DecidableEq Y] in
theorem table_positive (K : KrausFamily X Y) : (table K.map).PosSemidef := by
  rw [table_map]
  apply Matrix.nonneg_iff_posSemidef.mp
  exact sum_nonneg fun _ _ => Matrix.nonneg_iff_posSemidef.mpr (posSemidef_vecMulVec_self_star _)

omit [Fintype Y] [DecidableEq Y] in
theorem represent [Finite Y] (L : Process X Y) (hp : (table L).PosSemidef) :
    ∃ K : KrausFamily X Y, K.map = L := by
  obtain ⟨n, v, e⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hp
  let K : KrausFamily X Y := ⟨Fin n, fun a => Matrix.of fun i j => v a (i,j)⟩
  refine ⟨K, table_injective ?_⟩
  rw [table_map, e]
  rfl

omit [DecidableEq Y] in
theorem channel (L : Process X Y) (hp : (table L).PosSemidef)
    (ht : ∀ M, (L M).trace = M.trace) :
    ∃ K : KrausFamily X Y, K.IsTP ∧ K.map = L := by
  obtain ⟨K, rfl⟩ := represent L hp
  refine ⟨K, KrausFamily.isTP_iff_effect_eq_one.mpr ?_, rfl⟩
  apply Matrix.ext_iff_trace_mul_right.mpr
  intro X
  rw [← K.trace_map_eq_trace_effect_mul, ht, Matrix.one_mul]

/-!
## Controlling the Choi matrix with a complete trace norm estimate

For an input register of size n a diamond error e moves the
unnormalized Choi matrix by at most n times e in trace norm.
The Hermitian error is bounded below by minus this amount times I.
-/

def cup (X : Type) [DecidableEq X] : X × X → ℂ :=
  fun i => if i.1 = i.2 then 1 else 0

def bell (X : Type) [DecidableEq X] := vecMulVec (cup X) (star (cup X))

omit [Fintype X] [Fintype Y] [DecidableEq Y] in
theorem table_bell (L : Process X Y) : table L = tensorMapIdLM L (bell X) := by
  ext ⟨i,j⟩ ⟨k,l⟩
  have he : bipartiteSlice (bell X) j l = Matrix.single j l 1 := by
    ext x y
    simp only [bell, bipartiteSlice_apply, Matrix.vecMulVec_apply, Pi.star_apply,
      cup, Matrix.single_apply]
    split_ifs <;> simp_all
  rw [tensorMapIdLM_apply, tensorMapId_apply, he]
  rfl

theorem bell_norm (X : Type) [Fintype X] [DecidableEq X] :
    rectangularTraceNorm (bell X) = Fintype.card X := by
  rw [rectangularTraceNorm_eq_re_trace_of_posSemidef
    (show (bell X).PosSemidef from posSemidef_vecMulVec_self_star _)]
  simp [bell, cup, Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, Fintype.sum_prod_type]

theorem table_norm {L : Process X Y} (h : Diamond L ε) :
    rectangularTraceNorm (table L) ≤ ε * Fintype.card X := by
  rw [table_bell]
  simpa only [bell_norm] using h.test X (bell X)

open scoped Matrix.Norms.L2Operator in
theorem buffer {M : Matrix X X ℂ} (h : M.IsHermitian) (hb : rectangularTraceNorm M ≤ q) :
    (M + (↑q : ℂ) • (1 : Matrix X X ℂ)).PosSemidef := by
  obtain ⟨P, N, hp, hn, he, ht⟩ :=
    (hermitian_rectangularTraceNorm_le_iff_exists_posSemidef_sub h q).mp hb
  have hp' : 0 ≤ P.trace.re := (RCLike.nonneg_iff.mp hp.trace_nonneg).1
  have he' : ‖N‖ ≤ q := hn.l2_opNorm_le_trace_re.trans (by linarith)
  have hl : N ≤ algebraMap ℝ (Matrix X X ℂ) q :=
    (CStarAlgebra.norm_le_iff_le_algebraMap N ((norm_nonneg _).trans he') hn.nonneg).mp he'
  rw [Algebra.algebraMap_eq_smul_one] at hl
  have ha : N ≤ (↑q : ℂ) • (1 : Matrix X X ℂ) := by simpa using hl
  rw [he, sub_add_eq_add_sub, add_sub_assoc]
  exact Matrix.nonneg_iff_posSemidef.mp (add_nonneg hp.nonneg (sub_nonneg.mpr ha))

/-!
## Synthesizing inside the positive cone

The auxiliary channel outputs the maximally mixed state. Mixing it
in at rate δ supplies a Choi margin δ divided by the output
dimension, uniformly over all desired channels.
-/

def white (X Y : Type) [Fintype X] [DecidableEq Y] : Process X Y where
  toFun M := M.trace • (1 : Matrix Y Y ℂ)
  map_add' _ _ := by rw [Matrix.trace_add, add_smul]
  map_smul' _ _ := by rw [Matrix.trace_smul, smul_eq_mul, mul_smul, RingHom.id_apply]

omit [Fintype Y] in
theorem white_table : table (white X Y) = (1 : Matrix (Y × X) (Y × X) ℂ) := by
  ext ⟨i,j⟩ ⟨k,l⟩
  change ((Matrix.single j l (1 : ℂ)).trace • (1 : Matrix Y Y ℂ)) i k = _
  by_cases h : j = l
  · subst j
    simp [Matrix.one_apply]
  simp [Matrix.one_apply, h]

def smooth (L : Process X Y) (δ : ℝ) : Process X Y :=
  (↑(1 - δ : ℝ) : ℂ) • L + (↑(δ / Fintype.card Y : ℝ) : ℂ) • white X Y

theorem smooth_table (L : Process X Y) :
    table (smooth L δ) =
      (↑(1 - δ : ℝ) : ℂ) • table L +
        (↑(δ / Fintype.card Y : ℝ) : ℂ) • (1 : Matrix (Y × X) (Y × X) ℂ) := by
  rw [smooth, map_add, map_smul, map_smul, white_table]

theorem smooth_channel [Nonempty Y] {K : KrausFamily X Y}
    (hk : K.IsTP) (hd : 0 ≤ δ) (hu : δ ≤ 1) :
    ∃ N : KrausFamily X Y, N.IsTP ∧ N.map = smooth K.map δ := by
  apply channel
  · rw [smooth_table]
    exact ((table_positive K).smul (Complex.zero_le_real.mpr (sub_nonneg.mpr hu))).add
      (Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr (by positivity)))
  intro M
  have hn : (Fintype.card Y : ℂ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero (α := Y))
  change ((↑(1 - δ : ℝ) : ℂ) • K.map M +
    (↑(δ / Fintype.card Y : ℝ) : ℂ) • (M.trace • (1 : Matrix Y Y ℂ))).trace = _
  rw [Matrix.trace_add, Matrix.trace_smul, KrausFamily.trace_map hk, Matrix.trace_smul,
    Matrix.trace_smul, Matrix.trace_one]
  simp only [smul_eq_mul, Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_sub,
    Complex.ofReal_one]
  field_simp
  ring

/-!
## An exact positive decomposition of the installed transition

After dividing by the virtual rate the difference is completely
positive by the Choi margin and has trace one on every density.
Its Kraus family can be used for the marked branch of a replay.
-/

/-- Approximate the smoothed transition and split the *actual* implemented channel. -/
theorem residual {K M N : KrausFamily X Y} (hk : K.IsTP) (hn : N.IsTP)
    (hδ : 0 < δ) (hm : M.map = smooth K.map δ) (he : Diamond (N.map - M.map) ε)
    (hq : ε * Fintype.card X ≤ δ / Fintype.card Y) :
    ∃ R : KrausFamily X Y, R.IsTP ∧
      N.map = (↑(1 - δ : ℝ) : ℂ) • K.map + (↑δ : ℂ) • R.map := by
  let a : ℂ := ↑(1 - δ : ℝ)
  let L := (↑δ : ℂ)⁻¹ • (N.map - a • K.map)
  have hp : (table L).PosSemidef := by
    have hh : (table (N.map - M.map)).IsHermitian := by
      rw [map_sub]
      exact (table_positive N).isHermitian.sub (table_positive M).isHermitian
    have hb := buffer hh ((table_norm he).trans hq)
    rw [map_sub, hm, smooth_table, ← sub_sub, sub_add_cancel] at hb
    dsimp only [L]
    rw [map_smul, map_sub, map_smul]
    exact hb.smul (by rw [← Complex.ofReal_inv]; exact Complex.zero_le_real.mpr (by positivity))
  have hd : (↑δ : ℂ) ≠ 0 := by exact_mod_cast hδ.ne'
  have ht (X) : (L X).trace = X.trace := by
    dsimp only [L, a]
    rw [LinearMap.smul_apply, Matrix.trace_smul, LinearMap.sub_apply, Matrix.trace_sub,
      LinearMap.smul_apply, Matrix.trace_smul, KrausFamily.trace_map hn,
      KrausFamily.trace_map hk, smul_eq_mul, smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_one]
    field_simp
    ring
  obtain ⟨R, hr, hr'⟩ := channel L hp ht
  refine ⟨R, hr, ?_⟩
  rw [hr']
  dsimp only [L, a]
  rw [smul_smul, mul_inv_cancel₀ hd, one_smul, add_sub_cancel]

end

end FTQCLean.AharonovBenOr.Network.Calibrate
