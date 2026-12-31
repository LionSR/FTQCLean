/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Memory.Reduction
import FTQCLean.FT.AharonovBenOr.Computation.Charge.SignedWeights

/-!
# Physical storage of raw classical inputs

A memory of prescribed duration, its overhead, the probability of wrong symbols under stochastic
noise, and the corresponding bound for coherent noise.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.Network.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Stored

variable {x a : Q}

/-!
## Concatenating the classical memory and discharging the final vote
-/

section

open SignedClock

namespace Relay

def short (x : Q) (k : Fin 3) : Relay x (k.val + 1) where
  names := .of (Fin 3)
  pins := one
  used := ⟨()⟩
  circuit := pad (idle x) k
  once := (idle_clock x k).once
  timed := (idle_clock x k).timed
  clock := (idle_clock x k).clock
  slots := le_trans (by decide : Fintype.card (Fin 3) ≤ 5) (allowance_start k)
  copies := le_trans (by decide : Fintype.card one ≤ 5) (allowance_start k)
  width := (idle_clock x k).width.trans (allowance_start k)
  bad := Finset.Nonempty
  works := by
    intro F hF d hd
    have hh (i : Fin 3) := Bool.eq_false_iff.mpr (fun hi => hF ⟨i, hd i hi⟩)
    exact padded k hh ⟨hh 0, trivial⟩

def extend (z : Relay x t) (k : Fin 3) : Relay x (t * 3 + (k.val + 1)) where
  names := .of ((z.names × Fin 55) ⊕ Fin 3)
  pins := grid z.pins Cell
  used := ⟨(z.used.some, (0 : Fin 5))⟩
  circuit := (((book x).grow z.circuit).index Sum.inl).thenDo
    ((pad (shrink x) k).index Sum.inr)
  once := separate _ _ ((schedule x).once_grow _ z.once) (shrink_clock x k).once
  timed := ⟨(Net.timed_index _ _).mpr ((schedule x).timed_grow _ z.timed),
    (Net.timed_index _ _).mpr (shrink_clock x k).timed⟩
  clock := by
    erw [Net.ticks, Net.ticks_index, Net.ticks_index, (schedule x).ticks_grow,
      z.clock, (shrink_clock x k).clock]
  slots := by
    change Fintype.card ((z.names × Fin 55) ⊕ Fin 3) ≤ _
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact (Nat.add_le_add_right (Nat.mul_le_mul_right _ z.slots) 3).trans
      (allowance_more t k)
  copies := by
    change Fintype.card (z.pins × Fin 5) ≤ _
    rw [Fintype.card_prod, Fintype.card_fin]
    have := z.copies
    exact le_trans (by omega) (allowance_more t k)
  width := by
    erw [Net.space, Net.space_index, Net.space_index]
    apply max_le
    · apply ((schedule x).space_grow _).trans
      have := z.width
      exact le_trans (by omega) (allowance_more t k)
    apply (shrink_clock x k).width.trans
    unfold allowance
    exact Nat.le_mul_of_pos_right _ (by positivity)
  bad F := z.bad (promote 1 F.toLeft) ∨ F.toRight.Nonempty
  works := by
    intro F hF d hd
    erw [pass, pass_index, pass_index]
    exact end_pass z.circuit _ (z.works _ (not_or.mp hF).1 _ hd.left.up)
      k _ (hd.none (not_or.mp hF).2)

end Relay

def Plan.relay (x : Q) : {t : ℕ} → Plan t → Relay x t
  | _, .start k => Relay.short x k
  | _, .more p k => (p.relay x).extend k

end

section

open SignedClock RecordChronology

variable {Z : Type} [AddCommGroup Z] {g : Gauge Z} {c δ ρ σ : ℝ}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {W : Finset I → Z} {P : Finset J → Prop}

/-!
## A contraction for signed weights on the clock of the memory
-/

theorem Charge.raise (h : Charge P δ ρ) (hr : ρ ≤ σ) : Charge P δ σ :=
  fun V _ g W _ hb hw => (h V g W hb hw).trans (mul_le_mul_of_nonneg_right hr hb)

theorem Charge.rows (hδ : 0 ≤ δ) (h1 : δ ≤ 1) (hm : 4 ^ m * δ ^ 2 ≤ σ)
    (h : Charge P σ ρ) : Charge (fun F : Finset (J × Fin m) => P (promote 1 F)) δ ρ := by
  classical
  intro V _ g W b hb hw
  rw [← push_sum (promote 1) W P]
  refine h _ g _ hb fun S => ((hw.promote hb hδ h1 1) S).trans ?_
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hm _) hb

/-- Only the last, unprotected digit has a linear contribution. -/
theorem tails (hδ : 0 ≤ δ) (h1 : δ ≤ 1) :
    Charge (Finset.Nonempty (α := Fin 3)) δ (64 * δ) := by
  intro V _ g W b hb hw
  have hh := hw.restricted hb hδ h1 univ 1 Finset.Nonempty
    (by intro; rw [inter_univ]) (fun _ hf => card_pos.mpr hf)
  norm_num only [card_univ, Fintype.card_fin, pow_one, Nat.reducePow] at hh
  convert hh using 1
  congr 2
  ext
  simp

def ceiling : ℝ := 1 / (4 * 4 ^ 55)

theorem ceiling_pos : 0 < ceiling := by unfold ceiling; positivity

theorem ceiling_le : 64 * ceiling ≤ 1 := by unfold ceiling; norm_num

theorem shrink_rate (hδ : 0 ≤ δ) (h : δ ≤ ceiling) :
    4 ^ 55 * δ ^ 2 ≤ δ / 4 := by
  have h₁ := (le_div_iff₀ (show (0 : ℝ) < 4 * 4 ^ 55 by positivity)).mp h
  calc
    _ = (δ * (4 * 4 ^ 55)) * (δ / 4) := by ring
    _ ≤ 1 * (δ / 4) := mul_le_mul_of_nonneg_right h₁ (by positivity)
    _ = _ := one_mul _

theorem Plan.stable (x : Q) (p : Plan t) (hδ : 0 ≤ δ) (h : δ ≤ ceiling) :
    Charge (p.relay x).bad δ (128 * δ) := by
  have ht := (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 64)).trans ceiling_le
  have h1 : δ ≤ 1 := by linarith
  induction p generalizing δ with
  | start k =>
    apply Charge.raise (tails hδ h1)
    linarith
  | more p k ih =>
    have h₀ := ih (δ := δ / 4) (by positivity) (by linarith) (by linarith) (by linarith)
    have h₂ := Charge.rows hδ h1 (shrink_rate hδ h) h₀
    apply (h₂.join (tails hδ h1) hδ (by positivity)).raise
    linarith [mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 128 * (δ / 4))]

/-!
## Arbitrarily many disjoint memories on one common signed fault record
-/

/-- Local tests may have different footprints, sizes and depths.
Disjointness only concerns addresses in the common physical record. -/
structure Family (I L : Type) where
  dom : L → Ports
  event : ∀ i, Finset (dom i) → Prop
  embed : ∀ i, dom i ↪ I
  apart : ∀ i j, i ≠ j → ∀ u v, embed i u ≠ embed j v

namespace Family

variable (f : Family I L)

def atPin (i : L) (F : Finset I) := f.event i (cut (f.embed i) F)

def All (T : Finset L) (F : Finset I) := ∀ i ∈ T, f.atPin i F

open _root_.Classical in
theorem requests (good : ∀ i, Charge (f.event i) δ ρ)
    (hδ : 0 ≤ δ) (hr : 0 ≤ ρ) (hc : 0 ≤ c) (hw : Bounded g W c δ)
    (T : Finset L) (a : Finset I) (ha : ∀ i ∈ T, ∀ j, f.embed i j ∉ a) :
    g.size (∑ F with f.All T F ∧ a ⊆ F, W F) ≤ ρ ^ T.card * (δ ^ a.card * c) := by
  induction T using Finset.induction_on generalizing a with
  | empty =>
    simpa [All] using hw a
  | @insert i T hi ih =>
    have he (F : Finset I) : f.All (insert i T) F ∧ a ⊆ F ↔
        f.atPin i F ∧ (f.All T F ∧ a ⊆ F) := by simp [All, and_assoc]
    simp_rw [he, card_insert_of_notMem hi, pow_succ', mul_assoc]
    refine (good i).on_key (cut (f.embed i)) (fun F => f.All T F ∧ a ⊆ F)
      (by positivity) ?_
    intro S
    have hh : ∀ j ∈ T, ∀ u, f.embed j u ∉ S.map (f.embed i) ∪ a := by
      intro j hj u hu
      rcases mem_union.mp hu with hm | hm
      · obtain ⟨v, _, hv⟩ := mem_map.mp hm
        exact f.apart i j (fun e => hi (e ▸ hj)) v u hv
      exact ha j (mem_insert_of_mem hj) u hm
    have ho (F : Finset I) : S ⊆ cut (f.embed i) F ∧ (f.All T F ∧ a ⊆ F) ↔
        f.All T F ∧ S.map (f.embed i) ∪ a ⊆ F := by
      rw [cut_iff, union_subset_iff, and_left_comm]
    simp_rw [ho]
    apply (ih _ hh).trans
    rw [cut_card _ _ _ (ha i (mem_insert_self _ _)), pow_add]
    exact le_of_eq (by ring)

variable [Fintype L] [DecidableEq L]

open _root_.Classical in
def flags (F : Finset I) := univ.filter fun i => f.atPin i F

theorem parallel (good : ∀ i, Charge (f.event i) δ ρ)
    (hδ : 0 ≤ δ) (hr : 0 ≤ ρ) (hc : 0 ≤ c) (hw : Bounded g W c δ) :
    Bounded g (push f.flags W) c ρ := by
  classical
  intro T
  rw [push_sum]
  have he (F : Finset I) : T ⊆ f.flags F ↔ f.All T F := by
    simp [Finset.subset_iff, flags, All]
  simp_rw [he]
  simpa only [empty_subset, and_true, card_empty, pow_zero, one_mul] using
    f.requests good hδ hr hc hw T ∅ (by simp)

end Family

end

/-!
## The executed delay circuit and its simultaneous error certificate
-/

namespace Relay

variable (z : Relay x t) (S : Ports)

def coding (b : Wire S Q) : Wire (grid z.pins S) Q := fun i => b i.2

def tests : Family (S × z.names) S where
  dom _ := z.names
  event _ := z.bad
  embed i := label S z.names i
  apart _ _ h _ _ e := h (Prod.mk.inj e).1

def flags (F : Finset (S × z.names)) : Finset S := (z.tests S).flags F

theorem flag (F : Finset (S × z.names)) (i : S) :
    i ∈ z.flags S F ↔ z.bad (cut (label S z.names i) F) := by
  simp only [flags, Family.flags, mem_filter, mem_univ, true_and]
  rfl

variable [Nonempty S]

def net : Circuit x (S × z.names) (grid z.pins S) S :=
  (spread z.circuit S).net.wires (.refl _)
    ⟨fun i => ((), i), Prod.snd, fun _ => rfl, fun _ => rfl⟩

theorem timed_net : (z.net S).Timed := (spread z.circuit S).timed z.timed

theorem once_net : (z.net S).events.Nodup := spread_once z.circuit S z.once

theorem clock_net : (z.net S).ticks = t := (spread z.circuit S).time.trans z.clock

theorem width_net : (z.net S).space ≤ Fintype.card S * allowance t :=
  (spread z.circuit S).width.trans_le (Nat.mul_le_mul_left _ z.width)

theorem volume_net : (z.net S).events.length ≤ Fintype.card S * allowance t := by
  apply le_trans (List.Nodup.length_le_card (z.once_net S))
  rw [Fintype.card_prod]
  exact Nat.mul_le_mul_left _ z.slots

theorem delivers (b : Wire S Q) {F : Finset (S × z.names)}
    {h : S × z.names → Bool} (hd : Hits F h)
    {M : Act Q S (grid z.pins S)} (hm : M ∈ (z.net S).path h)
    {c : Wire S Q} (he : M c (z.coding S b) ≠ 0) :
    ∀ i ∉ z.flags S F, c i = b i := by
  obtain ⟨N, hn, rfl⟩ := hm
  let d : Wire (grid one S) Q := fun i => c i.2
  have hh : N d (z.coding S b) ≠ 0 := he
  intro i hi
  obtain ⟨L, hl, hh'⟩ := bunch_entry ((spread z.circuit S).paths h hn) hh i
  have hj : Hits (cut (label S z.names i) F) (h ∘ label S z.names i) :=
    fun j hj => mem_filter.mpr ⟨mem_univ _, hd _ hj⟩
  have hp := z.works _ (mt (z.flag S F i).mpr hi) _ hj
  exact pass_support _ z.circuit (a := b i) (p := fun _ => True) (fun _ _ => rfl)
    hl hh' () hp

end Relay

/-!
## Physical measurement of simultaneous wrong symbols
-/

section

open SupportedChannel Entrance

def wrong (b : Wire S Q) (T : Finset S) (c : Wire S Q) : Bool :=
  decide (∀ i ∈ T, c i ≠ b i)

theorem load_zero (b : Wire A Q) {L : Act Q A A} (h : L b b = 0) :
    (density b * L).trace = 0 := by
  rw [density_formula, Matrix.mul_assoc, Matrix.trace_mul_comm]
  have hz : (loadWord b)ᴴ * L * loadWord b = 0 := by
    ext i j
    simp [Matrix.mul_apply, loadWord, h]
  rw [hz, Matrix.trace_zero]

theorem test_zero {U : Space Q B A} {b : Wire A Q} {f : Wire B Q → Bool}
    (hu : ∀ M ∈ U, ∀ c, M c b ≠ 0 → f c ≠ true)
    {K : Device Q A B} (hk : K.adjoint.map ∈ Network.cross U) :
    born f (K.map (density b)) true = 0 := by
  rw [born, ← trace_fiberProj_mul, Matrix.trace_mul_comm, K.trace_map_mul]
  suffices (K.adjoint.map (Matrix.fiberProj f true)) b b
      = 0 by rw [load_zero b this, Complex.zero_re]
  refine Submodule.span_induction
    (p := fun L _ => L (Matrix.fiberProj f true) b b = 0) ?_ rfl ?_ ?_ hk
  · rintro _ ⟨M, hm, N, _, rfl⟩
    rw [sandwich_apply, Matrix.mul_apply]
    apply sum_eq_zero
    intro c _
    by_cases hc : M c b = 0
    · simp [Matrix.fiberProj, hc]
    simp [Matrix.fiberProj, hu M hm c hc]
  · intro L R _ _ hl hr
    rw [LinearMap.add_apply, Matrix.add_apply, hl, hr, add_zero]
  intro a L _ hl
  rw [LinearMap.smul_apply, Matrix.smul_apply, hl, smul_zero]

namespace Relay

variable (z : Relay x t) (S : Ports) [Nonempty S]

theorem report (b : Wire S Q) {F : Finset (S × z.names)}
    {h : S × z.names → Bool} (hd : Hits F h) {T : Finset S}
    (hT : ¬T ⊆ z.flags S F) {K : Device Q (grid z.pins S) S}
    (hm : K.adjoint.map ∈ Network.cross ((z.net S).path h)) :
    born (wrong b T) (K.map (density (z.coding S b))) true = 0 := by
  refine test_zero ?_ hm
  intro M hM c hc he
  exact hT fun i hi => by
    by_contra hn
    exact of_decide_eq_true he i hi (z.delivers S b hd hM hc i hn)

end Relay

end

/-!
## Signed bounds on a specific report on the joint memory clock
-/

section

open SignedClock

variable [Fintype I] [DecidableEq I] [Fintype O]

omit [Fintype O] [Fintype I] in
theorem component_zero (T : (I → Mode) → O → ℝ) (o : O) (F : Finset I)
    (ht : ∀ E ⊆ F, T (mask (Seam.active I) E) o = 0) : paths T (Seam.active I) F o = 0 := by
  refine subdraw_unique (fun E => paths T (Seam.active I) E o) (fun _ => 0) F ?_
  intro S hS
  rw [← Finset.sum_apply, paths, subdraws, ht S hS, sum_const_zero]

theorem component_bound (T : (I → Mode) → O → ℝ) (o : O)
    (bad : Finset I → Prop) [DecidablePred bad]
    (he : ∀ F, ¬bad F → ∀ E ⊆ F, T (mask (Seam.active I) E) o = 0) :
    T (Seam.active I) o ≤ (variation O).size (∑ F with bad F, paths T (Seam.active I) F) := by
  have hh : T (Seam.active I) o = (∑ F with bad F, paths T (Seam.active I) F) o := by
    have hu : (∑ F, paths T (Seam.active I) F) = T (Seam.active I) := by
      simpa [inclusive] using total T (Seam.active I)
    have hz : (∑ F with ¬bad F, paths T (Seam.active I) F) o = 0 := by
      rw [Finset.sum_apply]
      exact sum_eq_zero fun F hF => component_zero T o F (he F (mem_filter.mp hF).2)
    rw [← sum_filter_add_sum_filter_not univ bad] at hu
    exact (congrFun hu o).symm.trans (by rw [Pi.add_apply, hz, add_zero])
  rw [hh]
  exact (le_abs_self _).trans (single_le_sum (f := fun z =>
    |(∑ F with bad F, paths T (Seam.active I) F) z|) (fun _ _ => abs_nonneg _) (mem_univ o))

variable {δ ρ : ℝ} [Fintype J]

theorem Family.measured (f : Family I J) (good : ∀ i, Charge (f.event i) δ ρ)
    (hδ : 0 ≤ δ) (hr : 0 ≤ ρ) (M : (I → Mode) → O → ℝ)
    (hm : Bounded (variation O) (paths M (Seam.active I)) 1 δ)
    (T : Finset J) (o : O)
    (he : ∀ F, ¬ T ⊆ f.flags F → ∀ E ⊆ F, M (mask (Seam.active I) E) o = 0) :
    M (Seam.active I) o ≤ ρ ^ T.card := by
  classical
  have hp := f.parallel good hδ hr zero_le_one hm T
  rw [push_sum, mul_one] at hp
  exact (component_bound M o _ he).trans hp

end

/-!
## Marginalizing the entire physical draw including its side record
-/

section

open SignedClock PhysicalClock

variable {N Ω : Type} [Fintype N] [DecidableEq N] [Fintype Ω] [Fintype O]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] {δ ρ : ℝ}

theorem point_le (y : O → ℝ) (hy : IsProbDist y) (o : O) : y o ≤ 1 :=
  (single_le_sum (f := y) (fun i _ => hy.nonneg i) (mem_univ o)).trans_eq hy.sum_eq_one

omit [Fintype I] [DecidableEq J] in
theorem Family.actual [Finite I] (f : Family I J) (good : ∀ i, Charge (f.event i) δ ρ)
    (hδ : 0 ≤ δ) (hr : 0 ≤ ρ) (law : FaultRecordLaw N Ω)
    (owner : N → I) (hb : ∀ i, ∑ j with owner j = i, law.rates j ≤ δ)
    (out : Finset N × Ω → O → ℝ) (hd : ∀ y, IsProbDist (out y))
    (T : Finset J) (o : O)
    (he : ∀ y, ¬ T ⊆ f.flags (y.1.image owner) → out y o = 0) :
    mix law out o ≤ ρ ^ T.card := by
  classical
  let _ := Fintype.ofFinite I
  let p := law.pushLaw (fun F _ => F.image owner) (fun _ => δ) (Draw.push law owner hb)
  have hp := f.parallel good hδ hr zero_le_one (Seam.marginal_bound p (fun _ => le_rfl)) T
  rw [push_sum, mul_one] at hp
  refine le_trans ?_ ((le_abs_self _).trans hp)
  change _ ≤ ∑ S with T ⊆ f.flags S, ∑ o', law.pushJoint (fun F _ => F.image owner) S o'
  rw [← sum_pairs law (fun F => F.image owner) (fun S => T ⊆ f.flags S), sum_filter]
  refine sum_le_sum fun y _ => ?_
  split
  · exact mul_le_of_le_one_right (law.joint_nonneg _ _) (point_le _ (hd y) o)
  rename_i h
  rw [he y h, mul_zero]

omit [Fintype I] in
theorem injective_rate (law : FaultRecordLaw N Ω) (e : N ↪ I)
    (hδ : 0 ≤ δ) (h : ∀ i, law.rates i ≤ δ) (j : I) :
    ∑ i with e i = j, law.rates i ≤ δ := by
  by_cases hj : ∃ i, e i = j
  · obtain ⟨i, rfl⟩ := hj
    simpa [sum_filter, e.injective.eq_iff] using h i
  push Not at hj
  simpa [hj] using hδ

end

/-!
## Observed wrong-symbol probabilities on actual noisy rows
-/

section

open SignedClock PhysicalClock Entrance SupportedChannel

variable {δ : ℝ}

namespace Relay

variable (z : Relay x t) (S : Ports) [Nonempty S]

def rows : Rows (alphabet x) (S × z.names) (grid z.pins S) S :=
  (z.net S).timeline (z.timed_net S)

theorem ordered : Reorders (z.net S) (z.rows S).net :=
  (z.net S).timeline_spec _

theorem stochastic (hz : Charge z.bad δ (128 * δ)) (hδ : 0 ≤ δ)
    (b : Wire S Q) (T : Finset S) {Ω : Type} [Fintype Ω]
    (law : FaultRecordLaw (z.rows S).net.Live Ω) (hb : ∀ i, law.rates i ≤ δ)
    (d : ∀ F, Ω → (z.rows S).Strategy F) :
    IsProbDist ((z.rows S).law (z.coding S b) (wrong b T) law d) ∧
    (z.rows S).law (z.coding S b) (wrong b T) law d true ≤ (128 * δ) ^ T.card := by
  let r := z.rows S
  let out (y : Finset r.net.Live × Ω) := born (wrong b T)
    ((d y.1 y.2).channel.map (density (z.coding S b)))
  have hd (y) : IsProbDist (out y) := by
    refine born_dist _ (KrausFamily.map_posSemidef _ (density_psd _)) ?_
    rw [KrausFamily.trace_map (d y.1 y.2).channel_tp, density_trace, Complex.one_re]
  refine ⟨mix_isProbDist law out hd,
    (z.tests S).actual (fun _ => hz) hδ (by positivity) law r.ledger
      (injective_rate law r.ledger hδ hb) out hd T true ?_⟩
  intro y hy
  rw [← map_eq_image] at hy
  exact z.report S b (fun _ hi => of_decide_eq_true hi) hy
    ((z.net S).response_le _ ((z.ordered S).response _ (d y.1 y.2).channel_mem))

end Relay

end

/-!
## Measured memory bound for local channels close in diamond norm
-/

section

open SignedClock Entrance SupportedChannel

variable {δ : ℝ}

namespace Relay

variable (z : Relay x t) (S : Ports) [Nonempty S]

theorem coherent (hz : Charge z.bad δ (128 * δ)) (hδ : 0 ≤ δ)
    (b : Wire S Q) (T : Finset S) (d : Hardware (alphabet x) (S × z.names)) (hd : d.Close δ) :
    let M := density (z.coding S b)
    IsProbDist ((z.rows S).net.noisy d M (wrong b T)) ∧
    (z.rows S).net.noisy d M (wrong b T) true ≤ (128 * δ) ^ T.card := by
  intro M
  have hp := density_psd (z.coding S b)
  have he : M.trace.re = 1 := by rw [density_trace, Complex.one_re]
  refine ⟨Net.noisy_dist _ d hp he _, ?_⟩
  have hr : rectangularTraceNorm M = 1 := by
    rw [rectangularTraceNorm_eq_re_trace_of_posSemidef hp, he]
  let X := (z.net S).reports d M (wrong b T)
  have hi := Net.inclusive_bound _ (z.once_net S) d hd hδ M (wrong b T)
  rw [hr] at hi
  have hu : enabled (Seam.active (S × z.names)) = fun _ => true := by
    funext j
    simp [enabled, Seam.active]
  rw [Net.noisy, (z.ordered S).run d, ← hu]
  refine (z.tests S).measured (fun _ => hz) hδ (by positivity) X hi T true ?_
  intro F hF E hE
  have hh : Hits F (enabled (mask (Seam.active _) E)) := by
    intro i hi
    by_contra hn
    simp [enabled, mask, show i ∉ E from fun he => hn (hE he)] at hi
  exact z.report S b hh hF (cross_pull _ ((z.net S).run_mem _ d))

end Relay

end

/-!
## Charging a last use together with the preceding memory
-/

section

variable {δ : ℝ}

theorem one_charge (δ : ℝ) : Charge (Finset.Nonempty (α := Unit)) δ δ := by
  intro V _ g W b _ hw
  have he (F : Finset Unit) : F.Nonempty ↔ ({()} : Finset Unit) ⊆ F := by
    rw [singleton_subset_iff]
    exact ⟨fun ⟨u, hu⟩ => hu, fun h => ⟨(), h⟩⟩
  simp_rw [he]
  simpa only [card_singleton, pow_one] using hw {()}

namespace Relay

variable (z : Relay x t)

def alarm (F : Finset (z.names ⊕ Unit)) := z.bad F.toLeft ∨ F.toRight.Nonempty

theorem alarm_charge (hz : Charge z.bad δ (128 * δ)) (hδ : 0 ≤ δ) (hu : δ ≤ ceiling) :
    Charge z.alarm δ (256 * δ) := by
  apply Charge.raise (hz.join (one_charge δ) hδ hδ)
  have he := (mul_le_mul_of_nonneg_left hu (by norm_num : (0 : ℝ) ≤ 64)).trans ceiling_le
  nlinarith [mul_le_mul_of_nonneg_left he hδ]

theorem clear {F : Finset (z.names ⊕ Unit)} (hF : ¬z.alarm F) :
    ¬ z.bad F.toLeft ∧ Sum.inr () ∉ F :=
  ⟨(not_or.mp hF).1, fun hj => (not_or.mp hF).2 ⟨(), mem_toRight.mpr hj⟩⟩

end Relay

end

/-!
## A physical memory of prescribed positive duration for raw classical controls
-/

section

open SignedClock Entrance

/-- All choices of the circuit precede the word, the tested positions
and both noise models. The two probabilities are for the observed
event that every tested output is wrong. -/
theorem stored_symbols (x : Q) (t : ℕ) (ht : 0 < t) :
    ∃ z : Relay x t, ∀ (S : Ports) [Nonempty S],
      let r := z.rows S
      r.net.events.Nodup ∧ r.net.Timed ∧ r.net.ticks = t ∧
      r.net.space ≤ Fintype.card S * allowance t ∧
      r.net.events.length ≤ Fintype.card S * allowance t ∧
      Fintype.card (grid z.pins S) ≤ Fintype.card S * allowance t ∧
      ∀ δ : ℝ, 0 ≤ δ → δ ≤ ceiling →
      Charge z.alarm δ (256 * δ) ∧
      ∀ (b : Wire S Q) (T : Finset S),
        let y := z.coding S b
        let f := wrong b T
        (∀ (Ω : Type) [Fintype Ω] (law : FaultRecordLaw r.net.Live Ω),
          (∀ i, law.rates i ≤ δ) → ∀ d, IsProbDist (r.law y f law d) ∧
          r.law y f law d true ≤ (128 * δ) ^ T.card) ∧
        ∀ d, Hardware.Close d δ → IsProbDist (r.net.noisy d (density y) f) ∧
          r.net.noisy d (density y) f true ≤ (128 * δ) ^ T.card := by
  obtain ⟨p⟩ := plan_at t ht
  let z := p.relay x
  refine ⟨z, ?_⟩
  intro S _ r
  have hr := z.ordered S
  refine ⟨hr.events.nodup_iff.mp (z.once_net S), hr.timed (z.timed_net S),
    hr.ticks.symm.trans (z.clock_net S), hr.space.trans (z.width_net S),
    hr.events.length_eq.symm.trans_le (z.volume_net S), ?_, ?_⟩
  · change Fintype.card (z.pins × S) ≤ _
    rw [Fintype.card_prod, mul_comm]
    exact Nat.mul_le_mul_left _ z.copies
  intro δ hδ hu
  have hz := p.stable x hδ hu
  exact ⟨z.alarm_charge hz hδ hu, fun b T => ⟨fun _ _ _ hb =>
    z.stochastic S hz hδ b T _ hb, z.coherent S hz hδ b T⟩⟩

end

end Stored

end

end FTQCLean.AharonovBenOr.Network.ComputationCode
