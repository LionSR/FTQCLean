/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.Matching.BlossomImpl.State

/-!
# Edmonds' algorithm with explicit data structures: events and the weight adjustment

Step 6 and Subroutine 17.4 of Gottesman's Algorithm 17.6 (*Surviving as a Quantum Computer in a
Classical World*, 2026 draft, §17.2.2). The four events are detected by scans of the vertices
that read the slack arrays (`Edmonds.Blossom.Impl.find1` to `find4`); when none occurs, the step
`Δ` is the least of the values read from the same arrays (`Edmonds.Blossom.Impl.adjDelta`), and
`Edmonds.Blossom.Impl.adjust` moves the weights. `Edmonds.Blossom.Impl.adjust_spec` proves that
this is the step `Edmonds.Blossom.Step.adjust` and keeps the invariants: the slacks of the edges
recorded in the arrays all move by the same amount, so the arrays stay valid.
-/

namespace Edmonds

namespace Blossom

namespace Impl

open Finset

variable {V : Type} [DecidableEq V] (E : Finset (Sym2 V)) (w : Sym2 V → ℚ) (vs : List V)

/-- The least of two optional values (one comparison). -/
def omin (o q : Option ℚ) : Option ℚ := ominStep (fun _ : Unit => q) o ()

/-- The value of `Δ₁` read at a vertex: its weight, if it is outer. -/
def dOuter (c : Conc V) (v : V) : Option ℚ := if c.top v ∈ c.O then some (c.x v) else none

/-- The value of `Δ₂` read at a vertex: the least slack of an edge from an outer vertex, if it is
unlabelled. -/
def dFree (c : Conc V) (v : V) : Option ℚ :=
  if c.top v ∉ c.O ∧ c.top v ∉ c.I then (c.best2 v).map fun u => c.slk w u v else none

/-- The value of `Δ₃` read at a vertex: half the least slack of an edge from its node to another
outer node, if it is outer. -/
def dPair (c : Conc V) (v : V) : Option ℚ :=
  if c.top v ∈ c.O then (c.best3 (c.top v)).map fun p => c.slk w p.1 p.2 / 2 else none

/-- The value of `Δ₄` read at a vertex: half the weight of its node, if that is an inner
blossom. -/
def dInner (c : Conc V) (v : V) : Option ℚ :=
  if c.top v ∈ c.I ∧ c.top v ∈ c.Ω then some (c.z (c.top v) / 2) else none

/-- The four values read at a vertex, combined. -/
def dAll (c : Conc V) (v : V) : Option ℚ :=
  omin (omin (dOuter c v) (dFree w c v)) (omin (dPair w c v) (dInner c v))

/-- The step `Δ` of Subroutine 17.4: one scan of the vertices. -/
def adjDelta (c : Conc V) : ℚ := (lmin vs (dAll w c) none).getD 0

/-- The weight adjustment of Subroutine 17.4: `-Δ` on outer, `+Δ` on inner vertices, `+2Δ` on
outer and `-2Δ` on inner blossoms. -/
def adjust (c : Conc V) : Conc V :=
  { c with
    x := fun v => if c.top v ∈ c.O then c.x v - adjDelta w vs c
      else if c.top v ∈ c.I then c.x v + adjDelta w vs c else c.x v
    z := fun B => if B ∈ c.O then c.z B + 2 * adjDelta w vs c
      else if B ∈ c.I then c.z B - 2 * adjDelta w vs c else c.z B }

/-- A scan for event `Δ₁`: an outer vertex other than the root with weight `0`. -/
def find1 (c : Conc V) : Option V :=
  vs.find? fun v => c.top v ∈ c.O ∧ v ≠ c.r ∧ c.x v = 0

/-- The test of event `Δ₂` at a vertex: it is unlabelled and its least-slack edge is tight. -/
def tight2 (c : Conc V) (v : V) : Bool :=
  decide (c.top v ∉ c.O ∧ c.top v ∉ c.I) && (c.best2 v).any fun u => decide (c.slk w u v = 0)

/-- A scan for event `Δ₂`. -/
def find2 (c : Conc V) : Option V := vs.find? (tight2 w c)

/-- The test of event `Δ₃` at a vertex: it is outer and the least-slack edge from its node to
another outer node is tight. -/
def tight3 (c : Conc V) (a : V) : Bool :=
  decide (c.top a ∈ c.O) && (c.best3 (c.top a)).any fun p => decide (c.slk w p.1 p.2 = 0)

/-- A scan for event `Δ₃`. -/
def find3 (c : Conc V) : Option V := vs.find? (tight3 w c)

/-- A scan for event `Δ₄`: a vertex whose node is an inner blossom of weight `0`. -/
def find4 (c : Conc V) : Option V :=
  vs.find? fun v => c.top v ∈ c.I ∧ c.top v ∈ c.Ω ∧ c.z (c.top v) = 0

section Spec

variable {E w vs}

theorem omin_spec (o q : Option ℚ) :
    (∀ m, omin o q = some m → o = some m ∨ q = some m) ∧
      (∀ p, o = some p → ∃ m, omin o q = some m ∧ m ≤ p) ∧
      ∀ p, q = some p → ∃ m, omin o q = some m ∧ m ≤ p :=
  ominStep_spec (fun _ : Unit => q) o ()

theorem dAll_some {c : Conc V} {v : V} {m : ℚ} (h : dAll w c v = some m) :
    dOuter c v = some m ∨ dFree w c v = some m ∨ dPair w c v = some m ∨ dInner c v = some m := by
  rcases (omin_spec _ _).1 m h with h | h
  · rcases (omin_spec _ _).1 m h with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · rcases (omin_spec _ _).1 m h with h | h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))

theorem dAll_le {c : Conc V} {v : V} {q : ℚ}
    (h : dOuter c v = some q ∨ dFree w c v = some q ∨ dPair w c v = some q ∨
      dInner c v = some q) : ∃ m, dAll w c v = some m ∧ m ≤ q := by
  have step : ∀ {o : Option ℚ} {p : ℚ}, (∃ m, o = some m ∧ m ≤ p) →
      ∀ o', (∃ m, omin o o' = some m ∧ m ≤ p) ∧ ∃ m, omin o' o = some m ∧ m ≤ p := by
    rintro o p ⟨m, hm, hmp⟩ o'
    obtain ⟨m1, h1, h1m⟩ := (omin_spec o o').2.1 m hm
    obtain ⟨m2, h2, h2m⟩ := (omin_spec o' o).2.2 m hm
    exact ⟨⟨m1, h1, h1m.trans hmp⟩, ⟨m2, h2, h2m.trans hmp⟩⟩
  rcases h with h | h | h | h
  · exact (step (step ⟨q, h, le_rfl⟩ _).1 _).1
  · exact (step (step ⟨q, h, le_rfl⟩ _).2 _).1
  · exact (step (step ⟨q, h, le_rfl⟩ _).1 _).2
  · exact (step (step ⟨q, h, le_rfl⟩ _).2 _).2

variable [Fintype V]

theorem cands_of_d {c : Conc V} (hR : Rel E w c) (hO : c.O.Nonempty) {a : V} {q : ℚ}
    (h : dOuter c a = some q ∨ dFree w c a = some q ∨ dPair w c a = some q ∨
      dInner c a = some q) : q ∈ cands E w c.abs := by
  classical
  have hS := hR.slack hO
  unfold cands
  rcases h with h | h | h | h
  · unfold dOuter at h
    split_ifs at h with ha
    cases h
    exact mem_union_left _ (mem_union_left _ (mem_union_left _
      (mem_image.mpr ⟨a, hR.mem_Overt.mpr ha, rfl⟩)))
  · unfold dFree at h
    split_ifs at h with ha
    obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨huE, huO⟩ := (hS.best2 a ha.1).mem hu
    have hne : c.top u ≠ c.top a := fun h' => ha.1 (h' ▸ huO)
    refine mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_image.mpr
      ⟨s(u, a), mem_filter.mpr ⟨huE, u, a, rfl, hR.mem_Overt.mpr huO,
        fun h' => ha.1 (hR.mem_Overt.mp h'), fun h' => ha.2 (hR.mem_Ivert.mp h')⟩, ?_⟩)))
    exact hR.slack_eq hne
  · unfold dPair at h
    split_ifs at h with ha
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨hpE, hp1, hp2O, hp2⟩ := (hS.best3 _ ha).mem hp
    have hne : c.top p.1 ≠ c.top p.2 := fun h' => hp2 (h'.symm.trans hp1)
    refine mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨s(p.1, p.2), mem_filter.mpr
      ⟨hpE, p.1, p.2, rfl, hR.mem_Overt.mpr (hp1 ▸ ha), hR.mem_Overt.mpr hp2O,
        fun X hX h1 h2 => hne ((hR.top_eq hX h1).trans (hR.top_eq hX h2).symm)⟩, ?_⟩))
    rw [hR.slack_eq hne]
  · unfold dInner at h
    split_ifs at h with ha
    cases h
    exact mem_union_right _ (mem_image.mpr ⟨c.top a, mem_filter.mpr ha, rfl⟩)

theorem d_of_cands {c : Conc V} (hR : Rel E w c) (hO : c.O.Nonempty) {q : ℚ}
    (hq : q ∈ cands E w c.abs) :
    ∃ a q', (dOuter c a = some q' ∨ dFree w c a = some q' ∨ dPair w c a = some q' ∨
      dInner c a = some q') ∧ q' ≤ q := by
  classical
  have hS := hR.slack hO
  unfold cands at hq
  rcases mem_union.mp hq with hq | hq
  · rcases mem_union.mp hq with hq | hq
    · rcases mem_union.mp hq with hq | hq
      · obtain ⟨v, hv, rfl⟩ := mem_image.mp hq
        refine ⟨v, c.x v, Or.inl ?_, le_rfl⟩
        unfold dOuter; rw [ite_eq_left (hR.mem_Overt.mp hv)]
      · obtain ⟨e, he, rfl⟩ := mem_image.mp hq
        obtain ⟨heE, a, b, rfl, ha, hbO, hbI⟩ := mem_filter.mp he
        have hbO' : c.top b ∉ c.O := fun h => hbO (hR.mem_Overt.mpr h)
        have hbI' : c.top b ∉ c.I := fun h => hbI (hR.mem_Ivert.mpr h)
        have haO := hR.mem_Overt.mp ha
        have hne : c.top a ≠ c.top b := fun h => hbO' (h ▸ haO)
        have hP : s(a, b) ∈ E ∧ c.top a ∈ c.O := ⟨heE, haO⟩
        obtain ⟨u, hu⟩ := (hS.best2 b hbO').isSome hP
        refine ⟨b, c.slk w u b, Or.inr (Or.inl ?_), ?_⟩
        · unfold dFree; rw [ite_eq_left ⟨hbO', hbI'⟩, hu]; rfl
        · rw [hR.slack_eq hne]; exact (hS.best2 b hbO').le hu hP
    · obtain ⟨e, he, rfl⟩ := mem_image.mp hq
      obtain ⟨heE, a, b, rfl, ha, hb, hab⟩ := mem_filter.mp he
      have haO := hR.mem_Overt.mp ha
      have hne : c.top b ≠ c.top a := fun h =>
        hab _ (hR.top_mem_S a) (hR.mem_top a) (h ▸ hR.mem_top b)
      have hP : s((a, b).1, (a, b).2) ∈ E ∧ c.top (a, b).1 = c.top a ∧ c.top (a, b).2 ∈ c.O ∧
          c.top (a, b).2 ≠ c.top a := ⟨heE, rfl, hR.mem_Overt.mp hb, hne⟩
      obtain ⟨p, hp⟩ := (hS.best3 _ haO).isSome hP
      refine ⟨a, c.slk w p.1 p.2 / 2, Or.inr (Or.inr (Or.inl ?_)), ?_⟩
      · unfold dPair; rw [ite_eq_left haO, hp]; rfl
      · rw [hR.slack_eq (Ne.symm hne)]
        have := (hS.best3 _ haO).le hp hP
        simp only at this
        linarith
  · obtain ⟨B, hB, rfl⟩ := mem_image.mp hq
    obtain ⟨hBI, hBΩ⟩ := mem_filter.mp hB
    have wf : WF E (Tight w c.abs) c.Ω c.cyc := hR.inv.wf
    obtain ⟨v, hv⟩ := wf.node_nonempty (Or.inl hBΩ)
    have htv : c.top v = B := hR.top_eq (hR.inv.I_sub hBI) hv
    refine ⟨v, c.z B / 2, Or.inr (Or.inr (Or.inr ?_)), le_rfl⟩
    unfold dInner; rw [htv, ite_eq_left ⟨hBI, hBΩ⟩]

/-- Under the invariants and an admissible tree, the scan `adjDelta` computes the step `Δ` of
Subroutine 17.4. -/
theorem adjDelta_eq (hvs : ∀ v, v ∈ vs) {c : Conc V} (hR : Rel E w c) (hr : c.top c.r ∈ c.O)
    (hxr : 0 < c.x c.r) : adjDelta w vs c = delta E w c.abs := by
  have hv := hR.valid hr hxr
  have hO : c.O.Nonempty := ⟨_, hr⟩
  obtain ⟨h1, -, h3⟩ := lmin_spec vs (dAll w c) none
  have hr1 : dOuter c c.r = some (c.x c.r) := by unfold dOuter; rw [ite_eq_left hr]
  obtain ⟨q0, hq0, -⟩ := dAll_le (w := w) (Or.inl hr1)
  obtain ⟨m, hm, -⟩ := h3 c.r (hvs _) q0 hq0
  have hmc : m ∈ cands E w c.abs := by
    rcases h1 m hm with h | ⟨a, -, ha⟩
    · cases h
    · exact cands_of_d hR hO (dAll_some ha)
  have hmle : ∀ q ∈ cands E w c.abs, m ≤ q := by
    intro q hq
    obtain ⟨a, q', ha, hq'⟩ := d_of_cands hR hO hq
    obtain ⟨m', hm', hm'q⟩ := dAll_le ha
    obtain ⟨m'', hm'', hle⟩ := h3 a (hvs a) m' hm'
    rw [hm] at hm''
    cases hm''
    linarith
  unfold adjDelta
  rw [hm, Option.getD_some]
  exact le_antisymm (hmle _ (delta_mem hv)) (delta_le hv hmc)

/-- The weight adjustment represents `Edmonds.Blossom.adjusted`. -/
theorem adjust_abs (hvs : ∀ v, v ∈ vs) {c : Conc V} (hR : Rel E w c) (hr : c.top c.r ∈ c.O)
    (hxr : 0 < c.x c.r) : (adjust w vs c).abs = adjusted E w c.abs := by
  have hΔ := adjDelta_eq hvs hR hr hxr
  unfold adjusted
  change State.mk _ _ _ _ _ _ _ _ _ = State.mk _ _ _ _ _ _ _ _ _
  congr 1
  · funext v
    change (adjust w vs c).x v = c.x v + dx E w c.abs v
    simp only [adjust, dx]
    rw [hΔ]
    by_cases hO : c.top v ∈ c.O
    · rw [ite_eq_left hO, ite_eq_left (hR.mem_Overt.mpr hO)]; ring
    · rw [ite_eq_right hO, ite_eq_right fun h => hO (hR.mem_Overt.mp h)]
      by_cases hI : c.top v ∈ c.I
      · rw [ite_eq_left hI, ite_eq_left (hR.mem_Ivert.mpr hI)]
      · rw [ite_eq_right hI, ite_eq_right fun h => hI (hR.mem_Ivert.mp h)]; ring
  · funext B
    change (if B ∈ c.O then c.z B + 2 * adjDelta w vs c else if B ∈ c.I then
      c.z B - 2 * adjDelta w vs c else c.z B) = c.z B + (if B ∈ c.O then 2 * delta E w c.abs
      else if B ∈ c.I then -(2 * delta E w c.abs) else 0)
    rw [hΔ]
    split_ifs <;> ring

set_option linter.longDeclaration false in
/-- **The weight adjustment.** On a state with the invariants and an admissible tree in which no
event occurs, the arrays after `adjust` represent the step `Edmonds.Blossom.Step.adjust` and keep
the invariants. -/
theorem adjust_spec (hE : Loopless E) (hvs : ∀ v, v ∈ vs) {c : Conc V} (hR : Rel E w c)
    (hr : c.top c.r ∈ c.O) (hxr : 0 < c.x c.r) (h1 : ¬ Ev1 c.abs) (h2 : ¬ Ev2 E w c.abs)
    (h3 : ¬ Ev3 E w c.abs) (h4 : ¬ Ev4 c.abs) :
    Rel E w (adjust w vs c) ∧ Step E w c.abs (adjust w vs c).abs := by
  have hv := hR.valid hr hxr
  have hO : c.O.Nonempty := ⟨_, hr⟩
  have hS := hR.slack hO
  obtain ⟨rk, hT⟩ := hR.tree hO
  have hstep : Step E w c.abs (adjust w vs c).abs := by
    rw [adjust_abs hvs hR hr hxr]; exact Step.adjust hv h1 h2 h3 h4
  set Δ := adjDelta w vs c with hΔdef
  have hxO : ∀ v, c.top v ∈ c.O → (adjust w vs c).x v = c.x v - Δ := fun v h => by
    simp only [adjust]; rw [ite_eq_left h]
  have hxI : ∀ v, c.top v ∈ c.I → (adjust w vs c).x v = c.x v + Δ := fun v h => by
    simp only [adjust]
    rw [ite_eq_right (show c.top v ∉ c.O from fun h' => hR.inv.OI _ h' h), ite_eq_left h]
  have hslk : ∀ u v, c.top u ∈ c.O →
      (adjust w vs c).slk w u v = c.slk w u v - Δ + ((adjust w vs c).x v - c.x v) := by
    intro u v hu
    simp only [Conc.slk]; rw [hxO u hu]; ring
  have hO' : (adjust w vs c).O = c.O := rfl
  have htop' : ∀ v, (adjust w vs c).top v = c.top v := fun _ => rfl
  refine ⟨⟨hstep.inv hE hR.inv, hR.mate_symm, ⟨hR.stack.mem, hR.stack.chain⟩,
    fun _ => ⟨rk, ?_⟩, fun _ => ?_⟩, hstep⟩
  · refine ⟨hT.root, hT.mem, hT.lab, hT.rank, hT.edge, fun X hX hXr => ?_, hT.outer, hT.inner⟩
    have ht := hT.tight X hX hXr
    change (adjust w vs c).x (c.par X).1 + (adjust w vs c).x (c.par X).2 =
      w s((c.par X).1, (c.par X).2)
    have h2X : c.top (c.par X).2 = X := hR.top_eq (hX.elim (fun h => hR.inv.O_sub h)
      fun h => hR.inv.I_sub h) (hT.mem X hX hXr)
    rcases hX with hX | hX
    · rw [hxI _ (hT.outer X hX hXr).1, hxO _ (by rw [h2X]; exact hX)]; linarith
    · rw [hxO _ (hT.inner X hX).1, hxI _ (by rw [h2X]; exact hX)]; linarith
  · refine ⟨fun v hv => ?_, fun X hX v hv hvX => ?_, fun X hX => ?_⟩
    · refine (hS.best2 v hv).shift ((adjust w vs c).x v - c.x v - Δ) fun u hu => ?_
      rw [hslk u v hu.2]; ring
    · refine (hS.row X hX v hv hvX).shift (-(2 * Δ)) fun a ha => ?_
      rw [hslk a v (by rw [ha.2]; exact hX), hxO v hv]; ring
    · refine (hS.best3 X hX).shift (-(2 * Δ)) fun p hp => ?_
      rw [hslk p.1 p.2 (by rw [hp.2.1]; exact hX), hxO p.2 hp.2.2.1]; ring

theorem no_ev1 (hvs : ∀ v, v ∈ vs) {c : Conc V} (hR : Rel E w c) (h : find1 vs c = none) :
    ¬ Ev1 c.abs := by
  rintro ⟨v, hvO, hvr, hx⟩
  exact List.find?_eq_none.mp h v (hvs v) (decide_eq_true ⟨hR.mem_Overt.mp hvO, hvr, hx⟩)

theorem no_ev2 (hvs : ∀ v, v ∈ vs) {c : Conc V} (hR : Rel E w c) (hO : c.O.Nonempty)
    (h : find2 w vs c = none) : ¬ Ev2 E w c.abs := by
  rintro ⟨a, b, hab, ha, hbO, hbI, ht⟩
  have hS := hR.slack hO
  have hbO' : c.top b ∉ c.O := fun h => hbO (hR.mem_Overt.mpr h)
  have hbI' : c.top b ∉ c.I := fun h => hbI (hR.mem_Ivert.mpr h)
  have haO := hR.mem_Overt.mp ha
  have hne : c.top a ≠ c.top b := fun h => hbO' (h ▸ haO)
  have hs0 := (hR.tight_iff hne).mp ht
  have hP : s(a, b) ∈ E ∧ c.top a ∈ c.O := ⟨hab, haO⟩
  obtain ⟨u, hu⟩ := (hS.best2 b hbO').isSome hP
  have hle := (hS.best2 b hbO').le hu hP
  obtain ⟨huE, huO⟩ := (hS.best2 b hbO').mem hu
  have hnn := hR.slk_nonneg huE fun h => hbO' (h ▸ huO)
  apply List.find?_eq_none.mp h b (hvs b)
  simp only [tight2, hu, Option.any_some, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨hbO', hbI'⟩, by linarith⟩

theorem no_ev3 (hvs : ∀ v, v ∈ vs) {c : Conc V} (hR : Rel E w c) (hO : c.O.Nonempty)
    (h : find3 w vs c = none) : ¬ Ev3 E w c.abs := by
  rintro ⟨a, b, hab, ha, hb, hsep, ht⟩
  have hS := hR.slack hO
  have haO := hR.mem_Overt.mp ha
  have hne : c.top b ≠ c.top a := fun h =>
    hsep _ (hR.top_mem_S a) (hR.mem_top a) (h ▸ hR.mem_top b)
  have hs0 := (hR.tight_iff (Ne.symm hne)).mp ht
  have hP : s((a, b).1, (a, b).2) ∈ E ∧ c.top (a, b).1 = c.top a ∧ c.top (a, b).2 ∈ c.O ∧
      c.top (a, b).2 ≠ c.top a := ⟨hab, rfl, hR.mem_Overt.mp hb, hne⟩
  obtain ⟨p, hp⟩ := (hS.best3 _ haO).isSome hP
  have hle : c.slk w p.1 p.2 ≤ c.slk w a b := (hS.best3 _ haO).le hp hP
  obtain ⟨hpE, hp1, hp2O, hp2⟩ := (hS.best3 _ haO).mem hp
  have hnn := hR.slk_nonneg hpE fun h => hp2 (h.symm.trans hp1)
  apply List.find?_eq_none.mp h a (hvs a)
  simp only [tight3, hp, Option.any_some, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨haO, by linarith⟩

theorem no_ev4 (hvs : ∀ v, v ∈ vs) {c : Conc V} (hR : Rel E w c) (h : find4 vs c = none) :
    ¬ Ev4 c.abs := by
  rintro ⟨B, hBI, hBΩ, hz⟩
  have wf : WF E (Tight w c.abs) c.Ω c.cyc := hR.inv.wf
  obtain ⟨v, hv⟩ := wf.node_nonempty (Or.inl hBΩ)
  have htv : c.top v = B := hR.top_eq (hR.inv.I_sub hBI) hv
  exact List.find?_eq_none.mp h v (hvs v) (decide_eq_true ⟨htv ▸ hBI, htv ▸ hBΩ, htv ▸ hz⟩)

end Spec

/-! ### The scans and the weight adjustment with their operation counts -/

section Costed

open Costed

/-- `dOuter` with its operation count. -/
def dOuterC (c : Conc V) (v : V) : Costed (Option ℚ) := do
  let t ← op (c.top v)
  let bO ← op (decide (t ∈ c.O))
  if bO then do
    let x ← op (c.x v)
    pure (some x)
  else pure none

/-- `dFree` with its operation count. -/
def dFreeC (c : Conc V) (v : V) : Costed (Option ℚ) := do
  let t ← op (c.top v)
  let bO ← op (decide (t ∈ c.O))
  let bI ← op (decide (t ∈ c.I))
  if !bO && !bI then do
    let o ← op (c.best2 v)
    match o with
    | none => pure none
    | some u => do
      let q ← c.slkC w u v
      pure (some q)
  else pure none

/-- `dPair` with its operation count. -/
def dPairC (c : Conc V) (v : V) : Costed (Option ℚ) := do
  let t ← op (c.top v)
  let bO ← op (decide (t ∈ c.O))
  if bO then do
    let o ← op (c.best3 t)
    match o with
    | none => pure none
    | some p => do
      let q ← c.slkC w p.1 p.2
      let h ← op (q / 2)
      pure (some h)
  else pure none

/-- `dInner` with its operation count. -/
def dInnerC (c : Conc V) (v : V) : Costed (Option ℚ) := do
  let t ← op (c.top v)
  let bI ← op (decide (t ∈ c.I))
  let bΩ ← op (decide (t ∈ c.Ω))
  if bI && bΩ then do
    let z ← op (c.z t)
    let h ← op (z / 2)
    pure (some h)
  else pure none

/-- `dAll` with its operation count: the four values and three comparisons. -/
def dAllC (c : Conc V) (v : V) : Costed (Option ℚ) := do
  let d1 ← dOuterC c v
  let d2 ← dFreeC w c v
  let d3 ← dPairC w c v
  let d4 ← dInnerC c v
  let e1 ← op (omin d1 d2)
  let e2 ← op (omin d3 d4)
  op (omin e1 e2)

/-- `adjDelta` with its operation count: one pass over the vertices. -/
def adjDeltaC (c : Conc V) : Costed ℚ := do
  let o ← lminC vs (dAllC w c) none
  op (o.getD 0)

/-- The new weight of a vertex. -/
def adjXC (c : Conc V) (Δ : ℚ) (v : V) : Costed ℚ := do
  let t ← op (c.top v)
  let bO ← op (decide (t ∈ c.O))
  let x ← op (c.x v)
  if bO then op (x - Δ) else do
    let bI ← op (decide (t ∈ c.I))
    if bI then op (x + Δ) else pure x

/-- `adjust` with its operation count: `adjDeltaC`, the new vertex weights in one pass, and the
new weights of the labelled nodes. -/
def adjustC (c : Conc V) : Costed (Conc V) := do
  let Δ ← adjDeltaC w vs c
  let d ← op (2 * Δ)
  let x' ← tab vs (adjXC c Δ)
  let z1 ← patch c.I (fun B => op (c.z B - d)) c.z
  let z' ← patch c.O (fun B => op (c.z B + d)) z1
  pure { c with x := x', z := z' }

theorem dOuterC_val (c : Conc V) (v : V) : (dOuterC c v).val = dOuter c v := by
  by_cases h : c.top v ∈ c.O <;> simp [dOuterC, dOuter, h]

theorem dFreeC_val (c : Conc V) (v : V) : (dFreeC w c v).val = dFree w c v := by
  by_cases h1 : c.top v ∈ c.O <;> by_cases h2 : c.top v ∈ c.I
  · simp [dFreeC, dFree, h1, h2]
  · simp [dFreeC, dFree, h1, h2]
  · simp [dFreeC, dFree, h1, h2]
  · cases h : c.best2 v <;> simp [dFreeC, dFree, h1, h2, h]

theorem dPairC_val (c : Conc V) (v : V) : (dPairC w c v).val = dPair w c v := by
  by_cases h1 : c.top v ∈ c.O
  · cases h : c.best3 (c.top v) <;> simp [dPairC, dPair, h1, h]
  · simp [dPairC, dPair, h1]

theorem dInnerC_val (c : Conc V) (v : V) : (dInnerC c v).val = dInner c v := by
  by_cases h1 : c.top v ∈ c.I <;> by_cases h2 : c.top v ∈ c.Ω <;>
    simp [dInnerC, dInner, h1, h2]

theorem dAllC_val (c : Conc V) (v : V) : (dAllC w c v).val = dAll w c v := by
  simp [dAllC, dAll, dOuterC_val, dFreeC_val, dPairC_val, dInnerC_val]

theorem adjDeltaC_val (c : Conc V) : (adjDeltaC w vs c).val = adjDelta w vs c := by
  simp only [adjDeltaC, bind_val, op_val, lminC_val, dAllC_val, adjDelta]

theorem adjustC_val (c : Conc V) : (adjustC w vs c).val = adjust w vs c := by
  simp only [adjustC, bind_val, op_val, pure_val, tab_val, patch_val, adjDeltaC_val, adjust]
  congr 1
  · funext v
    by_cases h1 : c.top v ∈ c.O
    · simp [adjXC, h1]
    · by_cases h2 : c.top v ∈ c.I <;> simp [adjXC, h1, h2]

theorem dAllC_cost_le (c : Conc V) (v : V) : (dAllC w c v).cost ≤ 29 := by
  have h1 : (dOuterC c v).cost ≤ 3 := by
    simp only [dOuterC, bind_cost, op_cost]; split <;> simp
  have h2 : (dFreeC w c v).cost ≤ 9 := by
    simp only [dFreeC, bind_cost, op_cost]
    split
    · simp only [bind_cost, op_cost]
      split <;> simp
    · simp
  have h3 : (dPairC w c v).cost ≤ 9 := by
    simp only [dPairC, bind_cost, op_cost]
    split
    · simp only [bind_cost, op_cost]
      split <;> simp
    · simp
  have h4 : (dInnerC c v).cost ≤ 5 := by
    simp only [dInnerC, bind_cost, op_cost]; split <;> simp
  simp only [dAllC, bind_cost, op_cost]
  omega

theorem adjDeltaC_cost_le (c : Conc V) : (adjDeltaC w vs c).cost ≤ 31 * vs.length + 1 := by
  have := lminC_cost_le vs (dAllC w c) none (k := 29) fun v _ => dAllC_cost_le w c v
  simp only [adjDeltaC, bind_cost, op_cost]
  omega

theorem adjustC_cost_le [Fintype V] {E : Finset (Sym2 V)} (hvs : ∀ v, v ∈ vs) {c : Conc V}
    (hR : Rel E w c) : (adjustC w vs c).cost ≤ 44 * vs.length + 2 := by
  have hO := hR.card_O_le hvs
  have hI : c.I.card ≤ vs.length :=
    (card_le_card hR.inv.I_sub).trans (hR.inv.card_S_le.trans (card_le_length hvs))
  have e1 := adjDeltaC_cost_le w vs c
  have e2 := tab_cost_le vs (adjXC c (adjDeltaC w vs c).val) (k := 5) fun v _ => by
    simp only [adjXC, bind_cost, op_cost]
    split
    · simp
    · simp only [bind_cost, op_cost]
      split <;> simp
  have e3 := patch_cost_le c.I (fun B => op (c.z B - 2 * (adjDeltaC w vs c).val)) c.z (k := 1)
    fun _ _ => le_refl 1
  have e4 := patch_cost_le c.O (fun B => op (c.z B + 2 * (adjDeltaC w vs c).val))
    (patch c.I (fun B => op (c.z B - 2 * (adjDeltaC w vs c).val)) c.z).val (k := 1)
    fun _ _ => le_refl 1
  simp only [adjustC, bind_cost, op_cost, op_val, pure_cost]
  omega

/-- The test of `find1` at a vertex. -/
def test1C (c : Conc V) (v : V) : Costed Bool := do
  let t ← op (c.top v)
  let bO ← op (decide (t ∈ c.O))
  let br ← op (decide (v ≠ c.r))
  let x ← op (c.x v)
  let b0 ← op (decide (x = 0))
  op (bO && br && b0)

/-- `tight2` with its operation count. -/
def tight2C (c : Conc V) (v : V) : Costed Bool := do
  let t ← op (c.top v)
  let bO ← op (decide (t ∈ c.O))
  let bI ← op (decide (t ∈ c.I))
  if !bO && !bI then do
    let o ← op (c.best2 v)
    match o with
    | none => pure false
    | some u => do
      let q ← c.slkC w u v
      op (decide (q = 0))
  else pure false

/-- `tight3` with its operation count. -/
def tight3C (c : Conc V) (a : V) : Costed Bool := do
  let t ← op (c.top a)
  let bO ← op (decide (t ∈ c.O))
  if bO then do
    let o ← op (c.best3 t)
    match o with
    | none => pure false
    | some p => do
      let q ← c.slkC w p.1 p.2
      op (decide (q = 0))
  else pure false

/-- The test of `find4` at a vertex. -/
def test4C (c : Conc V) (v : V) : Costed Bool := do
  let t ← op (c.top v)
  let bI ← op (decide (t ∈ c.I))
  let bΩ ← op (decide (t ∈ c.Ω))
  let z ← op (c.z t)
  let b0 ← op (decide (z = 0))
  op (bI && bΩ && b0)

theorem test1C_val (c : Conc V) (v : V) :
    (test1C c v).val = decide (c.top v ∈ c.O ∧ v ≠ c.r ∧ c.x v = 0) := by
  by_cases h1 : c.top v ∈ c.O <;> by_cases h2 : v = c.r <;> by_cases h3 : c.x v = 0 <;>
    simp [test1C, h1, h2, h3]

theorem tight2C_val (c : Conc V) (v : V) : (tight2C w c v).val = tight2 w c v := by
  by_cases h1 : c.top v ∈ c.O <;> by_cases h2 : c.top v ∈ c.I
  · simp [tight2C, tight2, h1, h2]
  · simp [tight2C, tight2, h1, h2]
  · simp [tight2C, tight2, h1, h2]
  · cases h : c.best2 v with
    | none => simp [tight2C, tight2, h1, h2, h]
    | some u =>
      by_cases h3 : c.slk w u v = 0 <;> simp [tight2C, tight2, h1, h2, h, h3]

theorem tight3C_val (c : Conc V) (a : V) : (tight3C w c a).val = tight3 w c a := by
  by_cases h1 : c.top a ∈ c.O
  · cases h : c.best3 (c.top a) with
    | none => simp [tight3C, tight3, h1, h]
    | some p =>
      by_cases h3 : c.slk w p.1 p.2 = 0 <;> simp [tight3C, tight3, h1, h, h3]
  · simp [tight3C, tight3, h1]

theorem test4C_val (c : Conc V) (v : V) :
    (test4C c v).val = decide (c.top v ∈ c.I ∧ c.top v ∈ c.Ω ∧ c.z (c.top v) = 0) := by
  by_cases h1 : c.top v ∈ c.I <;> by_cases h2 : c.top v ∈ c.Ω <;>
    by_cases h3 : c.z (c.top v) = 0 <;> simp [test4C, h1, h2, h3]

theorem find1_eq (c : Conc V) : (findC (test1C c) vs).val = find1 vs c := by
  simp only [findC_val, test1C_val, find1]

theorem find2_eq (c : Conc V) : (findC (tight2C w c) vs).val = find2 w vs c := by
  simp only [findC_val, tight2C_val, find2]

theorem find3_eq (c : Conc V) : (findC (tight3C w c) vs).val = find3 w vs c := by
  simp only [findC_val, tight3C_val, find3]

theorem find4_eq (c : Conc V) : (findC (test4C c) vs).val = find4 vs c := by
  simp only [findC_val, test4C_val, find4]

theorem test1C_cost (c : Conc V) (v : V) : (test1C c v).cost = 6 := by
  simp [test1C]

theorem tight2C_cost_le (c : Conc V) (v : V) : (tight2C w c v).cost ≤ 10 := by
  simp only [tight2C, bind_cost, op_cost]
  split
  · simp only [bind_cost, op_cost]
    split <;> simp
  · simp

theorem tight3C_cost_le (c : Conc V) (a : V) : (tight3C w c a).cost ≤ 9 := by
  simp only [tight3C, bind_cost, op_cost]
  split
  · simp only [bind_cost, op_cost]
    split <;> simp
  · simp

theorem test4C_cost (c : Conc V) (v : V) : (test4C c v).cost = 6 := by
  simp [test4C]

end Costed

end Impl

end Blossom

end Edmonds
