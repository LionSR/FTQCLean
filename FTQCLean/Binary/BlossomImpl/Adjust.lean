/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.BlossomImpl.Basic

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

variable {V : Type*} [DecidableEq V] (E : Finset (Sym2 V)) (w : Sym2 V → ℚ) (vs : List V)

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

/-- The operations charged for the weight adjustment on `n` vertices: the scan for `Δ` (at most
`32` operations a vertex: `4`, `9`, `9` and `5` for the four values, `3` to combine them, and
two for the running minimum), the new vertex weights (at most `6` a vertex) and the new weights
of the at most `n` labelled blossoms (at most `4` each). -/
def adjustCost (n : ℕ) : ℕ := 48 * n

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

end Impl

end Blossom

end Edmonds
