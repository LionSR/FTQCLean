/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Array.Matching

/-!
# Exact retracing around an array pulse

A schedule with at most one nonempty moment can be implemented by
moving to a pulse site and retracing the very same path. Choose the
quicker of the outgoing and returning routes. The travel time does
not increase. Every leg of the return has the same duration and
reversed endpoints, including for stationary spectator atoms.
-/

namespace AtomArray.Transport

variable {A : Type} [Fintype A] [DecidableEq A] {params : Params}
  {u D T : ℕ} {F : ℕ → ℕ} {W : Finset Point}
  {p q r : A → Point} {m : FlatCircuit A}

/-- Two checked schedules consisting of the same translations in
reverse order and direction. -/
inductive Retrace (params : Params) (u : ℕ) (F : ℕ → ℕ) (W : Finset Point) :
    {p q : A → Point} → Implementation params u F W p q [] →
      Implementation params u F W q p [] → Prop where
  | nil {p : A → Point} (hp : ∀ i, p i ∈ W) :
      Retrace params u F W (Implementation.nil hp) (Implementation.nil hp)
  | leg {p q : A → Point} (x : Leg params u F W p q) :
      Retrace params u F W x.drive x.reverse.drive
  | append {p q r : A → Point} {a : Implementation params u F W p q []}
      {b : Implementation params u F W q p []}
      {c : Implementation params u F W q r []} {d : Implementation params u F W r q []} :
      Retrace params u F W a b → Retrace params u F W c d →
      Retrace params u F W (a.append c) (d.append b)
  | symm {p q : A → Point} {a : Implementation params u F W p q []}
      {b : Implementation params u F W q p []} :
      Retrace params u F W a b → Retrace params u F W b a

theorem Retrace.cost {a : Implementation params u F W p q []}
    {b : Implementation params u F W q p []} (h : Retrace params u F W a b) :
    a.ops.length = b.ops.length ∧ a.trace.totalDur = b.trace.totalDur := by
  induction h with
  | nil | leg => exact ⟨rfl,rfl⟩
  | append _ _ ha hb =>
    simp only [Implementation.append, List.length_append]
    omega
  | symm _ h => exact ⟨h.1.symm,h.2.symm⟩

/-- A one-way trip together with its certified inverse. -/
structure Trip (params : Params) (u : ℕ) (F : ℕ → ℕ) (W : Finset Point)
    (p q : A → Point) where
  out : Implementation params u F W p q []
  back : Implementation params u F W q p []
  paired : Retrace params u F W out back

namespace Trip

def stay (hp : ∀ i, p i ∈ W) : Trip params u F W p p :=
  ⟨_,_,.nil hp⟩

def append (x : Trip params u F W p q) (y : Trip params u F W q r) : Trip params u F W p r :=
  ⟨_,_,x.paired.append y.paired⟩

def reverse (x : Trip params u F W p q) : Trip params u F W q p :=
  ⟨_,_,x.paired.symm⟩

theorem steps (x : Trip params u F W p q) (y : Trip params u F W q r) :
    (x.append y).out.ops.length = x.out.ops.length + y.out.ops.length :=
  List.length_append

theorem time (x : Trip params u F W p q) (y : Trip params u F W q r) :
    (x.append y).out.trace.totalDur = x.out.trace.totalDur + y.out.trace.totalDur :=
  rfl

private def atEnd (params : Params) (p : A → Point) (o : Op A) :=
  Conf.pos ((Machine params A).next (layout params p) o)

private theorem next (o : Op A) :
    (Machine params A).next (layout params p) o = layout params (atEnd params p o) := by
  cases o <;> rfl

private theorem travel (o : Op A) (hp : ∀ i, p i ∈ W)
    (hq : ∀ i, atEnd params p o i ∈ W)
    (hv : (Machine params A).valid (layout params p) o = true)
    (hm : MoveLimit u F (layout params p) o) (hs : Selective (layout params p) o) :
    ∃ x : Trip params u F W p (atEnd params p o), x.out.ops.length ≤ 1 ∧
      x.out.trace.totalDur ≤ (Machine params A).dur (layout params p) o := by
  cases o with
  | move q t =>
    simp only [Machine, layout, Bool.and_eq_true, decide_eq_true_eq] at hv
    let a : Leg params u F W p q := ⟨t,hp,hq,hv.1,hv.2,hm,hs⟩
    exact ⟨⟨_,_,.leg a⟩,le_rfl,le_rfl⟩
  | _ => exact ⟨stay hp,Nat.zero_le _,Nat.zero_le _⟩

end Trip

private theorem split_pulse (σ : List (Op A)) (tr : Trace (Machine params A))
    (hr : Schedule.run (Machine params A) (layout params p) σ = some tr)
    (hf : tr.finalConf = layout params q) (hm : MovesWithin params (layout params p) σ u F)
    (hw : Confined params (layout params p) σ W)
    (hs : Translations params (layout params p) σ) (h : tr.moments.length ≤ 1) :
    ∃ (z : A → Point) (x : Trip params u F W p z)
        (g : Implementation params u F W z z tr.moments.flatten) (y : Trip params u F W z q),
      (∀ o ∈ g.ops, ((Machine params A).emit (layout params z) o).isEmpty ≠ true) ∧
      g.ops.length ≤ tr.moments.length ∧
      x.out.ops.length + g.ops.length + y.out.ops.length ≤ σ.length ∧
      x.out.trace.totalDur + g.trace.totalDur + y.out.trace.totalDur ≤ tr.totalDur := by
  induction σ generalizing p tr with
  | nil =>
    simp only [Schedule.run, Option.some.injEq] at hr
    subst tr
    have he : p = q := congrArg Conf.pos hf
    subst q
    exact ⟨p,Trip.stay (hw 0), Implementation.nil (hw 0), Trip.stay (hw 0),
      (fun _ ho => by cases ho),le_rfl,le_rfl,le_rfl⟩
  | cons o os ih =>
    obtain ⟨hv,R,hrest,rfl⟩ := Schedule.run_cons_eq_some hr
    let M := Machine params A
    let c := layout params p
    let z := Trip.atEnd params p o
    let l := M.emit c o
    let B : MomentCircuit A := if l.isEmpty then R.moments else l :: R.moments
    change B.length ≤ 1 at h
    have h' : R.moments.length ≤ 1 := by
      refine le_trans ?_ h
      by_cases he : l.isEmpty = true
      · have hh : B = R.moments := ite_eq_left he
        rw [hh]
        exact le_rfl
      · have hh : B = l :: R.moments := ite_eq_right he
        rw [hh]
        exact Nat.le_succ _
    have hm' : MovesWithin params (M.next c o) os u F := fun i => hm i.succ
    have hw' : Confined params (M.next c o) os W := fun i => hw (i+1)
    have hs' : Translations params (M.next c o) os := fun i => hs i.succ
    have hn : M.next c o = layout params z := Trip.next o
    change Schedule.run M (M.next c o) os = some R at hrest
    rw [hn] at hrest hm' hw' hs'
    obtain ⟨t,x,g,y,hpulse,hg,hL,hT⟩ := ih R hrest hf hm' hw' hs' h'
    have hd : MoveLimit u F c o := hm 0
    have ht : Selective c o := hs 0
    by_cases he : l.isEmpty = true
    · have hq : ∀ i, z i ∈ W := by
        have h₁ := hw 1
        cases os <;> exact h₁
      obtain ⟨a,ha,hb⟩ := Trip.travel (params := params) (p := p) o (hw 0) hq hv hd ht
      have he' : B = R.moments := ite_eq_left he
      change ∃ (q' : A → Point) (a₁ : Trip params u F W p q')
          (a₂ : Implementation params u F W q' q' B.flatten) (a₃ : Trip params u F W q' q),
        (∀ o ∈ a₂.ops, (M.emit (layout params q') o).isEmpty ≠ true) ∧
        a₂.ops.length ≤ B.length ∧
        a₁.out.ops.length + a₂.ops.length + a₃.out.ops.length ≤ os.length + 1 ∧
        a₁.out.trace.totalDur + a₂.trace.totalDur + a₃.out.trace.totalDur ≤
          M.dur c o + R.totalDur
      rw [he']
      refine ⟨t,a.append x,g,y,hpulse,hg,?_,?_⟩
      · rw [Trip.steps]
        omega
      · rw [Trip.time]
        change a.out.trace.totalDur ≤ M.dur c o at hb
        omega
    · have he' : B = l :: R.moments := ite_eq_right he
      rw [he'] at h
      change R.moments.length + 1 ≤ 1 at h
      have hr' : R.moments = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hpz : z = p := by
        cases o <;> first | rfl | exact (he rfl).elim
      have ha : M.next c o = layout params p := hn.trans (congrArg (layout params) hpz)
      let a : Implementation params u F W p p l :=
        Implementation.single (hw 0) (hw 0) hv ha hd ht
      have hh : B = [l] := by rw [he',hr']
      change ∃ (q' : A → Point) (a₁ : Trip params u F W p q')
          (a₂ : Implementation params u F W q' q' B.flatten) (a₃ : Trip params u F W q' q),
        (∀ o ∈ a₂.ops, (M.emit (layout params q') o).isEmpty ≠ true) ∧
        a₂.ops.length ≤ B.length ∧
        a₁.out.ops.length + a₂.ops.length + a₃.out.ops.length ≤ os.length + 1 ∧
        a₁.out.trace.totalDur + a₂.trace.totalDur + a₃.out.trace.totalDur ≤
          M.dur c o + R.totalDur
      have hf' : B.flatten = l := by
        rw [hh]
        exact List.append_nil _
      rw [hf',hh]
      generalize z = z' at x hL hT hpz
      subst z'
      refine ⟨p,Trip.stay (hw 0),a,x.append y,?_,le_rfl,?_,?_⟩
      · intro o' ho'
        change o' ∈ [o] at ho'
        obtain rfl := List.mem_singleton.mp ho'
        exact he
      · rw [Trip.steps]
        change 0 + 1 + _ ≤ _
        omega
      · rw [Trip.time]
        change 0 + M.dur c o + _ ≤ M.dur c o + R.totalDur
        omega

/-- A pulse at a placement reached by a reversibly checked route.
An empty circuit may use no pulse at all. -/
structure Visit (params : Params) (u : ℕ) (F : ℕ → ℕ) (W : Finset Point)
    (p : A → Point) (m : FlatCircuit A) where
  site : A → Point
  trip : Trip params u F W p site
  gate : Implementation params u F W site site m
  single : gate.ops.length ≤ 1
  emits : ∀ o ∈ gate.ops, ((Machine params A).emit (layout params site) o).isEmpty ≠ true

namespace Visit

variable (v : Visit params u F W p m)

def steps := 2 * v.trip.out.ops.length + v.gate.ops.length

def time := 2 * v.trip.out.trace.totalDur + v.gate.trace.totalDur

/-- The bare visit without refocusing. -/
def bare : Implementation params u F W p p m :=
  List.append_nil m ▸ (v.trip.out.append v.gate).append v.trip.back

end Visit

/-- The travel time never increases if we use the quicker of the two
routes in both directions. No extra waits are needed. -/
theorem Pulsed.visit (h : Pulsed params u F W p p m D T 1) :
    ∃ v : Visit params u F W p m, v.steps ≤ 2 * D ∧ v.time ≤ T := by
  obtain ⟨a,ha,hb,hc⟩ := h
  obtain ⟨z,x,g,y,hpulse,hg,hL,hT⟩ :=
    split_pulse _ _ a.run a.final a.moves a.confined a.translations hc
  rw [← a.emits]
  by_cases he : x.out.trace.totalDur ≤ y.out.trace.totalDur
  · refine ⟨⟨z,x,g,hg.trans hc,hpulse⟩,?_,?_⟩
    · change 2 * x.out.ops.length + g.ops.length ≤ _
      omega
    · change 2 * x.out.trace.totalDur + g.trace.totalDur ≤ _
      omega
  · obtain ⟨hl,ht⟩ := y.paired.cost
    refine ⟨⟨z,y.reverse,g,hg.trans hc,hpulse⟩,?_,?_⟩
    · change 2 * y.back.ops.length + g.ops.length ≤ _
      omega
    · change 2 * y.back.trace.totalDur + g.trace.totalDur ≤ _
      omega

end AtomArray.Transport
