/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Read.ReportProjection
import FTQCLean.FT.AharonovBenOr.Network.Induction.ColumnSpread

/-!
# Recursive decoding of physical reports

Terminal level reduction, the commutation of physical and classical decoding, its resources, and
majority votes on physical symbols.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F H K S : Ports} {G : Alphabet Q} {J O : Type}

variable {m k r : ℕ} {P : Book G S m} {c : Coding Q S}

section

open SupportedChannel

variable {α : A → Bool} {β : B → Bool} {δ : C → Bool}
    {U : Space Q B A} {V : Space (words S Q) B A}

/-!
## The last layer at a decoding boundary

A slot allocated to a child report is disjoint from every physical
operation. It can become a circuit at the next level. If it never
does, it consumes neither a gate nor a noise variable.
-/

structure Reader (G : Alphabet Q) (S : Ports) (m : ℕ) where
  body : Net G (Fin m) S S
  last : S ↪ Fin m
  fresh : ∀ i, last i ∉ body.events
  once : body.events.Nodup
  timed : body.Timed
  vote : Wire S Q → Q

namespace Reader

variable {R : Reader G S m} {e : B ↪ J}

def Correct (R : Reader G S m) (c : Coding Q S) (k : ℕ) : Prop :=
  ∀ h, tally h ≤ k → Decodes c R.vote (h ∘ R.last) (R.body.path h)

def below (R : Reader G S m) (e : B ↪ J) : grid B S ↪ (J × Fin m) where
  toFun x := (e x.1, R.last x.2)
  inj' _ _ h :=
    Prod.ext (e.injective (Prod.mk.inj h).1) (R.last.injective (Prod.mk.inj h).2)

variable [Nonempty B]

def panel (R : Reader G S m) (e : B ↪ J) :
    Panel R.body (fun i => Prod.mk (e i)) := Panel.assemble R.body _

theorem panel_once (R : Reader G S m) (e : B ↪ J) : (R.panel e).net.events.Nodup :=
  (R.panel e).once R.once (fun _ _ _ _ h =>
    ⟨e.injective (Prod.mk.inj h).1, (Prod.mk.inj h).2⟩)

theorem panel_fresh (R : Reader G S m) (e : B ↪ J) (i : grid B S) :
    R.below e i ∉ (R.panel e).net.events := by
  intro hh
  obtain ⟨j, a, ha, he⟩ := (R.panel e).loc _ hh
  have he' : a = R.last i.2 := (Prod.mk.inj he).2
  exact R.fresh _ (he' ▸ ha)

theorem restrict_last {W : Space Q (grid B S) (grid A S)}
    (hw : Fits c.cut U (grouping W)) (hr : R.Correct c k)
    {h : J × Fin m → Bool} {x y : Wire (grid B S) Q}
    (hx : Populated (serial ((R.panel e).net.path h) W) x)
    (hy : Off (h ∘ R.below e) x y) :
    ∃ a, Populated U a ∧ Off (Book.promote k h ∘ e) a (voted R.vote y) := by
  let Z := fun i => R.body.path (h ∘ Prod.mk (e i))
  have hsub := (R.panel e).span h (R.panel_once e)
  have hs : serial (grouping ((R.panel e).net.path h)) (grouping W) ≤
      serial (bankSpan Z) (grouping W) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨M, hm, N, hn, rfl⟩
    exact serial_mem (hsub hm) hn
  refine hw.contract_readout (W := Z) ?_
    ((populated_group hx).mono ((grouping_serial _).trans hs)) hy
  intro i hi
  apply hr (h ∘ Prod.mk (e i))
  simpa only [Function.comp_apply, Book.promote, decide_eq_false_iff_not, not_lt] using hi

end Reader

/-!
## Compiling the physical end of a computation

At level zero one measures the outputs of the source directly.
Substitution grows each existing operation and appends one decoder
per terminal symbol. A terminal name is a placeholder for a future
decoder and never appears as a hardware fault location.
-/

section

structure Terminal (G : Alphabet Q) (J : Type) (B : Ports) where
  body : Option (Net G J B B)
  marks : B ↪ J

variable {R : Reader G S m}

namespace Terminal

variable (v : Terminal G J B)

def finish (u : Net G J A B) : Net G J A B :=
  match v.body with
  | none => u
  | some t => u.thenDo t

def emerge (h : J → Bool) (U : Space Q B A) : Space Q B A :=
  match v.body with
  | none => U
  | some t => serial (t.path h) U

def expand (P : Book G S m) (R : Reader G S m) [Nonempty B] :
    Terminal G (J × Fin m) (grid B S) where
  body := some (match v.body with
    | none => (R.panel v.marks).net
    | some t => (P.grow t).thenDo (R.panel v.marks).net)
  marks := R.below v.marks

theorem finish_expand (P : Book G S m) (R : Reader G S m) [Nonempty B]
    (u : Net G J A B) :
    (v.expand P R).finish (P.grow u) =
      match v.body with
      | none => (P.grow u).thenDo (R.panel v.marks).net
      | some t => (P.grow u).thenDo ((P.grow t).thenDo (R.panel v.marks).net) := by
  cases v with | mk body _ => cases body <;> rfl

variable [DecidableEq O]

structure Records (u : Net G J A B) (h : J → Bool)
    (f g : Wire B Q → O) : Prop where
  ready : Stable (u.path h) f ∨ ∀ j, h j = false
  report : ∀ z x, Populated (v.emerge h (selected f z (u.path h))) x →
    ∀ y, Off (h ∘ v.marks) x y → g y = z

theorem initial (u : Net G J A B) (e : B ↪ J) (f : Wire B Q → O)
    {h : J → Bool} (hh : ∀ j, h j = false) :
    (Terminal.mk (G := G) none e).Records u h f f := by
  refine ⟨Or.inr hh, ?_⟩
  intro z x hx y hy
  rw [← show x = y from funext fun i => hy i (hh _)]
  change Populated (selected f z (u.path h)) x at hx
  obtain ⟨_, ⟨M, _, rfl⟩, a, ha⟩ := hx
  change (test f z * M) x a ≠ 0 at ha
  by_contra hn
  simp [test, Matrix.diagonal_mul, hn] at ha

end Terminal

end

/-!
## One step of terminal level reduction

Project the front circuit onto one logical report, contract the
expanded old tail, then contract the new physical decoders. This
keeps the same marks at every internal boundary.
-/

theorem serial_reassociate (X : Space Q D C) (Y : Space Q C B) (Z : Space Q B A) :
    serial (serial X Y) Z ≤ serial X (serial Y Z) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨M, hm, N, hn, rfl⟩
  let T := serial X (serial Y Z)
  refine Submodule.span_induction (p := fun m _ => m * N ∈ T) ?_ ?_ ?_ ?_ hm
  · rintro _ ⟨a, ha, b, hb, rfl⟩
    rw [Matrix.mul_assoc]
    exact serial_mem ha (serial_mem hb hn)
  · rw [Matrix.zero_mul]
    exact T.zero_mem
  · intro a b _ _ ha hb
    rw [Matrix.add_mul]
    exact T.add_mem ha hb
  · intro c a _ ha
    rw [Matrix.smul_mul]
    exact T.smul_mem c ha

namespace Terminal

variable {v : Terminal G J B} {R : Reader G S m} [Nonempty B]
    {h : J × Fin m → Bool} {W : Space Q (grid B S) (grid A S)}

theorem pull_layer (l : P.LocalRule c.cut k) (hr : R.Correct c k)
    (hw : Fits c.cut U (grouping W)) {x y : Wire (grid B S) Q}
    (hx : Populated ((v.expand P R).emerge h W) x)
    (hy : Off (h ∘ (v.expand P R).marks) x y) :
    ∃ a, Populated (v.emerge (Book.promote k h) U) a ∧
      Off (Book.promote k h ∘ v.marks) a (voted R.vote y) := by
  rcases v with ⟨_ | t, e⟩
  · exact Reader.restrict_last (e := e) (h := h) hw hr hx hy
  change Populated (serial (serial ((R.panel e).net.path h) ((P.grow t).path h)) W) x at hx
  let hw' := ((l.fit c.letter h t).compose hw).restrict (grouping_serial _)
  exact Reader.restrict_last (e := e) (h := h) hw' hr (hx.mono (serial_reassociate _ _ _)) hy

theorem Records.more [DecidableEq O] (l : P.LocalRule c.cut k) (hc : c.Margin)
    (hr : R.Correct c k) {u : Net G J A B} {f g : Wire B Q → O}
    (hu : v.Records u (Book.promote k h) f g) :
    (v.expand P R).Records (P.grow u) h (f ∘ c.classicalRead B) (g ∘ voted R.vote) := by
  obtain ⟨e, he⟩ := Book.LocalRule.prepared l h u f hu.ready
  refine ⟨Or.inl (e.report_stable hc he), ?_⟩
  intro z x hx y hy
  obtain ⟨a, ha, hb⟩ := pull_layer (v := v) l hr (e.project hc he z) hx hy
  exact hu.report z a ha _ hb

end Terminal

/-!
## Every level of decoding on the same physical record

The ordinary computation and the decoder use disjoint subtrees
of the one address ledger. No independence is imposed on them.
The second report here is a recursive classical vote.
-/

instance grid_nonempty [Nonempty B] [Nonempty S] : Nonempty (grid B S).Carrier :=
  inferInstanceAs (Nonempty (B × S))

def Reader.ballot (R : Reader G S m) :
    (r : ℕ) → (B : Ports) → Wire (region S r B) Q → Wire B Q
  | 0, _ => id
  | r + 1, B => voted R.vote ∘ R.ballot r (grid B S)

namespace Terminal

variable [Nonempty S] {R : Reader G S m}

def compile (P : Book G S m) (R : Reader G S m) :
    (r : ℕ) → {J : Type} → {B : Ports} → [Nonempty B] → Terminal G J B →
      Terminal G (sites m r J) (region S r B)
  | 0, _, _, _, v => v
  | r + 1, _, _, _, v => compile P R r (v.expand P R)

variable [Nonempty B] [DecidableEq O]

theorem Records.recursive (l : P.LocalRule c.cut k) (hc : c.Margin) (hr : R.Correct c k)
    {v : Terminal G J B} {u : Net G J A B} {a : J → Labels m r} {f g : Wire B Q → O}
    (hu : v.Records u (fun j => Labels.bad k (a j)) f g) :
    (v.compile P R r).Records (P.compile r u) (flatten m r a)
      (f ∘ c.outcome r B) (g ∘ R.ballot r B) := by
  induction r generalizing J A B with
  | zero => exact hu
  | succ r ih =>
    have h' := Records.more (h := fun j => Labels.bad k (descendants a j)) l hc hr hu
    exact ih (a := descendants a) h'

theorem sparse (l : P.LocalRule c.cut k) (hc : c.Margin) (hr : R.Correct c k)
    (u : Net G J A B) (e : B ↪ J) (f : Wire B Q → O)
    {a : J → Labels m r} (ha : ∀ j, Labels.Sparse k (a j)) :
    ((Terminal.mk (G := G) none e).compile P R r).Records (P.compile r u)
      (flatten m r a) (f ∘ c.outcome r B) (f ∘ R.ballot r B) :=
  Records.recursive (a := a) l hc hr (initial _ _ _ ha)

end Terminal

/-!
## Intertwining the physical and classical reports

The support invariant on each selected sector yields an operator
identity before any averaging or trace is taken.
-/

section

variable [Finite O] [DecidableEq O]

omit [Finite O] in
theorem test_resolution [Fintype O] (f : Wire B Q → O) (M : Act Q B A) :
    ∑ z, test f z * M = M := by
  ext x y
  simp [Matrix.sum_apply, test, Matrix.diagonal_mul]

namespace Terminal

def directions (v : Terminal G J B) (h : J → Bool) : Space Q B B :=
  match v.body with
  | none => Submodule.span ℂ {(1 : Act Q B B)}
  | some t => t.path h

variable {v : Terminal G J B} {u : Net G J A B} {h : J → Bool}
    {f g : Wire B Q → O} {M : Act Q B A} {T : Act Q B B}

omit [Finite O] [DecidableEq O] in
theorem emerge_mem (ht : T ∈ v.directions h) (hm : M ∈ U) : T * M ∈ v.emerge h U := by
  rcases v with ⟨_ | t, _⟩
  · obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp
      (show T ∈ Submodule.span ℂ {(1 : Act Q B B)} from ht)
    rw [Matrix.smul_mul, Matrix.one_mul]
    exact U.smul_mem a hm
  exact serial_mem ht hm

omit [Finite O] in
theorem Records.selected (hv : v.Records u h f g) (hm : M ∈ u.path h)
    (ht : T ∈ v.directions h) (x : Wire B Q) (a : Wire A Q) (z : O)
    (hn : (T * (test f z * M)) x a ≠ 0) : g x = z :=
  hv.report z x ⟨_, emerge_mem ht (selected_mem _ _ hm), a, hn⟩ x (fun _ _ => rfl)

theorem Records.intertwines (hv : v.Records u h f g) (hm : M ∈ u.path h)
    (ht : T ∈ v.directions h) (z : O) :
    test g z * (T * M) = T * (test f z * M) := by
  let : Fintype O := Fintype.ofFinite O
  conv_lhs => rw [← test_resolution f M, Matrix.mul_sum, Matrix.mul_sum]
  rw [Finset.sum_eq_single z]
  · ext x a
    rw [test, Matrix.diagonal_mul]
    by_cases he : (T * (test f z * M)) x a = 0
    · rw [he, mul_zero]
    rw [hv.selected hm ht _ _ _ he, ite_eq_left rfl, one_mul]
  · intro y _ hy
    ext x a
    rw [test, Matrix.diagonal_mul, Matrix.zero_apply]
    by_cases he : (T * (test f y * M)) x a = 0
    · rw [he, mul_zero]
    rw [hv.selected hm ht _ _ _ he, ite_eq_right hy, zero_mul]
  simp

end Terminal

end

/-!
## Physical decoder completeness

Cross terms between arbitrary histories are preserved. Completeness
of the decoder channel removes its action on the identity effect.
This is the point at which conditioning on acceptance alone would
fail to suffice.
-/

namespace Terminal.Records

variable [Finite O] [DecidableEq O] {v : Terminal G J B} {u : Net G J A B}
    {h : J → Bool} {f g : Wire B Q → O} {M : Act Q B A} {L : Pull Q B B}

theorem pull (hv : v.Records u h f g) (hm : M ∈ u.path h)
    (hl : L ∈ cross (v.directions h)) (z : O) :
    L (test g z) * M = L 1 * (test f z * M) := by
  refine Submodule.span_induction
    (p := fun (R : Pull Q B B) _ => R (test g z) * M = R 1 * (test f z * M)) ?_ ?_ ?_ ?_ hl
  · rintro _ ⟨T, _, V, hv', rfl⟩
    simp only [sandwich_apply, Matrix.mul_assoc, Matrix.one_mul, hv.intertwines hm hv']
  · simp
  · intro X Y _ _ hx hy
    rw [LinearMap.add_apply, LinearMap.add_apply, Matrix.add_mul, Matrix.add_mul, hx, hy]
  · intro a X _ hx
    rw [LinearMap.smul_apply, LinearMap.smul_apply, Matrix.smul_mul, Matrix.smul_mul, hx]

theorem pull_complete (hv : v.Records u h f g)
    (hl : L ∈ cross (v.directions h)) (ht : L 1 = 1)
    {K : Pull Q A B} (hk : K ∈ cross (u.path h)) (z : O) :
    K (L (test g z)) = K (test f z) := by
  refine Submodule.span_induction
    (p := fun (R : Pull Q A B) _ => R (L (test g z)) = R (test f z)) ?_ ?_ ?_ ?_ hk
  · rintro _ ⟨T, _, V, hv', rfl⟩
    rw [sandwich_apply, sandwich_apply, Matrix.mul_assoc, Matrix.mul_assoc, hv.pull hv' hl,
      ht, Matrix.one_mul]
  · rfl
  · intro X Y _ _ hx hy
    rw [LinearMap.add_apply, LinearMap.add_apply, hx, hy]
  · intro a X _ hx
    rw [LinearMap.smul_apply, LinearMap.smul_apply, hx]

theorem output (hv : v.Records u h f g) {K : Device Q A B} {D : Device Q B B}
    (hk : K.adjoint.map ∈ cross (u.path h)) (hd : D.adjoint.map ∈ cross (v.directions h))
    (ht : D.IsTP) : born g ((D.comp K).map 1) = born f (K.map 1) := by
  funext z
  rw [born, born, trace_dual, trace_dual, pull_comp, hv.pull_complete hd (pull_one _ ht) hk]

end Terminal.Records

/-!
## One joint noise draw per actual time step

The cut before the first decoder separates two consecutive sets
of time steps. Each step still admits one arbitrary joint channel
on every struck output in the step. There is no product assumption
on the selected locations or on the choice of the channels.
-/

namespace Rows

def append : {A B : Ports} → Rows G J A B → Rows G J B C → Rows G J A C
  | _, _, .last s ht, v => .cons s ht v
  | _, _, .cons s ht t, v => .cons s ht (append t v)

theorem append_spec (t : Rows G J A B) (v : Rows G J B C) :
    Reorders (t.net.thenDo v.net) (t.append v).net := by
  induction t with
  | last => exact .refl _
  | cons s _ t ih => exact (Reorders.assoc s t.net v.net).trans ((Reorders.refl s).seq (ih v))

theorem append_cut (t : Rows G J A B) (v : Rows G J B C)
    (h : J → Bool) (d : (t.append v).Noise h) :
    ∃ (a : t.Noise h) (b : v.Noise h), ∀ M,
      ((t.append v).operate h d).map M =
        (v.operate h b).map ((t.operate h a).map M) := by
  induction t with
  | last s ht =>
    exact ⟨d.1, d.2, KrausFamily.map_comp _ _⟩
  | cons s ht t ih =>
    obtain ⟨a, b, he⟩ := ih v d.2
    refine ⟨(d.1, a), b, ?_⟩
    intro M
    simp only [append, operate, KrausFamily.map_comp, he]

end Rows

namespace Terminal

def timeline (u : Net G J A B) : (v : Terminal G J B) → (v.finish u).Timed → Rows G J A B
  | ⟨none, _⟩, ht => u.timeline ht
  | ⟨some t, _⟩, ht => (u.timeline ht.1).append (t.timeline ht.2)

theorem timeline_spec (v : Terminal G J B) (u : Net G J A B) (ht : (v.finish u).Timed) :
    Reorders (v.finish u) (v.timeline u ht).net := by
  rcases v with ⟨_ | t, e⟩
  · exact u.timeline_spec ht
  exact ((u.timeline_spec ht.1).seq (t.timeline_spec ht.2)).trans (Rows.append_spec _ _)

end Terminal

namespace Terminal

/-!
## Exact readout for sparse joint faults

Every draw of the physical time-slice channels has a complete
operation before and after the cut. Neither the time-slice law
nor the product path distribution is used in this step.
-/

section

theorem timeline_cut (v : Terminal G J B) (u : Net G J A B) (ht : (v.finish u).Timed)
    (h : J → Bool) (d : (v.timeline u ht).Noise h) :
    ∃ (K : Device Q A B) (D : Device Q B B), K.IsTP ∧ D.IsTP ∧
      K.adjoint.map ∈ u.response h ∧ D.adjoint.map ∈ cross (v.directions h) ∧
        ((v.timeline u ht).operate h d).map 1 = (D.comp K).map 1 := by
  rcases v with ⟨_ | t, e⟩
  · let D := KrausFamily.single (1 : Act Q B B)
    refine ⟨u.adversarial ht h d, D, u.adversarial_tp _ _ _, Coding.identity_tp _ _,
      u.adversarial_mem _ _ _, cross_pull D ?_, ?_⟩
    · intro i
      exact Submodule.subset_span (Set.mem_singleton _)
    rw [KrausFamily.map_comp, show D = KrausFamily.single (1 : Act Q B B) from rfl,
      KrausFamily.map_single, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
    rfl
  obtain ⟨a, b, he⟩ := (u.timeline ht.1).append_cut (t.timeline ht.2) h d
  refine ⟨u.adversarial ht.1 h a, t.adversarial ht.2 h b,
    u.adversarial_tp _ _ _, t.adversarial_tp _ _ _, u.adversarial_mem _ _ _,
    t.response_le h (t.adversarial_mem _ _ _), ?_⟩
  rw [KrausFamily.map_comp]
  exact he 1

variable [Nonempty S] [Nonempty B] [Finite O] [DecidableEq O]
    {R : Reader G S m} {D : Companion G}

def root (G : Alphabet Q) (e : B ↪ J) : Terminal G J B := ⟨none, e⟩

theorem sparse_joint (l : P.LocalRule c.cut k) (hc : c.Margin) (hr : R.Correct c k)
    (hp : P.Aligned D) {u : Net G J start B} (hu : Completed D u)
    (e : B ↪ J) (f : Wire B Q → O)
    {a : J → Labels m r} (ha : ∀ j, Labels.Sparse k (a j)) :
    let v := (root G e).compile P R r
    let b := P.compile r u
    ∀ (ht : (v.finish b).Timed) (d : (v.timeline b ht).Noise (flatten m r a)),
      born (f ∘ R.ballot r B) (((v.timeline b ht).operate (flatten m r a) d).map 1) =
        u.expected f := by
  intro v b ht d
  obtain ⟨K, T, hk, ht', hk', hm, he⟩ := v.timeline_cut b ht _ d
  have hv := sparse l hc hr u e f ha
  rw [he, hv.output (b.response_le _ hk') hm ht']
  exact l.joint_output hp hu ha hk hk' f

end

/-!
## Decoded outputs for arbitrary marked replacements

A marked vertex can replace the entire ideal operation. The path
argument therefore also supports the masked terms used in the
signed expansion of coherent noise.
-/

section

variable {v : Terminal G J B} {u : Net G J A B}
    {f g : Wire B Q → O} {h : J → Bool} [Finite O] [DecidableEq O]

theorem Records.replaced (hv : v.Records u h f g) (d : Hardware G J) :
    born g (((v.finish u).run h d).map 1) = born f ((u.run h d).map 1) := by
  have hf := cross_pull (u.run h d) (u.run_mem h d)
  rcases v with ⟨_ | t, e⟩
  · let D := KrausFamily.single (1 : Act Q B B)
    have he := hv.output (D := D) hf
      (cross_pull D fun _ => Submodule.subset_span (Set.mem_singleton _))
      (Coding.identity_tp _ _)
    rwa [KrausFamily.map_comp, show D = KrausFamily.single (1 : Act Q B B) from rfl,
      KrausFamily.map_single, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one] at he
  exact hv.output hf (cross_pull (t.run h d) (t.run_mem h d)) (t.run_tp h d)

variable [Nonempty S] [Nonempty B] {R : Reader G S m} {D : Companion G}

theorem sparse_replaced (l : P.LocalRule c.cut k) (hc : c.Margin) (hr : R.Correct c k)
    {u : Net G J start B} (hu : Completed D u)
    (e : B ↪ J) (f : Wire B Q → O)
    {a : J → Labels m r} (ha : ∀ j, Labels.Sparse k (a j))
    (d : Hardware G (sites m r J)) :
    let v := (root G e).compile P R r
    let b := P.compile r u
    born (f ∘ R.ballot r B) (((v.finish b).run (flatten m r a) d).map 1) = u.expected f := by
  obtain ⟨_, _, w, hw, he⟩ := hu
  exact ((sparse l hc hr u e f ha).replaced d).trans
    (l.output_of_extension he.extension hw f a d ha)

end

end Terminal

/-!
## Timing and occurrence accounting for physical readout

The terminal addresses are reserved outside the physical event
list. A level expansion uses each new location at most once and
keeps the new terminal addresses out of the event list.
-/

theorem Net.output_space (u : Net G J A B) : Fintype.card B ≤ u.space := by
  induction u with
  | gate => exact le_max_right _ _
  | thenDo _ _ _ hv => exact hv.trans (le_max_right _ _)
  | @both _ B _ D u v hu hv =>
    change Fintype.card (B ⊕ D) ≤ u.space + v.space
    rw [Fintype.card_sum]
    exact Nat.add_le_add hu hv
  | wires u _ o hu => exact (Fintype.card_congr o).trans_le hu

namespace Terminal

variable {u : Net G J A B} {v : Terminal G J B} {w p : ℕ}

structure Paid (v : Terminal G J B) (u : Net G J A B) : Prop where
  timed : (v.finish u).Timed
  once : (v.finish u).events.Nodup
  fresh : ∀ i, v.marks i ∉ (v.finish u).events

variable [Nonempty B]

theorem reorder (v : Terminal G J B) (u : Net G J A B)
    (P : Book G S m) (R : Reader G S m) :
    Reorders ((P.grow (v.finish u)).thenDo (R.panel v.marks).net)
      ((v.expand P R).finish (P.grow u)) := by
  rcases v with ⟨_ | t, e⟩
  · exact .refl _
  exact .assoc _ _ _

theorem Paid.next (h : v.Paid u) (hs : P.Schedule w p) (R : Reader G S m) :
    (v.expand P R).Paid (P.grow u) := by
  have hr := v.reorder u P R
  have sep (i : B) (j : Fin m) : (v.marks i, j) ∉ (P.grow (v.finish u)).events :=
    fun hx => h.fresh i (P.parent_mem _ _ hx)
  refine ⟨hr.timed ⟨hs.timed_grow _ h.timed, (R.panel _).timed R.timed⟩, ?_, ?_⟩
  · apply hr.events.nodup_iff.mp
    rw [Net.events, List.nodup_append]
    refine ⟨hs.once_grow _ h.once, R.panel_once _, ?_⟩
    intro x hx y hy he
    obtain ⟨i, a, _, rfl⟩ := (R.panel _).loc _ hy
    exact sep i a (he ▸ hx)
  intro i hi
  have hh := hr.events.mem_iff.mpr hi
  rw [Net.events, List.mem_append] at hh
  exact hh.elim (sep i.1 (R.last i.2)) (R.panel_fresh _ i)

theorem step_time (v : Terminal G J B) (u : Net G J A B) (hs : P.Schedule w p) (R : Reader G S m) :
    ((v.expand P R).finish (P.grow u)).ticks ≤ (v.finish u).ticks * (w + R.body.ticks) := by
  rw [← (v.reorder u P R).ticks, Net.ticks, hs.ticks_grow, (R.panel _).time, mul_add]
  exact Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (v.finish u).ticks_pos) _

theorem step_space (v : Terminal G J B) (u : Net G J A B)
    (hs : P.Schedule w p) (R : Reader G S m) :
    ((v.expand P R).finish (P.grow u)).space ≤ (v.finish u).space * max p R.body.space := by
  refine (v.reorder u P R).space.trans ?_
  rw [Net.space, (R.panel _).space]
  exact max_le ((hs.space_grow _).trans (Nat.mul_le_mul_left _ (le_max_left _ _)))
    (Nat.mul_le_mul (v.finish u).output_space (le_max_right _ _))

end Terminal

/-!
## Physical resources through all reader levels

Each symbolic report contributes one address to the initial count.
The depth and space bounds include every propagated decoder layer.
-/

namespace Terminal

variable {w p : ℕ} [Nonempty S] [Nonempty B] {v : Terminal G J B} {u : Net G J A B}

theorem Paid.compile (h : v.Paid u) (hs : P.Schedule w p) (R : Reader G S m) (r : ℕ) :
    (v.compile P R r).Paid (P.compile r u) := by
  induction r generalizing J A B with
  | zero => exact h
  | succ r ih => exact ih (h.next hs R)

theorem compile_time (v : Terminal G J B) (u : Net G J A B)
    (hs : P.Schedule w p) (R : Reader G S m) (r : ℕ) :
    ((v.compile P R r).finish (P.compile r u)).ticks ≤
      (v.finish u).ticks * (w + R.body.ticks) ^ r := by
  induction r generalizing J A B with
  | zero => rw [pow_zero, mul_one]; exact le_rfl
  | succ r ih =>
    rw [compile, Book.compile, pow_succ', ← mul_assoc]
    exact (ih _ _).trans (Nat.mul_le_mul_right _ (v.step_time u hs R))

theorem compile_space (v : Terminal G J B) (u : Net G J A B)
    (hs : P.Schedule w p) (R : Reader G S m) (r : ℕ) :
    ((v.compile P R r).finish (P.compile r u)).space ≤
      (v.finish u).space * (max p R.body.space) ^ r := by
  induction r generalizing J A B with
  | zero => rw [pow_zero, mul_one]; exact le_rfl
  | succ r ih =>
    rw [compile, Book.compile, pow_succ', ← mul_assoc]
    exact (ih _ _).trans (Nat.mul_le_mul_right _ (v.step_space u hs R))

theorem Paid.compile_count [Fintype J] (h : v.Paid u) (hs : P.Schedule w p)
    (R : Reader G S m) (r : ℕ) :
    ((v.compile P R r).finish (P.compile r u)).events.length ≤ Fintype.card J * m ^ r := by
  induction r generalizing J A B with
  | zero =>
    rw [pow_zero, mul_one]
    exact h.once.length_le_card
  | succ r ih =>
    have hh := ih (h.next hs R)
    rw [Fintype.card_prod, Fintype.card_fin, mul_assoc, ← pow_succ'] at hh
    exact hh

end Terminal

end

namespace Reader

/-!
## Strict majority of the physical symbols

The tie rule and enumeration are explicit. A strictly correct
majority is independent of the remaining symbols.
-/

section

def voteRow (S : Ports) (q : Q) (x : Wire S Q) : Q :=
  Word.majorityRow univ.toList q (x ∘ (Fintype.equivFin S).symm)

theorem voted_row (q a : Q) (x : Wire S Q) (s : Finset S)
    (hs : 2 * s.card < Fintype.card S) (hx : ∀ i ∉ s, x i = a) : voteRow S q x = a := by
  let e := Fintype.equivFin S
  let y := x ∘ e.symm
  let t := (univ : Finset S) \ s
  have he : t.map e.toEmbedding ⊆ univ.filter (fun j => decide (y j = a) = true) := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := mem_map.mp hj
    have ha := hx i (mem_sdiff.mp hi).2
    simp only [mem_filter, mem_univ, y, Function.comp_apply, Equiv.toEmbedding_apply,
      Equiv.symm_apply_apply, ha, decide_true, and_self]
  apply Word.majorityRow_eq (by simp)
  change Fintype.card S < 2 * Word.score y a
  have hh := card_le_card he
  rw [card_map, show t = univ \ s from rfl, card_sdiff_of_subset (subset_univ s), card_univ] at hh
  rw [Word.score, tally_eq_filter_card]
  omega

variable (R : Reader G S m)

def damaged (h : Fin m → Bool) := univ.filter fun i => h (R.last i)

theorem shared (h : Fin m → Bool) :
    R.body.fired h + (R.damaged h).card ≤ tally h := by
  let t := (R.body.events.filter h).toFinset
  let s := (R.damaged h).map R.last
  have hd : Disjoint t s := by
    rw [Finset.disjoint_left]
    intro x hx hxs
    obtain ⟨i, _, rfl⟩ := mem_map.mp hxs
    exact R.fresh i (List.mem_filter.mp (List.mem_toFinset.mp hx)).1
  have he : t ∪ s ⊆ univ.filter (fun i => h i = true) := by
    intro x hx
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rcases mem_union.mp hx with hx | hx
    · exact (List.mem_filter.mp (List.mem_toFinset.mp hx)).2
    obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
    exact (mem_filter.mp hi).2
  have hh := card_le_card he
  rw [card_union_of_disjoint hd, show s = (R.damaged h).map R.last from rfl, card_map,
    show t = (R.body.events.filter h).toFinset from rfl,
    List.toFinset_card_of_nodup (R.once.filter h)] at hh
  rw [tally_eq_filter_card]
  exact hh

end

/-!
## Installing the terminal script and proving its vote

Hardware branches constrain the actual symbols at the output of
the script. Remaining faults can strike child reports. The two
counts are taken from the same address mask.
-/

section

def Restores (c : Coding Q S) (k : ℕ) (u : Script G S S) : Prop :=
  ∀ n, n ≤ k → ∀ T, Branch u n T → ∀ E : Matrix (Wire S Q) Q ℂ, c.cut.write E →
    ∀ x a, (T * E) x a ≠ 0 → ∃ s : Finset S, s.card ≤ n ∧ ∀ i ∉ s, x i = a

theorem correct_of_restores (R : Reader G S m) (q : Q)
    (hr : Restores c k R.body.forget)
    (hv : R.vote = voteRow S q) (hs : 2 * k < Fintype.card S) : R.Correct c k := by
  intro h hh T ht E he x a hx y hy
  rw [Net.path_eq_span_histories _ _ R.once] at ht
  let f : Act Q S S →ₗ[ℂ] ℂ :=
    { toFun := fun M => (M * E) x a
      map_add' := fun _ _ => by rw [Matrix.add_mul, Matrix.add_apply]
      map_smul' := fun _ _ => by rw [Matrix.smul_mul]; rfl }
  obtain ⟨_, ⟨d, i, rfl⟩, hi⟩ := contributing ht f hx
  have hn := (R.shared h).trans hh
  obtain ⟨s, hs', hq⟩ :=
    hr (R.body.fired h) (by omega) _ (R.body.run_branch h d i) E he x a hi
  rw [hv]
  apply voted_row q a y (s ∪ R.damaged h)
  · have hu := card_union_le s (R.damaged h)
    omega
  intro j hj
  have hj' := not_or.mp (mt mem_union.mpr hj)
  have ha : (h ∘ R.last) j = false := by
    simpa [damaged] using hj'.2
  exact (hy j ha).symm.trans (hq j hj'.1)

variable (u : Script G S S) (m : ℕ)

def slots := m + u.events.length + Fintype.card S

def bodySlot : Fin (m + u.events.length) ↪ Fin (slots u m) :=
  ⟨fun i => ⟨i.val, by unfold slots; omega⟩,
    fun _ _ h => Fin.ext (congrArg (@Fin.val (slots u m)) h)⟩

def terminalSlot : S ↪ Fin (slots u m) where
  toFun i := ⟨m + u.events.length + (Fintype.equivFin S i).val, by unfold slots; omega⟩
  inj' _ _ h := (Fintype.equivFin S).injective
    (Fin.ext (Nat.add_left_cancel (congrArg Fin.val h)))

def install (ht : u.Timed) (q : Q) : Reader G S (slots u m) where
  body := (Script.place u (Nat.le_add_left _ m)).index (bodySlot u m)
  last := terminalSlot u m
  fresh := by
    intro i hi
    rw [Net.events_index] at hi
    obtain ⟨j, _, hj⟩ := List.mem_map.mp hi
    have he : j.val = m + u.events.length + (Fintype.equivFin S i).val := congrArg Fin.val hj
    omega
  once := by rw [Net.events_index]; exact (Script.place_once _ _).map (bodySlot u m).injective
  timed := (Net.timed_index _ _).mpr ((Script.place_timed _ _).mpr ht)
  vote := voteRow S q

theorem install_correct (ht : u.Timed) (q : Q) (hr : Restores c k u)
    (hs : 2 * k < Fintype.card S) : (install u m ht q).Correct c k := by
  apply correct_of_restores _ q _ rfl hs
  change Restores c k ((Script.place u _).index (bodySlot u m)).forget
  rwa [Net.forget_index, Script.place_forget]

end

end Reader

/-!
## The local boundary obligation for a repeated input

The same reserved slots used for outputs can be used before the
first working period. Incoming discrepancies and new loader faults
are charged to one address mask. The incoming word can be any word
agreeing with the supplied data on every unmarked coordinate.
-/

def LinearWrites (c : Coding Q S) : Prop :=
  c.cut.write 0 ∧
  (∀ E F, c.cut.write E → c.cut.write F → c.cut.write (E + F)) ∧
  ∀ (a : ℂ) E, c.cut.write E → c.cut.write (a • E)

namespace Reader

def Emits (c : Coding Q S) (x : Wire S Q) (a : Q) (T : Act Q S S) : Prop :=
  ∃ E : Mat (words S Q) Q, c.cut.write E ∧ ∀ y, T y x = E y a

def Writes (L : Reader G S m) (c : Coding Q S) (k : ℕ) : Prop :=
  ∀ h, tally h ≤ k → ∀ T ∈ L.body.path h, ∀ (x : Wire S Q) (a : Q),
    Off (h ∘ L.last) x (fun _ => a) → Emits c x a T

def Supplies (c : Coding Q S) (k : ℕ) (u : Script G S S) : Prop :=
  ∀ (n : ℕ) (s : Finset S), s.card + n ≤ k → ∀ T, Branch u n T →
    ∀ (x : Wire S Q) (a : Q), (∀ i ∉ s, x i = a) → Emits c x a T

theorem writes_of_supplies (L : Reader G S m) (hc : LinearWrites c)
    (h : Supplies c k L.body.forget) : L.Writes c k := by
  intro b hb T ht x a hx
  rw [Net.path_eq_span_histories _ _ L.once] at ht
  refine Submodule.span_induction (p := fun M _ => Emits c x a M) ?_ ?_ ?_ ?_ ht
  · rintro _ ⟨d, i, rfl⟩
    have hn := (L.shared b).trans hb
    refine h (L.body.fired b) (L.damaged b) (by omega) _ (L.body.run_branch b d i) x a ?_
    intro j hj
    exact hx j (by simpa [damaged] using hj)
  · exact ⟨0, hc.1, fun _ => rfl⟩
  · rintro M N _ _ ⟨E, he, hm⟩ ⟨F, hf, hn⟩
    refine ⟨E + F, hc.2.1 _ _ he hf, ?_⟩
    intro y
    exact congrArg₂ (· + ·) (hm y) (hn y)
  · rintro z M _ ⟨E, he, hm⟩
    refine ⟨z • E, hc.2.2 _ _ he, ?_⟩
    intro y
    exact congrArg (z • ·) (hm y)

end Reader

/-!
## Making room for future decoders

Enlarging the child slot type preserves every local proof, the
companion alignment, and the schedule. No operation is inserted
at an unused slot.
-/

namespace Book

variable {w p : ℕ} (u : Script G S S)

def keep (m : ℕ) : Fin m ↪ Fin (Reader.slots u m) :=
  ⟨fun i => ⟨i.val, by unfold Reader.slots; omega⟩,
    fun _ _ h => Fin.ext (congrArg (@Fin.val (Reader.slots u m)) h)⟩

def room (P : Book G S m) (u : Script G S S) : Book G S (Reader.slots u m) where
  recipe g := (P.recipe g).index (keep u m)

theorem LocalRule.room (h : P.LocalRule c.cut k) :
    (P.room u).LocalRule c.cut k := by
  intro g a ha
  rw [Book.room, Net.path_index]
  exact h g _ ((tally_index (keep u m) a).trans ha)

theorem Aligned.room {D : Companion G} (h : P.Aligned D) :
    (P.room u).Aligned D := fun e => (h e).index (keep u m)

theorem Schedule.room (h : P.Schedule w p) : (P.room u).Schedule w p where
  once g := by
    rw [Book.room, Net.events_index]
    exact (h.once g).map (keep u m).injective
  timed g := (Net.timed_index _ _).mpr (h.timed g)
  ticks g := (Net.ticks_index _ _).trans (h.ticks g)
  space g := (Net.space_index _ _).trans_le (h.space g)

end Book

end

end FTQCLean.AharonovBenOr.LevelReduction
