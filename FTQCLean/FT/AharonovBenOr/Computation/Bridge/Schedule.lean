/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Bridge.DoubledAlphabet
import FTQCLean.FT.AharonovBenOr.Computation.Interface.OpenHardware

/-!
# The protected circuit on another universal hardware

Comparison and readout tests across the change of local dimension, and the physical layout of the
digit circuit with its noise estimates and its space, time and gate counts.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Transit

open Selector PhysicalClock SupportedChannel

section

open Seam SignedClock

variable {c : Code Q S} {v : Script H S S} {P : Book G S m} {R : Reader G S m}
    {E : Ports}

/-!
## The comparison after a fixed input need only preserve one diagonal entry
-/

section

variable [DecidableEq O] [DecidableEq J] [Fintype J] [DecidableEq (sites m r J)]
    {u : Net G J start B} {t : Chain m w r (univ : Finset J)}

theorem closed (ht : Strong c v P u t)
    {F : Finset (sites m r J)} (he : t.coarse (slotsWire m r J) F = ∅)
    (y : Wire (region S r start) Q) (f : Wire B Q → O)
    {L : Pull Q (region S r start) (region S r B)}
    (hl : L ∈ (P.compile r u).full (G.intact _) (fun j => decide (j ∈ F)))
    (hn : L 1 y y = 1) (z : O) :
    (L ((repeatedRead c v r B).adjoint.map (test f z)) y y).re = u.expected f z := by
  have hh := region_empty S start r ⟨fun i => Empty.elim i⟩
  let _ : Unique (Wire (region S r start) Q) :=
    ⟨⟨y⟩, fun _ => funext fun i => (hh.false i).elim⟩
  have ho : L 1 = 1 := by
    ext i j
    rw [Subsingleton.elim i y, Subsingleton.elim j y, Matrix.one_apply_eq, hn]
  rw [← slot_record F] at hl
  have hp := ht _ he L hl ho (test f z)
  rw [Net.expected, born, Terminal.Records.mass_at, ← hp,
    ← (repeatedEncode c r start).trace_map_mul, repeated_closed,
    Matrix.one_mul, Matrix.trace, Fintype.sum_unique]
  rfl

end

/-!
## The comparison map is evaluated on actual hardware digits
-/

section

variable (a : Adapter Q (words E T)) [DecidableEq O]

def repack (D : Device Q B F) : Device T (grid B E) (grid F E) :=
  (injectDigits a F).comp (extract a D)

omit [DecidableEq O] in
theorem repack_tp {D : Device Q B F} (h : D.IsTP) : (repack a D).IsTP :=
  (injectDigits_tp a F).comp (extract_tp a h)

theorem inject_test (f : Wire F Q → O) (z : O) :
    (injectDigits a F).adjoint.map (test (f ∘ a.read) z) = test f z := by
  have he : test (f ∘ a.read) z =
      ((a.unpack _).adjoint.map (test f z)).submatrix (collect F E T) (collect F E T) := by
    rw [a.unpack_test]
    change test ((f ∘ a.output) ∘ collect F E T) z = _
    ext i j
    simp [test, Matrix.diagonal_apply]
  rw [injectDigits, he, pull_reindex, a.pack_unpack_pull]
  rfl

theorem repack_born (D : Device Q B F) (f : Wire F Q → O) (M : Act T (grid B E) (grid B E)) :
    born (f ∘ a.read) ((repack a D).map M) = born f ((extract a D).map M) := by
  funext z
  rw [repack, KrausFamily.map_comp, born, born, ← trace_test, ← trace_test,
    Matrix.trace_mul_comm, (injectDigits a F).trace_map_mul, inject_test,
    Matrix.trace_mul_comm]

omit [DecidableEq O] in
theorem unpack_one (B : Ports) : (a.unpack B).adjoint.map 1 = 1 := by
  simpa only [KrausFamily.map_apply, KrausFamily.adjoint, Matrix.mul_one,
    Matrix.conjTranspose_conjTranspose, KrausFamily.effect] using
    KrausFamily.isTP_iff_effect_eq_one.mp (a.unpack_tp B)

end

/-!
## Changing the alphabet at the first occupied gates
-/

section

variable (a : Adapter Q (words E T))

theorem lifted (u : Net G J A B) (h : J → Bool)
    (p : InputMap.Plan T (grid A E)) (y : Wire (grid A E) T)
    (x : Wire A Q) (hy : InputMap.value p y = a.load x)
    {K : Device T (grid A E) (grid B E)}
    (hk : ((a.expand u).primeInputs p).Supports ((InputMap.alphabet (a.gates G)).intact _) h K) :
    ∃ M, Point.Matches y (a.load x) K.adjoint.map M ∧
      gather M ∈ (u.guard a).full ((G.guard a).intact _) h ∧
      a.lowerPull (gather M) ∈ u.full (G.intact J) h ∧
      a.lowerPull (gather M) 1 x x = 1 := by
  obtain ⟨M, hm, he⟩ := Net.prime_full _ p h y hk.mem
  rw [hy] at he
  have hh := Net.unroll_full h (u.guard a) hm
  refine ⟨_, he, hh, lower_full a u h hh, ?_⟩
  rw [a.lowerPull_apply, a.pack_pull, unpack_one, gather_one, blocks, Matrix.submatrix_apply]
  change M 1 (a.load x) (a.load x) = 1
  rw [← he, pull_one _ hk.tp, Matrix.one_apply_eq]

theorem later (u : Net G J B B) (h : J → Bool)
    {K : Device T (grid B E) (grid B E)}
    (hk : ((a.expand u).primeInputs none).Supports ((InputMap.alphabet (a.gates G)).intact _)
      h K) :
    gather K.adjoint.map ∈ (u.guard a).full ((G.guard a).intact _) h ∧
      gather K.adjoint.map 1 = 1 := by
  have hm := hk.mem
  rw [Net.prime_none] at hm
  refine ⟨Net.unroll_full h (u.guard a) hm, ?_⟩
  rw [gather_one, pull_one _ hk.tp, blocks, Matrix.submatrix_one_equiv]

end

/-!
## Two comparisons across the change of local dimension
-/

section

variable [DecidableEq J] [DecidableEq O]

/-- Comparison with the ideal computation uses the compressed map.
The terminal is compared on the large alphabet so that leakage through
the handoff remains in the same execution. -/
structure Probe (a : Adapter Q T) (u : Net G J C B) (v : Net G J B B) (D : Device Q B F)
    (x : Wire C Q) (f : Wire F Q → O) (g : Wire B Q → O) (ideal : O → ℝ)
    (first last : Finset J → Prop) : Prop where
  compare : ∀ E, first E → ∀ L ∈ u.full (G.intact J) (fun j => decide (j ∈ E)),
    L 1 x x = 1 → ∀ z, (L (D.adjoint.map (test f z)) x x).re = ideal z
  read : ∀ E, last E →
    ∀ L ∈ (u.guard a).full ((G.guard a).intact _) (fun j => decide (j ∈ E)),
    ∀ M ∈ (v.guard a).full ((G.guard a).intact _) (fun j => decide (j ∈ E)),
      M 1 = 1 → ∀ z, L (M (test (g ∘ a.output) z)) =
        L ((a.unpack _).adjoint.map (D.adjoint.map (test f z)))

variable {a : Adapter Q (words E T)} {u : Net G J C B} {d' : Net G J B B} {D : Device Q B F}
    {x : Wire C Q} {f : Wire F Q → O} {g : Wire B Q → O} {ideal : O → ℝ}
    {first last : Finset J → Prop}

theorem Probe.digits (h : Probe a u d' D x f g ideal first last)
    (p : InputMap.Plan T (grid C E)) (y : Wire (grid C E) T)
    (hy : InputMap.value p y = a.load x) :
    Trial ((a.expand u).primeInputs p) ((a.expand d').primeInputs none) (repack a D)
      y (f ∘ a.read) (g ∘ a.read) ideal first last := by
  constructor
  · intro E he X hx
    obtain ⟨M, hM, _, hm, h₁⟩ := lifted a u _ p y x hy hx
    rw [repack_born]
    funext z
    have hc := h.compare E he _ hm h₁ z
    rw [a.lowerPull_apply, a.pack_pull] at hc
    exact (extract_at a D x f y hM z).trans hc
  intro E he X Y hx hy'
  obtain ⟨M, hM, hm, _⟩ := lifted a u _ p y x hy hx
  obtain ⟨hn, h₁⟩ := later a d' _ hy'
  rw [← KrausFamily.map_comp, matched_outcome a x g y (matched_extend a x y hM Y),
    gather_chain, repack_born]
  funext z
  rw [Point.outcome, LinearMap.comp_apply, h.read E he _ hm _ hn h₁, extract_at a D x f y hM]

end

/-!
## Retaining an observable through arbitrary marked preparation
-/

section

variable {h : J → Bool} {U V : O → Act Q B B} {u : Net G J A B}

def Agrees (u : Net G J A B) (h : J → Bool) (U V : O → Act Q B B) :=
  ∀ L ∈ u.full (G.intact J) h, ∀ z, L (U z) = L (V z)

theorem Agrees.prefixed (hu : Agrees u h U V) (b : Net G J C A) :
    Agrees (b.thenDo u) h U V := by
  intro L hl z
  refine Submodule.span_induction (p := fun (M : Pull Q C B) _ => M (U z) = M (V z))
    ?_ ?_ ?_ ?_ hl
  · rintro _ ⟨M, _, N, hn, rfl⟩
    exact congrArg M (hu _ hn z)
  · rfl
  · intro M N _ _ hm hn
    rw [LinearMap.add_apply, LinearMap.add_apply, hm, hn]
  · intro c M _ hm
    rw [LinearMap.smul_apply, LinearMap.smul_apply, hm]

theorem Agrees.rewired (hu : Agrees u h U V) (i : C ≃ A) :
    Agrees (u.wires i (Equiv.refl _)) h U V := by
  rintro _ ⟨M, hm, rfl⟩ z
  change rename i i (M (U z)) = rename i i (M (V z))
  rw [hu _ hm z]

theorem guarded_menu (a : Adapter Q T) (x : Q) (u : Net G J A B) (h : J → Bool) :
    ((Selector.embed x u).guard a).full (((menu G x).guard a).intact J) h =
      (u.guard a).full ((G.guard a).intact J) h := by
  induction u with
  | gate => rfl
  | thenDo _ _ hu hv | both _ _ hu hv =>
    rw [Selector.embed, Net.guard, Net.guard, Net.full, Net.full, hu, hv]
  | wires _ _ _ hu => rw [Selector.embed, Net.guard, Net.guard, Net.full, Net.full, hu]

variable {x : Q} (z : Stored.Relay x t) [DecidableEq J] [Fintype J]
    (b : Net G J C (grid Q S)) (hg : G.Bounded k) (hb : b.events.Nodup)
    (F : Finset (Names z S J))

theorem guarded_follow (a : Adapter Q T) (p : Net G J A B) :
    ((continueOn z S p).guard a).full (((menu G x).guard a).intact _)
      (fun j => decide (j ∈ F)) ≤
      (p.guard a).full ((G.guard a).intact J)
        (fun j => decide (j ∈ Selector.project z b hg hb F)) := by
  rw [continueOn, Net.guard_index, Net.full_index _ (left z S J) _
    ((fun j => decide (j ∈ F)) ∘ left z S J) (fun _ _ => rfl), guarded_menu]
  exact Net.full_widen (fun i hi => Bool.eq_false_iff.mpr fun hj =>
    of_decide_eq_false hi (project_self z b hg hb F i (of_decide_eq_true hj)))
    (fun _ _ _ => rfl) _

end

/-!
## Reading the continuation before any assumption on its incoming state
-/

section

variable [DecidableEq O] [Finite O] [DecidableEq J] [Fintype J]
    [DecidableEq (sites m r J)] [Nonempty S] [Nonempty B]
    {u : Net G J A B} {o : B ↪ J} {U : Finset J} {s : Chain m w r U}
    {d' : Net G (sites m r J) (region S r B) (region S r B)}

theorem visible (a : Adapter Q T) (hs : Visible c v P R u o s)
    (ha : ((Terminal.root G o).compile P R r).body = some d')
    {F : Finset (sites m r J)} (he : s.coarse (slotsWire m r J) F = ∅)
    (f : Wire B Q → O)
    {M : Pull T (region S r B) (region S r B)}
    (hm : M ∈ (d'.guard a).full ((G.guard a).intact _) (fun j => decide (j ∈ F)))
    (h₁ : M 1 = 1) :
    Agrees ((P.compile r u).guard a) (fun j => decide (j ∈ F))
      (fun z => M (test ((f ∘ R.ballot r B) ∘ a.output) z))
      (fun z => (a.unpack _).adjoint.map ((repeatedRead c v r B).adjoint.map (test f z))) := by
  rw [← slot_record F] at hm ⊢
  have hh := (hs _ he O f).guard a
  have hM : M ∈ LevelReduction.cross
      ((((Terminal.root G o).compile P R r).guard a).directions
        (flatten m r (marks (pull (slotsWire m r J) F)))) := by
    rw [Terminal.directions, Terminal.guard, ha]
    exact Net.full_le _ _ hm
  intro L hl z
  exact hh.pull_complete hM h₁ (Net.full_le _ _ hl) z

end

/-!
## Independent comparison and readout tests on the same fault ledger
-/

section

open Release

variable [DecidableEq J] [Fintype J] [DecidableEq (sites m r (J ⊕ B))]
    [Finite O] [DecidableEq O] [Nonempty S] [Nonempty B]
    {u : Net G J start (grid Q A)} {p : Net G J (grid Q A) B}
    {d' : Net G (sites m r (J ⊕ B)) (region S r B) (region S r B)}
    {x : Q} {b : Wire A Q}

variable [Fintype (sites m r (J ⊕ B))] [Nonempty (region S r A).Carrier]

theorem probe (a : Adapter Q T)
    (h : StrongTests c v P R (front (chosenRun u x b p)) (Release.leaf J B) w r)
    (hp : StrongTests c v P R (front p) (Release.leaf J B) w r)
    (ha : (tail P R r (u.thenDo p)).body = some d')
    (z : Stored.Relay x t) (hg : G.Bounded k) (hu : (bankOut P r u B).events.Nodup)
    (y : Wire (region S r start) Q) (f : Wire B Q → O) :
    ∃ (l : Chain m w r (univ : Finset (J ⊕ B))) (U : Finset (J ⊕ B)) (s : Chain m w r U),
      Probe a (Selector.run z (bankOut P r u B) (receiving P r p))
        (continueOn z (region S r A) d') (repeatedRead c v r B)
        (b ∘ fromPin S A r z) f (f ∘ R.ballot r B) ((chosenRun u x b p).expected f)
        (fun E => l.coarse (slotsWire m r (J ⊕ B))
          (Selector.project z (bankOut P r u B) hg hu E) = ∅)
        (fun E => s.coarse (slotsWire m r (J ⊕ B))
          (Selector.project z (bankOut P r u B) hg hu E) = ∅) := by
  obtain ⟨l, _, _, hl, _⟩ := h
  obtain ⟨_, U, s, _, hs⟩ := hp
  rw [← atPins S r z b y]
  refine ⟨l, U, s, ?_, ?_⟩
  · intro E he L hm h₁ i
    have hh := run_full z (bankOut P r u B) hg hu (Entrance.repetition S r b)
      (F := E) (h := fun j => decide (j ∈ E))
      (fun _ hj => of_decide_eq_true hj) (receiving P r p) hm
    rw [← Release.expected]
    exact closed hl he y f (chosen_full P r u p x b _ hh) h₁ i
  intro E he L hL M hM h₁
  have hm := guarded_follow z (bankOut P r u B) hg hu E a d' hM
  have hh := (visible a hs ha he f hm h₁).rewired (Seam.columns Q S r A)
  refine Agrees.prefixed (u := (continueOn z (region S r A) (receiving P r p)).guard a)
    (U := fun j => M (test ((f ∘ R.ballot r B) ∘ a.output) j))
    (V := fun j => (a.unpack _).adjoint.map ((repeatedRead c v r B).adjoint.map (test f j)))
    ?_ ((board z (region S r A) _ (bankOut P r u B)).guard a) _ hL
  exact fun _ hk => hh _ (guarded_follow z (bankOut P r u B) hg hu E a (receiving P r p) hk)

end

/-!
## Packing occupied digit gates into one calibrated hardware circuit
-/

section

variable {a : Adapter Q (words E T)} {u : Net G J C B} {d' : Net G J B B} {D : Device Q B F}
    {x : Wire C Q} {f : Wire F Q → O} {g : Wire B Q → O} {ideal : O → ℝ}
    [Fintype O] [DecidableEq O] [Fintype J] [DecidableEq J] [DecidableEq I] [Fintype I]
    [DecidableEq L] [Fintype L] {U V : Finset I} {δ : ℝ} {Y : Alphabet T}

def adapt (a : Adapter Q (words E T)) (u : Net G J C B) (p : InputMap.Plan T (grid C E)) :=
  (a.expand u).primeInputs p

omit [Fintype J] [DecidableEq J] in
theorem adapt_events (a : Adapter Q (words E T)) (u : Net G J C B)
    (p : InputMap.Plan T (grid C E)) : (adapt a u p).events = u.events := by
  rw [adapt, Net.prime_events, a.events]

theorem Probe.deploy (l : Chain m w r U) (s : Chain m w r V)
    (wire : I × Address m r → Option L) (hw : ReuseLE wire 1)
    {φ : Finset J → Finset L}
    (h : Probe a u d' D x f g ideal (fun E => l.coarse wire (φ E) = ∅)
      (fun E => s.coarse wire (φ E) = ∅))
    (hc : Converts φ δ (strength m w)) (hδ : 0 ≤ δ) (h1 : δ ≤ 1)
    (hn : (u.thenDo d').events.Nodup) (hd : D.IsTP) (hi : IsProbDist ideal)
    (p : InputMap.Plan T (grid C E)) (y : Wire (grid C E) T)
    (hy : InputMap.value p y = a.load x) (hb : limit n ≤ δ)
    (Z : JointBackend (InputMap.alphabet (a.gates G)) Y n)
    (b : Z.compiler.Schedule (adapt a (u.thenDo d') p).packed true) :
    b.rows.Accurate y (g ∘ a.read) ideal Z.threshold (2 * amount m w r (Fintype.card I)) ∧
    b.rows.net.LocalOutput y (g ∘ a.read) ideal Z.threshold
      (2 * amount m w r (Fintype.card I)) := by
  have he := (h.digits p y hy).packed
  let z := adapt a (u.thenDo d') p
  have hz : z.events.Nodup := by
    unfold z
    rwa [adapt_events]
  have hh := (packed_bound z hδ h1).thenMap hc
  exact Trial.deploy l s wire hw he hh (Net.packed_numbered hz)
    (repack_tp a hd) hi hb Z b

end

section

variable (g : Adapter Q (words E T)) (a : Adapter T (words X Q)) {Y : Alphabet T}

/-!
## Literal copies at the physical interface, including the first-gate recoding
-/

section

def pins (E : Ports) (j : C → grid A X) : grid C E → A :=
  fun i => (j i.1).1

def recode (j : C → grid A X) : InputMap.Plan T (grid C E) :=
  some fun i y => g.embed (a.embed y (j i.1).2) i.2

theorem recode_load (j : C → grid A X) (x : Wire A T) :
    InputMap.value (recode g a j) (x ∘ pins E j) = g.load (a.load x ∘ j) := rfl

variable [DecidableEq J]

def install (u : Net G J C B) (j : C → grid A X) :=
  (adapt g u (recode g a j)).packed

theorem install_numbered (u : Net G J C B) (j : C → grid A X) (hn : u.events.Nodup) :
    (install g a u j).Numbered := by
  apply Net.packed_numbered
  rwa [adapt_events]

theorem install_timed (u : Net G J C B) (j : C → grid A X) (ht : u.Timed) :
    (install g a u j).Timed := by
  rw [install, Net.packed_timed, adapt, Net.prime_timed, g.timed]
  exact ht

theorem install_sizes (u : Net G J C B) (j : C → grid A X) :
    (install g a u j).space = u.space * Fintype.card E ∧
    (install g a u j).ticks = u.ticks ∧
    (install g a u j).events.length = u.events.length := by
  rw [install, Net.packed_space, Net.packed_ticks, Net.packed_length,
    adapt_events, adapt, Net.prime_space, Net.prime_ticks, g.space, g.ticks]
  exact ⟨rfl, rfl, rfl⟩

def display (u : Net G J C B) (j : C → grid A X) (f : Wire B Q → Wire (grid F X) Q)
    (Z : JointBackend (InputMap.alphabet (g.gates G)) Y n)
    (q : Z.compiler.Schedule (install g a u j) true) : Seam.Panel Y A F :=
  ⟨_, _, Ports.of _, q.rows, pins E j, a.read ∘ f ∘ g.read⟩

end

section

open Release

variable [DecidableEq J] [Fintype J] [DecidableEq (sites m r (J ⊕ grid B X))]
    [Nonempty S] [Nonempty A] [Nonempty B] [Nonempty X]
    (P : Book G S m) (R : Reader G S m)
    (u : Net G J start (grid Q (grid A X))) (p : Net G J (grid Q (grid A X)) (grid B X))
    {d' : Net G (sites m r (J ⊕ grid B X)) (region S r (grid B X)) (region S r (grid B X))}
    (x : Q)

/-!
## The installed circuit includes both the selector and the terminal body
-/

def bundle (r : ℕ)
    (d' : Net G (sites m r (J ⊕ grid B X)) (region S r (grid B X)) (region S r (grid B X))) :=
  let _ := occupied (A := grid A X) (S := S) r
  finished (cold P r u (grid B X) x) (bankOut P r u (grid B X)) (receiving P r p) d'

def schedule (r : ℕ) [DecidableEq (sites m r (J ⊕ grid B X))]
    (d' : Net G (sites m r (J ⊕ grid B X)) (region S r (grid B X)) (region S r (grid B X))) :=
  install g a (bundle P u p x r d') (fromPin S _ r (cold P r u (grid B X) x))

def panel (Z : JointBackend (InputMap.alphabet (g.gates (menu G x))) Y n)
    (q : Z.compiler.Schedule (schedule g a P u p x r d') true) : Seam.Panel Y A B :=
  display g a (bundle P u p x r d') (fromPin S _ r (cold P r u (grid B X) x))
    (R.ballot r (grid B X)) Z q

omit [DecidableEq J] [Fintype J] [Nonempty B] in
theorem occupied_rows
    (ho : (original (bankOut P r u (grid B X)) (receiving P r p) d').events.Nodup)
    (ht : (original (bankOut P r u (grid B X)) (receiving P r p) d').Timed) :
    (schedule g a P u p x r d').Numbered ∧ (schedule g a P u p x r d').Timed := by
  let _ := occupied (S := S) (A := grid A X) r
  have hh := finished_time (cold P r u (grid B X) x)
    (bankOut P r u (grid B X)) (receiving P r p) d' ht rfl
  exact ⟨install_numbered g a _ _ (finished_once _ _ _ _ ho), install_timed g a _ _ hh.1⟩

/-!
## One chosen hardware schedule for every input and observable
-/

section

variable [Fintype O] [DecidableEq O]

theorem panel_report (hr : RecoveryRange c v)
    (hg : G.Bounded k) (hn : limit n ≤ tolerance Q k (strength m w))
    (hm : (original (bankOut P r u (grid B X)) (receiving P r p) d').events.Nodup)
    (ha : (tail P R r (u.thenDo p)).body = some d')
    (Z : JointBackend (InputMap.alphabet (g.gates (menu G x))) Y n)
    (q : Z.compiler.Schedule (schedule g a P u p x r d') true)
    (b : Wire A T) (f : Wire B T → O)
    (h : StrongTests c v P R (front (chosenRun u x (a.load b) p))
      (Release.leaf J (grid B X)) w r)
    (hp : StrongTests c v P R (front p) (Release.leaf J (grid B X)) w r) :
    (panel g a P R u p x Z q).Gives b f
      ((chosenRun u x (a.load b) p).expected (f ∘ a.read)) Z.threshold
      (2 * amount m w r (Fintype.card (J ⊕ grid B X))) := by
  let _ : Nonempty Q := ⟨x⟩
  let _ := occupied (A := grid A X) (S := S) r
  let _ := Fintype.ofEquiv ((J ⊕ grid B X) × Address m r) (address m r (J ⊕ grid B X)).symm
  let z := cold P r u (grid B X) x
  let i := bankOut P r u (grid B X)
  let j := fromPin S (grid A X) r z
  let δ := tolerance Q k (strength m w)
  have hδ : 0 ≤ δ := (limit_pos n).le.trans hn
  have hb : δ ≤ Stored.ceiling := tolerance_small _ _ _
  have h₁ : δ ≤ 1 := by linarith [Stored.ceiling_le]
  have hu := prefix_once i (receiving P r p) d' hm
  obtain ⟨l, U, s, ht⟩ := probe g h hp ha z hg hu (fun _ => x) (f ∘ a.read)
  have hc : Converts (Selector.project z i hg hu) δ (strength m w) :=
    fun _ _ _ _ _ h₁ h₂ => projected_bound z i hg hu
      (memory_charge x _ hδ hb) hδ (strength_pos _ _).le (strength_le _ _) le_rfl h₁ h₂
  exact ht.deploy l s _ (slots_once m r (J ⊕ grid B X)) hc hδ h₁
    (finished_once _ _ _ _ hm) (hr.repeatedRead_tp _ _) (Net.expected_dist _ _)
    (recode g a j) (b ∘ pins E j) (recode_load g a j b) hn Z q

end

/-!
## Space, time, gate, and pin counts through both register conversions
-/

def charges (S E : Ports) (r m d K T s W D : ℕ)
    (u : Net G J start (grid Q (grid A X))) (p : Net G J (grid Q (grid A X)) (grid B X))
    (z : Seam.Panel Y A B) :=
  let c := Fintype.card (grid A X) * Fintype.card S ^ r
  let l := Stored.allowance (u.ticks * d ^ r)
  z.Fits (c * l * Fintype.card E)
    (Fintype.card (grid B X) * Fintype.card S ^ r * Fintype.card E)
    (((u.thenDo p).space * K ^ r + c * (l + (1 + Fintype.card Q))) * (Fintype.card E * W))
    (((u.thenDo p).ticks * T ^ r + 1) * D)
    ((Fintype.card (J ⊕ grid B X) * m ^ r + c * (l + 1)) * s)

omit [DecidableEq J] in
theorem panel_cost (hs : P.Schedule d b)
    (hn : (u.thenDo p).events.Nodup) (ht : (u.thenDo p).Timed)
    (ha : (tail P R r (u.thenDo p)).body = some d')
    (Z : JointBackend (InputMap.alphabet (g.gates (menu G x))) Y n)
    (q : Z.compiler.Schedule (schedule g a P u p x r d') true) :
    charges S E r m d (max b R.body.space) (d + R.body.ticks)
      Z.slots Z.width Z.ticks u p (panel g a P R u p x Z q) := by
  let _ := occupied (A := grid A X) (S := S) r
  obtain ⟨ho, hz, hS, hT, hV⟩ := prepare_cost P R r u p hs hn ht ha
  obtain ⟨h₁, h₂⟩ := occupied_rows g a P u p x ho hz
  obtain ⟨h₃, h₄, h₅, h₆, h₇⟩ := Z.costs q h₁.once h₂
  let z := cold P r u (grid B X) x
  let j := bankOut P r u (grid B X)
  let l := receiving P r p
  let N := finished z j l d'
  obtain ⟨hW, hD, hN⟩ := install_sizes g a N (fromPin S _ r z)
  have he : j.ticks = u.ticks * d ^ r := bank_ticks P r u hs
  refine ⟨h₃, h₄, ?_, ?_, ?_, ?_, ?_⟩
  · have hh : Fintype.card (side (grid z.pins (region S r (grid A X))) (region S r start)) ≤
        Fintype.card (region S r start) + Fintype.card (region S r (grid A X)) *
          Stored.allowance j.ticks := board_pins z _
    refine (grid_card _ E).trans_le (Nat.mul_le_mul_right _ (hh.trans ?_))
    rw [no_pins, zero_add, Entrance.region_count, he]
  · exact (grid_card _ E).trans_le (Nat.mul_le_mul_right _
      (Entrance.region_count S (grid B X) r).le)
  · refine h₆.trans ((congrArg (· * Z.width) hW).trans_le ?_)
    rw [Nat.mul_assoc]
    have hh := finished_space (memory x j.ticks j.ticks_pos) j l d'
    refine Nat.mul_le_mul_right _ (hh.trans (Nat.add_le_add hS ?_))
    rw [Entrance.region_count, he]
  · refine h₅.le.trans (Nat.mul_le_mul_right _ (hD.trans_le ?_))
    exact (finished_time z j l d' hz rfl).2.trans_le (Nat.add_le_add_right hT _)
  refine h₇.trans (Nat.mul_le_mul_right _ (hN.trans_le ?_))
  have hh := finished_size (memory x j.ticks j.ticks_pos) j l d'
  refine hh.trans (Nat.add_le_add hV ?_)
  rw [Entrance.region_count, he]

end

end

/-!
## The classical reading of the output

The measured output is read by a fixed rule. It turns hardware letters into digits, takes the
vote of every block of sites, level by level, and turns the voted digits into output letters.
Only the number of levels depends on the circuit.
-/

section

/-- Finite data that reads an output at every depth: the vote in one block of sites, the
hardware letters that spell a digit, and the digits that spell an output letter. -/
structure VotingRule (T : Ports) where
  {digits : Ports}
  {block : Ports}
  {spelling : Ports}
  {word : Ports}
  vote : Wire block digits → digits
  digit : Adapter digits (words spelling T)
  letter : Adapter T (words word digits)

namespace VotingRule

/-- The recursive vote. -/
def tally (vote : Wire S Q → Q) : (r : ℕ) → (B : Ports) → Wire (region S r B) Q → Wire B Q
  | 0, _ => id
  | r + 1, B => voted vote ∘ tally vote r (grid B S)

theorem tally_ballot (R : Reader G S m) (r : ℕ) (B : Ports) :
    tally R.vote r B = R.ballot r B := by
  induction r generalizing B with
  | zero => rfl
  | succ r ih => exact congrArg (voted R.vote ∘ ·) (ih (grid B S))

/-- The letter to which a site of the recursive code belongs. -/
def root (S : Ports) : (r : ℕ) → (B : Ports) → region S r B → B
  | 0, _ => id
  | r + 1, B => fun i => (root S r (grid B S) i).1

theorem tally_local (vote : Wire S Q → Q) (r : ℕ) {B : Ports} {x y : Wire (region S r B) Q}
    (b : B) (h : ∀ i, root S r B i = b → x i = y i) :
    tally vote r B x b = tally vote r B y b := by
  induction r generalizing B with
  | zero => exact h b rfl
  | succ r ih =>
    refine congrArg vote (funext fun s => ?_)
    exact ih (B := grid B S) (b, s) fun i hi => h i (congrArg Prod.fst hi)

variable (V : VotingRule T)

/-- The physical output wires at depth `r`. -/
def wires (r : ℕ) (B : Ports) : Ports := grid (region V.block r (grid B V.word)) V.spelling

/-- The output letter to which a physical wire belongs. -/
def owner (r : ℕ) (B : Ports) (i : V.wires r B) : B := (root V.block r (grid B V.word) i.1).1

def read (r : ℕ) (B : Ports) : Wire (V.wires r B) T → Wire B T :=
  V.letter.read ∘ tally V.vote r (grid B V.word) ∘ V.digit.read

/-- An output letter is computed from its own wires alone. -/
theorem read_local (r : ℕ) {B : Ports} {x y : Wire (V.wires r B) T} (b : B)
    (h : ∀ i, V.owner r B i = b → x i = y i) : V.read r B x b = V.read r B y b := by
  refine congrArg V.letter.report (funext fun c => ?_)
  refine tally_local (B := grid B V.word) V.vote r (b, c) fun i hi => ?_
  refine congrArg V.digit.report (funext fun e => h (i, e) ?_)
  exact congrArg Prod.fst hi

/-- The rule `V` with `r` levels reads the output of the panel. -/
def Reads (r : ℕ) {Y : Alphabet T} (z : Seam.Panel Y A B) : Prop :=
  ∃ e : z.outputs ≃ V.wires r B, ∀ y, z.read y = V.read r B (y ∘ e.symm)

end VotingRule

end

/-!
## A physical layout on any chosen universal hardware
-/

section

open Target

variable {W : SetUp Q} {Y : Alphabet T} {ε μ : ℝ} {g : Adapter Q (words E T)}
    {a : Adapter T (words X Q)} {Z : Installation W S H}
    {h : Definition20 (alphabet W) W S q ℓ}

abbrev Backend (Z : Installation W S H) (g : Adapter Q (words E T)) (Y : Alphabet T) :=
  JointBackend (InputMap.alphabet (g.gates (menu (alphabet W).clocked W.blank))) Y Z.accuracy

variable {D : Backend Z g Y}
    [Nonempty S] [Nonempty A] [Nonempty B] [Nonempty X] [Fintype J]
    (u : Net (alphabet W).clocked J start (grid Q (grid A X)))
    (p : Net (alphabet W).clocked J (grid Q (grid A X)) (grid B X))

open scoped _root_.Classical in
def OnHardware (D : Backend Z g Y) (a : Adapter T (words X Q)) (r : ℕ)
    (u : Net (alphabet W).clocked J start (grid Q (grid A X)))
    (p : Net (alphabet W).clocked J (grid Q (grid A X)) (grid B X))
    (z : Seam.Panel Y A B) :=
  ∃ d', (Release.tail Z.code.book Z.code.reader r (u.thenDo p)).body = some d' ∧
    ∃ b : D.compiler.Schedule (schedule g a Z.code.book u p W.blank r d') true,
      z = panel g a Z.code.book Z.code.reader u p W.blank D b

def Costed (D : Backend Z g Y) (r : ℕ)
    (u : Net (alphabet W).clocked J start (grid Q (grid A X)))
    (p : Net (alphabet W).clocked J (grid Q (grid A X)) (grid B X))
    (z : Seam.Panel Y A B) :=
  charges S E r Z.code.slots Z.code.period (max Z.code.width Z.code.reader.body.space)
    (Z.code.period + Z.code.reader.body.ticks) D.slots D.width D.ticks u p z

/-- The reading rule of the installed code. It does not depend on the circuit. -/
def rule (Z : Installation W S H) (g : Adapter Q (words E T)) (a : Adapter T (words X Q)) :
    VotingRule T :=
  ⟨Z.code.reader.vote, g, a⟩

omit [Fintype J] in
theorem OnHardware.reads [Finite J] {z : Seam.Panel Y A B} (h : OnHardware D a r u p z) :
    (rule Z g a).Reads r z := by
  obtain ⟨_, _, _, rfl⟩ := h
  refine ⟨Equiv.refl _, fun y => ?_⟩
  exact congrArg (fun f => a.read (f (g.read y)))
    (VotingRule.tally_ballot Z.code.reader r (grid B X)).symm

omit [Fintype J] in
theorem construct [Finite J] (D : Backend Z g Y) (a : Adapter T (words X Q)) (hr : 0 < r)
    (hn : (u.thenDo p).events.Nodup) (ht : (u.thenDo p).Timed) :
    ∃ z, OnHardware D a r u p z := by
  classical
  let _ := Fintype.ofFinite J
  obtain ⟨d', ha⟩ := terminal_body Z.code.book Z.code.reader
    (Terminal.root (alphabet W).clocked (Release.leaf J (grid B X))) hr
  obtain ⟨ho, hz, _⟩ := prepare_cost Z.code.book Z.code.reader r u p Z.code.schedule hn ht ha
  obtain ⟨h₁, h₂⟩ := occupied_rows g a Z.code.book u p W.blank ho hz
  let b := D.clock _ h₂ h₁.once
  exact ⟨_, d', ha, b, rfl⟩

end

end

/-!
## Every installed layout obeys the two noise estimates
-/

section

open Seam

variable {c : Code Q S} {v : Script H S S} {P : Book G S m} {R : Reader G S m}
    {E : Ports}

open Target

variable {W : SetUp Q} {Y : Alphabet T} {ε μ : ℝ} {g : Adapter Q (words E T)}
    {a : Adapter T (words X Q)} {Z : Installation W S H}
    {h : Definition20 (alphabet W) W S q ℓ}

variable {D : Backend Z g Y}
    [Nonempty S] [Nonempty A] [Nonempty B] [Nonempty X] [Fintype J]
    (u : Net (alphabet W).clocked J start (grid Q (grid A X)))
    (p : Net (alphabet W).clocked J (grid Q (grid A X)) (grid B X))

theorem OnHardware.guarantee (hz : Z.Ready h)
    (hn : (u.thenDo p).events.Nodup) (ht : (u.thenDo p).Timed) (he : 0 < ε)
    {z : Seam.Panel Y A B}
    (ha : OnHardware D a (depth 1 (Fintype.card (J ⊕ grid B X)) (precision ε)) u p z) :
    Costed D (depth 1 (Fintype.card (J ⊕ grid B X)) (precision ε)) u p z ∧
      ∀ (b : Wire A T) (O : Type) [Fintype O] [DecidableEq O] (f : Wire B T → O),
        z.Gives b f ((chosenRun u W.blank (a.load b) p).expected (f ∘ a.read))
          D.threshold (ε / 2) := by
  classical
  let r := depth 1 (Fintype.card (J ⊕ grid B X)) (precision ε)
  let P := Z.code.book
  let R := Z.code.reader
  obtain ⟨d', ha, b, rfl⟩ := ha
  obtain ⟨ho, _⟩ := prepare_cost P R r u p Z.code.schedule hn ht ha
  refine ⟨panel_cost g a P R u p W.blank Z.code.schedule hn ht ha D b, ?_⟩
  intro y O _ _ f
  have hc := hz.1 _ _ _ (chosenRun u W.blank (a.load y) p) hn ht r
  have hp := hz.1 _ _ _ p (List.nodup_append.mp hn).2.1 ht.2 r
  have hh := panel_report g a P R u p W.blank h.range (clocked_arity h.universal) hz.2
    ho ha D b y f hc hp
  refine hh.transfer (δ := 0) ?_ ?_
  · simp [statDist]
  rw [add_zero]
  exact amount_at_depth _ _ _ he

end

end Transit

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
