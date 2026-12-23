/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Recast.TimeSlices
import FTQCLean.FT.AharonovBenOr.Computation.DigitPress.Compiler

/-!
# A computation code over another gate set

Procedures of Definition 20 rewritten in an equivalent gate set, with the same path growth, and the
resulting threshold and polynomial-time compilation.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Recast

variable {E D : Ports} {W : Target.SetUp Q}

/-!
## A change in occupied slot numbering preserves all joint noise choices
-/

section

open Seam

theorem slide [Nonempty Q] {u : Rows G (Fin m) A B} {v : Rows G (Fin n) A B}
    {w : Net G (Fin n) A B} (e : Fin n ≃ Fin m)
    (h : Reorders (w.index e) u.net) (k : Reorders w v.net) (hn : w.events.Nodup)
    (a : Fin m → Bool) (b : Fin n → Bool) (hab : ∀ j, a (e j) = b j)
    (L : Transfer Q A B) : Permitted u a L ↔ Permitted v b L := by
  have hs := reorder_names h Fin.val
  rw [Net.index_twice] at hs
  have hs' := reorder_names k (Fin.val ∘ e)
  let p := fun i : ℕ => if hi : i < m then a ⟨i, hi⟩ else false
  refine cuts hs hs' ?_ p a b ?_ ?_ L
  · rw [Net.events_index]
    exact hn.map (Fin.val_injective.comp e.injective)
  · intro j
    simp [p]
  intro j
  simp [p, hab]

end

/-!
## Matching the two canonical procedure address spaces
-/

section

open Script

/-- An equivalence of occurrence trees, before the independent choices
of numerical slots made by the two physical schedules. -/
theorem SameSites.address {u : Script G A B} {v : Script H A B} (h : SameSites u v) :
    ∃ e : (tag u).keys ≃ (tag v).keys,
      ∀ (n : ℕ) (x : (tag u).keys → Fin n) (y : (tag v).keys → Fin n),
        (∀ j, x j = y (e j)) → SameSites (name u x) (name v y) := by
  induction h with
  | gate j g a i o eq =>
    refine ⟨Equiv.refl _, fun n x y h => ?_⟩
    change SameSites (.gate (x ()) g) ((Net.gate (y ()) a).wires i o)
    rw [h ()]
    exact .gate _ _ _ _ _ eq
  | seq _ _ h k =>
    obtain ⟨e, he⟩ := h
    obtain ⟨f, hf⟩ := k
    refine ⟨Equiv.sumCongr e f, fun n x y h => ?_⟩
    rw [name_seq, name_seq]
    exact (he _ _ _ (fun j => h (.inl j))).seq (hf _ _ _ (fun j => h (.inr j)))
  | par _ _ h k =>
    obtain ⟨e, he⟩ := h
    obtain ⟨f, hf⟩ := k
    refine ⟨Equiv.sumCongr e f, fun n x y h => ?_⟩
    rw [name_pair, name_pair]
    exact (he _ _ _ (fun j => h (.inl j))).par (hf _ _ _ (fun j => h (.inr j)))
  | ports _ i o h =>
    obtain ⟨e, he⟩ := h
    refine ⟨e, fun n x y h => ?_⟩
    rw [name_wire, name_wire]
    exact (he n x y h).ports i o

def numbering (u : Script G A B) : (tag u).keys ≃ Fin u.events.length :=
  Equiv.ofBijective (slot u le_rfl) ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨(slot u le_rfl).injective, (tag u).size.trans (Fintype.card_fin _).symm⟩)

theorem SameSites.placed {u : Script G A B} {v : Script H A B} (h : SameSites u v) :
    ∃ e : Fin v.events.length ≃ Fin u.events.length,
      SameSites (place u le_rfl) ((place v le_rfl).index e) := by
  obtain ⟨p, hp⟩ := h.address
  let e := (numbering v).symm.trans (p.symm.trans (numbering u))
  refine ⟨e, ?_⟩
  rw [place, place, Net.index_twice]
  refine hp _ _ _ (fun j => ?_)
  change numbering u j =
    numbering u (p.symm ((numbering v).symm (numbering v (p j))))
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]

end

/-!
## One injection of occupied locations for both old and augmented paths
-/

section

variable {u : Rows G (Fin m) A B} {v : Rows H (Fin n) A B}

theorem ledger (e : Fin n ≃ Fin m) (he : (v.net.events.map e).Perm u.net.events) :
    ∃ r : v.net.Live ↪ u.net.Live, ∀ (F : Finset v.net.Live) (j : Fin n),
      u.flags (F.map r) (e j) = v.flags F j := by
  let r : v.net.Live ↪ u.net.Live :=
    ⟨fun i => ⟨e i.val, List.mem_toFinset.mpr (he.mem_iff.mp
      (List.mem_map.mpr ⟨i.val, List.mem_toFinset.mp i.property, rfl⟩))⟩,
      fun i j h => Subtype.ext (e.injective (congrArg Subtype.val h))⟩
  refine ⟨r, fun F j => ?_⟩
  rw [Rows.flags, Rows.flags, Finset.map_map]
  apply decide_eq_decide.mpr
  rw [mem_map, mem_map]
  exact exists_congr fun i => and_congr_right fun _ => e.injective.eq_iff

/-- The same renaming works on every old and augmented path, with the
actual existentially chosen time cuts on both sides. -/
theorem SameSites.schedule_match [Nonempty Q] {x : Script G A B} {y : Script H A B}
    (h : SameSites x y) (ht : x.Timed) :
    let a := schedule x ht
    let b := schedule y (h.timed ht)
    ∃ r : b.net.Live ↪ a.net.Live, ∀ F L,
      Permitted a (a.flags (F.map r)) L ↔ Permitted b (b.flags F) L := by
  intro a b
  obtain ⟨e, hp⟩ := h.placed
  have ha : Reorders (Script.place x le_rfl) a.net := Net.timeline_spec _ _
  have hb : Reorders (Script.place y le_rfl) b.net := Net.timeline_spec _ _
  obtain ⟨_, hz, hk⟩ := hp.reorder ha
  obtain ⟨t, rfl, hm⟩ := align a hk
  have he : (b.net.events.map e).Perm a.net.events := by
    refine (hb.events.symm.map e).trans ?_
    rw [← Net.events_index, hk.events]
    exact hz.events
  obtain ⟨r, hr⟩ := ledger (u := a) (v := b) e he
  refine ⟨r, fun F L => (hm _ _).trans ?_⟩
  exact slide e hz hb (Script.place_once _ _) _ _ (hr F) L

end

/-!
## Path growth for the translated procedure on the actual schedule
-/

section

variable {p : A → J} {s : B → O} {E₀ : Act Q A X} {u : Script G A B} {v : Script H A B}

theorem reference {D : Device Q A B} {D' : Device Q A B}
    (h : D.map = D'.map) (σ : Act Q (side A R) (side A R)) :
    withReference D σ = withReference D' σ := by
  rw [withReference, withReference, ← forward_product, ← forward_product, h]

/-- The old uniform quantifier travels back through the schedule,
whereas the new adversarial choice travels in the opposite direction. -/
theorem transfer_growth (he : u.ideal.map = v.ideal.map) (hk : u.Timed → v.Timed)
    (hrun : ∀ ht : u.Timed,
      let a := schedule u ht
      let b := schedule v (hk ht)
      ∃ r : b.net.Live ↪ a.net.Live, ∀ F L,
        Permitted a (a.flags (F.map r)) L ↔ Permitted b (b.flags F) L)
    (hs : Spread q ℓ p s E₀ u) :
    Spread q ℓ p s E₀ v := by
  obtain ⟨ht, hs⟩ := hs
  obtain ⟨r, hr⟩ := hrun ht
  let a := schedule u ht
  refine ⟨hk ht, ?_⟩
  intro b R ρ hρ hρ' σ hσ hσ' base f hf F j hj hq bounds hold d
  have hx : r j ∉ F.map r := by simpa using hj
  have hc : (f + (F.map r).card) * ℓ ≤ q - ℓ := by rwa [Finset.card_map]
  have hw := hs R ρ hρ hρ' σ hσ hσ' f hf (F.map r) (r j) hx hc
  have hd := (hr (insert j F) (b.operate (b.flags (insert j F)) d).map).mpr ⟨d, rfl⟩
  rw [Finset.map_insert] at hd
  obtain ⟨z, hz⟩ := hd
  change Deviation s (fun b => bounds b + ℓ)
    (withReference (b.operate (b.flags (insert j F)) d) σ) (withReference v.ideal base)
  rw [← reference hz σ, ← reference he base]
  refine hw bounds ?_ z
  intro i
  obtain ⟨y, hy⟩ := (hr F (a.operate (a.flags (F.map r)) i).map).mp ⟨i, rfl⟩
  change Deviation s bounds (withReference (a.operate (a.flags (F.map r)) i) σ)
    (withReference u.ideal base)
  rw [← reference hy σ, reference he base]
  exact hold y

theorem SameSites.growth [Nonempty Q] (h : SameSites u v) (hs : Spread q ℓ p s E₀ u) :
    Spread q ℓ p s E₀ v :=
  transfer_growth h.ideal h.timed h.schedule_match hs

end

/-!
## Single substitutions under the actual parallel correction assembly
-/

theorem matched_stripes {u : Net G (Fin m) S S} {v : Net H (Fin n) S S}
    (h : SameSites u.forget v.forget) (k : ℕ) :
    SameSites (Panel.stripes u k (fun _ _ => ())).net
      (Panel.stripes v k (fun _ _ => ())).net := by
  induction k with
  | zero => exact h.ports (Panel.oneRow _) (Panel.oneRow _)
  | succ k ih =>
    exact (ih.par (h.ports (Panel.oneRow _) (Panel.oneRow _))).ports
      (splitGrid (stripe k) one S) (splitGrid (stripe k) one S)

theorem SameSites.blocks {u : Script G S S} {v : Script H S S}
    (h : SameSites u v) (A : Ports) [Nonempty A] :
    SameSites (parallelRecovery u A) (parallelRecovery v A) := by
  have he : SameSites (Script.place u le_rfl).forget (Script.place v le_rfl).forget := by
    rwa [Script.place_forget, Script.place_forget]
  exact (matched_stripes he _).ports (gridMove S (stripeOrder A)) (gridMove S (stripeOrder A))

theorem SameSites.rectangle_growth [Nonempty Q] {u : Script G S S} {v : Script H S S}
    {x : Script G (grid A S) (grid A S)} {y : Script H (grid A S) (grid A S)}
    (h : SameSites u v) (k : SameSites x y) (ha : Nontrivial A)
    {p : grid A S → J} {s : grid A S → O} {E : Act Q (grid A S) X}
    (hs : Spread q ℓ p s E (rectangle u x ha)) :
    Spread q ℓ p s E (rectangle v y ha) := by
  let _ := @Nontrivial.to_nonempty A ha
  exact ((h.blocks A).seq k).growth hs

section

open Target

/-!
## A gate inventory for the procedures supplied in Definition 20
-/

theorem nonempty_sites (h : Definition20 G W S q ℓ) : Nonempty S :=
  Fintype.card_pos_iff.mp (Nat.one_pos.trans h.code.longer)

/-- Availability in another menu is a local check on the symbols of
the four supplied procedures. An unused symbol needs no representation. -/
structure Inventory (h : Definition20 G W S q ℓ) (H : Alphabet Q) : Prop where
  recovery : Available H.clocked h.recovery
  prepare : Available H.clocked h.prepare
  decode : Available H.clocked h.decode
  procedure : ∀ g, Available H.clocked (h.procedure g)

/-- Identity of the encoded subspace and exact site correspondence.
No spread or threshold premise is part of this relation. -/
structure Follows (h : Definition20 G W S q ℓ) (t : Definition20 H W S q ℓ) : Prop where
  code : h.code = t.code
  recovery : SameSites h.recovery t.recovery
  prepare : SameSites h.prepare t.prepare
  decode : SameSites h.decode t.decode
  procedure : ∀ g, SameSites (h.procedure g) (t.procedure g)

theorem Inventory.of_contains (h : Definition20 G W S q ℓ) (hk : H.Contains G) :
    Inventory h H := by
  have he : H.clocked.Contains G.clocked := by
    intro g
    rcases g with _ | g
    · exact H.clocked_idle
    exact (hk g).clocked
  exact ⟨available_of_contains he _, available_of_contains he _, available_of_contains he _,
    fun _ => available_of_contains he _⟩

theorem SameSites.corrects {u : Script G S S} {v : Script H S S}
    (h : SameSites u v) {c : Code Q S} (hc : Corrects c q u) :
    Corrects c q v := by
  unfold Corrects
  rw [← h.ideal]
  exact hc

theorem SameSites.range {u : Script G S S} {v : Script H S S}
    (h : SameSites u v) {c : Code Q S} (hc : RecoveryRange c u) :
    RecoveryRange c v := by
  unfold RecoveryRange
  rw [← h.ideal]
  exact hc

theorem SameSites.performs {u : Script G A B} {v : Script H A B}
    (h : SameSites u v) {E : Act Q A X} {M : Act Q B X} (hc : Performs u E M) :
    Performs v E M := by
  unfold Performs
  rw [← h.ideal]
  exact hc

section

variable {h : Definition20 G W S q ℓ}

/-!
## Moving an entire computation code to a menu with different presentations
-/

/-- Every local premise is proved on the new procedures. The larger
spread case transports the combined rectangle as a single procedure. -/
theorem Inventory.translate (hk : Inventory h H) (hu : Letters H W) :
    ∃ t : Definition20 H W S q ℓ, Follows h t := by
  let _ := h.universal.alphabet_size
  obtain ⟨r, hr⟩ := hk.recovery.realize
  obtain ⟨p, hp⟩ := hk.prepare.realize
  obtain ⟨v, hv⟩ := hk.decode.realize
  choose u he using fun g => (hk.procedure g).realize
  let t : Definition20 H W S q ℓ := {
    code := h.code
    positive := h.positive
    universal := h.universal
    uses := hu
    recovery := r
    repairTime := hr.timed h.repairTime
    corrects := hr.corrects h.corrects
    range := hr.range h.range
    prepare := p
    zero := hp.performs h.zero
    prepareSpread := hp.growth h.prepareSpread
    decode := v
    copies := hv.performs h.copies
    readSpread := hv.growth h.readSpread
    procedure := u
    timed := fun g => (he g).timed (h.timed g)
    realizes := fun g => (he g).performs (h.realizes g)
    repairSpread := fun e => hr.growth (h.repairSpread e)
    gateSpread := fun e g => (he g).growth (h.gateSpread e g)
    rectangleSpread := fun e g => hr.rectangle_growth (he g) h.universal.fan_in
      (h.rectangleSpread e g) }
  exact ⟨t, rfl, hr, hp, hv, he⟩

theorem Inventory.native (hk : Inventory h (alphabet W)) :
    ∃ t : Definition20 (alphabet W) W S q ℓ, Follows h t :=
  hk.translate (target_letters W)

/-!
## Deriving hardware facilities using only the actual recovery gates
-/

theorem facilities (v : Script (alphabet W).clocked S S) (hv : Available H v)
    (hn : v.ideal.map 1 ≠ 1) :
    H.Has (Instruction.operation (T := W) .fresh) ∧
      H.Has (Instruction.operation (T := W) .discard) := by
  have work (up : Bool)
      (hx : up = false → ¬ H.Has (Instruction.operation (T := W) .fresh))
      (hy : up = true → ¬ H.Has (Instruction.operation (T := W) .discard)) : False := by
    apply hn
    refine (hv.balance (up := up) ?_).2 rfl
    intro g hg
    have same (A : Ports) : Net.moves up (Fintype.card A) (Fintype.card A) := by
      cases up <;> exact le_rfl
    rcases g with _ | (g | _ | _ | _)
    · exact ⟨same one, fun _ => by
        change (Alphabet.idle Q).map 1 = 1
        simp [Alphabet.idle, KrausFamily.map_single]⟩
    · refine ⟨same W.arity, fun _ => ?_⟩
      change (KrausFamily.single g.val.val).map 1 = 1
      rw [KrausFamily.map_single, Matrix.mul_one]
      exact g.val.property.2
    · exact ⟨same one, fun _ => by
        change (Alphabet.idle Q).map 1 = 1
        simp [Alphabet.idle, KrausFamily.map_single]⟩
    · cases up
      · exact (hx rfl hg).elim
      exact ⟨show Fintype.card start ≤ Fintype.card one by decide,
        fun he => False.elim ((show Fintype.card start ≠ Fintype.card one by decide) he)⟩
    cases up
    · exact ⟨show Fintype.card start ≤ Fintype.card one by decide,
        fun he => False.elim ((show Fintype.card one ≠ Fintype.card start by decide) he)⟩
    exact (hy rfl hg).elim
  constructor
  · by_contra hf
    exact work false (fun _ => hf) (by simp)
  by_contra hd
  exact work true (by simp) (fun _ => hd)

/-- No hypothesis on unused gates of the laboratory alphabet is needed.
The correction alone forces usable preparation and discard facilities. -/
theorem hardware (ha : Available (alphabet W).clocked h.recovery) :
    G.clocked.UniversalFamily := by
  let _ := h.universal.alphabet_size
  obtain ⟨v, hv⟩ := ha.realize
  have he : v.ideal.map 1 ≠ 1 := by
    rw [← hv.ideal]
    exact h.clean.nonunital
  obtain ⟨hf, hd⟩ := facilities v hv.reverse he
  refine ⟨W, h.universal, ?_⟩
  intro g
  rcases g with a | _ | _ | _
  · exact (h.uses a).clocked
  · exact G.clocked_idle
  · exact hf
  exact hd

end

end

end Recast

section

open Target Recast

variable {W : SetUp Q}

/-!
## Both physical laws on the original gate menu under the local inventory condition
-/

/-- The device may have unused symbols, and its symbol and port types
need not be those of the canonical menu. Its actual procedures are
represented site by site in the recursive construction. -/
theorem Definition20.theorem12_13_recast (h : Definition20 G W S q ℓ)
    (hi : Inventory h (alphabet W)) (hf : W.letters.Finite)
    (hq : 2 * ℓ ≤ q) (hb : G.Bounded k) :
    let _ := nonempty_sites h
    ∃ (t : Definition20 (alphabet W) W S q ℓ) (Z : Seam.Installation W S G.clocked),
      Follows h t ∧ Z.Ready t ∧ 0 < Z.device.threshold ∧
      ∃ (w d : ℕ) (C : Launch.Cost),
      ∀ (J : Type) (A B : Ports) [Nonempty A] [Nonempty B]
        (u : Net G.clocked J A B), u.Timed → ∀ ε : ℝ, 0 < ε →
        (∃ z, Launch.Built Z (max 1 k) w d u ε z) ∧
        ∀ z, Launch.Built Z (max 1 k) w d u ε z →
          C.Holds u z ε ∧ Launch.Physical z u Z.device.threshold ε := by
  let _ := nonempty_sites h
  obtain ⟨t, ht⟩ := hi.native
  obtain ⟨Z, hz, hp, hall⟩ :=
    t.theorem14_selected hf hq G.clocked (Recast.hardware (h := h) hi.recovery)
  obtain ⟨w, d, C, hc⟩ := hall (max 1 k)
  exact ⟨t, Z, ht, hz, hp, w, d, C, hc _ (Alphabet.clocked_bound hb)⟩

section

open CircuitCode

/-!
## Polynomial-time compilation for the supplied alphabet with its own symbols
-/

theorem Definition20.theorem12_13_recast_executable (h : Definition20 G W S q ℓ)
    (hi : Inventory h (alphabet W)) (hf : W.letters.Finite)
    (hq : 2 * ℓ ≤ q) (hp : FinitePrecision.PolySet W.letters) :
    let _ := nonempty_sites h
    ∃ (t : Definition20 (alphabet W) W S q ℓ) (Z : Seam.Installation W S G.clocked),
      Follows h t ∧ Z.Ready t ∧ 0 < Z.device.threshold ∧
      (∀ (K : Alphabet Q) [Finite K.Symbol], PolySource K → Press.Compiles Z K) ∧
      (∀ [Finite G.Symbol], PolySource G → Press.Compiles Z G.clocked) := by
  let _ := nonempty_sites h
  obtain ⟨t, ht⟩ := hi.native
  obtain ⟨Z, hz, hm, hall⟩ :=
    t.theorem14_selected_executable hf hq hp G.clocked (Recast.hardware (h := h) hi.recovery)
  refine ⟨t, Z, ht, hz, hm, hall, ?_⟩
  intro hG hg
  let _ : Finite G.clocked.Symbol := inferInstanceAs (Finite (Option G.Symbol))
  exact hall _ (PolySource.clocked hg)

/-!
## The supplied procedures with raw inputs on any universal target dimension
-/

theorem Definition20.theorem14_recast_executable (h : Definition20 G W S q ℓ)
    (hi : Inventory h (alphabet W)) (hf : W.letters.Finite)
    (hq : 2 * ℓ ≤ q) (hp : FinitePrecision.PolySet W.letters) :
    let _ := nonempty_sites h
    ∃ (t : Definition20 (alphabet W) W S q ℓ)
      (Z : Seam.Installation W S (alphabet W).clocked), Follows h t ∧ Z.Ready t ∧
    ∀ (T : Ports) (Y : Alphabet T) (hw : Y.UniversalFamily),
      let _ := @Nontrivial.to_nonempty T hw.dimension
      ∃ (g : Adapter Q (words Q T)) (a : Adapter T (words T Q))
        (D : Transit.Backend Z g Y), 0 < D.threshold ∧ DigitPress.Vacant D.compiler ∧
      ∀ (V : Alphabet T) [Finite V.Symbol], PolySource V → DigitPress.Compiles D a V := by
  let _ := nonempty_sites h
  obtain ⟨t, ht⟩ := hi.native
  obtain ⟨Z, hz, hall⟩ := t.theorem14_selected_hardware_executable hf hq hp
  exact ⟨t, Z, ht, hz, hall⟩

end

/-!
## Theorems 12 and 13 with the supplied procedures and the original input width
-/

/-- For each fixed bound on the arity of the source letters there
are five physical cost factors. The threshold is chosen even before
this bound. The same receipt certifies both noise models. -/
theorem Definition20.theorem12_13_recast_width (h : Definition20 G W S q ℓ)
    (hi : Inventory h (alphabet W)) (hf : W.letters.Finite) (hq : 2 * ℓ ≤ q) :
    let _ := nonempty_sites h
    ∃ (t : Definition20 (alphabet W) W S q ℓ) (Z : Seam.Installation W S G.clocked),
      Follows h t ∧ Z.Ready t ∧ 0 < Z.device.threshold ∧
      ∀ k : ℕ, ∃ (w d : ℕ) (C : Launch.Cost),
      ∀ (J : Type) (A B : Ports) (u : Net (G.letters k).clocked J A B), u.Timed →
      ∀ ε : ℝ, 0 < ε →
        let _ := (Alphabet.letters_ports u).1
        let _ := (Alphabet.letters_ports u).2
        let n := Fintype.card A
        let v := u.events.length
        ∃ z, Launch.Built Z (max 1 k) w d u ε z ∧
          z.rows.net.events.Nodup ∧ z.rows.net.Timed ∧
          (z.rows.net.space : ℝ) ≤ n * C.program.space.cost v ε ∧
          (z.rows.net.ticks : ℝ) ≤ u.ticks * C.program.time.cost v ε ∧
          (z.rows.net.events.length : ℝ) ≤ v * C.program.size.cost v ε ∧
          (Fintype.card z.pins : ℝ) ≤ n * C.input.cost v ε ∧
          (Fintype.card z.outputs : ℝ) ≤ n * C.output.cost v ε ∧
          Launch.Physical z u Z.device.threshold ε := by
  let _ := nonempty_sites h
  obtain ⟨t, ht⟩ := hi.native
  obtain ⟨Z, hz, hp, hall⟩ :=
    t.theorem14_selected hf hq G.clocked (Recast.hardware (h := h) hi.recovery)
  refine ⟨t, Z, ht, hz, hp, fun k => ?_⟩
  obtain ⟨w, d, C, ha⟩ := hall (max 1 k)
  refine ⟨w, d, C, fun J A B u hu ε he => ?_⟩
  obtain ⟨hA, hB⟩ := Alphabet.letters_ports u
  obtain ⟨⟨z, hb⟩, hc⟩ := ha _ (G.letters_bounded k) J A B u hu ε he
  obtain ⟨hc, hm⟩ := hc z hb
  obtain ⟨hs, ho⟩ := Alphabet.letters_width u
  refine ⟨z, hb, hc.once, hc.timed, ?_, hc.work.time, hc.work.size, hc.pins, ?_, hm⟩
  · simpa only [hs] using hc.work.space
  simpa only [ho] using hc.endPins

/-!
## The polynomial-time version with the width of the original source
-/

section

open CircuitCode

theorem Definition20.theorem12_13_recast_programs (h : Definition20 G W S q ℓ)
    (hi : Inventory h (alphabet W)) (hf : W.letters.Finite)
    (hq : 2 * ℓ ≤ q) (hp : FinitePrecision.PolySet W.letters) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ k : ℕ, Finite (G.letters k).Symbol →
      (∀ g : (G.letters k).Symbol, Program.PolyKraus (G.gate g.val)) →
      ∃ (M : Printer (G.letters k).clocked G.clocked) (L R : Processor)
        (b : Polynomial ℕ) (C : Launch.Cost),
      ∀ (J : Type) (A B : Ports) (u : Net (G.letters k).clocked J A B), u.Timed →
      ∀ ε : ℝ, 0 < ε →
        let j := Program.request ε
        let n := Fintype.card A
        let v := u.events.length
        (j : ℝ) ≤ 20 * Entrance.logSize v ε ∧
        ∃ (l : List (Token G.clocked.Symbol)) (p : CircuitCode.Wiring G.clocked)
          (z : Seam.Panel G.clocked A B),
          Press.Delivery M L R C u j (b.eval (v + j)) l p z μ ε ∧
          (z.rows.net.space : ℝ) ≤ n * C.program.space.cost v ε ∧
          (p.ticks : ℝ) ≤ u.ticks * C.program.time.cost v ε ∧
          (p.size : ℝ) ≤ v * C.program.size.cost v ε ∧
          (p.inputs : ℝ) ≤ n * C.input.cost v ε ∧
          (p.outputs : ℝ) ≤ n * C.output.cost v ε := by
  let _ := nonempty_sites h
  obtain ⟨t, Z, _, _, hm, hall, _⟩ := h.theorem12_13_recast_executable hi hf hq hp
  refine ⟨Z.device.threshold, hm, fun k ht he => ?_⟩
  let _ := finite_clock (G := G.letters k)
  obtain ⟨a, w, d, D, M, L, R, b, _, hc⟩ := hall _ (writable_letters k he)
  refine ⟨M, L, R, b, Press.bill Z a w d, fun J A B u hu ε hε => ?_⟩
  obtain ⟨hA, hB⟩ := Alphabet.letters_ports u
  have hj := Precision.request hε
  obtain ⟨⟨z, hz⟩, p, _, _, hr⟩ := hc J A B u hu _ ε hj
  have hd := hr z hz
  obtain ⟨hx, hy, hv, hs, hk⟩ := hd.resources
  obtain ⟨ha, ho⟩ := Alphabet.letters_width u
  refine ⟨hj.log u.events_pos, _, p, z, hd, ?_, hk, hs, hx, ?_⟩
  · simpa only [ha] using hv
  simpa only [ho] using hy

end

end

/-!
## A bijection of physical paths and equivalence of the two spread tests
-/

namespace Recast

variable {E D : Ports} {W : Target.SetUp Q}

variable {u : Script G A B} {v : Script H A B}

theorem sites_count (hu : u.Timed) :
    Fintype.card (schedule u hu).net.Live = u.events.length := by
  have he : Reorders (Script.place u le_rfl) (schedule u hu).net := Net.timeline_spec _ _
  refine (Fintype.card_coe (schedule u hu).net.events.toFinset).trans ?_
  rw [List.toFinset_card_of_nodup (schedule_once u hu),
    ← he.events.length_eq, ← Entrance.forget_length, Script.place_forget]

theorem SameSites.timed_iff {x : Net G J A B} {y : Net H J A B} (h : SameSites x y) :
    x.Timed ↔ y.Timed := by
  induction h with
  | gate => exact Iff.rfl
  | seq _ _ h k => exact and_congr h k
  | par p q h k => simp only [Net.Timed, h, k, p.ticks, q.ticks]
  | ports _ _ _ h => exact h

theorem SameSites.identify [Nonempty Q] (h : SameSites u v) (hu : u.Timed) :
    let a := schedule u hu
    let b := schedule v (h.timed hu)
    ∃ r : b.net.Live ≃ a.net.Live, ∀ F L,
      Permitted a (a.flags (F.map r.toEmbedding)) L ↔ Permitted b (b.flags F) L := by
  obtain ⟨r, hr⟩ := h.schedule_match hu
  have hc : Fintype.card (schedule v (h.timed hu)).net.Live =
      Fintype.card (schedule u hu).net.Live := by
    rw [sites_count, sites_count, h.events]
  exact ⟨Equiv.ofBijective r
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨r.injective, hc⟩), hr⟩

theorem SameSites.spread_iff [Nonempty Q] (h : SameSites u v)
    {p : A → J} {s : B → O} {E : Act Q A X} :
    Spread q ℓ p s E u ↔ Spread q ℓ p s E v := by
  refine ⟨h.growth, transfer_growth h.ideal.symm h.timed_iff.mpr ?_⟩
  intro hv
  obtain ⟨r, hr⟩ := h.identify (h.timed_iff.mpr hv)
  refine ⟨r.symm.toEmbedding, fun F L => ?_⟩
  have he := hr (F.map r.symm.toEmbedding) L
  have hF : (F.map r.symm.toEmbedding).map r.toEmbedding = F := by
    ext j
    simp
  rw [hF] at he
  exact he.symm

end Recast

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
