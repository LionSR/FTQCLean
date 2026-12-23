/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Response.Causality
import FTQCLean.FT.AharonovBenOr.Computation.Code.ReferenceRecovery
import FTQCLean.FT.AharonovBenOr.Computation.Code.ParallelRuns
import FTQCLean.FT.AharonovBenOr.Computation.Recast.Slice
import FTQCLean.FT.AharonovBenOr.Computation.Procedure.ReferenceOutcomes
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Script.Naming

/-!
# Faults that stay in their blocks

In a parallel recovery each fault can reach only the output sites of
its own block. This also holds for the compiled form of a recovery and
for sequences of such procedures. So `n` faults, even with noise acting
jointly on all of them, leave the reduced state outside some `n` blocks
exactly as in the run without faults, whatever the input.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D S : Ports} {G : Alphabet Q} {J O : Type} {m : ℕ}

namespace Net

theorem past_empty (u : Net G J A B) {o : B → Prop} (h : ∀ b, ¬o b) (a : A) :
    ¬u.past o a := by
  induction u with
  | gate j g => exact fun ⟨b, hb⟩ => h b hb
  | thenDo u v hu hv => exact hu (hv h) a
  | both u v hu hv =>
    rcases a with a | a
    · exact hu (fun b => h (.inl b)) a
    exact hv (fun b => h (.inr b)) a
  | wires u i o hu => exact hu (fun b => h _) _

theorem avoids_empty (u : Net G J A B) (h : J → Bool) {o : B → Prop} (ho : ∀ b, ¬o b) :
    u.Avoids h o := by
  induction u with
  | gate j g => exact fun ⟨b, hb⟩ => (ho b hb).elim
  | thenDo u v hu hv => exact ⟨hv ho, hu (v.past_empty ho)⟩
  | both u v hu hv => exact ⟨hu fun b => ho _, hv fun b => ho _⟩
  | wires u i o hu => exact hu fun b => ho _

theorem avoids_clean (u : Net G J A B) {h : J → Bool} (hu : u.fired h = 0) (o : B → Prop) :
    u.Avoids h o := by
  have he : ∀ j ∈ u.events, h j = false := by
    intro j hj
    have := List.filter_eq_nil_iff.mp (List.eq_nil_of_length_eq_zero hu) j hj
    simpa using this
  clear hu
  induction u with
  | gate j g => exact fun _ => he j (List.mem_singleton_self j)
  | thenDo u v hu hv =>
    exact ⟨hv _ fun j hj => he j (List.mem_append_right _ hj),
      hu _ fun j hj => he j (List.mem_append_left _ hj)⟩
  | both u v hu hv =>
    exact ⟨hu _ fun j hj => he j (List.mem_append_left _ hj),
      hv _ fun j hj => he j (List.mem_append_right _ hj)⟩
  | wires u i o hu => exact hu _ he

theorem past_index {K : Type} (f : J → K) (u : Net G J A B) (o : B → Prop) :
    (u.index f).past o = u.past o := by
  induction u with
  | gate => rfl
  | thenDo u v hu hv => rw [index, past, past, hv, hu]
  | both u v hu hv => rw [index, past, past, hu, hv]
  | wires u i e hu => funext c; rw [index, past, past, hu]

theorem avoids_index {K : Type} (f : J → K) (u : Net G J A B) (h : K → Bool) (o : B → Prop) :
    (u.index f).Avoids h o ↔ u.Avoids (h ∘ f) o := by
  induction u with
  | gate => rfl
  | thenDo u v hu hv => rw [index, Avoids, Avoids, past_index, hu, hv]
  | both u v hu hv => rw [index, Avoids, Avoids, hu, hv]
  | wires u i e hu => rw [index, Avoids, Avoids, hu]

theorem fired_index {K : Type} (f : J → K) (u : Net G J A B) (h : K → Bool) :
    (u.index f).fired h = u.fired (h ∘ f) := by
  unfold fired
  rw [events_index, List.filter_map, List.length_map]

theorem fired_sum {K : Type} (u : Net G J A B) (v : Net G K C D) (h : J ⊕ K → Bool) :
    (((u.index Sum.inl).events ++ (v.index Sum.inr).events).filter h).length =
      u.fired (h ∘ Sum.inl) + v.fired (h ∘ Sum.inr) := by
  rw [List.filter_append, List.length_append]
  exact congrArg₂ (· + ·) (u.fired_index Sum.inl h) (v.fired_index Sum.inr h)

theorem past_mono (u : Net G J A B) {o p : B → Prop} (h : ∀ b, o b → p b) (a : A) :
    u.past o a → u.past p a := by
  induction u with
  | gate => exact fun ⟨b, hb⟩ => ⟨b, h b hb⟩
  | thenDo u v hu hv => exact hu (hv h) a
  | both u v hu hv =>
    rcases a with a | a
    · exact hu (fun b => h (.inl b)) a
    exact hv (fun b => h (.inr b)) a
  | wires u i e hu => exact hu (fun b => h _) _

theorem Avoids.mono {u : Net G J A B} {h : J → Bool} {o p : B → Prop}
    (hu : u.Avoids h p) (hp : ∀ b, o b → p b) : u.Avoids h o := by
  induction u with
  | gate => exact fun ⟨b, hb⟩ => hu ⟨b, hp b hb⟩
  | thenDo u v ih jh => exact ⟨jh hu.1 hp, ih hu.2 (v.past_mono hp)⟩
  | both u v ih jh => exact ⟨ih hu.1 fun b => hp _, jh hu.2 fun b => hp _⟩
  | wires u i e ih => exact ih hu fun b => hp _

/-- Every network is its script with the tags of the script renamed. -/
theorem exists_names (u : Net G J A B) :
    ∃ f : (Script.tag u.forget).keys → J, (Script.tag u.forget).net.index f = u := by
  induction u with
  | gate j g => exact ⟨fun _ => j, rfl⟩
  | thenDo u v hu hv =>
    obtain ⟨f, hf⟩ := hu
    obtain ⟨g, hg⟩ := hv
    refine ⟨Sum.elim f g, ?_⟩
    change (((Script.tag u.forget).net.index Sum.inl).index (Sum.elim f g)).thenDo
      (((Script.tag v.forget).net.index Sum.inr).index (Sum.elim f g)) = _
    rw [index_twice, index_twice]
    exact congrArg₂ thenDo hf hg
  | both u v hu hv =>
    obtain ⟨f, hf⟩ := hu
    obtain ⟨g, hg⟩ := hv
    refine ⟨Sum.elim f g, ?_⟩
    change (((Script.tag u.forget).net.index Sum.inl).index (Sum.elim f g)).both
      (((Script.tag v.forget).net.index Sum.inr).index (Sum.elim f g)) = _
    rw [index_twice, index_twice]
    exact congrArg₂ both hf hg
  | wires u i o hu =>
    obtain ⟨f, hf⟩ := hu
    exact ⟨f, congrArg (fun w => wires w i o) hf⟩

theorem names_injective {u : Net G J A B} (hu : u.events.Nodup)
    {f : (Script.tag u.forget).keys → J} (hf : (Script.tag u.forget).net.index f = u) :
    Function.Injective f := by
  let t := Script.tag u.forget
  have hall (k : t.keys) : k ∈ t.net.events := by
    rw [← List.mem_toFinset, (card_eq_iff_eq_univ _).mp
      ((List.toFinset_card_of_nodup t.once).trans ?_)]
    · exact mem_univ k
    have he : t.net.events.length = u.forget.events.length := by
      have h := congrArg (fun w => (events w).length) t.erases
      change (t.net.index fun _ => ()).events.length = _ at h
      rwa [events_index, List.length_map] at h
    exact he.trans t.size.symm
  have hn : (t.net.events.map f).Nodup := by
    rw [← events_index, hf]
    exact hu
  exact fun a b hab => List.inj_on_of_nodup_map hn (hall a) (hall b) hab

end Net

namespace ComputationCode

variable {p : B → O}

/-- Any `n` faults miss the past of all but `n` of the output blocks, where `p` names
the block of each output. -/
def Contained (p : B → O) (u : Net G J A B) : Prop :=
  ∀ h : J → Bool, ∃ D : Finset O, D.card ≤ u.fired h ∧ u.Avoids h fun b => p b ∉ D

/-- The past of a union of blocks lies in the same blocks. -/
def Blockwise (p : B → O) (u : Net G J B B) : Prop :=
  ∀ (o : O → Prop) (b : B), u.past (fun b => o (p b)) b → o (p b)

theorem Contained.tagged {u : Net G J A B} (hc : Contained p u) (hu : u.events.Nodup) :
    Contained p (Script.tag u.forget).net := by
  classical
  obtain ⟨f, hf⟩ := u.exists_names
  have hi := Net.names_injective hu hf
  intro h
  let g : J → Bool := fun j => decide (∃ k, f k = j ∧ h k = true)
  have hg : g ∘ f = h := funext fun k => by
    rw [Bool.eq_iff_iff, Function.comp_apply, decide_eq_true_iff]
    exact ⟨fun ⟨x, hx, hy⟩ => hi hx ▸ hy, fun hk => ⟨k, rfl, hk⟩⟩
  obtain ⟨D, hd, ha⟩ := hc g
  rw [← hf, Net.fired_index, hg] at hd
  rw [← hf, Net.avoids_index, hg] at ha
  exact ⟨D, hd, ha⟩

theorem Contained.coarsen {O' : Type} [DecidableEq O'] {u : Net G J A B} (hu : Contained p u)
    (f : O → O') : Contained (f ∘ p) u := by
  intro h
  obtain ⟨D, hd, ha⟩ := hu h
  exact ⟨D.image f, card_image_le.trans hd,
    ha.mono fun b hb hn => hb (mem_image_of_mem f hn)⟩

theorem Blockwise.coarsen {O' : Type} {u : Net G J B B} (hu : Blockwise p u) (f : O → O') :
    Blockwise (f ∘ p) u := fun o b hb => hu (o ∘ f) b hb

theorem fired_append (u : Net G J A B) (v : Net G J B C) (h : J → Bool) :
    (u.thenDo v).fired h = u.fired h + v.fired h := by
  unfold Net.fired
  rw [Net.events, List.filter_append, List.length_append]

theorem Contained.thenDo [DecidableEq O] {u : Net G J A B} {v : Net G J B B}
    (hu : Contained p u) (hv : Contained p v) (hb : Blockwise p v) :
    Contained p (u.thenDo v) := by
  intro h
  obtain ⟨D, hd, ha⟩ := hu h
  obtain ⟨E, he, hc⟩ := hv h
  refine ⟨D ∪ E, ?_, hc.mono fun b hn hm => hn (mem_union_right _ hm), ha.mono fun b hn => ?_⟩
  · rw [fired_append]
    exact (card_union_le _ _).trans (add_le_add hd he)
  exact fun hm => hb (fun x => x ∉ D ∪ E) b hn (mem_union_left _ hm)

theorem Blockwise.thenDo {u v : Net G J B B} (hu : Blockwise p u) (hv : Blockwise p v) :
    Blockwise p (u.thenDo v) :=
  fun o b hb => hu o b (u.past_mono (hv o) b hb)

theorem Blockwise.index {K : Type} {u : Net G J B B} (hu : Blockwise p u) (f : J → K) :
    Blockwise p (u.index f) := by
  intro o b hb
  rw [Net.past_index] at hb
  exact hu o b hb

/-! ### Compiled networks -/

variable {P : Book G S m}

theorem grow_past (P : Book G S m) (u : Net G J A B) (o : B → Prop) (x : grid A S) :
    (P.grow u).past (fun y : grid B S => o y.1) x → u.past o x.1 := by
  induction u with
  | gate j g =>
    intro hx
    by_contra hn
    exact Net.past_empty (o := fun y : grid _ S => o y.1) _ (fun y hy => hn ⟨y.1, hy⟩) x hx
  | thenDo u v hu hv => exact fun hx => hu _ x (Net.past_mono _ (hv o) x hx)
  | both u v hu hv =>
    obtain ⟨a | a, s⟩ := x
    · exact fun hx => hu (fun b => o (.inl b)) (a, s) hx
    exact fun hx => hv (fun b => o (.inr b)) (a, s) hx
  | wires u i e hu => exact fun hx => hu (fun b => o (e.symm b)) (i x.1, x.2) hx

theorem grow_avoids (P : Book G S m) (u : Net G J A B) {h : J × Fin m → Bool} {g : J → Bool}
    (hg : ∀ x ∈ (P.grow u).events, h x = true → g x.1 = true) {o : B → Prop}
    (hu : u.Avoids g o) : (P.grow u).Avoids h fun y : grid B S => o y.1 := by
  induction u with
  | gate j e =>
    by_cases ho : ∃ b, o b
    · refine Net.avoids_clean _ ?_ _
      refine List.length_eq_zero_iff.mpr (List.filter_eq_nil_iff.mpr fun x hx hh => ?_)
      have hj := hg x hx hh
      have he : x.1 = j := by
        rw [Book.grow, Net.events_index] at hx
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
        rfl
      rw [he, hu ho] at hj
      exact Bool.noConfusion hj
    exact Net.avoids_empty (o := fun y : grid _ S => o y.1) _ _ fun y hy => ho ⟨y.1, hy⟩
  | thenDo u v ih jh =>
    exact ⟨jh (fun x hx => hg x (List.mem_append_right _ hx)) hu.1,
      (ih (fun x hx => hg x (List.mem_append_left _ hx)) hu.2).mono (grow_past P v o)⟩
  | both u v ih jh =>
    exact ⟨ih (fun x hx => hg x (List.mem_append_left _ hx)) hu.1,
      jh (fun x hx => hg x (List.mem_append_right _ hx)) hu.2⟩
  | wires u i e ih => exact ih hg hu

theorem Blockwise.grow {u : Net G J B B} (hu : Blockwise p u) (P : Book G S m) :
    Blockwise (fun y : grid B S => p y.1) (P.grow u) :=
  fun o x hx => hu o x.1 (grow_past P u _ x hx)

theorem Contained.grow {u : Net G J A B} (hu : Contained p u) (hn : u.events.Nodup)
    (P : Book G S m) : Contained (fun y : grid B S => p y.1) (P.grow u) := by
  classical
  intro h
  let g : J → Bool := fun j => decide (∃ i, (j, i) ∈ (P.grow u).events ∧ h (j, i) = true)
  obtain ⟨D, hd, ha⟩ := hu g
  refine ⟨D, hd.trans ?_, grow_avoids P u (fun x hx hh => decide_eq_true ⟨x.2, hx, hh⟩) ha⟩
  unfold Net.fired
  rw [← List.toFinset_card_of_nodup (hn.filter g)]
  refine le_trans (card_le_card fun j hj => ?_) (card_image_le.trans (List.toFinset_card_le _) :
    (((P.grow u).events.filter h).toFinset.image Prod.fst).card ≤ _)
  obtain ⟨i, hi, hh⟩ := of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp hj)).2
  exact mem_image.mpr ⟨(j, i), List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hi, hh⟩), rfl⟩

/-- The block of level `r` that contains a site. -/
def root (S : Ports) : (r : ℕ) → (A : Ports) → region S r A → A
  | 0, _ => id
  | r + 1, A => fun x => (root S r (grid A S) x).1

theorem Blockwise.compile {u : Net G J B B} (hu : Blockwise p u) (P : Book G S m) (r : ℕ) :
    Blockwise (fun y => p (root S r B y)) (P.compile r u) := by
  induction r generalizing B J with
  | zero => exact hu
  | succ r ih => exact ih (hu.grow P)

theorem Contained.compile {w t : ℕ} {u : Net G J A B} (hu : Contained p u)
    (hn : u.events.Nodup) (hP : P.Schedule w t) (r : ℕ) :
    Contained (fun y => p (root S r B y)) (P.compile r u) := by
  induction r generalizing A B J with
  | zero => exact hu
  | succ r ih => exact ih (hu.grow hn P) (hP.once_grow u hn)

/-! ### Parallel copies -/

theorem contained_sum {u : Net G J A B} {K : Type} {v : Net G K C D} {O' : Type}
    {f : B → O} {g : D → O'} (hu : Contained f u) (hv : Contained g v) :
    Contained (B := side B D) (Sum.map f g) ((u.index Sum.inl).both (v.index Sum.inr)) := by
  intro h
  obtain ⟨D, hd, ha⟩ := hu (h ∘ Sum.inl)
  obtain ⟨E, he, hb⟩ := hv (h ∘ Sum.inr)
  refine ⟨D.disjSum E, ?_, ?_⟩
  · refine (card_disjSum D E).trans_le ((add_le_add hd he).trans (le_of_eq ?_))
    exact (u.fired_sum v h).symm
  refine ⟨(Net.avoids_index Sum.inl u h _).mpr (ha.mono fun b hb hn => hb ?_),
    (Net.avoids_index Sum.inr v h _).mpr (hb.mono fun b hb hn => hb ?_)⟩
  · exact inl_mem_disjSum.mpr hn
  exact inr_mem_disjSum.mpr hn

theorem Contained.rewire {u : Net G J A B} (hu : Contained p u) {O' : Type} (i : C ≃ A)
    (o : D ≃ B) {p' : D → O'} (e : O ↪ O') (he : ∀ d, p' d = e (p (o d))) :
    Contained p' (u.wires i o) := by
  intro h
  obtain ⟨D, hd, ha⟩ := hu h
  refine ⟨D.map e, (card_map _).trans_le hd, ha.mono fun b hb hn => hb ?_⟩
  rw [he, Equiv.apply_symm_apply]
  exact mem_map_of_mem _ hn

/-- The block of a site of a row of copies. -/
def rowBlock (A : Ports) {S : Ports} (p : S → O) : grid A S → A × O := fun x => (x.1, p x.2)

variable {p : S → O}

theorem contained_stripes {u : Script G S S} (hu : Contained p (Script.tag u).net) (n : ℕ)
    (t : stripe n → Fin u.events.length → Unit) :
    Contained (rowBlock (stripe n) p)
      (Script.tag (Panel.stripes (Script.place u le_rfl) n t).net).net := by
  have hone (t : one → Fin u.events.length → Unit) : Contained (rowBlock one p)
      (Script.tag (Panel.single (Script.place u le_rfl) t).net).net := by
    have he : (Script.place u le_rfl).index (t ()) = u := Script.place_forget u le_rfl
    change Contained _ (Script.tag (((Script.place u le_rfl).index (t ())).wires _ _)).net
    rw [he]
    exact hu.rewire _ _ ⟨Prod.mk (), Prod.mk_right_injective ()⟩ fun _ => rfl
  induction n with
  | zero => exact hone t
  | succ n ih =>
    refine (contained_sum (ih fun i => t (.inl i)) (hone fun i => t (.inr i))).rewire _ _
      ⟨Sum.elim (fun x => (.inl x.1, x.2)) (fun x => (.inr x.1, x.2)), ?_⟩ ?_
    · rintro (⟨a, x⟩ | ⟨a, x⟩) (⟨b, y⟩ | ⟨b, y⟩) h <;> cases h <;> rfl
    rintro ⟨a | a, s⟩ <;> rfl

theorem parallel_contained {u : Script G S S} (hu : Contained p (Script.tag u).net)
    (A : Ports) [Nonempty A] :
    Contained (rowBlock A p) (Script.tag (parallelRecovery u A)).net := by
  refine (contained_stripes hu _ ((fun _ _ => () : A → Fin _ → Unit) ∘
    (stripeOrder A).symm)).rewire _ _
      ⟨fun x => ((stripeOrder A).symm x.1, x.2), ?_⟩ ?_
  · rintro ⟨a, x⟩ ⟨b, y⟩ h
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    exact Prod.ext ((stripeOrder A).symm.injective h₁) h₂
  rintro ⟨a, s⟩
  exact Prod.ext ((stripeOrder A).symm_apply_apply a).symm rfl

theorem blockwise_stripes {u : Script G S S} (hu : Blockwise p u) (n : ℕ)
    (t : stripe n → Fin u.events.length → Unit) :
    Blockwise (rowBlock (stripe n) p) (Panel.stripes (Script.place u le_rfl) n t).net := by
  have hone (t : one → Fin u.events.length → Unit) : Blockwise (rowBlock one p)
      (Panel.single (Script.place u le_rfl) t).net := by
    have he : (Script.place u le_rfl).index (t ()) = u := Script.place_forget u le_rfl
    change Blockwise _ (((Script.place u le_rfl).index (t ())).wires _ _)
    rw [he]
    exact fun o b hb => hu (fun x => o ((), x)) b.2 hb
  induction n with
  | zero => exact hone t
  | succ n ih =>
    rintro o ⟨a | a, s⟩ hb
    · exact ih (fun i => t (.inl i)) (fun x => o (.inl x.1, x.2)) (a, s) hb
    exact hone (fun i => t (.inr i)) (fun x => o (.inr x.1, x.2)) (a, s) hb

theorem parallel_blockwise {u : Script G S S} (hu : Blockwise p u) (A : Ports) [Nonempty A] :
    Blockwise (rowBlock A p) (parallelRecovery u A) := by
  rintro o ⟨a, s⟩ hb
  have h := blockwise_stripes hu _ ((fun _ _ => () : A → Fin _ → Unit) ∘ (stripeOrder A).symm)
    (fun x => o ((stripeOrder A).symm x.1, x.2)) (stripeOrder A a, s) hb
  change o ((stripeOrder A).symm (stripeOrder A a), p s) at h
  rwa [Equiv.symm_apply_apply] at h

/-- Every network is contained in the one block of all its outputs. -/
theorem contained_unit (u : Net G J A B) : Contained (fun _ => ()) u := by
  intro h
  by_cases hz : u.fired h = 0
  · exact ⟨∅, by simp, Net.avoids_clean _ hz _⟩
  exact ⟨{()}, by rw [card_singleton]; omega, Net.avoids_empty _ _ fun b hb => hb (by simp)⟩

theorem blockwise_unit (u : Net G J B B) : Blockwise (fun _ => ()) u := by
  intro o b hb
  by_contra hn
  exact u.past_empty (fun _ => hn) b hb

variable {R : Ports}

/-- The operator that picks one entry of the reduced state outside `s`. -/
def pickOutside (s : Finset A) (x y : GoodPart Q s) : Act Q A A :=
  bank fun a => if h : a ∈ s then 1 else Matrix.single (y ⟨a, h⟩) (x ⟨a, h⟩) 1

theorem trace_pick (s : Finset A) (x y : GoodPart Q s) (T : Act Q A A) :
    (T * pickOutside s x y).trace =
      ∑ d : BadPart Q s, T ((siteSplit Q s).symm (d, x)) ((siteSplit Q s).symm (d, y)) := by
  let e := siteSplit Q s
  have hp (d d' : BadPart Q s) (v u : GoodPart Q s) :
      pickOutside s x y (e.symm (d', v)) (e.symm (d, u)) =
        if d' = d ∧ v = y ∧ u = x then 1 else 0 := by
    change Matrix.piKron _ _ _ = _
    rw [Matrix.piKron_apply, ← Fintype.prod_subtype_mul_prod_subtype (fun a => a ∈ s)]
    have h₁ : (∏ i : {a // a ∈ s}, (if h : i.val ∈ s then (1 : Mat Q Q) else
        Matrix.single (y ⟨i, h⟩) (x ⟨i, h⟩) 1) (e.symm (d', v) i) (e.symm (d, u) i)) =
        if d' = d then 1 else 0 := by
      rw [Finset.prod_congr rfl (g := fun i : {a // a ∈ s} => if d' i = d i then (1 : ℂ) else 0)
        fun i _ => by simp [e, siteSplit, apart, i.property, Matrix.one_apply]]
      rw [Fintype.prod_boole]
      simp only [funext_iff]
    have h₂ : (∏ i : {a // a ∉ s}, (if h : i.val ∈ s then (1 : Mat Q Q) else
        Matrix.single (y ⟨i, h⟩) (x ⟨i, h⟩) 1) (e.symm (d', v) i) (e.symm (d, u) i)) =
        if v = y ∧ u = x then 1 else 0 := by
      rw [Finset.prod_congr rfl (g := fun i : {a // a ∉ s} =>
        if v i = y i ∧ u i = x i then (1 : ℂ) else 0)
        fun i _ => by simp [e, siteSplit, apart, i.property, Matrix.single_apply, eq_comm]]
      rw [Fintype.prod_boole]
      simp only [funext_iff, forall_and]
    refine Eq.trans (congrArg₂ (· * ·) (Eq.trans ?_ h₁) h₂) ?_
    · congr!
    by_cases h : d' = d <;> simp [h]
  rw [Matrix.trace, ← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  refine sum_congr rfl fun d _ => ?_
  simp only [Matrix.diag_apply, Matrix.mul_apply]
  simp_rw [← Equiv.sum_comp e.symm (fun j => _ * _), Fintype.sum_prod_type, hp]
  simp [ite_and]
  rfl

theorem pick_seen (s : Finset A) (x y : GoodPart Q s) :
    pickOutside s x y ∈ seenBy Q fun a => a ∉ s :=
  Submodule.subset_span ⟨_, fun _ ha => dite_eq_left (not_not.mp ha), rfl⟩

/-- Channels that agree on the observables outside `s` give the same state outside `s`. -/
theorem outside_agree {K L : Device Q A B} {s : Finset B}
    (h : ∀ M ∈ seenBy Q (fun b : B => b ∉ s), K.adjoint.map M = L.adjoint.map M)
    (σ : Act Q (side A R) (side A R)) :
    outside s (withReference K σ) = outside s (withReference L σ) := by
  funext x y
  have ho (D : Device Q A B) : outside s (withReference D σ) x y =
      (SupportedChannel.block (view σ) x.2 y.2 *
        D.adjoint.map (pickOutside s x.1 y.1)).trace := by
    rw [← D.trace_map_mul, trace_pick]
    simp_rw [← SupportedChannel.tensor_block, ← view_reference]
    rfl
  rw [ho, ho, h _ (pick_seen s x.1 y.1)]

/-- The sites of the blocks in `D`. -/
def blockSites (p : B → O) (D : Finset O) : Finset B :=
  open Classical in univ.filter fun b => p b ∈ D

theorem mem_blockSites {q : B → O} {D : Finset O} {b : B} : b ∈ blockSites q D ↔ q b ∈ D := by
  classical
  exact mem_filter.trans (and_iff_right (mem_univ b))

/-- A noisy run with `n` faults agrees with the ideal one outside some `n` blocks. -/
theorem Contained.noisy {q : B → O} {u : Script G A B} (hu : Contained q (Script.tag u).net)
    (ht : u.Timed) (a : Fin u.events.length → Bool) (d : (schedule u ht).Noise a) :
    ∃ D : Finset O, D.card ≤ (schedule u ht).net.fired a ∧
      ∀ (R : Ports) (σ : Act Q (side A R) (side A R)),
        outside (blockSites q D) (withReference ((schedule u ht).operate a d) σ) =
          outside (blockSites q D) (withReference u.ideal σ) := by
  have hr : Reorders (Script.place u le_rfl) (schedule u ht).net := Net.timeline_spec _ _
  obtain ⟨D, hd, ha⟩ := hu (a ∘ Script.slot u le_rfl)
  refine ⟨D, hd.trans (le_of_eq ?_), fun R σ => outside_agree (fun M hm => ?_) σ⟩
  · rw [← Net.fired_index]
    exact (hr.events.filter a).length_eq
  have hm' := seenBy_mono (p := fun b => q b ∉ D)
    (fun b hb hn => hb (mem_blockSites.mpr hn)) hm
  have he := Rows.operate_avoids (schedule u ht) d
    ((hr.avoids a _).mp ((Net.avoids_index _ _ a _).mpr ha)) hm'
  refine he.trans ((LinearMap.congr_fun hr.ideal M).symm.trans ?_)
  have hi : (Script.place u le_rfl).ideal = u.ideal :=
    (Net.ideal_index (Script.place u le_rfl) (fun _ => ())).symm.trans
      (congrArg Net.ideal (Script.place_forget u le_rfl))
  rw [hi]

end ComputationCode

end

end FTQCLean.AharonovBenOr.LevelReduction
