/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Threshold.Backend.Threshold

/-!
# From fault-tolerant procedures to a simulation, for gates of any arity

The recursive simulation needs a book of recipes that tolerates one fault, a loader and a decoder.
Here these are made from circuits whose faults are counted (`Branch`), and the simulation of
`Compiler/Circuit` is assembled for a protected alphabet whose gates act on any number of wires.
-/

open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B S : Ports} {G H K : Alphabet Q} {J : Type} {m k t w d p b : ℕ}

/-- The operators of a circuit with at most `k` faults, in terms of the faults of its numbered
version. -/
theorem Script.path_place (u : Script G A B) (hn : u.events.length ≤ m)
    {V : Space Q B A} (h : ∀ n ≤ k, ∀ M, Branch u n M → M ∈ V)
    (a : Fin m → Bool) (ha : tally a ≤ k) : (Script.place u hn).path a ≤ V := by
  rw [Net.path_eq_span_histories _ _ (Script.place_once _ _)]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨d, i, rfl⟩
  obtain ⟨n, hn, ht⟩ := Script.place_branch u hn a d i
  exact h n (hn.trans ha) _ ht

namespace Reader

variable {c : Coding Q S}

/-- The operators of `u` with `n` faults, followed by changes of the outputs in `s`, allow
`vote` to read the letter if there are at most `k` faults and changes. -/
def Votes (c : Coding Q S) (k : ℕ) (u : Script G S S) (vote : Wire S Q → Q) : Prop :=
  ∀ (n : ℕ) (s : Finset S), s.card + n ≤ k → ∀ T, Branch u n T →
    ∀ E : Matrix (Wire S Q) Q ℂ, c.cut.write E → ∀ x a, (T * E) x a ≠ 0 →
    ∀ y : Wire S Q, (∀ i ∉ s, x i = y i) → vote y = a

/-- The reader that runs `u` and applies `vote`. -/
def ofVote (u : Script G S S) (ht : u.Timed) (vote : Wire S Q → Q) :
    Reader G S (slots u 0) where
  body := (Script.place u (Nat.le_add_left _ 0)).index (bodySlot u 0)
  last := terminalSlot u 0
  fresh := by
    intro i hi
    rw [Net.events_index] at hi
    obtain ⟨j, _, hj⟩ := List.mem_map.mp hi
    have he : j.val = 0 + u.events.length + (Fintype.equivFin S i).val := congrArg Fin.val hj
    omega
  once := by rw [Net.events_index]; exact (Script.place_once _ _).map (bodySlot u 0).injective
  timed := (Net.timed_index _ _).mpr ((Script.place_timed _ _).mpr ht)
  vote := vote

variable {u : Script G S S} {ht : u.Timed} {vote : Wire S Q → Q}

theorem ofVote_forget : (ofVote u ht vote).body.forget = u := by
  change ((Script.place u _).index (bodySlot u 0)).forget = u
  rw [Net.forget_index, Script.place_forget]

theorem ofVote_correct (h : Votes c k u vote) : (ofVote u ht vote).Correct c k := by
  intro f hf T hT E he x a hx y hy
  rw [Net.path_eq_span_histories _ _ (ofVote u ht vote).once] at hT
  let g : Act Q S S →ₗ[ℂ] ℂ :=
    { toFun := fun M => (M * E) x a
      map_add' := fun _ _ => by rw [Matrix.add_mul, Matrix.add_apply]
      map_smul' := fun _ _ => by rw [Matrix.smul_mul]; rfl }
  obtain ⟨_, ⟨d, i, rfl⟩, hi⟩ := contributing hT g hx
  have hb := (ofVote u ht vote).body.run_branch f d i
  rw [ofVote_forget] at hb
  refine h _ ((ofVote u ht vote).damaged f) ?_ _ hb E he x a hi y fun j hj => hy j ?_
  · have := (ofVote u ht vote).shared f
    omega
  · simpa [damaged] using hj

theorem ofVote_writes (hc : LinearWrites c) (h : Supplies c k u) :
    (ofVote u ht vote).Writes c k := by
  refine writes_of_supplies _ hc ?_
  rwa [ofVote_forget]

end Reader

namespace Entrance

open Program Script PhysicalClock

/-- The compiled source circuit of an implementation of the source gates. -/
theorem translation_of {u : Net K J A B} {ε : ℝ} (ht : u.Timed) (hp : 0 < ε)
    {L : Implementation K G (slots w (budget w d (tolerance u.events.length ε)))}
    (hf : L.Fits (budget w d (tolerance u.events.length ε)) w)
    (ha : L.Approximates (tolerance u.events.length ε)) :
    Translation u (I := Ports.of (L.expand (canonical u)).Live) (L.compile (canonical u))
      w d ε := by
  have h₀ := tolerance_pos u.events.length hp
  let y := canonical u
  have hn := canonical_numbered u
  obtain ⟨hv, ht', he, hs, hc⟩ := hf.compile y hn.once ((canonical_timed u).mpr ht)
  refine ⟨hv, ht', ?_, ?_, ?_, ?_⟩
  · rwa [show y = canonical u from rfl, canonical_ticks] at he
  · rwa [show y = canonical u from rfl, canonical_length] at hc
  · rwa [show y = canonical u from rfl, canonical_space] at hs
  have he' := hf.translate ha h₀.le y
  rw [show y = canonical u from rfl, canonical_ideal, canonical_length] at he'
  rw [← Net.packed_ideal (L.expand (canonical u))] at he'
  exact he'.mono (tolerance_error _ hp)

theorem volume_le (hb : G.Bounded b) (u : Net G J A B) :
    volume u ≤ (2 * b + 1) * u.events.length := by
  have hs : u.space ≤ b * u.events.length := by
    induction u with
    | gate _ g => rw [Net.space, Net.events, List.length_singleton, mul_one]; exact (hb g).2
    | thenDo u v hu hv =>
      rw [Net.events, List.length_append, Net.space, Nat.mul_add]
      omega
    | both u v hu hv =>
      rw [Net.events, List.length_append, Net.space, Nat.mul_add]
      omega
    | wires u _ _ hu => exact hu
  have h₁ := input_space u
  have h₂ := u.output_space
  unfold volume
  nlinarith

variable {P : Book G S m} {L R : Reader G S m} {c : Coding Q S} {D : Companion G}
  [Nonempty S] [Nonempty A] [Nonempty B] {I : Type} [Fintype I] [DecidableEq I]

/-- The simulation of Theorem 13, with the size of the translated source circuit as hypothesis. -/
theorem simulate (l : P.LocalRule c.cut 1) (hc : c.Margin) (hl : L.Writes c 1)
    (hr : R.Correct c 1) (ha : P.Aligned D) (hs : P.Schedule t p) (ht : 1 ≤ t) (hp : 1 ≤ p)
    (hm : 1 ≤ m) {u : Net K J A B} {v : Net G I A B} (hv : Completed D (front v))
    {ε : ℝ} (hε : 0 < ε) (tr : Translation u v w d (min ε 1))
    (hn : volume v ≤ u.events.length * scale w d u.events.length (min ε 1)) :
    Simulation P L R u v w d t p (depth 1 (volume v) (min ε 1 / 2 / 2)) (cap m 1)
      (SignedClock.limit m) ε := by
  have h₁ : 0 < min ε 1 := lt_min hε zero_lt_one
  have h₂ : 0 < min ε 1 / 2 / 2 := by positivity
  have h₃ : min ε 1 / 2 / 2 ≤ 1 / 2 := by linarith [min_le_right ε 1]
  have hk := cost P L R hs ht hp hm (by decide : 0 < 1) (min ε 1 / 2 / 2) v tr.numbered tr.timed
  obtain ⟨et, es, en, ec⟩ := physical_resources P L R (depth 1 (volume v) (min ε 1 / 2 / 2)) v
  have ht' : 1 ≤ cycleTime L R t := ht.trans
    ((Nat.le_add_right t R.body.ticks).trans (Nat.le_add_left _ L.body.ticks))
  have hs' : 1 ≤ workspace L R p :=
    hp.trans ((le_max_left p R.body.space).trans (le_max_right L.body.space _))
  refine ⟨tr, rfl, hk.timed, count P L R hk.once, physical_numbered P L R hk.once,
    ec.mpr hk.timed, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [region_count]
    exact (resource_at_depth _ (by decide) _ _ _ Fintype.card_pos).trans
      (overhead_bound hn (flat_bound _ _ _ _ _) h₁ Fintype.card_pos)
  · rw [region_count]
    exact (resource_at_depth _ (by decide) _ _ _ Fintype.card_pos).trans
      (overhead_bound hn (flat_bound _ _ _ _ _) h₁ Fintype.card_pos)
  · rw [en]
    exact hk.size.trans (overhead_bound hn hn h₁ hm)
  · rw [et]
    exact hk.time.trans (overhead_bound hn (tr.time.le.trans
      (Nat.mul_le_mul_left _ (period_scale _ _ _ _))) h₁ ht')
  · rw [es]
    exact hk.space.trans (overhead_bound hn (tr.space.trans
      (Nat.mul_le_mul_left _ (width_scale _ _ _ _))) h₁ hs')
  · intro a O _ _ f
    obtain ⟨_, _, h⟩ := threshold P L R l hc hl hr ha hs ht hp hm (by decide) v hv tr.numbered
      tr.timed a f h₂
    exact joint_output P L R tr h₁ (min_le_left _ _) h
  · intro a O _ _ f
    obtain ⟨_, _, _, h⟩ := coherent_threshold P L R l hc hl hr ha hs ht hp hm (by decide) v hv
      tr.numbered tr.timed a f (by positivity : 0 < min ε 1 / 2)
    rw [SignedClock.depth, min_eq_left h₃] at h
    exact local_output P L R tr h₁ (min_le_left _ _) h

end Entrance

end

end FTQCLean.AharonovBenOr.LevelReduction
