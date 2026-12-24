/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Lattice.RoutingTicks
import FTQCLean.FT.AharonovBenOr.Network.Basis.RepeatedInput
import FTQCLean.FT.AharonovBenOr.Threshold.Replay.Exchange

/-!
# Every circuit can be laid out on a connected set of sites

A circuit without geometry is run on a connected set `V` of sites, one gate at a time: the inputs
of the gate are moved to the line on which gates are allowed, the gate is applied while every other
site waits, and the outputs are moved on. The time is proportional to the number of gates, with a
factor that depends on `V` only.

A fault of the new circuit touches at most `max b 2` qudits, where `b` is the arity of the gates.
A qudit that belongs to a wire of the original circuit enters a gate of this circuit, or leaves
one, so the fault acts as at most `max b 2` faults of the original circuit. This is the step of
D. Aharonov and M. Ben-Or, SIAM J. Comput. 38 (2008), Theorem 15, that makes the procedures of the
code local on the lattice.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

namespace Lattice

open Target ComputationCode Behaviour

variable {Q A B C S V Z : Ports} {W : SetUp Q} {D X : Type}

section

variable {σ : Shape (Moves W D) X} {site : V ↪ X} {K t s : ℕ}

/-- Some circuit of `t` ticks on all sites has the behaviour `P`. -/
def Does (σ : Shape (Moves W D) X) (site : V ↪ X) (t : ℕ) (P : Behaviour Q V V) : Prop :=
  ∃ z : Script (Moves W D) V V,
    Runs (reach W) σ z t (Fintype.card V) (Set.range site) site site P

theorem Does.next {P : Behaviour Q A B} {R : Behaviour Q B C} {f : A → V} {g : B → V} {h : C → V}
    (hp : Does σ site t (P.seat f g)) (hg : g.Injective) (hr : Does σ site s (R.seat g h)) :
    Does σ site (t + s) ((P.seq R).seat f h) := by
  obtain ⟨z, hz⟩ := hp
  obtain ⟨w, hw⟩ := hr
  exact ⟨_, (hz.next hw).le (seat_seq hg)⟩

theorem Does.le {P R : Behaviour Q V V} (h : Does σ site t P) (hp : P ≤ R) : Does σ site t R := by
  obtain ⟨z, hz⟩ := h
  exact ⟨z, hz.le hp⟩

/-- Wires can be moved from any places to any places in any time larger than `K`. -/
theorem Floor.carry (F : Floor σ site) [Nonempty V] (hK : WordBound V K) {f g : S → V}
    (hf : f.Injective) (hg : g.Injective) (ht : K + 1 ≤ t) :
    Does σ site t ((Behaviour.idle Q S).seat f g) := by
  obtain ⟨π, rfl⟩ := exists_permutation hf hg
  obtain ⟨l, hl, hn, rfl⟩ := hK (Near σ site) F.near π
  exact Does.le (F.permute l hl hn ht) (reseat hf Function.injective_id (Equiv.injective _))

/-- One gate of the set-up on its line, with spectators. -/
theorem Floor.act (F : Floor σ site) [Nonempty V] [Nonempty W.arity] (g : W.letters) :
    ∃ e : W.arity ↪ V, ∀ z : Z ↪ rest e, Does σ site 1
      (((script (Net.gate (G := (alphabet W).clocked) () (some (.apply g)))).par
        (Behaviour.idle Q Z)).seat (Sum.elim e fun x => aside e (z x))
          (Sum.elim e fun x => aside e (z x))) := by
  obtain ⟨μ, e, he⟩ := F.line
  refine ⟨e, fun k => ?_⟩
  have hi : Function.Injective fun i => site (e i) := site.injective.comp e.injective
  have h := letter (R := Set.range (site ∘ e)) (some (.apply g)) (he g) hi hi (fun i => ⟨i, rfl⟩)
    (fun i => ⟨i, rfl⟩) (Fintype.card_pos (α := W.arity)) (le_refl (Fintype.card W.arity))
    (le_refl (Fintype.card W.arity))
  obtain ⟨z, hz, -⟩ := F.add_waits h (aside e) fun x ⟨a, ha⟩ =>
    aside_ne e x a (site.injective ha.symm)
  have hs (a : W.arity) : (parts e).symm (e a) = .inr a := (parts e).symm_apply_apply (.inr a)
  refine ⟨_, ((hz.wires (parts e).symm (parts e).symm).weaken (keep (f := e) (g := e) k.injective
    hs hs) (card_parts e).le (range_parts site e)).congr ?_ ?_⟩
  all_goals
    intro v
    obtain ⟨x, rfl⟩ := (parts e).surjective v
    change Sum.elim _ _ ((parts e).symm (parts e x)) = _
    rw [Equiv.symm_apply_apply]
    rcases x with x | x <;> rfl

/-- A fresh qudit at an empty site, with spectators. -/
theorem Floor.prepare (F : Floor σ site) (s : one ↪ V) (k : Z ↪ rest s) :
    ∃ z : Script (Moves W D) (rest s) V, Runs (reach W) σ z 1 (Fintype.card V) (Set.range site)
      (site ∘ aside s) site
      (((script (Net.gate (G := (alphabet W).clocked) () (some .fresh))).par
        (Behaviour.idle Q Z)).seat (Sum.elim (fun x => Empty.elim x) k)
          (Sum.elim s fun x => aside s (k x))) := by
  obtain ⟨μ, hμ⟩ := F.fresh (s ())
  have h := letter (R := Set.range (site ∘ s)) (some .fresh) hμ (start_injective _)
    (one_injective _) (fun x => Empty.elim x) (fun i => ⟨i, rfl⟩) le_rfl
    (start_card.trans_le (Nat.zero_le _)) one_card.le
  obtain ⟨z, hz, -⟩ := F.add_waits h (aside s) fun x ⟨a, ha⟩ =>
    aside_ne s x a (site.injective ha.symm)
  let i : rest s ≃ side (rest s) start := (Equiv.sumEmpty (rest s) Empty).symm
  have hs (a : one) : (parts s).symm (s a) = .inr a := (parts s).symm_apply_apply (.inr a)
  refine ⟨_, ((hz.wires i (parts s).symm).weaken (keep (f := fun x : start => Empty.elim x) (g := s)
    k.injective (fun x => Empty.elim x) hs) (card_parts s).le (range_parts site s)).congr
    (fun _ => rfl) ?_⟩
  intro v
  obtain ⟨x, rfl⟩ := (parts s).surjective v
  change Sum.elim _ _ ((parts s).symm (parts s x)) = _
  rw [Equiv.symm_apply_apply]
  rcases x with x | x <;> rfl

/-- A symbol that contains the identity behaves as idle wires. -/
theorem idle_le {P : Behaviour Q A A} (h₀ : (1 : Act Q A A) ∈ P.space 0)
    (h₁ : ∀ k, 1 ≤ k → P.space k = ⊤) (hl : P.law LinearMap.id) :
    Behaviour.idle Q A ≤ P := by
  refine ⟨fun k M hm => ?_, fun L h => by rwa [show L = _ from h]⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · obtain ⟨c, rfl⟩ := idle_zero hm
    exact Submodule.smul_mem _ c h₀
  rw [h₁ k hk]
  exact Submodule.mem_top

theorem gate_top {G : Alphabet Q} (g : G.Symbol) {k : ℕ} (hk : 1 ≤ k) :
    (script (Net.gate (G := G) () g)).space k = ⊤ :=
  eq_top_iff.mpr fun _ _ => script_mem hk (.inr rfl)

/-- The two waits behave as idle wires. -/
theorem idle_none : Behaviour.idle Q one ≤ script (Net.gate (G := (alphabet W).clocked) () none) :=
  idle_le (script_mem le_rfl (.inl ⟨rfl, (), rfl⟩)) (fun _ => gate_top _) single_one_pull.symm

theorem idle_wait : Behaviour.idle Q one ≤
    script (Net.gate (G := (alphabet W).clocked) () (some .wait)) :=
  idle_le (script_mem le_rfl (.inl ⟨rfl, (), rfl⟩)) (fun _ => gate_top _) single_one_pull.symm

/-- A discarded wire stays where it is, as junk. -/
theorem idle_discard (o : start → one) : Behaviour.idle Q one ≤
    (script (Net.gate (G := (alphabet W).clocked) () (some .discard))).seat id o := by
  refine idle_drop (D := start) (fun k => ?_) (K := (traceWord Q one).adjoint.map) rfl
    (pull_one _ (traceWord_tp Q one)) o
  refine eq_top_iff.mpr fun M _ => Behaviour.mono _ (Nat.zero_le k) ?_
  have h : Set.range (traceWord Q one).op ⊆ {M : Act Q start one | ∃ m ≤ 0,
      Branch (Net.gate (G := (alphabet W).clocked) () (some .discard)) m M} := by
    rintro _ ⟨i, rfl⟩
    exact ⟨0, le_rfl, .inl ⟨rfl, i, rfl⟩⟩
  exact Submodule.span_mono (R := ℂ) (M := Act Q start one) h (traceWord_span (A := one) M)

/-- One gate of a circuit with spectators. -/
theorem Floor.symbol (F : Floor σ site) [Nonempty V] [Nonempty W.arity] (hK : WordBound V K)
    (y : (alphabet W).clocked.Symbol) {f : side ((alphabet W).clocked.input y) Z → V}
    {g : side ((alphabet W).clocked.output y) Z → V} (hf : f.Injective) (hg : g.Injective)
    (ht : 2 * K + 3 ≤ t) :
    Does σ site t (((script (Net.gate (G := (alphabet W).clocked) () y)).par
      (Behaviour.idle Q Z)).seat f g) := by
  have hc := spectators_closed (Q := Q) (Z := Z) (Net.gate (G := (alphabet W).clocked) () y)
  rcases y with _ | (x | _ | _ | _)
  · exact (F.carry hK hf hg (by omega)).le
      (seat_mono (par_idle.trans (par_mono idle_none le_rfl)) f g)
  · obtain ⟨e, he⟩ := F.act (Z := Z) x
    have hn : Fintype.card Z ≤ Fintype.card (rest e) := by
      have h₁ := card_parts e
      have h₂ : Fintype.card W.arity + Fintype.card Z ≤ Fintype.card V :=
        Fintype.card_sum.symm.trans_le (Fintype.card_le_of_injective f hf)
      omega
    obtain ⟨k⟩ := Function.Embedding.nonempty_of_card_le hn
    have hi : (Sum.elim e fun x => aside e (k x) : side W.arity Z → V).Injective :=
      e.injective.sumElim ((aside e).injective.comp k.injective) fun a b h =>
        aside_ne e _ _ h.symm
    have h₁ := F.carry hK hf hi le_rfl
    have h₃ := F.carry hK hi hg (t := t - (K + 1 + 1)) (by omega)
    have h := ((h₁.next hi (he k)).next hi h₃).le
      (seat_mono ((seq_mono hc.before le_rfl).trans hc.after) _ _)
    rwa [show K + 1 + 1 + (t - (K + 1 + 1)) = t by omega] at h
  · exact (F.carry hK hf hg (by omega)).le
      (seat_mono (par_idle.trans (par_mono idle_wait le_rfl)) f g)
  · let e : one ↪ V := ⟨fun x => g (.inl x), hg.comp Sum.inl_injective⟩
    let k : Z ↪ rest e := ⟨fun x => ⟨g (.inr x), fun ⟨a, ha⟩ => Sum.inl_ne_inr (hg ha)⟩,
      fun a b h => Sum.inr_injective (hg (congrArg Subtype.val h))⟩
    let m : side start Z → rest e := Sum.elim (fun x => Empty.elim x) k
    have hm : m.Injective := by
      rintro (a | a) (b | b) h
      · exact Empty.elim a
      · exact Empty.elim a
      · exact Empty.elim b
      exact congrArg Sum.inr (k.injective h)
    have hi := (aside e).injective.comp hm
    obtain ⟨z₁, h₁⟩ := F.carry (t := t - 2) hK hf hi (by omega)
    obtain ⟨z₂, h₂⟩ := F.unload (aside e)
    obtain ⟨z₃, h₃⟩ := F.prepare e k
    have h₂' := h₂.le (reseat hm (aside e).injective Function.injective_id)
    have h₄ := (h₁.next h₂').le ((seat_seq hi).trans (seat_mono idle_seq _ _))
    have h₅ := (h₄.next h₃).le ((seat_seq hm).trans (seat_mono hc.before _ _))
    rw [show t - 2 + 1 + 1 = t by omega] at h₅
    refine ⟨_, h₅.le (le_of_eq ?_)⟩
    congr 1
    funext x
    rcases x with x | x <;> rfl
  have hg' : (fun x : Z => g (.inr x)).Injective := hg.comp Sum.inr_injective
  obtain ⟨π, hπ⟩ := exists_permutation (hf.comp Sum.inr_injective) hg'
  have h := (F.carry (S := side one Z) hK hf (π.injective.comp hf) (t := t) (by omega))
  let o : start → one := fun x => Empty.elim x
  have ho : (onBoth o (id : Z → Z)).Injective :=
    Sum.map_injective.mpr ⟨start_injective o, Function.injective_id⟩
  have hi : (onBoth (id : one → one) (id : Z → Z)).Injective :=
    Sum.map_injective.mpr ⟨Function.injective_id, Function.injective_id⟩
  have h₁ := (par_idle.trans (par_mono (idle_discard (W := W) o) (le_seat _))).trans
    (seat_par (R := Behaviour.idle Q Z) Function.injective_id (start_injective o)
      Function.injective_id Function.injective_id)
  refine h.le (((seat_mono h₁ _ _).trans (seat_seat hi ho hf (π.injective.comp hf))).trans
    (le_of_eq ?_))
  congr 1
  · funext x
    rcases x with x | x <;> rfl
  funext x
  rcases x with x | x
  · exact Empty.elim x
  exact congrFun hπ x

/-- A circuit is run on the sites, with its wires and those of the spectators at given places. -/
theorem Floor.route (F : Floor σ site) [Nonempty V] [Nonempty W.arity] (hK : WordBound V K)
    {A B : Ports} (u : Script (alphabet W).clocked A B) : ∀ {Z : Ports} {f : side A Z → V}
      {g : side B Z → V}, f.Injective → g.Injective → ∀ {t : ℕ},
      (2 * K + 3) * u.events.length ≤ t → u.space + Fintype.card Z ≤ Fintype.card V →
      Does σ site t (((script u).par (Behaviour.idle Q Z)).seat f g) := by
  induction u with
  | gate j y =>
    intro Z f g hf hg t ht _
    exact F.symbol hK y hf hg ((Nat.mul_one _).ge.trans ht)
  | @thenDo A B C u v hu hv =>
    intro Z f g hf hg t ht hs
    have hb := u.output_space
    have h₁ : u.space ≤ (u.thenDo v).space := le_max_left _ _
    have h₂ : v.space ≤ (u.thenDo v).space := le_max_right _ _
    have hc : Fintype.card (side B Z) ≤ Fintype.card V := by
      change Fintype.card (B ⊕ Z) ≤ _
      rw [Fintype.card_sum]
      omega
    obtain ⟨m⟩ := Function.Embedding.nonempty_of_card_le hc
    rw [Net.events, List.length_append, Nat.mul_add] at ht
    have h := ((hu hf m.injective le_rfl (by omega)).next m.injective
      (hv m.injective hg (t := t - (2 * K + 3) * u.events.length) (by omega) (by omega))).le
      (seat_mono then_spectators f g)
    rwa [Nat.add_sub_cancel' (by omega)] at h
  | @both A B C E u v hu hv =>
    intro Z f g hf hg t ht hs
    have hb := u.output_space
    have ha := Entrance.input_space v
    change u.space + v.space + _ ≤ _ at hs
    have hc : Fintype.card (side (side B C) Z) ≤ Fintype.card V := by
      change Fintype.card ((B ⊕ C) ⊕ Z) ≤ _
      rw [Fintype.card_sum, Fintype.card_sum]
      omega
    have hc₁ : Fintype.card (side C Z) = Fintype.card C + Fintype.card Z := Fintype.card_sum
    have hc₂ : Fintype.card (side B Z) = Fintype.card B + Fintype.card Z := Fintype.card_sum
    obtain ⟨m⟩ := Function.Embedding.nonempty_of_card_le hc
    rw [Net.events, List.length_append, Nat.mul_add] at ht
    let i₁ := Behaviour.regroup A C Z
    let o₁ := Behaviour.regroup B C Z
    let i₂ := Behaviour.exchange C B Z
    let o₂ := Behaviour.exchange E B Z
    have h₁ := (hu (hf.comp i₁.injective) (m.injective.comp o₁.injective) le_rfl
      (by omega)).le ((seat_mono first_part _ _).trans
        (seat_wires (hf.comp i₁.injective) (m.injective.comp o₁.injective)))
    have h₂ := (hv (m.injective.comp i₂.injective) (hg.comp o₂.injective)
      (t := t - (2 * K + 3) * u.events.length) (by omega) (by omega)).le
      ((seat_mono second_part _ _).trans
        (seat_wires (m.injective.comp i₂.injective) (hg.comp o₂.injective)))
    have he {Y Z : Ports} (i : Y ≃ Z) (f : Z → V) : (f ∘ i) ∘ i.symm = f :=
      funext fun z => congrArg f (i.apply_symm_apply z)
    rw [he, he] at h₁ h₂
    have h := (h₁.next m.injective h₂).le (seat_mono both_spectators f g)
    rwa [Nat.add_sub_cancel' (by omega)] at h
  | @wires A B C E u i o hu =>
    intro Z f g hf hg t ht hs
    let i' := sides i (Equiv.refl Z)
    let o' := sides o (Equiv.refl Z)
    exact (hu (hf.comp i'.symm.injective) (hg.comp o'.symm.injective) ht hs).le
      ((seat_back hf hg).trans (seat_mono ((wires_par _ _ _ _).trans
        (par_mono (script_wires i o) wires_refl)) f g))

end

/-- Every circuit `u` without geometry, over the gates of the set-up, waits, preparations and
discards, runs on a finite set `V` of sites on which these gates are allowed and which SWAP gates
on neighbours connect. The new circuit takes any time that is large enough compared with the number
of gates of `u`, starts and ends at arbitrary places, has the same map, and each of its faults
counts as at most `max b 2` faults of `u`, where `b` is the arity of the gates. The constant depends
on the set `V` only. (Aharonov and Ben-Or, Theorem 15, the simulation of a gate between distant
qudits by SWAP gates.) -/
theorem exists_routed (V : Ports) : ∃ C : ℕ, ∀ {Q : Ports} [Nonempty Q] {W : SetUp Q}
    [Nonempty W.arity] {D X : Type} (σ : Shape (Moves W D) X) (site : V ↪ X),
    (∀ x : V, ∃ μ, σ (wait W μ) (fun _ => site x) (fun _ => site x)) →
    (∀ x : V, ∃ μ, σ (.inl (some .fresh), μ) (fun _ => site x) (fun _ => site x)) →
    (∀ x : V, ∃ μ, σ (drop W μ) (fun _ => site x) (fun _ => site x)) →
    (∃ μ, ∃ e : W.arity ↪ V, ∀ g, σ (.inl (some (.apply g)), μ) (fun i => site (e i))
      (fun i => site (e i))) →
    (∀ x y : V, Relation.EqvGen (fun x y => ∃ μ, σ (.inr (), μ)
      (fun i : two => site (i.elim x fun _ => y)) (fun i : two => site (i.elim x fun _ => y)))
      x y) →
    ∀ {A B : Ports} (u : Script (alphabet W).clocked A B), u.space ≤ Fintype.card V →
      ∀ (p : A ↪ V) (q : B ↪ V) (T : ℕ), C * (u.events.length + 1) ≤ T →
      ∃ z : Script (Moves W D) A B, z.Timed ∧ z.ticks = T ∧ z.space ≤ Fintype.card V ∧
        z.events.length ≤ T * Fintype.card V ∧
        LaidOut σ z (Set.range site) (site ∘ p) (site ∘ q) ∧ z.ideal.map = u.ideal.map ∧
        (∀ n M, Branch z n M → M ∈ Submodule.span ℂ
          {N | ∃ m ≤ max (Fintype.card W.arity) 2 * n, Branch u m N}) ∧
        (Nonempty B → WaitsLast z) := by
  obtain ⟨K, hK⟩ := exists_word V
  refine ⟨2 * K + 6, fun {Q} _ {W} _ {D X} σ site hw hf hd hl hs {A B} u hu p q T hT => ?_⟩
  have F : Floor σ site := ⟨hw, hf, hd, hl, hs⟩
  have hV : Nonempty V := by
    obtain ⟨_, e, _⟩ := hl
    exact ⟨e (Classical.arbitrary _)⟩
  have hsum {S : Ports} (s : S ↪ V) :
      (Sum.elim s fun x => Empty.elim x : side S start → V).Injective := by
    rintro (a | a) (b | b) h
    · exact congrArg Sum.inl (s.injective h)
    · exact Empty.elim b
    · exact Empty.elim a
    exact Empty.elim a
  have ht : (2 * K + 6) * (u.events.length + 1) =
      (2 * K + 3) * u.events.length + 3 * u.events.length + (2 * K + 6) := by ring
  -- the circuit on all sites, between a layer of preparations and a layer of discards
  have hmid {t : ℕ} (h : (2 * K + 3) * u.events.length ≤ t) :
      ∃ z : Script (Moves W D) A B, Runs (reach W) σ z (1 + t + 1) (Fintype.card V)
        (Set.range site) (site ∘ p) (site ∘ q) (script u) := by
    obtain ⟨z₁, h₁⟩ := F.load p
    obtain ⟨z₂, h₂⟩ := F.route hK u (Z := start) (hsum p) (hsum q) h
      ((congrArg (u.space + ·) start_card).trans_le hu)
    obtain ⟨z₃, h₃⟩ := F.unload q
    have hb : ((script u).par (Behaviour.idle Q start)).seat (Sum.elim p fun x => Empty.elim x)
        (Sum.elim q fun x => Empty.elim x) ≤ (script u).seat p q :=
      (seat_mono ((par_mono le_rfl idle_any).trans forget_junk) _ _).trans
        (seat_seat (f := onLeft start id) (g := onLeft start id) Sum.inl_injective
          Sum.inl_injective (hsum p) (hsum q))
    have hc := script_closed u
    have h₄ := (h₁.next (h₂.le hb)).le ((seat_seq p.injective).trans (seat_mono hc.before _ _))
    exact ⟨_, (h₄.next h₃).le (((seat_seq q.injective).trans (seat_mono hc.after _ _)).trans
      (seat_id _))⟩
  have hout {z : Script (Moves W D) A B} (h : Runs (reach W) σ z T (Fintype.card V)
      (Set.range site) (site ∘ p) (site ∘ q) (script u)) (hl : Nonempty B → WaitsLast z) :
      z.Timed ∧ z.ticks = T ∧ z.space ≤ Fintype.card V ∧
        z.events.length ≤ T * Fintype.card V ∧
        LaidOut σ z (Set.range site) (site ∘ p) (site ∘ q) ∧ z.ideal.map = u.ideal.map ∧
        (∀ n M, Branch z n M → M ∈ Submodule.span ℂ
          {N | ∃ m ≤ max (Fintype.card W.arity) 2 * n, Branch u m N}) ∧
        (Nonempty B → WaitsLast z) :=
    ⟨h.timed, h.ticks, h.space, h.events, h.laid, map_of_pull h.ideal, fun _ _ => h.faults, hl⟩
  rcases isEmpty_or_nonempty B with hB | hB
  · obtain ⟨z, hz⟩ := hmid (t := T - 2) (by omega)
    rw [show 1 + (T - 2) + 1 = T by omega] at hz
    exact ⟨z, hout hz fun h => (not_isEmpty_iff.mpr h hB).elim⟩
  obtain ⟨z, hz⟩ := hmid (t := T - 3) (by omega)
  obtain ⟨w, hw, hl⟩ := F.idle q
  have hw' := hw.weaken le_rfl (Fintype.card_le_of_embedding q) (R' := Set.range site)
    (by rintro _ ⟨v, rfl⟩; exact ⟨_, rfl⟩)
  have h := (hz.next hw').le (script_closed u).after
  rw [show 1 + (T - 3) + 1 + 1 = T by omega] at h
  exact ⟨_, hout h fun _ => hl⟩

end Lattice

end

end FTQCLean.AharonovBenOr.LevelReduction
