/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Implementation.Contract
import FTQCLean.FT.AharonovBenOr.Network.Implementation.Cost
import FTQCLean.FT.AharonovBenOr.Network.Implementation.Names
import FTQCLean.FT.AharonovBenOr.Network.Circuit.Volume
import FTQCLean.FT.AharonovBenOr.Network.Induction.CleanCut
import FTQCLean.FT.AharonovBenOr.Network.Induction.Realization
import FTQCLean.FT.AharonovBenOr.Network.Induction.Tagging
import FTQCLean.FT.AharonovBenOr.Network.Response.Evaluate

/-!
# Exact change of the gate set of a fault-tolerant library

Let `P` be a library of gadgets over a gate set `G` which satisfies the local rule: a gadget with at
most `k` faults acts as its gate between blocks that respect a boundary. Suppose that every gate of
`K` is exactly a circuit over `G`, and every gate of `G` is exactly a circuit over `K`. Replacing
the gates of `K` by these circuits, encoding the result with `P`, and writing the physical gates of
`G` again as circuits over `K` gives a library for `K` over `K` itself. It satisfies the same local
rule with the same `k` and boundary, because a faulty circuit in place of a gate is a faulty gate,
and because `k` faults leave no gadget of `P` with more than `k` faults.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q X A B C D S : Ports} {G K : Alphabet Q} {J : Type} {a b k m t s w p : ℕ}

theorem parallel_mono {U U' : Space Q B A} {V V' : Space Q D C} (hu : U ≤ U') (hv : V ≤ V') :
    parallel U V ≤ parallel U' V' := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨M, hm, N, hn, rfl⟩
  exact parallel_mem (hu hm) (hv hn)

theorem route_mono (e : D ≃ B) (d : C ≃ A) {U U' : Space Q B A} (h : U ≤ U') :
    route e d U ≤ route e d U' :=
  Submodule.map_mono h

theorem Boundary.through_gate {b : Boundary Q X} {α : A → Bool} {β : B → Bool} {U V : Space Q B A}
    (h : U ≤ V) : b.through α β U ≤ b.through α β V := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨L, R, G, hl, hr, hg, rfl⟩
  exact b.factor hl hr (h hg)

/-- The tally is the number of marked slots. -/
theorem tally_card {n : ℕ} (f : Fin n → Bool) : tally f = Fintype.card {i // f i = true} := by
  rw [tally_eq_filter_card, Fintype.card_subtype]

namespace Net

theorem run_quiet (u : Net G J A B) (d : Hardware G J) :
    u.run (fun _ => false) d = u.ideal := by
  unfold ideal
  induction u with
  | gate => rfl
  | thenDo u v hu hv | both u v hu hv => rw [run, run, hu, hv]
  | wires u i o hu => rw [run, run, hu]

/-- A fault-free circuit has no other operators than those of its channel. -/
theorem path_quiet (u : Net G J A B) (hu : u.events.Nodup) {U : Space Q B A}
    (h : ∀ i, u.ideal.op i ∈ U) : u.path (fun _ => false) ≤ U := by
  rw [path_eq_span_histories _ _ hu]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨d, i, rfl⟩
  rw [← run_quiet u d] at h
  exact h i

end Net

namespace Implementation

/-- Every gate is implemented exactly, as a channel. -/
def Exact (L : Implementation G K s) : Prop := ∀ g, (L.body g).ideal.map = (G.gate g).map

variable {L : Implementation G K s}

theorem Exact.body_path (h : L.Exact) (hf : L.Fits t w) (g : G.Symbol) :
    (L.body g).path (fun _ => false) ≤ alphabetSpace G g :=
  Net.path_quiet _ (hf.once g)
    (channel_span (h g) fun i => Submodule.subset_span ⟨i, rfl⟩)

/-- A gate is faulty when one of the gates of its circuit is. -/
def struckGates (h : J × Fin s → Bool) (j : J) : Bool := decide (∃ i, h (j, i) = true)

/-- A faulty implementation of a circuit is a faulty run of the circuit. -/
theorem Exact.expand_path (hx : L.Exact) (hf : L.Fits t w) (h : J × Fin s → Bool)
    (u : Net G J A B) : (L.expand u).path h ≤ u.path (struckGates h) := by
  induction u with
  | gate j g =>
    rw [expand, Net.path_index, Net.path]
    by_cases hj : ∃ i, h (j, i) = true
    · rw [struckGates, decide_eq_true hj, ite_eq_left rfl]
      exact le_top
    have he : h ∘ Prod.mk j = fun _ => false :=
      funext fun i => Bool.eq_false_iff.mpr fun hi => hj ⟨i, hi⟩
    rw [struckGates, decide_eq_false hj, ite_eq_right (by decide), he]
    exact hx.body_path hf g
  | thenDo u v hu hv => exact serial_mono hv hu
  | both u v hu hv => exact parallel_mono hu hv
  | wires u i o hu => exact route_mono o i hu

/-- An exact implementation does not change the channel of a circuit. -/
theorem Exact.expand_ideal (hx : L.Exact) (u : Net G J A B) :
    (L.expand u).ideal.map = u.ideal.map := by
  induction u with
  | gate j g =>
    rw [expand, Net.ideal_index]
    exact hx g
  | thenDo u v hu hv =>
    change ((L.expand v).ideal.comp (L.expand u).ideal).map = (v.ideal.comp u.ideal).map
    apply LinearMap.ext
    intro M
    rw [KrausFamily.map_comp, KrausFamily.map_comp, hu, hv]
  | both u v hu hv =>
    change (tensorDevice (L.expand u).ideal (L.expand v).ideal).map =
      (tensorDevice u.ideal v.ideal).map
    rw [← forward_product, ← forward_product, hu, hv]
  | wires u i o hu =>
    change ((L.expand u).ideal.reindex (move Q i) (move Q o)).map =
      (u.ideal.reindex (move Q i) (move Q o)).map
    rw [← forward_route, ← forward_route, hu]

/-- If each of finitely many gates is exactly a timed circuit of `t` ticks, these circuits form an
exact implementation with a common number of slots and a common width factor. -/
theorem exists_exact [Finite G.Symbol] (t : ℕ)
    (hG : ∀ g : G.Symbol, 0 < max (Fintype.card (G.input g)) (Fintype.card (G.output g)))
    (h : ∀ g : G.Symbol, ∃ v : Script K (G.input g) (G.output g),
      v.Timed ∧ v.ticks = t ∧ v.ideal.map = (G.gate g).map) :
    ∃ (s w : ℕ) (L : Implementation G K s), L.Exact ∧ L.Fits t w := by
  have := Fintype.ofFinite G.Symbol
  choose v hv ht hi using h
  have hs (g : G.Symbol) : (v g).events.length ≤ univ.sup fun g => (v g).events.length :=
    le_sup (f := fun g => (v g).events.length) (mem_univ g)
  have hw (g : G.Symbol) : (v g).space ≤ univ.sup fun g => (v g).space :=
    le_sup (f := fun g => (v g).space) (mem_univ g)
  refine ⟨_, univ.sup fun g => (v g).space, ⟨fun g => Script.place (v g) (hs g)⟩,
    fun g => ?_, fun g => ?_, fun g => ?_, fun g => ?_, fun g => ?_⟩
  · refine Eq.trans ?_ (hi g)
    change (Script.place (v g) (hs g)).ideal.map = _
    rw [Script.place, Net.ideal_index]
    conv_rhs => rw [← (Script.tag (v g)).erases]
    rw [Net.forget, Net.ideal_index]
  · exact Script.place_once _ _
  · exact (Script.place_timed _ _).mpr (hv g)
  · exact (Script.place_ticks _ _).trans (ht g)
  exact (Script.place_space _ _).trans_le ((hw g).trans (Nat.le_mul_of_pos_left _ (hG g)))

/-- The implementation of a script, as a script. -/
def script (L : Implementation G K s) (u : Script G A B) : Script K A B := (L.expand u).forget

theorem Fits.script_timed (hf : L.Fits t w) {u : Script G A B} (hu : u.Timed) :
    (L.script u).Timed :=
  (Net.forget_timed _).mpr (hf.timed_expand u hu)

theorem Fits.script_ticks (hf : L.Fits t w) (u : Script G A B) :
    (L.script u).ticks = u.ticks * t :=
  (Net.forget_ticks _).trans (hf.ticks_expand u)

theorem Exact.script_ideal (hx : L.Exact) (u : Script G A B) :
    (L.script u).ideal.map = u.ideal.map := by
  unfold script Net.forget
  rw [Net.ideal_index]
  exact hx.expand_ideal u

end Implementation

namespace Book

variable {P : Book G S m} {β : Boundary Q (words S Q)}

/-- If no gadget has more than `k` faults, the encoded circuit acts as the fault-free circuit
between blocks that respect the boundary. -/
theorem LocalRule.clean_grow (r : P.LocalRule β k) (h : J × Fin m → Bool)
    (hh : ∀ j, tally (h ∘ Prod.mk j) ≤ k) (u : Net G J A B) :
    grouping ((P.grow u).path h) ≤
      β.through (Clean A) (Clean B) (u.path fun _ => false) := by
  induction u with
  | gate j g =>
    rw [grow, Net.path_index]
    exact r g _ (hh j)
  | thenDo u v hu hv => exact (((Fits.good hv).compose (Fits.good hu)).restrict
      (grouping_serial _)).inside
  | both u v hu hv =>
    rename_i A B C D
    have h := (((Fits.good hu).tensor (Fits.good hv)).restrict (grouping_parallel _)).inside
    have e₁ : (Sum.elim (Clean A) (Clean C) : side A C → Bool) = Clean (side A C) :=
      funext fun i => by cases i <;> rfl
    have e₂ : (Sum.elim (Clean B) (Clean D) : side B D → Bool) = Clean (side B D) :=
      funext fun i => by cases i <;> rfl
    rw [← e₁, ← e₂]
    exact h
  | wires u i o hu =>
    exact (((Fits.good hu).reroute o i).restrict (grouping_route o i)).inside

/-- The location of a gate in the new library: the gate of `G` in the first circuit, the slot of
its gadget, and the gate of `K` in the second circuit. -/
def slots (a m b : ℕ) : (Fin a × Fin m) × Fin b ≃ Fin (a * m * b) :=
  (finProdFinEquiv.prodCongr (Equiv.refl _)).trans finProdFinEquiv

/-- The library for `K` over `K` obtained from a library for `G` over `G`. -/
def convert (P : Book G S m) (M : Implementation K G a) (L : Implementation G K b) :
    Book K S (a * m * b) where
  recipe g := (L.expand (P.grow (M.body g))).index (slots a m b)

variable {M : Implementation K G a} {L : Implementation G K b}

theorem LocalRule.convert (r : P.LocalRule β k) (hM : M.Exact) (hm : M.Fits t w)
    (hL : L.Exact) {t' w' : ℕ} (hl : L.Fits t' w') : (P.convert M L).LocalRule β k := by
  intro g h hh
  let h' := h ∘ slots a m b
  change grouping (((L.expand (P.grow (M.body g))).index (slots a m b)).path h) ≤ _
  rw [Net.path_index]
  have hx := hL.expand_path hl h' (P.grow (M.body g))
  have hj (j : Fin a) : tally (Implementation.struckGates h' ∘ Prod.mk j) ≤ k := by
    refine le_trans ?_ hh
    rw [tally_card, tally_card]
    have hc (i : {i // (Implementation.struckGates h' ∘ Prod.mk j) i = true}) :
        ∃ x, h' ((j, i.val), x) = true := of_decide_eq_true i.property
    choose x hx using hc
    refine Fintype.card_le_of_injective (fun i => ⟨slots a m b ((j, i.val), x i), hx i⟩) ?_
    intro i i' he
    have := (slots a m b).injective (Subtype.ext_iff.mp he)
    exact Subtype.ext (congrArg (fun z => z.1.2) this)
  exact (Submodule.map_mono hx).trans
    ((r.clean_grow _ hj (M.body g)).trans (Boundary.through_gate (hM.body_path hm g)))

theorem Schedule.convert (hs : P.Schedule s p) (hm : M.Fits t w) {t' w' : ℕ}
    (hl : L.Fits t' w') : (P.convert M L).Schedule (t * s * t') (w * p * w') where
  once g := by
    change ((L.expand (P.grow (M.body g))).index _).events.Nodup
    rw [Net.events_index]
    exact (hl.nodup _ (hs.once_grow _ (hm.once g))).map (slots a m b).injective
  timed g := (Net.timed_index _ _).mpr (hl.timed_expand _ (hs.timed_grow _ (hm.timed g)))
  ticks g := by
    change ((L.expand (P.grow (M.body g))).index _).ticks = _
    rw [Net.ticks_index, hl.ticks_expand, hs.ticks_grow, hm.ticks]
  space g := by
    change ((L.expand (P.grow (M.body g))).index _).space ≤ _
    rw [Net.space_index, ← mul_assoc, ← mul_assoc]
    exact (hl.space_expand _).trans (Nat.mul_le_mul_right _ ((hs.space_grow _).trans
      (Nat.mul_le_mul_right _ (hm.space g))))

end Book

end

end FTQCLean.AharonovBenOr.LevelReduction
