/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MeasurementFree.Universal.Magic.Code
import FTQCLean.FT.MeasurementFree.Universal.Magic.FragTower
/-!
# One round of magic state distillation without measurement, as a circuit (Section 15.3.1)

Gottesman, Section 13.5 and Section 15.3.1 (pp. 288–291). In a circuit with classical wires
and preparations of magic states (`MFGad.LvlT`), every preparation of a magic state `T|+⟩` is
replaced by the factory `MFGad.facL`: the result is again such a circuit, whose
preparations of magic states are the fifteen inputs of each factory, and whose other locations
are `CNOT`s, Hadamard and phase gates, preparations of `|0⟩`, resets and copies, and a `Z`
controlled by four bits. The decision of the distillation is taken by that controlled gate:
nothing is measured.

The wires are `W × FW`: the wire `w` of the circuit is `(w, FW.out)`, the output qubit of the
factories that prepare it, and the other `(w, f)` are the ancillas of these factories. Every
location is replaced by a segment of `193` locations: the factory, or the location followed by
`192` locations on no wire.

## Main definitions

* `MFGad.distSeg`, `MFGad.distBit`: the segment of a location, the bits of the new wires.
* `MFGad.LvlT.dist`: the circuit with every magic state made by a factory.
* `MFGad.distN`: `k` rounds.

## Main statements

* `MFGad.LvlT.isT_dist`: the preparations of magic states of the new circuit.
* `MFGad.card_supp_distN_le`: its locations act on at most `max m 15` wires.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 13.5, Section 15.3.1 (pp. 286–291).
-/

open Finset Matrix

namespace HilbertMB

open HilbertStrip SteaneCh Wire

namespace MFGad

variable {W : Type}

open Classical in
/-- **The segment of a location in a round of distillation**: the factory on the ancillas of
the qubit `a` for the preparation of the magic state on `a`; otherwise the location itself,
followed by locations on no wire. -/
noncomputable def distSeg (k : WLoc W) (s : ℕ) : WLoc (W × FW) :=
  if h : ∃ a, k = prepT a then
    (facL.map (WLoc.map (Function.Embedding.sectR h.choose FW))).getD s (WLoc.idle ∅)
  else if s = 0 then k.map (Function.Embedding.sectL W FW.out) else WLoc.idle ∅

/-- The segment of the preparation of a magic state is the factory. -/
theorem distSeg_prepT (a : W) (s : ℕ) :
    distSeg (prepT a) s =
      (facL.map (WLoc.map (Function.Embedding.sectR a FW))).getD s (WLoc.idle ∅) := by
  have h : ∃ b, prepT a = prepT b := ⟨a, rfl⟩
  rw [distSeg, dite_eq_left h, ← prepT_injective h.choose_spec]

/-- The segment of another location is the location, then locations on no wire. -/
theorem distSeg_of_notMem {k : WLoc W} (hk : k ∉ (tFr : Set (WLoc W))) (s : ℕ) :
    distSeg k s =
      if s = 0 then k.map (Function.Embedding.sectL W FW.out) else WLoc.idle ∅ := by
  rw [distSeg, dite_eq_right fun ⟨a, ha⟩ => hk ⟨a, ha.symm⟩]

/-- **The bits after a round of distillation**: the wire `(w, FW.out)` is the wire `w`; the
other wires are the ancillas of the factories. -/
def distBit (bit : W → Bool) (p : W × FW) : Bool :=
  if p.2 = FW.out then bit p.1 else p.2.isBit

/-- The wire `(w, FW.out)` is a bit exactly when `w` is. -/
theorem distBit_out (bit : W → Bool) (w : W) : distBit bit (w, FW.out) = bit w :=
  ite_eq_left rfl

/-- The wires `(a, f)` of a qubit `a` are bits exactly when `f` is a bit of a factory. -/
theorem distBit_of_eq_false {bit : W → Bool} {a : W} (ha : bit a = false) (f : FW) :
    distBit bit (a, f) = f.isBit := by
  by_cases hf : f = FW.out
  · subst hf
    exact (distBit_out bit a).trans ha
  · exact ite_eq_right hf

/-- **The preparation of a magic state placed on other wires** is the preparation of a magic
state on the image of its qubit. -/
theorem map_prepT {W' : Type} (e : W ↪ W') (a : W) :
    (prepT a).map e = prepT (e a) := by
  have key : ∀ (S : Finset W') (hS : S = {e a}) (ζ : Lab S → ℂ),
      (∀ s : Lab {e a}, ζ ⟨s.val, fun w hw => s.property w (hS ▸ hw)⟩ = tState (e a) s) →
      WLoc.prep S ζ = prepT (e a) := by
    rintro S rfl ζ hζ
    exact congrArg (WLoc.prep _) (funext hζ)
  exact key _ (Finset.map_singleton e a) _ fun s => rfl

section Dom

variable [Fintype W] [DecidableEq W]

/-- The idle location on no wire has a gadget in the table with magic states. -/
theorem idle_empty_mem_mfDomT (bit : W → Bool) : (WLoc.idle ∅ : WLoc W) ∈ mfDomT bit :=
  mem_mfDomT_of_mem_mfDom ⟨fun w hw => absurd hw (Finset.notMem_empty w), fun _ _ e => nomatch e⟩

/-- **A location with a gadget in the table with magic states, placed on other wires**, has a
gadget in that table, if the placement sends qubits to qubits and bits to bits. -/
theorem map_mem_mfDomT {W' : Type} [Fintype W'] [DecidableEq W'] (e : W ↪ W')
    {bit : W → Bool} {bit' : W' → Bool} (hb : ∀ w, bit' (e w) = bit w) {k : WLoc W}
    (hk : k ∈ mfDomT bit) : k.map e ∈ mfDomT bit' := by
  rcases hk with hk | ⟨a, ha, rfl⟩
  · exact mem_mfDomT_of_mem_mfDom ⟨WLoc.ok_map e hb hk.1, IsPrep0.map e hk.2⟩
  · rw [map_prepT]
    exact prepT_mem_mfDomT ((hb a).trans ha)

/-- A location of the table with magic states that is not fragile stays not fragile when it
is placed on other wires. -/
theorem map_notMem_tFr {W' : Type} (e : W ↪ W') {bit : W → Bool}
    {k : WLoc W} (hk : k ∈ mfDomT bit) (hf : k ∉ (tFr : Set (WLoc W))) :
    k.map e ∉ (tFr : Set (WLoc W')) :=
  notMem_tFr_of_isPrep0 (IsPrep0.map e (mem_mfDom_of_notMem_tFr hk hf).2)

/-- The qubit of the preparation of a magic state with a gadget is a qubit. -/
theorem eq_false_of_prepT_mem_mfDomT {bit : W → Bool} {a : W} (h : prepT a ∈ mfDomT bit) :
    bit a = false := by
  rcases h with h | ⟨b, hb, he⟩
  · exact absurd h (prepT_notMem_mfDom bit a)
  · rwa [prepT_injective he]

/-- The locations of the factory, padded by idle locations on no wire, have gadgets in the
table with magic states. -/
theorem getD_facL_mem_mfDomT (s : ℕ) : facL.getD s (WLoc.idle ∅) ∈ mfDomT FW.isBit := by
  rcases getD_mem_or facL s (WLoc.idle ∅) with h | h
  · exact facL_mem_mfDomT h
  · rw [h]
    exact idle_empty_mem_mfDomT _

/-- **The locations of the segment of a location with a gadget have gadgets** in the table
with magic states. -/
theorem distSeg_mem_mfDomT {bit : W → Bool} {k : WLoc W} (hk : k ∈ mfDomT bit) (s : ℕ) :
    distSeg k s ∈ mfDomT (distBit bit) := by
  by_cases hf : k ∈ (tFr : Set (WLoc W))
  · obtain ⟨a, rfl⟩ := hf
    rw [distSeg_prepT, getD_map_wlocMap]
    exact map_mem_mfDomT _ (distBit_of_eq_false (eq_false_of_prepT_mem_mfDomT hk))
      (getD_facL_mem_mfDomT s)
  · rw [distSeg_of_notMem hf]
    split_ifs
    · exact map_mem_mfDomT _ (distBit_out bit) hk
    · exact idle_empty_mem_mfDomT _

/-- The locations of the segment of a location with a gadget are well typed. -/
theorem distSeg_ok {bit : W → Bool} {k : WLoc W} (hk : k ∈ mfDomT bit) (s : ℕ) :
    (distSeg k s).Ok (distBit bit) := by
  rcases distSeg_mem_mfDomT hk s with h | ⟨a, ha, he⟩
  · exact h.1
  · rw [he]
    exact prepT_ok ha

end Dom

/-- The wires of the segment of a location are wires `(w, f)` with `w` a wire of the
location. -/
theorem mem_supp_of_mem_supp_distSeg [DecidableEq W] {k : WLoc W} {s : ℕ} {w : W} {f : FW}
    (hx : (w, f) ∈ (distSeg k s).supp) : w ∈ k.supp := by
  by_cases hf : k ∈ (tFr : Set (WLoc W))
  · obtain ⟨a, rfl⟩ := hf
    rw [distSeg_prepT, getD_map_wlocMap, WLoc.supp_map] at hx
    obtain ⟨f', -, he⟩ := Finset.mem_map.1 hx
    rw [← (Prod.mk.inj he).1]
    exact Finset.mem_singleton_self a
  · rw [distSeg_of_notMem hf] at hx
    split_ifs at hx
    · rw [WLoc.supp_map] at hx
      obtain ⟨w', hw', he⟩ := Finset.mem_map.1 hx
      rwa [← (Prod.mk.inj he).1]
    · exact absurd hx (Finset.notMem_empty _)

/-- The segment of a location acts on at most as many wires as the location, or on at most
five. -/
theorem card_supp_distSeg_le [DecidableEq W] (k : WLoc W) (s : ℕ) :
    (distSeg k s).supp.card ≤ max k.supp.card 5 := by
  by_cases hf : k ∈ (tFr : Set (WLoc W))
  · obtain ⟨a, rfl⟩ := hf
    rw [distSeg_prepT, getD_map_wlocMap, WLoc.supp_map, Finset.card_map]
    rcases getD_mem_or facL s (WLoc.idle ∅) with h | h
    · exact le_max_of_le_right (card_supp_facL_le h)
    · rw [h]
      simp [WLoc.supp]
  · rw [distSeg_of_notMem hf]
    split_ifs
    · rw [WLoc.supp_map, Finset.card_map]
      exact le_max_left _ _
    · simp [WLoc.supp]

variable {Out : Type} [Fintype Out] [DecidableEq Out]

/-- The locations of the circuit of factories are well typed. -/
theorem LvlT.dist_ok (X : LvlT Out) (p : Fin (slotN X.n facK + 2)) :
    (slotKind (fun j => distSeg (X.Ws.kind j)) p).Ok (distBit X.Ws.bit) :=
  distSeg_ok (X.hdom _) _

/-- Every copy of the circuit of factories writes onto a fresh bit. -/
theorem LvlT.dist_fresh (X : LvlT Out) (p : Fin (slotN X.n facK + 2)) (q c : X.W × FW)
    (h : slotKind (fun j => distSeg (X.Ws.kind j)) p = WLoc.copy q c) :
    FreshAt (slotKind (K := facK) fun j => distSeg (X.Ws.kind j)) p.val c := by
  obtain ⟨⟨j, s⟩, rfl⟩ := (slotIx X.n facK).surjective p
  rw [slotKind_slotIx] at h
  by_cases hf : X.Ws.kind j ∈ (tFr : Set (WLoc X.W))
  · obtain ⟨a, ha⟩ := hf
    rw [← ha, distSeg_prepT, getD_map_wlocMap] at h
    obtain ⟨q₀, c₀, hk, rfl⟩ := WLoc.eq_copy_of_map_eq_copy _ h
    obtain ⟨i, hi, hr, hm⟩ := copyFresh_facL s.val q₀ c₀ hk
    refine ⟨slotIx X.n facK (j, ⟨i, hi.trans s.isLt⟩), ?_, ?_, fun l hl1 hl2 => ?_⟩
    · rw [← Fin.lt_def, slotIx_lt_iff]
      exact Or.inr ⟨rfl, hi⟩
    · rw [slotKind_slotIx, ← ha, distSeg_prepT, getD_map_wlocMap, hr]
      rfl
    · obtain ⟨⟨j', s'⟩, rfl⟩ := (slotIx X.n facK).surjective l
      rw [← Fin.lt_def, slotIx_lt_iff] at hl1 hl2
      simp only [Fin.lt_def, Fin.ext_iff] at hl1 hl2
      obtain rfl : j' = j := Fin.ext (by omega)
      rw [slotKind_slotIx, ← ha, distSeg_prepT, getD_map_wlocMap, WLoc.supp_map,
        Finset.mem_map']
      exact fun hc => absurd hc (hm s'.val (by omega) (by omega))
  · rw [distSeg_of_notMem hf] at h
    split_ifs at h with hs0
    obtain ⟨q₀, c₀, hk, rfl⟩ := WLoc.eq_copy_of_map_eq_copy _ h
    obtain ⟨i, hi, hr, hm⟩ := X.Ws.fresh j q₀ c₀ hk
    have hr' : X.Ws.kind i ∉ (tFr : Set (WLoc X.W)) := by
      rintro ⟨b, hb⟩
      rw [hr] at hb
      simp [prepT] at hb
    refine ⟨slotIx X.n facK (i, ⟨0, NeZero.pos facK⟩), ?_, ?_, fun l hl1 hl2 => ?_⟩
    · rw [← Fin.lt_def, slotIx_lt_iff]
      exact Or.inl hi
    · rw [slotKind_slotIx, distSeg_of_notMem hr', ite_eq_left rfl, hr]
      rfl
    · obtain ⟨⟨j', s'⟩, rfl⟩ := (slotIx X.n facK).surjective l
      rw [← Fin.lt_def, slotIx_lt_iff] at hl1 hl2
      simp only [Fin.lt_def, Fin.ext_iff, hs0] at hl1 hl2
      rw [slotKind_slotIx]
      rcases eq_or_ne j' i with rfl | hj
      · rw [distSeg_of_notMem hr', ite_eq_right (by omega)]
        exact fun hc => absurd hc (Finset.notMem_empty _)
      · have hj' : j'.val ≠ i.val := fun e => hj (Fin.ext e)
        intro hc
        obtain ⟨S, hS⟩ := hm j' (by omega) (by omega) (mem_supp_of_mem_supp_distSeg hc)
        have hS' : X.Ws.kind j' ∉ (tFr : Set (WLoc X.W)) := by
          rintro ⟨b, hb⟩
          rw [hS] at hb
          simp [prepT] at hb
        rw [distSeg_of_notMem hS'] at hc ⊢
        split_ifs at hc ⊢
        · exact ⟨_, (congrArg _ hS).trans rfl⟩
        · exact absurd hc (Finset.notMem_empty _)

/-- **The circuit with every magic state made by a factory**, as a circuit with classical
wires: the ancillas start in `|0⟩` and are not read. -/
noncomputable def LvlT.distWs (X : LvlT Out) : WSpec (X.W × FW) (slotN X.n facK) Out where
  bit := distBit X.Ws.bit
  kind := slotKind fun j => distSeg (X.Ws.kind j)
  ok := X.dist_ok
  fresh := X.dist_fresh
  input := ancInput FW.out X.Ws.input
  input_norm := ancInput_norm FW.out X.Ws.input_norm
  read σ := X.Ws.read fun w => σ (w, FW.out)

/-- The locations of the circuit of factories have gadgets in the table with magic states. -/
theorem LvlT.dist_mem_dom (X : LvlT Out) (p : Fin (slotN X.n facK + 2)) :
    X.distWs.kind p ∈ mfDomT X.distWs.bit :=
  distSeg_mem_mfDomT (X.hdom _) _

/-- **One round of magic state distillation without measurement** (Gottesman, Sections 13.5,
15.3.1): every preparation of a magic state is replaced by the factory `MFGad.facL`, which
makes the state from fifteen magic states and decides its correction by a gate controlled by
the syndrome bits. -/
noncomputable def LvlT.dist (X : LvlT Out) : LvlT Out where
  W := X.W × FW
  n := slotN X.n facK
  Ws := X.distWs
  hdom := X.dist_mem_dom

/-- **`k` rounds of magic state distillation without measurement.** -/
noncomputable def distN (X : LvlT Out) : ℕ → LvlT Out
  | 0 => X
  | k + 1 => (distN X k).dist

/-- **The preparations of magic states after a round of distillation**: the fifteen inputs of
the factory of every preparation of a magic state. -/
theorem LvlT.isT_dist (X : LvlT Out) (j : Fin (X.n + 2)) (s : Fin facK) :
    X.dist.isT (slotIx X.n facK (j, s)) = (X.isT j && decide (s ∈ tSlots)) := by
  rw [Bool.eq_iff_iff]
  simp only [LvlT.isT, Bool.and_eq_true, decide_eq_true_eq]
  change slotKind (fun j => distSeg (X.Ws.kind j)) (slotIx X.n facK (j, s)) ∈ _ ↔ _
  rw [slotKind_slotIx]
  by_cases hf : X.Ws.kind j ∈ (tFr : Set (WLoc X.W))
  · simp only [hf, true_and]
    obtain ⟨a, ha⟩ := hf
    rw [← ha, distSeg_prepT, getD_map_wlocMap]
    by_cases hs : s ∈ tSlots
    · obtain ⟨i, hi⟩ := (Finset.mem_filter.1 hs).2
      simp only [hs, iff_true]
      rw [hi, facL_getD_tSlot, map_prepT]
      exact prepT_mem_tFr _
    · simp only [hs, iff_false]
      exact map_notMem_tFr _ (getD_facL_mem_mfDomT s.val) (facL_getD_notMem_tFr fun i hi =>
        hs (Finset.mem_filter.2 ⟨Finset.mem_univ _, i, hi⟩))
  · simp only [hf, false_and, iff_false]
    rw [distSeg_of_notMem hf]
    split_ifs
    · exact map_notMem_tFr _ (X.hdom j) hf
    · rintro ⟨b, hb⟩
      simp [prepT] at hb

/-- If every location of a circuit acts on at most `max m 15` wires, so does every location
of the circuit of factories. -/
theorem card_supp_dist_le (X : LvlT Out) {m : ℕ} (hm : ∀ j, (X.Ws.supp j).card ≤ max m 15)
    (p : Fin (X.dist.n + 2)) : (X.dist.Ws.supp p).card ≤ max m 15 :=
  (card_supp_distSeg_le (X.Ws.kind ((slotIx X.n facK).symm p).1)
    ((slotIx X.n facK).symm p).2.val).trans (max_le (hm _) (le_max_of_le_right (by norm_num)))

/-- Every location of `k` rounds of distillation acts on at most `max m 15` wires. -/
theorem card_supp_distN_le (X : LvlT Out) {m : ℕ} (hm : ∀ j, (X.Ws.supp j).card ≤ m) (k : ℕ)
    (p : Fin ((distN X k).n + 2)) : ((distN X k).Ws.supp p).card ≤ max m 15 := by
  induction k with
  | zero => exact (hm p).trans (le_max_left _ _)
  | succ k ih => exact card_supp_dist_le (distN X k) ih p

end MFGad

end HilbertMB
