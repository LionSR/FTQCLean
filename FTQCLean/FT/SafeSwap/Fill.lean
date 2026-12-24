/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SafeSwap.Moves

/-!
# The time steps of a circuit with safe SWAPs

Gottesman, Definition 10.1 and Section 15.2.2: in the circuit with safe SWAPs
(`FTQCLean.FT.SafeSwap.Moves`) every wire is acted on by exactly one location at every time step,
and locations in progress at the same time do not meet.

## Main definitions

* `HilbertMB.MemTower.Compat`: two locations that may run at the same time.
* `HilbertMB.MemTower.Fill`: a list of entries that acts on every wire of a set at every step of a
  time interval, and on no other wire and at no other step.

## Main statements

* `HilbertMB.MemTower.Fill.append`, `HilbertMB.MemTower.Fill.union`: lists one after the other in
  time, and side by side.
* `HilbertMB.MemTower.QSpec.fill_safeL`: **the circuit with safe SWAPs fills all wires at all
  times**.
* `HilbertMB.MemTower.QSpec.isSched_ofEntries`, `HilbertMB.MemTower.QSpec.isFull_ofEntries`: such a
  circuit is a valid schedule without idle steps.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Definition 10.1, Section 15.2.2.
-/

open Finset Matrix

namespace HilbertMB

open HilbertStrip MemEC BlockCode SafeSwap

namespace MemTower

variable {W D A : Type} [Fintype W] [DecidableEq W] [Fintype D] [DecidableEq D] {n : ℕ}
  {Out : Type}

/-! ### Locations at the same time -/

/-- **Two locations that may run at the same time**: they act on disjoint wires and neither reads a
memory slot that the other one writes. -/
def Compat (a b : QK W) : Prop :=
  Disjoint a.supp b.supp ∧ a.ReadsOn {x | x ∉ b.wr} ∧ b.ReadsOn {x | x ∉ a.wr}

/-- A location that neither reads nor writes the classical memory. -/
def Quiet (a : QK W) : Prop := a.wr = ∅ ∧ ∀ S, a.ReadsOn S

theorem Quiet.compat {a b : QK W} (ha : Quiet a) (h : Disjoint a.supp b.supp) : Compat a b :=
  ⟨h, ha.2 _, b.readsOn_of_forall_mem fun x => by simp [ha.1]⟩

theorem Compat.symm {a b : QK W} (h : Compat a b) : Compat b a := ⟨h.1.symm, h.2.2, h.2.1⟩

theorem quiet_idle (w : W) : Quiet (QK.idle w) := ⟨rfl, QK.readsOn_idle w⟩

theorem quiet_cx (u v : W) : Quiet (QK.cx u v) := ⟨rfl, QK.readsOn_cx u v⟩

theorem quiet_prep (w : W) : Quiet (QK.prep w) := ⟨rfl, QK.readsOn_prep w⟩

/-- **The memory slots read by a location on other wires.** -/
theorem QK.ReadsOn.at {a : QK D} {S : Set D} (h : a.ReadsOn S) {ι hm : D → W} {S' : Set W}
    (hS : ∀ d ∈ S, hm d ∈ S') : (a.at ι hm).ReadsOn S' := by
  intro m m' hmm
  have h1 : a.op.gate (m ∘ hm) = a.op.gate (m' ∘ hm) := h _ _ fun d hd => hmm _ (hS d hd)
  cases a with
  | prep q => rfl
  | had q => rfl
  | cx q q' => rfl
  | measZ q => rfl
  | measX q => rfl
  | inj q => rfl
  | pauli q f =>
    funext o
    have h2 : place1 q (pauliM (f (m ∘ hm)).1 (f (m ∘ hm)).2) =
        place1 q (pauliM (f (m' ∘ hm)).1 (f (m' ∘ hm)).2) := congrFun h1 ()
    exact congrArg (place1 (ι q)) (CompiledEC.place1_injective q h2)
  | phase q f =>
    funext o
    have h2 : place1 q (phaseM (f (m ∘ hm))) = place1 q (phaseM (f (m' ∘ hm))) := congrFun h1 ()
    exact congrArg (place1 (ι q)) (CompiledEC.place1_injective q h2)

omit [Fintype W] [Fintype D] [DecidableEq D] in
theorem QK.wr_at (ι hm : D → W) (a : QK D) : (a.at ι hm).wr = a.wr.image ι := by
  cases a <;> simp [QK.at, QK.wr]

/-! ### Filled time intervals -/

/-- **The entries `L` fill the wires `V` at the steps from `a` to `b`** (`b` excluded): they act on
wires of `V` at these steps only, on every wire of `V` at every one of these steps, and two entries
that are not in the order of time may run at the same time. -/
def Fill (V : Finset W) (a b : ℕ) (L : List (Entry W n)) : Prop :=
  (∀ x ∈ L, x.1.supp ⊆ V ∧ a ≤ x.2.1 ∧ x.2.1 < b) ∧
    (∀ w ∈ V, ∀ t, a ≤ t → t < b → ∃ x ∈ L, w ∈ x.1.supp ∧ x.2.1 = t) ∧
    L.Pairwise fun x y => y.2.1 ≤ x.2.1 → Compat x.1 y.1

variable {V V' : Finset W} {a b c : ℕ} {L L' : List (Entry W n)}

theorem Fill.nil (V : Finset W) (a : ℕ) : Fill V a a ([] : List (Entry W n)) :=
  ⟨by simp, fun _ _ _ h1 h2 => absurd h1 (by omega), List.Pairwise.nil⟩

theorem Fill.single (k : QK W) (t : ℕ) (y : Option (Fin (n + 2))) :
    Fill k.supp t (t + 1) [(k, t, y)] := by
  refine ⟨fun x hx => ?_, fun w hw t' h1 h2 => ⟨_, List.mem_singleton_self _, hw, ?_⟩,
    List.pairwise_singleton _ _⟩
  · rw [List.mem_singleton.1 hx]
    exact ⟨Subset.rfl, le_rfl, Nat.lt_succ_self t⟩
  · change t = t'
    omega

/-- **One list after the other in time.** -/
theorem Fill.append (h : Fill V a b L) (h' : Fill V b c L') (hab : a ≤ b) (hbc : b ≤ c) :
    Fill V a c (L ++ L') := by
  refine ⟨fun x hx => ?_, fun w hw t h1 h2 => ?_, List.pairwise_append.2 ⟨h.2.2, h'.2.2, ?_⟩⟩
  · rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨h1, h2, h3⟩ := h.1 x hx
      exact ⟨h1, h2, by omega⟩
    · obtain ⟨h1, h2, h3⟩ := h'.1 x hx
      exact ⟨h1, by omega, h3⟩
  · by_cases ht : t < b
    · obtain ⟨x, hx, h3⟩ := h.2.1 w hw t h1 ht
      exact ⟨x, List.mem_append_left _ hx, h3⟩
    · obtain ⟨x, hx, h3⟩ := h'.2.1 w hw t (by omega) h2
      exact ⟨x, List.mem_append_right _ hx, h3⟩
  · intro x hx y hy hyx
    have h1 := (h.1 x hx).2.2
    have h2 := (h'.1 y hy).2.1
    omega

/-- **Two lists side by side.** -/
theorem Fill.union (h : Fill V a b L) (h' : Fill V' a b L')
    (hc : ∀ x ∈ L, ∀ y ∈ L', Compat x.1 y.1) : Fill (V ∪ V') a b (L ++ L') := by
  refine ⟨fun x hx => ?_, fun w hw t h1 h2 => ?_,
    List.pairwise_append.2 ⟨h.2.2, h'.2.2, fun x hx y hy _ => hc x hx y hy⟩⟩
  · rcases List.mem_append.1 hx with hx | hx
    · exact ⟨(h.1 x hx).1.trans subset_union_left, (h.1 x hx).2⟩
    · exact ⟨(h'.1 x hx).1.trans subset_union_right, (h'.1 x hx).2⟩
  · rcases mem_union.1 hw with hw | hw
    · obtain ⟨x, hx, h3⟩ := h.2.1 w hw t h1 h2
      exact ⟨x, List.mem_append_left _ hx, h3⟩
    · obtain ⟨x, hx, h3⟩ := h'.2.1 w hw t h1 h2
      exact ⟨x, List.mem_append_right _ hx, h3⟩

/-- Two lists side by side, the second one of locations without classical memory. -/
theorem Fill.union_quiet (h : Fill V a b L) (h' : Fill V' a b L') (hd : Disjoint V V')
    (hq : ∀ y ∈ L', Quiet y.1) : Fill (V ∪ V') a b (L ++ L') :=
  h.union h' fun x hx y hy =>
    ((hq y hy).compat (hd.symm.mono (h'.1 y hy).1 (h.1 x hx).1)).symm

theorem Fill.congr (h : Fill V a b L) (hV : V = V') : Fill V' a b L := hV ▸ h

omit [Fintype W] [DecidableEq W] in
theorem quiet_of_mem_pads {c : W → Option (Fin (n + 2))} {t k : ℕ} {x : Entry W n}
    (hx : x ∈ pads V c t k) : ∃ w, x.1 = QK.idle w ∧ x.2.2 = c w := by
  obtain ⟨i, -, hx⟩ := List.mem_flatMap.1 hx
  obtain ⟨w, -, rfl⟩ := List.mem_map.1 hx
  exact ⟨w, rfl, rfl⟩

/-- One location on every wire of a set at the same step. -/
theorem fill_map (V : Finset W) (k : W → QK W) (hk : ∀ w, (k w).supp = {w})
    (hq : ∀ w, Quiet (k w)) (c : W → Option (Fin (n + 2))) (t : ℕ) :
    Fill V t (t + 1) (V.toList.map fun w => ((k w, t, c w) : Entry W n)) := by
  refine ⟨fun x hx => ?_, fun w hw t' h1 h2 => ?_, ?_⟩
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hx
    refine ⟨?_, le_rfl, Nat.lt_succ_self t⟩
    rw [hk]
    exact singleton_subset_iff.2 (mem_toList.1 hw)
  · refine ⟨_, List.mem_map_of_mem (mem_toList.2 hw), ?_, ?_⟩
    · rw [hk]
      exact mem_singleton_self w
    · change t = t'
      omega
  · rw [List.pairwise_map]
    refine V.nodup_toList.imp fun hne _ => (hq _).compat ?_
    rw [hk, hk]
    exact disjoint_singleton.2 hne

/-- **Wait locations fill their wires.** -/
theorem fill_pads (V : Finset W) (c : W → Option (Fin (n + 2))) (t k : ℕ) :
    Fill V t (t + k) (pads V c t k) := by
  have h1 := fun t => fill_map V QK.idle (fun _ => rfl) quiet_idle c t
  induction k with
  | zero => exact Fill.nil V t
  | succ k ih =>
    rw [pads, List.range_succ, List.flatMap_append, List.flatMap_singleton]
    exact ih.append (h1 (t + k)) (by omega) (by omega)

/-- **A SWAP gate fills its two wires for three steps.** -/
theorem fill_swapEnt (g : W × W) (t : ℕ) (y : Option (Fin (n + 2))) :
    Fill {g.1, g.2} t (t + 3) (swapEnt g t y) := by
  have h2 : Fill ({g.1, g.2} : Finset W) (t + 1) (t + 1 + 1)
      [((QK.cx g.2 g.1, t + 1, y) : Entry W n)] :=
    (Fill.single (QK.cx g.2 g.1) (t + 1) y).congr (Finset.pair_comm _ _)
  exact ((Fill.single (QK.cx g.1 g.2) t y).append (h2.append
    (Fill.single (QK.cx g.1 g.2) (t + 2) y) (by omega) (by omega)) (by omega) (by omega))

namespace QSpec

variable {C : QSpec D n Out} {σ : Fin (n + 2) → ℕ} {e₀ : W ≃ D ⊕ A} {P : Plan W n} {len : ℕ}

/-- **An entry of a list of SWAPs or of wait locations**: a wait location, or a `CNOT` of one of the
SWAPs `r`; its faults are charged for contents that differ from those of `e₀` on `V` only. -/
def IsMove (C : QSpec D n Out) (e₀ : W ≃ D ⊕ A) (V : Finset W) (l : List (Fin (n + 2)))
    (r : List (W × W)) (x : Entry W n) : Prop :=
  ∃ e : W ≃ D ⊕ A, (∀ w ∉ V, e w = e₀ w) ∧
    ((∃ w, x.1 = QK.idle w ∧ x.2.2 = charge C l e w) ∨
      ∃ g ∈ r, (x.1 = QK.cx g.1 g.2 ∨ x.1 = QK.cx g.2 g.1) ∧
        x.2.2 = (charge C l e g.1).or (charge C l e g.2))

theorem IsMove.quiet {l : List (Fin (n + 2))} {r : List (W × W)} {x : Entry W n}
    (h : C.IsMove e₀ V l r x) : Quiet x.1 := by
  obtain ⟨e, -, ⟨w, h, -⟩ | ⟨g, -, h | h, -⟩⟩ := h <;> rw [h]
  · exact quiet_idle w
  · exact quiet_cx _ _
  · exact quiet_cx _ _

omit [Fintype W] [DecidableEq W] in
theorem IsMove.mono {l : List (Fin (n + 2))} {r r' : List (W × W)} {x : Entry W n}
    (h : C.IsMove e₀ V l r x) (hr : ∀ g ∈ r, g ∈ r') : C.IsMove e₀ V l r' x := by
  obtain ⟨e, he, h | ⟨g, hg, h⟩⟩ := h
  · exact ⟨e, he, Or.inl h⟩
  · exact ⟨e, he, Or.inr ⟨g, hr g hg, h⟩⟩

omit [Fintype W] [Fintype D] [DecidableEq D] in
/-- SWAPs on wires of `V` change the contents on `V` only. -/
theorem moved_of_notMem : ∀ {r : List (W × W)} {e : W ≃ D ⊕ A}, (∀ g ∈ r, g.1 ∈ V ∧ g.2 ∈ V) →
    ∀ w ∉ V, moved r e w = e w
  | [], _, _, _, _ => rfl
  | g :: r, e, h, w, hw => by
    obtain ⟨h1, h2⟩ := h g List.mem_cons_self
    refine (moved_of_notMem (r := r) (fun g' hg' => h g' (List.mem_cons_of_mem _ hg')) w
      hw).trans ?_
    change e (Equiv.swap g.1 g.2 w) = e w
    rw [Equiv.swap_apply_of_ne_of_ne (by rintro rfl; exact hw h1) (by rintro rfl; exact hw h2)]

omit [Fintype W] [DecidableEq W] in
theorem isMove_of_mem_pads {V' : Finset W} {l : List (Fin (n + 2))} {r : List (W × W)}
    {e : W ≃ D ⊕ A} (he : ∀ w ∉ V, e w = e₀ w) {t k : ℕ} {x : Entry W n}
    (hx : x ∈ pads V' (charge C l e) t k) : C.IsMove e₀ V l r x := by
  obtain ⟨w, h⟩ := quiet_of_mem_pads hx
  exact ⟨e, he, Or.inl ⟨w, h⟩⟩

omit [Fintype W] in
theorem isMove_of_mem_moves {l : List (Fin (n + 2))} : ∀ {r : List (W × W)} {e : W ≃ D ⊕ A}
    {t : ℕ}, (∀ w ∉ V, e w = e₀ w) → (∀ g ∈ r, g.1 ∈ V ∧ g.2 ∈ V) → ∀ {x : Entry W n},
      x ∈ C.moves V l e r t → C.IsMove e₀ V l r x
  | [], _, _, _, _, _, hx => by cases hx
  | g :: r, e, t, he, hr, x, hx => by
    have hg := hr g List.mem_cons_self
    have he' : ∀ w ∉ V, ((Equiv.swap g.1 g.2).trans e) w = e₀ w := fun w hw =>
      (moved_of_notMem (r := [g]) (e := e) (by simpa using hg) w hw).trans (he w hw)
    rw [moves, List.mem_append, List.mem_append] at hx
    rcases hx with hx | hx | hx
    · refine ⟨e, he, Or.inr ⟨g, List.mem_cons_self, ?_⟩⟩
      simp only [swapEnt, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨Or.inl rfl, rfl⟩
      · exact ⟨Or.inr rfl, rfl⟩
      · exact ⟨Or.inl rfl, rfl⟩
    · exact isMove_of_mem_pads he' hx
    · exact (isMove_of_mem_moves he' (fun g' hg' => hr g' (List.mem_cons_of_mem _ hg')) hx).mono
        fun g' hg' => List.mem_cons_of_mem _ hg'

/-- **The SWAPs of a list, one after the other, fill their wires.** -/
theorem fill_moves {l : List (Fin (n + 2))} : ∀ {r : List (W × W)} {e : W ≃ D ⊕ A}
    {t : ℕ}, (∀ g ∈ r, g.1 ∈ V ∧ g.2 ∈ V) →
      Fill V t (t + 3 * r.length) (C.moves V l e r t)
  | [], _, t, _ => Fill.nil V t
  | g :: r, e, t, hr => by
    have hg := hr g List.mem_cons_self
    have h1 : Fill V t (t + 3) (swapEnt g t ((charge C l e g.1).or (charge C l e g.2)) ++
        pads (V \ {g.1, g.2}) (charge C l ((Equiv.swap g.1 g.2).trans e)) t 3) := by
      refine ((fill_swapEnt g t _).union_quiet (fill_pads _ _ t 3) disjoint_sdiff
        fun y hy => ?_).congr (union_sdiff_of_subset ?_)
      · obtain ⟨w, h, -⟩ := quiet_of_mem_pads hy
        rw [h]
        exact quiet_idle w
      · exact insert_subset_iff.2 ⟨hg.1, singleton_subset_iff.2 hg.2⟩
    have h2 := fill_moves (l := l) (r := r) (e := (Equiv.swap g.1 g.2).trans e) (t := t + 3)
      fun g' hg' => hr g' (List.mem_cons_of_mem _ hg')
    have h3 := h1.append h2 (by omega) (by omega)
    rw [List.append_assoc] at h3
    have h4 : t + 3 + 3 * r.length = t + 3 * (g :: r).length := by
      rw [List.length_cons]
      ring
    rwa [h4] at h3

/-! ### One location -/

/-- The location `j` on the wires that hold its qubits after the SWAPs. -/
def gateAt (C : QSpec D n Out) (e₀ : W ≃ D ⊕ A) (P : Plan W n) (j : Fin (n + 2)) : QK W :=
  (C.kind j).at (fun d => (moved (P j).2.1 e₀).symm (Sum.inl d)) fun d => e₀.symm (Sum.inl d)

/-- **A plan within its wires**: the SWAPs for a location and the location itself are on the wires
of the plan, and take less than `len` steps, a SWAP taking three. -/
def IsPlan (C : QSpec D n Out) (e₀ : W ≃ D ⊕ A) (P : Plan W n) (len : ℕ) : Prop :=
  ∀ j, (∀ g ∈ (P j).2.1 ++ (P j).2.2, g.1 ∈ (P j).1 ∧ g.2 ∈ (P j).1) ∧
    (C.gateAt e₀ P j).supp ⊆ (P j).1 ∧ 3 * (P j).2.1.length + 1 + 3 * (P j).2.2.length ≤ len

/-- **The entries for one location fill its wires during the window.** -/
theorem fill_seg (hP : C.IsPlan e₀ P len) (j : Fin (n + 2)) (t : ℕ) (l : List (Fin (n + 2))) :
    Fill (P j).1 t (t + len) (C.seg e₀ P len j t l) := by
  obtain ⟨h1, h2, h3⟩ := hP j
  have h4 := (Fill.single (C.gateAt e₀ P j) (t + 3 * (P j).2.1.length) (some j)).union_quiet
    (fill_pads ((P j).1 \ (C.gateAt e₀ P j).supp) (charge C (j :: l) (moved (P j).2.1 e₀))
      (t + 3 * (P j).2.1.length) 1) disjoint_sdiff fun y hy => by
        obtain ⟨w, h, -⟩ := quiet_of_mem_pads hy
        rw [h]
        exact quiet_idle w
  have h5 := (((fill_moves (C := C) (l := l) (e := e₀) (t := t)
    fun g hg => h1 g (List.mem_append_left _ hg)).append
      (h4.congr (union_sdiff_of_subset h2)) (by omega) (by omega)).append
      (fill_moves (C := C) (l := j :: l) (e := moved (P j).2.1 e₀)
        fun g hg => h1 g (List.mem_append_right _ hg)) (by omega) (by omega)).append
      (fill_pads (P j).1 (charge C (j :: l) e₀) _
        (len - (3 * (P j).2.1.length + 1 + 3 * (P j).2.2.length))) (by omega) (by omega)
  rw [gateAt, QK.supp_at] at h5
  have h6 : t + 3 * (P j).2.1.length + 1 + 3 * (P j).2.2.length +
      (len - (3 * (P j).2.1.length + 1 + 3 * (P j).2.2.length)) = t + len := by omega
  rw [h6] at h5
  exact h5

omit [Fintype W] in
/-- **The entries for one location** are SWAPs and wait locations, and the location itself. -/
theorem mem_seg (hP : ∀ j, ∀ g ∈ (P j).2.1 ++ (P j).2.2, g.1 ∈ (P j).1 ∧ g.2 ∈ (P j).1)
    {j : Fin (n + 2)} {t : ℕ} {l : List (Fin (n + 2))}
    {x : Entry W n} (hx : x ∈ C.seg e₀ P len j t l) :
    C.IsMove e₀ (P j).1 l ((P j).2.1 ++ (P j).2.2) x ∨
      C.IsMove e₀ (P j).1 (j :: l) ((P j).2.1 ++ (P j).2.2) x ∨
        x = (C.gateAt e₀ P j, t + 3 * (P j).2.1.length, some j) := by
  have h1 := hP j
  have h1' : ∀ g ∈ (P j).2.1, g.1 ∈ (P j).1 ∧ g.2 ∈ (P j).1 := fun g hg =>
    h1 g (List.mem_append_left _ hg)
  have he := moved_of_notMem (e := e₀) h1'
  rw [seg, List.mem_append, List.mem_append, List.mem_append, List.mem_cons] at hx
  rcases hx with ((hx | rfl | hx) | hx) | hx
  · exact Or.inl ((isMove_of_mem_moves (fun _ _ => rfl) h1' hx).mono
      fun g hg => List.mem_append_left _ hg)
  · exact Or.inr (Or.inr rfl)
  · exact Or.inr (Or.inl (isMove_of_mem_pads he hx))
  · exact Or.inr (Or.inl ((isMove_of_mem_moves he (fun g hg => h1 g (List.mem_append_right _ hg))
      hx).mono fun g hg => List.mem_append_right _ hg))
  · exact Or.inr (Or.inl (isMove_of_mem_pads (fun _ _ => rfl) hx))

/-! ### One step -/

/-- **A plan for parallel locations**: the locations of one step use disjoint sets of wires. -/
def IsPar (σ : Fin (n + 2) → ℕ) (P : Plan W n) : Prop :=
  ∀ i j, i ≠ j → σ i = σ j → Disjoint (P i).1 (P j).1

omit [Fintype W] in
theorem mem_segs {t : ℕ} {x : Entry W n} : ∀ {js l : List (Fin (n + 2))},
    x ∈ C.segs e₀ P len t l js → ∃ js₁ j js₂, js = js₁ ++ j :: js₂ ∧
      x ∈ C.seg e₀ P len j t (js₁.reverse ++ l)
  | [], _, hx => by cases hx
  | j :: js, l, hx => by
    rcases List.mem_append.1 hx with hx | hx
    · exact ⟨[], j, js, rfl, hx⟩
    · obtain ⟨js₁, j', js₂, rfl, hx⟩ := mem_segs hx
      refine ⟨j :: js₁, j', js₂, rfl, ?_⟩
      rwa [List.reverse_cons, List.append_assoc]

/-- **Two locations of one step, on the wires that hold their qubits, may run at the same time.** -/
theorem compat_gateAt (hS : C.IsSched σ) (hsafe : C.IsSafePlan e₀ P) (hP : C.IsPlan e₀ P len)
    (hpar : IsPar σ P) {i j : Fin (n + 2)} (hij : i < j) (hσ : σ i = σ j) :
    Compat (C.gateAt e₀ P i) (C.gateAt e₀ P j) := by
  have key : ∀ {i j : Fin (n + 2)}, (C.kind i).ReadsOn {x | x ∉ (C.kind j).wr} →
      (C.gateAt e₀ P i).ReadsOn {x | x ∉ (C.gateAt e₀ P j).wr} := by
    intro i j h
    refine h.at fun d hd hd' => hd ?_
    rw [gateAt, QK.wr_at] at hd'
    obtain ⟨d', hd', he⟩ := mem_image.1 hd'
    have h1 : (P j).2.1 = [] := (hsafe j).2.2.2.2 fun a b hab => by
      rw [hab] at hd'
      cases hd'
    rw [h1] at he
    have h2 : d' = d := Sum.inl_injective (e₀.symm.injective he)
    exact h2 ▸ hd'
  obtain ⟨-, h1, h2⟩ := hS i j hij hσ.ge
  exact ⟨(hpar i j hij.ne hσ).mono (hP i).2.1 (hP j).2.1, key h1, key h2⟩

/-- **The entries of the locations of one step fill the wires these use.** -/
theorem fill_segs (hS : C.IsSched σ) (hsafe : C.IsSafePlan e₀ P) (hP : C.IsPlan e₀ P len)
    (hpar : IsPar σ P) (s t : ℕ) : ∀ (js l : List (Fin (n + 2))), js.Pairwise (· < ·) →
      (∀ j ∈ js, σ j = s) → Fill (univ.filter fun w => ∃ j ∈ js, w ∈ (P j).1) t (t + len)
        (C.segs e₀ P len t l js)
  | [], l, _, _ => ⟨by simp [segs], by simp, List.Pairwise.nil⟩
  | j :: js, l, hjs, hs => by
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 hjs
    have ih := fill_segs hS hsafe hP hpar s t js (j :: l) h2 fun i hi =>
      hs i (List.mem_cons_of_mem _ hi)
    refine ((fill_seg hP j t l).union ih fun x hx y hy => ?_).congr ?_
    · obtain ⟨js₁, j', js₂, hjs', hy⟩ := mem_segs hy
      have hj' : j' ∈ js := by simp [hjs']
      have hσ : σ j = σ j' := (hs j List.mem_cons_self).trans
        (hs j' (List.mem_cons_of_mem _ hj')).symm
      have hd : Disjoint x.1.supp y.1.supp := (hpar j j' (h1 j' hj').ne hσ).mono
        ((fill_seg hP j t l).1 x hx).1 ((fill_seg hP j' t _).1 y hy).1
      rcases mem_seg (fun j => (hP j).1) hx with hx | hx | rfl
      · exact hx.quiet.compat hd
      · exact hx.quiet.compat hd
      rcases mem_seg (fun j => (hP j).1) hy with hy | hy | rfl
      · exact (hy.quiet.compat hd.symm).symm
      · exact (hy.quiet.compat hd.symm).symm
      · exact compat_gateAt hS hsafe hP hpar (h1 j' hj') hσ
    · ext w
      simp

/-- **A window fills all wires.** -/
theorem fill_window (hS : C.IsSched σ) (hsafe : C.IsSafePlan e₀ P) (hP : C.IsPlan e₀ P len)
    (hpar : IsPar σ P) (s : ℕ) :
    Fill univ (1 + len * s) (1 + len * (s + 1)) (C.window σ e₀ P len s) := by
  have h1 := (fill_segs hS hsafe hP hpar s (1 + len * s) _ (doneAt σ s)
    ((List.pairwise_lt_finRange (n + 2)).filter fun j => σ j = s) fun j hj => by
      simpa using (List.mem_filter.1 hj).2).congr (V' := used σ P s) (by
        ext w
        simp [used])
  have h2 := (h1.union_quiet (fill_pads (univ \ used σ P s) (charge C (doneAt σ (s + 1)) e₀)
    (1 + len * s) len) disjoint_sdiff fun y hy => by
      obtain ⟨w, h, -⟩ := quiet_of_mem_pads hy
      rw [h]
      exact quiet_idle w).congr (union_sdiff_of_subset (subset_univ _))
  rwa [Nat.mul_succ, ← Nat.add_assoc]

/-- **The circuit with safe SWAPs fills all wires at all times** (Definition 10.1, item 3). -/
theorem fill_safeL (hS : C.IsSched σ) (hsafe : C.IsSafePlan e₀ P) (hP : C.IsPlan e₀ P len)
    (hpar : IsPar σ P) (T : ℕ) : Fill univ 0 (1 + len * T) (C.safeL σ e₀ P len T) := by
  refine (fill_map univ QK.prep (fun _ => rfl) quiet_prep (fun _ => none) 0).append ?_
    (Nat.zero_le _) (by omega)
  induction T with
  | zero => exact Fill.nil _ _
  | succ T ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    exact ih.append (fill_window hS hsafe hP hpar T) (by omega)
      (by rw [Nat.mul_succ]; omega)

/-! ### The entries of the circuit -/

/-- **A list of the locations before the step `s`**, and perhaps some of the step `s`, the last ones
first. -/
def IsPast (σ : Fin (n + 2) → ℕ) (s : ℕ) (l : List (Fin (n + 2))) : Prop :=
  (∀ i, σ i < s → i ∈ l) ∧ (∀ i ∈ l, σ i ≤ s) ∧ l.Pairwise fun i i' => σ i' ≤ σ i

theorem isPast_doneAt (hσ : Monotone σ) (s : ℕ) : IsPast σ s (doneAt σ s) := by
  refine ⟨fun i hi => by simpa [doneAt] using hi, fun i hi => ?_, ?_⟩
  · have : σ i < s := by simpa [doneAt] using hi
    exact this.le
  · rw [doneAt, List.pairwise_reverse]
    exact ((List.pairwise_lt_finRange (n + 2)).filter _).imp fun hij => hσ hij.le

theorem isPast_doneAt_succ (hσ : Monotone σ) (s : ℕ) : IsPast σ s (doneAt σ (s + 1)) := by
  obtain ⟨h1, -, h3⟩ := isPast_doneAt hσ (s + 1)
  refine ⟨fun i hi => h1 i (by omega), fun i hi => ?_, h3⟩
  have : σ i < s + 1 := by simpa [doneAt] using hi
  omega

theorem IsPast.append {s : ℕ} {l js : List (Fin (n + 2))} (h : IsPast σ s l)
    (hjs : ∀ j ∈ js, σ j = s) : IsPast σ s (js ++ l) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun i hi => List.mem_append_right _ (h1 i hi), fun i hi => ?_,
    List.pairwise_append.2 ⟨?_, h3, fun i hi i' hi' => ?_⟩⟩
  · rcases List.mem_append.1 hi with hi | hi
    · exact (hjs i hi).le
    · exact h2 i hi
  · exact List.pairwise_of_forall_mem_list fun i hi i' hi' => (hjs i' hi').trans_le (hjs i hi).ge
  · exact (h2 i' hi').trans (hjs i hi).ge

omit [Fintype W] in
/-- **The entries of a window**: SWAPs of the plan and wait locations, charged for the locations
before the step, or a location of the step on the wires that hold its qubits. -/
theorem mem_window [Fintype W] (hσ : Monotone σ)
    (hP : ∀ j, ∀ g ∈ (P j).2.1 ++ (P j).2.2, g.1 ∈ (P j).1 ∧ g.2 ∈ (P j).1) {s : ℕ} {x : Entry W n}
    (hx : x ∈ C.window σ e₀ P len s) :
    (∃ (V : Finset W) (l : List (Fin (n + 2))) (r : List (W × W)), IsPast σ s l ∧
      (V = ∅ ∨ ∃ j, V = (P j).1) ∧ (∀ g ∈ r, ∃ j, g ∈ (P j).2.1 ++ (P j).2.2) ∧
        C.IsMove e₀ V l r x) ∨
      ∃ j, σ j = s ∧ x = (C.gateAt e₀ P j, 1 + len * s + 3 * (P j).2.1.length, some j) := by
  rcases List.mem_append.1 hx with hx | hx
  · obtain ⟨js₁, j, js₂, hjs, hx⟩ := mem_segs hx
    have h1 : ∀ i ∈ js₁ ++ j :: js₂, σ i = s := fun i hi => by
      rw [← hjs] at hi
      simpa using (List.mem_filter.1 hi).2
    have hj : σ j = s := h1 j (by simp)
    have h2 : IsPast σ s (js₁.reverse ++ doneAt σ s) := (isPast_doneAt hσ s).append fun i hi =>
      h1 i (List.mem_append_left _ (List.mem_reverse.1 hi))
    rcases mem_seg hP hx with hx | hx | rfl
    · exact Or.inl ⟨_, _, _, h2, Or.inr ⟨j, rfl⟩, fun g hg => ⟨j, hg⟩, hx⟩
    · exact Or.inl ⟨_, _, _, h2.append (js := [j]) (by simpa using hj), Or.inr ⟨j, rfl⟩,
        fun g hg => ⟨j, hg⟩, hx⟩
    · exact Or.inr ⟨j, hj, rfl⟩
  · exact Or.inl ⟨∅, _, [], isPast_doneAt_succ hσ s, Or.inl rfl, by simp,
      isMove_of_mem_pads (fun _ _ => rfl) hx⟩

/-! ### The circuit of the entries -/

variable {n' : ℕ} {L : List (Entry W n)}

/-- **The time steps of the circuit of a list of entries.** -/
def timeOf (L : List (Entry W n)) (hL : L.length = n' + 2) (i : Fin (n' + 2)) : ℕ :=
  (L.get (i.cast hL.symm)).2.1

/-- **The circuit of entries that fill a time interval is a valid schedule.** -/
theorem isSched_ofEntries (hL : L.length = n' + 2) (hv : ∀ x ∈ L, x.1.Valid)
    (read : (W → F2) → (W → F2) → Out) {V : Finset W} (h : Fill V a b L) :
    (ofEntries L hL hv read).IsSched (timeOf L hL) := fun i j hij hji =>
  List.pairwise_iff_get.1 h.2.2 (i.cast hL.symm) (j.cast hL.symm) hij hji

/-- Every wire is acted on at every step. -/
theorem exists_loc_ofEntries (hL : L.length = n' + 2) (hv : ∀ x ∈ L, x.1.Valid)
    (read : (W → F2) → (W → F2) → Out) (h : Fill univ 0 b L) (w : W) {t : ℕ} (ht : t < b) :
    ∃ i, w ∈ (ofEntries L hL hv read).blk i ∧ timeOf L hL i = t := by
  obtain ⟨x, hx, h1, h2⟩ := h.2.1 w (mem_univ w) t (Nat.zero_le t) ht
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
  exact ⟨⟨i, hL ▸ hi⟩, h1, h2⟩

/-- **The circuit of entries that fill all wires has no idle steps** (Definition 10.1, item 3). -/
theorem isFull_ofEntries (hL : L.length = n' + 2) (hv : ∀ x ∈ L, x.1.Valid)
    (read : (W → F2) → (W → F2) → Out) (h : Fill univ 0 b L) :
    (ofEntries L hL hv read).IsFull (timeOf L hL) := by
  have hS := isSched_ofEntries hL hv read h
  have hb : ∀ i, timeOf L hL i < b := fun i => (h.1 _ (L.get_mem _)).2.2
  intro j q hq _ i hi
  obtain ⟨hij, hqi, hmax⟩ := (prev_eq_some_iff _).1 hi
  have h1 : timeOf L hL i < timeOf L hL j := by
    by_contra hle
    exact Finset.disjoint_left.1 (hS i j hij (not_lt.1 hle)).1 hqi hq
  by_contra hne
  obtain ⟨k, hk, htk⟩ := exists_loc_ofEntries hL hv read h q
    (t := timeOf L hL i + 1) (by have := hb j; omega)
  have hki : i < k := by
    rcases lt_trichotomy i k with h2 | rfl | h2
    · exact h2
    · omega
    · exact absurd hqi (Finset.disjoint_left.1 (hS k i h2 (by omega)).1 hk)
  have hkj : k < j := by
    rcases lt_trichotomy k j with h2 | rfl | h2
    · exact h2
    · omega
    · exact absurd hk (Finset.disjoint_left.1 (hS j k h2 (by omega)).1 hq)
  exact absurd (hmax k hkj hk) (not_le.2 hki)

/-- **The circuit resets every wire first**, if it does so at the step `0`. -/
theorem resetFirst_ofEntries (hL : L.length = n' + 2) (hv : ∀ x ∈ L, x.1.Valid)
    (read : (W → F2) → (W → F2) → Out) {V : Finset W} (h : Fill V 0 b L)
    (h0 : ∀ w, ((QK.prep w, 0, none) : Entry W n) ∈ L) : (ofEntries L hL hv read).ResetFirst := by
  intro w
  obtain ⟨i, hi, hiw⟩ := List.mem_iff_getElem.1 (h0 w)
  have h1 : (ofEntries L hL hv read).kind ⟨i, hL ▸ hi⟩ = .prep w := congrArg Prod.fst hiw
  refine ⟨⟨i, hL ▸ hi⟩, Or.inl h1, fun k hk hw => ?_⟩
  have h2 := (isSched_ofEntries hL hv read h k _ hk
    ((congrArg (fun x : Entry W n => x.2.1) hiw).trans_le (Nat.zero_le _))).1
  refine Finset.disjoint_left.1 h2 hw ?_
  rw [blk, h1]
  exact mem_singleton_self w

omit [Fintype W] in
theorem _root_.HilbertMB.MemTower.QK.supp_nonempty (k : QK W) : k.supp.Nonempty := by
  cases k <;> simp [QK.supp, QK.op, QOp.supp]

/-- **Counting locations by their time and one of their wires**: at most one location acts on a wire
at a step. -/
theorem card_le_of_fill (hL : L.length = n' + 2) {V : Finset W} (h : Fill V a b L)
    {I : Finset (Fin (n' + 2))} {T : Finset (ℕ × W)}
    (hI : ∀ i ∈ I, ∃ w ∈ (L.get (i.cast hL.symm)).1.supp, (timeOf L hL i, w) ∈ T) : #I ≤ #T := by
  classical
  have hI' : ∀ i, ∃ w ∈ (L.get (i.cast hL.symm)).1.supp, i ∈ I → (timeOf L hL i, w) ∈ T := by
    intro i
    by_cases hi : i ∈ I
    · obtain ⟨w, hw, h1⟩ := hI i hi
      exact ⟨w, hw, fun _ => h1⟩
    · obtain ⟨w, hw⟩ := QK.supp_nonempty (L.get (i.cast hL.symm)).1
      exact ⟨w, hw, fun h' => absurd h' hi⟩
  choose f hf hT using hI'
  refine Finset.card_le_card_of_injOn (fun i => (timeOf L hL i, f i)) hT fun i hi j hj hij => ?_
  obtain ⟨h1, h2⟩ := Prod.mk.inj hij
  by_contra hne
  have key : ∀ {i j : Fin (n' + 2)}, timeOf L hL i = timeOf L hL j → f i = f j → ¬ i < j :=
    fun {i j} h1 h2 hlt => Finset.disjoint_left.1 (List.pairwise_iff_get.1 h.2.2
      (i.cast hL.symm) (j.cast hL.symm) hlt h1.ge).1 (hf i) (h2 ▸ hf j)
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact key h1 h2 hlt
  · exact key h1.symm h2.symm hlt

/-- **The size of the circuit**: at most one location for every wire and step. -/
theorem length_le_of_fill (hL : L.length = n' + 2) (h : Fill univ 0 b L) :
    n' + 2 ≤ b * Fintype.card W := by
  have h1 := card_le_of_fill hL h (I := univ) (T := range b ×ˢ univ) fun i _ => by
    obtain ⟨w, hw⟩ := QK.supp_nonempty (L.get (i.cast hL.symm)).1
    exact ⟨w, hw, mem_product.2 ⟨mem_range.2 (h.1 _ (L.get_mem _)).2.2, mem_univ w⟩⟩
  rwa [card_product, card_range, card_univ, card_univ, Fintype.card_fin] at h1

end QSpec

end MemTower

end HilbertMB
