/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SafeSwap.Plan
import FTQCLean.FT.RoutedCP.SharpTower

/-!
# A circuit on two lines with nearest-neighbour gates, by safe SWAPs

Gottesman, Section 15.2.2: every circuit in time steps whose gates of one step act on disjoint
groups of columns becomes a circuit on two lines of qubits with gates between neighbours, by the
safe SWAPs of Section 15.2.1. A fault in the new circuit is charged to one location of the circuit:
the last one on the qubit that it damages. A SWAP damages one qubit, so the faults charged to a
location are faults of this location, and the level reduction needs no new gadgets.

## Main definitions

* `HilbertMB.MemTower.QSpec.safeSwap`: the circuit with safe SWAPs, a circuit with sites.
* `HilbertMB.MemTower.QSpec.IsRoutable`: the locations of one step use disjoint groups of less than
  `H` neighbouring columns.
* `HilbertMB.MemTower.QSpec.IsDense`: a qubit waits for at most `G` steps.
* `HilbertMB.MemTower.safeM`, `HilbertMB.MemTower.safeStep`: the number of locations charged to one
  location, and the rates of the charged faults.

## Main statements

* `HilbertMB.MemTower.QSpec.isSched_safeSwap`, `HilbertMB.MemTower.QSpec.isFull_safeSwap`,
  `HilbertMB.MemTower.QSpec.resetFirst_safeSwap`, `HilbertMB.MemTower.QSpec.placed_safeSwap`: the
  circuit with safe SWAPs is a valid schedule without idle qubits that resets every qubit first, and
  it is placed on two lines with nearest-neighbour gates.
* `HilbertMB.MemTower.QSpec.size_safeSwap_le`: its size.
* `HilbertMB.MemTower.QSpec.SharpClose.safeSwap`: **the bounds for a circuit at the rates of the
  charged faults hold for the circuit with safe SWAPs**.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Sections 15.2.1, 15.2.2.
-/

open Finset Matrix

namespace HilbertMB

open HilbertStrip MemEC BlockCode SafeSwap Geometry

namespace MemTower

variable {D : Type} [Fintype D] [DecidableEq D] {n m : ℕ} {Out : Type}

/-- The number of steps of a window, for exchanges of `K` SWAPs and gates on qubits less than `H`
columns apart. -/
def safeLen (K H : ℕ) : ℕ := 6 * K * H + 1

/-- **The number of locations charged to one location**: those on the wires less than `2 H` columns
away during `G + 1` windows. -/
def safeM (K H G : ℕ) : ℕ := safeLen K H * (G + 1) * (4 * H * 2)

/-- **The rates of the charged faults**, for the rates `r false` of the ordinary locations and
`r true` of the injections of the circuit with safe SWAPs, `M` locations charged to a location. -/
def safeStep (M : ℕ) (r : Bool → ℝ) : Bool → ℝ
  | false => (1 + r false) ^ M - 1
  | true => (1 + r true) * (1 + r false) ^ M - 1

omit [Fintype D] [DecidableEq D] in
theorem QK.isInj_at {ι hm : D → Fin m × Bool} {a : QK D} : (a.at ι hm).IsInj ↔ a.IsInj := by
  cases a <;> rfl

namespace QSpec

section Classify

variable {C : QSpec D n Out} {r : SwapRule} {col : D ≃ Fin m} {Adj : ℕ × Bool → ℕ × Bool → Prop}
  {K len N : ℕ} {σ : Fin (n + 2) → ℕ}

theorem swaps_mem (hr : IsSwapRule Adj r K) (j : Fin (n + 2)) :
    ∀ g ∈ (C.planOf r col j).2.1 ++ (C.planOf r col j).2.2,
      g.1 ∈ (C.planOf r col j).1 ∧ g.2 ∈ (C.planOf r col j).1 := by
  intro g hg
  by_cases h : ∃ a b, C.kind j = .cx a b
  · obtain ⟨a, b, h⟩ := h
    rw [planOf_of_cx h] at hg ⊢
    obtain ⟨x, y, h1, h2, hx, hy⟩ := mem_walk _ _ _ (by omega) g hg
    obtain ⟨-, h3, h4⟩ := (hr.2.1 m x y h1).2 g h2
    refine ⟨mem_product.2 ⟨?_, mem_univ _⟩, mem_product.2 ⟨?_, mem_univ _⟩⟩
    · rcases h3 with h3 | h3 <;> rw [h3] <;> assumption
    · rcases h4 with h4 | h4 <;> rw [h4] <;> assumption
  · push Not at h
    rw [planOf_eq_nil h] at hg
    cases hg

/-- **The locations of the circuit with safe SWAPs**: resets at the step `0`; in the window of the
step `s`, wait locations and `CNOT`s of safe SWAPs, charged for the locations up to `s`; and the
locations of the circuit. -/
theorem mem_safeL (hr : IsSwapRule Adj r K) (hσ : Monotone σ) {x : Entry (Fin m × Bool) n}
    (hx : x ∈ C.safeL σ (home col) (C.planOf r col) len N) :
    (∃ w, x = (QK.prep w, 0, none)) ∨ ∃ s < N, x ∈ C.window σ (home col) (C.planOf r col) len s ∧
      ((∃ (V : Finset (Fin m × Bool)) (l : List (Fin (n + 2)))
        (r' : List ((Fin m × Bool) × (Fin m × Bool))), IsPast σ s l ∧
        (V = ∅ ∨ ∃ j, V = (C.planOf r col j).1) ∧
        (∀ g ∈ r', ∃ j, g ∈ (C.planOf r col j).2.1 ++ (C.planOf r col j).2.2) ∧
          C.IsMove (home col) V l r' x) ∨
        ∃ j, σ j = s ∧ x = (C.gateAt (home col) (C.planOf r col) j,
          1 + len * s + 3 * (C.planOf r col j).2.1.length, some j)) := by
  rcases List.mem_append.1 hx with hx | hx
  · obtain ⟨w, -, rfl⟩ := List.mem_map.1 hx
    exact Or.inl ⟨w, rfl⟩
  · obtain ⟨s, hs, hx⟩ := List.mem_flatMap.1 hx
    exact Or.inr ⟨s, List.mem_range.1 hs, hx, mem_window hσ (swaps_mem hr) hx⟩

/-- **Every `CNOT` of the circuit with safe SWAPs acts on two neighbours.** -/
theorem adj_of_mem_safeL (hr : IsSwapRule Adj r K) (hσ : Monotone σ) {x : Entry (Fin m × Bool) n}
    (hx : x ∈ C.safeL σ (home col) (C.planOf r col) len N) {u v : Fin m × Bool}
    (h : x.1 = .cx u v) : u ≠ v ∧ Adj (wireSite u) (wireSite v) := by
  rcases mem_safeL hr hσ hx with ⟨w, rfl⟩ | ⟨s, -, -, ⟨V, l, r', -, -, hr', e, -, h1⟩ | ⟨j, -, rfl⟩⟩
  · cases h
  · rcases h1 with ⟨w, h1, -⟩ | ⟨g, hg, h1, -⟩
    · rw [h1] at h
      cases h
    · obtain ⟨j, hj⟩ := hr' g hg
      have h2 := adj_of_mem_planOf hr hj
      have h3 := (isSafePlan_planOf hr C col j).2.2.2.1 g hj
      rcases h1 with h1 | h1
      · rw [h1, QK.cx.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨h3, h2⟩
      · rw [h1, QK.cx.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨h3.symm, hr.2.2.2.1 _ _ h2⟩
  · exact adj_gateAt hr h

theorem valid_of_mem_safeL (hr : IsSwapRule Adj r K) (hσ : Monotone σ) :
    ∀ x ∈ C.safeL σ (home col) (C.planOf r col) len N, x.1.Valid := fun _ hx _ _ h =>
  (adj_of_mem_safeL hr hσ hx h).1

theorem two_le_length_safeL [Nonempty D] (C : QSpec D n Out) (col : D ≃ Fin m)
    (P : Plan (Fin m × Bool) n) : 2 ≤ (C.safeL σ (home col) P len N).length := by
  have h1 : 0 < m := (col (Classical.arbitrary D)).pos
  have h2 : ((univ : Finset (Fin m × Bool)).toList.map
      fun w => ((QK.prep w, 0, none) : Entry (Fin m × Bool) n)).length = m * 2 := by
    rw [List.length_map, length_toList, card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool]
  rw [safeL, List.length_append, h2]
  omega

end Classify

variable [Nonempty D] {Adj : ℕ × Bool → ℕ × Bool → Prop} {r : SwapRule} {K : ℕ}
  {σ : Fin (n + 2) → ℕ}

/-- The locations of the circuit with safe SWAPs. -/
noncomputable def safeE (C : QSpec D n Out) (σ : Fin (n + 2) → ℕ) (r : SwapRule) (K : ℕ)
    (col : D ≃ Fin m) (H N : ℕ) : List (Entry (Fin m × Bool) n) :=
  C.safeL σ (home col) (C.planOf r col) (safeLen K H) N

theorem length_safeE (C : QSpec D n Out) (σ : Fin (n + 2) → ℕ) (r : SwapRule) (K : ℕ)
    (col : D ≃ Fin m) (H N : ℕ) :
    (C.safeE σ r K col H N).length = (C.safeE σ r K col H N).length - 2 + 2 :=
  (Nat.sub_add_cancel (two_le_length_safeL C col _)).symm

/-- **The circuit with safe SWAPs** (Section 15.2.2) of a circuit `C` that runs its locations at the
steps `σ < N`: the qubit `d` at the column `col d` of the bottom line of two lines, ancillas at the
top line; all wires are reset; every step becomes a window of `safeLen K H` steps, in which the
second qubit of a `CNOT` is brought next to the first one and back by safe SWAPs; every wire that is
idle waits. -/
noncomputable def safeSwap (C : QSpec D n Out) (hσ : Monotone σ) (hr : IsSwapRule Adj r K)
    (col : D ≃ Fin m) (H N : ℕ) : SiteSpec (ℕ × Bool) (Fin m × Bool) Out where
  n := (C.safeE σ r K col H N).length - 2
  spec := ofEntries (C.safeE σ r K col H N) (C.length_safeE σ r K col H N)
    (valid_of_mem_safeL hr hσ)
    fun y x => C.read (fun d => y (col d, false)) fun d => x (col d, false)
  time := timeOf (C.safeE σ r K col H N) (C.length_safeE σ r K col H N)
  site := wireSite

/-- **The locations of one step use disjoint groups of less than `H` neighbouring columns**, in a
valid schedule. -/
def IsRoutable (C : QSpec D n Out) (σ : Fin (n + 2) → ℕ) (col : D ≃ Fin m) (H : ℕ) : Prop :=
  C.IsSched σ ∧ (∀ j, ∀ a ∈ C.blk j, ∀ b ∈ C.blk j, colDist (col a) (col b) < H) ∧
    ∀ i j, i ≠ j → σ i = σ j →
      Disjoint (colSpan ((C.blk i).image col)) (colSpan ((C.blk j).image col))

/-- **A qubit waits for at most `G` steps** before the step `N`, after its first location. -/
def IsDense (C : QSpec D n Out) (σ : Fin (n + 2) → ℕ) (N G : ℕ) : Prop :=
  ∀ q j s, q ∈ C.blk j → σ j + G < s → s < N → ∃ i, q ∈ C.blk i ∧ σ j < σ i ∧ σ i < s

variable {C : QSpec D n Out} {hσ : Monotone σ} {hr : IsSwapRule Adj r K} {col : D ≃ Fin m}
  {H N G : ℕ}

omit [Nonempty D] in
theorem IsRoutable.isPlan (h : C.IsRoutable σ col H) (hr : IsSwapRule Adj r K) :
    C.IsPlan (home col) (C.planOf r col) (safeLen K H) :=
  isPlan_planOf hr h.2.1

omit [Nonempty D] in
theorem IsRoutable.isPar (h : C.IsRoutable σ col H) : IsPar σ (C.planOf r col) :=
  fun i j hij he => disjoint_product.2 (Or.inl (h.2.2 i j hij he))

omit [Nonempty D] in
/-- The locations fill all wires at all steps. -/
theorem IsRoutable.fill (h : C.IsRoutable σ col H) (hr : IsSwapRule Adj r K) (N : ℕ) :
    Fill univ 0 (1 + safeLen K H * N) (C.safeE σ r K col H N) :=
  fill_safeL h.1 (isSafePlan_planOf hr C col) (h.isPlan hr) h.isPar N

/-- **The circuit with safe SWAPs is a valid schedule** (Definition 10.1). -/
theorem isSched_safeSwap (h : C.IsRoutable σ col H) :
    (C.safeSwap hσ hr col H N).spec.IsSched (C.safeSwap hσ hr col H N).time :=
  isSched_ofEntries (C.length_safeE σ r K col H N) (valid_of_mem_safeL hr hσ) _ (h.fill hr N)

/-- **The circuit with safe SWAPs has no idle qubits** (Definition 10.1, item 3). -/
theorem isFull_safeSwap (h : C.IsRoutable σ col H) :
    (C.safeSwap hσ hr col H N).spec.IsFull (C.safeSwap hσ hr col H N).time :=
  isFull_ofEntries (C.length_safeE σ r K col H N) (valid_of_mem_safeL hr hσ) _ (h.fill hr N)

/-- **The circuit with safe SWAPs resets every qubit before using it.** -/
theorem resetFirst_safeSwap (h : C.IsRoutable σ col H) :
    (C.safeSwap hσ hr col H N).spec.ResetFirst :=
  resetFirst_ofEntries (C.length_safeE σ r K col H N) (valid_of_mem_safeL hr hσ) _
    (h.fill hr N) fun w => List.mem_append_left _ (List.mem_map_of_mem (mem_toList.2 (mem_univ w)))

/-- **The circuit with safe SWAPs is placed on two lines** (Section 15.2.2): every `CNOT` acts on
neighbours, and every site holds one qubit. -/
theorem placed_safeSwap : (C.safeSwap hσ hr col H N).Placed Adj :=
  ⟨fun j _ _ h => (adj_of_mem_safeL hr hσ (List.get_mem _ (j.cast _)) h).2,
    fun _ _ _ hne _ _ => wireSite_injective.ne hne⟩

/-- The locations of the circuit with safe SWAPs run before the step `1 + safeLen K H N`. -/
theorem time_safeSwap_lt (h : C.IsRoutable σ col H) (y) :
    (C.safeSwap hσ hr col H N).time y < 1 + safeLen K H * N :=
  ((h.fill hr N).1 _ (List.get_mem _ _)).2.2

/-- Every qubit of the circuit with safe SWAPs is acted on at every step. -/
theorem exists_safeSwap (h : C.IsRoutable σ col H) (w : Fin m × Bool) {t : ℕ}
    (ht : t < 1 + safeLen K H * N) : ∃ y, w ∈ (C.safeSwap hσ hr col H N).spec.blk y ∧
      (C.safeSwap hσ hr col H N).time y = t :=
  exists_loc_ofEntries (C.length_safeE σ r K col H N) (valid_of_mem_safeL hr hσ) _
    (h.fill hr N) w ht

/-- **The size of the circuit with safe SWAPs**: one location for every qubit and step. -/
theorem size_safeSwap_le (h : C.IsRoutable σ col H) :
    (C.safeSwap hσ hr col H N).n + 2 ≤ (1 + safeLen K H * N) * (m * 2) := by
  have h1 := length_le_of_fill (C.length_safeE σ r K col H N) (h.fill hr N)
  rwa [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at h1

/-! ### The faults charged to a location -/

omit [Nonempty D] in
/-- The last location on a qubit is at most `G` steps ago. -/
theorem lastOn_near (hD : C.IsDense σ N G) {s : ℕ} (hs : s < N) {l : List (Fin (n + 2))}
    (hl : IsPast σ s l) {d : D} {y : Fin (n + 2)} (h : C.lastOn l d = some y) :
    σ y ≤ s ∧ s ≤ σ y + G := by
  obtain ⟨hy, as, bs, rfl, has⟩ := List.find?_eq_some_iff_append.1 h
  obtain ⟨h1, h2, h3⟩ := hl
  refine ⟨h2 y (by simp), not_lt.1 fun hlt => ?_⟩
  obtain ⟨i, hi, hyi, his⟩ := hD d y s (by simpa using hy) hlt hs
  have h4 := (List.pairwise_cons.1 (List.pairwise_append.1 h3).2.1).1
  rcases List.mem_append.1 (h1 i his) with h5 | h5
  · simpa [hi] using has i h5
  · rcases List.mem_cons.1 h5 with rfl | h5
    · exact lt_irrefl _ hyi
    · exact not_le.2 hyi (h4 i h5)

omit [Nonempty D] in
/-- **The faults charged to a location are near it**: they happen during the window of the location
and the `G` following ones, on wires less than `H` columns away from one of its qubits. -/
theorem near_of_charge (h : C.IsRoutable σ col H) (hσ : Monotone σ) (hr : IsSwapRule Adj r K)
    (hD : C.IsDense σ N G) {x : Entry (Fin m × Bool) n} (hx : x ∈ C.safeE σ r K col H N)
    {y : Fin (n + 2)} (hy : x.2.2 = some y) :
    (1 + safeLen K H * σ y ≤ x.2.1 ∧ x.2.1 < 1 + safeLen K H * (σ y + (G + 1))) ∧
      ∃ w ∈ x.1.supp, ∃ d ∈ C.blk y, colDist w.1 (col d) < H := by
  have hcol := fun j => fun {a b : Fin m} => colDist_lt_of_mem_colSpan
    (S := (C.blk j).image col) (H := H) (x := a) (y := b) fun a ha b hb => by
      obtain ⟨a', ha', rfl⟩ := mem_image.1 ha
      obtain ⟨b', hb', rfl⟩ := mem_image.1 hb
      exact h.2.1 j a' ha' b' hb'
  rcases mem_safeL hr hσ hx with ⟨w, rfl⟩ | ⟨s, hs, hxs, hx⟩
  · cases hy
  have ht := ((fill_window h.1 (isSafePlan_planOf hr C col) (h.isPlan hr) h.isPar s).1 x hxs).2
  have key : σ y ≤ s ∧ s ≤ σ y + G → 1 + safeLen K H * σ y ≤ x.2.1 ∧
      x.2.1 < 1 + safeLen K H * (σ y + (G + 1)) := fun ⟨h1, h2⟩ =>
    ⟨(Nat.add_le_add_left (Nat.mul_le_mul_left _ h1) 1).trans ht.1,
      ht.2.trans_le (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) 1)⟩
  rcases hx with ⟨V, l, r', hl, hV, -, e, he, hx⟩ | ⟨j, hj, rfl⟩
  · -- the charged wire
    obtain ⟨w, hw, hc⟩ : ∃ w ∈ x.1.supp, charge C l e w = some y := by
      rcases hx with ⟨w, h1, h2⟩ | ⟨g, -, h1, h2⟩
      · exact ⟨w, by rw [h1]; exact mem_singleton_self w, h2 ▸ hy⟩
      · have hg : g.1 ∈ x.1.supp ∧ g.2 ∈ x.1.supp := by
          rcases h1 with h1 | h1 <;> rw [h1]
          · exact ⟨mem_insert_self _ _, mem_insert_of_mem (mem_singleton_self _)⟩
          · exact ⟨mem_insert_of_mem (mem_singleton_self _), mem_insert_self _ _⟩
        rw [hy] at h2
        rcases Option.or_eq_some_iff.1 h2.symm with h3 | ⟨-, h3⟩
        · exact ⟨g.1, hg.1, h3⟩
        · exact ⟨g.2, hg.2, h3⟩
    unfold charge at hc
    cases hew : e w with
    | inr a =>
      rw [hew] at hc
      cases hc
    | inl d =>
      rw [hew] at hc
      replace hc : C.lastOn l d = some y := hc
      have hd := mem_blk_of_lastOn hc
      refine ⟨key (lastOn_near hD hs hl hc), w, hw, d, hd, ?_⟩
      have h0 : (home col) (col d, false) = Sum.inl d :=
        ((Equiv.symm_apply_eq _).1 (home_symm_inl col d)).symm
      by_cases hwV : w ∈ V
      · obtain rfl | ⟨j, rfl⟩ := hV
        · cases hwV
        have hdV : (col d, false) ∈ (C.planOf r col j).1 := by
          by_contra hdV
          have h1 := e.injective ((he _ hdV).trans (h0.trans hew.symm))
          exact hdV (h1 ▸ hwV)
        exact hcol j (mem_product.1 hwV).1 (mem_product.1 hdV).1
      · have h1 : w = (col d, false) :=
          (home col).injective ((he w hwV).symm.trans (hew.trans h0.symm))
        rw [h1]
        exact h.2.1 y d hd d hd
  · obtain rfl : j = y := Option.some_inj.1 hy
    refine ⟨key ⟨hj.le, by omega⟩, ?_⟩
    obtain ⟨w, hw⟩ := QK.supp_nonempty (C.gateAt (home col) (C.planOf r col) j)
    obtain ⟨d, hd⟩ := QK.supp_nonempty (C.kind j)
    exact ⟨w, hw, d, hd, hcol j (mem_product.1 (supp_gateAt_subset hr j hw)).1
      (subset_colSpan _ (mem_image_of_mem col hd))⟩

omit [Fintype D] [DecidableEq D] [Nonempty D] in
theorem card_near_le (c : Fin m) (H : ℕ) : #{x : Fin m | colDist x c < 2 * H} ≤ 4 * H := by
  have h1 : #{x : Fin m | colDist x c < 2 * H} ≤ #(Ico (c.val + 1 - 2 * H) (c.val + 2 * H)) := by
    refine card_le_card_of_injOn Fin.val (fun x hx => ?_) Fin.val_injective.injOn
    have h2 : colDist x c < 2 * H := by simpa using hx
    unfold colDist at h2
    exact mem_coe.2 (mem_Ico.2 (by omega))
  refine h1.trans ?_
  rw [Nat.card_Ico]
  omega

/-- **At most `safeM K H G` locations are charged to a location.** -/
theorem card_charged_le (h : C.IsRoutable σ col H) (hσ : Monotone σ) (hr : IsSwapRule Adj r K)
    (hD : C.IsDense σ N G) (j : Fin (n + 2)) :
    #{y : Fin ((C.safeE σ r K col H N).length - 2 + 2) | ((C.safeE σ r K col H N).get
      (y.cast (C.length_safeE σ r K col H N).symm)).2.2 = some j} ≤ safeM K H G := by
  obtain ⟨d₀, hd₀⟩ := QK.supp_nonempty (C.kind j)
  refine (card_le_of_fill (C.length_safeE σ r K col H N) (h.fill hr N)
    (T := Ico (1 + safeLen K H * σ j) (1 + safeLen K H * (σ j + (G + 1))) ×ˢ
      ((univ.filter fun x : Fin m => colDist x (col d₀) < 2 * H) ×ˢ univ)) fun y hy => ?_).trans ?_
  · obtain ⟨⟨h1, h2⟩, w, hw, d, hd, h3⟩ := near_of_charge h hσ hr hD (List.get_mem _ _)
      (mem_filter.1 hy).2
    refine ⟨w, hw, mem_product.2 ⟨mem_Ico.2 ⟨h1, h2⟩, mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, ?_⟩,
      mem_univ _⟩⟩⟩
    have h4 := h.2.1 j d hd d₀ hd₀
    change colDist w.1 (col d₀) < 2 * H
    unfold colDist at *
    omega
  · rw [card_product, card_product, Nat.card_Ico, card_univ, Fintype.card_bool, safeM]
    refine Nat.mul_le_mul (le_of_eq ?_) (Nat.mul_le_mul_right 2 (card_near_le _ H))
    rw [Nat.mul_add, ← Nat.add_assoc, Nat.add_sub_cancel_left]

/-- **An injection of the circuit with safe SWAPs is an injection of the circuit**, and the only one
charged to it. -/
theorem inj_charged (h : C.IsRoutable σ col H) (hσ : Monotone σ) (hr : IsSwapRule Adj r K)
    (j : Fin (n + 2)) (hj : ∃ y : Fin ((C.safeE σ r K col H N).length - 2 + 2),
      ((C.safeE σ r K col H N).get (y.cast (C.length_safeE σ r K col H N).symm)).1.IsInj ∧
        ((C.safeE σ r K col H N).get (y.cast (C.length_safeE σ r K col H N).symm)).2.2 = some j) :
    (C.kind j).IsInj ∧ #{y : Fin ((C.safeE σ r K col H N).length - 2 + 2) |
      ((C.safeE σ r K col H N).get (y.cast (C.length_safeE σ r K col H N).symm)).1.IsInj ∧
        ((C.safeE σ r K col H N).get (y.cast (C.length_safeE σ r K col H N).symm)).2.2 =
          some j} ≤ 1 := by
  have key : ∀ x ∈ C.safeE σ r K col H N, x.1.IsInj → x.2.2 = some j →
      x = (C.gateAt (home col) (C.planOf r col) j,
        1 + safeLen K H * σ j + 3 * (C.planOf r col j).2.1.length, some j) := by
    intro x hx hI hy
    rcases mem_safeL hr hσ hx with
      ⟨w, rfl⟩ | ⟨s, -, -, ⟨V, l, r', -, -, -, e, -, h1⟩ | ⟨i, rfl, rfl⟩⟩
    · cases hy
    · rcases h1 with ⟨w, h1, -⟩ | ⟨g, -, h1 | h1, -⟩ <;> rw [h1] at hI <;> exact hI.elim
    · obtain rfl : i = j := Option.some_inj.1 hy
      rfl
  refine ⟨?_, ?_⟩
  · obtain ⟨y, h1, h2⟩ := hj
    have h3 := key _ (List.get_mem _ _) h1 h2
    rw [h3] at h1
    exact QK.isInj_at.1 h1
  · obtain ⟨w, hw⟩ := QK.supp_nonempty (C.gateAt (home col) (C.planOf r col) j)
    refine (card_le_of_fill (C.length_safeE σ r K col H N) (h.fill hr N)
      (T := {(1 + safeLen K H * σ j + 3 * (C.planOf r col j).2.1.length, w)})
      fun y hy => ⟨w, ?_, ?_⟩).trans (card_singleton _).le
    all_goals
      obtain ⟨h1, h2⟩ := (mem_filter.1 hy).2
      have h3 := key _ (List.get_mem _ _) h1 h2
    · rw [h3]
      exact hw
    · unfold timeOf
      rw [h3]
      exact mem_singleton_self _

universe w

variable [DecidableEq Out] {ν : Out → ℝ} {e : ℝ}

/-- **The bounds for a circuit hold for the circuit with safe SWAPs** (Section 15.2.2), at the rates
`ρ` for which the bounds for the circuit are at the rates of the charged faults, `safeStep M ρ` with
`M = safeM K H G`. -/
theorem SharpClose.safeSwap (h : C.IsRoutable σ col H) (hD : C.IsDense σ N G)
    (hN : ∀ j, σ j < N) (hC : C.ResetFirst) {ρ : Bool → ℝ} (hρ : 0 ≤ ρ)
    (hs : SharpClose.{w} C (fun j => safeStep (safeM K H G) ρ (C.injKind j)) ν e) :
    SharpClose.{w} (C.safeSwap hσ hr col H N).spec
      (fun y => ρ ((C.safeSwap hσ hr col H N).spec.injKind y)) ν e := by
  set L := C.safeE σ r K col H N with hL
  have hlen := C.length_safeE σ r K col H N
  refine hs.step (badOf L hlen) (fun 𝒢 hg => (hg.sharpRuns.ofEntries (e₀ := home col) hlen
    (valid_of_mem_safeL hr hσ) hC fun Ω => pass_safeL (isSafePlan_planOf hr C col) hσ hN).sharpOn)
    fun V _ _ Wt hW => AmplitudeRep.isLocallyBounded_attr
      (fun y => (L.get (y.cast hlen.symm)).2.2) (fun Φ j => by
        simp only [badOf, mem_filter, mem_univ, true_and]
        exact Iff.rfl) (fun y => hρ _)
      (fun j => ?_) hW
  have h0 : 0 ≤ ρ false := hρ false
  have h1 : 0 ≤ ρ true := hρ true
  have hinj : ∀ y, (C.safeSwap hσ hr col H N).spec.injKind y = true ↔
      (L.get (y.cast hlen.symm)).1.IsInj := fun y => decide_eq_true_iff
  let S : Finset (Fin ((C.safeSwap hσ hr col H N).n + 2)) :=
    univ.filter fun y => (L.get (y.cast hlen.symm)).2.2 = some j
  change ∏ y ∈ S, (1 + ρ ((C.safeSwap hσ hr col H N).spec.injKind y)) ≤ _
  have hcard : #S ≤ safeM K H G := card_charged_le h hσ hr hD j
  rw [← prod_filter_mul_prod_filter_not S fun y =>
    (C.safeSwap hσ hr col H N).spec.injKind y = true]
  have h2 : ∏ y ∈ S with ¬(C.safeSwap hσ hr col H N).spec.injKind y = true,
      (1 + ρ ((C.safeSwap hσ hr col H N).spec.injKind y)) ≤ (1 + ρ false) ^ safeM K H G := by
    rw [prod_congr rfl fun y hy => by
      rw [Bool.eq_false_iff.2 (mem_filter.1 hy).2], prod_const]
    exact pow_le_pow_right₀ (by linarith) ((card_filter_le _ _).trans hcard)
  have h3 : ∏ y ∈ S with (C.safeSwap hσ hr col H N).spec.injKind y = true,
      (1 + ρ ((C.safeSwap hσ hr col H N).spec.injKind y)) ≤
        if C.injKind j = true then 1 + ρ true else 1 := by
    rw [prod_congr rfl fun y hy => by rw [(mem_filter.1 hy).2], prod_const]
    by_cases hj : ∃ y : Fin (L.length - 2 + 2), (L.get (y.cast hlen.symm)).1.IsInj ∧
        (L.get (y.cast hlen.symm)).2.2 = some j
    · obtain ⟨h4, h5⟩ := inj_charged h hσ hr j hj
      rw [ite_eq_left (show C.injKind j = true from decide_eq_true h4)]
      have h6 : #{y ∈ S | (C.safeSwap hσ hr col H N).spec.injKind y = true} ≤ 1 :=
        (card_le_card fun y hy => mem_filter.2 ⟨mem_univ _, (hinj y).1 (mem_filter.1 hy).2,
          (mem_filter.1 (mem_filter.1 hy).1).2⟩).trans h5
      exact (pow_le_pow_right₀ (by linarith) h6).trans (pow_one _).le
    · have h4 : #{y ∈ S | (C.safeSwap hσ hr col H N).spec.injKind y = true} = 0 :=
        card_eq_zero.2 (eq_empty_of_forall_notMem fun y hy =>
          hj ⟨y, (hinj y).1 (mem_filter.1 hy).2, (mem_filter.1 (mem_filter.1 hy).1).2⟩)
      rw [h4, pow_zero]
      split_ifs <;> linarith
  have h4 : ∀ b, 0 ≤ 1 + ρ b := fun b => add_nonneg zero_le_one (hρ b)
  refine (mul_le_mul h3 h2 (prod_nonneg fun y _ => h4 _) (by split_ifs <;> linarith)).trans
    (le_of_eq ?_)
  cases C.injKind j <;> simp [safeStep]

end QSpec

end MemTower

end HilbertMB
