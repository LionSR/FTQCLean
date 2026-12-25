/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MFUniversal.FinalWaits

/-!
# Circuits with classical wires in time steps (Sections 10.1.1, 10.1.3)

Gottesman, Definition 10.1 with Section 10.1.3: a circuit is run in time steps, and in every time
step every qubit is in exactly one location, possibly a wait. A circuit with classical wires is a
list of locations. A schedule `τ` gives the time step of every location. It is valid if the
locations of the list that act on a common wire have increasing time steps. If every wire is used at
least once in every `K + 1` successive time steps, at most `m K` waits before every location fill
the idle time steps, for locations on at most `m` wires.

## Main definitions

* `MFGad.LvlT.InTimeSteps X τ T K`: `τ` is a schedule of `X` in `T` time steps, and every wire is
  used in every `K + 1` successive time steps. For `K = 0` every wire is in exactly one location in
  every time step.
* `MFGad.LvlT.waitAt`, `MFGad.LvlT.waitTime`: the waits in the idle time steps, and the schedule
  with these waits.

## Main statements

* `MFGad.LvlT.InTimeSteps.waited`: **the circuit with waits has every wire in exactly one location
  in every time step**.
* `MFGad.LvlT.inTimeSteps_padded`: a circuit that ends with a wait of every wire, one location after
  the other.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definition 10.1, Sections 10.1.1, 10.1.3.
-/

open Finset

namespace HilbertMB

open Wire

namespace MFGad

variable {Out : Type} [Fintype Out] [DecidableEq Out] (X : LvlT Out)

/-- **The circuit `X` in `T` time steps** (Gottesman, Definition 10.1): the location `j` is in the
time step `τ j < T`; of two locations on a common wire the later one in the list is in a later time
step; and every wire is used in every `K + 1` successive time steps. -/
def LvlT.InTimeSteps (τ : Fin (X.n + 2) → ℕ) (T K : ℕ) : Prop :=
  (∀ j, τ j < T) ∧
    (∀ j j' w, j < j' → w ∈ X.Ws.supp j → w ∈ X.Ws.supp j' → τ j < τ j') ∧
      ∀ w, ∀ s < T, ∃ j, w ∈ X.Ws.supp j ∧ s ≤ τ j ∧ τ j ≤ s + K

variable (τ : Fin (X.n + 2) → ℕ) (m K : ℕ)

open Classical in
/-- **The waits in the idle time steps before the location `j`**: the step `s` is a wait of the wire
number `s % m` of the location in the time step `τ j + s / m - K`, if no location acts on this wire
between this time step and `j`. -/
noncomputable def LvlT.waitAt (j : Fin (X.n + 2)) (s : ℕ) : Option X.W :=
  ((X.Ws.supp j).toList[s % m]?).filter fun w =>
    decide (K ≤ τ j + s / m ∧ ∀ j', w ∈ X.Ws.supp j' → τ j' < τ j → τ j' + K < τ j + s / m)

variable {X τ m K}

/-- The waits before the location `j`. -/
theorem LvlT.waitAt_eq_some_iff {j : Fin (X.n + 2)} {s : ℕ} {w : X.W} :
    X.waitAt τ m K j s = some w ↔ (X.Ws.supp j).toList[s % m]? = some w ∧ K ≤ τ j + s / m ∧
      ∀ j', w ∈ X.Ws.supp j' → τ j' < τ j → τ j' + K < τ j + s / m := by
  rw [waitAt, Option.filter_eq_some_iff, decide_eq_true_eq]

/-- A wire that waits before the location `j` is a wire of `j`. -/
theorem LvlT.mem_supp_of_waitAt (j : Fin (X.n + 2)) (s : ℕ) (w : X.W)
    (h : X.waitAt τ m K j s = some w) : w ∈ X.Ws.supp j :=
  mem_toList.1 (List.mem_of_getElem? (waitAt_eq_some_iff.1 h).1)

variable (X τ m K)

/-- **The time steps of the circuit with waits.** -/
noncomputable def LvlT.waitTime (p : Fin (slotN X.n (m * K + 1) + 2)) : ℕ :=
  if ((slotIx X.n (m * K + 1)).symm p).2.val < m * K then
    τ ((slotIx X.n (m * K + 1)).symm p).1 + ((slotIx X.n (m * K + 1)).symm p).2.val / m - K
  else τ ((slotIx X.n (m * K + 1)).symm p).1

/-- The time step of a wait and of a location. -/
theorem LvlT.waitTime_slotIx (j : Fin (X.n + 2)) (s : Fin (m * K + 1)) :
    X.waitTime τ m K (slotIx X.n (m * K + 1) (j, s)) =
      if s.val < m * K then τ j + s.val / m - K else τ j := by
  rw [waitTime, Equiv.symm_apply_apply]

/-- The wires of the locations of the circuit with waits. -/
theorem LvlT.mem_supp_waited {wt : Fin (X.n + 2) → ℕ → Option X.W} {j : Fin (X.n + 2)}
    {s : Fin (K + 1)} {x : X.W × Unit} :
    x ∈ (X.waited K wt).Ws.supp (slotIx X.n (K + 1) (j, s)) ↔
      if s.val < K then wt j s = some x.1 else x.1 ∈ X.Ws.supp j := by
  have key : ∀ y : X.W × Unit, y ∈ (waitSeg X.Ws.bit K (wt j) (X.Ws.kind j) s).supp ↔
      if s.val < K then wt j s = some y.1 else y.1 ∈ X.Ws.supp j := by
    intro y
    rw [waitSeg]
    split_ifs with h
    · cases hw : wt j s with
      | none => simp [WLoc.supp]
      | some w =>
        rw [Option.elim_some, WLoc.supp_wait, mem_singleton, Option.some.injEq]
        exact ⟨fun h => (congrArg Prod.fst h).symm, fun h => Prod.ext h.symm rfl⟩
    · rw [WLoc.supp_map, mem_map]
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact hw
      · exact fun hx => ⟨y.1, hx, rfl⟩
  exact (iff_of_eq (congrArg (fun k => x ∈ WLoc.supp k) (X.kind_waited K wt j s))).trans (key x)

variable {X τ m K}

/-- **With waits in the idle time steps every wire is in exactly one location in every time step**
(Gottesman, Definition 10.1, Section 10.1.3). -/
theorem LvlT.InTimeSteps.waited {T : ℕ} (h : X.InTimeSteps τ T K)
    (hm : ∀ j, (X.Ws.supp j).card ≤ m) :
    (X.waited (m * K) (X.waitAt τ m K)).InTimeSteps (X.waitTime τ m K) T 0 := by
  classical
  obtain ⟨h1, h2, h3⟩ := h
  have hdiv : ∀ {s : ℕ}, s < m * K → s / m < K := fun hs => Nat.div_lt_of_lt_mul hs
  have hle : ∀ (j : Fin (X.n + 2)) (s : Fin (m * K + 1)),
      X.waitTime τ m K (slotIx X.n (m * K + 1) (j, s)) ≤ τ j := by
    intro j s
    rw [X.waitTime_slotIx]
    split_ifs with hs
    · have := hdiv hs
      omega
    · exact le_rfl
  refine ⟨fun p => ?_, fun p p' x hpp hx hx' => ?_, fun x u hu => ?_⟩
  · obtain ⟨⟨j, s⟩, rfl⟩ := (slotIx X.n (m * K + 1)).surjective p
    exact (hle j s).trans_lt (h1 j)
  · obtain ⟨⟨j, s⟩, rfl⟩ := (slotIx X.n (m * K + 1)).surjective p
    obtain ⟨⟨j', s'⟩, rfl⟩ := (slotIx X.n (m * K + 1)).surjective p'
    replace hpp := (slotIx_lt_iff _ _ _ _ _ _).1 hpp
    replace hx := (X.mem_supp_waited _).1 hx
    replace hx' := (X.mem_supp_waited _).1 hx'
    have hw : x.1 ∈ X.Ws.supp j := by
      split_ifs at hx
      exacts [X.mem_supp_of_waitAt _ _ _ hx, hx]
    rcases hpp with hj | ⟨rfl, hs⟩
    · refine (hle j s).trans_lt ?_
      rw [X.waitTime_slotIx]
      split_ifs at hx' ⊢ with hs'
      · have hlt := h2 j j' x.1 hj hw (X.mem_supp_of_waitAt _ _ _ hx')
        have := (waitAt_eq_some_iff.1 hx').2.2 j hw hlt
        omega
      · exact h2 j j' x.1 hj hw hx'
    · have hsK : s.val < m * K := (Fin.lt_def.1 hs).trans_le (Nat.lt_succ_iff.1 s'.isLt)
      rw [ite_eq_left hsK] at hx
      rw [X.waitTime_slotIx, X.waitTime_slotIx, ite_eq_left hsK]
      obtain ⟨h4, h5, -⟩ := waitAt_eq_some_iff.1 hx
      have h6 := hdiv hsK
      split_ifs at hx' ⊢ with hs'
      · obtain ⟨h7, h8, -⟩ := waitAt_eq_some_iff.1 hx'
        have h9 : s.val % m = s'.val % m :=
          (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.1 h4).1 (nodup_toList _)).1
            (h4.trans h7.symm)
        have h10 := Nat.div_add_mod s.val m
        have h11 := Nat.div_add_mod s'.val m
        have h12 : s.val / m < s'.val / m := by
          by_contra hcon
          have := Nat.mul_le_mul_left m (not_lt.1 hcon)
          have := Fin.lt_def.1 hs
          omega
        omega
      · omega
  · -- the first location on the wire at the time `u` or later
    obtain ⟨j₀, hj₀, hu₀, -⟩ := h3 x.1 u hu
    obtain ⟨j, hj, hmin⟩ := exists_min_image
      (univ.filter fun j => x.1 ∈ X.Ws.supp j ∧ u ≤ τ j) τ ⟨j₀, mem_filter.2 ⟨mem_univ _, hj₀, hu₀⟩⟩
    obtain ⟨-, hw, huj⟩ := mem_filter.1 hj
    have hjK : τ j ≤ u + K := by
      obtain ⟨j₁, hj₁, h4, h5⟩ := h3 x.1 u hu
      exact (hmin j₁ (mem_filter.2 ⟨mem_univ _, hj₁, h4⟩)).trans h5
    rcases huj.eq_or_lt with rfl | hlt
    · refine ⟨slotIx X.n (m * K + 1) (j, Fin.last _), ?_, ?_⟩
      · refine (X.mem_supp_waited _).2 ?_
        rw [Fin.val_last, ite_eq_right (lt_irrefl _)]
        exact hw
      · rw [X.waitTime_slotIx, Fin.val_last, ite_eq_right (lt_irrefl _)]
        exact ⟨le_rfl, le_rfl⟩
    · obtain ⟨i, hi, hiw⟩ := List.mem_iff_getElem.1 (mem_toList.2 hw)
      rw [length_toList] at hi
      have him : i < m := hi.trans_le (hm j)
      have hm0 : 0 < m := (Nat.zero_le _).trans_lt him
      set d := u + K - τ j with hd
      have hdK : d < K := by omega
      have hs : i + m * d < m * K := by
        have := Nat.mul_le_mul_left m (Nat.succ_le_of_lt hdK)
        rw [Nat.mul_succ] at this
        omega
      have hmod : (i + m * d) % m = i := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt him]
      have hdv : (i + m * d) / m = d := by
        rw [Nat.add_mul_div_left _ _ hm0, Nat.div_eq_of_lt him, zero_add]
      refine ⟨slotIx X.n (m * K + 1) (j, ⟨i + m * d, hs.trans (Nat.lt_succ_self _)⟩), ?_, ?_⟩
      · refine (X.mem_supp_waited _).2 ?_
        rw [ite_eq_left hs, waitAt_eq_some_iff, hmod, hdv]
        refine ⟨?_, by omega, fun j' hj' hlt' => ?_⟩
        · rw [List.getElem?_eq_getElem (by rwa [length_toList]), hiw]
        · have : τ j' < u := by
            by_contra hcon
            exact absurd (hmin j' (mem_filter.2 ⟨mem_univ _, hj', not_lt.1 hcon⟩)) (not_le.2 hlt')
          omega
      · rw [X.waitTime_slotIx, ite_eq_left hs]
        simp only [hdv]
        omega

variable (X) in
/-- **A circuit followed by a wait of every wire in time steps**: the locations of the circuit one
after the other, then the waits in one time step. Every wire is used in the last time step. -/
theorem LvlT.inTimeSteps_padded :
    X.padded.InTimeSteps (fun l => min l.val (X.n + 2)) (X.n + 2 + 1) (X.n + 2) := by
  have hsupp : ∀ (l : Fin (X.padded.n + 2)) (h : ¬l.val < X.n + 2) (h' : l.val - (X.n + 2) <
      Fintype.card X.W), X.padded.Ws.supp l = {(Fintype.equivFin X.W).symm ⟨_, h'⟩} :=
    fun l h h' => (congrArg WLoc.supp (dite_eq_right h)).trans (WLoc.supp_wait _ _)
  have hge : ∀ {l : Fin (X.padded.n + 2)} (h : ¬l.val < X.n + 2) {w : X.W}, w ∈ X.padded.Ws.supp l →
      (Fintype.equivFin X.W w).val = l.val - (X.n + 2) := by
    intro l h w hw
    have h' : l.val - (X.n + 2) < Fintype.card X.W := by
      have h1 : l.val < X.n + Fintype.card X.W + 2 := l.isLt
      omega
    have h2 : w = _ := mem_singleton.1 ((hsupp l h h').subset hw)
    rw [h2]
    exact congrArg Fin.val ((Fintype.equivFin X.W).apply_symm_apply _)
  refine ⟨fun l => Nat.lt_succ_of_le (min_le_right _ _), fun l l' w hl hw hw' => ?_,
    fun w s hs => ?_⟩
  · have hl' := Fin.lt_def.1 hl
    dsimp only
    by_cases h : l.val < X.n + 2
    · omega
    · have h1 := hge h hw
      have h2 := hge (by omega) hw'
      omega
  · have hw := (Fintype.equivFin X.W w).isLt
    have hlt : X.n + 2 + (Fintype.equivFin X.W w).val < X.padded.n + 2 := by
      change _ < X.n + Fintype.card X.W + 2
      omega
    refine ⟨⟨_, hlt⟩, ?_, by dsimp only; omega, by dsimp only; omega⟩
    have hn : ¬(X.n + 2 + (Fintype.equivFin X.W w).val) < X.n + 2 := by omega
    refine (hsupp ⟨_, hlt⟩ hn (by dsimp only; omega)).superset (mem_singleton.2 ?_)
    refine (Fintype.equivFin X.W).injective (Eq.trans ?_ ((Fintype.equivFin X.W).apply_symm_apply
      _).symm)
    exact Fin.ext (by dsimp only; omega)

end MFGad

end HilbertMB
