/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Scheduling.IdlePadding

/-!
# Schedules of circuits without unlisted waits

A schedule of a program gives a time step to every location. A program has no unlisted waits if the
locations on every qubit, from its first to its last, take consecutive time steps. This file proves
that waits can be added to a program with bounded gaps so that none is left unlisted, and that the
fault-tolerant simulation of a program without unlisted waits has gaps bounded by a constant.

## Main statements

* `STower.times`, `STower.Gaps`: the time steps of the locations on a qubit; between two
  consecutive locations on a qubit it waits for at most `w` steps.
* `STower.gaps_padP`: with the waits `STower.gapAt w` added, a program with gaps at most `w` has no
  gaps.
* `STower.gaps_dprog`: if a program has no gaps and its outputs end at the same time, then its
  simulation with decoded outputs has the schedule `STower.simTime`, with gaps at most
  `2 * STower.blockTime`. The gadgets of the locations of one time step run at the same time; the
  locations of one gadget run one after another.

## Restrictions

A qubit is counted from its first to its last location: it is not in use before its preparation and
after its last location. Classical computation takes no time.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Chapter 10. The constants are not from the source.
-/

open Finset CSSTower HTower

namespace STower

section Gaps

variable {Q L : Type} [DecidableEq Q]

/-- The time steps of the locations of a program on the qubit `z`. -/
def times (τ : L → ℕ) (P : List (L × Op Q)) (z : Q) : List ℕ :=
  (P.filter fun x => decide (z ∈ x.2.supp)).map fun x => τ x.1

/-- **The gaps of a schedule are at most `w`**: the time steps of the locations on every qubit
increase, and between two consecutive ones there are at most `w` steps. -/
def Gaps (w : ℕ) (τ : L → ℕ) (P : List (L × Op Q)) : Prop :=
  ∀ z, (times τ P z).IsChain fun a b => a < b ∧ b ≤ a + w + 1

theorem times_append (τ : L → ℕ) (P P' : List (L × Op Q)) (z : Q) :
    times τ (P ++ P') z = times τ P z ++ times τ P' z := by
  simp [times]

theorem times_flatMap {X : Type} (τ : L → ℕ) (P : List X) (f : X → List (L × Op Q)) (z : Q) :
    times τ (P.flatMap f) z = P.flatMap fun x => times τ (f x) z := by
  simp only [times, List.filter_flatMap, List.map_flatMap]

theorem times_eq_nil {τ : L → ℕ} {P : List (L × Op Q)} {z : Q} (h : ∀ x ∈ P, z ∉ x.2.supp) :
    times τ P z = [] := by
  rw [times, List.map_eq_nil_iff, List.filter_eq_nil_iff]
  exact fun x hx => by simpa using h x hx

theorem mem_times {τ : L → ℕ} {P : List (L × Op Q)} {z : Q} {t : ℕ} (h : t ∈ times τ P z) :
    ∃ x ∈ P, z ∈ x.2.supp ∧ τ x.1 = t := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h
  exact ⟨x, (List.mem_filter.1 hx).1, by simpa using (List.mem_filter.1 hx).2, rfl⟩

theorem times_cons (τ : L → ℕ) (x : L × Op Q) (P : List (L × Op Q)) (z : Q) :
    times τ (x :: P) z = if z ∈ x.2.supp then τ x.1 :: times τ P z else times τ P z := by
  simp only [times, List.filter_cons, decide_eq_true_eq]
  split_ifs <;> rfl

theorem times_map {L' : Type} (τ : L' → ℕ) (f : L → L') (P : List (L × Op Q)) (z : Q) :
    times τ (P.map fun x => (f x.1, x.2)) z = times (τ ∘ f) P z := by
  simp [times, List.filter_map, Function.comp_def]

/-- The time steps depend on the labels and the qubits of the locations only. -/
theorem times_fixP (τ : L → ℕ) (T : Finset Q) (P : List (L × Op Q)) (z : Q) :
    times τ (fixP T P) z = times τ P z := by
  have h : ∀ P : List (L × Op Q), times τ P z = ((P.map fun x => (x.1, x.2.supp)).filter
      fun x => decide (z ∈ x.2)).map fun x => τ x.1 := fun P => by
    simp [times, List.filter_map, Function.comp_def]
  rw [h, h, QLocal.map_supp_fixP]

/-! ### Adding the waits -/

variable [DecidableEq L]

/-- The number of waits on `q` after the location `l`, at most `w`: the steps until the next
location on `q`, and none if there is no next one. -/
def gapAt (w : ℕ) (τ : L → ℕ) : List (L × Op Q) → L → Q → ℕ
  | [], _, _ => 0
  | x :: P, l, q =>
    if x.1 = l then
      (if q ∈ x.2.supp then min w ((times τ P q).head?.elim 0 fun t => t - τ l - 1) else 0)
    else gapAt w τ P l q

theorem gapAt_le (w : ℕ) (τ : L → ℕ) (P : List (L × Op Q)) (l : L) (q : Q) :
    gapAt w τ P l q ≤ w := by
  induction P with
  | nil => exact Nat.zero_le _
  | cons x P ih =>
    rw [gapAt]
    split_ifs
    · exact min_le_left _ _
    · exact Nat.zero_le _
    · exact ih

theorem gapAt_append {w : ℕ} {τ : L → ℕ} {A B : List (L × Op Q)} {l : L} {q : Q}
    (h : l ∉ A.map Prod.fst) : gapAt w τ (A ++ B) l q = gapAt w τ B l q := by
  induction A with
  | nil => rfl
  | cons x A ih =>
    rw [List.map_cons, List.mem_cons, not_or] at h
    rw [List.cons_append, gapAt, ite_eq_right (Ne.symm h.1), ih h.2]

/-- There are no waits on a qubit that is not a qubit of the location. -/
theorem gapAt_eq_zero {w : ℕ} {τ : L → ℕ} {P : List (L × Op Q)} (hP : (P.map Prod.fst).Nodup)
    {x : L × Op Q} (hx : x ∈ P) {q : Q} (hq : q ∉ x.2.supp) : gapAt w τ P x.1 q = 0 := by
  obtain ⟨A, B, rfl⟩ := List.append_of_mem hx
  rw [gapAt_append, gapAt, ite_eq_left rfl, ite_eq_right hq]
  rw [List.map_append, List.map_cons] at hP
  exact fun h => (List.nodup_append.1 hP).2.2 _ h _ List.mem_cons_self rfl

/-- There are no waits after the last location on a qubit. -/
theorem gapAt_last {w : ℕ} {τ : L → ℕ} {A B : List (L × Op Q)} {x : L × Op Q}
    (hP : ((A ++ x :: B).map Prod.fst).Nodup) {q : Q} (hq : ∀ y ∈ B, q ∉ y.2.supp) :
    gapAt w τ (A ++ x :: B) x.1 q = 0 := by
  rw [gapAt_append, gapAt, ite_eq_left rfl, times_eq_nil hq]
  · simp
  · rw [List.map_append, List.map_cons] at hP
    exact fun h => (List.nodup_append.1 hP).2.2 _ h _ List.mem_cons_self rfl

/-- The added waits end before a time `B` by which all locations have ended. -/
theorem add_gapAt_le {w B : ℕ} {τ : L → ℕ} {P : List (L × Op Q)} (h : ∀ x ∈ P, τ x.1 ≤ B) {l : L}
    (hl : τ l ≤ B) (q : Q) : τ l + gapAt w τ P l q ≤ B := by
  induction P with
  | nil => exact hl
  | cons x P ih =>
    rw [gapAt]
    split_ifs
    · rcases ht : (times τ P q).head? with _ | t
      · simpa using hl
      · obtain ⟨y, hy, -, rfl⟩ := mem_times (List.mem_of_head? ht)
        have h1 := h y (List.mem_cons_of_mem _ hy)
        have h2 := min_le_right w (τ y.1 - τ l - 1)
        change τ l + min w (τ y.1 - τ l - 1) ≤ B
        omega
    · exact hl
    · exact ih fun y hy => h y (List.mem_cons_of_mem _ hy)

/-- The schedule of a padded program: the waits after `l` follow it. -/
def padTime {n : L → Q → ℕ} (τ : L → ℕ) : PadLab n → ℕ :=
  Sum.elim τ fun x => τ x.1.1 + 1 + x.2

omit [DecidableEq L] in
theorem times_waitsAt (n : L → Q → ℕ) (τ : L → ℕ) (x : L × Op Q) (z : Q) :
    times (padTime τ) (waitsAt n x) z =
      if z ∈ x.2.supp then List.range' (τ x.1 + 1) (n x.1 z) else [] := by
  have h : ∀ l : List Q, l.Nodup → times (padTime τ) (l.flatMap fun q =>
      (List.finRange (n x.1 q)).map fun i => ((Sum.inr ⟨(x.1, q), i⟩ : PadLab n), Op.wait q)) z =
        if z ∈ l then List.range' (τ x.1 + 1) (n x.1 z) else [] := by
    intro l
    induction l with
    | nil => intro _; simp [times]
    | cons q l ih =>
      intro hl
      rw [List.nodup_cons] at hl
      rw [List.flatMap_cons, times_append, ih hl.2]
      by_cases hz : z = q
      · subst hz
        rw [ite_eq_right hl.1, ite_eq_left List.mem_cons_self, List.append_nil]
        have h1 : ((List.finRange (n x.1 z)).map fun i =>
            ((Sum.inr ⟨(x.1, z), i⟩ : PadLab n), Op.wait z)).filter
              (fun x => decide (z ∈ x.2.supp)) = _ := List.filter_eq_self.2 fun y hy => by
          obtain ⟨i, -, rfl⟩ := List.mem_map.1 hy
          simp [Op.supp]
        rw [times, h1, List.map_map]
        refine List.ext_getElem (by simp) fun i h1 h2 => ?_
        simp [padTime]
      · rw [times_eq_nil, List.nil_append]
        · simp [hz]
        · intro y hy
          obtain ⟨i, -, rfl⟩ := List.mem_map.1 hy
          simpa [Op.supp] using hz
  exact h _ x.2.supp_nodup

/-- **With the waits added, a program with gaps at most `w` has no gaps.** -/
theorem gaps_padP {w : ℕ} {τ : L → ℕ} {n : L → Q → ℕ} {P : List (L × Op Q)}
    (hP : (P.map Prod.fst).Nodup) (hn : ∀ x ∈ P, ∀ q, n x.1 q = gapAt w τ P x.1 q)
    (h : Gaps w τ P) : Gaps 0 (padTime τ) (padP n P) := by
  intro z
  have key : (times (padTime τ) (padP n P) z).IsChain (fun a b => a < b ∧ b ≤ a + 0 + 1) ∧
      (times (padTime τ) (padP n P) z).head? = (times τ P z).head? := by
    have hz := h z
    clear h
    induction P with
    | nil => exact ⟨List.isChain_nil, rfl⟩
    | cons x P ih =>
      rw [List.map_cons, List.nodup_cons] at hP
      have ih := ih hP.2 (fun y hy q => by
        rw [hn y (List.mem_cons_of_mem _ hy), gapAt, ite_eq_right]
        exact fun he => hP.1 (he ▸ List.mem_map_of_mem hy))
      rw [padP, List.flatMap_cons, ← padP, times_append, times_cons, times_waitsAt]
      rw [times_cons] at hz ⊢
      by_cases hq : z ∈ x.2.supp
      · simp only [hq, ite_true] at hz ⊢
        obtain ⟨h1, h2⟩ := List.isChain_cons.1 hz
        obtain ⟨h3, h4⟩ := ih h2
        have h5 : padTime τ (Sum.inl x.1 : PadLab n) :: List.range' (τ x.1 + 1) (n x.1 z) =
            List.range' (τ x.1) (n x.1 z + 1) := rfl
        rw [h5]
        refine ⟨List.isChain_append.2 ⟨(List.isChain_range' _ _ 1).imp fun a b h => by omega, h3,
          fun a ha b hb => ?_⟩, by rw [List.range'_succ]; rfl⟩
        rw [h4] at hb
        have h6 := h1 b hb
        have h7 : n x.1 z = min w (b - τ x.1 - 1) := by
          rw [hn x List.mem_cons_self, gapAt, ite_eq_left rfl, ite_eq_left hq,
            Option.mem_def.1 hb]
          rfl
        have h8 : a = τ x.1 + n x.1 z := by
          rw [List.getLast?_range'] at ha
          simpa using (Option.mem_def.1 ha).symm
        omega
      · simp only [hq, ite_false] at hz ⊢
        exact ih hz
  exact key.1

omit [DecidableEq L] in
/-- **The size of a scheduled program**: if every location acts on a qubit and all end by the time
`B`, there are at most `B + 1` locations for each qubit. -/
theorem Gaps.length_le [Fintype Q] {w B : ℕ} {τ : L → ℕ} {P : List (L × Op Q)} (h : Gaps w τ P)
    (hP : (P.map Prod.fst).Nodup) (hB : ∀ x ∈ P, τ x.1 ≤ B) :
    P.length ≤ Fintype.card Q * (B + 1) := by
  classical
  have h0 : ∀ op : Op Q, ∃ q, q ∈ op.supp := fun op => by cases op <;> simp [Op.supp]
  choose q hq using h0
  have h1 : ∀ x ∈ P, ∀ y ∈ P, (q x.2, τ x.1) = (q y.2, τ y.1) → x = y := by
    intro x hx y hy he
    obtain ⟨h2, h3⟩ := Prod.ext_iff.1 he
    have h4 : (times τ P (q x.2)).Nodup :=
      ((h (q x.2)).imp (S := (· < ·)) fun _ _ h => h.1).pairwise.imp fun h => h.ne
    exact List.inj_on_of_nodup_map h4 (List.mem_filter.2 ⟨hx, by simpa using hq x.2⟩)
      (List.mem_filter.2 ⟨hy, by
        have h5 : q x.2 = q y.2 := h2
        simpa [h5] using hq y.2⟩) h3
  have h2 : (P.map fun x => (q x.2, τ x.1)).Nodup :=
    (List.nodup_map_iff_inj_on hP.of_map).2 h1
  have h3 := card_le_card (s := (P.map fun x => (q x.2, τ x.1)).toFinset)
    (t := univ ×ˢ range (B + 1)) fun z hz => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hz)
      exact mem_product.2 ⟨mem_univ _, mem_range.2 (Nat.lt_succ_of_le (hB x hx))⟩
  rwa [List.toFinset_card_of_nodup h2, List.length_map, card_product, card_univ, card_range] at h3

end Gaps

/-! ### The schedule of the simulation -/

section Blocks

variable {X : Type}

/-- Blocks of time steps in consecutive windows of length `M`. -/
theorem isChain_flatMap (P : List X) (f : X → List ℕ) (t : X → ℕ) (M : ℕ)
    (h1 : ∀ x ∈ P, (f x).Pairwise (· < ·))
    (h2 : ∀ x ∈ P, ∀ a ∈ f x, M * t x ≤ a ∧ a < M * t x + M)
    (h3 : ((P.filter fun x => decide (f x ≠ [])).map t).IsChain fun a b => a < b ∧ b ≤ a + 0 + 1) :
    (P.flatMap f).IsChain (fun a b => a < b ∧ b ≤ a + 2 * M + 1) ∧
      ∀ a ∈ (P.flatMap f).head?, ∃ s ∈ ((P.filter fun x => decide (f x ≠ [])).map t).head?,
        M * s ≤ a ∧ a < M * s + M := by
  induction P with
  | nil => simp
  | cons x P ih =>
    have h1' := h1 x List.mem_cons_self
    have h2' := h2 x List.mem_cons_self
    have ih := ih (fun y hy => h1 y (List.mem_cons_of_mem _ hy))
      fun y hy => h2 y (List.mem_cons_of_mem _ hy)
    rw [List.flatMap_cons]
    by_cases hx : f x = []
    · rw [List.filter_cons_of_neg (by simpa using hx)] at h3 ⊢
      rw [hx, List.nil_append]
      exact ih h3
    · rw [List.filter_cons_of_pos (by simpa using hx), List.map_cons] at h3 ⊢
      obtain ⟨h4, h5⟩ := List.isChain_cons.1 h3
      obtain ⟨h6, h7⟩ := ih h5
      refine ⟨List.isChain_append.2 ⟨?_, h6, fun a ha b hb => ?_⟩, fun a ha => ⟨t x, by simp, ?_⟩⟩
      · refine (h1'.imp_of_mem (S := fun a b => a < b ∧ b ≤ a + 2 * M + 1)
          fun {a b} ha hb h => ?_).isChain
        have := h2' a ha
        have := h2' b hb
        omega
      · have h8 := h2' a (List.mem_of_getLast? ha)
        obtain ⟨s, hs, h9⟩ := h7 b hb
        obtain ⟨h10, h11⟩ := h4 s hs
        obtain rfl : s = t x + 1 := by omega
        rw [Nat.mul_add] at h9
        omega
      · rw [List.head?_append_of_ne_nil _ hx] at ha
        exact h2' a (List.mem_of_head? ha)

/-- Entries with the same label of a list without repeated labels: at most one. -/
theorem isChain_map_filter {Y : Type} {R : ℕ → ℕ → Prop} {P : List X} {f : X → Y}
    (hP : (P.map f).Nodup) (p : X → Bool) (t : X → ℕ) (y : Y) (h : ∀ x ∈ P, p x = true → f x = y) :
    ((P.filter p).map t).IsChain R := by
  have h1 : ((P.filter p).map f).Nodup := hP.sublist (List.filter_sublist.map f)
  have h2 : ∀ x ∈ P.filter p, f x = y := fun x hx =>
    h x (List.mem_filter.1 hx).1 (List.mem_filter.1 hx).2
  rcases hl : P.filter p with _ | ⟨a, _ | ⟨b, l⟩⟩
  · exact List.isChain_nil
  · exact List.isChain_singleton _
  · rw [hl] at h1 h2
    refine absurd ((h2 a (by simp)).trans (h2 b (by simp)).symm) fun h => ?_
    simp [h] at h1

end Blocks

/-- The length of the window of one location in the simulation: its gadget and the two halves of
the EC gadgets of its links, which run at the same time. -/
def blockTime : ℕ := 270

section Sim

variable {Q L I : Type} [DecidableEq Q] [DecidableEq L]

/-- The schedule of the simulation, for the schedule `τ` of the program whose outputs end at the
time `E`: the block of `x` starts at `blockTime * τ x`, and the decoders after all blocks. -/
def simTime (P : List (L × Op Q)) (τ : L → ℕ) (E : ℕ) : Site P ⊕ (I × Fin 12) → ℕ
  | Sum.inl (Sum.inl (k, h, g)) =>
    blockTime * τ k.val.1 + (90 + (if h then 90 else 0) + hLabels.idxOf g)
  | Sum.inl (Sum.inr ⟨l, g⟩) => blockTime * τ l + hLabels.idxOf g
  | Sum.inr (_, n) => blockTime * (E + 1) + n

theorem pairwise_hLabels : hLabels.Pairwise fun a b => hLabels.idxOf a < hLabels.idxOf b := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  rwa [nodup_hLabels.idxOf_getElem i hi, nodup_hLabels.idxOf_getElem j hj]

theorem idxOf_hLabels_lt (g : HLoc) : hLabels.idxOf g < 90 :=
  List.idxOf_lt_length_iff.2 (mem_hLabels g)

theorem pairwise_times {L Q : Type} [DecidableEq Q] {τ : L → ℕ} {P : List (L × Op Q)} {z : Q}
    (h : P.Pairwise fun x y => z ∈ x.2.supp → z ∈ y.2.supp → τ x.1 < τ y.1) :
    (times τ P z).Pairwise (· < ·) := by
  rw [times, List.pairwise_map, List.pairwise_filter]
  exact h.imp fun h1 h2 h3 => h1 (by simpa using h2) (by simpa using h3)

variable (P : List (L × Op Q)) (τ : L → ℕ) (E : ℕ)

theorem simTime_gs (l : L) (g : HLoc) : simTime (I := I) P τ E (Sum.inl (gs P l g)) =
    blockTime * τ l + hLabels.idxOf g := rfl

theorem simTime_es (k : Lnk P) (h : Bool) (g : HLoc) :
    simTime (I := I) P τ E (Sum.inl (es P k h g)) =
      blockTime * τ k.val.1 + (90 + (if h then 90 else 0) + hLabels.idxOf g) := rfl

/-- The locations of the block of `x` on one qubit take increasing time steps. -/
theorem pairwise_block (x : L × Op Q) (z : FQ P) :
    (blockProg P x).Pairwise fun y y' => z ∈ y.2.supp → z ∈ y'.2.supp →
      simTime (I := I) P τ E (Sum.inl y.1) < simTime (I := I) P τ E (Sum.inl y'.1) := by
  refine List.pairwise_append.2 ⟨?_, ?_, fun y hy y' hy' _ _ => ?_⟩
  · rw [gProg, List.pairwise_map]
    exact pairwise_hLabels.imp fun h _ _ => Nat.add_lt_add_left h _
  · refine List.pairwise_flatMap.2 ⟨fun q _ => ?_, ?_⟩
    · split_ifs with h
      · refine List.pairwise_append.2 ⟨?_, ?_, fun y hy y' hy' _ _ => ?_⟩
        · rw [gProg, List.pairwise_map]
          exact pairwise_hLabels.imp fun h _ _ => by simp only [simTime_es]; omega
        · rw [gProg, List.pairwise_map]
          exact pairwise_hLabels.imp fun h _ _ => by simp only [simTime_es]; omega
        · obtain ⟨g, -, rfl⟩ := List.mem_map.1 hy
          obtain ⟨g', -, rfl⟩ := List.mem_map.1 hy'
          have := idxOf_hLabels_lt g
          simp only [simTime_es, Bool.false_eq_true, ite_true, ite_false]
          omega
      · exact List.Pairwise.nil
    · refine x.2.supp_nodup.imp fun {q q'} hq y hy y' hy' h1 h2 => absurd ?_ hq
      have key : ∀ (q : Q) (y : Site P × Op (FQ P)), (y ∈ if h : BitTower.IsLink (skel P) (x.1, q)
          then ecProg P ⟨(x.1, q), h⟩ else []) → z ∈ y.2.supp →
            (∃ i, z = (Sum.inl q, i)) ∨ ∃ (k : Lnk P) (h : _) (c : _) (i : _), k.val.2 = q ∧
              z = (eb k h c, i) := by
        intro q y hy hz
        split_ifs at hy with h
        · rcases List.mem_append.1 hy with hy | hy <;>
          · obtain ⟨g, -, rfl⟩ := List.mem_map.1 hy
            rcases CSSTower.supp_ecOp _ _ _ _ hz with ⟨i, hi⟩ | ⟨c, i, hi⟩
            · exact Or.inl ⟨i, hi⟩
            · exact Or.inr ⟨⟨(x.1, q), h⟩, _, c, i, rfl, hi⟩
        · exact absurd hy List.not_mem_nil
      rcases key q y hy h1 with ⟨i, h3⟩ | ⟨k, h, c, i, h3, h4⟩ <;>
        rcases key q' y' hy' h2 with ⟨i', h3'⟩ | ⟨k', h', c', i', h3', h4'⟩
      · simpa using congrArg Prod.fst (h3.symm.trans h3')
      · simpa [eb] using congrArg Prod.fst (h3.symm.trans h4')
      · simpa [eb] using congrArg Prod.fst (h4.symm.trans h3')
      · have h5 := congrArg Prod.fst (h4.symm.trans h4')
        simp only [eb, Sum.inr.injEq, Prod.mk.injEq] at h5
        rw [← h3, ← h3', h5.1]
  · obtain ⟨g, -, rfl⟩ := List.mem_map.1 hy
    obtain ⟨k, h, g', h1, -, rfl⟩ := mem_ecsOf hy'
    have := idxOf_hLabels_lt g
    simp only [simTime_gs, simTime_es, h1]
    omega

/-- The locations of the block of `x` are in its window. -/
theorem simTime_block {x : L × Op Q} {y : Site P × Op (FQ P)} (hy : y ∈ blockProg P x) :
    blockTime * τ x.1 ≤ simTime (I := I) P τ E (Sum.inl y.1) ∧
      simTime (I := I) P τ E (Sum.inl y.1) < blockTime * τ x.1 + blockTime := by
  rcases mem_blockProg hy with ⟨g, rfl⟩ | ⟨k, h, g, h1, -, rfl⟩
  · have := idxOf_hLabels_lt g
    simp only [simTime_gs, blockTime]
    omega
  · have := idxOf_hLabels_lt g
    simp only [simTime_es, blockTime, h1]
    split_ifs <;> omega

omit [DecidableEq Q] [DecidableEq L] in
/-- The gadget of a location acts on all qubits of its data blocks. -/
theorem exists_gadOp {Lk : Type} (l : L) (op : Op Q) {q : Q} (hq : q ∈ op.supp) (n : Fin 7) :
    ∃ g, ((Sum.inl q, n) : BN Q L Lk × Fin 7) ∈ (gadOp l op g).supp := by
  cases op with
  | prep q' =>
    obtain rfl : q = q' := List.mem_singleton.1 hq
    exact ⟨Sum.inl (Sum.inl (0, Sum.inl n)), List.mem_singleton.2 rfl⟩
  | cnot a b h =>
    refine ⟨Sum.inr (false, n), ?_⟩
    simp only [Op.supp, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> simp [gadOp, Op.supp]
  | meas q' =>
    obtain rfl : q = q' := List.mem_singleton.1 hq
    exact ⟨Sum.inr (false, n), by simp [gadOp, hOp, Op.supp]⟩
  | wait q' =>
    obtain rfl : q = q' := List.mem_singleton.1 hq
    exact ⟨Sum.inr (false, n), by simp [gadOp, Op.supp]⟩

/-- **The simulation of a program without gaps has bounded gaps**, with the decoders of the outputs
`o i`, whose last locations have the same time step `E`. -/
theorem gaps_dprog [Fintype I] {P : List (L × Op Q)} {τ : L → ℕ} {E : ℕ} {o : I → Q}
    (hP : (P.map Prod.fst).Nodup) (ho : Function.Injective o) (h : Gaps 0 τ P)
    (hE : ∀ i, ∀ t ∈ (times τ P (o i)).getLast?, t = E) :
    Gaps (2 * blockTime) (simTime P τ E) (dprog P o) := by
  classical
  intro z
  let b : I → BN Q L (Lnk P) := fun i => Sum.inl (o i)
  let f : (L × Op Q) ⊕ I → List ℕ := Sum.elim
    (fun x => times (simTime (I := I) P τ E ∘ Sum.inl) (blockProg P x) z)
    fun i => times (simTime P τ E ∘ Sum.inr) (dblock b i) z
  let t : (L × Op Q) ⊕ I → ℕ := Sum.elim (fun x => τ x.1) fun _ => E + 1
  have e : times (simTime P τ E) (dprog P o) z =
      (P.map Sum.inl ++ (univ : Finset I).toList.map Sum.inr).flatMap f := by
    rw [dprog, times_append, times_map, times_map, times_flatMap, times_flatMap,
      List.flatMap_append, List.flatMap_map, List.flatMap_map]
    rfl
  have hd : ∀ i, ∀ y ∈ dblock b i, z ∈ y.2.supp → z.1 = b i := fun i y hy hz => by
    obtain ⟨x, -, rfl⟩ := mem_dblock hy
    exact MInj.supp_mapOp7 _ _ hz
  have hne : ∀ x, f x ≠ [] → ∃ s, s ∈ f x := fun x hx => List.exists_mem_of_ne_nil _ hx
  rw [e]
  refine (isChain_flatMap _ f t blockTime (fun x hx => ?_) (fun x hx a ha => ?_) ?_).1
  · rcases x with x | i
    · exact pairwise_times (pairwise_block P τ E x z)
    · refine pairwise_times ?_
      rw [dblock, List.pairwise_map, List.pairwise_map]
      have h1 : decProg.Pairwise fun x y => x.1 < y.1 := by
        unfold decProg
        simp only [List.pairwise_cons]
        decide
      exact h1.imp fun h _ _ => Nat.add_lt_add_left h _
  · rcases x with x | i
    · obtain ⟨y, hy, -, rfl⟩ := mem_times ha
      exact simTime_block P τ E hy
    · obtain ⟨y, hy, -, rfl⟩ := mem_times ha
      obtain ⟨x, -, rfl⟩ := mem_dblock hy
      have := x.1.isLt
      simp only [Function.comp_apply, simTime, t, Sum.elim_inr, blockTime]
      omega
  · rw [List.filter_append, List.map_append, List.filter_map, List.filter_map, List.map_map,
      List.map_map]
    obtain ⟨z, m⟩ := z
    rcases z with q | ⟨l, c⟩ | ⟨k, c⟩
    · have h1 : (P.filter ((fun x => decide (f x ≠ [])) ∘ Sum.inl)).map (t ∘ Sum.inl) =
          times τ P q := by
        refine congrArg (List.map _) (List.filter_congr fun x hx => ?_)
        simp only [Function.comp_apply, decide_eq_decide]
        constructor
        · intro hx
          obtain ⟨s, hs⟩ := hne _ hx
          obtain ⟨y, hy, hz, -⟩ := mem_times hs
          rcases mem_blockProg hy with ⟨g, rfl⟩ | ⟨k, h, g, -, h2, rfl⟩
          · rcases CSSTower.supp_gadOp _ _ _ hz with ⟨q', hq, i, he⟩ | ⟨c, i, he⟩
            · exact Sum.inl_injective (congrArg Prod.fst he) ▸ hq
            · simp [gb] at he
          · rcases CSSTower.supp_ecOp _ _ _ _ hz with ⟨i, he⟩ | ⟨c, i, he⟩
            · exact Sum.inl_injective (congrArg Prod.fst he) ▸ h2
            · simp [eb] at he
        · intro hq h0
          obtain ⟨g, hg⟩ := exists_gadOp (Lk := Lnk P) x.1 x.2 hq m
          have h3 := List.filter_eq_nil_iff.1 (List.map_eq_nil_iff.1 h0)
          exact h3 (gs P x.1 g, gadOp x.1 x.2 g)
            (List.mem_append_left _ (List.mem_map.2 ⟨g, mem_hLabels g, rfl⟩)) (by simpa using hg)
      rw [h1]
      have h2 : ∀ i, f (Sum.inr i) ≠ [] → o i = q := fun i hi => by
        obtain ⟨s, hs⟩ := hne _ hi
        obtain ⟨y, hy, hz, -⟩ := mem_times hs
        exact (Sum.inl_injective (hd i y hy hz)).symm
      refine List.isChain_append.2 ⟨h q, ?_, fun a ha c hc => ?_⟩
      · refine isChain_map_filter (f := o) (y := q) ((nodup_toList _).map ho) _ _
          fun i _ hi => h2 i ?_
        simpa using hi
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 (List.mem_of_head? hc)
        have h3 := h2 i (by simpa using (List.mem_filter.1 hi).2)
        subst h3
        have h4 := hE i a ha
        change a < E + 1 ∧ E + 1 ≤ a + 0 + 1
        omega
    all_goals
      have h1 : (univ : Finset I).toList.filter ((fun x => decide (f x ≠ [])) ∘ Sum.inr) = [] := by
        rw [List.filter_eq_nil_iff]
        intro i _ hi
        obtain ⟨s, hs⟩ := hne (Sum.inr i) (by simpa using hi)
        obtain ⟨y, hy, hz, -⟩ := mem_times hs
        have := hd i y hy hz
        simp [b] at this
      rw [h1, List.map_nil, List.append_nil]
    · refine isChain_map_filter (f := Prod.fst) (y := l) hP _ _ fun x _ hx => ?_
      obtain ⟨s, hs⟩ := hne (Sum.inl x) (by simpa using hx)
      obtain ⟨y, hy, hz, -⟩ := mem_times hs
      rcases mem_blockProg hy with ⟨g, rfl⟩ | ⟨k, h, g, -, h2, rfl⟩
      · rcases CSSTower.supp_gadOp _ _ _ hz with ⟨q', hq, i, he⟩ | ⟨c, i, he⟩
        · simp at he
        · simp only [gb, Prod.mk.injEq, Sum.inr.injEq, Sum.inl.injEq] at he
          exact he.1.1.symm
      · rcases CSSTower.supp_ecOp _ _ _ _ hz with ⟨i, he⟩ | ⟨c, i, he⟩ <;> simp [eb] at he
    · refine isChain_map_filter (f := Prod.fst) (y := k.val.1) hP _ _ fun x _ hx => ?_
      obtain ⟨s, hs⟩ := hne (Sum.inl x) (by simpa using hx)
      obtain ⟨y, hy, hz, -⟩ := mem_times hs
      rcases mem_blockProg hy with ⟨g, rfl⟩ | ⟨k', h, g, h3, h2, rfl⟩
      · rcases CSSTower.supp_gadOp _ _ _ hz with ⟨q', hq, i, he⟩ | ⟨c, i, he⟩ <;> simp [gb] at he
      · rcases CSSTower.supp_ecOp _ _ _ _ hz with ⟨i, he⟩ | ⟨c, i, he⟩
        · simp at he
        · simp only [eb, Prod.mk.injEq, Sum.inr.injEq] at he
          rw [he.1.1, h3]

end Sim
end STower
