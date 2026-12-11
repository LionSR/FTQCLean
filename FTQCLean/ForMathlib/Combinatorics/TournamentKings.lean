/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card

/-!
# Kings in tournaments

In a tournament (every pair of distinct players plays once, no ties) a **king** is a player
who reaches every other player in at most two steps: for every `u ≠ v`, either `v` beats `u`
or `v` beats someone who beats `u`.

* `TournamentKings.exists_king` (Landau 1953): a player of maximal score is a king, in every
  nonempty sub-tournament.
* `TournamentKings.isKing_of_in`: a king of the sub-tournament of players beating `x` is a king
  of the whole tournament.
* `TournamentKings.source_unique_king`: a player beating everyone is the only king.
* `TournamentKings.three_kings` (Maurer 1980): a tournament with no player beating everyone has
  at least three kings.
* `TournamentKings.card_kings_ne_two`: no tournament has exactly two kings.

## References

* H. G. Landau, *On dominance relations and the structure of animal societies III*, Bull. Math.
  Biophys. 15 (1953).
* S. B. Maurer, *The king chicken theorems*, Math. Mag. 53 (1980).
-/

namespace TournamentKings

open Finset

variable {V : Type*} [Fintype V] (beats : V → V → Prop)

/-- A tournament: an asymmetric relation which is total on distinct players. -/
structure IsTournament : Prop where
  asymm : ∀ a b, beats a b → ¬ beats b a
  total : ∀ a b, a ≠ b → beats a b ∨ beats b a

/-- `v` is a king of the sub-tournament on `S`. -/
def IsKingIn (S : Finset V) (v : V) : Prop :=
  v ∈ S ∧ ∀ u ∈ S, u ≠ v → beats v u ∨ ∃ w ∈ S, beats v w ∧ beats w u

/-- `v` is a king of the tournament. -/
def IsKing (v : V) : Prop := IsKingIn beats univ v

variable {beats}

omit [Fintype V] in
/-- **Landau.** A player of maximal score in `S` is a king of `S`. -/
theorem exists_king (hT : IsTournament beats) (S : Finset V) (hS : S.Nonempty) :
    ∃ v, IsKingIn beats S v := by
  classical
  obtain ⟨v, hvS, hv⟩ := exists_max_image S (fun v => (S.filter (beats v ·)).card) hS
  refine ⟨v, hvS, fun u huS huv => ?_⟩
  by_contra hcon
  simp only [not_or, not_exists, not_and] at hcon
  obtain ⟨hvu, hno⟩ := hcon
  have huv' : beats u v := (hT.total v u huv.symm).resolve_left hvu
  have hsub : S.filter (beats v ·) ⊂ S.filter (beats u ·) := by
    rw [ssubset_iff_of_subset]
    · refine ⟨v, mem_filter.mpr ⟨hvS, huv'⟩, fun h => ?_⟩
      exact hT.asymm v v (mem_filter.mp h).2 (mem_filter.mp h).2
    · intro w hw
      rw [mem_filter] at hw ⊢
      refine ⟨hw.1, ?_⟩
      have hwu : w ≠ u := by rintro rfl; exact hvu hw.2
      exact (hT.total u w hwu.symm).resolve_right (hno w hw.1 hw.2)
  exact absurd (hv u huS) (not_le.mpr (card_lt_card hsub))

/-- A king of the players beating `x` is a king of the whole tournament. -/
theorem isKing_of_in [DecidableRel beats] (hT : IsTournament beats) {x w : V}
    (hw : IsKingIn beats (univ.filter (beats · x)) w) : IsKing beats w := by
  obtain ⟨hwx, hk⟩ := hw
  have hwx' : beats w x := (mem_filter.mp hwx).2
  refine ⟨mem_univ _, fun u _ huw => ?_⟩
  by_cases hux : u = x
  · exact Or.inl (hux ▸ hwx')
  rcases hT.total u x hux with h | h
  · rcases hk u (mem_filter.mpr ⟨mem_univ _, h⟩) huw with h' | ⟨y, -, h'⟩
    · exact Or.inl h'
    · exact Or.inr ⟨y, mem_univ _, h'⟩
  · exact Or.inr ⟨x, mem_univ _, hwx', h⟩

/-- A player beating everyone else is the only king. -/
theorem source_unique_king (hT : IsTournament beats) {s : V} (hs : ∀ u, u ≠ s → beats s u)
    (v : V) : IsKing beats v ↔ v = s := by
  constructor
  · intro ⟨_, hk⟩
    by_contra hvs
    rcases hk s (mem_univ _) (Ne.symm hvs) with h | ⟨w, -, hvw, hws⟩
    · exact hT.asymm s v (hs v hvs) h
    · have hws' : w ≠ s := fun hw => hT.asymm s v (hs v hvs) (hw ▸ hvw)
      exact hT.asymm s w (hs w hws') hws
  · intro h
    rw [h]
    exact ⟨mem_univ _, fun u _ hu => Or.inl (hs u hu)⟩

/-- If `x` is beaten by someone, then some king beats `x`. -/
lemma exists_king_beating (hT : IsTournament beats) {x : V} (hx : ∃ u, beats u x) :
    ∃ w, IsKing beats w ∧ beats w x := by
  classical
  obtain ⟨u, hu⟩ := hx
  obtain ⟨w, hw⟩ := exists_king hT (univ.filter (beats · x)) ⟨u, mem_filter.mpr ⟨mem_univ _, hu⟩⟩
  exact ⟨w, isKing_of_in hT hw, (mem_filter.mp hw.1).2⟩

/-- **Maurer.** A tournament with no player beating everyone has at least three kings. -/
theorem three_kings [Nonempty V] (hT : IsTournament beats) (hno : ∀ x, ∃ u, beats u x) :
    ∃ a b c, IsKing beats a ∧ IsKing beats b ∧ IsKing beats c ∧ a ≠ b ∧ b ≠ c ∧ a ≠ c := by
  obtain ⟨a, ha, -⟩ := exists_king_beating hT (hno (Classical.arbitrary V))
  obtain ⟨b, hb, hba⟩ := exists_king_beating hT (hno a)
  obtain ⟨c, hc, hcb⟩ := exists_king_beating hT (hno b)
  refine ⟨a, b, c, ha, hb, hc, ?_, ?_, ?_⟩
  · rintro rfl; exact hT.asymm a a hba hba
  · rintro rfl; exact hT.asymm b b hcb hcb
  · rintro rfl; exact hT.asymm b a hba hcb

open Classical in
/-- **No tournament has exactly two kings.** -/
theorem card_kings_ne_two (hT : IsTournament beats) : (univ.filter (IsKing beats)).card ≠ 2 := by
  intro h2
  by_cases hsrc : ∃ s, ∀ u, u ≠ s → beats s u
  · obtain ⟨s, hs⟩ := hsrc
    have : univ.filter (IsKing beats) = {s} := by
      ext v
      simp [source_unique_king hT hs v]
    rw [this, card_singleton] at h2
    omega
  · have hno : ∀ x, ∃ u, beats u x := by
      intro x
      by_contra hx
      simp only [not_exists] at hx
      exact hsrc ⟨x, fun u hu => (hT.total x u hu.symm).resolve_right (hx u)⟩
    have : Nonempty V := by
      obtain ⟨v, -⟩ := card_pos.mp (by omega : 0 < (univ.filter (IsKing beats)).card)
      exact ⟨v⟩
    obtain ⟨a, b, c, ha, hb, hc, hab, hbc, hac⟩ := three_kings hT hno
    have : ({a, b, c} : Finset V) ⊆ univ.filter (IsKing beats) := by
      intro v hv
      simp only [mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl | rfl <;> simpa
    have := card_le_card this
    rw [card_insert_of_notMem (by simp [hab, hac]), card_insert_of_notMem (by simp [hbc]),
      card_singleton] at this
    omega

end TournamentKings
