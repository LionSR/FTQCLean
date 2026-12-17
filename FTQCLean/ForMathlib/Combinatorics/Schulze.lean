/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Logic.Relation
import Mathlib.Order.WellFounded
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Preorder.Finite

/-!
# The Schulze (beatpath) method

Let `N x y` be the number of voters preferring `x` to `y`, valued in any linear order. The
*winning-votes* digraph has an edge `x → y` of strength `N x y` when `N x y > N y x`. The
strength of a path is its weakest edge, and `p x y` is the strength of the strongest path from
`x` to `y`. Schulze ranks `x` above `y` when `p x y > p y x`.

Strongest paths need not be computed: `p x y ≥ t` iff `y` is reachable from `x` along edges of
strength at least `t` (`Reach N t x y`). So `x` beats `y` iff some threshold `t` lets `x` reach
`y` but not `y` reach `x` (`Beats`).

* `Schulze.beats_trans`, `Schulze.beats_irrefl`: Schulze's theorem, `Beats` is a strict partial
  order.
* `Schulze.exists_winner`: with finitely many candidates some candidate is beaten by nobody.
* `Schulze.condorcet_winner`: a Condorcet winner beats every other candidate, so it is the
  unique Schulze winner (`Schulze.winner_eq_condorcet`).
* `Schulze.condorcet_loser`: a Condorcet loser is beaten by every other candidate.

## References

* M. Schulze, *A new monotonic, clone-independent, reversal symmetric, and
  Condorcet-consistent single-winner election method*, Soc. Choice Welf. 36 (2011).
-/

namespace Schulze

variable {α β : Type*} [LinearOrder β] (N : α → α → β)

/-- An edge of the winning-votes digraph of strength at least `t`. -/
def Edge (t : β) (x y : α) : Prop := N y x < N x y ∧ t ≤ N x y

/-- `y` is reachable from `x` by a nonempty path of edges of strength at least `t`. -/
def Reach (t : β) : α → α → Prop := Relation.TransGen (Edge N t)

/-- Schulze's beatpath relation. -/
def Beats (x y : α) : Prop := ∃ t, Reach N t x y ∧ ¬ Reach N t y x

variable {N}

theorem reach_anti {s t : β} (hst : s ≤ t) {x y : α} (h : Reach N t x y) : Reach N s x y :=
  Relation.TransGen.mono (r := Edge N t) (p := Edge N s)
    (fun _ _ he => ⟨he.1, hst.trans he.2⟩) x y h

theorem reach_trans {t : β} {x y z : α} (h₁ : Reach N t x y) (h₂ : Reach N t y z) :
    Reach N t x z := Relation.TransGen.trans h₁ h₂

/-- **Schulze's theorem**: the beatpath relation is transitive. -/
theorem beats_trans {x y z : α} (h₁ : Beats N x y) (h₂ : Beats N y z) : Beats N x z := by
  obtain ⟨s, hxy, hyx⟩ := h₁
  obtain ⟨t, hyz, hzy⟩ := h₂
  refine ⟨min s t, reach_trans (reach_anti (min_le_left _ _) hxy)
    (reach_anti (min_le_right _ _) hyz), fun hzx => ?_⟩
  rcases le_total s t with hst | hts
  · rw [min_eq_left hst] at hzx
    exact hyx (reach_trans (reach_anti hst hyz) hzx)
  · rw [min_eq_right hts] at hzx
    exact hzy (reach_trans hzx (reach_anti hts hxy))

theorem beats_irrefl (x : α) : ¬ Beats N x x := fun ⟨_, h, h'⟩ => h' h

theorem beats_asymm {x y : α} (h : Beats N x y) : ¬ Beats N y x := fun h' =>
  beats_irrefl x (beats_trans h h')

/-- **A Schulze winner exists.** -/
theorem exists_winner [Finite α] [Nonempty α] : ∃ w : α, ∀ x, ¬ Beats N x w := by
  by_contra h
  push Not at h
  choose f hf using h
  -- iterating `f` gives an infinite `Beats`-chain, impossible in a finite type
  have hwf : WellFounded (Beats N) := by
    have : IsStrictOrder α (Beats N) :=
      { irrefl := beats_irrefl, trans := fun _ _ _ => beats_trans }
    exact Finite.wellFounded_of_trans_of_irrefl _
  obtain ⟨w⟩ := ‹Nonempty α›
  obtain ⟨m, -, hm⟩ := hwf.has_min Set.univ ⟨w, trivial⟩
  exact hm (f m) trivial (hf m)

/-- An edge into `y` exists only if some candidate beats `y` pairwise. -/
theorem reach_into {t : β} {x y : α} (h : Reach N t x y) : ∃ z, N y z < N z y := by
  induction h with
  | single he => exact ⟨_, he.1⟩
  | tail _ he _ => exact ⟨_, he.1⟩

/-- An edge out of `x` exists only if `x` beats some candidate pairwise. -/
theorem reach_out {t : β} {x y : α} (h : Reach N t x y) : ∃ z, N z x < N x z := by
  induction h using Relation.TransGen.head_induction_on with
  | single he => exact ⟨_, he.1⟩
  | head he _ _ => exact ⟨_, he.1⟩

/-- **Condorcet consistency.** A Condorcet winner beats every other candidate. -/
theorem condorcet_winner {a : α} (ha : ∀ x, x ≠ a → N x a < N a x) {x : α} (hx : x ≠ a) :
    Beats N a x := by
  refine ⟨N a x, Relation.TransGen.single ⟨ha x hx, le_rfl⟩, fun h => ?_⟩
  obtain ⟨z, hz⟩ := reach_into h
  have hza : z ≠ a := by rintro rfl; exact lt_irrefl _ hz
  exact lt_asymm hz (ha z hza)

/-- A Condorcet winner is the only candidate beaten by nobody. -/
theorem winner_eq_condorcet {a w : α} (ha : ∀ x, x ≠ a → N x a < N a x)
    (hw : ∀ x, ¬ Beats N x w) : w = a := by
  by_contra h
  exact hw a (condorcet_winner ha h)

/-- **Condorcet loser.** A candidate losing every pairwise contest is beaten by everybody. -/
theorem condorcet_loser {c : α} (hc : ∀ x, x ≠ c → N c x < N x c) {x : α} (hx : x ≠ c) :
    Beats N x c := by
  refine ⟨N x c, Relation.TransGen.single ⟨hc x hx, le_rfl⟩, fun h => ?_⟩
  obtain ⟨z, hz⟩ := reach_out h
  have hzc : z ≠ c := by rintro rfl; exact lt_irrefl _ hz
  exact lt_asymm hz (hc z hzc)

/-- A Condorcet loser never wins when there is another candidate. -/
theorem condorcet_loser_not_winner {c x : α} (hc : ∀ x, x ≠ c → N c x < N x c) (hx : x ≠ c) :
    ¬ ∀ y, ¬ Beats N y c := fun h => h x (condorcet_loser hc hx)

end Schulze
