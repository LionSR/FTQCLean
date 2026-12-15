/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.HGPSingleShotCount

/-!
# A menu of towers on the clock

In the basic model of Gottesman (`arXiv:1310.2984v3`, line 95 of the source) every location
takes one time step. The clock of `FTQCLean/FT/HGPSingleShotProtocol.lean` runs a family of
towers, each on its schedule from its start inside its window (`SingleShotSpace.clockTimeline`,
`SingleShotSpace.clockLayout`). A protocol whose gate slots choose their correction pair from a
menu (`FTQCLean/FT/HGPSingleShotTowerMenu.lean`) has up to two candidate towers per slot: the own
tower of the slot and an alternate. The source prepares "up to two ancilla preparations" per
logical location (line 655; line 597 for the `π/8` gate), and ancillas for upcoming gates may be
prepared in parallel (lines 511 and 515).

The towers are indexed by a finite type `ι` with a slot map `slot : ι → Fin M` sending each tower
to the protocol step that prepares its pair. Every tower of step `c` ends at the step end

`stepEnd Pt slot t = (slot t + 1) · Pt`,

the first time step of the protocol step in which its pair is injected; all towers of one step
run in parallel, in the same window of the last `L` time steps of the step. The windows of
distinct steps are disjoint (`SingleShotSpace.pairwise_stepWindow`), so at every time step only
the towers of one step are alive, and the width of the towers is at most the largest number of
qubits of the towers of one step (`FTQCLean.Timeline.width_sigma_le_sup_fibre`).

## Main definitions

* `SingleShotSpace.stepEnd`.

## Main statements

* `FTQCLean.Timeline.width_sigma_le_sup_fibre`: the width of pieces grouped into disjoint
  windows is at most the largest number of qubits of one group.
* `SingleShotSpace.le_stepEnd`: a window of length at most a protocol step fits before the step
  end.
-/

open Finset

namespace FTQCLean.Timeline

variable {ι γ : Type*} [Fintype ι] [Fintype γ] [DecidableEq γ] {P : ι → Type*}
  [∀ i, Fintype (P i)]

/-- **Grouped reuse, counted in qubits**: if the pieces are grouped by `g`, every qubit of the
piece `i` lives inside the time window `[a (g i), b (g i)]` of its group, and the windows of
distinct groups are disjoint, then the width of the union is at most the largest number of qubits
of the pieces of one group. The pieces of one group may be alive together (Gottesman
`arXiv:1310.2984v3`, lines 511 and 515: ancillas for upcoming gates prepared in parallel). With
`g` injective this is sequential reuse (`FTQCLean.Timeline.width_sigma_le_sup_card`). -/
theorem width_sigma_le_sup_fibre (g : ι → γ) (τ : ∀ i, Timeline (P i)) {a b : γ → ℕ}
    (hwin : ∀ i q, a (g i) ≤ (τ i).birth q ∧ (τ i).death q ≤ b (g i))
    (hdisj : Pairwise fun c c' => b c < a c' ∨ b c' < a c) (D : ℕ) :
    (sigma τ).width D ≤ univ.sup fun c => ∑ i with g i = c, Fintype.card (P i) := by
  refine (sigma τ).width_le_iff.2 fun t _ => ?_
  rw [card_alive_sigma]
  by_cases hne : ∃ i, ((τ i).alive t).Nonempty
  · obtain ⟨i, q, hq⟩ := hne
    have hi : a (g i) ≤ t ∧ t ≤ b (g i) := by
      have := (τ i).mem_alive.1 hq
      exact ⟨(hwin i q).1.trans this.1, this.2.trans (hwin i q).2⟩
    rw [← sum_filter_of_ne (p := fun j => g j = g i) fun j _ hj => ?_]
    · exact (sum_le_sum fun j _ => card_le_univ _).trans
        (le_sup (f := fun c => ∑ j with g j = c, Fintype.card (P j)) (mem_univ (g i)))
    · obtain ⟨q', hq'⟩ := card_pos.1 (Nat.pos_of_ne_zero hj)
      have := (τ j).mem_alive.1 hq'
      have hj' : a (g j) ≤ t ∧ t ≤ b (g j) :=
        ⟨(hwin j q').1.trans this.1, this.2.trans (hwin j q').2⟩
      by_contra hji
      rcases hdisj hji with h | h <;> omega
  · push Not at hne
    rw [sum_eq_zero fun i _ => by rw [card_eq_zero]; exact hne i]
    exact Nat.zero_le _

end FTQCLean.Timeline

namespace SingleShotSpace

variable {ι : Type*} {M : ℕ}

/-- **The end of the protocol step of a tower**: tower `t` belongs to the protocol step `slot t`
of length `Pt` and ends at the first time step `(slot t + 1) Pt` of the next protocol step, in
which its pair is injected. -/
def stepEnd (Pt : ℕ) (slot : ι → Fin M) (t : ι) : ℕ := ((slot t : ℕ) + 1) * Pt

/-- A window of length at most a protocol step fits before the step end. -/
theorem le_stepEnd {Pt L : ℕ} (hL : L ≤ Pt) (slot : ι → Fin M) (t : ι) :
    L ≤ stepEnd Pt slot t :=
  hL.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

end SingleShotSpace
