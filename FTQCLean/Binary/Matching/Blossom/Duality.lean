/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.Matching.Blossom.Termination

/-!
# Strong duality for maximum-weight matching on general graphs

`Edmonds.isMaxWeight_of_slack` says that feasible vertex weights and weights on odd vertex sets
in complementary slackness with a matching certify that it has maximum weight. Algorithm 17.6
always ends in such a certificate (`Edmonds.Blossom.exists_laminar_certificate`). This file
draws the conclusions for *every* maximum-weight matching: the maximum weight equals the minimum
of the dual objective `∑ xᵥ + ∑ z_B ⌊|B| / 2⌋` (Edmonds' theorem, in the form of the
Cunningham–Marsh formula), and a matching has maximum weight if and only if it has a certificate.

The argument is that of linear programming. The certificate of the algorithm has an objective
equal to the maximum weight, and a matching whose weight equals the objective of a feasible dual
leaves no slack in the weak duality inequality `Edmonds.weight_le_objective`.

## Main results

* `Edmonds.exists_optimal_dual`: **existence of an optimal dual solution.** For every loopless
  graph and rational weights there are feasible dual variables, all listed sets of odd size,
  whose objective equals the weight of some matching.
* `Edmonds.oddSet_strong_duality`: the maximum weight of a matching equals the minimum dual
  objective.
* `Edmonds.slack_of_optimal`, `Edmonds.exists_slack_of_isMaxWeight`,
  `Edmonds.isMaxWeight_iff_exists_slack`: **the converse of the certificate theorem.** A matching
  has maximum weight if and only if some feasible dual (with odd sets) is in complementary
  slackness with it; moreover every optimal dual is in complementary slackness with every
  maximum-weight matching.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World*, 2026 draft,
§17.2.2 (the certificate after Algorithm 17.6, Eqs. (17.6)–(17.9)).
-/

namespace Edmonds

open Finset

variable {V : Type*} [DecidableEq V] [Fintype V] {E : Finset (Sym2 V)}

/-- **Existence of an optimal dual solution (Edmonds' theorem).** For every loopless graph and
rational edge weights there are dual variables, feasible in the sense of Eq. (17.7) with odd-set
terms and with every listed set of odd size, whose objective equals the weight of a matching. -/
theorem exists_optimal_dual (hE : Loopless E) (w : Sym2 V → ℚ) :
    ∃ d : Dual V, d.Feasible E w ∧ (∀ B ∈ d.sets, Odd B.card) ∧
      ∃ M, IsMatching E M ∧ weight w M = d.objective := by
  obtain ⟨M, d, hM, hd, hs, hodd, -⟩ := Blossom.exists_laminar_certificate (w := w) hE
  exact ⟨d, hd, hodd, M, hM.1, weight_eq_objective hM.1 hd hs⟩

/-- **Strong duality with odd-set constraints.** The maximum weight of a matching equals the
minimum of `∑ xᵥ + ∑ z_B ⌊|B| / 2⌋` over feasible dual variables, and the minimum is attained
with odd sets. -/
theorem oddSet_strong_duality (hE : Loopless E) (w : Sym2 V → ℚ) :
    ∃ (M : Finset (Sym2 V)) (d : Dual V), IsMaxWeight E w M ∧ d.Feasible E w ∧
      (∀ B ∈ d.sets, Odd B.card) ∧ weight w M = d.objective ∧
      ∀ d' : Dual V, d'.Feasible E w → d.objective ≤ d'.objective := by
  obtain ⟨d, hd, hodd, M, hM, heq⟩ := exists_optimal_dual hE w
  exact ⟨M, d, ⟨hM, fun M' hM' => heq ▸ weight_le_objective hE hM' hd⟩, hd, hodd, heq,
    fun d' hd' => heq ▸ weight_le_objective hE hM hd'⟩

/-- **Complementary slackness for every optimum.** A matching and feasible dual variables
with equal weight and objective are in complementary slackness. -/
theorem slack_of_optimal (hE : Loopless E) {w : Sym2 V → ℚ} {M : Finset (Sym2 V)}
    (hM : IsMatching E M) {d : Dual V} (hd : d.Feasible E w) (heq : weight w M = d.objective) :
    d.Slack w M := by
  have h1 : ∀ e ∈ M, 0 ≤ d.load e - w e := fun e he => by linarith [hd.cover e (hM.subset he)]
  have h2 : ∀ v ∈ univ \ cover M, 0 ≤ d.x v := fun v _ => hd.x_nonneg v
  have h3 : ∀ B ∈ d.sets, 0 ≤ d.z B * (((B.card / 2 : ℕ) : ℚ) - (inside M B).card) := by
    intro B hB
    refine mul_nonneg (hd.z_nonneg B hB) ?_
    have : ((inside M B).card : ℚ) ≤ ((B.card / 2 : ℕ) : ℚ) := by
      exact_mod_cast card_inside_le hE hM B
    linarith
  have hsplit := sum_sdiff (f := d.x) (subset_univ (cover M))
  have hload := sum_load hM d
  have hzero : (∑ e ∈ M, (d.load e - w e) + ∑ v ∈ univ \ cover M, d.x v) +
      ∑ B ∈ d.sets, d.z B * (((B.card / 2 : ℕ) : ℚ) - (inside M B).card) = 0 := by
    simp only [sum_sub_distrib, mul_sub]
    unfold weight at heq
    unfold Dual.objective at heq
    linarith
  rw [add_eq_zero_iff_of_nonneg (add_nonneg (sum_nonneg h1) (sum_nonneg h2)) (sum_nonneg h3),
    add_eq_zero_iff_of_nonneg (sum_nonneg h1) (sum_nonneg h2)] at hzero
  obtain ⟨⟨hz1, hz2⟩, hz3⟩ := hzero
  refine ⟨fun e he => ?_, fun v hv => ?_, fun B hB hzB => ?_⟩
  · have := (sum_eq_zero_iff_of_nonneg h1).mp hz1 e he
    linarith
  · exact (sum_eq_zero_iff_of_nonneg h2).mp hz2 v (mem_sdiff.mpr ⟨mem_univ _, hv⟩)
  · have h := (sum_eq_zero_iff_of_nonneg h3).mp hz3 B hB
    rcases mul_eq_zero.mp h with h | h
    · exact absurd h hzB.ne'
    · have : ((inside M B).card : ℚ) = ((B.card / 2 : ℕ) : ℚ) := by linarith
      exact_mod_cast this

omit [Fintype V] in
/-- **Converse of the certificate theorem.** Every maximum-weight matching is in complementary
slackness with some feasible dual whose listed sets all have odd size. Together with
`Edmonds.isMaxWeight_of_slack` this is the full optimality criterion behind Algorithm 17.6. -/
theorem exists_slack_of_isMaxWeight [Finite V] (hE : Loopless E) {w : Sym2 V → ℚ}
    {M : Finset (Sym2 V)} (hM : IsMaxWeight E w M) :
    ∃ d : Dual V, d.Feasible E w ∧ (∀ B ∈ d.sets, Odd B.card) ∧ d.Slack w M := by
  have := Fintype.ofFinite V
  obtain ⟨d, hd, hodd, M₀, hM₀, heq⟩ := exists_optimal_dual hE w
  have hw : weight w M = d.objective :=
    le_antisymm (weight_le_objective hE hM.1 hd) (heq ▸ hM.2 M₀ hM₀)
  exact ⟨d, hd, hodd, slack_of_optimal hE hM.1 hd hw⟩

omit [Fintype V] in
/-- **Optimality criterion.** A matching has maximum weight if and only if some feasible dual
with odd sets is in complementary slackness with it. -/
theorem isMaxWeight_iff_exists_slack [Finite V] (hE : Loopless E) {w : Sym2 V → ℚ}
    {M : Finset (Sym2 V)} :
    IsMaxWeight E w M ↔
      IsMatching E M ∧ ∃ d : Dual V, d.Feasible E w ∧ (∀ B ∈ d.sets, Odd B.card) ∧
        d.Slack w M := by
  constructor
  · intro hM
    exact ⟨hM.1, exists_slack_of_isMaxWeight hE hM⟩
  · rintro ⟨hM, d, hd, -, hs⟩
    exact isMaxWeight_of_slack hE hM hd hs

/-- The triangle with unit weights, which has no vertex-only certificate
(`Edmonds.triangle_no_vertex_certificate`), has an odd-set certificate for each of its
maximum-weight matchings. -/
theorem triangle_exists_slack {M : Finset (Sym2 (Fin 3))}
    (hM : IsMaxWeight triangle (fun _ => (1 : ℚ)) M) :
    ∃ d : Dual (Fin 3), d.Feasible triangle (fun _ => 1) ∧ (∀ B ∈ d.sets, Odd B.card) ∧
      d.Slack (fun _ => 1) M :=
  exists_slack_of_isMaxWeight triangle_loopless hM

end Edmonds
