/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.CoherentTruncated

/-!
# Gadgets with a spread under coherent noise: the amplitude form of a spread refinement

Gottesman's single line of qubits (Section 15.2.2, p. 284) moves qubits by plain SWAP gates, and
a faulty SWAP gate damages two qubits of a block: in the fault-path expansion, a location of the
line circuit is attributed to at most two locations of the simulation (its *parents*,
`LineBitTower.SpreadRefinement`). For stochastic faults this is counted in
`LineBitTower.SpreadRefinement.enumerator_refine_le`. This file gives the counting for the
fault-path *operators* of coherent or completely positive noise (Section 15.8.3, eqs.
(15.41)-(15.42) and Claim 15.8): if the operators `W_Φ` of the line circuit are locally bounded
with the rate `q`, the operators `∑_{parents Φ = Ψ} W_Φ` of the simulation are locally bounded
with the rate `B √(2 q) (1 + 2 q) ^ B`, where every location is a parent of at most `B`
locations. The square root is the spread: a set `S` of parents is reached by `⌈|S| / 2⌉` faults.

## Main statements

* `LineCP.spreadRate`: the rate `B √(2 q) (1 + 2 q) ^ B`.
* `LineCP.sum_cover_le`: the weight of the sets of locations covering `S` without a useless
  element.
* `LineCP.norm_sum_superset_parents_le`, `LineCP.isLocallyBounded_parents`: the fault-path
  operators pushed to the parents are locally bounded.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.2.2 (p. 284), Section 16.3 (gadgets with a spread), Section 15.8.3 (Lemma 15.7,
Claim 15.8).
-/

open Finset

namespace LineCP

variable {LocM LocN : Type*} [DecidableEq LocN]

/-- **The rate of the parents of a spread refinement**: `B √(2 q) (1 + 2 q) ^ B`, for locations
of amplitude `q` with at most two parents each, every parent having at most `B` of them. -/
noncomputable def spreadRate (B : ℕ) (q : ℝ) : ℝ :=
  B * Real.sqrt (2 * q) * (1 + 2 * q) ^ B

theorem spreadRate_nonneg (B : ℕ) {q : ℝ} (hq : 0 ≤ q) : 0 ≤ spreadRate B q := by
  unfold spreadRate
  positivity

/-- A set of locations with at most two parents each has at least half as many elements as a set
of parents it covers. -/
theorem card_le_two_mul_of_subset_biUnion {par : LocM → Finset LocN} (h2 : ∀ x, #(par x) ≤ 2)
    {S : Finset LocN} {T : Finset LocM} (h : S ⊆ T.biUnion par) : #S ≤ 2 * #T :=
  calc #S ≤ #(T.biUnion par) := card_le_card h
    _ ≤ ∑ x ∈ T, #(par x) := card_biUnion_le
    _ ≤ ∑ _x ∈ T, 2 := sum_le_sum fun x _ => h2 x
    _ = 2 * #T := by rw [sum_const, smul_eq_mul, mul_comm]

-- SKEL unit=g15.line_amp size=M route=cover = image of a choice f plus a subset of the fibre of S
/-- **The weight of the covers of a set of parents.** Let every location have at most two
parents and every parent at most `B` locations. For `0 ≤ x ≤ 1`, the sets `Υ` of locations whose
parents cover `S` and all of whose elements have a parent in `S` have total weight
`∑ x ^ |Υ| ≤ (B √x (1 + x) ^ B) ^ |S|`. -/
theorem sum_cover_le [Fintype LocM] [DecidableEq LocM] (par : LocM → Finset LocN) {B : ℕ}
    (hB : ∀ l, #(univ.filter fun x => l ∈ par x) ≤ B) (h2 : ∀ x, #(par x) ≤ 2) {x : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (S : Finset LocN) :
    ∑ Υ : Finset LocM with S ⊆ Υ.biUnion par ∧ ∀ y ∈ Υ, (par y ∩ S).Nonempty, x ^ #Υ ≤
      (B * Real.sqrt x * (1 + x) ^ B) ^ #S := by
  sorry

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

-- SKEL unit=g15.line_amp size=M route=hasRep_of_pivot, norm_sum_smul_le, sum_cover_le at 2 q
/-- **Lemma 15.7 for a spread refinement** (Gottesman, Sections 15.2.2 and 16.3 with Claim 15.8).
Let the fault-path operators `W` be locally bounded with the uniform rate `q`, `2 q ≤ 1`, let
every location have at most two parents and every parent at most `B` locations. The sum of `W`
over the fault paths whose parents contain `S` has norm at most `spreadRate B q ^ |S|`. -/
theorem norm_sum_superset_parents_le [Fintype LocM] [DecidableEq LocM]
    (par : LocM → Finset LocN) {B : ℕ}
    (hB : ∀ l, #(univ.filter fun x => l ∈ par x) ≤ B) (h2 : ∀ x, #(par x) ≤ 2)
    {W : Finset LocM → E} {q : ℝ} (hq : 0 ≤ q) (hq1 : 2 * q ≤ 1)
    (hW : IsLocallyBounded W fun _ => q) (S : Finset LocN) :
    ‖∑ Φ with S ⊆ Φ.biUnion par, W Φ‖ ≤ spreadRate B q ^ #S := by
  sorry

/-- **The fault-path operators of the parents are locally bounded** with the rate
`spreadRate B q`: the operators `∑_{parents Φ = Ψ} W_Φ` of a spread refinement. -/
theorem isLocallyBounded_parents [Fintype LocM] [DecidableEq LocM] [Fintype LocN]
    (par : LocM → Finset LocN) {B : ℕ}
    (hB : ∀ l, #(univ.filter fun x => l ∈ par x) ≤ B) (h2 : ∀ x, #(par x) ≤ 2)
    {W : Finset LocM → E} {q : ℝ} (hq : 0 ≤ q) (hq1 : 2 * q ≤ 1)
    (hW : IsLocallyBounded W fun _ => q) :
    IsLocallyBounded
      (NonMarkovianLevel.levelWeight (fun Φ : Finset LocM => Φ.biUnion par) (AddMonoidHom.id E) W)
      fun _ => spreadRate B q :=
  NonMarkovianLevel.isLocallyBounded_levelWeight _ (fun _ => le_rfl) fun S => by
    rw [prod_const]
    exact norm_sum_superset_parents_le par hB h2 hq hq1 hW S

end LineCP
