/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.LineCP5.FactoryCirc
/-!
# The amplitude of the bad slots after rounds of distillation

Gottesman, Section 13.4 with Section 15.8.3. A round of distillation with at most thirty inputs
is bad when more than one of its inputs is bad. If the operators of the sets of bad raw inputs
are locally bounded with the rate `ω`, the operators of the sets of bad slots of the consumer
after `r` rounds are locally bounded with the rate `facRate r ω`, where one round maps the
rate `x` to `∑_{j ≥ 2} C(30, j) (j - 1) x^j ≤ 2700 x²`: the rate decreases doubly
exponentially in `r` below the threshold `ω ≤ 1/5400`.

## Main statements

* `BS5Fac.isLocallyBounded_sumBad`: local boundedness of the bad slots, in the presence of
  other locations whose faults are kept as they are.
* `BS5Fac.facRate_le`: `facRate r ω ≤ (1/2700) (1/2)^(2^r)` for `ω ≤ 1/5400`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 13.4, Section 15.8.3 (eq. (15.67)).
-/

open Finset
open BS5Tower (cellBad cellRate isLocallyBounded_cellBad)

set_option synthInstance.maxSize 1024

namespace BS5Fac

/-- **The rate of a bad round** with `n` inputs of rate `x`:
`∑_{2 ≤ j ≤ n} C(n, j) (j - 1) x^j`. -/
def cellPoly (n : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ (range (n + 1)).filter (1 < ·), (n.choose j : ℝ) * ((j - 1 : ℕ) : ℝ) * x ^ j

/-- **The rate of a bad slot of the consumer after `r` rounds**, from the rate `ω` of a bad raw
input. -/
def facRate : ℕ → ℝ → ℝ
  | 0, ω => ω
  | r + 1, ω => cellPoly 30 (facRate r ω)

theorem cellPoly_nonneg (n : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ cellPoly n x :=
  sum_nonneg fun _ _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (pow_nonneg hx _)

theorem facRate_nonneg : ∀ (r : ℕ) {ω : ℝ}, 0 ≤ ω → 0 ≤ facRate r ω
  | 0, _, h => h
  | r + 1, _, h => cellPoly_nonneg 30 (facRate_nonneg r h)

-- SKEL unit=g15.lf_rate size=M route=cellPoly 30 x ≤ 2700 x ^ 2 for x ≤ 1/5400; induction on r
/-- **Below the threshold the rate decreases doubly exponentially**: for `ω ≤ 1/5400`,
`facRate r ω ≤ (1/2700) (1/2)^(2^r)`. -/
theorem facRate_le (r : ℕ) {ω : ℝ} (h0 : 0 ≤ ω) (hω : ω ≤ 1 / 5400) :
    facRate r ω ≤ 1 / 2700 * (1 / 2) ^ 2 ^ r := by
  sorry

-- SKEL unit=g15.lf_rate size=M route=group the subsets by their cardinality; C(N, j) ≤ C(n, j)
/-- The amplitude of a cell of at most `n` locations of rate `x`, more than one of which is
faulty, is at most `cellPoly n x`. -/
theorem cellRate_const_le {L Cell : Type} (cell : Cell → Finset L) {n : ℕ} {x : ℝ}
    (hx : 0 ≤ x) (c : Cell) (hc : #(cell c) ≤ n) :
    cellRate cell (fun _ => 1) (fun _ => x) c ≤ cellPoly n x := by
  sorry

variable {Out : Type}

/-- **The bad slots of the consumer and the other faulty locations**: a set of raw inputs and
other locations is sent to the bad slots of the consumer (`FCirc.badR`) and the same other
locations. -/
noncomputable def sumBad (r : ℕ) (F : FCirc Out) {P : Type}
    (Ω : Finset ((FCirc.rounds r F).S ⊕ P)) : Finset (F.S ⊕ P) :=
  (FCirc.badR r F Ω.toLeft).disjSum Ω.toRight

-- SKEL unit=g15.lf_rate size=L route=induction on r, F general; isLocallyBounded_cellBad on S ⊕ P
/-- **The bad slots after `r` rounds are locally bounded** (Gottesman, Section 13.4, with the
counting of eq. (15.67)). If the operators of the sets of raw inputs and other locations are
locally bounded with the rate `ω` on the raw inputs and `ρ` on the other locations, the
operators of the sets of bad slots of the consumer and other locations are locally bounded
with the rate `facRate r ω` on the slots and `ρ` on the other locations. -/
theorem isLocallyBounded_sumBad (r : ℕ) (F : FCirc Out) {P : Type} [Fintype P] [DecidableEq P]
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {ω : ℝ} (hω : 0 ≤ ω) {ρ : P → ℝ}
    (hρ : ∀ p, 0 ≤ ρ p) {W : Finset ((FCirc.rounds r F).S ⊕ P) → E}
    (hW : IsLocallyBounded W (Sum.elim (fun _ => ω) ρ)) :
    IsLocallyBounded (fun Ω' => ∑ Ω with sumBad r F Ω = Ω', W Ω)
      (Sum.elim (fun _ => facRate r ω) ρ) := by
  sorry

end BS5Fac
