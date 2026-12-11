/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.Hamiltonian.UnivTower

/-!
# Lemma 15.7 for the amplitudes of the scheduled tower with injected magic states

The fault-path operators of a level of the tower `QHam.jlevelW` are grouped by their bad set at
the level below: a fault at a wait is attributed to the last location before it on its qubit,
and the attributed faults are reduced by `QHam.jbad`. Local boundedness passes from a level to
the level below with two rates: the rate of the ordinary locations is squared, up to a constant,
and the rate of the first locations on the register qubits grows by a multiple of the rate of
the ordinary locations. At the level `0` the waits of the circuit are attributed to its
locations; every location then has at most `N` attributed locations, `N` the size of the level
`0` with its waits, which costs a factor `N` on the doubly exponentially small rate.

The constants are not made explicit: the statements assert that constants exist for which the
bounds hold in every tower.

## Main statements

* `QHam.isLocallyBounded_image_rate`: local boundedness of the images of the fault paths under a
  map of the locations, with a rate for every location.
* `QHam.exists_rates_nextW`: one level.
* `QHam.exists_rates_jpushW`: all the levels, down to the circuit.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Lemma 15.6 (p. 309) and Lemma 15.7 (p. 312), with the counting of Section 14.3.
-/

open Finset

namespace QHam

open CSSTower HTower STower ATower MTower MInj QCoh

section Image

variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] {E : Type*}
  [SeminormedAddCommGroup E] [NormedSpace ℝ E]

-- SKEL unit=g15.univ_rates size=L route=as norm_sum_subset_image_le, a product for every fibre
/-- **Images of locally bounded fault paths, with a rate for every location.** If a weight on
the fault paths of `X` is locally bounded with the rates `ρ ≥ 0`, the weight of the images of the
fault paths under `f : X → Y` is locally bounded with the rate `∏ (1 + ρ a) - 1` over the fibre
of every location. -/
theorem isLocallyBounded_image_rate (f : X → Y) {W : Finset X → E} {ρ : X → ℝ}
    (hρ : ∀ a, 0 ≤ ρ a) (hW : IsLocallyBounded W ρ) :
    IsLocallyBounded (fun Ω : Finset Y => ∑ Φ with Φ.image f = Ω, W Φ)
      fun b => (∏ a with f a = b, (1 + ρ a)) - 1 := by
  sorry

end Image

universe u

-- SKEL unit=g15.univ_rates size=L route=image under wattr with card_fibre_nextW_le, then jbad
/-- **Lemma 15.7 for one level of the scheduled tower with magic states.** There are constants
`a, b ≥ 1` such that, in every tower, if the fault-path operators of the level `n + 1` are
locally bounded with the rate `c` at the ordinary locations and `ω` at the first locations on
the register qubits, with `a c ≤ 1`, the operators grouped at the level `n` are locally bounded
with the rates `a c²` and `(1 + ω) (1 + b c) - 1`. -/
theorem exists_rates_nextW : ∃ a b : ℝ, 1 ≤ a ∧ 1 ≤ b ∧
    ∀ {Out : Type} {A : FCircuit Out} {R : Type} [Fintype R] [DecidableEq R] (M : MagicIn A R)
      {E : Type u} [SeminormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ)
      (Wt : Finset (jlevelW M (n + 1)).B.L → E) {c ω : ℝ}, 0 ≤ c → 0 ≤ ω → a * c ≤ 1 →
      IsLocallyBounded Wt (rate2 (jlevelW M (n + 1)) c ω) →
      IsLocallyBounded
        (fun Ω : Finset (jlevelW M n).B.L =>
          ∑ Φ with jbadW (jlevelW M n) (jtimeW M n) Φ = Ω, Wt Φ)
        (rate2 (jlevelW M n) (a * c ^ 2) ((1 + ω) * (1 + b * c) - 1)) := by
  sorry

-- SKEL unit=g15.univ_rates size=L route=induction on n with exists_rates_nextW, image at level 0
/-- **Lemma 15.7 for the scheduled tower with magic states, concatenated.** There are constants
`a, b ≥ 1` such that, in every tower with `N` locations at the level `0` with its waits, if the
fault-path operators of the level `n` are locally bounded with the rates `c` and `ω ≤ 1`,
`a c ≤ 1` and `N (a c) ^ (2 ^ n) ≤ 1`, the operators grouped by their bad set in the circuit
are locally bounded with the rate `N (a c) ^ (2 ^ n)` at the ordinary locations and
`b (ω + c + N (a c) ^ (2 ^ n))` at the first locations on the register qubits. -/
theorem exists_rates_jpushW : ∃ a b : ℝ, 1 ≤ a ∧ 1 ≤ b ∧
    ∀ {Out : Type} {A : FCircuit Out} {R : Type} [Fintype R] [DecidableEq R] (M : MagicIn A R)
      {E : Type u} [SeminormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ)
      (Wt : Finset (jlevelW M n).B.L → E) {c ω : ℝ}, 0 ≤ c → 0 ≤ ω → ω ≤ 1 → a * c ≤ 1 →
      (Fintype.card (jlevelW M 0).B.L : ℝ) * (a * c) ^ 2 ^ n ≤ 1 →
      IsLocallyBounded Wt (rate2 (jlevelW M n) c ω) →
      IsLocallyBounded (jpushW M n Wt)
        (rate2 (jlevel M 0) ((Fintype.card (jlevelW M 0).B.L : ℝ) * (a * c) ^ 2 ^ n)
          (b * (ω + c + (Fintype.card (jlevelW M 0).B.L : ℝ) * (a * c) ^ 2 ^ n))) := by
  sorry

end QHam
