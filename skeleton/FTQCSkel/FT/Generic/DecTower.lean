/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.Generic.DecSim
import FTQCSkel.FT.ExRec.HilbertMalTower

/-!
# Theorem 14.7 for towers of decoded levels: any `t`, one count per type of exRec

Gottesman's Theorem 14.7: for `l` levels of concatenation of a fault-tolerant protocol, the
threshold can be taken to be the supremum of the `p < 1` with `p > ∑_{r = t + 1}^{A} M_r p ^ r`
for all exRecs, `M_r` the number of minimal malignant sets of `r` locations of the exRec, taken
for the type of exRec that gives the smallest solution. This file proves it for towers of
circuits with measurement and classical feed-forward under block-local CP faults, every level
being a level in decoded coordinates (`HilbertMB.DecSim`) whose good exRecs (at most `t` faults)
are correct, with the semantic minimal malignant sets `DecSim.minMal`, any `t ≥ 1`, and
finitely many types of exRec.

* `toleratesRate_decTower_minMal` (**Theorem 14.7**).
* `statDist_le_decTower_minMal` (eq. (14.57) with the enumerators of eq. (14.61)).
* `toleratesRate_decTower_fam`: the same for any family of sets dominating the malignant sets
  (the criterion `MBSim.famBad`).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Theorem 10.4, Theorem 14.6, Theorem 14.7 (eqs. (14.57), (14.61)).
-/

open Finset

namespace HilbertMB

open HilbertStrip

section Tower

variable {Out : Type} [Fintype Out] [DecidableEq Out] {n : ℕ → ℕ}
  {B Lb M Lk Le Lg : ℕ → Type} [∀ k, Fintype (B k)] [∀ k, DecidableEq (B k)]
  [∀ k, Fintype (Lb k)] [∀ k, DecidableEq (Lb k)]
  [∀ k, Fintype (M k)] [∀ k, DecidableEq (M k)]
  [∀ k, Fintype (Lk k)] [∀ k, DecidableEq (Lk k)] [∀ k, Fintype (Le k)]
  [∀ k, DecidableEq (Le k)] [∀ k, Fintype (Lg k)] [∀ k, DecidableEq (Lg k)]

-- SKEL unit=g14.tg_tower size=M route=toleratesRate_of_lt_fixedThreshold on malLevelReduction
/-- **Theorem 14.7** (Gottesman, p. 273, with Theorem 10.4) **for towers of circuits with
measurement and classical feed-forward under block-local CP faults, with semantic minimal
malignant sets, any `t ≥ 1` and one count per type of exRec.** Let `C k` be circuits laid out in
blocks `Λ k`, each level `C (k + 1)` being an `FT(C k)` in decoded coordinates (`DecSim`) whose
exRecs with at most `t` faults are correct (Theorem 14.1), with exRecs of at most `A` locations.
Let there be finitely many types `i` of exRec with counts `Mc i r`, such that for every location
of every level the number of minimal malignant sets of `r` locations of its exRec is at most
`Mc i r` for one type `i`. Then the tower tolerates every rate `p` below the thresholds of
eq. (14.61) of all the types: the type with the smallest solution governs. -/
theorem toleratesRate_decTower_minMal (C : ∀ k, CMCircuit (n k) (B k → Lb k) (M k) Out)
    (Λ : ∀ k, Layout (n k) (B k) (Lk k))
    (D : ∀ k, DecSim (C (k + 1)) (Λ (k + 1)).blk (C k) (Λ k) (Le k) (Lg k)) {t : ℕ} (ht : 1 ≤ t)
    (hc : ∀ k, (D k).CorrectBy
      (DagExRec.Wiring.countBad (Le := Le k) (Lg := fun _ => Lg k) t))
    {ι : Type*} [Finite ι] [Nonempty ι] (Mc : ι → ℕ → ℝ) (hM : ∀ i r, 0 ≤ Mc i r) {A : ℕ}
    (hA : ∀ k j, #((Λ k).W.exRec (Le := Le k) (Lg := fun _ => Lg k) j fun _ => false) ≤ A)
    (htype : ∀ k j, ∃ i, ∀ r,
      (#(((D k).minMal t j).filter fun U => #U = r) : ℝ) ≤ Mc i r)
    (I : Type*) [Fintype I] {p : ℝ} (hp0 : 0 ≤ p)
    (hp : ∀ i, p < MalignantEnumerator.fixedThreshold (Mc i) t A) :
    ToleratesRate I (fun k => (C k).noisyViewAny (Λ k).blk) p := by
  sorry

-- SKEL unit=g14.tg_tower size=M route=statDist_out_ideal_le_of_levelReduces, c = θ / p ^ t
/-- **The accuracy of the level `l`** (Gottesman, Theorem 14.7, eq. (14.57) with the enumerators
of eq. (14.61)): in the setting of `toleratesRate_decTower_minMal`, for any `t`, if at the rate
`p > 0` the polynomial of eq. (14.61) of every type is at most `θ p` with `θ ≤ 1`, noise of rate
at most `p` on the level `l` gives an outcome distribution within
`T p θ ^ (∑_{j < l} (t + 1) ^ j)` of the ideal one, `T` the number of locations of `C 0`. -/
theorem statDist_le_decTower_minMal (C : ∀ k, CMCircuit (n k) (B k → Lb k) (M k) Out)
    (Λ : ∀ k, Layout (n k) (B k) (Lk k))
    (D : ∀ k, DecSim (C (k + 1)) (Λ (k + 1)).blk (C k) (Λ k) (Le k) (Lg k)) {t : ℕ}
    (hc : ∀ k, (D k).CorrectBy
      (DagExRec.Wiring.countBad (Le := Le k) (Lg := fun _ => Lg k) t))
    {ι : Type*} (Mc : ι → ℕ → ℝ) {A : ℕ}
    (hA : ∀ k j, #((Λ k).W.exRec (Le := Le k) (Lg := fun _ => Lg k) j fun _ => false) ≤ A)
    (htype : ∀ k j, ∃ i, ∀ r,
      (#(((D k).minMal t j).filter fun U => #U = r) : ℝ) ≤ Mc i r)
    {I : Type*} [Fintype I] {p θ : ℝ} (hp0 : 0 < p) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hθ : ∀ i, MalignantEnumerator.poly (Mc i) t A p ≤ θ * p) (l : ℕ)
    (ν : AdvNoise ((C l).noisyViewAny (Λ l).blk) I) (hν : ∀ L, ν.rate L ≤ p) :
    statDist ν.out (C 0).ideal ≤
      (n 0 + 2 : ℕ) * (p * θ ^ ∑ j ∈ range l, (t + 1) ^ j) := by
  sorry

-- SKEL unit=g14.tg_tower size=S route=toleratesRate_of_lt_fixedThreshold on levelReductionBy
omit [∀ k, Fintype (Lk k)] [∀ k, Fintype (Le k)] [∀ k, Fintype (Lg k)] in
/-- **Theorem 14.7 for a family of sets dominating the malignant sets**: as
`toleratesRate_decTower_minMal`, Procedure 14.1 being run with the criterion "the faults of the
exRec contain a member of the family `mal k j`", whose good exRecs are correct; every member has
more than `t` locations and the enumerators of the families are bounded by the polynomials of
finitely many types. -/
theorem toleratesRate_decTower_fam (C : ∀ k, CMCircuit (n k) (B k → Lb k) (M k) Out)
    (Λ : ∀ k, Layout (n k) (B k) (Lk k))
    (D : ∀ k, DecSim (C (k + 1)) (Λ (k + 1)).blk (C k) (Λ k) (Le k) (Lg k))
    (mal : ∀ k, Fin (n k + 2) → Finset (Finset (Site (n k) (Lk k) (Le k) (Lg k))))
    (hc : ∀ k, (D k).CorrectBy (MBSim.famBad (mal k)))
    {ι : Type*} [Finite ι] [Nonempty ι] (Mc : ι → ℕ → ℝ) (hM : ∀ i r, 0 ≤ Mc i r) {t A : ℕ}
    (ht : 1 ≤ t) (hmal : ∀ k j, ∀ S ∈ mal k j, t + 1 ≤ #S)
    (htype : ∀ k j, ∃ i, ∀ q, 0 ≤ q →
      ∑ S ∈ mal k j, q ^ #S ≤ MalignantEnumerator.poly (Mc i) t A q)
    (I : Type*) [Fintype I] {p : ℝ} (hp0 : 0 ≤ p)
    (hp : ∀ i, p < MalignantEnumerator.fixedThreshold (Mc i) t A) :
    ToleratesRate I (fun k => (C k).noisyViewAny (Λ k).blk) p := by
  sorry

end Tower

end HilbertMB
