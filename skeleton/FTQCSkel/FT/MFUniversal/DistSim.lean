/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.MFUniversal.DistCirc
import FTQCSkel.FT.MFUniversal.DistFac
import FTQCSkel.FT.MFUniversal.DistMerge
import FTQCLean.FT.Threshold.ThresholdSurface

/-!
# One round of magic state distillation without measurement is a level reduction (§15.3.1)

Gottesman, Section 13.5 with Section 15.3.1 (pp. 288–291) and Section 14.3: a round of
distillation whose decisions are gates controlled by bits squares the error rate of the magic
states.

For a circuit `X` with classical wires and preparations of magic states, and the circuit
`X.dist` in which every such preparation is a factory (`FTQCSkel.FT.MFUniversal.DistCirc`), a
realization of `X.dist` with block-local faults and coherently ideal locations has the
outcome distribution of such a realization of `X` whose faulty locations are

* the preparations of magic states whose factory has two faulty magic states, or a fault at
  another location;
* the other locations whose segment has a fault.

This is a level reduction in the sense of `LevelReduction`: the rate `q` of the magic states
and `e` of the other locations become `105 q² + 178 e` and `193 e`.

## Main definitions

* `MFGad.LvlT.distBad`, `MFGad.LvlT.distMal`: the bad locations and the malignant sets.
* `MFGad.LvlT.distRed`: the level reduction; `MFGad.dStep`: its action on the two rates.

## Main statements

* `MFGad.LvlT.exists_sim_dist`: the simulation.
* `MFGad.LvlT.profileReduces_dist`, `MFGad.profileReduces_distN`: one round, `k` rounds.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 13.5, Section 15.3.1 (pp. 286–291), Lemma 14.5, Theorem 14.6.
-/

open Finset Matrix

namespace HilbertMB

open HilbertStrip SteaneCh Wire

namespace MFGad

variable {Out : Type} [Fintype Out] [DecidableEq Out]

/-- **The slots of a segment that tolerate one fault**: the fifteen preparations of magic
states of a factory; none for a location that is not the preparation of a magic state. -/
noncomputable def LvlT.tol (X : LvlT Out) (j : Fin (X.n + 2)) : Finset (Fin facK) :=
  if X.isT j = true then tSlots else ∅

/-- **The bad locations of a fault path of the circuit of factories**: the locations whose
segment has a fault outside the preparations of magic states of a factory, or two faulty
preparations of magic states. -/
noncomputable def LvlT.distBad (X : LvlT Out) (F' : Finset (Fin (slotN X.n facK + 2))) :
    Finset (Fin (X.n + 2)) :=
  univ.filter fun j => (∃ s ∉ X.tol j, slotIx X.n facK (j, s) ∈ F') ∨
    2 ≤ #((X.tol j).filter fun s => slotIx X.n facK (j, s) ∈ F')

/-- **The malignant sets of a location**: the single slots of its segment outside the
preparations of magic states of a factory, and the pairs of such preparations. -/
noncomputable def LvlT.distMal (X : LvlT Out) (j : Fin (X.n + 2)) :
    Finset (Finset (Fin (slotN X.n facK + 2))) :=
  ((univ \ X.tol j).image fun s => {slotIx X.n facK (j, s)}) ∪
    ((X.tol j).powersetCard 2).image fun T => T.image fun s => slotIx X.n facK (j, s)

-- SKEL unit=g15.md_sim size=L route=exists_cohReal_merge; halg from listProds_facL through map
/-- **One round of distillation without measurement simulates the circuit** (Gottesman,
Sections 13.5, 15.3.1, in the form of Lemma 14.5): a realization of the circuit of factories
with block-local faults confined to `F'` and coherently ideal locations elsewhere has the
outcome distribution of such a realization of the circuit, with faults confined to the bad
locations of `F'`: a factory with at most one faulty magic state and no other fault is a
coherently ideal preparation of the magic state. -/
theorem LvlT.exists_sim_dist (X : LvlT Out) {F' : Finset (Fin (slotN X.n facK + 2))}
    (r : X.dist.Ws.noisy.Real F') :
    ∃ r0 : X.Ws.noisy.Real (X.distBad F'), X.Ws.noisy.out r0 = X.dist.Ws.noisy.out r := by
  sorry

-- SKEL unit=g15.md_sim size=M route=g j = a faulty slot outside tol j, or two faulty slots of tol j
/-- The bad locations have pairwise disjoint malignant witnesses in the fault path: the
segments of different locations are disjoint. -/
theorem LvlT.exists_disjoint_witness_dist (X : LvlT Out)
    (F' : Finset (Fin (slotN X.n facK + 2))) :
    ∃ g : Fin (X.n + 2) → Finset (Fin (slotN X.n facK + 2)),
      (∀ j ∈ X.distBad F', g j ∈ X.distMal j ∧ g j ⊆ F') ∧
        ∀ j ∈ X.distBad F', ∀ j' ∈ X.distBad F', j ≠ j' → Disjoint (g j) (g j') := by
  sorry

/-- **One round of magic state distillation without measurement as a level reduction**
(Gottesman, Sections 13.5, 15.3.1 with Lemma 14.5 and Procedure 14.1). -/
noncomputable def LvlT.distRed (X : LvlT Out) :
    LevelReduction X.dist.Ws.noisy X.Ws.noisy where
  bad := X.distBad
  malignant := X.distMal
  sim r := X.exists_sim_dist r
  exists_disjoint_witness := X.exists_disjoint_witness_dist

-- SKEL unit=g15.md_sim size=M route=193 singletons, or 178 and C(15,2) = 105 pairs; isT_dist
/-- **The rate of a location after a round of distillation** (Gottesman, Section 13.5,
Theorem 14.6): if the preparations of magic states of the circuit of factories have rates at
most `q` and its other locations rates at most `e`, a preparation of a magic state of the
circuit has the rate at most `105 q² + 178 e` and another location at most `193 e`. -/
theorem LvlT.distRed_rate_le (X : LvlT Out) {p : Fin (slotN X.n facK + 2) → ℝ} {q e : ℝ}
    (hp0 : ∀ x, 0 ≤ p x) (hq : ∀ x, X.dist.isT x = true → p x ≤ q)
    (he : ∀ x, X.dist.isT x = false → p x ≤ e) (j : Fin (X.n + 2)) :
    X.distRed.rate p j ≤ if X.isT j = true then 105 * q ^ 2 + 178 * e else 193 * e := by
  sorry

/-- **The two rates after a round of distillation**: `105 q² + 178 e` for the magic states
(`true`) and `193 e` for the other locations (`false`). -/
def dStep (r : Bool → ℝ) : Bool → ℝ
  | true => 105 * r true ^ 2 + 178 * r false
  | false => 193 * r false

/-- The map of the two rates preserves nonnegative rates. -/
theorem dStep_nonneg {r : Bool → ℝ} (hr : 0 ≤ r) : 0 ≤ dStep r := by
  intro b
  have h1 := hr true
  have h0 := hr false
  simp only [Pi.zero_apply] at h1 h0 ⊢
  cases b
  · exact mul_nonneg (by norm_num) h0
  · exact add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (mul_nonneg (by norm_num) h0)

/-- **One round of magic state distillation without measurement squares the error rate of
the magic states** (Gottesman, Section 13.5 with Section 15.3.1 and Theorem 14.6): adversarial
noise on the circuit of factories with the rate `r true` at the preparations of magic states
and `r false` at the other locations is such noise on the circuit with the rates
`105 (r true)² + 178 r false` and `193 r false`. -/
theorem LvlT.profileReduces_dist (X : LvlT Out) (I : Type*) [Fintype I] {r : Bool → ℝ}
    (hr : 0 ≤ r) :
    ProfileReduces I X.dist.Ws.noisy X.Ws.noisy X.dist.isT X.isT r (dStep r) := by
  refine X.distRed.profileReduces fun j => ?_
  have h := X.distRed_rate_le (p := fun x => r (X.dist.isT x)) (q := r true) (e := r false)
    (fun x => hr _) (fun x hx => by rw [hx]) (fun x hx => by rw [hx]) j
  cases hj : X.isT j <;> simp only [hj, dStep] at h ⊢ <;> exact h

/-- **`k` rounds of magic state distillation without measurement** (Gottesman, Section 13.5
with Section 15.3.1): the two rates are mapped `k` times by `MFGad.dStep`. -/
theorem profileReduces_distN (X : LvlT Out) (I : Type*) [Fintype I] (k : ℕ) {r : Bool → ℝ}
    (hr : 0 ≤ r) :
    ProfileReduces I (distN X k).Ws.noisy X.Ws.noisy (distN X k).isT X.isT r
      (dStep^[k] r) := by
  induction k generalizing r with
  | zero => exact fun ν hν => ⟨ν, rfl, hν⟩
  | succ k ih =>
    intro ν hν
    obtain ⟨ν₁, h1, hr1⟩ := (distN X k).profileReduces_dist I hr ν hν
    obtain ⟨ν₀, h0, hr0⟩ := ih (dStep_nonneg hr) ν₁ hr1
    exact ⟨ν₀, h0.trans h1, by rwa [Function.iterate_succ_apply]⟩

end MFGad

end HilbertMB
