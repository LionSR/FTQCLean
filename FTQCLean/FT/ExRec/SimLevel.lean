/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.LayoutFaults
import FTQCLean.FT.Gadget.GenericThreshold

/-!
# One level of a tower of simulations, for any noise (Section 14.3)

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 14.3: the locations of
the circuit `C'` of a level are locations of the simulation `FT(C)` of the circuit `C` of the level
below. A rule in the manner of Procedure 14.1 declares locations of `C` bad for a fault path of
`FT(C)`, and every realization of the noisy `C'` has the outcome distribution of a realization of
the noisy `C` with faults at the bad locations only (Lemma 14.5). Theorem 14.6 follows for every
such level, whatever the circuits, the noise and the rule are.

So the towers of circuits of unitary gates, of channels, with a classical memory, with fragile
locations and without measurement use one notion of level, `HilbertMB.SimLevel`; they differ in the
noisy circuits (`NoisyCircuit`) and in the rule (`HilbertMB.BadRule`).

## Main definitions

* `HilbertMB.BadRule`: a rule for the bad locations with the malignant sets of every location;
  `HilbertMB.BadRule.count` is Procedure 14.1 with at least `t + 1` faults,
  `HilbertMB.BadRule.byCriterion` Procedure 14.1 with any criterion.
* `HilbertMB.SimLevel`: one level of a tower.
* `HilbertMB.SimLevel.levelReduction`: its level reduction.

## Main statements

* `HilbertMB.SimLevel.levelReduces`: Theorem 14.6 with eq. (14.49) for the rule `BadRule.count`.
* `HilbertMB.SimLevel.toleratesRate`, `HilbertMB.SimLevel.statDist_le`: Theorems 10.4 and 14.7 for
  a tower of such levels.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Theorem 10.4, Definitions 14.2–14.4, 14.7, Procedure 14.1, Lemma 14.5,
Theorems 14.6, 14.7, eqs. (14.49), (14.50), (14.57).
-/

open Finset

namespace HilbertMB

/-! ### Rules for the bad locations -/

/-- **A rule for the bad locations of a circuit** with the wiring `W` (Gottesman, Procedure 14.1
and Definition 14.7): the locations declared bad for a fault path of `FT(C)`, and the malignant
sets of every location, sets of locations of its extended rectangle, such that the bad locations
of a fault path have pairwise disjoint malignant sets in it. -/
structure BadRule {n : ℕ} {Lk : Type} [Fintype Lk] (W : DagExRec.Wiring (Fin (n + 2)) Lk)
    (Le Lg : Type) [Fintype Le] [Fintype Lg] where
  /-- The bad locations of a fault path. -/
  bad : Finset (Site n Lk Le Lg) → Finset (Fin (n + 2))
  /-- The malignant sets of a location. -/
  mal : Fin (n + 2) → Finset (Finset (Site n Lk Le Lg))
  /-- The malignant sets of a location lie in its extended rectangle. -/
  mal_subset : ∀ j, ∀ S ∈ mal j, S ⊆ W.exRec (Le := Le) (Lg := fun _ => Lg) j fun _ => false
  /-- The bad locations of a fault path have pairwise disjoint malignant sets in it. -/
  exists_disjoint_witness : ∀ Φ, ∃ g : Fin (n + 2) → Finset (Site n Lk Le Lg),
    (∀ j ∈ bad Φ, g j ∈ mal j ∧ g j ⊆ Φ) ∧
      ∀ j ∈ bad Φ, ∀ j' ∈ bad Φ, j ≠ j' → Disjoint (g j) (g j')

namespace BadRule

variable {n : ℕ} {Lk Le Lg : Type} [Fintype Lk] [Fintype Le] [Fintype Lg]
  (W : DagExRec.Wiring (Fin (n + 2)) Lk)

/-- **Procedure 14.1 for at most `t` faults** (Gottesman, Definition 14.4): a location is bad when
its truncated extended rectangle has at least `t + 1` faults; its malignant sets are the sets of
`t + 1` locations of its extended rectangle. -/
def count (t : ℕ) (Le Lg : Type) [Fintype Le] [Fintype Lg] : BadRule W Le Lg where
  bad := W.badBy (DagExRec.Wiring.countBad (Le := Le) (Lg := fun _ => Lg) t)
  mal j := (W.exRec j fun _ => false).powersetCard (t + 1)
  mal_subset _ _ hS := (mem_powersetCard.1 hS).1
  exists_disjoint_witness := W.exists_disjoint_witness_full

open Classical in
/-- **Procedure 14.1 with the criterion `Bad`** (Gottesman, Section 14.4.1): if every set of faults
of an extended rectangle that satisfies the criterion contains a member of the family `fam j`, the
malignant sets of `j` are the members of its family in its extended rectangle. -/
noncomputable def byCriterion
    (Bad : Fin (n + 2) → (Lk → Bool) → Finset (Site n Lk Le Lg) → Prop)
    [∀ j cut S, Decidable (Bad j cut S)] (fam : Fin (n + 2) → Finset (Finset (Site n Lk Le Lg)))
    (hfam : ∀ j cut S, Bad j cut S → ∃ U ∈ fam j, U ⊆ S) : BadRule W Le Lg where
  bad := W.badBy Bad
  mal j := (fam j).filter fun S => S ⊆ W.exRec j fun _ => false
  mal_subset _ _ hS := (mem_filter.1 hS).2
  exists_disjoint_witness Φ := by
    obtain ⟨g, hg, hd⟩ := W.exists_disjoint_witnessBy hfam Φ
    exact ⟨g, fun j hj => ⟨mem_filter.2 ⟨(hg j hj).1, fun x hx => W.mem_exRec.2
      (W.inExRec_mono (mem_filter.1 ((hg j hj).2 hx)).2)⟩,
      (hg j hj).2.trans (W.faultsIn_subset _ _ _)⟩, hd⟩

variable {W} in
/-- The malignant sets of the rule with a criterion are members of the family. -/
theorem mem_of_mem_mal_byCriterion
    {Bad : Fin (n + 2) → (Lk → Bool) → Finset (Site n Lk Le Lg) → Prop}
    [∀ j cut S, Decidable (Bad j cut S)] {fam : Fin (n + 2) → Finset (Finset (Site n Lk Le Lg))}
    {hfam : ∀ j cut S, Bad j cut S → ∃ U ∈ fam j, U ⊆ S} {j : Fin (n + 2)}
    {S : Finset (Site n Lk Le Lg)} (hS : S ∈ (byCriterion W Bad fam hfam).mal j) : S ∈ fam j := by
  simp only [byCriterion, mem_filter] at hS
  exact hS.1

end BadRule

/-- The part of a fault path over a set `S` of images of its locations is mapped onto `S`. -/
theorem map_filter_mem_of_subset {L K : Type*} [DecidableEq K] (e : L ↪ K) {F : Finset L}
    {S : Finset K} (hS : S ⊆ F.map e) : (F.filter fun x => e x ∈ S).map e = S := by
  ext y
  simp only [mem_map, mem_filter]
  constructor
  · rintro ⟨x, ⟨-, hx⟩, rfl⟩
    exact hx
  · intro hy
    obtain ⟨x, hx, rfl⟩ := mem_map.1 (hS hy)
    exact ⟨x, ⟨hx, hy⟩, rfl⟩

/-! ### One level -/

/-- **One level of a tower of simulations** (Gottesman, Section 14.3 and Definition 10.5): the
locations of the noisy circuit `N₁` are locations of a simulation `FT(C)` with the wiring of `C`
(`e`, injective), and every realization of `N₁` with faults confined to `F'` has the outcome
distribution of a realization of the noisy circuit `N₀` with faults confined to the locations of `C`
that the rule `R` declares bad for `F'` (Lemma 14.5). -/
structure SimLevel {Loc₁ Out : Type*} [Fintype Out] {n : ℕ} {Lk Le Lg : Type} [Fintype Lk]
    [Fintype Le] [Fintype Lg] {W : DagExRec.Wiring (Fin (n + 2)) Lk} (N₁ : NoisyCircuit Loc₁ Out)
    (N₀ : NoisyCircuit (Fin (n + 2)) Out) (R : BadRule W Le Lg) where
  /-- The location of `FT(C)` of each location of `N₁`. -/
  e : Loc₁ ↪ Site n Lk Le Lg
  /-- Lemma 14.5: the faults of `N₁` are simulated by faults at the bad locations. -/
  sim : ∀ {F' : Finset Loc₁} (r : N₁.Real F'),
    ∃ r0 : N₀.Real (R.bad (F'.map e)), N₀.out r0 = N₁.out r

namespace SimLevel

variable {Loc₁ Out : Type*} [Fintype Out] {n : ℕ} {Lk Le Lg : Type} [Fintype Lk] [Fintype Le]
  [Fintype Lg] {W : DagExRec.Wiring (Fin (n + 2)) Lk} {N₁ : NoisyCircuit Loc₁ Out}
  {N₀ : NoisyCircuit (Fin (n + 2)) Out}

section Rule

variable {R : BadRule W Le Lg} (H : SimLevel N₁ N₀ R)

/-- The locations of the level in the extended rectangle of the location `j` of `C`. -/
noncomputable def exRecPre (j : Fin (n + 2)) : Finset Loc₁ :=
  (W.exRec (Le := Le) (Lg := fun _ => Lg) j fun _ => false).preimage H.e H.e.injective.injOn

/-- Membership in the extended rectangle of `j`. -/
theorem mem_exRecPre {j : Fin (n + 2)} {x : Loc₁} :
    x ∈ H.exRecPre j ↔ H.e x ∈ W.exRec (Le := Le) (Lg := fun _ => Lg) j fun _ => false :=
  mem_preimage

/-- The extended rectangle of `j` has at most as many locations of the level as locations of
`FT(C)`. -/
theorem card_exRecPre_le (j : Fin (n + 2)) :
    #(H.exRecPre j) ≤ #(W.exRec (Le := Le) (Lg := fun _ => Lg) j fun _ => false) :=
  card_le_card_of_injOn H.e (fun _ hx => H.mem_exRecPre.1 hx) H.e.injective.injOn

/-- The malignant sets of `j` as sets of locations of the level: the sets whose image in `FT(C)` is
malignant for `j`. -/
noncomputable def malPre (j : Fin (n + 2)) : Finset (Finset Loc₁) :=
  (R.mal j).preimage (Finset.map H.e) (map_injective H.e).injOn

/-- Membership in the malignant sets of `j`. -/
theorem mem_malPre {j : Fin (n + 2)} {S : Finset Loc₁} : S ∈ H.malPre j ↔ S.map H.e ∈ R.mal j :=
  mem_preimage

/-- The malignant sets of `j` lie in its extended rectangle. -/
theorem subset_exRecPre_of_mem_malPre {j : Fin (n + 2)} {S : Finset Loc₁} (hS : S ∈ H.malPre j) :
    S ⊆ H.exRecPre j := fun _ hx =>
  H.mem_exRecPre.2 (R.mal_subset j _ (H.mem_malPre.1 hS) (mem_map_of_mem _ hx))

open Classical in
/-- **The level reduction of one level of a tower** (Gottesman, Lemma 14.5, Theorem 14.6,
Procedure 14.1). -/
noncomputable def levelReduction : LevelReduction N₁ N₀ where
  bad F' := R.bad (F'.map H.e)
  malignant := H.malPre
  sim r := H.sim r
  exists_disjoint_witness F' := by
    obtain ⟨g, hg, hd⟩ := R.exists_disjoint_witness (F'.map H.e)
    refine ⟨fun j => F'.filter fun x => H.e x ∈ g j, fun j hj => ⟨?_, filter_subset _ _⟩,
      fun j hj j' hj' hne => disjoint_left.2 fun x hx hx' =>
        disjoint_left.1 (hd j hj j' hj' hne) (mem_filter.1 hx).2 (mem_filter.1 hx').2⟩
    rw [mem_malPre, map_filter_mem_of_subset H.e (hg j hj).2]
    exact (hg j hj).1

end Rule

variable {t : ℕ} (H : SimLevel N₁ N₀ (BadRule.count W t Le Lg))

/-- The malignant sets of `j` are sets of `t + 1` locations of its extended rectangle. -/
theorem malignant_subset (j : Fin (n + 2)) :
    H.levelReduction.malignant j ⊆ (H.exRecPre j).powersetCard (t + 1) := fun S hS => by
  have h := (mem_powersetCard.1 (H.mem_malPre.1 hS)).2
  rw [card_map] at h
  exact mem_powersetCard.2 ⟨H.subset_exRecPre_of_mem_malPre hS, h⟩

include H in
/-- **One level of the threshold theorem** (Gottesman, Theorem 14.6, eq. (14.49)): if the extended
rectangles have at most `A` locations, noise of rate `q` on the level is simulated by noise of rate
`C(A, t + 1) q ^ (t + 1)` on the level below. -/
theorem levelReduces [Finite Loc₁] [DecidableEq Loc₁] {A : ℕ}
    (hA : ∀ j, #(W.exRec (Le := Le) (Lg := fun _ => Lg) j fun _ => false) ≤ A)
    (I : Type*) [Fintype I] {q : ℝ} (hq : 0 ≤ q) :
    LevelReduces I N₁ N₀ q (A.choose (t + 1) * q ^ (t + 1)) :=
  H.levelReduction.levelReduces_choose H.exRecPre H.malignant_subset
    (fun j => (H.card_exRecPre_le j).trans (hA j)) hq

end SimLevel

/-! ### The tower -/

namespace SimLevel

variable {Out : Type*} [Fintype Out] {n : ℕ → ℕ} {Lk Le Lg : ℕ → Type} [∀ k, Fintype (Lk k)]
  [∀ k, Fintype (Le k)] [∀ k, Fintype (Lg k)] {W : ∀ k, DagExRec.Wiring (Fin (n k + 2)) (Lk k)}
  {N : ∀ k, NoisyCircuit (Fin (n k + 2)) Out} {t : ℕ}
  (H : ∀ k, SimLevel (N (k + 1)) (N k) (BadRule.count (W k) t (Le k) (Lg k)))

include H

/-- **Theorem 10.4 for a tower of simulations, from one-level data** (Gottesman, Theorem 10.4 with
Theorem 14.7 and eq. (14.50)): if every level simulates the level below for at most `t ≥ 1` faults
per extended rectangle, with extended rectangles of at most `A ≥ t + 1` locations, the tower
tolerates every rate below `A.choose (t + 1) ^ (-1 / t)`. -/
theorem toleratesRate (ht : t ≠ 0) {A : ℕ} (hAt : t + 1 ≤ A)
    (hA : ∀ k j, #((W k).exRec (Le := Le k) (Lg := fun _ => Lg k) j fun _ => false) ≤ A)
    (I : Type*) [Fintype I] {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p < thresholdRate (A.choose (t + 1)) t) : ToleratesRate I N p :=
  toleratesRate_of_lt_thresholdRate _ (fun k => (H k).levelReduction) ht hAt
    (fun k => (H k).exRecPre) (fun k => (H k).malignant_subset)
    (fun k j => ((H k).card_exRecPre_le j).trans (hA k j)) hp0 hp

/-- **The accuracy of the level `l`** of a tower of simulations below the threshold (Gottesman,
Theorem 14.7, eq. (14.57)). -/
theorem statDist_le (ht : t ≠ 0) {A : ℕ} (hAt : t + 1 ≤ A)
    (hA : ∀ k j, #((W k).exRec (Le := Le k) (Lg := fun _ => Lg k) j fun _ => false) ≤ A)
    {I : Type*} [Fintype I] {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p ≤ thresholdRate (A.choose (t + 1)) t) (l : ℕ) (ν : AdvNoise (N l) I)
    (hν : ∀ L, ν.rate L ≤ p) :
    statDist ν.out (N 0).ideal ≤ (n 0 + 2 : ℕ) *
      (thresholdRate (A.choose (t + 1)) t * (p / thresholdRate (A.choose (t + 1)) t) ^
        ((t + 1) ^ l)) := by
  have h := statDist_le_thresholdRate_pow_of_exRecs N (fun k => (H k).levelReduction) ht hAt
    (fun k => (H k).exRecPre) (fun k => (H k).malignant_subset)
    (fun k j => ((H k).card_exRecPre_le j).trans (hA k j)) hp0 hp l ν hν
  rwa [Fintype.card_fin] at h

end SimLevel

end HilbertMB
