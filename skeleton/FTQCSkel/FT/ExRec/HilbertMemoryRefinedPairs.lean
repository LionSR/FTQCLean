/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.HilbertMemoryInjLevel

/-!
# The malignant sets of a level of the memory-model tower: no `t + 1` faults in a trailing EC

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Theorem 14.7 and eq. (14.61)
(p. 273), Procedure 14.1, Lemma 14.5 and Section 14.4.1.

Theorem 14.7 counts the *minimal malignant sets* `M_r` of an exRec. The level reduction of the
memory-model tower (`HilbertMB.CMLevelF.levelReduction`) takes as malignant sets of a location
all sets of `t + 1` non-fragile locations of its exRec, `C(A, t + 1)` of them. This file removes
the sets that lie in one trailing EC gadget: if `t + 1` faults lie in the EC on an output link
`k` of `j`, the next location `cons k` is bad, so Procedure 14.1 cuts this EC from the exRec
of `j` and the faults are not charged to `j`. This is the refinement `CSSTower.refinedPairs`
of the Clifford tower, carried over to the memory model with injections. For the Steane levels
of `HilbertMB.MemTower.QSpec.cmLevelF` the count drops from `C(1363, 2) = 928203` to
`C(1363, 2) - 2 C(226, 2) = 877353`.

## Main definitions

* `HilbertMB.CMLevelF.ecPre`: the locations of the level above at the EC gadget of a link.
* `HilbertMB.CMLevelF.refPairs`, `HilbertMB.CMLevelF.refMal`: the refined malignant sets.
* `HilbertMB.CMLevelF.levelReductionRef`: the level reduction with the refined malignant sets.

## Main statements

* `HilbertMB.CMLevelF.exists_disjoint_witness_ref`: Procedure 14.1 with the refined sets.
* `HilbertMB.CMLevelF.profileReduces_ref`: one level maps the two rates by `fragStep c N t`,
  `c` the number of refined sets.
* `HilbertMB.MemTower.QSpec.card_refPairs_le`, `HilbertMB.MemTower.QSpec.profileReduces_ref`:
  for the Steane levels, `c = 877353`.

## Remarks on the book

**Scope restriction (malignant sets):** the refined sets are a syntactic over-count of the
minimal malignant sets of Theorem 14.7: every set of `t + 1` faults of the exRec outside one
trailing EC is counted, whether or not it makes the exRec incorrect. The semantic count (the
sets that defeat the decoder, as `CSSTower.SemanticMalignantCount` does for Pauli faults of the
Clifford tower) is not available here: the faults are block-local CP maps, and the correctness
of the rectangles of the memory model (`QSpec.rectsOKI`) is proved only from the count of
faults, not from their type.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Theorem 14.7 and eq. (14.61) (pp. 272–273), Procedure 14.1, Section 14.4.1.
-/

open Finset

namespace HilbertMB

open HilbertStrip

section Level

variable {Out : Type} [Fintype Out] [DecidableEq Out]
  {n : ℕ} {B Lb M : Type} [Fintype B] [DecidableEq B] [Fintype Lb] [DecidableEq Lb] [Fintype M]
  [DecidableEq M] {Lk Le Lg : Type} [Fintype Lk] [DecidableEq Lk] [Fintype Le] [DecidableEq Le]
  [Fintype Lg] [DecidableEq Lg]

namespace CMLevelF

variable {n' : ℕ} {B' Lb' M' : Type} [Fintype B'] [DecidableEq B'] [Fintype Lb'] [DecidableEq Lb']
  [Fintype M'] [DecidableEq M'] {C' : CMCircuit n' (B' → Lb') M' Out}
  {blk' : Fin (n' + 2) → Finset B'} {C : CMCircuit n (B → Lb) M Out} {Λ : Layout n B Lk}
  {t : ℕ}

/-- The locations of `C'` at the EC gadget of the link `k` of `C`. -/
def ecPre (H : CMLevelF C' blk' C Λ t Le Lg) (k : Lk) : Finset (Fin (n' + 2)) :=
  univ.filter fun x => ∃ a, H.e x = DagExRec.Site.ec (Lg := fun _ => Lg) k a

/-- **The refined sets of `t + 1` faults of a location** (Theorem 14.7, Section 14.4.1): the
sets of `t + 1` non-fragile locations of the exRec of `j` that do not lie in the EC gadget of
one output link of `j`. -/
def refPairs (H : CMLevelF C' blk' C Λ t Le Lg) (j : Fin (n + 2)) :
    Finset (Finset (Fin (n' + 2))) :=
  ((H.exRecPre j \ H.fragPre j).powersetCard (t + 1)).filter fun S =>
    ∀ k, Λ.W.prod k = j → ¬ S ⊆ H.ecPre k

/-- **The refined malignant sets of a location**: the refined sets of `t + 1` faults and the
singletons of its fragile locations. -/
def refMal (H : CMLevelF C' blk' C Λ t Le Lg) (j : Fin (n + 2)) :
    Finset (Finset (Fin (n' + 2))) :=
  H.refPairs j ∪ (H.fragPre j).image fun x => {x}

omit [Fintype Out] in
/-- The refined malignant sets are malignant sets of the level reduction `levelReduction`. -/
theorem refMal_subset_malignant (H : CMLevelF C' blk' C Λ t Le Lg) (j : Fin (n + 2)) :
    H.refMal j ⊆ H.malignant j :=
  union_subset_union (filter_subset _ _) subset_rfl

omit [Fintype Out] in
-- SKEL unit=g14.u147_refined size=M route=as exists_disjoint_witness, truncated witnesses
/-- **The bad locations have pairwise disjoint refined witnesses in the fault path**
(Procedure 14.1 with fragile locations, Section 14.4.1): as `exists_disjoint_witness`, with
witnesses of `t + 1` faults never inside one trailing EC gadget. -/
theorem exists_disjoint_witness_ref (H : CMLevelF C' blk' C Λ t Le Lg)
    (F' : Finset (Fin (n' + 2))) :
    ∃ g : Fin (n + 2) → Finset (Fin (n' + 2)),
      (∀ j ∈ Λ.W.badBy (DagExRec.Wiring.countBad (Le := Le) (Lg := fun _ => Lg) t)
          (F'.map H.e) ∪ fragBad H.e H.frag F', g j ∈ H.refMal j ∧ g j ⊆ F') ∧
        ∀ j ∈ Λ.W.badBy (DagExRec.Wiring.countBad (Le := Le) (Lg := fun _ => Lg) t)
            (F'.map H.e) ∪ fragBad H.e H.frag F',
          ∀ j' ∈ Λ.W.badBy (DagExRec.Wiring.countBad (Le := Le) (Lg := fun _ => Lg) t)
              (F'.map H.e) ∪ fragBad H.e H.frag F', j ≠ j' → Disjoint (g j) (g j') := by
  sorry

/-- **The level reduction with the refined malignant sets** (Gottesman, Lemma 14.5,
Theorem 14.6, Procedure 14.1, Theorem 14.7). -/
noncomputable def levelReductionRef (H : CMLevelF C' blk' C Λ t Le Lg) :
    LevelReduction (C'.noisyViewAny blk') (C.noisyViewAny Λ.blk) where
  bad F' := Λ.W.badBy (DagExRec.Wiring.countBad (Le := Le) (Lg := fun _ => Lg) t)
    (F'.map H.e) ∪ fragBad H.e H.frag F'
  malignant := H.refMal
  sim r := H.sim r
  exists_disjoint_witness := H.exists_disjoint_witness_ref

-- SKEL unit=g14.u147_refined size=M route=as rate_le and profileReduces, count hc
/-- **One level maps the two rates by `fragStep`, refined count** (Theorem 14.6 with two kinds
of location, Theorem 14.7): as `profileReduces`, with the number `C(A, t + 1)` of sets of
`t + 1` faults replaced by a bound `c` of the number of refined sets. -/
theorem profileReduces_ref (H : CMLevelF C' blk' C Λ t Le Lg) {c N : ℕ}
    (hc : ∀ j, #(H.refPairs j) ≤ c) (kind' : Fin (n' + 2) → Bool) (kind : Fin (n + 2) → Bool)
    (hfrag : ∀ j, kind j = false → H.frag j = ∅)
    (hord : ∀ j, ∀ x ∈ H.exRecPre j, x ∉ H.fragPre j → kind' x = false)
    (hone : ∀ j, #((H.fragPre j).filter fun x => kind' x = true) ≤ 1)
    (hN : ∀ j, #((H.fragPre j).filter fun x => kind' x = false) ≤ N)
    (I : Type*) [Fintype I] {r : Bool → ℝ} (hr : 0 ≤ r) :
    ProfileReduces I (C'.noisyViewAny blk') (C.noisyViewAny Λ.blk) kind' kind r
      (fragStep c N t r) := by
  sorry

end CMLevelF

end Level

namespace MemTower

namespace QSpec

variable {Q : Type} [Fintype Q] [DecidableEq Q] {n : ℕ} {Out : Type} (A : QSpec Q n Out)
  [Nonempty Q] [Fintype Out] [DecidableEq Out]

-- SKEL unit=g14.u147_refined size=M route=inject by siteE; C(G+e₁+e₂,2)-C(e₁,2)-C(e₂,2)
/-- **The refined count of the Steane levels**: at most
`C(1363, 2) - 2 C(226, 2) = 877353` refined pairs per location; a location has at most two
input and two output links (`Layout.deg_le_blk`), the EC gadget of a link has `226` locations
and the gadget of a location `459`. -/
theorem card_refPairs_le (j : Fin (n + 2)) : #(A.cmLevelF.refPairs j) ≤ 877353 := by
  sorry

/-- **One Steane level maps the two rates by `fragStep 877353 20 1`** (Theorem 14.6 with
injections, Theorem 14.7 with the refined malignant pairs). -/
theorem profileReduces_ref (I : Type*) [Fintype I] {r : Bool → ℝ} (hr : 0 ≤ r) :
    ProfileReduces I (A.compile.circuit.noisyViewAny A.compile.blk)
      (A.circuit.noisyViewAny A.layout.blk) A.compile.injKind A.injKind r
      (fragStep (877353 : ℕ) (20 : ℕ) 1 r) :=
  A.cmLevelF.profileReduces_ref A.card_refPairs_le A.compile.injKind A.injKind
    (fun _ hj => A.cmLevelF_frag_eq_empty hj) (fun _ _ hx hxf => A.cmLevelF_ord hx hxf)
    A.card_fragPre_inj_le A.card_fragPre_ord_le I hr

end QSpec

end MemTower

end HilbertMB
