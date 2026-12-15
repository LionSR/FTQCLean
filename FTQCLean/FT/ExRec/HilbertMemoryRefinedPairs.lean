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
* `HilbertMB.CMLevelF.card_refPairs_le_choose`: the refined sets are at most the sets of
  `t + 1` locations of an exRec less those inside one trailing EC gadget.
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
/-- Membership in the refined sets of `t + 1` faults of `j`. -/
theorem mem_refPairs (H : CMLevelF C' blk' C Λ t Le Lg) {j : Fin (n + 2)}
    {S : Finset (Fin (n' + 2))} :
    S ∈ H.refPairs j ↔ S ∈ (H.exRecPre j \ H.fragPre j).powersetCard (t + 1) ∧
      ∀ k, Λ.W.prod k = j → ¬ S ⊆ H.ecPre k :=
  mem_filter

omit [Fintype Out] in
/-- The refined malignant sets are malignant sets of the level reduction `levelReduction`. -/
theorem refMal_subset_malignant (H : CMLevelF C' blk' C Λ t Le Lg) (j : Fin (n + 2)) :
    H.refMal j ⊆ H.malignant j :=
  union_subset_union (filter_subset _ _) subset_rfl

omit [Fintype Out] in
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
  classical
  set T := Λ.W.badBy (DagExRec.Wiring.countBad (Le := Le) (Lg := fun _ => Lg) t) (F'.map H.e)
  obtain ⟨g0, hg0, hd0⟩ := Λ.W.exists_disjoint_witness (Le := Le) (Lg := fun _ => Lg)
    (t := t) (F'.map H.e) (T := T) subset_rfl
  let g : Fin (n + 2) → Finset (Fin (n' + 2)) := fun j =>
    if h : ∃ x ∈ F', x ∈ H.fragPre j then {h.choose} else F'.filter fun x => H.e x ∈ g0 j
  have hbad : ∀ j ∈ T ∪ fragBad H.e H.frag F', ¬ (∃ x ∈ F', x ∈ H.fragPre j) → j ∈ T :=
    fun j hj h => (mem_union.1 hj).resolve_right fun hf => h ((H.mem_fragBad_iff F' j).1 hf)
  have hmap : ∀ j ∈ T, (F'.filter fun x => H.e x ∈ g0 j).map H.e = g0 j := by
    intro j hj
    ext y
    simp only [mem_map, mem_filter]
    constructor
    · rintro ⟨x, ⟨-, hx⟩, rfl⟩
      exact hx
    · intro hy
      obtain ⟨x, hx, rfl⟩ := mem_map.1 ((hg0 j hj).2 hy)
      exact ⟨x, ⟨hx, hy⟩, rfl⟩
  have hG : ∀ j ∈ T, (F'.filter fun x => H.e x ∈ g0 j) ∈ (H.exRecPre j).powersetCard (t + 1) ∧
      ∀ k, Λ.W.prod k = j → ¬ (F'.filter fun x => H.e x ∈ g0 j) ⊆ H.ecPre k := by
    intro j hj
    obtain ⟨hsub, hcard⟩ := mem_powersetCard.1 (hg0 j hj).1
    have hc : #(F'.filter fun x => H.e x ∈ g0 j) = t + 1 := by
      rw [← card_map H.e, hmap j hj, hcard]
    refine ⟨mem_powersetCard.2 ⟨fun x hx => mem_filter.2 ⟨mem_univ _,
      Λ.W.exRec_anti (fun _ h => absurd h (by simp)) (hsub (mem_filter.1 hx).2)⟩, hc⟩,
      fun k hk hS => ?_⟩
    obtain ⟨x, hx⟩ : (F'.filter fun x => H.e x ∈ g0 j).Nonempty := card_pos.1 (by omega)
    obtain ⟨a, ha⟩ := (mem_filter.1 (hS hx)).2
    have hin := Λ.W.mem_exRec.1 (hsub (mem_filter.1 hx).2)
    rw [ha, DagExRec.Wiring.inExRec_ec] at hin
    rcases hin with hc' | ⟨-, hcut⟩
    · have := Λ.W.rk_lt k
      rw [hk, hc'] at this
      exact lt_irrefl _ this
    · have hbadk : Λ.W.cons k ∈ T := by
        refine Λ.W.mem_bad_iff.2 ?_
        rw [← hcard]
        refine card_le_card fun y hy => ?_
        obtain ⟨z, hz, rfl⟩ := mem_map.1 ((hg0 j hj).2 hy)
        obtain ⟨b, hb⟩ := (mem_filter.1 (hS (mem_filter.2 ⟨hz, hy⟩))).2
        refine mem_filter.2 ⟨mem_map_of_mem _ hz, ?_⟩
        rw [hb, DagExRec.Wiring.inExRec_ec]
        exact Or.inl rfl
      rw [decide_eq_true ⟨hk, hbadk⟩] at hcut
      exact Bool.noConfusion hcut
  have hsub : ∀ j ∈ T ∪ fragBad H.e H.frag F', g j ⊆ H.exRecPre j := by
    intro j hj
    by_cases h : ∃ x ∈ F', x ∈ H.fragPre j
    · simp only [g, dite_eq_left h, singleton_subset_iff]
      exact H.fragPre_subset_exRecPre j h.choose_spec.2
    · simp only [g, dite_eq_right h]
      exact (mem_powersetCard.1 (hG j (hbad j hj h)).1).1
  refine ⟨g, fun j hj => ?_, fun j hj j' hj' hne => ?_⟩
  · by_cases h : ∃ x ∈ F', x ∈ H.fragPre j
    · simp only [g, dite_eq_left h, singleton_subset_iff]
      exact ⟨mem_union_right _ (mem_image_of_mem _ h.choose_spec.2), h.choose_spec.1⟩
    · simp only [g, dite_eq_right h]
      refine ⟨mem_union_left _ (H.mem_refPairs.2 ⟨?_, (hG j (hbad j hj h)).2⟩),
        filter_subset _ _⟩
      obtain ⟨hs, hc⟩ := mem_powersetCard.1 (hG j (hbad j hj h)).1
      refine mem_powersetCard.2 ⟨fun x hx => mem_sdiff.2 ⟨hs hx, fun hf => h ?_⟩, hc⟩
      exact ⟨x, (mem_filter.1 hx).1, hf⟩
  · rw [disjoint_left]
    intro x hx hx'
    by_cases h : ∃ x ∈ F', x ∈ H.fragPre j
    · simp only [g, dite_eq_left h, mem_singleton] at hx
      subst hx
      exact hne (H.eq_of_mem_fragPre_of_mem_exRecPre h.choose_spec.2 (hsub j' hj' hx')).symm
    by_cases h' : ∃ x ∈ F', x ∈ H.fragPre j'
    · simp only [g, dite_eq_left h', mem_singleton] at hx'
      subst hx'
      exact hne (H.eq_of_mem_fragPre_of_mem_exRecPre h'.choose_spec.2 (hsub j hj hx))
    simp only [g, dite_eq_right h, dite_eq_right h', mem_filter] at hx hx'
    exact disjoint_left.1 (hd0 j (hbad j hj h) j' (hbad j' hj' h') hne) hx.2 hx'.2

/-- **The level reduction with the refined malignant sets** (Gottesman, Lemma 14.5,
Theorem 14.6, Procedure 14.1, Theorem 14.7). -/
noncomputable def levelReductionRef (H : CMLevelF C' blk' C Λ t Le Lg) :
    LevelReduction (C'.noisyViewAny blk') (C.noisyViewAny Λ.blk) where
  bad F' := Λ.W.badBy (DagExRec.Wiring.countBad (Le := Le) (Lg := fun _ => Lg) t)
    (F'.map H.e) ∪ fragBad H.e H.frag F'
  malignant := H.refMal
  sim r := H.sim r
  exists_disjoint_witness := H.exists_disjoint_witness_ref

/-- **The rate of a simulated location, refined count** (Gottesman, Theorems 14.6, 14.7): at
most `c q ^ (t + 1)` plus the rates of its fragile locations, `c` a bound of the number of refined
sets of `j` and `q` a bound of the rates of the non-fragile locations of its exRec. -/
theorem rate_le_ref (H : CMLevelF C' blk' C Λ t Le Lg) {c : ℕ} {j : Fin (n + 2)}
    (hc : #(H.refPairs j) ≤ c) {p : Fin (n' + 2) → ℝ} {q : ℝ} (hp0 : ∀ x, 0 ≤ p x)
    (hq0 : 0 ≤ q) (hq : ∀ x ∈ H.exRecPre j, x ∉ H.fragPre j → p x ≤ q) :
    H.levelReductionRef.rate p j ≤ c * q ^ (t + 1) + ∑ x ∈ H.fragPre j, p x := by
  classical
  set P := H.refPairs j
  set Q := (H.fragPre j).image fun x => ({x} : Finset (Fin (n' + 2)))
  have hnn : ∀ S : Finset (Fin (n' + 2)), 0 ≤ ∏ x ∈ S, p x := fun S => prod_nonneg fun x _ => hp0 x
  have hsplit : H.levelReductionRef.rate p j ≤
      (∑ S ∈ P, ∏ x ∈ S, p x) + ∑ S ∈ Q, ∏ x ∈ S, p x := by
    have h := sum_union_inter (s₁ := P) (s₂ := Q) (f := fun S => ∏ x ∈ S, p x)
    have h0 : 0 ≤ ∑ S ∈ P ∩ Q, ∏ x ∈ S, p x := sum_nonneg fun S _ => hnn S
    change ∑ S ∈ P ∪ Q, ∏ x ∈ S, p x ≤ _
    linarith
  have hP : ∑ S ∈ P, ∏ x ∈ S, p x ≤ c * q ^ (t + 1) := by
    calc ∑ S ∈ P, ∏ x ∈ S, p x ≤ ∑ _S ∈ P, q ^ (t + 1) := by
          refine sum_le_sum fun S hS => ?_
          obtain ⟨hS, hc⟩ := mem_powersetCard.1 (H.mem_refPairs.1 hS).1
          rw [← hc, ← prod_const]
          refine prod_le_prod₀ (fun x _ => hp0 x) fun x hx => ?_
          obtain ⟨h1, h2⟩ := mem_sdiff.1 (hS hx)
          exact hq x h1 h2
      _ = #P * q ^ (t + 1) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ c * q ^ (t + 1) := by gcongr
  have hQ : ∑ S ∈ Q, ∏ x ∈ S, p x = ∑ x ∈ H.fragPre j, p x := by
    rw [sum_image fun x _ y _ h => singleton_injective h]
    simp only [prod_singleton]
  linarith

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
  classical
  refine H.levelReductionRef.profileReduces fun j => ?_
  refine (H.rate_le_ref (hc j) (fun x => hr _) (hr false) fun x hx hx' => by
    rw [hord j x hx hx']).trans ?_
  cases hk : kind j
  · simp [fragPre, hfrag j hk, fragStep]
  · rw [← sum_filter_add_sum_filter_not (H.fragPre j) fun x => kind' x = true]
    have h1 : ∑ x ∈ (H.fragPre j).filter (fun x => kind' x = true), r (kind' x) ≤ r true := by
      calc _ = ∑ _x ∈ (H.fragPre j).filter (fun x => kind' x = true), r true :=
            sum_congr rfl fun x hx => by rw [(mem_filter.1 hx).2]
        _ = #((H.fragPre j).filter fun x => kind' x = true) * r true := by
            rw [sum_const, nsmul_eq_mul]
        _ ≤ 1 * r true := by gcongr; exacts [hr true, by exact_mod_cast hone j]
        _ = r true := one_mul _
    have h2 : ∑ x ∈ (H.fragPre j).filter (fun x => ¬ kind' x = true), r (kind' x) ≤
        N * r false := by
      calc _ = ∑ _x ∈ (H.fragPre j).filter (fun x => ¬ kind' x = true), r false :=
            sum_congr rfl fun x hx => by
              rw [Bool.eq_false_iff.2 (mem_filter.1 hx).2]
        _ = #((H.fragPre j).filter fun x => ¬ kind' x = true) * r false := by
            rw [sum_const, nsmul_eq_mul]
        _ ≤ N * r false := by
            gcongr
            · exact hr false
            · simpa using hN j
    simp only [fragStep]
    linarith

omit [Fintype Out] in
/-- **The number of refined sets** (Theorem 14.7, Section 14.4.1): at most the number of sets of
`t + 1` locations of the untruncated exRec of `j`, less those inside the EC gadget of one output
link of `j`. -/
theorem card_refPairs_le_choose (H : CMLevelF C' blk' C Λ t Le Lg) (j : Fin (n + 2)) :
    #(H.refPairs j) ≤
      (#(Λ.W.exRec (Le := Le) (Lg := fun _ => Lg) j fun _ => false)).choose (t + 1) -
        #(univ.filter fun k => Λ.W.prod k = j) * (Fintype.card Le).choose (t + 1) := by
  classical
  set E := Λ.W.exRec (Le := Le) (Lg := fun _ => Lg) j fun _ => false
  set Kout := univ.filter fun k => Λ.W.prod k = j
  let ecS : Lk → Finset (Site n Lk Le Lg) := fun k => (univ : Finset Le).map
    ⟨fun a => DagExRec.Site.ec k a, fun _ _ h => (DagExRec.Site.ec_injective2 h).2⟩
  set R := Kout.biUnion fun k => (ecS k).powersetCard (t + 1)
  have hR : R ⊆ E.powersetCard (t + 1) := by
    intro S hS
    obtain ⟨k, hk, hS⟩ := mem_biUnion.1 hS
    obtain ⟨hSk, hc⟩ := mem_powersetCard.1 hS
    refine mem_powersetCard.2 ⟨fun x hx => ?_, hc⟩
    obtain ⟨a, -, rfl⟩ := mem_map.1 (hSk hx)
    exact Λ.W.mem_exRec.2 ((Λ.W.inExRec_ec _ _ k a).2 (Or.inr ⟨(mem_filter.1 hk).2, rfl⟩))
  have hRcard : #R = #Kout * (Fintype.card Le).choose (t + 1) := by
    rw [card_biUnion]
    · rw [sum_congr rfl fun k _ => by rw [card_powersetCard, card_map, card_univ], sum_const,
        smul_eq_mul]
    · intro k _ k' _ hne
      refine disjoint_left.2 fun S hS hS' => ?_
      obtain ⟨hS1, hc⟩ := mem_powersetCard.1 hS
      obtain ⟨x, hx⟩ : S.Nonempty := card_pos.1 (by omega)
      obtain ⟨a, -, ha⟩ := mem_map.1 (hS1 hx)
      obtain ⟨b, -, hb⟩ := mem_map.1 ((mem_powersetCard.1 hS').1 hx)
      exact hne (DagExRec.Site.ec_injective2 (ha.trans hb.symm)).1
  have hmaps : ∀ S ∈ H.refPairs j, S.map H.e ∈ E.powersetCard (t + 1) \ R := by
    intro S hS
    obtain ⟨hS1, hS2⟩ := H.mem_refPairs.1 hS
    obtain ⟨hsub, hc⟩ := mem_powersetCard.1 hS1
    refine mem_sdiff.2 ⟨mem_powersetCard.2 ⟨fun y hy => ?_, by rw [card_map, hc]⟩, fun hR' => ?_⟩
    · obtain ⟨x, hx, rfl⟩ := mem_map.1 hy
      exact (mem_filter.1 (mem_sdiff.1 (hsub hx)).1).2
    · obtain ⟨k, hk, hk'⟩ := mem_biUnion.1 hR'
      refine hS2 k (mem_filter.1 hk).2 fun x hx => ?_
      obtain ⟨a, -, ha⟩ := mem_map.1 ((mem_powersetCard.1 hk').1 (mem_map_of_mem H.e hx))
      exact mem_filter.2 ⟨mem_univ _, a, ha.symm⟩
  calc #(H.refPairs j) ≤ #(E.powersetCard (t + 1) \ R) :=
        card_le_card_of_injOn _ hmaps fun S _ S' _ h => map_injective H.e h
    _ = _ := by rw [card_sdiff_of_subset hR, card_powersetCard, hRcard]

end CMLevelF

end Level

namespace Layout

variable {n : ℕ} {B Lk : Type} [Fintype Lk] (Λ : Layout n B Lk)

/-- **At most one link enters a location per block it acts on.** -/
theorem card_cons_le_blk (j : Fin (n + 2)) :
    #(univ.filter fun k => Λ.W.cons k = j) ≤ #(Λ.blk j) :=
  card_le_card_of_injOn Λ.lblk (fun k hk => by
    have := Λ.lblk_cons k
    rwa [(mem_filter.1 hk).2] at this) fun k hk k' hk' h => by
    by_contra hne
    exact Λ.lblk_ne_of_live (Λ.live_of_cons_eq (mem_filter.1 hk).2)
      (Λ.live_of_cons_eq (mem_filter.1 hk').2) hne h

/-- **At most one link leaves a location per block it acts on.** -/
theorem card_prod_le_blk (j : Fin (n + 2)) :
    #(univ.filter fun k => Λ.W.prod k = j) ≤ #(Λ.blk j) :=
  card_le_card_of_injOn Λ.lblk (fun k hk => by
    have := Λ.lblk_prod k
    rwa [(mem_filter.1 hk).2] at this) fun k hk k' hk' h =>
    Λ.lblk_inj k k' ((mem_filter.1 hk).2.trans (mem_filter.1 hk').2.symm) h

end Layout

namespace MemTower

namespace QSpec

variable {Q : Type} [Fintype Q] [DecidableEq Q] {n : ℕ} {Out : Type} (A : QSpec Q n Out)
  [Nonempty Q] [Fintype Out] [DecidableEq Out]

/-- **The refined count of the Steane levels**: at most
`C(1363, 2) - 2 C(226, 2) = 877353` refined pairs per location; a location has at most two
input and two output links (`Layout.deg_le_blk`), the EC gadget of a link has `226` locations
and the gadget of a location `459`. -/
theorem card_refPairs_le (j : Fin (n + 2)) : #(A.cmLevelF.refPairs j) ≤ 877353 := by
  have h := A.cmLevelF.card_refPairs_le_choose j
  set E := A.layout.W.exRec (Le := Fin 226) (Lg := fun _ => Fin 459) j fun _ => false
  set Kin := univ.filter fun k => A.layout.W.cons k = j
  set Kout := univ.filter fun k => A.layout.W.prod k = j
  have ha : #Kin ≤ 2 := (A.layout.card_cons_le_blk j).trans (QK.card_supp_le_two (A.kind j))
  have hb : #Kout ≤ 2 := (A.layout.card_prod_le_blk j).trans (QK.card_supp_le_two (A.kind j))
  have hE : #E ≤ 459 + 226 * (#Kin + #Kout) := by
    refine (A.layout.W.card_exRec_le j _).trans ?_
    have hdeg : A.layout.W.deg j ≤ #Kin + #Kout := by
      unfold DagExRec.Wiring.deg
      rw [filter_or]
      exact card_union_le _ _
    simp only [Fintype.card_fin]
    nlinarith
  have hC := Nat.choose_le_choose 2 hE
  simp only [Fintype.card_fin] at h
  interval_cases hKin : #Kin <;> interval_cases hKout : #Kout <;>
    norm_num [Nat.choose_two_right] at hC h ⊢ <;> omega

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
