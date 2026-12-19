/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MFUniversal.TwoSim
import FTQCLean.FT.ExRec.HilbertMemoryFragileLevel

/-!
# One level of a tower with fragile gadget locations, coherently ideal locations

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 13.5 (magic states
are produced with errors by a gadget that is not fault tolerant) with Section 15.3.1 (no
measurement: the locations outside the fault path are ideal up to operators diagonal in the
classical data they read), Section 14.3 (Procedure 14.1, Lemma 14.5, Theorem 14.6) and
Theorem 10.4.

This is `HilbertMB.CMLevelF` for the noise class of `HilbertMB.CohLevel`. A location is bad
when its extended rectangle, truncated by Procedure 14.1, has `t + 1` faults, or when one of
its fragile gadget locations is faulty (`fragCount`: one criterion for Procedure 14.1, so that
the simulation of `FTQCLean.FT.MFUniversal.TwoSim` applies as it stands). The malignant sets
of a location are the sets of `t + 1` non-fragile locations of its extended rectangle and the
singletons of its fragile locations; one level maps the rates of the ordinary locations and
of the fragile ones by `fragStep`.

## Main definitions

* `HilbertMB.fragCount`: the criterion of Procedure 14.1 with fragile gadget locations.
* `HilbertMB.CohLevelF`, `HilbertMB.CohWitnessF`, `HilbertMB.CohLevelF.ofWitness`.
* `HilbertMB.CohLevelF.levelReduction`.

## Main statements

* `HilbertMB.CohLevelF.rate_le`, `HilbertMB.CohLevelF.profileReduces`.
* `HilbertMB.exists_advNoise_zero_cohTowerF`: `l` levels of a tower.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Sections 13.5, 14.3, 15.3.1, Theorems 10.4, 14.6, 14.7.
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertMB

open HilbertStrip

section Level

variable {Out : Type} [Fintype Out] [DecidableEq Out]
  {n : ℕ} {B Lb : Type} [Fintype B] [DecidableEq B] [Fintype Lb] [DecidableEq Lb]
  {Lk Le Lg : Type} [Fintype Lk] [DecidableEq Lk] [Fintype Le] [DecidableEq Le] [Fintype Lg]
  [DecidableEq Lg]

/-- **The criterion of Procedure 14.1 with fragile gadget locations** (Gottesman,
Definition 14.4 with Section 13.5): the faults `S` of the truncated extended rectangle of the
location `j` are at least `t + 1`, or one of them is a fragile location `frag j` of the gadget
of `j`. -/
def fragCount (frag : Fin (n + 2) → Finset Lg) (t : ℕ) :
    Fin (n + 2) → (Lk → Bool) → Finset (Site n Lk Le Lg) → Prop :=
  fun j _ S => t + 1 ≤ S.card ∨
    ∃ a ∈ frag j, DagExRec.Site.gad (Lg := fun _ => Lg) j a ∈ S

omit [Fintype Lk] [Fintype Le] [Fintype Lg] in
/-- The criterion is decidable. -/
instance fragCount.instDecidable (frag : Fin (n + 2) → Finset Lg) (t : ℕ) (j : Fin (n + 2))
    (cut : Lk → Bool) (S : Finset (Site n Lk Le Lg)) :
    Decidable (fragCount frag t j cut S) := by
  unfold fragCount
  infer_instance

omit [Fintype Lk] [Fintype Le] [Fintype Lg] [DecidableEq Lk] [DecidableEq Le]
  [DecidableEq Lg] in
/-- Without fragile locations the criterion is that of Definition 14.4. -/
theorem fragCount_empty (t : ℕ) (j : Fin (n + 2)) (cut : Lk → Bool)
    (S : Finset (Site n Lk Le Lg)) :
    fragCount (fun _ => (∅ : Finset Lg)) t j cut S ↔ t + 1 ≤ S.card := by
  simp [fragCount]

/-- **The criterion `fragCount` has the malignant sets of `FT(C)`**: a set of faults satisfying
it contains `t + 1` faults none of which is a fragile location of `j`, or one fragile location
of `j`. -/
theorem fragCount_exists_mem_fam (frag : Fin (n + 2) → Finset Lg) (t : ℕ) (j : Fin (n + 2))
    (cut : Lk → Bool) (S : Finset (Site n Lk Le Lg)) (hS : fragCount frag t j cut S) :
    ∃ U ∈ (univ \ (frag j).image (DagExRec.Site.gad (Lg := fun _ => Lg) j)).powersetCard
        (t + 1) ∪ ((frag j).image (DagExRec.Site.gad (Lg := fun _ => Lg) j)).image
          (fun y => {y}), U ⊆ S := by
  by_cases hf : ∃ y ∈ S, y ∈ (frag j).image (DagExRec.Site.gad (Lg := fun _ => Lg) j)
  · obtain ⟨y, hyS, hy⟩ := hf
    exact ⟨{y}, mem_union_right _ (mem_image_of_mem _ hy), singleton_subset_iff.2 hyS⟩
  · rcases hS with hc | ⟨a, ha, haS⟩
    · obtain ⟨U, hUS, hU⟩ := exists_subset_card_eq hc
      refine ⟨U, mem_union_left _ (mem_powersetCard.2 ⟨fun y hy => ?_, hU⟩), hUS⟩
      exact mem_sdiff.2 ⟨mem_univ _, fun hy' => hf ⟨y, hUS hy, hy'⟩⟩
    · exact absurd ⟨_, haS, mem_image_of_mem _ ha⟩ hf

/-- **One level of a tower with fragile gadget locations and coherently ideal locations**
(Gottesman, Sections 13.5, 14.3, 15.3.1): as `CohLevel`, with a set `frag j` of gadget
locations of every location `j` of `C`, the simulation being confined to the bad locations of
Procedure 14.1 for the criterion `fragCount frag t`. -/
structure CohLevelF {n' : ℕ} {B' Lb' : Type} [Fintype B'] [DecidableEq B'] [Fintype Lb']
    [DecidableEq Lb'] (C' : ChCircuit n' (B' → Lb') Out) (blk' : Fin (n' + 2) → Finset B')
    (C : ChCircuit n (B → Lb) Out) (Λ : Layout n B Lk) (t : ℕ) (Le Lg : Type) [Fintype Le]
    [DecidableEq Le] [Fintype Lg] [DecidableEq Lg] where
  /-- The location of `FT(C)` of each location of `C'`. -/
  e : Fin (n' + 2) ↪ Site n Lk Le Lg
  /-- The fragile gadget locations of each location of `C`. -/
  frag : Fin (n + 2) → Finset Lg
  /-- Lemma 14.5 into the class, a location with a faulty fragile location being bad. -/
  sim : ∀ {F' : Finset (Fin (n' + 2))} (r : C'.AnyCohRealization blk' F'),
    ∃ r0 : C.AnyCohRealization Λ.blk (Λ.W.badBy (fragCount frag t) (F'.map e)),
      r0.real.toCohRealization.out = r.real.toCohRealization.out

namespace CohLevelF

variable {n' : ℕ} {B' Lb' : Type} [Fintype B'] [DecidableEq B'] [Fintype Lb'] [DecidableEq Lb']
  {C' : ChCircuit n' (B' → Lb') Out} {blk' : Fin (n' + 2) → Finset B'}
  {C : ChCircuit n (B → Lb) Out} {Λ : Layout n B Lk} {t : ℕ}
  {S' S : Type} {cfg' : (B' → Lb') → S'} {inv' : ℕ → S' → Prop} {cfg : (B → Lb) → S}
  {inv : ℕ → S → Prop}

/-- The locations of `C'` in the exRec of the location `j` of `C`. -/
def exRecPre (H : CohLevelF C' blk' C Λ t Le Lg) (j : Fin (n + 2)) : Finset (Fin (n' + 2)) :=
  univ.filter fun x => H.e x ∈ Λ.W.exRec (Le := Le) (Lg := fun _ => Lg) j fun _ => false

/-- The locations of `C'` at the fragile gadget locations of the location `j` of `C`. -/
def fragPre (H : CohLevelF C' blk' C Λ t Le Lg) (j : Fin (n + 2)) : Finset (Fin (n' + 2)) :=
  univ.filter fun x => ∃ a ∈ H.frag j, H.e x = DagExRec.Site.gad (Lg := fun _ => Lg) j a

omit [Fintype Out] in
/-- The fragile locations of `j` lie in its exRec. -/
theorem fragPre_subset_exRecPre (H : CohLevelF C' blk' C Λ t Le Lg) (j : Fin (n + 2)) :
    H.fragPre j ⊆ H.exRecPre j := by
  intro x hx
  obtain ⟨a, -, ha⟩ := (mem_filter.1 hx).2
  refine mem_filter.2 ⟨mem_univ _, ?_⟩
  rw [ha, DagExRec.Wiring.mem_exRec, DagExRec.Wiring.inExRec_gad]

omit [Fintype Out] in
/-- The exRec of `j` has at most as many locations of `C'` as locations of `FT(C)`. -/
theorem card_exRecPre_le (H : CohLevelF C' blk' C Λ t Le Lg) (j : Fin (n + 2)) :
    #(H.exRecPre j) ≤ #(Λ.W.exRec (Le := Le) (Lg := fun _ => Lg) j fun _ => false) :=
  card_le_card_of_injOn H.e (fun _ hx => (mem_filter.1 hx).2) H.e.injective.injOn

/-- **The malignant sets of a location**: the sets of `t + 1` non-fragile locations of its
exRec, and the singletons of its fragile locations. -/
def malignant (H : CohLevelF C' blk' C Λ t Le Lg) (j : Fin (n + 2)) :
    Finset (Finset (Fin (n' + 2))) :=
  (H.exRecPre j \ H.fragPre j).powersetCard (t + 1) ∪ (H.fragPre j).image fun x => {x}

omit [Fintype Out] [Fintype Lk] in
/-- A location of `FT(C)` at a fragile location of `j` is the image of a location of `C'` at a
fragile location of `j`. -/
theorem mem_fragPre_of_mem_image (H : CohLevelF C' blk' C Λ t Le Lg) {j : Fin (n + 2)}
    {x : Fin (n' + 2)}
    (hx : H.e x ∈ (H.frag j).image (DagExRec.Site.gad (Lg := fun _ => Lg) j)) :
    x ∈ H.fragPre j := by
  obtain ⟨a, ha, hax⟩ := mem_image.1 hx
  exact mem_filter.2 ⟨mem_univ _, a, ha, hax.symm⟩

omit [Fintype Out] in
/-- **The bad locations have pairwise disjoint malignant witnesses in the fault path**
(Procedure 14.1 with fragile locations): a bad location has a faulty fragile location, or
`t + 1` faults in its truncated exRec none of which is fragile. -/
theorem exists_disjoint_witness (H : CohLevelF C' blk' C Λ t Le Lg)
    (F' : Finset (Fin (n' + 2))) :
    ∃ g : Fin (n + 2) → Finset (Fin (n' + 2)),
      (∀ j ∈ Λ.W.badBy (fragCount H.frag t) (F'.map H.e),
          g j ∈ H.malignant j ∧ g j ⊆ F') ∧
        ∀ j ∈ Λ.W.badBy (fragCount H.frag t) (F'.map H.e),
          ∀ j' ∈ Λ.W.badBy (fragCount H.frag t) (F'.map H.e), j ≠ j' →
            Disjoint (g j) (g j') := by
  obtain ⟨g0, hg0, hd0⟩ := Λ.W.exists_disjoint_witnessBy (Bad := fragCount H.frag t)
    (fragCount_exists_mem_fam H.frag t) (F'.map H.e)
  refine ⟨fun j => F'.filter fun x => H.e x ∈ g0 j, fun j hj => ⟨?_, filter_subset _ _⟩,
    fun j hj j' hj' hne => disjoint_left.2 fun x hx hx' =>
      disjoint_left.1 (hd0 j hj j' hj' hne) (mem_filter.1 hx).2 (mem_filter.1 hx').2⟩
  obtain ⟨hm, hs⟩ := hg0 j hj
  have hpre : ∀ y ∈ g0 j, ∃ x ∈ F', H.e x = y := fun y hy =>
    mem_map.1 (Λ.W.faultsIn_subset _ _ _ (hs hy))
  have hex : ∀ x, H.e x ∈ g0 j → x ∈ H.exRecPre j := fun x hx =>
    mem_filter.2 ⟨mem_univ _, Λ.W.mem_exRec.2 (Λ.W.inExRec_mono (mem_filter.1 (hs hx)).2)⟩
  rcases mem_union.1 hm with hm | hm
  · obtain ⟨hU, hc⟩ := mem_powersetCard.1 hm
    have hmap : (F'.filter fun x => H.e x ∈ g0 j).map H.e = g0 j := by
      ext y
      simp only [mem_map, mem_filter]
      constructor
      · rintro ⟨x, ⟨-, hx⟩, rfl⟩
        exact hx
      · intro hy
        obtain ⟨x, hx, rfl⟩ := hpre y hy
        exact ⟨x, ⟨hx, hy⟩, rfl⟩
    refine mem_union_left _ (mem_powersetCard.2 ⟨fun x hx => ?_, ?_⟩)
    · have hx := (mem_filter.1 hx).2
      refine mem_sdiff.2 ⟨hex x hx, fun hf => (mem_sdiff.1 (hU hx)).2 ?_⟩
      obtain ⟨a, ha, hax⟩ := (mem_filter.1 hf).2
      exact hax ▸ mem_image_of_mem _ ha
    · rw [← card_map H.e, hmap, hc]
  · obtain ⟨y, hy, hgy⟩ := mem_image.1 hm
    obtain ⟨x, hxF, rfl⟩ := hpre y (hgy ▸ mem_singleton_self y)
    refine mem_union_right _ (mem_image.2 ⟨x, H.mem_fragPre_of_mem_image hy, ?_⟩)
    ext z
    simp only [mem_singleton, mem_filter, ← hgy, H.e.injective.eq_iff]
    exact ⟨by rintro rfl; exact ⟨hxF, rfl⟩, And.right⟩

/-- **The level reduction of one level with fragile locations and coherently ideal
locations** (Gottesman, Lemma 14.5, Theorem 14.6, Procedure 14.1, Sections 13.5, 15.3.1). -/
noncomputable def levelReduction (H : CohLevelF C' blk' C Λ t Le Lg)
    (hC' : C'.IsClassical cfg' inv') (hC : C.IsClassical cfg inv) :
    LevelReduction (C'.noisyCoh blk' hC') (C.noisyCoh Λ.blk hC) where
  bad F' := Λ.W.badBy (fragCount H.frag t) (F'.map H.e)
  malignant := H.malignant
  sim r := H.sim r
  exists_disjoint_witness := H.exists_disjoint_witness

/-- **The rate of a simulated location** (Gottesman, Theorem 14.6): at most
`C(A, t + 1) q ^ (t + 1)` plus the rates of its fragile locations, `q` a bound of the rates of
the non-fragile locations of its exRec, of at most `A` locations. -/
theorem rate_le (H : CohLevelF C' blk' C Λ t Le Lg) (hC' : C'.IsClassical cfg' inv')
    (hC : C.IsClassical cfg inv) {A : ℕ}
    (hA : ∀ j, #(Λ.W.exRec (Le := Le) (Lg := fun _ => Lg) j fun _ => false) ≤ A)
    {p : Fin (n' + 2) → ℝ} {q : ℝ} (hp0 : ∀ x, 0 ≤ p x) (hq0 : 0 ≤ q) (j : Fin (n + 2))
    (hq : ∀ x ∈ H.exRecPre j, x ∉ H.fragPre j → p x ≤ q) :
    (H.levelReduction hC' hC).rate p j ≤
      A.choose (t + 1) * q ^ (t + 1) + ∑ x ∈ H.fragPre j, p x := by
  set P := (H.exRecPre j \ H.fragPre j).powersetCard (t + 1)
  set Q := (H.fragPre j).image fun x => ({x} : Finset (Fin (n' + 2)))
  have hnn : ∀ S : Finset (Fin (n' + 2)), 0 ≤ ∏ x ∈ S, p x :=
    fun S => prod_nonneg fun x _ => hp0 x
  have hsplit : (H.levelReduction hC' hC).rate p j ≤
      (∑ S ∈ P, ∏ x ∈ S, p x) + ∑ S ∈ Q, ∏ x ∈ S, p x := by
    have h := sum_union_inter (s₁ := P) (s₂ := Q) (f := fun S => ∏ x ∈ S, p x)
    have h0 : 0 ≤ ∑ S ∈ P ∩ Q, ∏ x ∈ S, p x := sum_nonneg fun S _ => hnn S
    change ∑ S ∈ P ∪ Q, ∏ x ∈ S, p x ≤ _
    linarith
  have hP : ∑ S ∈ P, ∏ x ∈ S, p x ≤ A.choose (t + 1) * q ^ (t + 1) := by
    calc ∑ S ∈ P, ∏ x ∈ S, p x ≤ ∑ _S ∈ P, q ^ (t + 1) := by
          refine sum_le_sum fun S hS => ?_
          obtain ⟨hS, hc⟩ := mem_powersetCard.1 hS
          rw [← hc, ← prod_const]
          refine prod_le_prod₀ (fun x _ => hp0 x) fun x hx => ?_
          obtain ⟨h1, h2⟩ := mem_sdiff.1 (hS hx)
          exact hq x h1 h2
      _ = #P * q ^ (t + 1) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ A.choose (t + 1) * q ^ (t + 1) := by
          gcongr
          calc #P = (#(H.exRecPre j \ H.fragPre j)).choose (t + 1) := card_powersetCard _ _
            _ ≤ A.choose (t + 1) := Nat.choose_le_choose _
              ((card_le_card sdiff_subset).trans ((H.card_exRecPre_le j).trans (hA j)))
  have hQ : ∑ S ∈ Q, ∏ x ∈ S, p x = ∑ x ∈ H.fragPre j, p x := by
    rw [sum_image fun x _ y _ h => singleton_injective h]
    simp only [prod_singleton]
  linarith

/-- **One level maps the two rates by `fragStep`** (Gottesman, Theorem 14.6 with two kinds of
locations): when the locations without fragile part are the ordinary ones, the non-fragile
locations of every exRec are ordinary, and the fragile locations of a location are at most one
fragile location of the level above and `N` ordinary locations. -/
theorem profileReduces (H : CohLevelF C' blk' C Λ t Le Lg) (hC' : C'.IsClassical cfg' inv')
    (hC : C.IsClassical cfg inv) {A N : ℕ}
    (hA : ∀ j, #(Λ.W.exRec (Le := Le) (Lg := fun _ => Lg) j fun _ => false) ≤ A)
    (kind' : Fin (n' + 2) → Bool) (kind : Fin (n + 2) → Bool)
    (hfrag : ∀ j, kind j = false → H.frag j = ∅)
    (hord : ∀ j, ∀ x ∈ H.exRecPre j, x ∉ H.fragPre j → kind' x = false)
    (hone : ∀ j, #((H.fragPre j).filter fun x => kind' x = true) ≤ 1)
    (hN : ∀ j, #((H.fragPre j).filter fun x => kind' x = false) ≤ N)
    (I : Type*) [Fintype I] {r : Bool → ℝ} (hr : 0 ≤ r) :
    ProfileReduces I (C'.noisyCoh blk' hC') (C.noisyCoh Λ.blk hC) kind' kind r
      (fragStep (A.choose (t + 1)) N t r) := by
  refine (H.levelReduction hC' hC).profileReduces fun j => ?_
  refine (H.rate_le hC' hC hA (fun x => hr _) (hr false) j fun x hx hx' => by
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

end CohLevelF

/-- **A simulation of a realization of the next level by `FT(C)` with fragile gadget
locations, correct up to the labels**: as `CohWitness`, the exRecs that are correct being those
with at most `t` faults none of which is at a fragile location of the gadget. -/
structure CohWitnessF (C : ChCircuit n (B → Lb) Out) (Λ : Layout n B Lk) (t : ℕ)
    (Le Lg : Type) [Fintype Le] [DecidableEq Le] [Fintype Lg] [DecidableEq Lg]
    (frag : Fin (n + 2) → Finset Lg) (Φ : Finset (Site n Lk Le Lg)) (out : Out → ℝ) :
    Type 1 where
  /-- The physical system of a block. -/
  Y : Type
  /-- The syndrome register of a block. -/
  Rb : Type
  [instFintypeY : Fintype Y]
  [instDecEqY : DecidableEq Y]
  [instFintypeRb : Fintype Rb]
  [instDecEqRb : DecidableEq Rb]
  /-- The simulation `FT(C)`. -/
  P : MBSim C.shadow Λ (fun _ : B => Y) (B → Rb) Le Lg
  /-- Decoding keeps operators on the blocks they act on. -/
  dec_local : ∀ (S : Finset B) (M : Matrix (B → Y) (B → Y) ℂ),
    Matrix.IsSupportedOn (X := fun _ : B => Y) M S → IsBlockLocal (P.dec * M * P.decᴴ) S
  /-- Theorem 14.1 up to the labels, with local filters, for the exRecs without a faulty
  fragile location. -/
  correct : P.CorrectCohL (fragCount frag t)
  /-- The realization of the noisy `FT(C)`. -/
  real : P.Realization Φ
  /-- It has the outcome distribution `out`. -/
  out_eq : real.out = out

attribute [instance] CohWitnessF.instFintypeY CohWitnessF.instDecEqY CohWitnessF.instFintypeRb
  CohWitnessF.instDecEqRb

/-- **One level with fragile gadget locations from simulations by codes** (Gottesman,
Lemma 14.5 and Theorem 14.6, with Sections 13.5, 15.3.1): if every realization of `C'` with
block-local faults and coherently ideal locations is a realization of a simulation `FT(C)`
whose exRecs with at most `t` faults, none at a fragile location, are correct up to the labels,
then `C'` and `C` form a level of a tower with fragile locations. -/
noncomputable def CohLevelF.ofWitness {n' : ℕ} {B' Lb' : Type} [Fintype B'] [DecidableEq B']
    [Fintype Lb'] [DecidableEq Lb'] {C' : ChCircuit n' (B' → Lb') Out}
    {blk' : Fin (n' + 2) → Finset B'} {C : ChCircuit n (B → Lb) Out} {Λ : Layout n B Lk}
    {t : ℕ} (e : Fin (n' + 2) ↪ Site n Lk Le Lg) (frag : Fin (n + 2) → Finset Lg)
    (hgate : C.GateLocal Λ.blk)
    (sim : ∀ {F' : Finset (Fin (n' + 2))} (r : C'.AnyCohRealization blk' F'),
      Nonempty (CohWitnessF C Λ t Le Lg frag (F'.map e) r.real.toCohRealization.out)) :
    CohLevelF C' blk' C Λ t Le Lg where
  e := e
  frag := frag
  sim r := by
    obtain ⟨w⟩ := sim r
    exact ⟨⟨w.Rb, w.real.simRealCoh _ w.dec_local hgate w.correct⟩,
      (w.real.simRealCoh_out w.dec_local hgate w.correct).trans w.out_eq⟩

end Level

/-! ### The tower -/

section Tower

variable {Out : Type} [Fintype Out] [DecidableEq Out] {n : ℕ → ℕ}
  {B Lb Lk Le Lg S : ℕ → Type} [∀ k, Fintype (B k)] [∀ k, DecidableEq (B k)]
  [∀ k, Fintype (Lb k)] [∀ k, DecidableEq (Lb k)]
  [∀ k, Fintype (Lk k)] [∀ k, Fintype (Le k)] [∀ k, DecidableEq (Le k)]
  [∀ k, Fintype (Lg k)] [∀ k, DecidableEq (Lg k)]
  [∀ k, DecidableEq (Lk k)]

/-- **`l` levels of a tower with fragile locations and coherently ideal locations**
(Gottesman, Theorem 10.4 with Theorems 14.6, 14.7 and Sections 13.5, 15.3.1, `t = 1`): noise of
rate `p` with `C(A, 2) p ≤ 1 / 2` on the level `l` is simulated by noise on the level `0`
whose ordinary locations have the rate `(C(A, 2) p) ^ (2 ^ l) / C(A, 2)` and whose fragile
locations have the rate `(2 N + 3) p`. -/
theorem exists_advNoise_zero_cohTowerF (C : ∀ k, ChCircuit (n k) (B k → Lb k) Out)
    (Λ : ∀ k, Layout (n k) (B k) (Lk k)) {cfg : ∀ k, (B k → Lb k) → S k}
    {inv : ∀ k, ℕ → S k → Prop} (hC : ∀ k, (C k).IsClassical (cfg k) (inv k))
    (H : ∀ k, CohLevelF (C (k + 1)) (Λ (k + 1)).blk (C k) (Λ k) 1 (Le k) (Lg k))
    (kind : ∀ k, Fin (n k + 2) → Bool)
    (hfrag : ∀ k j, kind k j = false → (H k).frag j = ∅)
    (hord : ∀ k j, ∀ x ∈ (H k).exRecPre j, x ∉ (H k).fragPre j → kind (k + 1) x = false)
    {N : ℕ} (hone : ∀ k j, #(((H k).fragPre j).filter fun x => kind (k + 1) x = true) ≤ 1)
    (hN : ∀ k j, #(((H k).fragPre j).filter fun x => kind (k + 1) x = false) ≤ N)
    {A : ℕ} (hA2 : 2 ≤ A)
    (hA : ∀ k j, #((Λ k).W.exRec (Le := Le k) (Lg := fun _ => Lg k) j fun _ => false) ≤ A)
    {I : Type*} [Fintype I] {p : ℝ} (hp0 : 0 ≤ p)
    (hp : (A.choose 2 : ℝ) * p ≤ 1 / 2) (l : ℕ)
    (ν : AdvNoise ((C l).noisyCoh (Λ l).blk (hC l)) I) (hν : ∀ L, ν.rate L ≤ p) :
    ∃ ν₀ : AdvNoise ((C 0).noisyCoh (Λ 0).blk (hC 0)) I, ν₀.out = ν.out ∧
      ∀ L, ν₀.rate L ≤ if kind 0 L = true then (2 * N + 3) * p
        else 1 / (A.choose 2 : ℝ) * ((A.choose 2 : ℝ) * p) ^ 2 ^ l := by
  have hA0 : (0 : ℝ) < A.choose 2 := by exact_mod_cast Nat.choose_pos hA2
  have hx : (0 : Bool → ℝ) ≤ fun _ => p := fun _ => hp0
  obtain ⟨ν₀, hout, hrate⟩ := exists_advNoise_zero_of_profileReduces
    (N := fun k => (C k).noisyCoh (Λ k).blk (hC k)) (I := I) (kind := kind)
    (F := fragStep (A.choose 2) N 1) (mapsTo_fragStep hA0.le (Nat.cast_nonneg N) 1)
    (fun k r hr => (H k).profileReduces (hC (k + 1)) (hC k) (hA k) (kind (k + 1)) (kind k)
      (hfrag k) (hord k) (hone k) (hN k) I hr) l (fun _ => p) hx ν hν
  refine ⟨ν₀, hout, fun L => (hrate L).trans ?_⟩
  split_ifs with hk
  · rw [hk]
    refine (iterate_fragStep_true_le hA0 (Nat.cast_nonneg N) hx hp l).trans (le_of_eq ?_)
    ring
  · rw [Bool.eq_false_iff.2 hk, iterate_fragStep_false hA0.ne']

end Tower

end HilbertMB
