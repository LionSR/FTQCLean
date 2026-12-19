/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.MFUniversal.WireSound

/-!
# Noisy circuits with coherently ideal locations, and one level of a tower of them

The noise class of the measurement-free tower (Gottesman, Section 15.3.1): block-local faults,
every location outside the fault path coherently ideal (`KFam.CohIdealOn`), for a channel
circuit with a classical record. One level of a tower (`HilbertMB.CohLevel`) is the statement
of `HilbertMB.ChLevel` for this class; the level reduction and the threshold follow as for
`ChLevel`.

## Main definitions

* `ChCircuit.noisyCoh`: the noisy circuit.
* `HilbertMB.CohLevel`: one level of a tower.

## Main statements

* `HilbertMB.CohLevel.levelReduces`, `HilbertMB.toleratesRate_cohTower`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 15.3.1, Definitions 10.2, 10.3, 10.5, Theorems 10.4, 14.6, 14.7,
Lemma 14.5, Procedure 14.1.
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertStrip

namespace ChCircuit

variable {n : ℕ} {Out : Type} {B Lb : Type} [Fintype B] [DecidableEq B] [Fintype Lb]
  [DecidableEq Lb] (C : ChCircuit n (B → Lb) Out) (blk : Fin (n + 2) → Finset B)

/-- **The noisy channel circuit `C` with block-local faults and coherently ideal locations**,
environments of any type, for a circuit with a classical record. -/
noncomputable def noisyCoh [Fintype Out] [DecidableEq Out] {S : Type} {cfg : (B → Lb) → S}
    {inv : ℕ → S → Prop} (hC : C.IsClassical cfg inv) :
    NoisyCircuit.{0, 0, 1} (Fin (n + 2)) Out where
  Real F := C.AnyCohRealization blk F
  out r := r.real.toCohRealization.out
  ideal := C.ideal
  isProbDist_out r := r.real.toCohRealization.isProbDist_out
  isProbDist_ideal := C.isProbDist_ideal
  out_empty r := r.real.toCohRealization.out_eq_ideal hC

end ChCircuit

end HilbertStrip

namespace HilbertMB

open HilbertStrip

section Level

variable {Out : Type} [Fintype Out] [DecidableEq Out]
  {n : ℕ} {B Lb : Type} [Fintype B] [DecidableEq B] [Fintype Lb] [DecidableEq Lb]
  {Lk Le Lg : Type} [Fintype Lk] [DecidableEq Lk] [Fintype Le] [DecidableEq Le] [Fintype Lg]
  [DecidableEq Lg]

/-- **One level of a tower of channel circuits with coherently ideal locations** (Gottesman,
Sections 14.3 and 15.3.1): the locations of `C'` are locations of an `FT(C)` laid out by `Λ`,
and every realization of `C'` with block-local faults confined to `F'` and coherently ideal
locations elsewhere has the outcome distribution of such a realization of `C` with faults
confined to the bad locations of `F'` (Procedure 14.1 for at most `t` faults per exRec). -/
structure CohLevel {n' : ℕ} {B' Lb' : Type} [Fintype B'] [DecidableEq B'] [Fintype Lb']
    [DecidableEq Lb'] (C' : ChCircuit n' (B' → Lb') Out) (blk' : Fin (n' + 2) → Finset B')
    (C : ChCircuit n (B → Lb) Out) (Λ : Layout n B Lk) (t : ℕ) (Le Lg : Type) [Fintype Le]
    [DecidableEq Le] [Fintype Lg] [DecidableEq Lg] where
  /-- The location of `FT(C)` of each location of `C'`. -/
  e : Fin (n' + 2) ↪ Site n Lk Le Lg
  /-- Lemma 14.5 into block-local noise with coherently ideal locations. -/
  sim : ∀ {F' : Finset (Fin (n' + 2))} (r : C'.AnyCohRealization blk' F'),
    ∃ r0 : C.AnyCohRealization Λ.blk
      (Λ.W.badBy (DagExRec.Wiring.countBad (Le := Le) (Lg := fun _ => Lg) t) (F'.map e)),
      r0.real.toCohRealization.out = r.real.toCohRealization.out

namespace CohLevel

variable {n' : ℕ} {B' Lb' : Type} [Fintype B'] [DecidableEq B'] [Fintype Lb'] [DecidableEq Lb']
  {C' : ChCircuit n' (B' → Lb') Out} {blk' : Fin (n' + 2) → Finset B'}
  {C : ChCircuit n (B → Lb) Out} {Λ : Layout n B Lk} {t : ℕ}
  {S' S : Type} {cfg' : (B' → Lb') → S'} {inv' : ℕ → S' → Prop} {cfg : (B → Lb) → S}
  {inv : ℕ → S → Prop}

/-- The locations of `C'` in the exRec of the location `j` of `C`. -/
def exRecPre (H : CohLevel C' blk' C Λ t Le Lg) (j : Fin (n + 2)) : Finset (Fin (n' + 2)) :=
  univ.filter fun x => H.e x ∈ Λ.W.exRec (Le := Le) (Lg := fun _ => Lg) j fun _ => false

omit [Fintype Out] in
theorem card_exRecPre_le (H : CohLevel C' blk' C Λ t Le Lg) (j : Fin (n + 2)) :
    #(H.exRecPre j) ≤ #(Λ.W.exRec (Le := Le) (Lg := fun _ => Lg) j fun _ => false) :=
  card_le_card_of_injOn H.e (fun _ hx => (mem_filter.1 hx).2) H.e.injective.injOn

/-- **The level reduction of one level of a tower of channel circuits with coherently ideal
locations** (Gottesman, Lemma 14.5, Theorem 14.6, Procedure 14.1). -/
noncomputable def levelReduction (H : CohLevel C' blk' C Λ t Le Lg)
    (hC' : C'.IsClassical cfg' inv') (hC : C.IsClassical cfg inv) :
    LevelReduction (C'.noisyCoh blk' hC') (C.noisyCoh Λ.blk hC) where
  bad F' := Λ.W.badBy (DagExRec.Wiring.countBad (Le := Le) (Lg := fun _ => Lg) t) (F'.map H.e)
  malignant j := (H.exRecPre j).powersetCard (t + 1)
  sim r := H.sim r
  exists_disjoint_witness F' := by
    obtain ⟨g, hg, hd⟩ := Λ.W.exists_disjoint_witness_full (Le := Le) (Lg := fun _ => Lg)
      (t := t) (F'.map H.e)
    refine ⟨fun j => F'.filter fun x => H.e x ∈ g j, fun j hj => ⟨?_, filter_subset _ _⟩,
      fun j hj j' hj' hne => ?_⟩
    · obtain ⟨hgm, hgs⟩ := hg j hj
      obtain ⟨hsub, hcard⟩ := mem_powersetCard.1 hgm
      have hmap : (F'.filter fun x => H.e x ∈ g j).map H.e = g j := by
        ext y
        simp only [mem_map, mem_filter]
        constructor
        · rintro ⟨x, ⟨-, hx⟩, rfl⟩
          exact hx
        · intro hy
          obtain ⟨x, hx, rfl⟩ := mem_map.1 (hgs hy)
          exact ⟨x, ⟨hx, hy⟩, rfl⟩
      refine mem_powersetCard.2 ⟨fun x hx => ?_, ?_⟩
      · exact mem_filter.2 ⟨mem_univ _, hsub (mem_filter.1 hx).2⟩
      · rw [← card_map H.e, hmap, hcard]
    · rw [disjoint_left]
      intro x hx hx'
      exact disjoint_left.1 (hd j hj j' hj' hne) (mem_filter.1 hx).2 (mem_filter.1 hx').2

omit [DecidableEq Lk] in
/-- **One level of the threshold theorem for channel circuits with coherently ideal locations**
(Gottesman, Theorem 14.6, eq. (14.49), with Section 15.3.1). -/
theorem levelReduces (H : CohLevel C' blk' C Λ t Le Lg) (hC' : C'.IsClassical cfg' inv')
    (hC : C.IsClassical cfg inv) {A : ℕ}
    (hA : ∀ j, #(Λ.W.exRec (Le := Le) (Lg := fun _ => Lg) j fun _ => false) ≤ A)
    (I : Type*) [Fintype I] {q : ℝ} (hq : 0 ≤ q) :
    LevelReduces I (C'.noisyCoh blk' hC') (C.noisyCoh Λ.blk hC) q
      (A.choose (t + 1) * q ^ (t + 1)) := by
  classical
  exact (H.levelReduction hC' hC).levelReduces_choose H.exRecPre (fun _ => subset_rfl)
    (fun j => (H.card_exRecPre_le j).trans (hA j)) hq

end CohLevel

end Level

section Tower

variable {Out : Type} [Fintype Out] [DecidableEq Out] {n : ℕ → ℕ} {B Lb Lk Le Lg S : ℕ → Type}
  [∀ k, Fintype (B k)] [∀ k, DecidableEq (B k)] [∀ k, Fintype (Lb k)] [∀ k, DecidableEq (Lb k)]
  [∀ k, Fintype (Lk k)] [∀ k, Fintype (Le k)] [∀ k, DecidableEq (Le k)]
  [∀ k, Fintype (Lg k)] [∀ k, DecidableEq (Lg k)]
  [∀ k, DecidableEq (Lk k)]

omit [∀ k, DecidableEq (Lk k)] in
/-- **Theorem 10.4 for towers of channel circuits with classical records, block-local CP faults
and coherently ideal locations, from one-level compilation data** (Gottesman, Theorems 10.4,
14.7, eq. (14.50), with Section 15.3.1): if every level simulates the level below (`CohLevel`)
for at most `t ≥ 1` faults per exRec, with exRecs of at most `A ≥ t + 1` locations, the tower
tolerates every rate below `A.choose (t + 1) ^ (-1 / t)`. -/
theorem toleratesRate_cohTower (C : ∀ k, ChCircuit (n k) (B k → Lb k) Out)
    (Λ : ∀ k, Layout (n k) (B k) (Lk k)) {cfg : ∀ k, (B k → Lb k) → S k}
    {inv : ∀ k, ℕ → S k → Prop} (hC : ∀ k, (C k).IsClassical (cfg k) (inv k)) {t : ℕ}
    (H : ∀ k, CohLevel (C (k + 1)) (Λ (k + 1)).blk (C k) (Λ k) t (Le k) (Lg k))
    (ht : t ≠ 0) {A : ℕ} (hAt : t + 1 ≤ A)
    (hA : ∀ k j, #((Λ k).W.exRec (Le := Le k) (Lg := fun _ => Lg k) j fun _ => false) ≤ A)
    (I : Type*) [Fintype I] {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p < thresholdRate (A.choose (t + 1)) t) :
    ToleratesRate I (fun k => (C k).noisyCoh (Λ k).blk (hC k)) p := by
  classical
  exact toleratesRate_of_lt_thresholdRate _
    (fun k => (H k).levelReduction (hC (k + 1)) (hC k)) ht hAt
    (fun k => (H k).exRecPre) (fun k j => subset_rfl)
    (fun k j => ((H k).card_exRecPre_le j).trans (hA k j)) hp0 hp

end Tower

end HilbertMB
