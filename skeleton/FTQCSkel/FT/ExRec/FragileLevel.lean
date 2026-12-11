/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FTQCLean.FT.ExRec.HilbertMemoryViewNoise
import FTQCLean.FT.Threshold.ThresholdSurface

/-!
# One level of a tower with fragile gadget locations

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 13.5 (magic states
are produced with errors by a gadget that is not fault tolerant, then distilled) with
Section 14.3 (Procedure 14.1, Lemma 14.5, Theorem 14.6) and Theorem 10.4.

A level of concatenation in which some gadgets have **fragile** locations: one fault at a
fragile location makes the simulated location bad (the encoder of a magic-state injection),
while every other location is bad only when its extended rectangle has `t + 1` faults
(Procedure 14.1). The malignant sets of a location are the sets of `t + 1` non-fragile
locations of its extended rectangle and the singletons of its fragile locations, so the rate
of an ordinary location is squared (`t = 1`) and the rate of an injection grows by a multiple
of the rate of the level below. Along a tower the injections keep a rate linear in the
physical rate, the ordinary locations a doubly exponentially small one.

Everything here is generic in the circuits: the structure `CMLevelF` extends
`HilbertMB.CMLevelV` (the case `frag = fun _ => ∅`).

## Main declarations

* `HilbertMB.fragBad`, `HilbertMB.CMLevelF`: one level with fragile gadget locations.
* `HilbertMB.CMLevelF.levelReduction`: its level reduction, from
  `HilbertMB.CMLevelF.exists_disjoint_witness`.
* `HilbertMB.CMLevelF.rate_le`, `HilbertMB.CMLevelF.profileReduces`: the rates of the simulated
  locations, by kind.
* `HilbertMB.fragStep`, `HilbertMB.iterate_fragStep_false`, `HilbertMB.iterate_fragStep_true_le`:
  the map of the two rates and its iterates.
* `HilbertMB.exists_advNoise_zero_cmTowerF`: `l` levels of a tower.
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertMB

open HilbertStrip

/-! ### The map of the two rates -/

/-- **The rates after one level**, from the rates `r false` of the ordinary locations and
`r true` of the injections of the level below: an ordinary location has the rate
`C (r false) ^ (t + 1)`, an injection `r true + N r false + C (r false) ^ (t + 1)` (its `N`
fragile ordinary locations and its fragile injection count once). -/
def fragStep (C N : ℝ) (t : ℕ) (r : Bool → ℝ) : Bool → ℝ
  | false => C * r false ^ (t + 1)
  | true => r true + N * r false + C * r false ^ (t + 1)

theorem mapsTo_fragStep {C N : ℝ} (hC : 0 ≤ C) (hN : 0 ≤ N) (t : ℕ) :
    Set.MapsTo (fragStep C N t) {x | 0 ≤ x} {x | 0 ≤ x} := by
  intro x hx b
  have h0 : 0 ≤ x false := hx false
  have h1 : 0 ≤ x true := hx true
  cases b
  · exact mul_nonneg hC (pow_nonneg h0 _)
  · exact add_nonneg (add_nonneg h1 (mul_nonneg hN h0)) (mul_nonneg hC (pow_nonneg h0 _))

-- SKEL unit=g10.cp_fragile_level size=S route=induction on l with Function.iterate_succ_apply; (fragStep x) false = C * x false ^ 2; field_simp, pow_succ, pow_mul
/-- **The ordinary rate after `l` levels** (`t = 1`): `(C x) ^ (2 ^ l) / C`. -/
theorem iterate_fragStep_false {C N : ℝ} (hC : C ≠ 0) (x : Bool → ℝ) (l : ℕ) :
    (fragStep C N 1)^[l] x false = 1 / C * (C * x false) ^ 2 ^ l := by
  sorry

-- SKEL unit=g10.cp_fragile_level size=M route=Function.iterate_succ_apply' gives s_(l+1) = s_l + N q_l + q_(l+1) with q_m from iterate_fragStep_false; q_m ≤ x false / 2 ^ m since C x false ≤ 1/2 and m ≤ 2 ^ m - 1; geometric sum ≤ 2
/-- **The injection rate stays linear** (`t = 1`): when `C x false ≤ 1 / 2`, after any number
of levels the rate of an injection is at most `x true + 2 (N + 1) x false`. -/
theorem iterate_fragStep_true_le {C N : ℝ} (hC : 0 < C) (hN : 0 ≤ N) {x : Bool → ℝ}
    (hx : 0 ≤ x) (hx2 : C * x false ≤ 1 / 2) (l : ℕ) :
    (fragStep C N 1)^[l] x true ≤ x true + 2 * (N + 1) * x false := by
  sorry

/-! ### One level -/

section Level

variable {Out : Type} [Fintype Out] [DecidableEq Out]
  {n : ℕ} {B Lb M : Type} [Fintype B] [DecidableEq B] [Fintype Lb] [DecidableEq Lb] [Fintype M]
  [DecidableEq M] {Lk Le Lg : Type} [Fintype Lk] [DecidableEq Lk] [Fintype Le] [DecidableEq Le]
  [Fintype Lg] [DecidableEq Lg]

/-- **The locations with a faulty fragile gadget location**: the locations `j` of `C` such that
the fault path `F'` of `C'`, laid out by `e`, contains one of the gadget locations `frag j`. -/
def fragBad {n' : ℕ} (e : Fin (n' + 2) ↪ Site n Lk Le Lg) (frag : Fin (n + 2) → Finset Lg)
    (F' : Finset (Fin (n' + 2))) : Finset (Fin (n + 2)) :=
  univ.filter fun j => ∃ a ∈ frag j, DagExRec.Site.gad (Lg := fun _ => Lg) j a ∈ F'.map e

/-- **One level of a tower with fragile gadget locations** (Gottesman, Sections 13.5, 14.3):
as `CMLevelV`, with a set `frag j` of gadget locations of every location `j` of `C`, and the
simulation confined to the bad locations of Procedure 14.1 together with the locations one of
whose fragile gadget locations is faulty. -/
structure CMLevelF {n' : ℕ} {B' Lb' M' : Type} [Fintype B'] [DecidableEq B'] [Fintype Lb']
    [DecidableEq Lb'] [Fintype M'] [DecidableEq M'] (C' : CMCircuit n' (B' → Lb') M' Out)
    (blk' : Fin (n' + 2) → Finset B') (C : CMCircuit n (B → Lb) M Out) (Λ : Layout n B Lk)
    (t : ℕ) (Le Lg : Type) [Fintype Le] [DecidableEq Le] [Fintype Lg] [DecidableEq Lg] where
  /-- The location of `FT(C)` of each location of `C'`. -/
  e : Fin (n' + 2) ↪ Site n Lk Le Lg
  /-- The fragile gadget locations of each location of `C`. -/
  frag : Fin (n + 2) → Finset Lg
  /-- Lemma 14.5 into the class, the locations with a faulty fragile location counted bad. -/
  sim : ∀ {F' : Finset (Fin (n' + 2))} (r : C'.AnyViewRealization blk' F'),
    ∃ r0 : C.AnyViewRealization Λ.blk
      (Λ.W.badBy (DagExRec.Wiring.countBad (Le := Le) (Lg := fun _ => Lg) t) (F'.map e) ∪
        fragBad e frag F'),
      r0.real.toViewRealization.out = r.real.toViewRealization.out

namespace CMLevelF

variable {n' : ℕ} {B' Lb' M' : Type} [Fintype B'] [DecidableEq B'] [Fintype Lb'] [DecidableEq Lb']
  [Fintype M'] [DecidableEq M'] {C' : CMCircuit n' (B' → Lb') M' Out}
  {blk' : Fin (n' + 2) → Finset B'} {C : CMCircuit n (B → Lb) M Out} {Λ : Layout n B Lk}
  {t : ℕ}

/-- The locations of `C'` in the exRec of the location `j` of `C`. -/
def exRecPre (H : CMLevelF C' blk' C Λ t Le Lg) (j : Fin (n + 2)) : Finset (Fin (n' + 2)) :=
  univ.filter fun x => H.e x ∈ Λ.W.exRec (Le := Le) (Lg := fun _ => Lg) j fun _ => false

/-- The locations of `C'` at the fragile gadget locations of the location `j` of `C`. -/
def fragPre (H : CMLevelF C' blk' C Λ t Le Lg) (j : Fin (n + 2)) : Finset (Fin (n' + 2)) :=
  univ.filter fun x => ∃ a ∈ H.frag j, H.e x = DagExRec.Site.gad (Lg := fun _ => Lg) j a

omit [Fintype Out] in
theorem fragPre_subset_exRecPre (H : CMLevelF C' blk' C Λ t Le Lg) (j : Fin (n + 2)) :
    H.fragPre j ⊆ H.exRecPre j := by
  intro x hx
  obtain ⟨a, -, ha⟩ := (mem_filter.1 hx).2
  refine mem_filter.2 ⟨mem_univ _, ?_⟩
  rw [ha, DagExRec.Wiring.mem_exRec, DagExRec.Wiring.inExRec_gad]

omit [Fintype Out] in
theorem card_exRecPre_le (H : CMLevelF C' blk' C Λ t Le Lg) (j : Fin (n + 2)) :
    #(H.exRecPre j) ≤ #(Λ.W.exRec (Le := Le) (Lg := fun _ => Lg) j fun _ => false) :=
  card_le_card_of_injOn H.e (fun _ hx => (mem_filter.1 hx).2) H.e.injective.injOn

/-- **The malignant sets of a location**: the sets of `t + 1` non-fragile locations of its
exRec, and the singletons of its fragile locations. -/
def malignant (H : CMLevelF C' blk' C Λ t Le Lg) (j : Fin (n + 2)) :
    Finset (Finset (Fin (n' + 2))) :=
  (H.exRecPre j \ H.fragPre j).powersetCard (t + 1) ∪ (H.fragPre j).image fun x => {x}

omit [Fintype Out] in
-- SKEL unit=g10.cp_fragile_level size=M route=g0 from Λ.W.exists_disjoint_witness_full (F'.map H.e) pulled back along H.e as in CMLevelV.levelReduction; for j with a fault x in fragPre j take {x} (x in the pulled-back g0 j when it meets fragPre j, any faulty fragile x otherwise); a gadget site of j lies in exRec j' only for j' = j (inExRec_gad), which gives disjointness
/-- **The bad locations have pairwise disjoint malignant witnesses in the fault path**
(Procedure 14.1 with fragile locations). -/
theorem exists_disjoint_witness (H : CMLevelF C' blk' C Λ t Le Lg)
    (F' : Finset (Fin (n' + 2))) :
    ∃ g : Fin (n + 2) → Finset (Fin (n' + 2)),
      (∀ j ∈ Λ.W.badBy (DagExRec.Wiring.countBad (Le := Le) (Lg := fun _ => Lg) t)
          (F'.map H.e) ∪ fragBad H.e H.frag F', g j ∈ H.malignant j ∧ g j ⊆ F') ∧
        ∀ j ∈ Λ.W.badBy (DagExRec.Wiring.countBad (Le := Le) (Lg := fun _ => Lg) t)
            (F'.map H.e) ∪ fragBad H.e H.frag F',
          ∀ j' ∈ Λ.W.badBy (DagExRec.Wiring.countBad (Le := Le) (Lg := fun _ => Lg) t)
              (F'.map H.e) ∪ fragBad H.e H.frag F', j ≠ j' → Disjoint (g j) (g j') := by
  sorry

/-- **The level reduction of one level with fragile locations** (Gottesman, Lemma 14.5,
Theorem 14.6, Procedure 14.1). -/
noncomputable def levelReduction (H : CMLevelF C' blk' C Λ t Le Lg) :
    LevelReduction (C'.noisyViewAny blk') (C.noisyViewAny Λ.blk) where
  bad F' := Λ.W.badBy (DagExRec.Wiring.countBad (Le := Le) (Lg := fun _ => Lg) t)
    (F'.map H.e) ∪ fragBad H.e H.frag F'
  malignant := H.malignant
  sim r := H.sim r
  exists_disjoint_witness := H.exists_disjoint_witness

-- SKEL unit=g10.cp_fragile_level size=M route=split the sum over H.malignant j by sum_union_le-type bound (Finset.sum_union_inter or sum_le_sum_of_subset with nonneg terms): pairs as LevelReduction.enumerator_le_choose_mul with E = exRecPre j \ fragPre j, card ≤ A by card_exRecPre_le; singletons by sum_image and prod_singleton
/-- **The rate of a simulated location** (Gottesman, Theorem 14.6): at most
`C(A, t + 1) q ^ (t + 1)` plus the rates of its fragile locations, `q` a bound of the rates of
the non-fragile locations of its exRec, of at most `A` locations. -/
theorem rate_le (H : CMLevelF C' blk' C Λ t Le Lg) {A : ℕ}
    (hA : ∀ j, #(Λ.W.exRec (Le := Le) (Lg := fun _ => Lg) j fun _ => false) ≤ A)
    {p : Fin (n' + 2) → ℝ} {q : ℝ} (hp0 : ∀ x, 0 ≤ p x) (hq0 : 0 ≤ q) (j : Fin (n + 2))
    (hq : ∀ x ∈ H.exRecPre j, x ∉ H.fragPre j → p x ≤ q) :
    H.levelReduction.rate p j ≤ A.choose (t + 1) * q ^ (t + 1) + ∑ x ∈ H.fragPre j, p x := by
  sorry

-- SKEL unit=g10.cp_fragile_level size=M route=LevelReduction.profileReduces with rate_le at q = r false; for kind j = false the sum over fragPre j is empty (hfrag); for kind j = true split fragPre j by kind' and use hone, hN
/-- **One level maps the two rates by `fragStep`** (Gottesman, Theorem 14.6 with two kinds of
locations): when the locations without fragile part are the ordinary ones, the non-fragile
locations of every exRec are ordinary, and the fragile locations of a location are at most one
injection and `N` ordinary locations. -/
theorem profileReduces (H : CMLevelF C' blk' C Λ t Le Lg) {A N : ℕ}
    (hA : ∀ j, #(Λ.W.exRec (Le := Le) (Lg := fun _ => Lg) j fun _ => false) ≤ A)
    (kind' : Fin (n' + 2) → Bool) (kind : Fin (n + 2) → Bool)
    (hfrag : ∀ j, kind j = false → H.frag j = ∅)
    (hord : ∀ j, ∀ x ∈ H.exRecPre j, x ∉ H.fragPre j → kind' x = false)
    (hone : ∀ j, #((H.fragPre j).filter fun x => kind' x = true) ≤ 1)
    (hN : ∀ j, #((H.fragPre j).filter fun x => kind' x = false) ≤ N)
    (I : Type*) [Fintype I] {r : Bool → ℝ} (hr : 0 ≤ r) :
    ProfileReduces I (C'.noisyViewAny blk') (C.noisyViewAny Λ.blk) kind' kind r
      (fragStep (A.choose (t + 1)) N t r) := by
  sorry

end CMLevelF

end Level

/-! ### The tower -/

section Tower

variable {Out : Type} [Fintype Out] [DecidableEq Out] {n : ℕ → ℕ}
  {B Lb M Lk Le Lg : ℕ → Type} [∀ k, Fintype (B k)] [∀ k, DecidableEq (B k)]
  [∀ k, Fintype (Lb k)] [∀ k, DecidableEq (Lb k)]
  [∀ k, Fintype (M k)] [∀ k, DecidableEq (M k)]
  [∀ k, Fintype (Lk k)] [∀ k, Fintype (Le k)] [∀ k, DecidableEq (Le k)]
  [∀ k, Fintype (Lg k)] [∀ k, DecidableEq (Lg k)]
  [∀ k, DecidableEq (Lk k)]

-- SKEL unit=g10.cp_fragile_level size=M route=exists_advNoise_zero_of_profileReduces with F = fragStep (A.choose 2) N 1, mapsTo_fragStep, CMLevelF.profileReduces at every level, x = fun _ => p; then iterate_fragStep_false and iterate_fragStep_true_le (x true + 2 (N + 1) x false = (2 N + 3) p)
/-- **`l` levels of a tower with fragile locations** (Gottesman, Theorem 10.4 with
Theorems 14.6, 14.7 and Section 13.5, `t = 1`): noise of rate `p` with `C(A, 2) p ≤ 1 / 2` on
the level `l` is simulated by noise on the level `0` whose ordinary locations have the rate
`(C(A, 2) p) ^ (2 ^ l) / C(A, 2)` and whose injections have the rate `(2 N + 3) p`. -/
theorem exists_advNoise_zero_cmTowerF (C : ∀ k, CMCircuit (n k) (B k → Lb k) (M k) Out)
    (Λ : ∀ k, Layout (n k) (B k) (Lk k))
    (H : ∀ k, CMLevelF (C (k + 1)) (Λ (k + 1)).blk (C k) (Λ k) 1 (Le k) (Lg k))
    (kind : ∀ k, Fin (n k + 2) → Bool)
    (hfrag : ∀ k j, kind k j = false → (H k).frag j = ∅)
    (hord : ∀ k j, ∀ x ∈ (H k).exRecPre j, x ∉ (H k).fragPre j → kind (k + 1) x = false)
    {N : ℕ} (hone : ∀ k j, #(((H k).fragPre j).filter fun x => kind (k + 1) x = true) ≤ 1)
    (hN : ∀ k j, #(((H k).fragPre j).filter fun x => kind (k + 1) x = false) ≤ N)
    {A : ℕ} (hA2 : 2 ≤ A)
    (hA : ∀ k j, #((Λ k).W.exRec (Le := Le k) (Lg := fun _ => Lg k) j fun _ => false) ≤ A)
    {I : Type*} [Fintype I] {p : ℝ} (hp0 : 0 ≤ p) (hp : (A.choose 2 : ℝ) * p ≤ 1 / 2) (l : ℕ)
    (ν : AdvNoise ((C l).noisyViewAny (Λ l).blk) I) (hν : ∀ L, ν.rate L ≤ p) :
    ∃ ν₀ : AdvNoise ((C 0).noisyViewAny (Λ 0).blk) I, ν₀.out = ν.out ∧
      ∀ L, ν₀.rate L ≤ if kind 0 L = true then (2 * N + 3) * p
        else 1 / (A.choose 2 : ℝ) * ((A.choose 2 : ℝ) * p) ^ 2 ^ l := by
  sorry

end Tower

end HilbertMB
