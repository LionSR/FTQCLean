/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.HilbertClassicalMemory

/-!
# Faults that see the gate chosen by the controller: the noise class of a tower with EC

`FTQCLean.FT.ExRec.HilbertClassicalMemory` models circuits with a noiseless classical memory
(`HilbertStrip.CMCircuit`) under block-local faults that may depend on the **whole** classical
memory (and on a finer realization memory), and reduces the multi-level threshold to one
hypothesis per level, `HilbertMB.CMLevel`. That noise class is too strong for a tower whose
levels contain error correction between the locations; this file introduces the class used
instead and its multi-level threshold from one-level data.

## Why `CMLevel` cannot hold with EC between the locations

In `FT(C)` the EC gadget of a link `k` (from the location `j` to the location `j₂` acting next on
its block `b`) runs at some time between the gadgets of `j` and `j₂`, and other locations of `C`
(on other blocks) run in between. Procedure 14.1 (`DagExRec.Wiring.badBy`, the criterion of
`CMLevel`) puts the faults of that EC gadget into the exRec of `j₂` alone when `j₂` is bad
(truncation, Definition 14.3), and into the exRecs of both otherwise. With faults that read the
whole memory both placements of the EC gadget fail:

* **EC before a location `j₃` on another block, `j < j₃ < j₂`.** Let `j` be good, `j₂` and `j₃`
  bad: the EC gadget of `k` (cut from the exRec of `j`) has many faults and writes the logical
  `Z̄` of `b` into its records; a faulty location of the gadget of `j₃` reads these records and
  copies the bit into its block `b'`. If `b` is half of a Bell pair with a block `b''` prepared
  and later measured by good locations, the outcomes on `b'` and `b''` agree. In a realization of
  `C` with faults at `j₂` and `j₃` only, the location `j₃` acts before any non-ideal location acts
  on `b`, so its block is independent of the Bell pair, and the outcomes agree with probability
  `1/2`.
* **EC after a measurement `j₃` of another block, `j < j₃ < EC < j₂`.** Let `j` be bad (one fault
  in its gadget, one in the EC gadget of `k`) and `j₂` good (one fault, in the same EC gadget).
  The faulty location of the EC gadget flips the logical value of `b` when the recorded outcome of
  `j₃` is `1`. In a realization of `C` with faults at `j` only, nothing non-ideal acts on `b` after
  `j₃`, so the final value of `b` cannot depend on the (fresh, uniform) outcome of `j₃`.

So for a compiled family with error correction, `CMLevel.sim` fails for some realizations in the
class `CMCircuit.noisyLocalAny`, whatever the time order of the compiled locations. In the book's
model (Definition 10.3) faults are fixed CP maps; they do not read the classical memory at all.

## The class used here

`CMCircuit.ViewRealization`: at every location `j`, the Kraus operators (and the outcomes they
report) may depend on the memory **only through the instrument the noiseless controller selects
for that location**, `C.gate j m` (for a classically controlled gate: the gate actually applied).
It contains the memory-independent faults of Definition 10.3, and is closed under the level
reduction of a compiled family: a simulated location reads the memory of the level below only
through the gate chosen for it (the controls of its transversal gadget) and through the records
its own gadgets write and read (dead afterwards, see `FTQCLean.FT.ExRec.HilbertMemoryCompile`).
The realization memory is the memory of the circuit itself.

## Main definitions

* `HilbertStrip.CMCircuit.ViewRealization` (**noisy circuit with faults seeing the selected
  gate**), `ViewRealization.toRealization` (a `CMCircuit.Realization` with `Mr = M`),
  `ViewLocalRealization` (block-local), `AnyViewRealization`, `noisyViewAny` (a `NoisyCircuit`).
* `trivialViewRealization`, `trivialViewLocalRealization`: fault-free realizations (non-vacuity).
* `HilbertMB.CMLevelV`: one level of a tower in this class (Lemma 14.5 into the class).

## Main results

* `ViewRealization.out_eq_ideal_of_empty`, `ViewRealization.isProbDist_out`.
* `ViewLocalRealization.toLocal`, `ViewLocalRealization.out_toLocal`: the class is contained in
  that of `CMCircuit.noisyLocalAny`.
* `HilbertMB.CMLevelV.levelReduction`, `CMLevelV.levelReduces`, `HilbertMB.toleratesRate_cmTowerV`,
  `HilbertMB.statDist_le_cmTowerV` (**Theorem 10.4 for circuits with noiseless classical memory
  and classical control under block-local CP faults seeing the selected gate, multi-level, from
  one-level data**).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definition 10.1 (item 5), Definitions 10.2, 10.3, 14.3, Procedure 14.1,
Theorem 10.4, Section 14.3 (Lemma 14.5, Theorems 14.6, 14.7, eqs. (14.50), (14.57)).
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertStrip

namespace CMCircuit

variable {n : ℕ} {L M Out : Type} [Fintype L] [DecidableEq L] (C : CMCircuit n L M Out)

/-! ### Faults that see the selected gate -/

/-- **A realization of the noisy circuit whose faults see the gate chosen by the controller**,
confined to the fault path `F`, with the environment `R` (Definitions 10.2, 10.3 with a noiseless
classical memory). At the location `j`, a fixed finite family of Kraus operators on the register
and the environment, chosen as a function of the instrument `C.gate j m` selected by the noiseless
controller from the memory `m` (and of nothing else in the memory); every Kraus operator reports
an outcome, from which the memory is updated noiselessly. Outside `F` the location is an ideal
location of its instrument. -/
structure ViewRealization (R : Type) [Fintype R] [DecidableEq R] (F : Finset (Fin (n + 2))) where
  /-- The initial state of the environment. -/
  env : Matrix R R ℂ
  env_psd : env.PosSemidef
  env_trace : env.trace = 1
  /-- The Kraus indices of each location. -/
  I : Fin (n + 2) → Type
  [instFintypeI : ∀ j, Fintype (I j)]
  [instDecEqI : ∀ j, DecidableEq (I j)]
  /-- The Kraus operators of the location `j`, given the selected instrument. -/
  op : ∀ j, (C.O j → Matrix L L ℂ) → I j → Matrix (L × R) (L × R) ℂ
  /-- The outcome reported by each Kraus operator, given the selected instrument. -/
  outc : ∀ j, (C.O j → Matrix L L ℂ) → I j → C.O j
  /-- Every location is trace preserving. -/
  tp : ∀ j m, ∑ k, (op j (C.gate j m) k)ᴴ * op j (C.gate j m) k = 1
  /-- Outside the fault path the locations are ideal. -/
  ideal : ∀ j ∉ F, ∀ m, IdealCM (C.gateK j m) ⟨I j, op j (C.gate j m)⟩ (outc j (C.gate j m))

attribute [instance] ViewRealization.instFintypeI ViewRealization.instDecEqI

namespace ViewRealization

variable {C} {R : Type} [Fintype R] [DecidableEq R] {F : Finset (Fin (n + 2))}

/-- The location `j` as a memory-controlled instrument. -/
def loc (r : C.ViewRealization R F) (j : Fin (n + 2)) : CKFam (L × R) M :=
  ⟨fun m => ⟨r.I j, r.op j (C.gate j m)⟩, fun m k => C.upd j m (r.outc j (C.gate j m) k)⟩

/-- **A realization with faults seeing the selected gate is a realization**, its realization
memory being the memory of the circuit. -/
def toRealization [Fintype M] [DecidableEq M] (r : C.ViewRealization R F) :
    C.Realization R F where
  Mr := M
  instFintypeMr := inferInstanceAs (Fintype M)
  instDecEqMr := inferInstanceAs (DecidableEq M)
  proj := id
  mr0 := C.m0
  proj_mr0 := rfl
  env := r.env
  env_psd := r.env_psd
  env_trace := r.env_trace
  loc := r.loc
  loc_tp j m := r.tp j m
  outc j m k := r.outc j (C.gate j m) k
  proj_nxt _ _ _ := rfl
  loc_ideal j hj m := r.ideal j hj m

/-- The outcome distribution. -/
noncomputable def out [Fintype M] [DecidableEq M] [DecidableEq Out] (r : C.ViewRealization R F)
    (o : Out) : ℝ :=
  r.toRealization.out o

theorem isProbDist_out [Fintype M] [DecidableEq M] [Fintype Out] [DecidableEq Out]
    (r : C.ViewRealization R F) :
    IsProbDist r.out :=
  r.toRealization.isProbDist_out

/-- **Without faults the realization has the ideal outcome distribution.** -/
theorem out_eq_ideal_of_empty [Fintype M] [DecidableEq M] [DecidableEq Out]
    (r : C.ViewRealization R ∅) : r.out = C.ideal :=
  r.toRealization.out_eq_ideal_of_empty

end ViewRealization

/-- **The fault-free realization in the class**: every location its ideal instrument, the
environment in a pure state, untouched. -/
noncomputable def trivialViewRealization (R : Type) [Fintype R] [DecidableEq R] (e₀ : R) :
    C.ViewRealization R ∅ where
  env := vecMulVec (Pi.single e₀ 1) (star (Pi.single e₀ 1))
  env_psd := posSemidef_vecMulVec_self_star _
  env_trace := by simp [trace, vecMulVec_apply, Pi.single_apply]
  I := C.O
  op _ g o := g o ⊗ₖ (1 : Matrix R R ℂ)
  outc _ _ o := o
  tp j m := (KFam.idealOn_extOne _).isTP (C.gate_proj j m).tp
  ideal j _ m := idealCM_extOne (C.gateK j m)

/-! ### Block-local faults -/

section Local

variable {B Lb : Type} [Fintype B] [DecidableEq B] [Fintype Lb] [DecidableEq Lb]
  (C : CMCircuit n (B → Lb) M Out) (blk : Fin (n + 2) → Finset B)

/-- **A realization with block-local faults seeing the selected gate**: every location, faulty or
not, acts only on its blocks and their environments, whatever the selected gate. -/
structure ViewLocalRealization (Eb : Type) [Fintype Eb] [DecidableEq Eb]
    (F : Finset (Fin (n + 2))) extends C.ViewRealization (B → Eb) F where
  /-- Every location acts on its blocks and their environments only. -/
  loc_local : ∀ j m k, HilbertMB.IsBlockLocal (op j (C.gate j m) k) (blk j)

/-- **A realization with block-local faults seeing the selected gate, environment of any type.** -/
structure AnyViewRealization (F : Finset (Fin (n + 2))) : Type 1 where
  /-- The environment of a block. -/
  Eb : Type
  [instFintype : Fintype Eb]
  [instDecEq : DecidableEq Eb]
  /-- The realization. -/
  real : C.ViewLocalRealization blk Eb F

attribute [instance] AnyViewRealization.instFintype AnyViewRealization.instDecEq

variable {C blk}

/-- **The class is contained in that of `noisyLocalAny`**: a realization with faults seeing the
selected gate is a realization with block-local faults. -/
def ViewLocalRealization.toLocal [Fintype M] [DecidableEq M] {Eb : Type} [Fintype Eb]
    [DecidableEq Eb]
    {F : Finset (Fin (n + 2))} (r : C.ViewLocalRealization blk Eb F) :
    C.LocalRealization blk Eb F :=
  { r.toRealization with loc_local := fun j m k => r.loc_local j m k }

theorem ViewLocalRealization.out_toLocal [Fintype M] [DecidableEq M] [DecidableEq Out]
    {Eb : Type} [Fintype Eb] [DecidableEq Eb] {F : Finset (Fin (n + 2))}
    (r : C.ViewLocalRealization blk Eb F) :
    r.toLocal.toRealization.out = r.toViewRealization.out :=
  rfl

variable (C blk)

/-- **The noisy circuit with a noiseless classical memory and block-local faults seeing the
selected gate**, environments of any type, as a `NoisyCircuit`. -/
noncomputable def noisyViewAny [Fintype M] [DecidableEq M] [Fintype Out] [DecidableEq Out] :
    NoisyCircuit.{0, 0, 1} (Fin (n + 2)) Out where
  Real F := C.AnyViewRealization blk F
  out r := r.real.toViewRealization.out
  ideal := C.ideal
  isProbDist_out r := r.real.toViewRealization.isProbDist_out
  isProbDist_ideal := C.isProbDist_ideal
  out_empty r := r.real.toViewRealization.out_eq_ideal_of_empty

variable {C blk}

/-- **Fault-free realizations with block-local faults exist** when the ideal instruments act on
the blocks of their locations. -/
noncomputable def trivialViewLocalRealization (hgate : C.GateLocal blk) (Eb : Type) [Fintype Eb]
    [DecidableEq Eb] (e₀ : B → Eb) : C.ViewLocalRealization blk Eb ∅ :=
  { C.trivialViewRealization (B → Eb) e₀ with
    loc_local := fun j m o =>
      HilbertMB.isBlockLocal_kronecker (hgate j m o) (ManyBody.isSupportedOn_one _) }

end Local

end CMCircuit

end HilbertStrip

/-! ### One level of a tower, and the multi-level threshold -/

namespace HilbertMB

open HilbertStrip

section Level

variable {Out : Type} [Fintype Out] [DecidableEq Out]
  {n : ℕ} {B Lb M : Type} [Fintype B] [DecidableEq B] [Fintype Lb] [DecidableEq Lb] [Fintype M]
  [DecidableEq M] {Lk Le Lg : Type} [Fintype Lk] [DecidableEq Lk] [Fintype Le] [DecidableEq Le]
  [Fintype Lg] [DecidableEq Lg]

/-- **One level of a tower of circuits with a noiseless classical memory, faults seeing the
selected gate** (Gottesman, Section 14.3 and Definition 10.5): the locations of `C'` are locations
of an `FT(C)` laid out by `Λ` (`e`, injective), and every realization of `C'` in the class with
faults confined to `F'` has the outcome distribution of a realization of `C` in the class with
faults confined to the bad locations of `F'` (Procedure 14.1 for at most `t` faults per exRec). -/
structure CMLevelV {n' : ℕ} {B' Lb' M' : Type} [Fintype B'] [DecidableEq B'] [Fintype Lb']
    [DecidableEq Lb'] [Fintype M'] [DecidableEq M'] (C' : CMCircuit n' (B' → Lb') M' Out)
    (blk' : Fin (n' + 2) → Finset B') (C : CMCircuit n (B → Lb) M Out) (Λ : Layout n B Lk)
    (t : ℕ) (Le Lg : Type) [Fintype Le] [DecidableEq Le] [Fintype Lg] [DecidableEq Lg] where
  /-- The location of `FT(C)` of each location of `C'`. -/
  e : Fin (n' + 2) ↪ Site n Lk Le Lg
  /-- Lemma 14.5 into the class. -/
  sim : ∀ {F' : Finset (Fin (n' + 2))} (r : C'.AnyViewRealization blk' F'),
    ∃ r0 : C.AnyViewRealization Λ.blk
      (Λ.W.badBy (DagExRec.Wiring.countBad (Le := Le) (Lg := fun _ => Lg) t) (F'.map e)),
      r0.real.toViewRealization.out = r.real.toViewRealization.out

namespace CMLevelV

variable {n' : ℕ} {B' Lb' M' : Type} [Fintype B'] [DecidableEq B'] [Fintype Lb'] [DecidableEq Lb']
  [Fintype M'] [DecidableEq M'] {C' : CMCircuit n' (B' → Lb') M' Out}
  {blk' : Fin (n' + 2) → Finset B'} {C : CMCircuit n (B → Lb) M Out} {Λ : Layout n B Lk}
  {t : ℕ}

/-- The locations of `C'` in the exRec of the location `j` of `C`. -/
def exRecPre (H : CMLevelV C' blk' C Λ t Le Lg) (j : Fin (n + 2)) : Finset (Fin (n' + 2)) :=
  univ.filter fun x => H.e x ∈ Λ.W.exRec (Le := Le) (Lg := fun _ => Lg) j fun _ => false

omit [Fintype Out] in
theorem card_exRecPre_le (H : CMLevelV C' blk' C Λ t Le Lg) (j : Fin (n + 2)) :
    #(H.exRecPre j) ≤ #(Λ.W.exRec (Le := Le) (Lg := fun _ => Lg) j fun _ => false) :=
  card_le_card_of_injOn H.e (fun _ hx => (mem_filter.1 hx).2) H.e.injective.injOn

/-- **The level reduction of one level of a tower in the class** (Gottesman, Lemma 14.5,
Theorem 14.6, Procedure 14.1). -/
noncomputable def levelReduction (H : CMLevelV C' blk' C Λ t Le Lg) :
    LevelReduction (C'.noisyViewAny blk') (C.noisyViewAny Λ.blk) where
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

theorem malignant_subset (H : CMLevelV C' blk' C Λ t Le Lg) (j : Fin (n + 2)) :
    H.levelReduction.malignant j ⊆ (H.exRecPre j).powersetCard (t + 1) :=
  subset_rfl

omit [DecidableEq Lk] in
/-- **One level of the threshold theorem in the class** (Gottesman, Theorem 14.6,
eq. (14.49)). -/
theorem levelReduces (H : CMLevelV C' blk' C Λ t Le Lg) {A : ℕ}
    (hA : ∀ j, #(Λ.W.exRec (Le := Le) (Lg := fun _ => Lg) j fun _ => false) ≤ A)
    (I : Type*) [Fintype I] {q : ℝ} (hq : 0 ≤ q) :
    LevelReduces I (C'.noisyViewAny blk') (C.noisyViewAny Λ.blk) q
      (A.choose (t + 1) * q ^ (t + 1)) := by
  classical
  exact H.levelReduction.levelReduces_choose H.exRecPre H.malignant_subset
    (fun j => (H.card_exRecPre_le j).trans (hA j)) hq

end CMLevelV

end Level

section Tower

variable {Out : Type} [Fintype Out] [DecidableEq Out] {n : ℕ → ℕ}
  {B Lb M Lk Le Lg : ℕ → Type} [∀ k, Fintype (B k)] [∀ k, DecidableEq (B k)]
  [∀ k, Fintype (Lb k)] [∀ k, DecidableEq (Lb k)]
  [∀ k, Fintype (M k)] [∀ k, DecidableEq (M k)]
  [∀ k, Fintype (Lk k)] [∀ k, Fintype (Le k)] [∀ k, DecidableEq (Le k)]
  [∀ k, Fintype (Lg k)] [∀ k, DecidableEq (Lg k)]
  [∀ k, DecidableEq (Lk k)]

omit [∀ k, DecidableEq (Lk k)] in
/-- **Theorem 10.4 for circuits with noiseless classical memory and arbitrary classical control
under block-local CP faults seeing the selected gate, multi-level, from one-level data**
(Gottesman, Theorem 10.4 with Definition 10.1 item 5, Definitions 10.2, 10.3, Theorem 14.7 and
eq. (14.50)). -/
theorem toleratesRate_cmTowerV (C : ∀ k, CMCircuit (n k) (B k → Lb k) (M k) Out)
    (Λ : ∀ k, Layout (n k) (B k) (Lk k)) {t : ℕ}
    (H : ∀ k, CMLevelV (C (k + 1)) (Λ (k + 1)).blk (C k) (Λ k) t (Le k) (Lg k))
    (ht : t ≠ 0) {A : ℕ} (hAt : t + 1 ≤ A)
    (hA : ∀ k j, #((Λ k).W.exRec (Le := Le k) (Lg := fun _ => Lg k) j fun _ => false) ≤ A)
    (I : Type*) [Fintype I] {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p < thresholdRate (A.choose (t + 1)) t) :
    ToleratesRate I (fun k => (C k).noisyViewAny (Λ k).blk) p := by
  classical
  exact toleratesRate_of_lt_thresholdRate _ (fun k => (H k).levelReduction) ht hAt
    (fun k => (H k).exRecPre) (fun k => (H k).malignant_subset)
    (fun k j => ((H k).card_exRecPre_le j).trans (hA k j)) hp0 hp

omit [∀ k, DecidableEq (Lk k)] in
/-- **The accuracy of the level `l`** of a tower in the class below the threshold (Gottesman,
Theorem 14.7, eq. (14.57)). -/
theorem statDist_le_cmTowerV (C : ∀ k, CMCircuit (n k) (B k → Lb k) (M k) Out)
    (Λ : ∀ k, Layout (n k) (B k) (Lk k)) {t : ℕ}
    (H : ∀ k, CMLevelV (C (k + 1)) (Λ (k + 1)).blk (C k) (Λ k) t (Le k) (Lg k))
    (ht : t ≠ 0) {A : ℕ} (hAt : t + 1 ≤ A)
    (hA : ∀ k j, #((Λ k).W.exRec (Le := Le k) (Lg := fun _ => Lg k) j fun _ => false) ≤ A)
    {I : Type*} [Fintype I] {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p ≤ thresholdRate (A.choose (t + 1)) t) (l : ℕ)
    (ν : AdvNoise ((C l).noisyViewAny (Λ l).blk) I) (hν : ∀ L, ν.rate L ≤ p) :
    totalVariationDistance ν.out (C 0).ideal ≤ (n 0 + 2 : ℕ) *
      (thresholdRate (A.choose (t + 1)) t * (p / thresholdRate (A.choose (t + 1)) t) ^
        ((t + 1) ^ l)) := by
  classical
  have h := tvDist_le_thresholdRate_pow_of_exRecs (fun k => (C k).noisyViewAny (Λ k).blk)
    (fun k => (H k).levelReduction) ht hAt (fun k => (H k).exRecPre)
    (fun k => (H k).malignant_subset) (fun k j => ((H k).card_exRecPre_le j).trans (hA k j))
    hp0 hp l ν hν
  rw [Fintype.card_fin] at h
  exact h

end Tower

end HilbertMB
