/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.HilbertCPTower
import FTQCLean.FT.Threshold.EnumeratorFixedPoint

/-!
# Hilbert-space towers with malignant families: the threshold of eq. (14.61)

`FTQCLean.FT.ExRec.HilbertCPTower` proves the multi-level threshold theorem under arbitrary
block-local CP faults for towers whose levels are compiled `FT(C)` with good exRecs (at most `t`
faults) correct; its threshold is the crude `C(A, t + 1) ^ (-1 / t)` of eq. (14.50). This file
replaces the count of Definition 14.4 by a family of malignant sets per location, so that the
threshold is the one of Theorem 14.7, eq. (14.61), computed from the enumerators of the family.

* `MBSim.famBad mal`: the criterion "the faults contain a member of the family `mal j`".
  `MBSim.correctFL_famBad_iff`: the exRecs that are good for it are correct exactly when every
  malignant set (`MBSim.MalignantFL`, Definition 14.7 for correctness with local filters)
  contains a member of the family. The least such family is that of the minimal malignant sets.
* `HilbertLevelMal`: one level of a tower, as `HilbertLevel`, with the criterion `famBad mal`.
  `HilbertLevel.toMal`: a level for Definition 14.4 is a level for the family of all sets of
  `t + 1` locations of an exRec.
* `HilbertLevelMal.levelReduction`: the level reduction, with malignant sets the members of the
  family (as sets of locations of the next level).
* `toleratesRate_hilbertTower_mal` (**Theorem 14.7 with the threshold of eq. (14.61), arbitrary
  block-local CP faults**): if the enumerators of the families are bounded by the polynomials of
  finitely many types of exRec, the tower tolerates every rate below all their thresholds.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definition 14.7, Procedure 14.1, Lemma 14.5, Theorem 14.6 (eq. (14.42)),
Theorem 14.7 (eq. (14.61)), Theorem 10.4.
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertMB

open HilbertStrip

/-! ### The criterion of a family of malignant sets -/

namespace MBSim

section Family

variable {n : ℕ} {Lk Le Lg : Type}

/-- **The criterion of a family of malignant sets**: the faults of the exRec of `j` contain a
member of the family `mal j` (Definition 14.7, "contains a malignant set"). -/
def famBad (mal : Fin (n + 2) → Finset (Finset (Site n Lk Le Lg))) :
    Fin (n + 2) → (Lk → Bool) → Finset (Site n Lk Le Lg) → Prop :=
  fun j _ S => ∃ M ∈ mal j, M ⊆ S

instance [DecidableEq Lk] [DecidableEq Le] [DecidableEq Lg]
    (mal : Fin (n + 2) → Finset (Finset (Site n Lk Le Lg))) (j : Fin (n + 2))
    (cut : Lk → Bool) (S : Finset (Site n Lk Le Lg)) : Decidable (famBad mal j cut S) :=
  inferInstanceAs (Decidable (∃ M ∈ mal j, M ⊆ S))

theorem not_famBad_empty {mal : Fin (n + 2) → Finset (Finset (Site n Lk Le Lg))}
    (h : ∀ j, ∅ ∉ mal j) (j : Fin (n + 2)) (cut : Lk → Bool) : ¬ famBad mal j cut ∅ := by
  rintro ⟨M, hM, hsub⟩
  exact h j (by rwa [Finset.subset_empty.mp hsub] at hM)

end Family

variable {n : ℕ} {B Lb Out : Type} [Fintype B] [DecidableEq B] [Fintype Lb] [DecidableEq Lb]
  {C : StripCircuit n (B → Lb) Out} {Lk : Type} {Λ : Layout n B Lk} {Y Rb Le Lg : Type}
  [Fintype Y] [DecidableEq Y] [Fintype Rb] [DecidableEq Rb]
  [Fintype Lk] [DecidableEq Lk] [Fintype Le] [DecidableEq Le] [Fintype Lg] [DecidableEq Lg]
  (P : MBSim C Λ (fun _ : B => Y) (B → Rb) Le Lg)

/-- **Malignant sets for correctness with local filters** (Gottesman, Definition 14.7): some
fault path whose faults in the exRec of `j` truncated by `cut` are exactly `S`, with some
admissible choice of the faulty maps, admits no data of a correct exRec (`MBSim.GoodData`) whose
logical and syndrome filters act on the blocks of `j` only. -/
def MalignantFL (j : Fin (n + 2)) (cut : Lk → Bool) (S : Finset (Site n Lk Le Lg)) : Prop :=
  ∃ (Φ : Finset (Site n Lk Le Lg)) (r : P.Realization Φ), Λ.W.faultsIn Φ j cut = S ∧
    ¬ ∃ d : GoodData P r j cut,
      Matrix.IsSupportedOn (X := fun _ : B => Lb) d.Pi (Λ.blk j) ∧
        Matrix.IsSupportedOn (X := fun _ : B => Rb) d.Pf (Λ.blk j)

variable {P}

/-- **A family of malignant sets is admissible exactly when it dominates the malignant sets**:
the exRecs whose faults contain no member of the family are correct (with local filters) if and
only if every malignant set contains a member of the family. -/
theorem correctFL_famBad_iff {mal : Fin (n + 2) → Finset (Finset (Site n Lk Le Lg))} :
    P.CorrectFL (famBad mal) ↔
      ∀ j cut S, P.MalignantFL j cut S → ∃ M ∈ mal j, M ⊆ S := by
  constructor
  · rintro hP j cut S ⟨Φ, r, rfl, hc⟩
    by_contra hb
    exact hc (hP Φ r j cut hb)
  · intro h Φ r j cut hb
    by_contra hc
    exact hb (h j cut _ ⟨Φ, r, rfl, hc⟩)

/-- **The criterion of Definition 14.4 as a family**: if the exRecs with at most `t` faults are
correct, so are the exRecs whose faults contain no set of `t + 1` locations of the exRec. -/
theorem CorrectFL.famBad_powersetCard {t : ℕ}
    (hP : P.CorrectFL (DagExRec.Wiring.countBad (Le := Le) (Lg := fun _ => Lg) t)) :
    P.CorrectFL (famBad fun j => (Λ.W.exRec j fun _ => false).powersetCard (t + 1)) := by
  intro Φ r j cut hb
  refine hP Φ r j cut fun hc => hb ?_
  obtain ⟨M, hM, hcard⟩ := exists_subset_card_eq hc
  refine ⟨M, mem_powersetCard.2 ⟨fun x hx => ?_, hcard⟩, hM⟩
  exact Λ.W.mem_exRec.2 (Λ.W.inExRec_mono (mem_filter.1 (hM hx)).2)

end MBSim

/-! ### One level of a tower with a malignant family -/

section Level

variable {Out : Type} [Fintype Out] [DecidableEq Out]
  {n : ℕ} {B Lb : Type} [Fintype B] [DecidableEq B] [Fintype Lb] [DecidableEq Lb]
  {Lk Le Lg : Type} [Fintype Lk] [DecidableEq Lk] [Fintype Le] [DecidableEq Le] [Fintype Lg]
  [DecidableEq Lg]

/-- **A simulation of a realization of the next level by `FT(C)`, for a malignant family**: as
`LevelWitness`, the exRecs whose faults contain no member of the family `mal` being correct with
local filters. -/
structure LevelWitnessMal (C : StripCircuit n (B → Lb) Out) (Λ : Layout n B Lk)
    (mal : Fin (n + 2) → Finset (Finset (Site n Lk Le Lg)))
    (Φ : Finset (Site n Lk Le Lg)) (out : Out → ℝ) : Type 1 where
  /-- The physical system of a block. -/
  Y : Type
  /-- The syndrome register of a block. -/
  Rb : Type
  [instFintypeY : Fintype Y]
  [instDecEqY : DecidableEq Y]
  [instFintypeRb : Fintype Rb]
  [instDecEqRb : DecidableEq Rb]
  /-- The block code. -/
  Q : BlockCode Y Lb Rb
  /-- The simulation `FT(C)`. -/
  P : MBSim C Λ (fun _ : B => Y) (B → Rb) Le Lg
  /-- Its \*-decoder is the product of the decoders of the blocks. -/
  dec_eq : P.dec = Q.gDec B
  /-- The exRecs whose faults contain no member of the family are correct, with local filters. -/
  correct : P.CorrectFL (MBSim.famBad mal)
  /-- The realization of the noisy `FT(C)`. -/
  real : P.Realization Φ
  /-- It has the outcome distribution `out`. -/
  out_eq : real.out = out

attribute [instance] LevelWitnessMal.instFintypeY LevelWitnessMal.instDecEqY
  LevelWitnessMal.instFintypeRb LevelWitnessMal.instDecEqRb

/-- **One level of a Hilbert-space tower with a malignant family** (Gottesman, Section 14.3 and
Definitions 10.5, 14.7): as `HilbertLevel`, every realization of `C'` with block-local faults
being a realization of the noisy `FT(C)` of a simulation whose exRecs are correct unless their
faults contain a member of the family `mal`. -/
structure HilbertLevelMal {n' : ℕ} {B' Lb' : Type} [Fintype B'] [DecidableEq B'] [Fintype Lb']
    [DecidableEq Lb'] (C' : StripCircuit n' (B' → Lb') Out) (blk' : Fin (n' + 2) → Finset B')
    (C : StripCircuit n (B → Lb) Out) (Λ : Layout n B Lk)
    (mal : Fin (n + 2) → Finset (Finset (Site n Lk Le Lg))) where
  /-- The location of `FT(C)` of each location of `C'`. -/
  e : Fin (n' + 2) ↪ Site n Lk Le Lg
  /-- The gates of `C` act on their blocks. -/
  gate_local : ∀ j, Matrix.IsSupportedOn (X := fun _ : B => Lb) (C.gate j) (Λ.blk j)
  /-- Every realization of `C'` with block-local faults is a realization of `FT(C)`. -/
  sim : ∀ {F' : Finset (Fin (n' + 2))} (r : C'.AnyLocalRealization blk' F'),
    Nonempty (LevelWitnessMal C Λ mal (F'.map e) r.real.toRealization.out)

variable {n' : ℕ} {B' Lb' : Type} [Fintype B'] [DecidableEq B'] [Fintype Lb'] [DecidableEq Lb']
  {C' : StripCircuit n' (B' → Lb') Out} {blk' : Fin (n' + 2) → Finset B'}
  {C : StripCircuit n (B → Lb) Out} {Λ : Layout n B Lk}

/-- **A level for Definition 14.4 is a level for the family of all sets of `t + 1` locations of
an exRec.** -/
def HilbertLevel.toMal {t : ℕ} (H : HilbertLevel C' blk' C Λ t Le Lg) :
    HilbertLevelMal C' blk' C Λ
      (fun j => (Λ.W.exRec (Le := Le) (Lg := fun _ => Lg) j fun _ => false).powersetCard
        (t + 1)) where
  e := H.e
  gate_local := H.gate_local
  sim r := by
    obtain ⟨w⟩ := H.sim r
    exact ⟨{ Y := w.Y, Rb := w.Rb, Q := w.Q, P := w.P, dec_eq := w.dec_eq,
              correct := w.correct.famBad_powersetCard, real := w.real, out_eq := w.out_eq }⟩

namespace HilbertLevelMal

variable {mal : Fin (n + 2) → Finset (Finset (Site n Lk Le Lg))}

/-- The members of the family of `j` as sets of locations of `C'`: the sets of locations of `C'`
whose image in `FT(C)` is a member. -/
def malPre (H : HilbertLevelMal C' blk' C Λ mal) (j : Fin (n + 2)) :
    Finset (Finset (Fin (n' + 2))) :=
  univ.filter fun T => T.map H.e ∈ mal j

omit [Fintype Out] in
theorem mem_malPre {H : HilbertLevelMal C' blk' C Λ mal} {j : Fin (n + 2)}
    {T : Finset (Fin (n' + 2))} : T ∈ H.malPre j ↔ T.map H.e ∈ mal j := by
  simp [malPre]

omit [Fintype Out] in
/-- **Disjoint witnesses** (Procedure 14.1, Section 14.4.1): the bad locations of a fault path of
`C'` have pairwise disjoint witnesses in it, each a member of the family of its location. -/
theorem exists_disjoint_witness (H : HilbertLevelMal C' blk' C Λ mal)
    (F' : Finset (Fin (n' + 2))) :
    ∃ g : Fin (n + 2) → Finset (Fin (n' + 2)),
      (∀ j ∈ Λ.W.badBy (MBSim.famBad mal) (F'.map H.e), g j ∈ H.malPre j ∧ g j ⊆ F') ∧
      ∀ j ∈ Λ.W.badBy (MBSim.famBad mal) (F'.map H.e),
        ∀ j' ∈ Λ.W.badBy (MBSim.famBad mal) (F'.map H.e), j ≠ j' → Disjoint (g j) (g j') := by
  obtain ⟨g, hg, hd⟩ := Λ.W.exists_disjoint_witnessBy (Bad := MBSim.famBad mal) (fam := mal)
    (fun _ _ _ h => h) (F'.map H.e)
  refine ⟨fun j => F'.filter fun x => H.e x ∈ g j, fun j hj => ⟨?_, filter_subset _ _⟩,
    fun j hj j' hj' hne => ?_⟩
  · obtain ⟨hgm, hgs⟩ := hg j hj
    have hmap : (F'.filter fun x => H.e x ∈ g j).map H.e = g j := by
      ext y
      simp only [mem_map, mem_filter]
      refine ⟨fun ⟨x, ⟨_, hx⟩, hxy⟩ => hxy ▸ hx, fun hy => ?_⟩
      obtain ⟨x, hx, rfl⟩ := mem_map.1 (Λ.W.faultsIn_subset _ _ _ (hgs hy))
      exact ⟨x, ⟨hx, hy⟩, rfl⟩
    exact mem_malPre.2 (hmap ▸ hgm)
  · rw [disjoint_left]
    intro x hx hx'
    exact disjoint_left.1 (hd j hj j' hj' hne) (mem_filter.1 hx).2 (mem_filter.1 hx').2

/-- **The level reduction of one level of a Hilbert-space tower with a malignant family**
(Gottesman, Lemma 14.5, Theorem 14.6, Procedure 14.1): the noisy `C'` with block-local faults
reduces to the noisy `C` with block-local faults; Procedure 14.1 marks the exRecs whose faults
contain a member of the family, and the malignant sets of a location are the members of its
family. -/
noncomputable def levelReduction (H : HilbertLevelMal C' blk' C Λ mal) :
    LevelReduction (C'.noisyLocalAny blk') (C.noisyLocalAny Λ.blk) where
  bad F' := Λ.W.badBy (MBSim.famBad mal) (F'.map H.e)
  malignant j := H.malPre j
  sim {F'} r := by
    obtain ⟨w⟩ := H.sim r
    exact ⟨(w.real.simRealLocal _ w.Q w.dec_eq H.gate_local w.correct).toAny,
      (w.real.simRealLocal_out w.Q w.dec_eq H.gate_local w.correct).trans w.out_eq⟩
  exists_disjoint_witness F' := H.exists_disjoint_witness F'

/-- The enumerator of the level reduction is at most the enumerator of the family. -/
theorem enumerator_le (H : HilbertLevelMal C' blk' C Λ mal) (j : Fin (n + 2)) {q : ℝ}
    (hq : 0 ≤ q) : H.levelReduction.enumerator j q ≤ ∑ M ∈ mal j, q ^ #M := by
  unfold LevelReduction.enumerator
  refine sum_le_sum_of_injOn (fun T => T.map H.e) (map_injective H.e).injOn
    (fun M hM => ?_) (fun T _ => by rw [card_map]) fun _ _ _ => pow_nonneg hq _
  obtain ⟨T, hT, rfl⟩ := mem_image.1 hM
  exact mem_malPre.1 hT

theorem lt_card_of_mem_malignant (H : HilbertLevelMal C' blk' C Λ mal) {t : ℕ}
    (hmal : ∀ j, ∀ M ∈ mal j, t + 1 ≤ #M) (j : Fin (n + 2))
    {T : Finset (Fin (n' + 2))} (hT : T ∈ H.levelReduction.malignant j) : t + 1 ≤ #T := by
  have h := hmal j _ (mem_malPre.mp hT)
  rwa [card_map] at h

end HilbertLevelMal

end Level

/-! ### The tower -/

section Tower

variable {Out : Type} [Fintype Out] [DecidableEq Out] {n : ℕ → ℕ} {B Lb Lk Le Lg : ℕ → Type}
  [∀ k, Fintype (B k)] [∀ k, DecidableEq (B k)] [∀ k, Fintype (Lb k)] [∀ k, DecidableEq (Lb k)]
  [∀ k, Fintype (Lk k)] [∀ k, DecidableEq (Lk k)] [∀ k, Fintype (Le k)] [∀ k, DecidableEq (Le k)]
  [∀ k, Fintype (Lg k)] [∀ k, DecidableEq (Lg k)]

/-- **Theorem 14.7 with the threshold of eq. (14.61) under arbitrary block-local CP faults,
multi-level** (Gottesman, p. 273, with Theorem 10.4 and Definitions 10.2, 10.3). Let `C k` be
circuits laid out in blocks `Λ k`, each level `C (k + 1)` with block-local faults a compiled
`FT(C k)` whose exRecs are correct unless their faults contain a member of the malignant family
`mal k` (`HilbertLevelMal`). Let every member of the families have more than `t ≥ 1` locations,
and let the enumerator `∑_{M ∈ mal k j} q ^ #M` of every location at every level be bounded by
the polynomial of eq. (14.61) of one of finitely many types of exRec `i` (counts `M i`). Then the
tower of the noisy `C k` with arbitrary block-local CP faults tolerates every rate below the
thresholds of eq. (14.61) of all the types. -/
theorem toleratesRate_hilbertTower_mal (C : ∀ k, StripCircuit (n k) (B k → Lb k) Out)
    (Λ : ∀ k, Layout (n k) (B k) (Lk k))
    (mal : ∀ k, Fin (n k + 2) → Finset (Finset (Site (n k) (Lk k) (Le k) (Lg k))))
    (H : ∀ k, HilbertLevelMal (C (k + 1)) (Λ (k + 1)).blk (C k) (Λ k) (mal k))
    {ι : Type*} [Finite ι] [Nonempty ι] (M : ι → ℕ → ℝ) (hM : ∀ i r, 0 ≤ M i r) {t A : ℕ}
    (ht : 1 ≤ t) (hmal : ∀ k j, ∀ S ∈ mal k j, t + 1 ≤ #S)
    (htype : ∀ k j, ∃ i, ∀ q, 0 ≤ q →
      ∑ S ∈ mal k j, q ^ #S ≤ MalignantEnumerator.poly (M i) t A q)
    (I : Type*) [Fintype I] {p : ℝ} (hp0 : 0 < p)
    (hp : ∀ i, p < MalignantEnumerator.fixedThreshold (M i) t A) :
    ToleratesRate I (fun k => (C k).noisyLocalAny (Λ k).blk) p :=
  MalignantEnumerator.toleratesRate_of_lt_fixedThreshold _ (fun k => (H k).levelReduction) M hM
    ht (fun k j _ hS => (H k).lt_card_of_mem_malignant (hmal k) j hS)
    (fun k j => (htype k j).imp fun _ hi q hq => ((H k).enumerator_le j hq).trans (hi q hq))
    hp0 hp

end Tower

end HilbertMB
