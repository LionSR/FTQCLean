/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.Hilbert.Memory.Sim
import FTQCLean.FT.Threshold.EnumeratorFixedPoint

/-!
# One level of a concatenated protocol in decoded coordinates, for any code

Gottesman's Theorem 14.7 is about `l` levels of concatenation of any fault-tolerant protocol. The
library proves Lemma 14.5 for circuits with measurement and classical feed-forward
(`HilbertStrip.CMCircuit`, block-local CP faults seeing the selected gate) from *decoded
rectangles* (`CMCircuit.DecRect`, `CMCircuit.simView`), and builds them for the Steane code only.
This file isolates what one level of any protocol has to provide, and proves from it Lemma 14.5,
Procedure 14.1 and Theorem 14.6 with semantic minimal malignant sets, with no reference to a
code, to a number `t` of corrected errors, or to a gate set.

## The model

* `CMCircuit.DecWitness C blk out`: decoded rectangles of the circuit `C` on a syndrome register
  per block, with an initial syndrome state, whose final readout has the distribution `out`.
  `DecWitness.CorrectAt j` (Definitions 14.5, 14.6, 14.8): the rectangle of `j` acts as an ideal
  location of the instrument of `j` on the inputs passing a filter, and the state before `j`
  passes this filter.
* `HilbertMB.DecSim C' blk' C Λ Le Lg` (**one level**): the locations of `C'` are locations of an
  `FT(C)` laid out by `Λ` (`e`), and every realization of `C'` with block-local faults, for every
  set `Bd` of locations of `C` whose leading EC gadgets are moved into their rectangles
  (Definition 14.3: the exRecs feeding them are truncated), has decoded rectangles with its
  outcome distribution (`dec`).
* `DecSim.CorrectBy Bad`: the exRecs that Procedure 14.1 with the criterion `Bad` leaves good are
  correct. For `Bad = countBad t` this is Theorem 14.1 for the protocol, the property of a
  fault-tolerant protocol over a code correcting `t` errors.
* `DecSim.MalAt t j cut S` (**malignant sets**, Definition 14.7): for some fault path that
  Procedure 14.1 truncates at `j` as `cut` and whose faults in the truncated exRec of `j` are
  exactly `S`, and some realization, the exRec of `j` is not correct. `DecSim.minMal t j`: the
  minimal sets of locations of the exRec of `j` malignant for some truncation.

## Main statements

* `CMCircuit.DecWitness.exists_view` (Lemma 14.5).
* `DecSim.levelReductionBy`: the level reduction of a criterion with a dominating family.
* `DecSim.malLevelReduction` (**Lemma 14.5, Procedure 14.1 and Theorem 14.6 with minimal
  malignant sets**): Procedure 14.1 with the criterion of Definition 14.4, the locations marked
  bad being kept only if their faults are malignant; the malignant sets of a location are the
  minimal malignant sets of its exRec.
* `DecSim.lt_card_of_mem_minMal`, `DecSim.minMal_subset_exRec`,
  `DecSim.malLevelReduction_enumerator`, `DecSim.sum_minMal_eq_poly`: the enumerator of a
  location is the polynomial `∑_{r = t + 1}^{A} M_r q ^ r` of eq. (14.61), `M_r` the number of
  minimal malignant sets of `r` locations of its exRec.

## Remark on the book

The truncations considered in `MalAt` are those of Procedure 14.1 for the criterion of
Definition 14.4 (an output link is cut when its consumer has more than `t` faults in its
truncated exRec). The book counts the minimal malignant sets of the untruncated exRec, which
needs eq. (14.15); see `FTQCLean.FT.ExRec.Hilbert.MalignantF`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 14.2–14.8, Procedure 14.1, Lemma 14.5, Theorem 14.6 (eq. (14.42)),
Theorem 14.7 (eq. (14.61)).
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertStrip

namespace CMCircuit

variable {n : ℕ} {B Lb M Out : Type} [Fintype B] [DecidableEq B] [Fintype Lb] [DecidableEq Lb]
  [Fintype M] [DecidableEq M] [DecidableEq Out]

/-- **Decoded rectangles with a given outcome distribution** (Gottesman, Lemma 14.5 in decoded
coordinates): a syndrome register `S` per block, decoded rectangles of `C` on it, an initial
state of the syndrome registers, and the outcome distribution `out` as the readout of the logical
register after all the rectangles. -/
structure DecWitness (C : CMCircuit n (B → Lb) M Out) (blk : Fin (n + 2) → Finset B)
    (out : Out → ℝ) : Type 1 where
  /-- The syndrome register of a block. -/
  S : Type
  [instFintypeS : Fintype S]
  [instDecEqS : DecidableEq S]
  /-- The decoded rectangles. -/
  R : C.DecRect blk S
  /-- The initial state of the syndrome registers. -/
  env0 : Matrix (B → S) (B → S) ℂ
  env0_psd : env0.PosSemidef
  env0_trace : env0.trace = 1
  /-- The readout of the logical register after the rectangles has the distribution `out`. -/
  out_eq : ∀ o, ∑ m, ∑ x with C.read m x = o, ∑ s,
    (R.state (C.inState ⊗ₖ env0) (n + 2) m (x, s) (x, s)).re = out o

attribute [instance] DecWitness.instFintypeS DecWitness.instDecEqS

namespace DecWitness

variable {C : CMCircuit n (B → Lb) M Out} {blk : Fin (n + 2) → Finset B} {out : Out → ℝ}

/-- **The rectangle of `j` is correct** (Gottesman, Definitions 14.5, 14.6 and 14.8, in decoded
coordinates): it has the data of a correct good rectangle (`CMCircuit.GoodLoc`) whose input
filter is passed by the decoded state before `j`. -/
def CorrectAt (w : DecWitness C blk out) (j : Fin (n + 2)) : Prop :=
  ∃ G : GoodLoc w.R j, ∀ m,
    G.Pf * w.R.state (C.inState ⊗ₖ w.env0) j.val m = w.R.state (C.inState ⊗ₖ w.env0) j.val m

/-- **Lemma 14.5 from decoded rectangles**: if the rectangles outside `Bd` are correct, the
distribution `out` is the outcome distribution of a realization of `C` with block-local faults
seeing the selected gate, confined to `Bd`. -/
theorem exists_view (w : DecWitness C blk out) (Bd : Finset (Fin (n + 2)))
    (h : ∀ j, j ∉ Bd → w.CorrectAt j) :
    ∃ r0 : C.AnyViewRealization blk Bd, r0.real.toViewRealization.out = out := by
  classical
  let G : ∀ j, j ∉ Bd → GoodLoc w.R j := fun j hj => (h j hj).choose
  refine ⟨⟨w.S, simView w.R Bd G w.env0 w.env0_psd w.env0_trace⟩, ?_⟩
  funext o
  rw [← w.out_eq o]
  exact simView_out w.R Bd G rfl (fun j hj m => (h j hj).choose_spec m) o

end DecWitness

end CMCircuit

end HilbertStrip

namespace HilbertMB

open HilbertStrip

section Level

variable {Out : Type} [Fintype Out] [DecidableEq Out]
  {n : ℕ} {B Lb M : Type} [Fintype B] [DecidableEq B] [Fintype Lb] [DecidableEq Lb] [Fintype M]
  [DecidableEq M] {Lk Le Lg : Type} [Fintype Lk] [DecidableEq Lk] [Fintype Le] [DecidableEq Le]
  [Fintype Lg] [DecidableEq Lg]

/-- **One level of a concatenated protocol, in decoded coordinates** (Gottesman, Definition 10.6
and Section 14.3): the locations of `C'` are locations of an `FT(C)` laid out by `Λ` (`e`,
injective), and every realization of `C'` with block-local faults seeing the selected gate has,
for every set `Bd` of locations of `C` (the trailing EC gadgets feeding a location of `Bd` are
moved out of the rectangle of their producer, Definition 14.3), decoded rectangles of `C` with
the outcome distribution of the realization. -/
structure DecSim {n' : ℕ} {B' Lb' M' : Type} [Fintype B'] [DecidableEq B'] [Fintype Lb']
    [DecidableEq Lb'] [Fintype M'] [DecidableEq M'] (C' : CMCircuit n' (B' → Lb') M' Out)
    (blk' : Fin (n' + 2) → Finset B') (C : CMCircuit n (B → Lb) M Out) (Λ : Layout n B Lk)
    (Le Lg : Type) : Type 1 where
  /-- The location of `FT(C)` of each location of `C'`. -/
  e : Fin (n' + 2) ↪ Site n Lk Le Lg
  /-- The decoded rectangles of a realization, truncated before the locations of `Bd`. -/
  dec : ∀ {F' : Finset (Fin (n' + 2))} (r : C'.AnyViewRealization blk' F')
    (_ : Finset (Fin (n + 2))), CMCircuit.DecWitness C Λ.blk r.real.toViewRealization.out

namespace DecSim

variable {n' : ℕ} {B' Lb' M' : Type} [Fintype B'] [DecidableEq B'] [Fintype Lb'] [DecidableEq Lb']
  [Fintype M'] [DecidableEq M'] {C' : CMCircuit n' (B' → Lb') M' Out}
  {blk' : Fin (n' + 2) → Finset B'} {C : CMCircuit n (B → Lb) M Out} {Λ : Layout n B Lk}
  (D : DecSim C' blk' C Λ Le Lg)

/-! ### Procedure 14.1 with a criterion -/

/-- **The exRecs that Procedure 14.1 with the criterion `Bad` leaves good are correct**
(Gottesman, Theorem 14.1 when `Bad` is the criterion of Definition 14.4): for every fault path
and every realization, with the truncation that the procedure decides. -/
def CorrectBy (Bad : Fin (n + 2) → (Lk → Bool) → Finset (Site n Lk Le Lg) → Prop)
    [∀ j cut S, Decidable (Bad j cut S)] : Prop :=
  ∀ {F' : Finset (Fin (n' + 2))} (r : C'.AnyViewRealization blk' F') (j : Fin (n + 2)),
    j ∉ Λ.W.badBy Bad (F'.map D.e) → (D.dec r (Λ.W.badBy Bad (F'.map D.e))).CorrectAt j

/-- The sets of locations of `C'` whose image in `FT(C)` is a member of the family `fam`. -/
def pre (fam : Finset (Finset (Site n Lk Le Lg))) : Finset (Finset (Fin (n' + 2))) :=
  univ.filter fun T => T.map D.e ∈ fam

omit [Fintype Out] [Fintype Lk] [Fintype Le] [Fintype Lg] in
theorem mem_pre {fam : Finset (Finset (Site n Lk Le Lg))} {T : Finset (Fin (n' + 2))} :
    T ∈ D.pre fam ↔ T.map D.e ∈ fam := by
  simp [pre]

omit [Fintype Out] [Fintype Lk] [Fintype Le] [Fintype Lg] in
/-- **Disjoint witnesses pulled back to `C'`**: if every location of a set `T` of bad locations of
the image of a fault path of `C'` (Procedure 14.1 with the criterion `Bad`) has a member of its
family among the faults of its exRec as truncated by the procedure, these members are the images
of pairwise disjoint sets of faults of the fault path. -/
theorem exists_disjoint_pullback
    {Bad : Fin (n + 2) → (Lk → Bool) → Finset (Site n Lk Le Lg) → Prop}
    [∀ j cut S, Decidable (Bad j cut S)] {fam : Fin (n + 2) → Finset (Finset (Site n Lk Le Lg))}
    (F' : Finset (Fin (n' + 2))) {T : Finset (Fin (n + 2))}
    (hT : T ⊆ Λ.W.badBy Bad (F'.map D.e))
    (hex : ∀ j ∈ T, ∃ U ∈ fam j,
      U ⊆ Λ.W.faultsIn (F'.map D.e) j (Λ.W.cutBy Bad (F'.map D.e) j)) :
    ∃ g : Fin (n + 2) → Finset (Fin (n' + 2)),
      (∀ j ∈ T, g j ∈ D.pre (fam j) ∧ g j ⊆ F') ∧
      ∀ j ∈ T, ∀ j' ∈ T, j ≠ j' → Disjoint (g j) (g j') := by
  classical
  let u : Fin (n + 2) → Finset (Site n Lk Le Lg) := fun j =>
    if hj : j ∈ T then (hex j hj).choose else ∅
  have hu : ∀ j (hj : j ∈ T), u j ∈ fam j ∧
      u j ⊆ Λ.W.faultsIn (F'.map D.e) j (Λ.W.cutBy Bad (F'.map D.e) j) :=
    fun j hj => by simpa only [u, dite_eq_left hj] using (hex j hj).choose_spec
  refine ⟨fun j => F'.filter fun x => D.e x ∈ u j,
    fun j hj => ⟨D.mem_pre.mpr ?_, filter_subset _ _⟩, fun j hj j' hj' hne => ?_⟩
  · have h : (F'.filter fun x => D.e x ∈ u j).map D.e = (F'.map D.e).filter (· ∈ u j) := by
      rw [filter_map]
      rfl
    rw [h, filter_mem_eq_inter, inter_eq_right.mpr ((hu j hj).2.trans (Λ.W.faultsIn_subset _ _ _))]
    exact (hu j hj).1
  · refine disjoint_left.mpr fun x hx hx' => disjoint_left.mp
      ((Λ.W.disjoint_faultsIn_of_mem_badBy (hT hj) (hT hj') hne).mono (hu j hj).2 (hu j' hj').2)
      (mem_filter.mp hx).2 (mem_filter.mp hx').2

omit [Fintype Out] [Fintype Lk] [Fintype Le] [Fintype Lg] in
/-- **Disjoint witnesses** (Procedure 14.1, Section 14.4.1): if every set satisfying the
criterion contains a member of the family of its location, the bad locations of a fault path of
`C'` have pairwise disjoint witnesses in it, each a member of the family of its location. -/
theorem exists_disjoint_witnessBy
    {Bad : Fin (n + 2) → (Lk → Bool) → Finset (Site n Lk Le Lg) → Prop}
    [∀ j cut S, Decidable (Bad j cut S)] {fam : Fin (n + 2) → Finset (Finset (Site n Lk Le Lg))}
    (hfam : ∀ j cut S, Bad j cut S → ∃ U ∈ fam j, U ⊆ S) (F' : Finset (Fin (n' + 2))) :
    ∃ g : Fin (n + 2) → Finset (Fin (n' + 2)),
      (∀ j ∈ Λ.W.badBy Bad (F'.map D.e), g j ∈ D.pre (fam j) ∧ g j ⊆ F') ∧
      ∀ j ∈ Λ.W.badBy Bad (F'.map D.e), ∀ j' ∈ Λ.W.badBy Bad (F'.map D.e), j ≠ j' →
        Disjoint (g j) (g j') :=
  D.exists_disjoint_pullback F' subset_rfl fun j hj => hfam j _ _ (Λ.W.mem_badBy_iff.mp hj)

/-- **The level reduction of a criterion** (Gottesman, Lemma 14.5, Procedure 14.1): if the exRecs
that Procedure 14.1 with the criterion `Bad` leaves good are correct, and every set satisfying
the criterion contains a member of the family of its location, the noisy `C'` reduces to the
noisy `C`, with the members of the families as malignant sets. -/
noncomputable def levelReductionBy
    (Bad : Fin (n + 2) → (Lk → Bool) → Finset (Site n Lk Le Lg) → Prop)
    [∀ j cut S, Decidable (Bad j cut S)] (hc : D.CorrectBy Bad)
    (fam : Fin (n + 2) → Finset (Finset (Site n Lk Le Lg)))
    (hfam : ∀ j cut S, Bad j cut S → ∃ U ∈ fam j, U ⊆ S) :
    LevelReduction (C'.noisyViewAny blk') (C.noisyViewAny Λ.blk) where
  bad F' := Λ.W.badBy Bad (F'.map D.e)
  malignant j := D.pre (fam j)
  sim r := (D.dec r _).exists_view _ fun j hj => hc r j hj
  exists_disjoint_witness F' := D.exists_disjoint_witnessBy hfam F'

omit [Fintype Lk] [Fintype Le] [Fintype Lg] in
/-- The enumerator of the level reduction of a criterion is at most that of the family. -/
theorem levelReductionBy_enumerator_le
    (Bad : Fin (n + 2) → (Lk → Bool) → Finset (Site n Lk Le Lg) → Prop)
    [∀ j cut S, Decidable (Bad j cut S)] (hc : D.CorrectBy Bad)
    (fam : Fin (n + 2) → Finset (Finset (Site n Lk Le Lg)))
    (hfam : ∀ j cut S, Bad j cut S → ∃ U ∈ fam j, U ⊆ S) (j : Fin (n + 2)) {q : ℝ}
    (hq : 0 ≤ q) :
    (D.levelReductionBy Bad hc fam hfam).enumerator j q ≤ ∑ U ∈ fam j, q ^ #U := by
  change ∑ T ∈ D.pre (fam j), q ^ #T ≤ _
  calc ∑ T ∈ D.pre (fam j), q ^ #T
      = ∑ U ∈ (D.pre (fam j)).map (mapEmbedding D.e).toEmbedding, q ^ #U := by
        simp only [sum_map, RelEmbedding.coe_toEmbedding, mapEmbedding_apply, card_map]
    _ ≤ ∑ U ∈ fam j, q ^ #U := by
      refine sum_le_sum_of_subset_of_nonneg (fun U hU => ?_) fun _ _ _ => pow_nonneg hq _
      obtain ⟨T, hT, rfl⟩ := mem_map.mp hU
      exact D.mem_pre.mp hT

/-! ### Malignant sets (Definition 14.7) -/

/-- **Malignant sets of locations** (Gottesman, Definition 14.7) of the exRec of `j` truncated
by `cut`, for a protocol correcting `t` errors: for some fault path which Procedure 14.1 (with
the criterion of Definition 14.4) truncates at `j` as `cut` and whose faults in the truncated
exRec of `j` are exactly `S`, and some realization with block-local faults, the exRec of `j` is
not correct. -/
def MalAt (t : ℕ) (j : Fin (n + 2)) (cut : Lk → Bool) (S : Finset (Site n Lk Le Lg)) : Prop :=
  ∃ (F' : Finset (Fin (n' + 2))) (r : C'.AnyViewRealization blk' F'),
    Λ.W.cutBy (DagExRec.Wiring.countBad (Le := Le) (Lg := fun _ => Lg) t) (F'.map D.e) j = cut ∧
    Λ.W.faultsIn (F'.map D.e) j cut = S ∧
    ¬ (D.dec r (Λ.W.badBy (DagExRec.Wiring.countBad (Le := Le) (Lg := fun _ => Lg) t)
      (F'.map D.e))).CorrectAt j

/-- Malignant for the exRec of `j`, truncated in some way. -/
def AnyMal (t : ℕ) (j : Fin (n + 2)) (S : Finset (Site n Lk Le Lg)) : Prop :=
  ∃ cut : Lk → Bool, D.MalAt t j cut S

open scoped Classical in
/-- **The minimal malignant sets** of the location `j` (Gottesman, Definition 14.7 and
eqs. (14.42), (14.61)): the sets of locations of its exRec that are malignant for the exRec,
truncated in some way, and contain no smaller such set. -/
noncomputable def minMal (t : ℕ) (j : Fin (n + 2)) : Finset (Finset (Site n Lk Le Lg)) :=
  (Λ.W.exRec j fun _ => false).powerset.filter fun U =>
    D.AnyMal t j U ∧ ∀ U' ⊂ U, ¬ D.AnyMal t j U'

open scoped Classical in
/-- **The bad locations of Procedure 14.1, kept when their faults are malignant**: the locations
whose exRec, truncated as Procedure 14.1 decides for the criterion of Definition 14.4, has more
than `t` faults forming a malignant set. -/
noncomputable def badMal (t : ℕ) (F' : Finset (Fin (n' + 2))) : Finset (Fin (n + 2)) :=
  (Λ.W.badBy (DagExRec.Wiring.countBad (Le := Le) (Lg := fun _ => Lg) t) (F'.map D.e)).filter
    fun j => D.MalAt t j
      (Λ.W.cutBy (DagExRec.Wiring.countBad (Le := Le) (Lg := fun _ => Lg) t) (F'.map D.e) j)
      (Λ.W.faultsIn (F'.map D.e) j
        (Λ.W.cutBy (DagExRec.Wiring.countBad (Le := Le) (Lg := fun _ => Lg) t) (F'.map D.e) j))

variable {D}

omit [Fintype Out] in
theorem mem_minMal {t : ℕ} {j : Fin (n + 2)} {U : Finset (Site n Lk Le Lg)} :
    U ∈ D.minMal t j ↔ U ⊆ (Λ.W.exRec j fun _ => false) ∧ D.AnyMal t j U ∧
      ∀ U' ⊂ U, ¬ D.AnyMal t j U' := by
  classical
  unfold minMal
  rw [mem_filter, mem_powerset]

omit [Fintype Out] in
/-- The minimal malignant sets of a location lie in its exRec. -/
theorem minMal_subset_exRec {t : ℕ} {j : Fin (n + 2)} {U : Finset (Site n Lk Le Lg)}
    (hU : U ∈ D.minMal t j) : U ⊆ Λ.W.exRec j fun _ => false :=
  (mem_minMal.mp hU).1

omit [Fintype Out] [Fintype Lk] [DecidableEq Lk] [Fintype Le] [DecidableEq Le] [Fintype Lg]
  [DecidableEq Lg] in
/-- **The exRecs that are not malignant are correct**: with the truncation of Procedure 14.1 for
the criterion of Definition 14.4, a location outside `badMal` has a correct rectangle, if the
good exRecs are correct. -/
theorem correctAt_of_notMem_badMal {t : ℕ}
    (hc : D.CorrectBy (DagExRec.Wiring.countBad (Le := Le) (Lg := fun _ => Lg) t))
    {F' : Finset (Fin (n' + 2))} (r : C'.AnyViewRealization blk' F') {j : Fin (n + 2)}
    (hj : j ∉ D.badMal t F') :
    (D.dec r (Λ.W.badBy (DagExRec.Wiring.countBad (Le := Le) (Lg := fun _ => Lg) t)
      (F'.map D.e))).CorrectAt j := by
  classical
  by_contra h
  by_cases hb : j ∈ Λ.W.badBy (DagExRec.Wiring.countBad (Le := Le) (Lg := fun _ => Lg) t)
      (F'.map D.e)
  · exact hj (mem_filter.mpr ⟨hb, F', r, rfl, rfl, h⟩)
  · exact h (hc r j hb)

omit [DecidableEq Lk] [DecidableEq Le] [DecidableEq Lg] [Fintype Out] [Fintype Lk]
  [Fintype Le] [Fintype Lg] in
/-- **Malignant sets have more than `t` locations** when the good exRecs are correct
(Theorem 14.1 rephrased, Section 14.3.3). -/
theorem MalAt.lt_card {t : ℕ}
    (hc : D.CorrectBy (DagExRec.Wiring.countBad (Le := Le) (Lg := fun _ => Lg) t))
    {j : Fin (n + 2)} {cut : Lk → Bool} {S : Finset (Site n Lk Le Lg)}
    (h : D.MalAt t j cut S) : t + 1 ≤ #S := by
  obtain ⟨F', r, hcut, hS, hn⟩ := h
  by_contra hlt
  refine hn (hc r j fun hj => hlt ?_)
  have h := Λ.W.mem_badBy_iff.mp hj
  rwa [hcut, hS] at h

omit [DecidableEq Lk] [DecidableEq Le] [DecidableEq Lg] [Fintype Out] in
/-- A malignant set lies in the untruncated exRec of its location, and in the image of the
locations of `C'`. -/
theorem MalAt.subset {t : ℕ} {j : Fin (n + 2)} {cut : Lk → Bool}
    {S : Finset (Site n Lk Le Lg)} (h : D.MalAt t j cut S) :
    S ⊆ (Λ.W.exRec j fun _ => false) ∧ ∀ x ∈ S, x ∈ Set.range D.e := by
  obtain ⟨F', r, -, rfl, -⟩ := h
  refine ⟨fun x hx => Λ.W.mem_exRec.mpr (Λ.W.inExRec_mono (mem_filter.mp hx).2), fun x hx => ?_⟩
  obtain ⟨y, -, rfl⟩ := mem_map.mp (Λ.W.faultsIn_subset _ _ _ hx)
  exact Set.mem_range_self y

omit [Fintype Out] in
/-- Every malignant set contains a minimal malignant set of the exRec. -/
theorem exists_minMal_subset {t : ℕ} {j : Fin (n + 2)} {cut : Lk → Bool}
    {S : Finset (Site n Lk Le Lg)} (h : D.MalAt t j cut S) : ∃ U ∈ D.minMal t j, U ⊆ S := by
  obtain ⟨U, hUS, hU, hmin⟩ :=
    PauliFrame.LocatedProtocol.exists_minimal_subset (D.AnyMal t j) ⟨cut, h⟩
  exact ⟨U, mem_minMal.mpr ⟨hUS.trans h.subset.1, hU, hmin⟩, hUS⟩

omit [Fintype Out] in
/-- **Minimal malignant sets have more than `t` locations** when the good exRecs are correct. -/
theorem lt_card_of_mem_minMal {t : ℕ}
    (hc : D.CorrectBy (DagExRec.Wiring.countBad (Le := Le) (Lg := fun _ => Lg) t))
    {j : Fin (n + 2)} {U : Finset (Site n Lk Le Lg)} (hU : U ∈ D.minMal t j) : t + 1 ≤ #U := by
  obtain ⟨cut, h⟩ := (mem_minMal.mp hU).2.1
  exact h.lt_card hc

omit [Fintype Out] in
/-- **Disjoint minimal malignant witnesses** (Procedure 14.1, Section 14.4.1, with
Definition 14.7): the locations of `badMal` have pairwise disjoint witnesses in the fault path,
each the preimage of a minimal malignant set of its location. -/
theorem exists_disjoint_witness_minMal (D : DecSim C' blk' C Λ Le Lg) (t : ℕ)
    (F' : Finset (Fin (n' + 2))) :
    ∃ g : Fin (n + 2) → Finset (Fin (n' + 2)),
      (∀ j ∈ D.badMal t F', g j ∈ D.pre (D.minMal t j) ∧ g j ⊆ F') ∧
      ∀ j ∈ D.badMal t F', ∀ j' ∈ D.badMal t F', j ≠ j' → Disjoint (g j) (g j') := by
  classical
  exact D.exists_disjoint_pullback F' (filter_subset _ _) fun j hj =>
    exists_minMal_subset (mem_filter.mp hj).2

variable (D)

/-- **Level reduction with minimal malignant sets** (Gottesman, Lemma 14.5, Procedure 14.1 and
Theorem 14.6, eq. (14.42)) for one level of a protocol whose good exRecs (at most `t` faults) are
correct: the noisy `C'` with block-local faults reduces to the noisy `C` with block-local faults;
a location is bad when Procedure 14.1 marks it and its faults are malignant, and the malignant
sets of a location are the minimal malignant sets of its exRec. -/
noncomputable def malLevelReduction (t : ℕ)
    (hc : D.CorrectBy (DagExRec.Wiring.countBad (Le := Le) (Lg := fun _ => Lg) t)) :
    LevelReduction (C'.noisyViewAny blk') (C.noisyViewAny Λ.blk) where
  bad F' := D.badMal t F'
  malignant j := D.pre (D.minMal t j)
  sim r := (D.dec r _).exists_view _ fun _ hj => correctAt_of_notMem_badMal hc r hj
  exists_disjoint_witness F' := exists_disjoint_witness_minMal D t F'

variable {D}

theorem lt_card_of_mem_malLevelReduction {t : ℕ}
    (hc : D.CorrectBy (DagExRec.Wiring.countBad (Le := Le) (Lg := fun _ => Lg) t))
    {j : Fin (n + 2)} {T : Finset (Fin (n' + 2))}
    (hT : T ∈ (D.malLevelReduction t hc).malignant j) : t + 1 ≤ #T := by
  have h := lt_card_of_mem_minMal hc (D.mem_pre.mp hT)
  rwa [card_map] at h

/-- **The enumerator of a location is the enumerator of its minimal malignant sets**: every
minimal malignant set consists of locations of `C'`. -/
theorem malLevelReduction_enumerator {t : ℕ}
    (hc : D.CorrectBy (DagExRec.Wiring.countBad (Le := Le) (Lg := fun _ => Lg) t))
    (j : Fin (n + 2)) (q : ℝ) :
    (D.malLevelReduction t hc).enumerator j q = ∑ U ∈ D.minMal t j, q ^ #U := by
  change ∑ T ∈ D.pre (D.minMal t j), q ^ #T = _
  refine sum_bij (fun T _ => T.map D.e) (fun T hT => D.mem_pre.mp hT)
    (fun _ _ _ _ h => map_injective D.e h) (fun U hU => ?_) fun T _ => by rw [card_map]
  obtain ⟨cut, h⟩ := (mem_minMal.mp hU).2.1
  obtain ⟨T, -, rfl⟩ := (subset_map_iff (t := univ)).mp fun x hx => by
    obtain ⟨y, rfl⟩ := h.subset.2 x hx
    exact mem_map_of_mem _ (mem_univ y)
  exact ⟨T, D.mem_pre.mpr hU, rfl⟩

omit [Fintype Out] in
/-- **The enumerator of the minimal malignant sets is the polynomial of eq. (14.61)**
(Gottesman, Theorem 14.7): if the good exRecs are correct and the exRec of `j` has at most `A`
locations, `∑_{U minimal malignant} q ^ #U = ∑_{r = t + 1}^{A} M_r q ^ r` with `M_r` the number
of minimal malignant sets of `r` locations. -/
theorem sum_minMal_eq_poly {t A : ℕ}
    (hc : D.CorrectBy (DagExRec.Wiring.countBad (Le := Le) (Lg := fun _ => Lg) t))
    (j : Fin (n + 2))
    (hA : #(Λ.W.exRec (Le := Le) (Lg := fun _ => Lg) j fun _ => false) ≤ A) (q : ℝ) :
    ∑ U ∈ D.minMal t j, q ^ #U =
      MalignantEnumerator.poly (fun r => (#((D.minMal t j).filter fun U => #U = r) : ℝ)) t A
        q := by
  rw [MalignantEnumerator.poly, ← sum_fiberwise_of_maps_to (t := Icc (t + 1) A) (g := card)
    fun U hU => mem_Icc.mpr ⟨lt_card_of_mem_minMal hc hU,
      (card_le_card (minMal_subset_exRec hU)).trans hA⟩]
  refine sum_congr rfl fun r _ => ?_
  rw [sum_congr rfl fun U hU => by rw [(mem_filter.mp hU).2], sum_const, nsmul_eq_mul]

omit [Fintype Out] in
/-- The number of minimal malignant sets of `r` locations is at most the number of sets of `r`
locations of the exRec (Gottesman, eq. (14.31)), and vanishes for `r ≤ t`. -/
theorem card_minMal_filter_le {t : ℕ}
    (hc : D.CorrectBy (DagExRec.Wiring.countBad (Le := Le) (Lg := fun _ => Lg) t))
    (j : Fin (n + 2)) (r : ℕ) :
    #((D.minMal t j).filter fun U => #U = r) ≤
        (#(Λ.W.exRec (Le := Le) (Lg := fun _ => Lg) j fun _ => false)).choose r ∧
      (r ≤ t → #((D.minMal t j).filter fun U => #U = r) = 0) := by
  refine ⟨?_, fun hr => card_eq_zero.mpr (filter_eq_empty_iff.mpr fun U hU hUr => ?_)⟩
  · rw [← card_powersetCard]
    exact card_le_card fun U hU => mem_powersetCard.mpr
      ⟨minMal_subset_exRec (mem_filter.mp hU).1, (mem_filter.mp hU).2⟩
  · have := lt_card_of_mem_minMal hc hU
    omega

end DecSim

end Level

end HilbertMB
