/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.Hilbert.Benign
import FTQCLean.FT.ExRec.Hilbert.PerBlockProtocol
import FTQCLean.FT.Threshold.EnumeratorFixedPoint

/-!
# Theorem 14.6 in Hilbert space with minimal malignant sets, per-block preparation

`FTQCLean.FT.ExRec.Hilbert.Benign` proves Gottesman's Theorem 14.6 with the bound (14.42), per
location rates and minimal malignant sets, for multi-block simulations whose blocks are all
prepared at the first location (`MBSim.Correct`). This file proves it for simulations with
per-block preparation (`MBSim.CorrectF`, blocks prepared lazily), and so for `FT(C)` assembled
from the gadgets of a fault-tolerant protocol of Definition 10.5 (`FTSpec.ftSim`), where
`FTSpec.ftSim_levelReduces` only gave the uniform bound `C(A, t + 1) q ^ (t + 1)`.

## The model

* **Correctness of one exRec in one realization** (`Realization.CorrectAtF`): the data
  `MBSim.GoodData` of a correct exRec with fresh blocks exist (Definitions 14.5, 14.6, 14.8).
* **Malignant sets** (`MBSim.MalignantF`, Definition 14.7): `S` is malignant for the exRec of
  `j` truncated by `cut` when some fault path whose faults in the exRec are exactly `S`, with some
  admissible (trace-preserving completely positive, block-local) choice of the faulty maps, makes
  the exRec incorrect.
* Procedure 14.1 is run with the criterion "the faults of the (truncated) exRec form a malignant
  set"; `MBSim.correctF_malignantF` shows that the exRecs it leaves are correct, with no
  hypothesis.
* **Minimal malignant sets** (`MBSim.minMalF`): the minimal sets of locations of the exRec of `j`
  that are malignant for some truncation of it.

## Main statements

* `HilbertMB.MBSim.malReduce_rateF` (**Theorem 14.6**, eq. (14.42), every multi-block simulation
  with per-block preparation): the simulating noise has the rate
  `∑_{M minimal malignant} ∏_{l ∈ M} p_l` at every location.
* `HilbertMB.MBSim.exists_reduced_noise_minMalF`: the same on the noisy `FT(C)` of the criterion
  of Definition 14.4 (the noisy circuit of `FTSpec.ftSim_levelReduces`), with
  `t + 1 ≤ #M` for every minimal malignant set.
* `HilbertMB.BlockCode.FTSpec.ftSim_exists_reduced_noise_minMal` (**Theorem 14.6 for `FT(C)`
  built from a protocol**).
* `HilbertMB.MBSim.malLevelReduces_of_enumerator_leF` (Theorem 14.7, one level, exact
  enumerators), `HilbertMB.MBSim.malEnumeratorF_eq_poly` (the enumerator is the polynomial of
  eq. (14.61)).

## Remark on the book

The book sums over the minimal malignant sets of the untruncated exRec. As in
`FTQCLean.FT.ExRec.Malignant`, the family here contains the minimal sets malignant for any
truncation; `FTQCLean.FT.ExRec.Hilbert.MalignantUntrunc` proves that the two families coincide
when a fault-free EC gadget followed by the \*-decoder is the \*-decoder (eq. (14.15)).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 14.4–14.8, Procedure 14.1, Lemma 14.5, Theorem 14.6 (eq. (14.42)),
Theorem 14.7 (eq. (14.61)).
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertMB

namespace MBSim

open HilbertStrip

variable {n : ℕ} {L Out : Type} [Fintype L] [DecidableEq L] {C : StripCircuit n L Out}
  {B Lk : Type} {Λ : Layout n B Lk} {Xb : B → Type} [Fintype B] [DecidableEq B]
  [∀ b, Fintype (Xb b)] [∀ b, DecidableEq (Xb b)] {R Le Lg : Type} [Fintype R] [DecidableEq R]
  [Fintype Lk] [DecidableEq Lk] [Fintype Le] [DecidableEq Le] [Fintype Lg] [DecidableEq Lg]
  (P : MBSim C Λ Xb R Le Lg)

/-! ### Malignant sets for exRecs with fresh blocks (Definition 14.7) -/

variable {P} in
/-- **Correctness of the exRec of `j`, truncated by `cut`, in one realization, with fresh blocks**
(Gottesman, Definitions 14.5, 14.6 and 14.8, operator form): the data of `MBSim.GoodData`
exist. -/
def Realization.CorrectAtF {Φ : Finset (Site n Lk Le Lg)} (r : P.Realization Φ)
    (j : Fin (n + 2)) (cut : Lk → Bool) : Prop :=
  Nonempty (GoodData P r j cut)

/-- **Malignant sets of locations** (Gottesman, Definition 14.7) for the exRec of `j` truncated by
`cut`, in a simulation with per-block preparation: some fault path whose faults in the exRec are
exactly `S`, with some admissible choice of the faulty maps, makes the exRec incorrect. -/
def MalignantF (j : Fin (n + 2)) (cut : Lk → Bool) (S : Finset (Site n Lk Le Lg)) : Prop :=
  ∃ (Φ : Finset (Site n Lk Le Lg)) (r : P.Realization Φ), Λ.W.faultsIn Φ j cut = S ∧
    ¬ r.CorrectAtF j cut

noncomputable instance (j : Fin (n + 2)) (cut : Lk → Bool) (S : Finset (Site n Lk Le Lg)) :
    Decidable (P.MalignantF j cut S) :=
  Classical.propDecidable _

/-- **The exRecs that are not malignant are correct**, for every multi-block simulation and with
no hypothesis: `MBSim.CorrectF` holds for the criterion of Definition 14.7. -/
theorem correctF_malignantF : P.CorrectF P.MalignantF := fun Φ r j cut h => by
  by_contra hc
  exact h ⟨Φ, r, rfl, hc⟩

variable {P}

/-- **Malignant sets are bad for every criterion whose good exRecs are correct** (Section 14.3.3:
Theorem 14.1 says that every set of at most `t` locations of an exRec is benign). -/
theorem MalignantF.bad {Bad : Fin (n + 2) → (Lk → Bool) → Finset (Site n Lk Le Lg) → Prop}
    (hP : P.CorrectF Bad) {j : Fin (n + 2)} {cut : Lk → Bool} {S : Finset (Site n Lk Le Lg)}
    (h : P.MalignantF j cut S) : Bad j cut S := by
  obtain ⟨Φ, r, rfl, hc⟩ := h
  by_contra hb
  exact hc (hP Φ r j cut hb)

/-- The empty set is benign when the fault-free exRecs are correct. -/
theorem not_malignantF_empty
    {Bad : Fin (n + 2) → (Lk → Bool) → Finset (Site n Lk Le Lg) → Prop}
    (hP : P.CorrectF Bad) (hBad : ∀ j cut, ¬ Bad j cut ∅) (j : Fin (n + 2)) (cut : Lk → Bool) :
    ¬ P.MalignantF j cut ∅ :=
  fun h => hBad j cut (h.bad hP)

/-- A malignant set lies in the exRec, truncated as it is. -/
theorem MalignantF.subset_exRec_cut {j : Fin (n + 2)} {cut : Lk → Bool}
    {S : Finset (Site n Lk Le Lg)} (h : P.MalignantF j cut S) : S ⊆ Λ.W.exRec j cut := by
  obtain ⟨Φ, -, rfl, -⟩ := h
  intro x hx
  exact Λ.W.mem_exRec.mpr (mem_filter.mp hx).2

/-- A malignant set lies in the untruncated exRec. -/
theorem MalignantF.subset_exRec {j : Fin (n + 2)} {cut : Lk → Bool}
    {S : Finset (Site n Lk Le Lg)} (h : P.MalignantF j cut S) :
    S ⊆ Λ.W.exRec j fun _ => false := by
  obtain ⟨Φ, -, rfl, -⟩ := h
  intro x hx
  exact Λ.W.mem_exRec.mpr (Λ.W.inExRec_mono (mem_filter.mp hx).2)

/-! ### Minimal malignant sets and Theorem 14.6 -/

variable (P)

/-- Malignant for the exRec of `j`, truncated in some way. -/
def AnyMalF (j : Fin (n + 2)) (S : Finset (Site n Lk Le Lg)) : Prop :=
  ∃ cut : Lk → Bool, P.MalignantF j cut S

open scoped Classical in
/-- **The minimal malignant sets** of the location `j` (Gottesman, Definition 14.7 and
eq. (14.42)) in a simulation with per-block preparation: the sets of locations of its exRec that
are malignant for the exRec, untruncated or truncated in some way, and contain no smaller such
set. -/
noncomputable def minMalF (j : Fin (n + 2)) : Finset (Finset (Site n Lk Le Lg)) :=
  (Λ.W.exRec j fun _ => false).powerset.filter fun M =>
    P.AnyMalF j M ∧ ∀ M' ⊂ M, ¬ P.AnyMalF j M'

variable {P}

theorem mem_minMalF {j : Fin (n + 2)} {M : Finset (Site n Lk Le Lg)} :
    M ∈ P.minMalF j ↔ M ⊆ (Λ.W.exRec j fun _ => false) ∧ P.AnyMalF j M ∧
      ∀ M' ⊂ M, ¬ P.AnyMalF j M' := by
  classical
  unfold minMalF
  rw [mem_filter, mem_powerset]

/-- Every malignant set contains a minimal malignant set of the exRec. -/
theorem exists_minMalF_subset {j : Fin (n + 2)} {cut : Lk → Bool}
    {S : Finset (Site n Lk Le Lg)} (h : P.MalignantF j cut S) : ∃ M ∈ P.minMalF j, M ⊆ S := by
  obtain ⟨M, hMS, hQ, hmin⟩ :=
    PauliFrame.LocatedProtocol.exists_minimal_subset (P.AnyMalF j) ⟨cut, h⟩
  exact ⟨M, mem_minMalF.mpr ⟨hMS.trans h.subset_exRec, hQ, hmin⟩, hMS⟩

/-- **Minimal malignant sets have more than `t` locations** when the exRecs with at most `t`
faults are correct (Theorem 14.1 rephrased). -/
theorem lt_card_of_mem_minMalF {t : ℕ}
    (hP : P.CorrectF (DagExRec.Wiring.countBad (Le := Le) (Lg := fun _ => Lg) t))
    {j : Fin (n + 2)} {M : Finset (Site n Lk Le Lg)} (hM : M ∈ P.minMalF j) :
    t + 1 ≤ M.card := by
  obtain ⟨cut, hc⟩ := (mem_minMalF.mp hM).2.1
  exact hc.bad hP

variable (P)

/-- **Level reduction with minimal malignant sets, per-block preparation** (Gottesman, Lemma 14.5
and Theorem 14.6): Procedure 14.1 marks the exRecs whose faults are malignant, and the malignant
sets of `j` are the minimal malignant sets of its exRec. The only hypothesis is that the empty
set is benign. -/
noncomputable def malLevelReductionF [Fintype Out] [DecidableEq Out]
    (hBad : ∀ j cut, ¬ P.MalignantF j cut ∅) :
    LevelReduction (P.ftNoisyF P.MalignantF P.correctF_malignantF hBad) (C.noisy R) :=
  P.levelReductionF P.MalignantF P.correctF_malignantF hBad P.minMalF
    (exists_disjoint_witness_of_fam fun _ _ _ h => exists_minMalF_subset h)

variable {P}

/-- **Theorem 14.6 with minimal malignant sets, per-block preparation** (Gottesman, p. 267,
eq. (14.42)): noise `ν` on `FT(C)` is simulated, with the same outcome distribution, by noise on
`C` whose rate at the location `j` is `∑_{M minimal malignant} ∏_{l ∈ M} p_l`, the sets `M`
lying in the exRec of `j`. -/
theorem malReduce_rateF [Fintype Out] [DecidableEq Out] (hBad : ∀ j cut, ¬ P.MalignantF j cut ∅)
    {I : Type*} [Fintype I]
    (ν : AdvNoise (P.ftNoisyF P.MalignantF P.correctF_malignantF hBad) I) (j : Fin (n + 2)) :
    ((P.malLevelReductionF hBad).reduce ν).out = ν.out ∧
      ((P.malLevelReductionF hBad).reduce ν).rate j = ∑ M ∈ P.minMalF j, ∏ l ∈ M, ν.rate l ∧
      ∀ M ∈ P.minMalF j, M ⊆ (Λ.W.exRec j fun _ => false) :=
  ⟨(P.malLevelReductionF hBad).reduce_out ν, rfl, fun _ hM => (mem_minMalF.mp hM).1⟩

/-- **Theorem 14.6, eq. (14.42), on the noisy `FT(C)` of Definition 14.4** (Gottesman, p. 267):
if the exRecs with at most `t` faults are correct, every adversarial local stochastic noise `ν` on
`FT(C)` is simulated, with the same outcome distribution, by an adversarial local stochastic noise
on `C` whose rate at `j` is the sum over the minimal malignant sets `M` of the exRec of `j` of
`∏_{l ∈ M} p_l`; these sets have more than `t` locations and lie in the exRec. -/
theorem exists_reduced_noise_minMalF [Fintype Out] [DecidableEq Out] {t : ℕ}
    (hP : P.CorrectF (DagExRec.Wiring.countBad (Le := Le) (Lg := fun _ => Lg) t))
    {I : Type*} [Fintype I] (ν : AdvNoise (P.ftNoisyF _ hP not_countBad_empty) I) :
    ∃ ν' : AdvNoise (C.noisy R) I, ν'.out = ν.out ∧
      (∀ j, ν'.rate j = ∑ M ∈ P.minMalF j, ∏ l ∈ M, ν.rate l) ∧
      ∀ j, ∀ M ∈ P.minMalF j, t + 1 ≤ M.card ∧ M ⊆ (Λ.W.exRec j fun _ => false) := by
  have hBad : ∀ j cut, ¬ P.MalignantF j cut ∅ :=
    not_malignantF_empty hP fun _ _ => not_countBad_empty _ _
  let ν₁ : AdvNoise (P.ftNoisyF P.MalignantF P.correctF_malignantF hBad) I := ν
  exact ⟨(P.malLevelReductionF hBad).reduce ν₁, (P.malLevelReductionF hBad).reduce_out ν₁,
    fun _ => rfl, fun _ M hM => ⟨lt_card_of_mem_minMalF hP hM, (mem_minMalF.mp hM).1⟩⟩

/-! ### The enumerator of the minimal malignant sets (Theorem 14.7, one level) -/

/-- The enumerator of the minimal malignant sets is dominated by the count of all sets of at least
`t + 1` locations of the exRec (Gottesman, eq. (14.31) with `M_r ≤ A.choose r`), when the exRecs
with at most `t` faults are correct. -/
theorem sum_minMalF_le {t : ℕ}
    (hP : P.CorrectF (DagExRec.Wiring.countBad (Le := Le) (Lg := fun _ => Lg) t))
    (j : Fin (n + 2)) {q : ℝ} (hq : 0 ≤ q) :
    ∑ M ∈ P.minMalF j, q ^ M.card ≤
      ∑ r ∈ Finset.Icc (t + 1) (Λ.W.exRec (Le := Le) (Lg := fun _ => Lg) j fun _ => false).card,
        ((Λ.W.exRec (Le := Le) (Lg := fun _ => Lg) j fun _ => false).card.choose r : ℝ) *
          q ^ r := by
  classical
  set E := Λ.W.exRec (Le := Le) (Lg := fun _ => Lg) j fun _ => false
  have hsub : P.minMalF j ⊆ E.powerset.filter fun M => t + 1 ≤ M.card := fun M hM =>
    mem_filter.mpr ⟨mem_powerset.mpr (mem_minMalF.mp hM).1, lt_card_of_mem_minMalF hP hM⟩
  calc ∑ M ∈ P.minMalF j, q ^ M.card
      ≤ ∑ M ∈ E.powerset.filter (fun M => t + 1 ≤ M.card), q ^ M.card :=
        sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => pow_nonneg hq _
    _ = ∑ r ∈ Finset.Icc (t + 1) E.card, ∑ M ∈ E.powersetCard r, q ^ M.card := by
        rw [← sum_biUnion]
        · congr 1
          ext M
          simp only [mem_filter, mem_powerset, mem_biUnion, mem_Icc, mem_powersetCard]
          constructor
          · rintro ⟨h1, h2⟩
            exact ⟨M.card, ⟨h2, card_le_card h1⟩, h1, rfl⟩
          · rintro ⟨r, ⟨h1, -⟩, h2, rfl⟩
            exact ⟨h2, h1⟩
        · intro r _ r' _ hrr'
          exact disjoint_left.mpr fun M hM hM' =>
            hrr' ((mem_powersetCard.mp hM).2.symm.trans (mem_powersetCard.mp hM').2)
    _ = _ := by
        refine sum_congr rfl fun r _ => ?_
        rw [sum_congr rfl fun M hM => by rw [(mem_powersetCard.mp hM).2], sum_const,
          card_powersetCard, nsmul_eq_mul]

/-- **The enumerator of the minimal malignant sets is the polynomial of eq. (14.61)**
(Gottesman, Theorem 14.7): if the exRecs with at most `t` faults are correct and the exRec of `j`
has at most `A` locations, `∑_{M minimal malignant} q ^ #M = ∑_{r = t + 1}^{A} M_r q ^ r` with
`M_r` the number of minimal malignant sets of `r` locations. -/
theorem malEnumeratorF_eq_poly {t A : ℕ}
    (hP : P.CorrectF (DagExRec.Wiring.countBad (Le := Le) (Lg := fun _ => Lg) t))
    (j : Fin (n + 2))
    (hA : (Λ.W.exRec (Le := Le) (Lg := fun _ => Lg) j fun _ => false).card ≤ A) (q : ℝ) :
    ∑ M ∈ P.minMalF j, q ^ M.card =
      MalignantEnumerator.poly
        (fun r => (((P.minMalF j).filter fun M => M.card = r).card : ℝ)) t A q := by
  unfold MalignantEnumerator.poly
  rw [← sum_fiberwise_of_maps_to (g := fun M : Finset (Site n Lk Le Lg) => M.card)
    (t := Icc (t + 1) A) fun M hM => mem_Icc.mpr ⟨lt_card_of_mem_minMalF hP hM,
      (card_le_card (mem_minMalF.mp hM).1).trans hA⟩]
  refine sum_congr rfl fun r _ => ?_
  rw [sum_congr rfl fun M hM => by rw [(mem_filter.mp hM).2], sum_const, nsmul_eq_mul]

/-- **Theorem 14.7 with per-block preparation**, one level, with the exact enumerators of the
minimal malignant sets: if the exRecs with at most `t` faults are correct and, at the rate `p₀`,
the enumerator `∑_{M minimal malignant} p₀ ^ #M` of every location is at most `θ * p₀`, noise of
rate `q ≤ p₀` on `FT(C)` is simulated by noise of rate at most `θ / p₀ ^ t * q ^ (t + 1)` on
`C`. -/
theorem malLevelReduces_of_enumerator_leF [Fintype Out] [DecidableEq Out] {t : ℕ}
    (hP : P.CorrectF (DagExRec.Wiring.countBad (Le := Le) (Lg := fun _ => Lg) t))
    (I : Type*) [Fintype I] {p₀ θ : ℝ} (hp₀ : 0 < p₀)
    (hθ : ∀ j, ∑ M ∈ P.minMalF j, p₀ ^ M.card ≤ θ * p₀) {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ p₀) :
    LevelReduces I (P.ftNoisyF _ hP not_countBad_empty) (C.noisy R) q
      (θ / p₀ ^ t * q ^ (t + 1)) :=
  (P.malLevelReductionF (not_malignantF_empty hP fun _ _ => not_countBad_empty _ _)
    ).levelReduces_of_enumerator_le (fun _ _ hM => lt_card_of_mem_minMalF hP hM) hp₀ hθ hq0 hq

end MBSim

/-! ### `FT(C)` built from a protocol -/

namespace BlockCode

namespace FTSpec

open HilbertStrip

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type} [∀ i, Fintype (X i)]
  [∀ i, DecidableEq (X i)] {Lb Rb : Type} [Fintype Lb] [DecidableEq Lb] [Fintype Rb]
  [DecidableEq Rb] {Cq : QCode (∀ i, X i)} {t : ℕ} {Q : BlockCode (∀ i, X i) Lb Rb}
  {B : Type} [Fintype B] [DecidableEq B] {n : ℕ} {Out : Type}
  {P : QCode.FTProtocol Cq t Lb} {Lk : Type} {C : StripCircuit n (B → Lb) Out}
  {Λ : Layout n B Lk} {Le Lg : Type} (S : FTSpec P C Λ Le Lg)
  [Fintype Lk] [DecidableEq Lk] [Fintype Le] [DecidableEq Le] [Fintype Lg]
  [DecidableEq Lg] [DecidableEq Out] [Fintype Out]

/-- **Theorem 14.6 for `FT(C)` built from a protocol, eq. (14.42)** (Gottesman, p. 267): for
`FT(C)` assembled from the gadgets of a fault-tolerant protocol (its realizations on every fault
path include `FTSpec.ftSim`), every
adversarial local stochastic noise `ν` on `FT(C)`, with error probabilities `p_M` at its
locations, is simulated, with the same outcome distribution, by an adversarial local stochastic
noise on `C` whose error probability at the location `j` is
`∑_{M minimal malignant} ∏_{l ∈ M} p_l`, the sum over the minimal malignant sets of the exRec of
`j`; every such set has more than `t` locations. -/
theorem ftSim_exists_reduced_noise_minMal (hff : Λ.FedOrFresh)
    (hin : ∀ b, place1 b (vecMulVec S.v (star S.v)) *ᵥ C.input = C.input)
    {I : Type*} [Fintype I]
    (ν : AdvNoise ((Q.mbSimP C Λ t S.pin Le Lg).ftNoisyF _
      (Q.mbSimP_correct' hff (S.isPrepSpec hin)) MBSim.not_countBad_empty) I) :
    ∃ ν' : AdvNoise (C.noisy (B → Rb)) I, ν'.out = ν.out ∧
      (∀ j, ν'.rate j = ∑ M ∈ (Q.mbSimP C Λ t S.pin Le Lg).minMalF j, ∏ l ∈ M, ν.rate l) ∧
      ∀ j, ∀ M ∈ (Q.mbSimP C Λ t S.pin Le Lg).minMalF j,
        t + 1 ≤ M.card ∧ M ⊆ (Λ.W.exRec j fun _ => false) :=
  MBSim.exists_reduced_noise_minMalF (Q.mbSimP_correct' hff (S.isPrepSpec hin)) ν

end FTSpec

end BlockCode

end HilbertMB
