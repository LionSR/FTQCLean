/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.HilbertBlockCode

/-!
# Benign and malignant exRecs in Hilbert space: Theorem 14.2 in its benign form

Gottesman's Theorem 14.2 states that the output of `FT(C)` is ideal when all exRecs are good,
"or [when] the fault path restricted to each exRec gives a benign set of locations"
(Definition 14.7: a set `S` of locations of an exRec is benign when the exRec is correct for
every fault path agreeing with `S` on the exRec and every choice of the faults). The multi-block
Hilbert-space level reduction (`FTQCLean.FT.ExRec.HilbertMultiBlock`) is stated for an arbitrary
badness criterion `Bad`, under the hypothesis `MBSim.Correct Bad` (the exRecs that are not bad
are correct). This file

* defines malignancy for every multi-block simulation `HilbertMB.MBSim` (Definition 14.7, with
  the correctness of Definitions 14.5, 14.6 and 14.8 for \*-decoders), and proves that
  `MBSim.Correct` holds for it **without any hypothesis**: the semantic criterion is the weakest
  criterion for which Lemma 14.5 holds in this form;
* proves the benign form of **Theorem 14.2**, the **Lemma 14.5** with malignant exRecs, and
  **Theorem 14.6** with the minimal malignant sets (eq. (14.42)), for every multi-block
  simulation;
* proves, for the multi-block simulation by a code (`HilbertMB.BlockCode.mbSim`), the sharper
  goodness criterion that the proof of Theorem 14.1 actually needs (`HilbertMB.Layout.outBad`):
  the faults of the leading EC gadgets and of the gadget, plus the faults of the **worst single**
  trailing EC gadget, at most `t`. So the trailing EC gadgets of different output blocks may each
  carry `t` faults: such sets are benign, while they are bad for the count of Definition 14.4.

## Main statements

* `DagExRec.Wiring.badBy_eq_empty_of_full`: if no untruncated exRec satisfies the criterion,
  Procedure 14.1 marks no location bad.
* `HilbertMB.MBSim.Malignant`, `HilbertMB.MBSim.correct_malignant` (`MBSim.Correct` for the
  malignancy criterion), `HilbertMB.MBSim.Malignant.bad` (a malignant set is bad for every
  criterion for which the good exRecs are correct: "any set of at most `t` locations is benign").
* `HilbertMB.MBSim.Realization.out_eq_ideal_of_benign` (**Theorem 14.2, benign form**),
  `HilbertMB.MBSim.Realization.simReal_out_malignant` (**Lemma 14.5** with the malignant exRecs
  as the bad ones).
* `HilbertMB.MBSim.minMal`, `HilbertMB.MBSim.malLevelReduction`,
  `HilbertMB.MBSim.malReduce_rate` (**Theorem 14.6 with minimal malignant sets**, eq. (14.42)),
  `HilbertMB.MBSim.malLevelReduces_of_enumerator_le` (Theorem 14.7, one level),
  `HilbertMB.MBSim.malStatDist_out_le` (eq. (14.59) with the exact enumerators).
* `HilbertMB.BlockCode.mbSim_correct_outBad` (Theorem 14.1 for the sharper criterion),
  `HilbertMB.BlockCode.mbSim_not_malignant_of_not_outBad`,
  `HilbertMB.BlockCode.mbSim_out_eq_ideal_of_outGood` (Theorem 14.2 for `mbSim` with the sharper
  criterion), `HilbertMB.BlockCode.mbSim_pair_trailing_benign` (two faults in the trailing EC
  gadgets of two different output links are benign for every `t ≥ 1`, although they are bad for
  `t = 1` by Definition 14.4), `HilbertMB.BlockCode.mbSim_malReduce_rate` (Theorem 14.6 for `mbSim`
  with its minimal malignant sets).

## Remarks on the book

* The book's "`S` is malignant if the exRec is not correct for some fault path agreeing with `S`
  and some choice of errors" is formalized literally: `Malignant j cut S` quantifies over all fault
  paths `Φ` with `faultsIn Φ j cut = S` and all realizations, and correctness is the operator form
  of correctness for \*-decoding used by Lemma 14.5 (`MBSim.Realization.CorrectAt`). Malignancy
  depends on the truncation, as in Procedure 14.1 ("has a malignant fault path").
* The book counts faults in a whole exRec (Definition 14.4). The proof of Theorem 14.1 only needs,
  for every trailing EC gadget, the faults of the leading EC gadgets, of the gadget and of that
  trailing EC gadget to be at most `t` (eqs. (14.9)–(14.14) applied block by block). With several
  blocks this is strictly weaker than the count of Definition 14.4.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 14.4–14.8, Section 14.3.3, Theorem 14.1, Theorem 14.2 (p. 253),
Lemma 14.5 (p. 266), Theorem 14.6 (eq. (14.42)), Theorem 14.7.
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

/-! ### Procedure 14.1 when no untruncated exRec is bad -/

namespace DagExRec.Wiring

variable {Loc Lk Le : Type*} {Lg : Loc → Type*} (W : Wiring Loc Lk) [DecidableEq Loc]
  {Bad : Loc → (Lk → Bool) → Finset (Site Lk Le Lg) → Prop} [∀ j cut S, Decidable (Bad j cut S)]

/-- If no untruncated exRec satisfies the criterion, Procedure 14.1 flags no location: from the
end backwards no exRec is truncated, and none is bad. -/
theorem flagBy_eq_false_of_full {Φ : Finset (Site Lk Le Lg)}
    (h : ∀ j, ¬ Bad j (fun _ => false) (W.faultsIn Φ j fun _ => false)) (j : Loc) :
    W.flagBy Bad Φ j = false := by
  suffices H : ∀ m, ∀ j, W.depth - W.rk j ≤ m → W.flagBy Bad Φ j = false from H _ j le_rfl
  intro m
  induction m with
  | zero =>
    intro j hj
    have := W.rk_lt_depth j
    omega
  | succ m ih =>
    intro j hj
    have hcut : W.cutBy Bad Φ j = fun _ => false := by
      funext k
      unfold cutBy
      split_ifs with hk
      · refine ih _ ?_
        have h1 := W.rk_lt k
        have h2 := W.rk_lt_depth (W.cons k)
        rw [hk] at h1
        omega
      · rfl
    rw [flagBy_eq, hcut]
    simpa using h j

/-- **No bad location when no untruncated exRec is bad** (the hypothesis of Theorem 14.2, "the
fault path restricted to each exRec gives a benign set of locations"). -/
theorem badBy_eq_empty_of_full [Fintype Loc] {Φ : Finset (Site Lk Le Lg)}
    (h : ∀ j, ¬ Bad j (fun _ => false) (W.faultsIn Φ j fun _ => false)) : W.badBy Bad Φ = ∅ :=
  eq_empty_of_forall_notMem fun j hj => by
    rw [mem_badBy_iff_flagBy, W.flagBy_eq_false_of_full h j] at hj
    exact Bool.false_ne_true hj

end DagExRec.Wiring

namespace HilbertMB

namespace MBSim

open HilbertStrip

variable {n : ℕ} {L Out : Type} [Fintype L] [DecidableEq L] {C : StripCircuit n L Out}
  {B Lk : Type} {Λ : Layout n B Lk} {Xb : B → Type} [Fintype B] [DecidableEq B]
  [∀ b, Fintype (Xb b)] [∀ b, DecidableEq (Xb b)] {R Le Lg : Type} [Fintype R] [DecidableEq R]
  [Fintype Lk] [DecidableEq Lk] [Fintype Le] [DecidableEq Le] [Fintype Lg] [DecidableEq Lg]
  (P : MBSim C Λ Xb R Le Lg)

/-! ### Correctness of one exRec, and malignant sets (Definition 14.7) -/

variable {P} in
/-- **Correctness of the exRec of `j`, truncated by `cut`, in one realization** (Gottesman,
Definitions 14.5, 14.6 and 14.8, operator form; the conclusion of `MBSim.Correct`): filters on
the input links absorbed by their leading EC gadgets, decoding into a filter `Pf` of the syndrome
register, on which the rectangle acts as the gate of `j` times an operator on the syndrome
register and the environments. -/
def Realization.CorrectAt {Φ : Finset (Site n Lk Le Lg)} (r : P.Realization Φ) (j : Fin (n + 2))
    (cut : Lk → Bool) : Prop :=
  ∃ (Pf : Matrix R R ℂ) (Q : Lk → Matrix (∀ b, Xb b) (∀ b, Xb b) ℂ),
    Pf.IsHermitian ∧ Pf * Pf = Pf ∧ (j.val = 0 → Pf * P.initEnv = P.initEnv) ∧
    (∀ k, Λ.W.cons k = j → (Q k).IsHermitian ∧ ManyBody.IsSupportedOn (Q k) {Λ.lblk k} ∧
      ∀ a, Q k * (r.ec k).op a = (r.ec k).op a) ∧
    (j.val ≠ 0 → ∀ σ : Matrix (∀ b, Xb b) (∀ b, Xb b) ℂ,
      (∀ k, Λ.W.cons k = j → Q k * σ = σ) →
      (StripSim.inProj C j ⊗ₖ Pf) * (P.dec * σ * P.decᴴ) = P.dec * σ * P.decᴴ) ∧
    CorrectOn P.dec (StripSim.inProj C j) Pf (C.gate j) (r.rectK j cut)

/-- `MBSim.Correct` says that every exRec whose faults do not satisfy the criterion is correct. -/
theorem correct_iff {Bad : Fin (n + 2) → (Lk → Bool) → Finset (Site n Lk Le Lg) → Prop} :
    P.Correct Bad ↔ ∀ (Φ : Finset (Site n Lk Le Lg)) (r : P.Realization Φ) (j : Fin (n + 2))
      (cut : Lk → Bool), ¬ Bad j cut (Λ.W.faultsIn Φ j cut) → r.CorrectAt j cut :=
  Iff.rfl

/-- **Malignant sets of locations** (Gottesman, Definition 14.7) for the exRec of `j` truncated by
`cut`: some fault path whose faults in the exRec are exactly `S`, with some admissible choice of
the faulty maps, makes the exRec incorrect. A set that is not malignant is **benign**. -/
def Malignant (j : Fin (n + 2)) (cut : Lk → Bool) (S : Finset (Site n Lk Le Lg)) : Prop :=
  ∃ (Φ : Finset (Site n Lk Le Lg)) (r : P.Realization Φ), Λ.W.faultsIn Φ j cut = S ∧
    ¬ r.CorrectAt j cut

noncomputable instance (j : Fin (n + 2)) (cut : Lk → Bool) (S : Finset (Site n Lk Le Lg)) :
    Decidable (P.Malignant j cut S) :=
  Classical.propDecidable _

/-- **The good exRecs for the malignancy criterion are correct**, for every multi-block
simulation and with no hypothesis: `MBSim.Correct` holds for the criterion of Definition 14.7. -/
theorem correct_malignant : P.Correct P.Malignant := fun Φ r j cut h => by
  by_contra hc
  exact h ⟨Φ, r, rfl, hc⟩

variable {P}

/-- **Malignant sets are bad for every criterion whose good exRecs are correct** (Section 14.3.3:
"theorem 14.1 can be rephrased as saying that any set of `≤ t` locations in an exRec is
benign"). -/
theorem Malignant.bad {Bad : Fin (n + 2) → (Lk → Bool) → Finset (Site n Lk Le Lg) → Prop}
    (hP : P.Correct Bad) {j : Fin (n + 2)} {cut : Lk → Bool} {S : Finset (Site n Lk Le Lg)}
    (h : P.Malignant j cut S) : Bad j cut S := by
  obtain ⟨Φ, r, rfl, hc⟩ := h
  by_contra hb
  exact hc (hP Φ r j cut hb)

/-- The empty set is benign when the fault-free exRecs are correct. -/
theorem not_malignant_empty {Bad : Fin (n + 2) → (Lk → Bool) → Finset (Site n Lk Le Lg) → Prop}
    (hP : P.Correct Bad) (hBad : ∀ j cut, ¬ Bad j cut ∅) (j : Fin (n + 2)) (cut : Lk → Bool) :
    ¬ P.Malignant j cut ∅ :=
  fun h => hBad j cut (h.bad hP)

/-- A malignant set lies in the untruncated exRec. -/
theorem Malignant.subset_exRec {j : Fin (n + 2)} {cut : Lk → Bool}
    {S : Finset (Site n Lk Le Lg)} (h : P.Malignant j cut S) :
    S ⊆ Λ.W.exRec j fun _ => false := by
  obtain ⟨Φ, -, rfl, -⟩ := h
  intro x hx
  exact Λ.W.mem_exRec.mpr (Λ.W.inExRec_mono (mem_filter.mp hx).2)

/-! ### Lemma 14.5 and Theorem 14.2 with malignant exRecs -/

/-- **Lemma 14.5 with the malignant exRecs as the bad ones** (Gottesman, p. 266, with
Procedure 14.1 for malignant fault paths): for every multi-block simulation, every realization of
the noisy `FT(C)` has the outcome distribution of a realization of `C` whose noisy locations are
the locations whose exRecs, truncated by Procedure 14.1, are malignant. -/
theorem Realization.simReal_out_malignant [DecidableEq Out] {Φ : Finset (Site n Lk Le Lg)}
    (r : P.Realization Φ) : (r.simReal P.Malignant P.correct_malignant).out = r.out :=
  r.simReal_out _

/-- **Theorem 14.2, benign form** (Gottesman, p. 253, "or that the fault path restricted to each
exRec gives a benign set of locations"): if the faults of every untruncated exRec form a benign
set, the output of `FT(C)` has the ideal outcome distribution of `C`, for every multi-block
simulation and every realization of the faults. -/
theorem Realization.out_eq_ideal_of_benign [DecidableEq Out] {Φ : Finset (Site n Lk Le Lg)}
    (r : P.Realization Φ)
    (h : ∀ j, ¬ P.Malignant j (fun _ => false) (Λ.W.faultsIn Φ j fun _ => false)) :
    r.out = C.ideal :=
  r.out_eq_ideal P.correct_malignant (Λ.W.badBy_eq_empty_of_full h)

/-- **Theorem 14.2 for Procedure 14.1 with malignancy**: if no exRec, truncated as
Procedure 14.1 decides, is malignant, the output of `FT(C)` is ideal. -/
theorem Realization.out_eq_ideal_of_badBy_malignant [DecidableEq Out]
    {Φ : Finset (Site n Lk Le Lg)} (r : P.Realization Φ) (h : Λ.W.badBy P.Malignant Φ = ∅) :
    r.out = C.ideal :=
  r.out_eq_ideal P.correct_malignant h

/-! ### Theorem 14.6 with minimal malignant sets -/

variable (P)

/-- Malignant for the exRec of `j`, truncated in some way. -/
def AnyMal (j : Fin (n + 2)) (S : Finset (Site n Lk Le Lg)) : Prop :=
  ∃ cut : Lk → Bool, P.Malignant j cut S

open scoped Classical in
/-- **The minimal malignant sets** of the location `j` (Gottesman, Definition 14.7 and
eq. (14.42)): the sets of locations of its exRec that are malignant for the exRec, untruncated or
truncated in some way, and contain no smaller such set. -/
noncomputable def minMal (j : Fin (n + 2)) : Finset (Finset (Site n Lk Le Lg)) :=
  (Λ.W.exRec j fun _ => false).powerset.filter fun M =>
    P.AnyMal j M ∧ ∀ M' ⊂ M, ¬ P.AnyMal j M'

variable {P}

theorem mem_minMal {j : Fin (n + 2)} {M : Finset (Site n Lk Le Lg)} :
    M ∈ P.minMal j ↔ M ⊆ (Λ.W.exRec j fun _ => false) ∧ P.AnyMal j M ∧
      ∀ M' ⊂ M, ¬ P.AnyMal j M' := by
  classical
  unfold minMal
  rw [mem_filter, mem_powerset]

/-- Every malignant set contains a minimal malignant set of the exRec. -/
theorem exists_minMal_subset {j : Fin (n + 2)} {cut : Lk → Bool} {S : Finset (Site n Lk Le Lg)}
    (h : P.Malignant j cut S) : ∃ M ∈ P.minMal j, M ⊆ S := by
  obtain ⟨M, hMS, hQ, hmin⟩ :=
    PauliFrame.LocatedProtocol.exists_minimal_subset (P.AnyMal j) ⟨cut, h⟩
  exact ⟨M, mem_minMal.mpr ⟨hMS.trans h.subset_exRec, hQ, hmin⟩, hMS⟩

/-- **Minimal malignant sets have more than `t` locations** when the exRecs with at most `t`
faults are correct (Theorem 14.1 rephrased). -/
theorem lt_card_of_mem_minMal {t : ℕ}
    (hP : P.Correct (DagExRec.Wiring.countBad (Le := Le) (Lg := fun _ => Lg) t))
    {j : Fin (n + 2)} {M : Finset (Site n Lk Le Lg)} (hM : M ∈ P.minMal j) : t + 1 ≤ M.card := by
  obtain ⟨cut, hc⟩ := (mem_minMal.mp hM).2.1
  exact hc.bad hP

variable (P)

/-- **Level reduction with minimal malignant sets for every multi-block simulation** (Gottesman,
Lemma 14.5 and Theorem 14.6): Procedure 14.1 marks the exRecs whose faults are malignant, and the
malignant sets of `j` are the minimal malignant sets of its exRec. The only hypothesis is that the
empty set is benign (fault-free exRecs are correct). -/
noncomputable def malLevelReduction [Fintype Out] [DecidableEq Out]
    (hBad : ∀ j cut, ¬ P.Malignant j cut ∅) :
    LevelReduction (P.ftNoisy P.Malignant P.correct_malignant hBad) (C.noisy R) :=
  P.levelReduction P.Malignant P.correct_malignant hBad P.minMal
    (exists_disjoint_witness_of_fam fun _ _ _ h => exists_minMal_subset h)

variable {P}

/-- **Theorem 14.6 with minimal malignant sets** (Gottesman, p. 267, eq. (14.42)): noise `ν` on
`FT(C)` is simulated, with the same outcome distribution, by noise on `C` whose rate at the
location `j` is `∑_{M minimal malignant} ∏_{l ∈ M} p_l`, the sets `M` lying in the exRec of `j`. -/
theorem malReduce_rate [Fintype Out] [DecidableEq Out] (hBad : ∀ j cut, ¬ P.Malignant j cut ∅)
    {I : Type*} [Fintype I] (ν : AdvNoise (P.ftNoisy P.Malignant P.correct_malignant hBad) I)
    (j : Fin (n + 2)) :
    ((P.malLevelReduction hBad).reduce ν).out = ν.out ∧
      ((P.malLevelReduction hBad).reduce ν).rate j = ∑ M ∈ P.minMal j, ∏ l ∈ M, ν.rate l ∧
      ∀ M ∈ P.minMal j, M ⊆ (Λ.W.exRec j fun _ => false) :=
  ⟨(P.malLevelReduction hBad).reduce_out ν, rfl, fun _ hM => (mem_minMal.mp hM).1⟩

/-- The enumerator of the minimal malignant sets is dominated by the count of all sets of at least
`t + 1` locations of the exRec (Gottesman, eq. (14.31) with `M_r ≤ A.choose r`), when the exRecs
with at most `t` faults are correct. -/
theorem sum_minMal_le {t : ℕ}
    (hP : P.Correct (DagExRec.Wiring.countBad (Le := Le) (Lg := fun _ => Lg) t))
    (j : Fin (n + 2)) {q : ℝ} (hq : 0 ≤ q) :
    ∑ M ∈ P.minMal j, q ^ M.card ≤
      ∑ r ∈ Finset.Icc (t + 1) (Λ.W.exRec (Le := Le) (Lg := fun _ => Lg) j fun _ => false).card,
        ((Λ.W.exRec (Le := Le) (Lg := fun _ => Lg) j fun _ => false).card.choose r : ℝ) *
          q ^ r := by
  classical
  set E := Λ.W.exRec (Le := Le) (Lg := fun _ => Lg) j fun _ => false
  have hsub : P.minMal j ⊆ E.powerset.filter fun M => t + 1 ≤ M.card := fun M hM =>
    mem_filter.mpr ⟨mem_powerset.mpr (mem_minMal.mp hM).1, lt_card_of_mem_minMal hP hM⟩
  calc ∑ M ∈ P.minMal j, q ^ M.card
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

/-- **Theorem 14.7 for multi-block simulations in Hilbert space**, one level, with the exact
enumerators of the minimal malignant sets: if the exRecs with at most `t` faults are correct and,
at the rate `p₀`, the enumerator `∑_{M minimal malignant} p₀ ^ #M` of every location is at most
`θ * p₀`, noise of rate `q ≤ p₀` on `FT(C)` is simulated by noise of rate at most
`θ / p₀ ^ t * q ^ (t + 1)` on `C`. -/
theorem malLevelReduces_of_enumerator_le [Fintype Out] [DecidableEq Out] {t : ℕ}
    (hP : P.Correct (DagExRec.Wiring.countBad (Le := Le) (Lg := fun _ => Lg) t))
    (hBad : ∀ j cut, ¬ P.Malignant j cut ∅) (I : Type*) [Fintype I] {p₀ θ : ℝ} (hp₀ : 0 < p₀)
    (hθ : ∀ j, ∑ M ∈ P.minMal j, p₀ ^ M.card ≤ θ * p₀) {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ p₀) :
    LevelReduces I (P.ftNoisy P.Malignant P.correct_malignant hBad) (C.noisy R) q
      (θ / p₀ ^ t * q ^ (t + 1)) :=
  (P.malLevelReduction hBad).levelReduces_of_enumerator_le
    (fun _ _ hM => lt_card_of_mem_minMal hP hM) hp₀ hθ hq0 hq

/-- **One level of fault tolerance with exact enumerators for multi-block simulations in Hilbert
space** (eq. (14.59) with Theorem 14.7): the outcome distribution of `FT(C)` under noise of rate
`q ≤ p₀` is within `(n + 2) * θ / p₀ ^ t * q ^ (t + 1)` of the ideal one. -/
theorem malStatDist_out_le [Fintype Out] [DecidableEq Out] {t : ℕ}
    (hP : P.Correct (DagExRec.Wiring.countBad (Le := Le) (Lg := fun _ => Lg) t))
    (hBad : ∀ j cut, ¬ P.Malignant j cut ∅) {I : Type*} [Fintype I] {p₀ θ : ℝ} (hp₀ : 0 < p₀)
    (hθ : ∀ j, ∑ M ∈ P.minMal j, p₀ ^ M.card ≤ θ * p₀) {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ p₀)
    (ν : AdvNoise (P.ftNoisy P.Malignant P.correct_malignant hBad) I) (hν : ∀ l, ν.rate l ≤ q) :
    totalVariationDistance ν.out C.ideal ≤ (n + 2) * (θ / p₀ ^ t * q ^ (t + 1)) := by
  obtain ⟨ν', hout, hrate⟩ := malLevelReduces_of_enumerator_le hP hBad I hp₀ hθ hq0 hq ν hν
  rw [← hout]
  have h := ν'.totalVariationDistance_out_ideal_le_card_mul hrate
  rw [Fintype.card_fin] at h
  exact_mod_cast h

end MBSim

/-! ### The sharper criterion for the simulation by a code -/

section Criterion

variable {n : ℕ} {B Lk Le Lg : Type} [Fintype Lk] [DecidableEq Lk] [Fintype Le] [DecidableEq Le]
  [Fintype Lg] [DecidableEq Lg]

/-- The faulty locations of the EC gadget of the link `k` in the set `S`. -/
def ecIn (S : Finset (Site n Lk Le Lg)) (k : Lk) : Finset Le :=
  univ.filter fun a => DagExRec.Site.ec k a ∈ S

/-- The faulty locations of the gadget of the location `j` in the set `S`. -/
def gadIn (S : Finset (Site n Lk Le Lg)) (j : Fin (n + 2)) : Finset Lg :=
  univ.filter fun a => DagExRec.Site.gad (Lg := fun _ => Lg) j a ∈ S

/-- **The badness criterion that the proof of Theorem 14.1 needs** for an exRec of several
blocks: the faults of the leading EC gadgets and of the gadget, plus the faults of the worst
trailing EC gadget that is not cut, exceed `t`. Every exRec bad for it is bad for
Definition 14.4 (`Layout.countBad_of_outBad`), not conversely. -/
abbrev Layout.outBad (Λ : Layout n B Lk) (t : ℕ) (j : Fin (n + 2)) (cut : Lk → Bool)
    (S : Finset (Site n Lk Le Lg)) : Prop :=
  t + 1 ≤ ∑ k ∈ univ.filter (fun k => Λ.W.cons k = j), (ecIn S k).card + (gadIn S j).card +
    (univ.filter fun k => Λ.W.prod k = j ∧ cut k = false).sup fun k => (ecIn S k).card

variable {Λ : Layout n B Lk}

omit [Fintype Lk] [Fintype Lg] in
theorem ecIn_faultsIn {Φ : Finset (Site n Lk Le Lg)} {j : Fin (n + 2)} {cut : Lk → Bool}
    {k : Lk} (hk : Λ.W.cons k = j ∨ (Λ.W.prod k = j ∧ cut k = false)) :
    ecIn (Λ.W.faultsIn Φ j cut) k = ecFaults Φ k := by
  ext a
  simp only [ecIn, ecFaults, mem_filter, mem_univ, true_and, DagExRec.Wiring.faultsIn]
  exact ⟨fun h => h.1, fun h => ⟨h, (Λ.W.inExRec_ec j cut k a).mpr hk⟩⟩

omit [Fintype Lk] [Fintype Le] in
theorem gadIn_faultsIn {Φ : Finset (Site n Lk Le Lg)} {j : Fin (n + 2)} {cut : Lk → Bool} :
    gadIn (Λ.W.faultsIn Φ j cut) j = gadFaults Φ j := by
  ext a
  simp only [gadIn, gadFaults, mem_filter, mem_univ, true_and, DagExRec.Wiring.faultsIn]
  exact ⟨fun h => h.1,
    fun h => ⟨h, (Λ.W.inExRec_gad (Le := Le) (Lg := fun _ => Lg) j cut j a).mpr rfl⟩⟩

/-- **The sharper criterion is weaker than Definition 14.4**: an exRec bad for it has at least
`t + 1` faults. -/
theorem Layout.countBad_of_outBad {t : ℕ} {Φ : Finset (Site n Lk Le Lg)} {j : Fin (n + 2)}
    {cut : Lk → Bool} (h : Λ.outBad t j cut (Λ.W.faultsIn Φ j cut)) :
    t + 1 ≤ (Λ.W.faultsIn Φ j cut).card := by
  set ins := univ.filter fun k => Λ.W.cons k = j
  set outs := univ.filter fun k => Λ.W.prod k = j ∧ cut k = false
  have hdisj : Disjoint ins outs := by
    rw [Finset.disjoint_left]
    intro k hk hk'
    have h1 := (Finset.mem_filter.1 hk).2
    have h2 := (Finset.mem_filter.1 hk').2.1
    have := Λ.prod_lt_cons k
    rw [h1, h2] at this
    exact lt_irrefl _ this
  have hsum := Λ.W.sum_card_le_card_faultsIn (Φ := Φ) (cut := cut) (ins ∪ outs)
    (fun k => ecFaults Φ k) (gadFaults Φ j)
    (fun k hk => by
      rcases Finset.mem_union.1 hk with hk | hk
      · exact Or.inl (Finset.mem_filter.1 hk).2
      · exact Or.inr (Finset.mem_filter.1 hk).2)
    (fun k _ a ha => (Finset.mem_filter.1 ha).2) (fun a ha => (Finset.mem_filter.1 ha).2)
  rw [Finset.sum_union hdisj] at hsum
  have h1 : ∑ k ∈ ins, (ecIn (Λ.W.faultsIn Φ j cut) k).card = ∑ k ∈ ins, (ecFaults Φ k).card :=
    sum_congr rfl fun k hk => by rw [ecIn_faultsIn (Or.inl (mem_filter.1 hk).2)]
  have h3 : (outs.sup fun k => (ecIn (Λ.W.faultsIn Φ j cut) k).card) ≤
      ∑ k ∈ outs, (ecFaults Φ k).card := by
    refine Finset.sup_le fun k hk => ?_
    rw [ecIn_faultsIn (Or.inr (mem_filter.1 hk).2)]
    exact Finset.single_le_sum (f := fun k => (ecFaults Φ k).card) (fun _ _ => Nat.zero_le _) hk
  have h4 : (gadIn (Λ.W.faultsIn Φ j cut) j).card = (gadFaults Φ j).card := by
    rw [gadIn_faultsIn]
  change t + 1 ≤ ∑ k ∈ ins, (ecIn (Λ.W.faultsIn Φ j cut) k).card +
    (gadIn (Λ.W.faultsIn Φ j cut) j).card +
      outs.sup (fun k => (ecIn (Λ.W.faultsIn Φ j cut) k).card) at h
  omega

end Criterion

namespace BlockCode

open HilbertStrip

variable {Y Lb Rb : Type} [Fintype Y] [DecidableEq Y] [Fintype Lb] [DecidableEq Lb] [Fintype Rb]
  [DecidableEq Rb] (Q : BlockCode Y Lb Rb)
  {B : Type} [Fintype B] [DecidableEq B] {n : ℕ} {Out : Type}
  (C : StripCircuit n (B → Lb) Out) {Lk : Type} [Fintype Lk] [DecidableEq Lk] (Λ : Layout n B Lk)
  {t : ℕ} {Le Lg : Type} [Fintype Le] [DecidableEq Le] [Fintype Lg] [DecidableEq Lg]

/-- **Theorem 14.1 for the multi-block simulation by a code with the sharper criterion**: if
every block of a location after the preparation is fed by a link, every exRec of `mbSim` in which
the faults of the leading EC gadgets, of the gadget and of any single trailing EC gadget number at
most `t` is correct for \*-decoding. This is what the chain (14.9)–(14.14) uses, block by block:
the GPP bounds every output block by the input faults plus the gadget faults, and the ECCP of the
trailing EC gadget of an output block only involves that block. -/
theorem mbSim_correct_outBad (hfed : Λ.Fed) :
    (Q.mbSim C Λ t Le Lg).Correct (Λ.outBad t) := by
  intro Φ r j cut hgood
  have hgood' : ∑ k ∈ univ.filter (fun k => Λ.W.cons k = j), (ecFaults Φ k).card +
      (gadFaults Φ j).card +
        (univ.filter fun k => Λ.W.prod k = j ∧ cut k = false).sup
          (fun k => (ecFaults Φ k).card) ≤ t := by
    have h1 : ∑ k ∈ univ.filter (fun k => Λ.W.cons k = j),
        (ecIn (Λ.W.faultsIn Φ j cut) k).card =
          ∑ k ∈ univ.filter (fun k => Λ.W.cons k = j), (ecFaults Φ k).card :=
      sum_congr rfl fun k hk => by rw [ecIn_faultsIn (Or.inl (mem_filter.1 hk).2)]
    have h3 : ((univ.filter fun k => Λ.W.prod k = j ∧ cut k = false).sup
        fun k => (ecIn (Λ.W.faultsIn Φ j cut) k).card) =
          (univ.filter fun k => Λ.W.prod k = j ∧ cut k = false).sup
            (fun k => (ecFaults Φ k).card) :=
      sup_congr rfl fun k hk => by rw [ecIn_faultsIn (Or.inr (mem_filter.1 hk).2)]
    have h := hgood
    simp only [Layout.outBad, not_le] at h
    rw [h1, h3, gadIn_faultsIn] at h
    omega
  set S := Λ.blk j with hS
  set ins := univ.filter fun k => Λ.W.cons k = j with hins
  set outs := univ.filter fun k => Λ.W.prod k = j ∧ cut k = false with houts
  set sk : Lk → ℕ := fun k => (ecFaults Φ k).card with hsk
  set ρ : B → ℕ := fun b => ∑ k ∈ ins with Λ.lblk k = b, sk k with hρ
  set s := (gadFaults Φ j).card with hs
  have hout_le : ∀ k ∈ outs, sk k ≤ outs.sup sk := fun k hk => le_sup (f := sk) hk
  have hρsum : ∑ b ∈ S, ρ b = ∑ k ∈ ins, sk k :=
    Finset.sum_fiberwise_of_maps_to (fun k hk => by
      have := Λ.lblk_cons k
      rwa [(Finset.mem_filter.1 hk).2] at this) sk
  have hsk_le : ∀ k ∈ ins, sk k ≤ t := fun k hk => by
    have := Finset.single_le_sum (fun k _ => Nat.zero_le (sk k)) hk
    change ∑ k ∈ ins, sk k + s + outs.sup sk ≤ t at hgood'
    omega
  -- the input link of a block
  have hρk : ∀ k, Λ.W.cons k = j → ρ (Λ.lblk k) = sk k := by
    intro k hk
    change ∑ k' ∈ ins with Λ.lblk k' = Λ.lblk k, sk k' = sk k
    have hmem : k ∈ ins.filter fun k' => Λ.lblk k' = Λ.lblk k :=
      Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hk⟩, rfl⟩
    refine Finset.sum_eq_single_of_mem k hmem fun k' hk' hne => ?_
    exfalso
    obtain ⟨hk'1, hk'2⟩ := Finset.mem_filter.1 hk'
    exact Λ.lblk_ne_of_live (Λ.live_of_cons_eq (Finset.mem_filter.1 hk'1).2)
      (Λ.live_of_cons_eq hk) hne hk'2
  -- the filters of the leading EC gadgets
  refine ⟨Q.gFilt S ρ, fun k => place1 (Λ.lblk k)
      (Q.Dᴴ * ((1 : Matrix Lb Lb ℂ) ⊗ₖ Q.filt (sk k)) * Q.D),
    Q.gFilt_isHermitian S ρ, Q.gFilt_mul_self S ρ, fun _ => ?_, fun k hk => ⟨?_, ?_, ?_⟩,
    fun hj0 σ hσ => ?_, fun a => ?_⟩
  · change Q.gFilt S ρ * Q.synZeroG B = Q.synZeroG B
    rw [synZeroG, Matrix.mul_vecMulVec, gFilt_mulVec_single]
  · rw [IsHermitian, place1_conjTranspose]
    congr 1
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_kronecker,
      conjTranspose_one, (Q.filt_isHermitian _).eq, Matrix.mul_assoc]
  · exact isSupportedOn_place1 _ _
  · intro a
    obtain ⟨N, hN, hEC⟩ := (r.ec_adm k).2 a
    rw [hN, place1_mul]
    congr 1
    have hk' : k ∈ ins := Finset.mem_filter.2 ⟨Finset.mem_univ _, hk⟩
    have h := hEC.ecrp (hsk_le k hk')
    calc Q.Dᴴ * ((1 : Matrix Lb Lb ℂ) ⊗ₖ Q.filt (sk k)) * Q.D * N
        = Q.Dᴴ * (((1 : Matrix Lb Lb ℂ) ⊗ₖ Q.filt (sk k)) * (Q.D * N * Q.Dᴴ)) * Q.D := by
          simp only [Matrix.mul_assoc, Q.D_isometry, Matrix.mul_one]
      _ = N := by
          rw [h]
          simp only [← Matrix.mul_assoc, Q.D_isometry, Matrix.one_mul]
          rw [Matrix.mul_assoc, Q.D_isometry, Matrix.mul_one]
  · have hQ : StripSim.inProj C j = 1 := by simp [StripSim.inProj, hj0]
    rw [hQ]
    change ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ piKronecker fun b =>
      if b ∈ S then Q.filt (ρ b) else 1) * (Q.gDec B * σ * (Q.gDec B)ᴴ) = _
    refine one_kronecker_gFilt_mul_eq (fun b => Q.filt (ρ b)) fun b hb => ?_
    obtain ⟨k, hk, hkb⟩ := hfed j hj0 b hb
    have h1 := congrArg (fun Z => Q.gDec B * Z * (Q.gDec B)ᴴ) (hσ k hk)
    simp only at h1
    rw [gDec_conj_mul, gDec_conj_place1_filter] at h1
    rw [← hkb, hρk k hk]
    exact h1
  · rcases a with ⟨a₁, a₂⟩
    obtain ⟨K, hK, hKc⟩ := listK_op_eq r outs (fun k hk k' hk' hkk' =>
      Λ.lblk_inj k k' ((Finset.mem_filter.1 hk).2.1.trans (Finset.mem_filter.1 hk').2.1.symm)
        hkk') a₂
    have hG := (r.gad_adm j).2 a₁
    have hρsum' : ∑ b ∈ Λ.blk j, ρ b = ∑ k ∈ ins, sk k := hρsum
    have hg : ∑ k ∈ ins, sk k + s + outs.sup sk ≤ t := hgood'
    have hr : ∑ b ∈ Λ.blk j, ρ b + s ≤ t := by omega
    obtain ⟨A, hA⟩ := Q.rect_correct hG hr K fun c => by
      rcases hKc c with h | ⟨k, hk, hkc, hE⟩
      · exact Or.inl h
      · refine Or.inr ⟨?_, sk k, ?_, hE⟩
        · rw [← hkc]
          have := Λ.lblk_prod k
          rwa [(Finset.mem_filter.1 hk).2.1] at this
        · have := hout_le k hk
          omega
    refine ⟨A, ?_⟩
    change Q.gDec B * ((r.listK outs).op a₂ * (r.gad j).op a₁) * (Q.gDec B)ᴴ *
      (StripSim.inProj C j ⊗ₖ Q.gFilt (Λ.blk j) ρ) = _
    rw [hK, ← Matrix.one_mul (StripSim.inProj C j), ← Matrix.mul_one (Q.gFilt (Λ.blk j) ρ),
      mul_kronecker_mul, ← Matrix.mul_assoc, hA, ← mul_kronecker_mul, Matrix.mul_one,
      Matrix.one_mul]

variable {Q C Λ}

/-- **Sets that are good for the sharper criterion are benign** in the multi-block simulation by
a code (Definition 14.7). -/
theorem mbSim_not_malignant_of_not_outBad (hfed : Λ.Fed) {j : Fin (n + 2)} {cut : Lk → Bool}
    {S : Finset (Site n Lk Le Lg)} (h : ¬ Λ.outBad t j cut S) :
    ¬ (Q.mbSim C Λ t Le Lg).Malignant j cut S :=
  fun hm => h (hm.bad (Q.mbSim_correct_outBad C Λ hfed))

/-- **Theorem 14.2 for the multi-block simulation by a code with the sharper criterion**: if in
every untruncated exRec the faults of the leading EC gadgets and of the gadget, plus those of any
single trailing EC gadget, number at most `t`, the output of `FT(C)` is ideal. This covers fault
paths with up to `t` faults in every trailing EC gadget of an exRec, which Definition 14.4 calls
bad. -/
theorem mbSim_out_eq_ideal_of_outGood [DecidableEq Out] (hfed : Λ.Fed)
    {Φ : Finset (Site n Lk Le Lg)} (r : (Q.mbSim C Λ t Le Lg).Realization Φ)
    (h : ∀ j, ¬ Λ.outBad t j (fun _ => false) (Λ.W.faultsIn Φ j fun _ => false)) :
    r.out = C.ideal :=
  r.out_eq_ideal (Q.mbSim_correct_outBad C Λ hfed) (Λ.W.badBy_eq_empty_of_full h)

/-- **Two faults in the trailing EC gadgets of two different output links are benign**, for every
`t ≥ 1` and every truncation: the set has two elements, so for `t = 1` it is bad for
Definition 14.4, but every exRec with these faults is correct. -/
theorem mbSim_pair_trailing_benign (hfed : Λ.Fed) (ht : 1 ≤ t) {j : Fin (n + 2)}
    {cut : Lk → Bool} {k₁ k₂ : Lk} (hk : k₁ ≠ k₂) (h₁ : Λ.W.prod k₁ = j)
    (h₂ : Λ.W.prod k₂ = j) (a₁ a₂ : Le) :
    ({DagExRec.Site.ec k₁ a₁, DagExRec.Site.ec k₂ a₂} : Finset (Site n Lk Le Lg)).card = 2 ∧
      ¬ (Q.mbSim C Λ t Le Lg).Malignant j cut
        {DagExRec.Site.ec k₁ a₁, DagExRec.Site.ec k₂ a₂} := by
  set S : Finset (Site n Lk Le Lg) := {DagExRec.Site.ec k₁ a₁, DagExRec.Site.ec k₂ a₂}
  have hmem : ∀ k a, DagExRec.Site.ec k a ∈ S → (k = k₁ ∧ a = a₁) ∨ (k = k₂ ∧ a = a₂) := by
    intro k a h
    rcases Finset.mem_insert.1 h with h | h
    · exact Or.inl (DagExRec.Site.ec_injective2 h)
    · exact Or.inr (DagExRec.Site.ec_injective2 (Finset.mem_singleton.1 h))
  refine ⟨Finset.card_pair fun h => hk (DagExRec.Site.ec_injective2 h).1,
    mbSim_not_malignant_of_not_outBad hfed ?_⟩
  have hin : ∀ k ∈ univ.filter (fun k => Λ.W.cons k = j), (ecIn S k).card = 0 := by
    intro k hk
    rw [Finset.card_eq_zero]
    refine Finset.eq_empty_of_forall_notMem fun a ha => ?_
    have hc := (Finset.mem_filter.1 hk).2
    have hp : Λ.W.prod k = j := by
      rcases hmem k a (Finset.mem_filter.1 ha).2 with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact h₁
      · exact h₂
    have := Λ.prod_lt_cons k
    rw [hp, hc] at this
    exact lt_irrefl _ this
  have hgad : (gadIn S j).card = 0 := by
    rw [Finset.card_eq_zero]
    refine Finset.eq_empty_of_forall_notMem fun a ha => ?_
    rcases Finset.mem_insert.1 (Finset.mem_filter.1 ha).2 with h | h
    · exact DagExRec.Site.ec_ne_gad _ _ _ _ h.symm
    · exact DagExRec.Site.ec_ne_gad _ _ _ _ (Finset.mem_singleton.1 h).symm
  have hsup : ((univ.filter fun k => Λ.W.prod k = j ∧ cut k = false).sup
      fun k => (ecIn S k).card) ≤ 1 := by
    refine Finset.sup_le fun k _ => Finset.card_le_one.2 fun a ha a' ha' => ?_
    rcases hmem k a (Finset.mem_filter.1 ha).2 with ⟨hk1, ha1⟩ | ⟨hk2, ha2⟩ <;>
      rcases hmem k a' (Finset.mem_filter.1 ha').2 with ⟨hk1', ha1'⟩ | ⟨hk2', ha2'⟩
    · rw [ha1, ha1']
    · exact absurd (hk1.symm.trans hk2') hk
    · exact absurd (hk1'.symm.trans hk2) hk
    · rw [ha2, ha2']
  simp only [Layout.outBad, not_le, Finset.sum_eq_zero hin, hgad]
  omega

variable (Q C Λ)

/-- The empty set is benign in the multi-block simulation by a code. -/
theorem mbSim_not_malignant_empty (hfed : Λ.Fed) (j : Fin (n + 2)) (cut : Lk → Bool) :
    ¬ (Q.mbSim C Λ t Le Lg).Malignant j cut ∅ :=
  MBSim.not_malignant_empty (Q.mbSim_correct C Λ hfed) (fun _ _ => MBSim.not_countBad_empty _ _)
    j cut

variable {Q C Λ}

/-- **The minimal malignant sets of the simulation by a code are bad for the sharper criterion**
(and so have more than `t` locations): the family of eq. (14.42) for `mbSim` contains no set
spread over the trailing EC gadgets of different blocks with at most `t` faults in each. -/
theorem mbSim_outBad_of_mem_minMal (hfed : Λ.Fed) {j : Fin (n + 2)}
    {M : Finset (Site n Lk Le Lg)} (hM : M ∈ (Q.mbSim C Λ t Le Lg).minMal j) :
    ∃ cut, Λ.outBad t j cut M ∧ t + 1 ≤ M.card := by
  obtain ⟨cut, hc⟩ := (MBSim.mem_minMal.mp hM).2.1
  exact ⟨cut, hc.bad (Q.mbSim_correct_outBad C Λ hfed), hc.bad (Q.mbSim_correct C Λ hfed)⟩

/-- **Theorem 14.6 with minimal malignant sets for the multi-block simulation by a code**
(Gottesman, eq. (14.42)): noise `ν` on `FT(C)` is simulated, with the same outcome distribution,
by noise on `C` whose rate at `j` is the sum over the minimal malignant sets of `j` of the products
of their rates; these sets are bad for the sharper criterion. -/
theorem mbSim_malReduce_rate [Fintype Out] [DecidableEq Out] (hfed : Λ.Fed) {I : Type*}
    [Fintype I] (ν : AdvNoise ((Q.mbSim C Λ t Le Lg).ftNoisy _ (MBSim.correct_malignant _)
      (Q.mbSim_not_malignant_empty C Λ hfed)) I) (j : Fin (n + 2)) :
    (((Q.mbSim C Λ t Le Lg).malLevelReduction (Q.mbSim_not_malignant_empty C Λ hfed)).reduce
        ν).out = ν.out ∧
      (((Q.mbSim C Λ t Le Lg).malLevelReduction (Q.mbSim_not_malignant_empty C Λ hfed)).reduce
        ν).rate j = ∑ M ∈ (Q.mbSim C Λ t Le Lg).minMal j, ∏ l ∈ M, ν.rate l ∧
      ∀ M ∈ (Q.mbSim C Λ t Le Lg).minMal j, M ⊆ (Λ.W.exRec j fun _ => false) ∧
        ∃ cut, Λ.outBad t j cut M :=
  ⟨(MBSim.malReduce_rate _ ν j).1, rfl, fun _ hM =>
    ⟨(MBSim.mem_minMal.mp hM).1, (mbSim_outBad_of_mem_minMal hfed hM).imp fun _ h => h.1⟩⟩

end BlockCode

end HilbertMB
