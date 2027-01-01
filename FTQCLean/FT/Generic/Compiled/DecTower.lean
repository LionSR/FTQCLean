/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.Compiled.DecSim
import FTQCLean.FT.ExRec.Hilbert.MalTower

/-!
# Theorem 14.7 for towers of decoded levels: any `t`, one count per type of exRec

Gottesman's Theorem 14.7: for `l` levels of concatenation of a fault-tolerant protocol, the
threshold can be taken to be the supremum of the `p < 1` with `p > ∑_{r = t + 1}^{A} M_r p ^ r`
for all exRecs, `M_r` the number of minimal malignant sets of `r` locations of the exRec, taken
for the type of exRec that gives the smallest solution. This file proves it for towers of
circuits with measurement and classical feed-forward under block-local CP faults, every level
being a level in decoded coordinates (`HilbertMB.DecSim`) whose good exRecs (at most `t` faults)
are correct, with the semantic minimal malignant sets `DecSim.minMal`, any `t ≥ 1`, and
finitely many types of exRec.

* `toleratesRate_decTower_minMal` (**Theorem 14.7**).
* `statDist_le_decTower_minMal` (eq. (14.57) with the enumerators of eq. (14.61)).
* `toleratesRate_decTower_fam`: the same for any family of sets dominating the malignant sets
  (the criterion `MBSim.famBad`).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Theorem 10.4, Theorem 14.6, Theorem 14.7 (eqs. (14.57), (14.61)).
-/

open Finset

namespace MalignantEnumerator

variable {Out : Type*} [Fintype Out] {Loc : ℕ → Type*} [∀ k, DecidableEq (Loc k)]
  {I : Type*} [Fintype I]

/-- **Theorem 14.7 with the threshold of eq. (14.61), including the noiseless rate**: under the
hypotheses of `toleratesRate_of_lt_fixedThreshold`, the tower tolerates every rate `0 ≤ p` below
the thresholds of all the types. The rate `0` is tolerated because half the smallest threshold
is. -/
theorem toleratesRate_of_nonneg_of_lt_fixedThreshold [∀ k, Finite (Loc k)]
    (N : ∀ k, NoisyCircuit (Loc k) Out) (R : ∀ k, LevelReduction (N (k + 1)) (N k))
    {ι : Type*} [Finite ι] [Nonempty ι] (M : ι → ℕ → ℝ) (hM : ∀ i r, 0 ≤ M i r) {t A : ℕ}
    (ht : 1 ≤ t) (hmal : ∀ k L, ∀ S ∈ (R k).malignant L, t + 1 ≤ #S)
    (htype : ∀ k L, ∃ i, ∀ q, 0 ≤ q → (R k).enumerator L q ≤ poly (M i) t A q)
    {p : ℝ} (hp0 : 0 ≤ p) (hp : ∀ i, p < fixedThreshold (M i) t A) : ToleratesRate I N p := by
  rcases hp0.lt_or_eq with hp0 | rfl
  · exact toleratesRate_of_lt_fixedThreshold N R M hM ht hmal htype hp0 hp
  have := Fintype.ofFinite ι
  set m := univ.inf' univ_nonempty fun i => fixedThreshold (M i) t A
  have hm : 0 < m := (lt_inf'_iff univ_nonempty).mpr fun i _ => hp i
  intro ε hε
  obtain ⟨l₀, hl₀⟩ := toleratesRate_of_lt_fixedThreshold (I := I) N R M hM ht hmal htype
    (half_pos hm) (fun i => (half_lt_self hm).trans_le (inf'_le _ (mem_univ i))) ε hε
  exact ⟨l₀, fun l hl ν hν => hl₀ l hl ν fun L => (hν L).trans (half_pos hm).le⟩

end MalignantEnumerator

namespace HilbertMB

open HilbertStrip

section Level

variable {Out : Type} [Fintype Out] [DecidableEq Out]
  {n : ℕ} {B Lb M : Type} [Fintype B] [DecidableEq B] [Fintype Lb] [DecidableEq Lb] [Fintype M]
  [DecidableEq M] {Lk Le Lg : Type} [Fintype Lk] [DecidableEq Lk] [Fintype Le] [DecidableEq Le]
  [Fintype Lg] [DecidableEq Lg] {n' : ℕ} {B' Lb' M' : Type} [Fintype B'] [DecidableEq B']
  [Fintype Lb'] [DecidableEq Lb'] [Fintype M'] [DecidableEq M']
  {C' : CMCircuit n' (B' → Lb') M' Out} {blk' : Fin (n' + 2) → Finset B'}
  {C : CMCircuit n (B → Lb) M Out} {Λ : Layout n B Lk} {D : DecSim C' blk' C Λ Le Lg}

/-- **The enumerator of a location is at most the polynomial of its type** (Gottesman,
Theorem 14.7, eq. (14.61)): if the exRec of `j` has at most `A` locations and at most `Mc r`
minimal malignant sets of `r` locations, the enumerator of `j` at a rate `q ≥ 0` is at most
`∑_{r = t + 1}^{A} Mc r q ^ r`. -/
theorem DecSim.malLevelReduction_enumerator_le_poly {t A : ℕ}
    (hc : D.CorrectBy (DagExRec.Wiring.countBad (Le := Le) (Lg := fun _ => Lg) t))
    {j : Fin (n + 2)} (hA : #(Λ.W.exRec (Le := Le) (Lg := fun _ => Lg) j fun _ => false) ≤ A)
    {Mc : ℕ → ℝ} (hM : ∀ r, (#((D.minMal t j).filter fun U => #U = r) : ℝ) ≤ Mc r) {q : ℝ}
    (hq : 0 ≤ q) :
    (D.malLevelReduction t hc).enumerator j q ≤ MalignantEnumerator.poly Mc t A q := by
  rw [DecSim.malLevelReduction_enumerator, DecSim.sum_minMal_eq_poly hc j hA]
  exact sum_le_sum fun r _ => mul_le_mul_of_nonneg_right (hM r) (pow_nonneg hq r)

end Level

section Tower

variable {Out : Type} [Fintype Out] [DecidableEq Out] {n : ℕ → ℕ}
  {B Lb M Lk Le Lg : ℕ → Type} [∀ k, Fintype (B k)] [∀ k, DecidableEq (B k)]
  [∀ k, Fintype (Lb k)] [∀ k, DecidableEq (Lb k)]
  [∀ k, Fintype (M k)] [∀ k, DecidableEq (M k)]
  [∀ k, Fintype (Lk k)] [∀ k, DecidableEq (Lk k)] [∀ k, Fintype (Le k)]
  [∀ k, DecidableEq (Le k)] [∀ k, Fintype (Lg k)] [∀ k, DecidableEq (Lg k)]

/-- **Theorem 14.7** (Gottesman, p. 273, with Theorem 10.4) **for towers of circuits with
measurement and classical feed-forward under block-local CP faults, with semantic minimal
malignant sets, any `t ≥ 1` and one count per type of exRec.** Let `C k` be circuits laid out in
blocks `Λ k`, each level `C (k + 1)` being an `FT(C k)` in decoded coordinates (`DecSim`) whose
exRecs with at most `t` faults are correct (Theorem 14.1), with exRecs of at most `A` locations.
Let there be finitely many types `i` of exRec with counts `Mc i r`, such that for every location
of every level the number of minimal malignant sets of `r` locations of its exRec is at most
`Mc i r` for one type `i`. Then the tower tolerates every rate `p` below the thresholds of
eq. (14.61) of all the types: the type with the smallest solution governs. -/
theorem toleratesRate_decTower_minMal (C : ∀ k, CMCircuit (n k) (B k → Lb k) (M k) Out)
    (Λ : ∀ k, Layout (n k) (B k) (Lk k))
    (D : ∀ k, DecSim (C (k + 1)) (Λ (k + 1)).blk (C k) (Λ k) (Le k) (Lg k)) {t : ℕ} (ht : 1 ≤ t)
    (hc : ∀ k, (D k).CorrectBy
      (DagExRec.Wiring.countBad (Le := Le k) (Lg := fun _ => Lg k) t))
    {ι : Type*} [Finite ι] [Nonempty ι] (Mc : ι → ℕ → ℝ) (hM : ∀ i r, 0 ≤ Mc i r) {A : ℕ}
    (hA : ∀ k j, #((Λ k).W.exRec (Le := Le k) (Lg := fun _ => Lg k) j fun _ => false) ≤ A)
    (htype : ∀ k j, ∃ i, ∀ r,
      (#(((D k).minMal t j).filter fun U => #U = r) : ℝ) ≤ Mc i r)
    (I : Type*) [Fintype I] {p : ℝ} (hp0 : 0 ≤ p)
    (hp : ∀ i, p < MalignantEnumerator.fixedThreshold (Mc i) t A) :
    ToleratesRate I (fun k => (C k).noisyViewAny (Λ k).blk) p :=
  MalignantEnumerator.toleratesRate_of_nonneg_of_lt_fixedThreshold _
    (fun k => (D k).malLevelReduction t (hc k)) Mc hM ht
    (fun k _ _ hS => DecSim.lt_card_of_mem_malLevelReduction (hc k) hS)
    (fun k j => (htype k j).imp fun _ hi _ hq =>
      DecSim.malLevelReduction_enumerator_le_poly (hc k) (hA k j) hi hq) hp0 hp

/-- **The accuracy of the level `l`** (Gottesman, Theorem 14.7, eq. (14.57) with the enumerators
of eq. (14.61)): in the setting of `toleratesRate_decTower_minMal`, for any `t`, if at the rate
`p > 0` the polynomial of eq. (14.61) of every type is at most `θ p` with `θ ≤ 1`, noise of rate
at most `p` on the level `l` gives an outcome distribution within
`T p θ ^ (∑_{j < l} (t + 1) ^ j)` of the ideal one, `T` the number of locations of `C 0`. -/
theorem statDist_le_decTower_minMal (C : ∀ k, CMCircuit (n k) (B k → Lb k) (M k) Out)
    (Λ : ∀ k, Layout (n k) (B k) (Lk k))
    (D : ∀ k, DecSim (C (k + 1)) (Λ (k + 1)).blk (C k) (Λ k) (Le k) (Lg k)) {t : ℕ}
    (hc : ∀ k, (D k).CorrectBy
      (DagExRec.Wiring.countBad (Le := Le k) (Lg := fun _ => Lg k) t))
    {ι : Type*} (Mc : ι → ℕ → ℝ) {A : ℕ}
    (hA : ∀ k j, #((Λ k).W.exRec (Le := Le k) (Lg := fun _ => Lg k) j fun _ => false) ≤ A)
    (htype : ∀ k j, ∃ i, ∀ r,
      (#(((D k).minMal t j).filter fun U => #U = r) : ℝ) ≤ Mc i r)
    {I : Type*} [Fintype I] {p θ : ℝ} (hp0 : 0 < p) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hθ : ∀ i, MalignantEnumerator.poly (Mc i) t A p ≤ θ * p) (l : ℕ)
    (ν : AdvNoise ((C l).noisyViewAny (Λ l).blk) I) (hν : ∀ L, ν.rate L ≤ p) :
    statDist ν.out (C 0).ideal ≤
      (n 0 + 2 : ℕ) * (p * θ ^ ∑ j ∈ range l, (t + 1) ^ j) := by
  have hcθ : θ / p ^ t * p ^ t = θ := div_mul_cancel₀ _ (pow_pos hp0 t).ne'
  have h := statDist_out_ideal_le_of_levelReduces (fun k => (C k).noisyViewAny (Λ k).blk)
    (div_nonneg hθ0 (pow_nonneg hp0.le t)) hp0.le (hcθ.trans_le hθ1)
    (fun k q hq hqp => ((D k).malLevelReduction t (hc k)).levelReduces_of_enumerator_le
      (fun _ _ hS => DecSim.lt_card_of_mem_malLevelReduction (hc k) hS) hp0
      (fun j => by
        obtain ⟨i, hi⟩ := htype k j
        exact (DecSim.malLevelReduction_enumerator_le_poly (hc k) (hA k j) hi hp0.le).trans
          (hθ i)) hq hqp) l ν hν
  rwa [hcθ, Fintype.card_fin] at h

omit [∀ k, Fintype (Lk k)] [∀ k, Fintype (Le k)] [∀ k, Fintype (Lg k)] in
/-- **Theorem 14.7 for a family of sets dominating the malignant sets**: as
`toleratesRate_decTower_minMal`, Procedure 14.1 being run with the criterion "the faults of the
exRec contain a member of the family `mal k j`", whose good exRecs are correct; every member has
more than `t` locations and the enumerators of the families are bounded by the polynomials of
finitely many types. -/
theorem toleratesRate_decTower_fam (C : ∀ k, CMCircuit (n k) (B k → Lb k) (M k) Out)
    (Λ : ∀ k, Layout (n k) (B k) (Lk k))
    (D : ∀ k, DecSim (C (k + 1)) (Λ (k + 1)).blk (C k) (Λ k) (Le k) (Lg k))
    (mal : ∀ k, Fin (n k + 2) → Finset (Finset (Site (n k) (Lk k) (Le k) (Lg k))))
    (hc : ∀ k, (D k).CorrectBy (MBSim.famBad (mal k)))
    {ι : Type*} [Finite ι] [Nonempty ι] (Mc : ι → ℕ → ℝ) (hM : ∀ i r, 0 ≤ Mc i r) {t A : ℕ}
    (ht : 1 ≤ t) (hmal : ∀ k j, ∀ S ∈ mal k j, t + 1 ≤ #S)
    (htype : ∀ k j, ∃ i, ∀ q, 0 ≤ q →
      ∑ S ∈ mal k j, q ^ #S ≤ MalignantEnumerator.poly (Mc i) t A q)
    (I : Type*) [Fintype I] {p : ℝ} (hp0 : 0 ≤ p)
    (hp : ∀ i, p < MalignantEnumerator.fixedThreshold (Mc i) t A) :
    ToleratesRate I (fun k => (C k).noisyViewAny (Λ k).blk) p :=
  MalignantEnumerator.toleratesRate_of_nonneg_of_lt_fixedThreshold _
    (fun k => (D k).levelReductionBy _ (hc k) (mal k) fun _ _ _ h => h) Mc hM ht
    (fun k j T hT => by simpa using hmal k j _ ((D k).mem_pre.mp hT))
    (fun k j => (htype k j).imp fun _ hi q hq =>
      ((D k).levelReductionBy_enumerator_le _ (hc k) (mal k) (fun _ _ _ h => h) j hq).trans
        (hi q hq)) hp0 hp

end Tower

end HilbertMB
