/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.NoisyCircuit
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp

/-!
# Level reduction

One level of a fault-tolerant simulation turns a circuit `N₀` into a larger circuit `N₁` in
which every location of `N₀` is replaced by a gadget. *Level reduction* is the statement that
`N₁` under adversarial local stochastic noise behaves exactly as `N₀` under adversarial local
stochastic noise with smaller rates.

A `LevelReduction N₁ N₀` records what a simulation has to provide for this:

* `bad Φ`: the locations of `N₀` whose extended rectangle is bad when the faults of `N₁` are the
  fault path `Φ`;
* `sim`: every realization of `N₁` confined to `Φ` has the outcome distribution of a realization
  of `N₀` confined to `bad Φ` (the simulation is correct wherever it is not bad);
* `malignant L`: a family of sets of locations of `N₁` attached to the location `L` of `N₀`, and
  `exists_disjoint_witness`: for every fault path, the bad locations have pairwise disjoint
  witnesses, each a member of the malignant family of its location contained in the fault path.

The theorem `LevelReduction.reduce_out` then says that noise `ν` on `N₁` is simulated by the
noise `R.reduce ν` on `N₀`, whose rate at `L` is the sum over the malignant sets of `L` of the
products of the rates of `ν`. If every malignant set has `t + 1` elements and there are at most
`c` of them per location, the rate `q` becomes at most `c * q ^ (t + 1)`.

Source: Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 14.6
(Procedure 14.1, Lemma 14.5, Theorem 14.6) and Section 14.7.2 (Theorem 14.7).

## Main definitions

* `LevelReduces I N₁ N₀ q q'`: noise of rate `q` on `N₁` is simulated by noise of rate `q'`
  on `N₀`.
* `LevelReduction N₁ N₀`: the data and properties of one level of simulation.
* `LevelReduction.rate`, `LevelReduction.enumerator`: the rate after reduction and the
  enumerator of the malignant sets of a location.
* `LevelReduction.reduce`: the simulating noise.

## Main statements

* `sum_pow_card_le_sum_choose`: the enumerator of a family of sets with more than `t` elements.
* `LevelReduction.bad_empty`: without faults nothing is bad.
* `LevelReduction.reduce_out`, `LevelReduction.reduce_rate`: level reduction (Theorem 14.6).
* `LevelReduction.levelReduces`: level reduction with uniform rates.
* `LevelReduction.enumerator_le_choose_mul`: the count `A.choose (t + 1) * q ^ (t + 1)`.
* `LevelReduction.enumerator_mul_pow_le`: an enumerator without terms of degree at most `t` is
  dominated on `[0, p₀]` by its value at `p₀` times `(q / p₀) ^ (t + 1)`.
-/

open Finset

/-- **The enumerator of a family of large subsets**: if every member of `𝓜` is a subset of `R`
with more than `t` elements, then `∑_{M ∈ 𝓜} q ^ #M ≤ ∑_{r > t} (#R).choose r * q ^ r`. -/
theorem sum_pow_card_le_sum_choose {α : Type*} {𝓜 : Finset (Finset α)} {R : Finset α}
    {t : ℕ} (hsub : ∀ M ∈ 𝓜, M ⊆ R) (hcard : ∀ M ∈ 𝓜, t < M.card) {q : ℝ}
    (hq : 0 ≤ q) :
    ∑ M ∈ 𝓜, q ^ M.card ≤ ∑ r ∈ Icc (t + 1) R.card, (R.card.choose r : ℝ) * q ^ r := by
  classical
  calc ∑ M ∈ 𝓜, q ^ M.card
      ≤ ∑ M ∈ (Icc (t + 1) R.card).biUnion fun r => R.powersetCard r, q ^ M.card :=
        sum_le_sum_of_subset_of_nonneg (fun M hM => mem_biUnion.mpr ⟨M.card, mem_Icc.mpr
          ⟨hcard M hM, card_le_card (hsub M hM)⟩, mem_powersetCard.mpr ⟨hsub M hM, rfl⟩⟩)
          fun _ _ _ => pow_nonneg hq _
    _ = ∑ r ∈ Icc (t + 1) R.card, ∑ M ∈ R.powersetCard r, q ^ M.card :=
        sum_biUnion fun r _ r' _ hrr' => disjoint_left.mpr fun M hM hM' =>
          hrr' ((mem_powersetCard.mp hM).2.symm.trans (mem_powersetCard.mp hM').2)
    _ = _ := by
        refine sum_congr rfl fun r _ => ?_
        rw [sum_congr rfl fun M hM => by rw [(mem_powersetCard.mp hM).2], sum_const,
          card_powersetCard, nsmul_eq_mul]

variable {Loc₁ Loc₀ Out : Type*} [Fintype Out]

/-- Adversarial local stochastic noise on `N₁` with rates at most `q` and hidden variable `I` is
simulated by adversarial local stochastic noise on `N₀` with rates at most `q'`: same hidden
variable, same outcome distribution (the conclusion of Gottesman, Theorem 14.6, p. 267, for
uniform rates). -/
def LevelReduces [DecidableEq Loc₁] [DecidableEq Loc₀] (I : Type*) [Fintype I]
    (N₁ : NoisyCircuit Loc₁ Out) (N₀ : NoisyCircuit Loc₀ Out) (q q' : ℝ) : Prop :=
  ∀ ν : AdvNoise N₁ I, (∀ l, ν.rate l ≤ q) →
    ∃ ν' : AdvNoise N₀ I, ν'.out = ν.out ∧ ∀ L, ν'.rate L ≤ q'

/-- What one level of a fault-tolerant simulation of `N₀` by `N₁` provides to the threshold
theorem (Gottesman, Section 14.6: `sim` is Lemma 14.5, p. 266; `bad` and
`exists_disjoint_witness` are the specification of Procedure 14.1, p. 265; `malignant` is the
family of malignant sets of the extended rectangle of a location, Definition 14.7, p. 252). -/
structure LevelReduction (N₁ : NoisyCircuit Loc₁ Out) (N₀ : NoisyCircuit Loc₀ Out) where
  /-- The locations of `N₀` that are bad for a fault path of `N₁`. -/
  bad : Finset Loc₁ → Finset Loc₀
  /-- The malignant sets of locations of `N₁` attached to a location of `N₀`. -/
  malignant : Loc₀ → Finset (Finset Loc₁)
  /-- A realization of `N₁` confined to `Φ` has the outcome distribution of a realization of
  `N₀` confined to the bad locations of `Φ`. -/
  sim : ∀ {Φ : Finset Loc₁} (r : N₁.Real Φ), ∃ r' : N₀.Real (bad Φ), N₀.out r' = N₁.out r
  /-- The bad locations of a fault path have pairwise disjoint malignant witnesses in it. -/
  exists_disjoint_witness : ∀ Φ : Finset Loc₁, ∃ g : Loc₀ → Finset Loc₁,
    (∀ L ∈ bad Φ, g L ∈ malignant L ∧ g L ⊆ Φ) ∧
      ∀ L ∈ bad Φ, ∀ L' ∈ bad Φ, L ≠ L' → Disjoint (g L) (g L')

namespace LevelReduction

variable {N₁ : NoisyCircuit Loc₁ Out} {N₀ : NoisyCircuit Loc₀ Out}

/-- The error rate of the location `L` of the simulated circuit, when the locations of the
simulation have the rates `p`: the sum over the malignant sets of `L` of the products of their
rates (Gottesman, Theorem 14.6, p. 267). -/
def rate (R : LevelReduction N₁ N₀) (p : Loc₁ → ℝ) (L : Loc₀) : ℝ :=
  ∑ S ∈ R.malignant L, ∏ l ∈ S, p l

/-- The enumerator of the malignant sets of the location `L`: the polynomial `∑ S, q ^ #S`,
that is `∑ r, M r * q ^ r` where `M r` is the number of malignant sets with `r` elements
(Gottesman, Theorem 14.7, p. 273). -/
def enumerator (R : LevelReduction N₁ N₀) (L : Loc₀) (q : ℝ) : ℝ :=
  ∑ S ∈ R.malignant L, q ^ #S

/-- Without faults no location is bad, provided the empty set is not malignant. With `sim`, this
shows that the fault-free simulation has the outcome distribution of the fault-free simulated
circuit. -/
theorem bad_empty (R : LevelReduction N₁ N₀) (h : ∀ L, ∅ ∉ R.malignant L) : R.bad ∅ = ∅ := by
  obtain ⟨g, hg, -⟩ := R.exists_disjoint_witness ∅
  refine eq_empty_of_forall_notMem fun L hL => h L ?_
  obtain ⟨h1, h2⟩ := hg L hL
  rwa [subset_empty.mp h2] at h1

theorem rate_nonneg (R : LevelReduction N₁ N₀) {p : Loc₁ → ℝ} (hp : ∀ l, 0 ≤ p l) (L : Loc₀) :
    0 ≤ R.rate p L :=
  sum_nonneg fun _ _ => prod_nonneg fun l _ => hp l

theorem rate_le_enumerator (R : LevelReduction N₁ N₀) {p : Loc₁ → ℝ} {q : ℝ}
    (hp0 : ∀ l, 0 ≤ p l) (hp : ∀ l, p l ≤ q) (L : Loc₀) : R.rate p L ≤ R.enumerator L q :=
  sum_le_sum fun S _ =>
    calc ∏ l ∈ S, p l ≤ ∏ _l ∈ S, q := prod_le_prod₀ (fun l _ => hp0 l) fun l _ => hp l
      _ = q ^ #S := prod_const q

/-- If every malignant set of `L` has `t + 1` elements, the enumerator is the number of
malignant sets times `q ^ (t + 1)`. -/
theorem enumerator_eq_card_mul (R : LevelReduction N₁ N₀) {L : Loc₀} {t : ℕ}
    (ht : ∀ S ∈ R.malignant L, #S = t + 1) (q : ℝ) :
    R.enumerator L q = #(R.malignant L) * q ^ (t + 1) := by
  rw [enumerator, sum_congr rfl fun S hS => by rw [ht S hS], sum_const, nsmul_eq_mul]

/-- The crude count of malignant sets: if they are sets of `t + 1` locations of a set `E` of at
most `A` locations (the extended rectangle of `L`), the enumerator is at most
`A.choose (t + 1) * q ^ (t + 1)` (Gottesman, eq. (14.54), p. 271, where `t = 1`). -/
theorem enumerator_le_choose_mul (R : LevelReduction N₁ N₀) {L : Loc₀} {t A : ℕ}
    {E : Finset Loc₁} (hE : R.malignant L ⊆ E.powersetCard (t + 1)) (hA : #E ≤ A) {q : ℝ}
    (hq : 0 ≤ q) : R.enumerator L q ≤ A.choose (t + 1) * q ^ (t + 1) := by
  rw [R.enumerator_eq_card_mul fun S hS => (mem_powersetCard.mp (hE hS)).2]
  gcongr
  calc #(R.malignant L) ≤ #(E.powersetCard (t + 1)) := card_le_card hE
    _ = (#E).choose (t + 1) := card_powersetCard _ _
    _ ≤ A.choose (t + 1) := Nat.choose_le_choose _ hA

/-- If every malignant set of `L` has more than `t` elements, the enumerator on `[0, p₀]` is
dominated by its value at `p₀` scaled by `(q / p₀) ^ (t + 1)`, here in a form without division.
This replaces the crude count by the exact enumerator in the threshold
(Gottesman, Theorem 14.7, p. 273). -/
theorem enumerator_mul_pow_le (R : LevelReduction N₁ N₀) {L : Loc₀} {t : ℕ}
    (ht : ∀ S ∈ R.malignant L, t + 1 ≤ #S) {q p₀ : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ p₀) :
    R.enumerator L q * p₀ ^ (t + 1) ≤ R.enumerator L p₀ * q ^ (t + 1) := by
  unfold enumerator
  rw [sum_mul, sum_mul]
  refine sum_le_sum fun S hS => ?_
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (ht S hS)
  rw [hk, pow_add q (t + 1) k, pow_add p₀ (t + 1) k]
  have h1 : q ^ k ≤ p₀ ^ k := pow_le_pow_left₀ hq0 hq k
  have h2 : 0 ≤ q ^ (t + 1) * p₀ ^ (t + 1) :=
    mul_nonneg (pow_nonneg hq0 _) (pow_nonneg (hq0.trans hq) _)
  calc q ^ (t + 1) * q ^ k * p₀ ^ (t + 1) = q ^ (t + 1) * p₀ ^ (t + 1) * q ^ k := by ring
    _ ≤ q ^ (t + 1) * p₀ ^ (t + 1) * p₀ ^ k := mul_le_mul_of_nonneg_left h1 h2
    _ = p₀ ^ (t + 1) * p₀ ^ k * q ^ (t + 1) := by ring

variable [DecidableEq Loc₁] [DecidableEq Loc₀] {I : Type*} [Fintype I] [Finite Loc₁]

/-- The probabilistic half of level reduction: the probability that all locations of `T` are
bad is at most the product over `T` of the rates after reduction. -/
theorem sum_bad_superset_le (R : LevelReduction N₁ N₀) (ν : AdvNoise N₁ I) (T : Finset Loc₀) :
    ∑ i with T ⊆ R.bad (ν.path i), ν.w i ≤ ∏ L ∈ T, R.rate ν.rate L := by
  cases nonempty_fintype Loc₁
  rw [← ν.sum_pathWeight fun Φ => T ⊆ R.bad Φ]
  refine ν.isLocalStochastic_pathWeight.sum_le_prod_of_disjoint_witness T R.malignant
    (fun Φ => T ⊆ R.bad Φ) fun Φ hΦ => ?_
  obtain ⟨g, hg, hd⟩ := R.exists_disjoint_witness Φ
  exact ⟨g, fun L hL => hg L (hΦ hL), fun L hL L' hL' hne => hd L (hΦ hL) L' (hΦ hL') hne⟩

/-- The noise on the simulated circuit `N₀` that reproduces the noise `ν` on the simulation
`N₁`: same hidden variable and probabilities, the bad locations as fault path, a realization
provided by `sim`, and the rates `R.rate ν.rate` (Gottesman, Theorem 14.6, p. 267). -/
noncomputable def reduce (R : LevelReduction N₁ N₀) (ν : AdvNoise N₁ I) : AdvNoise N₀ I where
  w := ν.w
  w_nonneg := ν.w_nonneg
  w_sum := ν.w_sum
  path i := R.bad (ν.path i)
  real i := (R.sim (ν.real i)).choose
  rate := R.rate ν.rate
  sum_superset_le := R.sum_bad_superset_le ν

@[simp]
theorem reduce_rate (R : LevelReduction N₁ N₀) (ν : AdvNoise N₁ I) :
    (R.reduce ν).rate = R.rate ν.rate := rfl

@[simp]
theorem reduce_path (R : LevelReduction N₁ N₀) (ν : AdvNoise N₁ I) (i : I) :
    (R.reduce ν).path i = R.bad (ν.path i) := rfl

/-- Level reduction: the simulated circuit under the reduced noise has the outcome distribution
of the simulation under the original noise (Gottesman, Theorem 14.6, p. 267). -/
theorem reduce_out (R : LevelReduction N₁ N₀) (ν : AdvNoise N₁ I) : (R.reduce ν).out = ν.out := by
  funext x
  unfold AdvNoise.out
  refine sum_congr rfl fun i _ => ?_
  change ν.w i * N₀.out (R.sim (ν.real i)).choose x = _
  rw [(R.sim (ν.real i)).choose_spec]

/-- Level reduction with uniform rates: if the enumerators of all locations are at most `q'` at
`q`, noise of rate `q` on the simulation is simulated by noise of rate `q'`. -/
theorem levelReduces (R : LevelReduction N₁ N₀) {q q' : ℝ} (h : ∀ L, R.enumerator L q ≤ q') :
    LevelReduces I N₁ N₀ q q' :=
  fun ν hν => ⟨R.reduce ν, R.reduce_out ν, fun L =>
    (R.rate_le_enumerator ν.rate_nonneg hν L).trans (h L)⟩

/-- Level reduction when the malignant sets are sets of `t + 1` locations of extended rectangles
of at most `A` locations: the rate `q` becomes at most `A.choose (t + 1) * q ^ (t + 1)`
(Gottesman, eq. (14.54), p. 271, where `t = 1`). -/
theorem levelReduces_choose (R : LevelReduction N₁ N₀) {t A : ℕ} (E : Loc₀ → Finset Loc₁)
    (hE : ∀ L, R.malignant L ⊆ (E L).powersetCard (t + 1)) (hA : ∀ L, #(E L) ≤ A) {q : ℝ}
    (hq : 0 ≤ q) : LevelReduces I N₁ N₀ q (A.choose (t + 1) * q ^ (t + 1)) :=
  R.levelReduces fun L => R.enumerator_le_choose_mul (hE L) (hA L) hq

/-- Level reduction from the exact enumerators: if every malignant set has more than `t`
elements and every enumerator at `p₀` is at most `θ * p₀`, the rate `q ≤ p₀` becomes at most
`θ / p₀ ^ t * q ^ (t + 1)` (Gottesman, Theorem 14.7, p. 273). -/
theorem levelReduces_of_enumerator_le (R : LevelReduction N₁ N₀) {t : ℕ}
    (ht : ∀ L, ∀ S ∈ R.malignant L, t + 1 ≤ #S) {p₀ θ : ℝ} (hp₀ : 0 < p₀)
    (hθ : ∀ L, R.enumerator L p₀ ≤ θ * p₀) {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ p₀) :
    LevelReduces I N₁ N₀ q (θ / p₀ ^ t * q ^ (t + 1)) := by
  refine R.levelReduces fun L => ?_
  have h1 := R.enumerator_mul_pow_le (ht L) hq0 hq
  have h2 : R.enumerator L p₀ * q ^ (t + 1) ≤ θ * p₀ * q ^ (t + 1) :=
    mul_le_mul_of_nonneg_right (hθ L) (pow_nonneg hq0 _)
  have h12 := h1.trans h2
  rw [← le_div_iff₀ (pow_pos hp₀ _)] at h12
  refine h12.trans_eq ?_
  rw [pow_succ p₀ t]
  field_simp

end LevelReduction
