/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.MagicTower.Listing
import FTQCLean.FT.Hamiltonian.MagicTower.MagicDistill
import FTQCLean.FT.Hamiltonian.Universal.UnivRates
import FTQCLean.FT.Tower.Magic.CompiledDistilled

/-!
# The bad fault paths of the towers with distillation factories

The composite circuit of a consumer of magic states and its distillation factories is simulated
by the level `n` of a scheduled tower. A fault path of the level is *good* when its bad set in the
composite circuit contains no malignant set: no location other than an input wait of a raw magic
state, and no malignant set of leaves of a factory. This file bounds the fault-path operators on
the paths that are not good (Lemma 15.6 with the distillation bound of Section 13.4), for every
locally bounded family, every magic register that consists of the leaves, and every order of the
locations of the composite circuit (`QHam.Listing`). Then it chooses the number of rounds of
distillation and the level that make the bound small.

## Main definitions

* `QHam.IsLeafReg A M F S`: the magic register `S` consists of the leaves of the factories.
* `QHam.goodW A M F S n Ω`: the good fault paths of the level `n`.
* `QHam.malBound a b N₀ N K r n x`: the bound on the other fault paths at the rate `x`;
  `QHam.distBound a b A M r n x`: the same for the scheduled tower of the consumer `A`.

## Main statements

* `QHam.exists_norm_sum_jpushW_malSet_le`, `QHam.exists_sum_not_goodW_le`: the fault-path
  operators on the paths that are not good have a sum of norm at most `malBound`.
* `QHam.malBound_le`: the bound is small if the number of rounds and the level are large enough.
* `QHam.exists_rounds_forall_level`: such numbers of rounds and levels exist below the threshold.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3, Theorem 15.5 and Lemma 15.6 (p. 309), Lemma 15.7 (p. 312); Sections 13.4-13.5
(distillation, malignant sets).
-/

open Matrix Finset

namespace QHam

open QCoh QIn CSSTower HTower STower ATower CoherentTower NonMarkovianModel NonMarkovianLimit
  MTower MInj QFF DistillTower

universe u

section Good

variable {Out Rm : Type} [Fintype Rm] [DecidableEq Rm] (A : FCircuit Out) (M : MagicIn A Rm)
  (F : Fac) {Λ : Listing (compW A M F)} {𝓜 : Type}
  [SMagic 𝓜 (relist (compW A M F) Λ) (Rm × F.Lv)]

/-- **A magic register of the leaves**: the register of the composite circuit, in some order of
its locations, that consists of the raw magic states of the factories, each with its input wait as
first location. -/
structure IsLeafReg (S : 𝓜) : Prop where
  ι : (SMagic.reg S).ι = leafQ A M F
  wl : (SMagic.reg S).wl = Sum.inl

/-- **The good fault paths of the level `n`**: no malignant set of the composite (a location other
than an input wait, or a malignant set of leaves of a factory) lies in the level-`0` bad set. -/
def goodW (S : 𝓜) (n : ℕ) (Ω : Finset (jlevelW S n).B.L) : Prop :=
  ¬ ∃ T ∈ malSet A M F, T ⊆ jbadToW S n Ω

/-- Goodness of a fault path of the level `n` is decided classically. -/
noncomputable instance (S : 𝓜) (n : ℕ) : DecidablePred (goodW A M F S n) := Classical.decPred _

end Good

/-- **The bound on the bad fault paths** at the rate `x`: `(1 + c) ^ N (1 + malCost r ω) ^ K - 1`
with `c = N₀ (a x) ^ (2 ^ n)` and `ω = b (2 x + c)`, where `n` is the level, `r` the number of
rounds of distillation, `N₀` the number of locations of the level `0` with its waits, `N` that of
the composite circuit and `K` the number of magic states of the consumer. -/
noncomputable def malBound (a b : ℝ) (N₀ N K r n : ℕ) (x : ℝ) : ℝ :=
  (1 + N₀ * (a * x) ^ 2 ^ n) ^ N *
    (1 + malCost r (b * (2 * x + N₀ * (a * x) ^ 2 ^ n))) ^ K - 1

/-- **The bound `QHam.malBound` for the scheduled tower of a consumer `A` of magic states** with
its factories of `r` rounds of distillation. -/
noncomputable abbrev distBound {Out Rm : Type} [Fintype Rm] [DecidableEq Rm] (a b : ℝ)
    (A : FCircuit Out) (M : MagicIn A Rm) (r n : ℕ) (x : ℝ) : ℝ :=
  malBound a b (Fintype.card (jlevelW (compMagic A M (Fac.depth r)) 0).B.L)
    (Fintype.card (comp A M (Fac.depth r)).C.L) (Fintype.card Rm) r n x

/-- **The operators grouped by their bad sets, on the sets that contain a malignant set**
(Lemma 15.6 with the distillation bound). There are constants `a, b ≥ 1` with the following
property. Take a locally bounded family of operators with the rate `x` on the fault paths of the
level `n` of the scheduled tower of a composite circuit with `r`-round factories, in any order of
its locations, with `x ≤ 1`, `a x ≤ 1` and `N₀ (a x) ^ (2 ^ n) ≤ 1`. Then the sum of the grouped
operators over the bad sets that contain a malignant set has norm at most `QHam.malBound`. -/
theorem exists_norm_sum_jpushW_malSet_le : ∃ a b : ℝ, 1 ≤ a ∧ 1 ≤ b ∧
    ∀ {Out Rm : Type} [Fintype Rm] [DecidableEq Rm] {A : FCircuit Out} {M : MagicIn A Rm} {r : ℕ}
      {Λ : Listing (compW A M (Fac.depth r))} {𝓜 : Type}
      [SMagic 𝓜 (relist (compW A M (Fac.depth r)) Λ) (Rm × (Fac.depth r).Lv)] {S : 𝓜},
      IsLeafReg A M (Fac.depth r) S → ∀ (n : ℕ) {E : Type u} [SeminormedAddCommGroup E]
        [NormedSpace ℝ E] {Wt : Finset (jlevelW S n).B.L → E} {x : ℝ}, 0 ≤ x → x ≤ 1 →
        a * x ≤ 1 → (Fintype.card (jlevelW S 0).B.L : ℝ) * (a * x) ^ 2 ^ n ≤ 1 →
        IsLocallyBounded Wt (fun _ => x) →
        ‖∑ Φ : Finset (compW A M (Fac.depth r)).C.L with ∃ T ∈ malSet A M (Fac.depth r), T ⊆ Φ,
            jpushW S n Wt Φ‖ ≤
          malBound a b (Fintype.card (jlevelW S 0).B.L)
            (Fintype.card (comp A M (Fac.depth r)).C.L) (Fintype.card Rm) r n x := by
  obtain ⟨a, b, ha, hb, hab⟩ := exists_rates_jpushW.{u}
  refine ⟨a, b, ha, hb, fun {Out Rm _ _ A M r Λ 𝓜 _ S} hS n E _ _ Wt x hx hx1 hax hN hW => ?_⟩
  have hP := hab S n Wt hx hx hx1 hax hN (IsLocallyBounded.mono_rate hW (fun _ => hx) fun l => by
    unfold rate2
    split_ifs <;> exact le_rfl)
  have hc : 0 ≤ (Fintype.card (jlevelW S 0).B.L : ℝ) * (a * x) ^ 2 ^ n := by positivity
  rw [← two_mul] at hP
  have e : ∀ c ω : ℝ, rate2 (jlev0 S) c ω = rate2 (jlevel (compMagic A M (Fac.depth r)) 0) c ω :=
    fun c ω => by
      have hwl : (jlev0 S).wl = (jlevel (compMagic A M (Fac.depth r)) 0).wl := hS.wl
      funext l
      unfold rate2
      rw [hwl]
      rfl
  rw [e] at hP
  exact norm_sum_malSet_le A M r hc (by positivity) hP

/-- **The bad fault paths have a small sum** (Lemma 15.6 with the distillation bound): under the
hypotheses of `QHam.exists_norm_sum_jpushW_malSet_le`, the sum of the operators over the fault
paths of the level that are not good has norm at most `QHam.malBound`. -/
theorem exists_sum_not_goodW_le : ∃ a b : ℝ, 1 ≤ a ∧ 1 ≤ b ∧
    ∀ {Out Rm : Type} [Fintype Rm] [DecidableEq Rm] {A : FCircuit Out} {M : MagicIn A Rm} {r : ℕ}
      {Λ : Listing (compW A M (Fac.depth r))} {𝓜 : Type}
      [SMagic 𝓜 (relist (compW A M (Fac.depth r)) Λ) (Rm × (Fac.depth r).Lv)] {S : 𝓜},
      IsLeafReg A M (Fac.depth r) S → ∀ (n : ℕ) {E : Type u} [SeminormedAddCommGroup E]
        [NormedSpace ℝ E] {Wt : Finset (jlevelW S n).B.L → E} {x : ℝ}, 0 ≤ x → x ≤ 1 →
        a * x ≤ 1 → (Fintype.card (jlevelW S 0).B.L : ℝ) * (a * x) ^ 2 ^ n ≤ 1 →
        IsLocallyBounded Wt (fun _ => x) →
        ‖∑ Ω with ¬ goodW A M (Fac.depth r) S n Ω, Wt Ω‖ ≤
          malBound a b (Fintype.card (jlevelW S 0).B.L)
            (Fintype.card (comp A M (Fac.depth r)).C.L) (Fintype.card Rm) r n x := by
  obtain ⟨a, b, ha, hb, hab⟩ := exists_norm_sum_jpushW_malSet_le.{u}
  refine ⟨a, b, ha, hb, fun {Out Rm _ _ A M r Λ 𝓜 _ S} hS n E _ _ Wt x hx hx1 hax hN hW => ?_⟩
  refine (congrArg norm ?_).trans_le (hab hS n hx hx1 hax hN hW)
  let dec : DecidablePred fun Φ : Finset (compW A M (Fac.depth r)).C.L =>
      ∃ T ∈ malSet A M (Fac.depth r), T ⊆ Φ := fun Φ => inferInstance
  refine Eq.trans ?_ (@SMagic.sum_jpushW _ _ _ _ _ _ _ _ _ S n Wt
    (fun Φ : Finset (compW A M (Fac.depth r)).C.L => ∃ T ∈ malSet A M (Fac.depth r), T ⊆ Φ)
    dec).symm
  exact sum_congr (@filter_congr _ (fun Ω => ¬ goodW A M (Fac.depth r) S n Ω)
    (fun Ω => ∃ T ∈ malSet A M (Fac.depth r), T ⊆ jbadToW S n Ω) _
    (fun Ω => dec (jbadToW S n Ω)) _ fun Ω _ => not_not) fun _ _ => rfl

/-! ### The choice of the number of rounds and of the level -/

/-- The rates below the threshold `1 / (6720 a b)`. -/
theorem rates_of_lt {a b x : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hx : 0 ≤ x)
    (h : x < 1 / (6720 * a * b)) : x ≤ 1 ∧ a * x ≤ 1 / 2 ∧ 3360 * (b * (2 * x)) ≤ 1 := by
  rw [lt_div_iff₀ (by positivity)] at h
  have h1 : 0 ≤ a * x := by positivity
  have h2 : 0 ≤ b * x := by positivity
  have h3 : a * x ≤ a * x * b := le_mul_of_one_le_right h1 hb
  have h4 : b * x ≤ b * x * a := le_mul_of_one_le_right h2 ha
  have h5 : x ≤ a * x := le_mul_of_one_le_left hx ha
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith

/-- **The bound on the bad fault paths is small** for enough rounds `r` of distillation and a level
`n` high enough: then `e = malBound` is nonnegative and `e ^ 2` and `e (2 + 2 e)` are at most
`δ`. -/
theorem malBound_le {a b x δ : ℝ} {N₀ N K r n : ℕ} (ha : 0 ≤ a) (hb : 0 < b) (hx : 0 ≤ x)
    (hbx : 3360 * (b * (2 * x)) ≤ 1) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (h1 : (1 + N₀ * (a * x) ^ 2 ^ n) ^ N ≤ 1 + δ / 9)
    (h2 : N₀ * (a * x) ^ 2 ^ n ≤ 1 / (840 * b))
    (h3 : (1 + (1 / 2 : ℝ) ^ 2 ^ r / 210) ^ K ≤ 1 + δ / 9) :
    0 ≤ malBound a b N₀ N K r n x ∧ malBound a b N₀ N K r n x ^ 2 ≤ δ ∧
      malBound a b N₀ N K r n x * (2 + 2 * malBound a b N₀ N K r n x) ≤ δ := by
  unfold malBound
  set c : ℝ := N₀ * (a * x) ^ 2 ^ n
  have hc0 : 0 ≤ c := by positivity
  have hbc : b * c ≤ 1 / 840 := by
    rw [le_div_iff₀ (by positivity)] at h2
    linarith
  have hω0 : 0 ≤ b * (2 * x + c) := by positivity
  have hω : 210 * (b * (2 * x + c)) ≤ 1 / 2 := by nlinarith
  have hmal0 := malCost_nonneg r hω0
  have hmal : malCost r (b * (2 * x + c)) ≤ (1 / 2) ^ 2 ^ r / 210 :=
    (malCost_le r hω0 (by linarith)).trans
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hω _) (by norm_num))
  have hQ : (1 + malCost r (b * (2 * x + c))) ^ K ≤ 1 + δ / 9 :=
    (pow_le_pow_left₀ (by linarith) (by linarith) _).trans h3
  have hP1 : 1 ≤ (1 + c) ^ N := one_le_pow₀ (by linarith)
  have hQ1 : 1 ≤ (1 + malCost r (b * (2 * x + c))) ^ K := one_le_pow₀ (by linarith)
  have hle : (1 + c) ^ N * (1 + malCost r (b * (2 * x + c))) ^ K - 1 ≤ 3 * (δ / 9) := by
    have := mul_le_mul h1 hQ (by linarith) (by linarith)
    nlinarith
  have h0 : 0 ≤ (1 + c) ^ N * (1 + malCost r (b * (2 * x + c))) ^ K - 1 := by nlinarith
  refine ⟨h0, ?_, ?_⟩ <;> nlinarith

/-- For `0 ≤ x < 1`, `(1 + x ^ (2 ^ r) / a) ^ K` is at most `1 + ε` for some `r`: the
doubly exponential decay of the rate beats any fixed number `K` of locations. -/
theorem exists_one_add_pow_two_pow_le {x a ε : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (K : ℕ)
    (hε : 0 < ε) : ∃ r : ℕ, (1 + x ^ 2 ^ r / a) ^ K ≤ 1 + ε := by
  have h1 : Filter.Tendsto (fun r : ℕ => x ^ 2 ^ r) Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hx0 hx1).comp
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℕ) < 2))
  have h2 : Filter.Tendsto (fun r : ℕ => (1 + x ^ 2 ^ r / a) ^ K) Filter.atTop
      (nhds ((1 + 0 / a) ^ K)) := ((h1.div_const a).const_add 1).pow K
  rw [zero_div, add_zero, one_pow] at h2
  exact (h2.eventually (ge_mem_nhds (by linarith))).exists

/-- **The number of rounds and the levels** below the threshold: for every accuracy `δ > 0` and
every number `K` of magic states there is a number `r` of rounds of distillation such that, for a
composite circuit of any size, the hypothesis of `QHam.exists_sum_not_goodW_le` holds and the bound
`e = malBound` satisfies `e ^ 2 ≤ δ` and `e (2 + 2 e) ≤ δ` at every level from some level on. -/
theorem exists_rounds_forall_level {a b x δ : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hx : 0 ≤ x)
    (hax : a * x ≤ 1 / 2) (hbx : 3360 * (b * (2 * x)) ≤ 1) (hδ : 0 < δ) (K : ℕ) :
    ∃ r : ℕ, ∀ N₀ N : ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀, (N₀ : ℝ) * (a * x) ^ 2 ^ n ≤ 1 ∧
      0 ≤ malBound a b N₀ N K r n x ∧ malBound a b N₀ N K r n x ^ 2 ≤ δ ∧
        malBound a b N₀ N K r n x * (2 + 2 * malBound a b N₀ N K r n x) ≤ δ := by
  have hε : 0 < min 1 δ / 9 := by positivity
  obtain ⟨r, hr⟩ := exists_one_add_pow_two_pow_le (x := 1 / 2) (a := 210) (by norm_num)
    (by norm_num) K hε
  refine ⟨r, fun N₀ N => ?_⟩
  have hlim : Filter.Tendsto (fun n : ℕ => (N₀ : ℝ) * (a * x) ^ 2 ^ n) Filter.atTop (nhds 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (mul_nonneg ha hx) (by linarith)).comp
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℕ) < 2))).const_mul (N₀ : ℝ)
  have hpow : Filter.Tendsto (fun n : ℕ => (1 + (N₀ : ℝ) * (a * x) ^ 2 ^ n) ^ N) Filter.atTop
      (nhds 1) := by
    simpa using (hlim.const_add 1).pow N
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.mp
    (((hpow.eventually (ge_mem_nhds (by linarith : 1 < 1 + min 1 δ / 9))).and
    (hlim.eventually (ge_mem_nhds (by positivity : (0 : ℝ) < 1 / (840 * b))))).and
    (hlim.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1))))
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨⟨h1, h2⟩, h3⟩ := hn₀ n hn
  obtain ⟨h4, h5, h6⟩ := malBound_le ha hb hx hbx (by positivity) (min_le_left 1 δ) h1 h2 hr
  exact ⟨h3, h4, h5.trans (min_le_right 1 δ), h6.trans (min_le_right 1 δ)⟩

end QHam
