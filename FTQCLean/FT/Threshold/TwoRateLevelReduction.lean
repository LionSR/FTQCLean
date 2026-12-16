/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.GenericThreshold
import FTQCLean.FT.Threshold.ThresholdSurface

/-!
# Level reduction with protected and raw locations

A magic state enters a concatenated computation through a non-fault-tolerant injection: an
unencoded state is encoded one level at a time by circuits that are not fault tolerant. Such a
location does not get more reliable with the level; its failure rate stays of order `p`. The
other locations are *protected*: their rate is reduced from `q` to `c q ^ (t + 1)` at every level.

This file treats the two classes of locations in the abstract-probability layer of
`FTQCLean.FT.Threshold.LevelReduction`. The locations of every circuit carry a Boolean `raw`,
and the noise is the adversarial local stochastic noise `AdvNoise` with rate at most `q` at
protected locations and at most `r` at raw ones, the rate profile `twoClassRate q r` of
`ProfileReduces` (kinds `Bool`, `true` meaning raw). No new noise structure is introduced.

* One level. A level reduction maps the rates `(q, r)` to `(c q ^ (t + 1), r + c' q)` when every
  malignant set of a protected location has at least `t + 1` protected members and at most `c` of
  them exist, and when a raw location has at most one malignant set made of raw locations only
  (the injection it simulates) and at most `c'` other malignant sets
  (`LevelReduction.profileReduces_twoClassRate`). Without raw locations this is `LevelReduces`
  (`profileReduces_twoClassRate_false_iff`).
* Many levels. After `l` levels the protected rate is the one of the one-rate tower,
  `p (c p ^ t) ^ G l = p_th (p / p_th) ^ ((t + 1) ^ l)`, and the raw rate is at most
  `r + c' ∑_{j < l} q_j ≤ r + c' p / (1 - c p ^ t)`: the accumulated injection error converges
  (`exists_advNoise_zero_of_twoClass`, `exists_advNoise_zero_of_twoClass_lt_thresholdRate`).
* Composition. If the logical circuit is within `δ` of its ideal outcome distribution under every
  noise that is confined to raw locations with raw rate at most `r₀`, the level `l` circuit is
  within `T_prot · p_th (p / p_th) ^ ((t + 1) ^ l) + δ`, `T_prot` the number of protected logical
  locations (`tvDist_le_of_twoClass_lt_thresholdRate`, `exists_level_tvDist_le_add_of_twoClass`).

## Sources

This is a library lemma for the magic-state route, not a statement of the sources. Gottesman,
*Surviving as a Quantum Computer in a Classical World* (2026 draft), Protocol 13.4 (Section
13.5.1, pp. 238–239) starts distillation from magic states encoded by non-fault-tolerant circuits,
and Section 15.3 (pp. 290–291) argues informally that a level `l` magic state encoded one level at
a time, with error correction after each level, has "a constant total logical error rate" since
"at each level, the additional logical error rate decreases, and the accumulated error through the
whole encoding converges"; the two-rate recursion below is the quantitative form of that remark on
top of Theorem 14.6 (level reduction, p. 267) and Theorem 10.4 (p. 173). Aliferis, Gottesman,
Preskill (quant-ph/0504218) prepare the encoded `|A_{π/4}⟩` ancilla fault-tolerantly by repeated
cat-state measurement (`threshold_v3.tex`, lines 1482–1494 and 1609) and do not use a
non-fault-tolerant injection.

## Main definitions

* `twoClassRate q r`: the rate profile, `q` at protected and `r` at raw locations.
* `AdvNoise.rawPart`: the part of a noise on raw locations, the other fault paths made empty.

## Main statements

* `profileReduces_twoClassRate_false_iff`: the one-rate `LevelReduces` is the case without raw
  locations.
* `LevelReduction.profileReduces_twoClassRate`: one level, `(q, r) ↦ (c q ^ (t + 1), r + c' q)`.
* `exists_advNoise_zero_of_twoClass`, `exists_advNoise_zero_of_twoClass_lt_thresholdRate`: many
  levels.
* `AdvNoise.totalVariationDistance_out_ideal_le_of_rawPart`: protected faults cost their rates.
* `tvDist_le_of_twoClass`, `tvDist_le_of_twoClass_lt_thresholdRate`,
  `exists_level_tvDist_le_add_of_twoClass`: composition with the logical circuit.
-/

open Finset

/-- The rate profile with rate `q` at protected locations (`false`) and `r` at raw locations
(`true`). -/
def twoClassRate (q r : ℝ) : Bool → ℝ := fun b => bif b then r else q

@[simp]
theorem twoClassRate_false (q r : ℝ) : twoClassRate q r false = q := rfl

@[simp]
theorem twoClassRate_true (q r : ℝ) : twoClassRate q r true = r := rfl

theorem twoClassRate_nonneg {q r : ℝ} (hq : 0 ≤ q) (hr : 0 ≤ r) (b : Bool) :
    0 ≤ twoClassRate q r b := by
  cases b <;> assumption

theorem twoClassRate_le_one {q r : ℝ} (hq : q ≤ 1) (hr : r ≤ 1) (b : Bool) :
    twoClassRate q r b ≤ 1 := by
  cases b <;> assumption

variable {Out : Type*} [Fintype Out] {I : Type*} [Fintype I]

/-! ### One level -/

section OneLevel

variable {Loc₁ Loc₀ : Type*} [DecidableEq Loc₁] [DecidableEq Loc₀]
  {N₁ : NoisyCircuit Loc₁ Out} {N₀ : NoisyCircuit Loc₀ Out}

/-- **The one-rate level reduction is the case without raw locations**: with every location
protected, the two-rate reduction `(q, r) ↦ (q', r')` is `LevelReduces I N₁ N₀ q q'`, whatever
`r` and `r'`. -/
theorem profileReduces_twoClassRate_false_iff {q r q' r' : ℝ} :
    ProfileReduces I N₁ N₀ (fun _ => false) (fun _ => false) (twoClassRate q r)
      (twoClassRate q' r') ↔ LevelReduces I N₁ N₀ q q' :=
  Iff.rfl

/-- A product of numbers in `[0, 1]` is at most each of its factors. -/
private theorem prod_le_of_mem {α : Type*} {S : Finset α} {f : α → ℝ}
    (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1) {a : α} (ha : a ∈ S) : ∏ x ∈ S, f x ≤ f a := by
  classical
  rw [← mul_prod_erase S f ha]
  exact mul_le_of_le_one_right (h0 a) (prod_le_one₀ (fun x _ => h0 x) fun x _ => h1 x)

/-- **One level with protected and raw locations** (Gottesman, Theorem 14.6, with the rates of
the two classes; see the module docstring for the role of the raw class). Let `R` be a level
reduction of `N₀` by `N₁`, with raw locations `raw₁`, `raw₀`.

* Every malignant set of a protected location of `N₀` has at least `t + 1` protected members,
  and there are at most `c` of them.
* A raw location of `N₀` has no empty malignant set, at most one malignant set made of raw
  locations only, and at most `c'` malignant sets with a protected member.

Then noise with rates `q ≤ 1` at protected and `r ≤ 1` at raw locations of `N₁` is simulated by
noise with rates `c q ^ (t + 1)` and `r + c' q` on `N₀`. -/
theorem LevelReduction.profileReduces_twoClassRate [Finite Loc₁] (R : LevelReduction N₁ N₀)
    (raw₁ : Loc₁ → Bool) (raw₀ : Loc₀ → Bool) {t c c' : ℕ}
    (hprot : ∀ L, raw₀ L = false → ∀ S ∈ R.malignant L, t + 1 ≤ #(S.filter (raw₁ · = false)))
    (hcard : ∀ L, raw₀ L = false → #(R.malignant L) ≤ c)
    (hempty : ∀ L, raw₀ L = true → ∅ ∉ R.malignant L)
    (hraw : ∀ L, raw₀ L = true → #((R.malignant L).filter fun S => ∀ l ∈ S, raw₁ l = true) ≤ 1)
    (hmix : ∀ L, raw₀ L = true →
      #((R.malignant L).filter fun S => ¬ ∀ l ∈ S, raw₁ l = true) ≤ c')
    {q r : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ProfileReduces I N₁ N₀ raw₁ raw₀ (twoClassRate q r)
      (twoClassRate (c * q ^ (t + 1)) (r + c' * q)) := by
  refine R.profileReduces fun L => ?_
  set p : Loc₁ → ℝ := fun l => twoClassRate q r (raw₁ l) with hp
  have h0 : ∀ l, 0 ≤ p l := fun l => twoClassRate_nonneg hq0 hr0 _
  have h1 : ∀ l, p l ≤ 1 := fun l => twoClassRate_le_one hq1 hr1 _
  unfold LevelReduction.rate
  cases hL : raw₀ L
  · -- a protected location: `t + 1` protected faults in each malignant set
    have hS : ∀ S ∈ R.malignant L, ∏ l ∈ S, p l ≤ q ^ (t + 1) := fun S hS => by
      rw [← prod_filter_mul_prod_filter_not S (raw₁ · = false)]
      have hA : ∏ l ∈ S.filter (raw₁ · = false), p l = q ^ #(S.filter (raw₁ · = false)) := by
        rw [← prod_const]
        exact prod_congr rfl fun l hl => by simp [hp, (mem_filter.mp hl).2]
      calc (∏ l ∈ S.filter (raw₁ · = false), p l) * ∏ l ∈ S.filter (¬ raw₁ · = false), p l
          ≤ (∏ l ∈ S.filter (raw₁ · = false), p l) * 1 :=
            mul_le_mul_of_nonneg_left (prod_le_one₀ (fun l _ => h0 l) fun l _ => h1 l)
              (prod_nonneg fun l _ => h0 l)
        _ ≤ q ^ (t + 1) := by
            rw [mul_one, hA]
            exact pow_le_pow_of_le_one hq0 hq1 (hprot L hL S hS)
    calc ∑ S ∈ R.malignant L, ∏ l ∈ S, p l ≤ ∑ _S ∈ R.malignant L, q ^ (t + 1) := sum_le_sum hS
      _ = #(R.malignant L) * q ^ (t + 1) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ c * q ^ (t + 1) := by
          gcongr
          exact_mod_cast hcard L hL
  · -- a raw location: one raw-only malignant set, the others contain a protected location
    rw [← sum_filter_add_sum_filter_not (R.malignant L) fun S => ∀ l ∈ S, raw₁ l = true]
    have hA : ∀ S ∈ (R.malignant L).filter fun S => ∀ l ∈ S, raw₁ l = true,
        ∏ l ∈ S, p l ≤ r := fun S hS => by
      obtain ⟨hSm, hSr⟩ := mem_filter.mp hS
      obtain ⟨a, ha⟩ := ne_empty_iff_nonempty.mp fun h => hempty L hL (h ▸ hSm)
      exact (prod_le_of_mem h0 h1 ha).trans_eq (by simp [hp, hSr a ha])
    have hB : ∀ S ∈ (R.malignant L).filter fun S => ¬ ∀ l ∈ S, raw₁ l = true,
        ∏ l ∈ S, p l ≤ q := fun S hS => by
      obtain ⟨a, ha, har⟩ := not_forall₂.mp (mem_filter.mp hS).2
      exact (prod_le_of_mem h0 h1 ha).trans_eq (by simp [hp, har])
    have hA' := sum_le_sum hA
    have hB' := sum_le_sum hB
    rw [sum_const, nsmul_eq_mul] at hA' hB'
    have hrc : ((#((R.malignant L).filter fun S => ∀ l ∈ S, raw₁ l = true) : ℕ) : ℝ) * r ≤ r :=
      mul_le_of_le_one_left hr0 (by exact_mod_cast hraw L hL)
    have hqc : ((#((R.malignant L).filter fun S => ¬ ∀ l ∈ S, raw₁ l = true) : ℕ) : ℝ) * q ≤
        c' * q := by
      gcongr
      exact_mod_cast hmix L hL
    simp only [twoClassRate_true]
    linarith

end OneLevel

/-! ### Many levels -/

section Tower

variable {Loc : ℕ → Type*} [∀ k, DecidableEq (Loc k)] (N : ∀ k, NoisyCircuit (Loc k) Out)
  (raw : ∀ k, Loc k → Bool)

theorem iterate_mul_pow_nonneg {c : ℝ} (hc : 0 ≤ c) (t : ℕ) {p : ℝ} (hp : 0 ≤ p) (j : ℕ) :
    0 ≤ (fun q : ℝ => c * q ^ (t + 1))^[j] p := by
  rw [iterate_mul_pow]
  exact mul_nonneg hp (pow_nonneg (mul_nonneg hc (pow_nonneg hp t)) _)

/-- **Iterated level reduction with protected and raw locations.** Let every level of a tower
map the rates `(q, s)`, `q ≤ p`, `s ≤ ρ`, of its protected and raw locations to
`(c q ^ (t + 1), s + c' q)` one level down, and let `c p ^ t ≤ 1`. Write `q_j` for the `j`-th
iterate of `q ↦ c q ^ (t + 1)` at `p`. If `r + c' ∑_{j < l} q_j ≤ ρ`, noise with rates `p` and
`r` on the level `l` is simulated by noise on the level `0` with rates `q_l` at protected and
`r + c' ∑_{j < l} q_j` at raw locations (Gottesman, eqs. (14.55)–(14.57) for the protected class;
Section 15.3, p. 291, for the raw class, see the module docstring). -/
theorem exists_advNoise_zero_of_twoClass {c c' ρ : ℝ} {t : ℕ} (hc : 0 ≤ c) (hc' : 0 ≤ c') :
    ∀ (l : ℕ) {p r : ℝ}, 0 ≤ p → c * p ^ t ≤ 1 → 0 ≤ r →
      r + c' * ∑ j ∈ range l, (fun q : ℝ => c * q ^ (t + 1))^[j] p ≤ ρ →
      (∀ k q s, 0 ≤ q → q ≤ p → 0 ≤ s → s ≤ ρ →
        ProfileReduces I (N (k + 1)) (N k) (raw (k + 1)) (raw k) (twoClassRate q s)
          (twoClassRate (c * q ^ (t + 1)) (s + c' * q))) →
      ∀ ν : AdvNoise (N l) I, (∀ L, ν.rate L ≤ twoClassRate p r (raw l L)) →
        ∃ ν₀ : AdvNoise (N 0) I, ν₀.out = ν.out ∧ ∀ L, ν₀.rate L ≤
          twoClassRate ((fun q : ℝ => c * q ^ (t + 1))^[l] p)
            (r + c' * ∑ j ∈ range l, (fun q : ℝ => c * q ^ (t + 1))^[j] p) (raw 0 L) := by
  intro l
  induction l with
  | zero => exact fun _ _ _ _ _ ν hν => ⟨ν, rfl, by simpa using hν⟩
  | succ l ih =>
    intro p r hp hθ hr hρ hred ν hν
    set f : ℝ → ℝ := fun q => c * q ^ (t + 1) with hf
    have hsum : ∑ j ∈ range (l + 1), f^[j] p = ∑ j ∈ range l, f^[j] (f p) + p := by
      rw [sum_range_succ']
      simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    have hsum0 : 0 ≤ ∑ j ∈ range (l + 1), f^[j] p :=
      sum_nonneg fun j _ => iterate_mul_pow_nonneg hc t hp j
    have hrρ : r ≤ ρ := le_trans (le_add_of_nonneg_right (mul_nonneg hc' hsum0)) hρ
    obtain ⟨ν', hout', hrate'⟩ := hred l p r hp le_rfl hr hrρ ν hν
    have hθ0 : 0 ≤ c * p ^ t := mul_nonneg hc (pow_nonneg hp t)
    have hp' : 0 ≤ f p := mul_nonneg hc (pow_nonneg hp _)
    have hp'p : f p ≤ p :=
      calc f p = p * (c * p ^ t) := by rw [hf]; ring
        _ ≤ p := mul_le_of_le_one_right hp hθ
    have hθ' : c * (f p) ^ t ≤ 1 :=
      calc c * (f p) ^ t = (c * p ^ t) ^ (t + 1) := by rw [hf]; ring
        _ ≤ 1 := pow_le_one₀ hθ0 hθ
    have hr' : 0 ≤ r + c' * p := add_nonneg hr (mul_nonneg hc' hp)
    have hρ' : r + c' * p + c' * ∑ j ∈ range l, f^[j] (f p) ≤ ρ := by
      rw [hsum] at hρ
      linarith
    obtain ⟨ν₀, hout₀, hrate₀⟩ := ih hp' hθ' hr' hρ'
      (fun k q s hq hq' => hred k q s hq (hq'.trans hp'p)) ν' hrate'
    refine ⟨ν₀, hout₀.trans hout', fun L => (hrate₀ L).trans_eq ?_⟩
    rw [hsum, ← Function.iterate_succ_apply f l p]
    congr 1
    ring

/-- **Iterated level reduction below the threshold.** Under the hypotheses of
`exists_advNoise_zero_of_twoClass`, with `0 < c`, `t ≠ 0` and `p < p_th = c ^ (-1 / t)`, the level
`0` rates are at most `p_th (p / p_th) ^ ((t + 1) ^ l)` at protected locations (Gottesman,
eq. (14.57)) and at most `r + c' p / (1 - c p ^ t)` at raw locations, for every number of
levels `l`. -/
theorem exists_advNoise_zero_of_twoClass_lt_thresholdRate {c c' ρ : ℝ} {t : ℕ} (hc : 0 < c)
    (hc' : 0 ≤ c') (ht : t ≠ 0) {p r : ℝ} (hp0 : 0 ≤ p) (hp : p < thresholdRate c t)
    (hr : 0 ≤ r) (hρ : r + c' * (p / (1 - c * p ^ t)) ≤ ρ)
    (hred : ∀ k q s, 0 ≤ q → q ≤ p → 0 ≤ s → s ≤ ρ →
      ProfileReduces I (N (k + 1)) (N k) (raw (k + 1)) (raw k) (twoClassRate q s)
        (twoClassRate (c * q ^ (t + 1)) (s + c' * q)))
    (l : ℕ) (ν : AdvNoise (N l) I) (hν : ∀ L, ν.rate L ≤ twoClassRate p r (raw l L)) :
    ∃ ν₀ : AdvNoise (N 0) I, ν₀.out = ν.out ∧ ∀ L, ν₀.rate L ≤
      twoClassRate (thresholdRate c t * (p / thresholdRate c t) ^ ((t + 1) ^ l))
        (r + c' * (p / (1 - c * p ^ t))) (raw 0 L) := by
  set θ := c * p ^ t with hθdef
  have hθ1 : θ < 1 := (lt_thresholdRate_iff hc ht hp0).mp hp
  have hθ0 : 0 ≤ θ := mul_nonneg hc.le (pow_nonneg hp0 t)
  have hgeom : ∑ j ∈ range l, (fun q : ℝ => c * q ^ (t + 1))^[j] p ≤ p / (1 - θ) := by
    calc ∑ j ∈ range l, (fun q : ℝ => c * q ^ (t + 1))^[j] p ≤ ∑ j ∈ range l, p * θ ^ j := by
          refine sum_le_sum fun j _ => ?_
          rw [iterate_mul_pow]
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one hθ0 hθ1.le (le_sum_range_pow t j)) hp0
      _ = p * ∑ j ∈ Ico 0 l, θ ^ j := by rw [← mul_sum, range_eq_Ico]
      _ ≤ p * (θ ^ 0 / (1 - θ)) :=
          mul_le_mul_of_nonneg_left (geom_sum_Ico_le_of_lt_one hθ0 hθ1) hp0
      _ = p / (1 - θ) := by rw [pow_zero, mul_one_div]
  have hρ' : r + c' * ∑ j ∈ range l, (fun q : ℝ => c * q ^ (t + 1))^[j] p ≤ ρ :=
    le_trans (by gcongr) hρ
  obtain ⟨ν₀, hout, hrate⟩ :=
    exists_advNoise_zero_of_twoClass N raw hc.le hc' l hp0 hθ1.le hr hρ' hred ν hν
  refine ⟨ν₀, hout, fun L => (hrate L).trans ?_⟩
  rw [iterate_mul_pow, mul_pow_sum_eq_thresholdRate hc ht]
  cases raw 0 L
  · exact le_rfl
  · exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hgeom hc')

end Tower

/-! ### Composition with the logical circuit -/

namespace AdvNoise

variable {Loc : Type*} [DecidableEq Loc] {N : NoisyCircuit Loc Out}

/-- The fault path and realization kept by `rawPart` for a value of the hidden variable: the
original ones when the fault path consists of raw locations, otherwise the empty fault path and
the fault-free realization `e`. -/
def rawSel (ν : AdvNoise N I) (raw : Loc → Bool) (e : N.Real ∅) (i : I) :
    Σ Φ : Finset Loc, N.Real Φ :=
  if ∀ L ∈ ν.path i, raw L = true then ⟨ν.path i, ν.real i⟩ else ⟨∅, e⟩

theorem subset_path_of_subset_rawSel (ν : AdvNoise N I) (raw : Loc → Bool) (e : N.Real ∅)
    {S : Finset Loc} {i : I} (h : S ⊆ (ν.rawSel raw e i).1) : S ⊆ ν.path i := by
  unfold rawSel at h
  split_ifs at h
  · exact h
  · rw [subset_empty.mp h]
    exact empty_subset _

theorem raw_of_mem_rawSel (ν : AdvNoise N I) (raw : Loc → Bool) (e : N.Real ∅) {i : I}
    {L : Loc} (h : L ∈ (ν.rawSel raw e i).1) : raw L = true := by
  unfold rawSel at h
  split_ifs at h with hi
  · exact hi L h
  · exact absurd h (notMem_empty L)

/-- **The part of a noise on raw locations**: same hidden variable and probabilities; a value of
the hidden variable whose fault path contains a protected location is given the empty fault path
and the fault-free realization `e`. Its rates are those of `ν` at raw and `0` at protected
locations. -/
def rawPart (ν : AdvNoise N I) (raw : Loc → Bool) (e : N.Real ∅) : AdvNoise N I where
  w := ν.w
  w_nonneg := ν.w_nonneg
  w_sum := ν.w_sum
  path i := (ν.rawSel raw e i).1
  real i := (ν.rawSel raw e i).2
  rate L := if raw L = true then ν.rate L else 0
  sum_superset_le S := by
    by_cases hS : ∀ l ∈ S, raw l = true
    · calc ∑ i with S ⊆ (ν.rawSel raw e i).1, ν.w i ≤ ∑ i with S ⊆ ν.path i, ν.w i := by
            rw [sum_filter, sum_filter]
            refine sum_le_sum fun i _ => ?_
            split_ifs with h1 h2 h2
            · exact le_rfl
            · exact absurd (ν.subset_path_of_subset_rawSel raw e h1) h2
            · exact ν.w_nonneg i
            · exact le_rfl
        _ ≤ ∏ l ∈ S, ν.rate l := ν.sum_superset_le S
        _ = ∏ l ∈ S, if raw l = true then ν.rate l else 0 :=
            prod_congr rfl fun l hl => by simp [hS l hl]
    · obtain ⟨a, ha, har⟩ := not_forall₂.mp hS
      rw [prod_eq_zero ha (by simp [har])]
      refine (sum_eq_zero fun i hi => ?_).le
      exact absurd (ν.raw_of_mem_rawSel raw e ((mem_filter.mp hi).2 ha)) har

theorem rawPart_path_raw (ν : AdvNoise N I) (raw : Loc → Bool) (e : N.Real ∅) (i : I) :
    ∀ L ∈ (ν.rawPart raw e).path i, raw L = true :=
  fun _ hL => ν.raw_of_mem_rawSel raw e hL

/-- Two mixtures with the same weights whose components agree outside a set of bad indices are
within the weight of the bad indices in total variation distance. -/
private theorem totalVariationDistance_mixture_mixture_le {α ι : Type*} [Fintype α] [Fintype ι]
    {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) {d d' : ι → α → ℝ} (hd : ∀ i, IsProbDist (d i))
    (hd' : ∀ i, IsProbDist (d' i)) (bad : ι → Prop) [DecidablePred bad]
    (hgood : ∀ i, ¬ bad i → d i = d' i) :
    totalVariationDistance (fun x => ∑ i, w i * d i x) (fun x => ∑ i, w i * d' i x) ≤
      ∑ i with bad i, w i := by
  have hdiff : ∀ x, ∑ i, w i * d i x - ∑ i, w i * d' i x =
      ∑ i with bad i, w i * (d i x - d' i x) := by
    intro x
    rw [← sum_sub_distrib, sum_filter]
    refine sum_congr rfl fun i _ => ?_
    by_cases h : bad i
    · simp [h, mul_sub]
    · simp [h, hgood i h]
  rw [totalVariationDistance_eq_half_mul]
  calc (1 / 2) * ∑ x, |∑ i, w i * d i x - ∑ i, w i * d' i x|
      ≤ (1 / 2) * ∑ x, ∑ i with bad i, w i * |d i x - d' i x| := by
        gcongr with x
        rw [hdiff x]
        refine (abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
        refine sum_congr rfl fun i _ => ?_
        rw [abs_mul, abs_of_nonneg (hw i)]
    _ = (1 / 2) * ∑ i with bad i, w i * ∑ x, |d i x - d' i x| := by
        rw [sum_comm]
        simp_rw [mul_sum]
    _ ≤ (1 / 2) * ∑ i with bad i, w i * 2 := by
        gcongr with i
        · exact hw i
        · exact sum_abs_sub_le_two (hd i) (hd' i)
    _ = ∑ i with bad i, w i := by
        rw [← sum_mul]
        ring

/-- **Protected faults cost their rates.** If the circuit is within `δ` of its ideal outcome
distribution under every noise confined to raw locations with raw rates at most `r₀`, then under a
noise `ν` with raw rates at most `r₀` it is within the sum of the rates of the protected locations
plus `δ`: the two differ only when a protected location is faulty (the union bound of Gottesman,
eq. (14.59), applied to the protected class). -/
theorem totalVariationDistance_out_ideal_le_of_rawPart [Fintype Loc] (ν : AdvNoise N I)
    (raw : Loc → Bool) (e : N.Real ∅) {r₀ δ : ℝ}
    (hlog : ∀ ν₀ : AdvNoise N I, (∀ i, ∀ L ∈ ν₀.path i, raw L = true) →
      (∀ L, raw L = true → ν₀.rate L ≤ r₀) → totalVariationDistance ν₀.out N.ideal ≤ δ)
    (hν : ∀ L, raw L = true → ν.rate L ≤ r₀) :
    totalVariationDistance ν.out N.ideal ≤
      ∑ L with raw L = false, ν.rate L + δ := by
  have h2 : totalVariationDistance (ν.rawPart raw e).out N.ideal ≤ δ :=
    hlog _ (ν.rawPart_path_raw raw e) fun L hL => by
      change (if raw L = true then ν.rate L else 0) ≤ r₀
      simpa [hL] using hν L hL
  have h1 : totalVariationDistance ν.out (ν.rawPart raw e).out ≤
      ∑ i with ¬ ∀ L ∈ ν.path i, raw L = true, ν.w i :=
    totalVariationDistance_mixture_mixture_le ν.w_nonneg (fun i => N.isProbDist_out (ν.real i))
      (fun i => N.isProbDist_out ((ν.rawPart raw e).real i)) _ fun i hi => by
        change N.out (ν.real i) = N.out (ν.rawSel raw e i).2
        rw [rawSel, ite_eq_left (not_not.mp hi)]
  have h3 : ∑ i with ¬ ∀ L ∈ ν.path i, raw L = true, ν.w i ≤ ∑ L with raw L = false, ν.rate L := by
    rw [← ν.sum_pathWeight fun Φ => ¬ ∀ L ∈ Φ, raw L = true]
    have h := ν.isLocalStochastic_pathWeight.sum_le_sum_of_exists_subset
      (fun Φ => ¬ ∀ L ∈ Φ, raw L = true) ((univ.filter (raw · = false)).image fun L => {L})
      fun Φ hΦ => by
        obtain ⟨a, ha, har⟩ := not_forall₂.mp hΦ
        exact ⟨{a}, mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ a, by simpa using har⟩),
          singleton_subset_iff.mpr ha⟩
    rw [sum_image fun _ _ _ _ h => singleton_injective h] at h
    simpa using h
  calc totalVariationDistance ν.out N.ideal
      ≤ totalVariationDistance ν.out (ν.rawPart raw e).out +
          totalVariationDistance (ν.rawPart raw e).out N.ideal :=
        totalVariationDistance_triangle _ _ _
    _ ≤ ∑ L with raw L = false, ν.rate L + δ := add_le_add (h1.trans h3) h2

end AdvNoise

section Composition

variable {Loc : ℕ → Type*} [∀ k, DecidableEq (Loc k)] (N : ∀ k, NoisyCircuit (Loc k) Out)
  (raw : ∀ k, Loc k → Bool)

/-- **Composition with the logical circuit.** Let every level of a tower map the rates `(q, s)`,
`q ≤ p`, `s ≤ ρ`, of its protected and raw locations to `(c q ^ (t + 1), s + c' q)`, with
`c p ^ t ≤ 1`, and let `r₀ = r + c' ∑_{j < l} q_j ≤ ρ`, `q_j` the `j`-th iterate of
`q ↦ c q ^ (t + 1)` at `p`. If the logical circuit `N 0` is within `δ` of its ideal outcome
distribution under every noise confined to its raw locations with rates at most `r₀`, then the
level `l` circuit under noise of rates `p` and `r` is within `T_prot q_l + δ` of it, `T_prot` the
number of protected logical locations. -/
theorem tvDist_le_of_twoClass [Fintype (Loc 0)] {c c' ρ : ℝ} {t : ℕ} (hc : 0 ≤ c)
    (hc' : 0 ≤ c') {p r : ℝ} (hp0 : 0 ≤ p) (hθ : c * p ^ t ≤ 1) (hr : 0 ≤ r) (l : ℕ)
    (hρ : r + c' * ∑ j ∈ range l, (fun q : ℝ => c * q ^ (t + 1))^[j] p ≤ ρ)
    (hred : ∀ k q s, 0 ≤ q → q ≤ p → 0 ≤ s → s ≤ ρ →
      ProfileReduces I (N (k + 1)) (N k) (raw (k + 1)) (raw k) (twoClassRate q s)
        (twoClassRate (c * q ^ (t + 1)) (s + c' * q)))
    (e : (N 0).Real ∅) {δ : ℝ}
    (hlog : ∀ ν₀ : AdvNoise (N 0) I, (∀ i, ∀ L ∈ ν₀.path i, raw 0 L = true) →
      (∀ L, raw 0 L = true →
        ν₀.rate L ≤ r + c' * ∑ j ∈ range l, (fun q : ℝ => c * q ^ (t + 1))^[j] p) →
      totalVariationDistance ν₀.out (N 0).ideal ≤ δ)
    (ν : AdvNoise (N l) I) (hν : ∀ L, ν.rate L ≤ twoClassRate p r (raw l L)) :
    totalVariationDistance ν.out (N 0).ideal ≤
      #(univ.filter (raw 0 · = false)) * (p * (c * p ^ t) ^ ∑ j ∈ range l, (t + 1) ^ j) + δ := by
  obtain ⟨ν₀, hout, hrate⟩ :=
    exists_advNoise_zero_of_twoClass N raw hc hc' l hp0 hθ hr hρ hred ν hν
  rw [← hout]
  refine (ν₀.totalVariationDistance_out_ideal_le_of_rawPart (raw 0) e hlog fun L hL => by
    simpa [hL] using hrate L).trans (add_le_add ?_ le_rfl)
  rw [← iterate_mul_pow]
  calc ∑ L with raw 0 L = false, ν₀.rate L
      ≤ ∑ L with raw 0 L = false, (fun q : ℝ => c * q ^ (t + 1))^[l] p :=
        sum_le_sum fun L hL => by simpa [(mem_filter.mp hL).2] using hrate L
    _ = _ := by rw [sum_const, nsmul_eq_mul]

/-- **Composition below the threshold.** Under the hypotheses of `tvDist_le_of_twoClass`, with
`0 < c`, `t ≠ 0`, `p < p_th = c ^ (-1 / t)` and the raw rate bound `r₀ = r + c' p / (1 - c p ^ t)`
for every number of levels, the level `l` circuit is within
`T_prot p_th (p / p_th) ^ ((t + 1) ^ l) + δ` of the ideal outcome distribution of the logical
circuit (Gottesman, eq. (14.57) for the protected class). -/
theorem tvDist_le_of_twoClass_lt_thresholdRate [Fintype (Loc 0)] {c c' ρ : ℝ} {t : ℕ}
    (hc : 0 < c) (hc' : 0 ≤ c') (ht : t ≠ 0) {p r : ℝ} (hp0 : 0 ≤ p)
    (hp : p < thresholdRate c t) (hr : 0 ≤ r) (hρ : r + c' * (p / (1 - c * p ^ t)) ≤ ρ)
    (hred : ∀ k q s, 0 ≤ q → q ≤ p → 0 ≤ s → s ≤ ρ →
      ProfileReduces I (N (k + 1)) (N k) (raw (k + 1)) (raw k) (twoClassRate q s)
        (twoClassRate (c * q ^ (t + 1)) (s + c' * q)))
    (e : (N 0).Real ∅) {δ : ℝ}
    (hlog : ∀ ν₀ : AdvNoise (N 0) I, (∀ i, ∀ L ∈ ν₀.path i, raw 0 L = true) →
      (∀ L, raw 0 L = true → ν₀.rate L ≤ r + c' * (p / (1 - c * p ^ t))) →
      totalVariationDistance ν₀.out (N 0).ideal ≤ δ)
    (l : ℕ) (ν : AdvNoise (N l) I) (hν : ∀ L, ν.rate L ≤ twoClassRate p r (raw l L)) :
    totalVariationDistance ν.out (N 0).ideal ≤ #(univ.filter (raw 0 · = false)) *
      (thresholdRate c t * (p / thresholdRate c t) ^ ((t + 1) ^ l)) + δ := by
  obtain ⟨ν₀, hout, hrate⟩ :=
    exists_advNoise_zero_of_twoClass_lt_thresholdRate N raw hc hc' ht hp0 hp hr hρ hred l ν hν
  rw [← hout]
  refine (ν₀.totalVariationDistance_out_ideal_le_of_rawPart (raw 0) e hlog fun L hL => by
    simpa [hL] using hrate L).trans (add_le_add ?_ le_rfl)
  calc ∑ L with raw 0 L = false, ν₀.rate L
      ≤ ∑ L with raw 0 L = false, thresholdRate c t * (p / thresholdRate c t) ^ ((t + 1) ^ l) :=
        sum_le_sum fun L hL => by simpa [(mem_filter.mp hL).2] using hrate L
    _ = _ := by rw [sum_const, nsmul_eq_mul]

/-- **The tower reaches the accuracy of the logical circuit.** Under the hypotheses of
`tvDist_le_of_twoClass_lt_thresholdRate`, for every `ε > 0` all high enough levels are within
`ε + δ` of the ideal outcome distribution of the logical circuit under every noise with rates `p`
at protected and `r` at raw locations: the protected faults disappear in the limit and the raw
ones leave the accuracy `δ` of the logical circuit at raw rate `r + c' p / (1 - c p ^ t)`
(the form of `ToleratesRate`, Gottesman, Definition 14.10, with the floor `δ`). -/
theorem exists_level_tvDist_le_add_of_twoClass [Finite (Loc 0)] {c c' ρ : ℝ} {t : ℕ}
    (hc : 0 < c) (hc' : 0 ≤ c') (ht : t ≠ 0) {p r : ℝ} (hp0 : 0 ≤ p)
    (hp : p < thresholdRate c t) (hr : 0 ≤ r) (hρ : r + c' * (p / (1 - c * p ^ t)) ≤ ρ)
    (hred : ∀ k q s, 0 ≤ q → q ≤ p → 0 ≤ s → s ≤ ρ →
      ProfileReduces I (N (k + 1)) (N k) (raw (k + 1)) (raw k) (twoClassRate q s)
        (twoClassRate (c * q ^ (t + 1)) (s + c' * q)))
    (e : (N 0).Real ∅) {δ : ℝ}
    (hlog : ∀ ν₀ : AdvNoise (N 0) I, (∀ i, ∀ L ∈ ν₀.path i, raw 0 L = true) →
      (∀ L, raw 0 L = true → ν₀.rate L ≤ r + c' * (p / (1 - c * p ^ t))) →
      totalVariationDistance ν₀.out (N 0).ideal ≤ δ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ l₀ : ℕ, ∀ l, l₀ ≤ l → ∀ ν : AdvNoise (N l) I,
      (∀ L, ν.rate L ≤ twoClassRate p r (raw l L)) →
      totalVariationDistance ν.out (N 0).ideal ≤ ε + δ := by
  cases nonempty_fintype (Loc 0)
  have hθ1 : c * p ^ t < 1 := (lt_thresholdRate_iff hc ht hp0).mp hp
  have hθ0 : 0 ≤ c * p ^ t := mul_nonneg hc.le (pow_nonneg hp0 t)
  have hlim : Filter.Tendsto (fun l : ℕ => (#(univ.filter (raw 0 · = false)) : ℝ) *
      (thresholdRate c t * (p / thresholdRate c t) ^ ((t + 1) ^ l))) Filter.atTop (nhds 0) := by
    simp_rw [← mul_pow_sum_eq_thresholdRate hc ht]
    simpa using ((tendsto_pow_sum_range_pow hθ0 hθ1 t).const_mul p).const_mul
      (#(univ.filter (raw 0 · = false)) : ℝ)
  obtain ⟨l₀, hl₀⟩ := Filter.eventually_atTop.mp (hlim.eventually (gt_mem_nhds hε))
  exact ⟨l₀, fun l hl ν hν =>
    (tvDist_le_of_twoClass_lt_thresholdRate N raw hc hc' ht hp0 hp hr hρ hred e hlog l ν
      hν).trans (add_le_add (hl₀ l hl).le le_rfl)⟩

end Composition
