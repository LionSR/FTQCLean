/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.ThresholdValue
import FTQCLean.FT.Location.Kind

/-!
# Threshold surfaces

When different kinds of location have different error rates, the threshold is no longer a number
but a surface in the space of rate vectors (Gottesman, Sections 10.3 and 14.7.6). This file
formalizes both views of it.

1. **Tolerated rate profiles (Section 10.3).** A tower tolerates the rate profile `r : K → ℝ`
   (rates indexed by a type `K` of kinds of location, for instance `LocKind`) if every accuracy is
   reached at all high levels under every adversarial local stochastic noise whose rate at a
   location of kind `k` is at most `r k` (`ToleratesProfile`). The region of tolerated profiles
   (`thresholdRegion`) is downward closed, its diagonal is the set of tolerated scalar rates
   (`toleratesProfile_const_iff`), and for a tower of exRec level reductions it contains the box
   `[0, p_th)^K` around the noiseless point (`box_subset_thresholdRegion`).
2. **The flow of coupled recurrences (Section 14.7.6).** For a map `F` of rate vectors, monotone
   on the nonnegative orthant, the inside of the threshold surface is the basin of the fixed point
   `0` (`InsideThresholdSurface`). It is downward closed (`InsideThresholdSurface.of_le`), and
   once every rate increases from one level to the next, they keep increasing and the point lies
   outside the surface (`le_iterate_succ_of_le`, `not_insideThresholdSurface_of_le`: the escape
   criterion). A tower whose levels reduce the profile `r` to `F r` tolerates every profile inside
   the surface (`toleratesProfile_of_insideThresholdSurface`); level reductions provide this
   hypothesis (`LevelReduction.profileReduces`).
3. **The 7-qubit code, eq. (14.64).** The coupled recurrence for the rates `p_G` (one-qubit
   locations) and `p_CNOT` with the book's coefficients, derived from the location counts of the
   exRecs of Section 14.5.3 for any exRec with the book's layout under two-rate local stochastic
   noise (`Steane7Surface.cnot_exRec_bad_le`, `Steane7Surface.gate_exRec_bad_le`); its monotone
   flow (`Steane7Surface.step`); the box `[0, 3.6 × 10⁻⁶]²` inside the surface
   (`Steane7Surface.insideThresholdSurface_of_le`); and the pseudothreshold example of eqs.
   (14.65)–(14.68): starting at `(0, 2.88 × 10⁻⁵)` the `CNOT` rate decreases at level 1 while
   `p_G` becomes `6.76 × 10⁻⁶`, both rates increase at level 2, so the point lies outside the
   surface (`Steane7Surface.not_inside_pseudothreshold`).

## Main definitions

* `ToleratesProfile`, `thresholdRegion`, `ProfileReduces`, `InsideThresholdSurface`.
* `Steane7Surface.gPoly`, `Steane7Surface.cPoly`, `Steane7Surface.raw`, `Steane7Surface.step`.

## Errata

* Eqs. (14.67)–(14.68): the level-2 rates `p_G,2 = 1.41 × 10⁻⁵`, `p_CNOT,2 = 5.77 × 10⁻⁵` are the
  numerators of eq. (14.64) without the factors `1 / (1 - Q_2)^4`, `1 / (1 - Q_2)^8`. With them,
  `p_G,2 ≈ 1.416 × 10⁻⁵` and `p_CNOT,2 ≈ 5.811 × 10⁻⁵` (`Steane7Surface.level_two_bounds`,
  `Steane7Surface.level_two_numerators`). The conclusion (both rates increase) is unaffected.
* Eq. (14.64), like eq. (14.62), omits the terms `4 Q^N` and `8 Q^N` for ancillas all of whose
  `N` attempts are rejected (`Steane7Surface.gate_exRec_bad_le`,
  `Steane7Surface.cnot_exRec_bad_le`).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft),
Section 10.3 (p. 172), Section 14.5.3 (pp. 260–265), Section 14.7.6 (eqs. (14.64)–(14.68),
Figure 14.13, pp. 276–277).
-/

open Finset Filter Topology

/-! ### Section 10.3: tolerated rate profiles -/

section Profile

variable {K : Type*} {Out : Type*} [Fintype Out] {Loc : ℕ → Type*} [∀ k, DecidableEq (Loc k)]
  {I : Type*} [Fintype I]

/-- **The tower tolerates the rate profile `r`** (Gottesman, Section 10.3, p. 172): for every
accuracy `ε > 0`, all high enough levels of the tower are within `ε` of the ideal outcome
distribution under every adversarial local stochastic noise whose rate at a location of kind `k`
is at most `r k`. -/
def ToleratesProfile (I : Type*) [Fintype I] (N : ∀ k, NoisyCircuit (Loc k) Out)
    (kind : ∀ k, Loc k → K) (r : K → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ l₀ : ℕ, ∀ l, l₀ ≤ l → ∀ ν : AdvNoise (N l) I,
    (∀ L, ν.rate L ≤ r (kind l L)) → totalVariationDistance ν.out (N 0).ideal ≤ ε

/-- **The threshold region** (Gottesman, Section 10.3: "a surface in the 4-dimensional space of
error rates `(p_P, p_G, p_S, p_M)`"): the nonnegative rate profiles the tower tolerates. Its
boundary is the threshold surface. -/
def thresholdRegion (I : Type*) [Fintype I] (N : ∀ k, NoisyCircuit (Loc k) Out)
    (kind : ∀ k, Loc k → K) : Set (K → ℝ) :=
  {r | 0 ≤ r ∧ ToleratesProfile I N kind r}

variable {N : ∀ k, NoisyCircuit (Loc k) Out} {kind : ∀ k, Loc k → K}

theorem ToleratesProfile.mono {r r' : K → ℝ} (h : ToleratesProfile I N kind r) (hr : r' ≤ r) :
    ToleratesProfile I N kind r' := fun ε hε => by
  obtain ⟨l₀, hl₀⟩ := h ε hε
  exact ⟨l₀, fun l hl ν hν => hl₀ l hl ν fun L => (hν L).trans (hr _)⟩

/-- **The threshold region is downward closed**: lowering some rates keeps a tolerated profile
tolerated. -/
theorem thresholdRegion_lowerClosed {r r' : K → ℝ} (h : r ∈ thresholdRegion I N kind)
    (hr0 : 0 ≤ r') (hr : r' ≤ r) : r' ∈ thresholdRegion I N kind :=
  ⟨hr0, h.2.mono hr⟩

/-- **The diagonal of the threshold region**: the constant profile `p` is tolerated exactly when
the tower tolerates the rate `p` (Gottesman, Section 10.3: "the threshold is no longer a single
number"; with equal rates it is). -/
theorem toleratesProfile_const_iff {p : ℝ} :
    ToleratesProfile I N kind (fun _ => p) ↔ ToleratesRate I N p :=
  Iff.rfl

/-- A tower tolerating the rate `p` tolerates every profile with rates at most `p`. -/
theorem ToleratesRate.toleratesProfile {p : ℝ} (h : ToleratesRate I N p) {r : K → ℝ}
    (hr : ∀ k, r k ≤ p) : ToleratesProfile I N kind r :=
  (toleratesProfile_const_iff.mpr h).mono hr

/-- **The threshold region contains a box around the noiseless point** (Gottesman, Section 10.3:
"the threshold surface separates the noiseless point `(0, 0, 0, 0)`"): for a tower of exRec level
reductions with malignant sets of `t + 1` locations in exRecs of at most `A` locations, every
nonnegative profile with all rates below `p_th = A.choose (t + 1) ^ (-1 / t)` is tolerated. -/
theorem box_subset_thresholdRegion [∀ k, Finite (Loc k)]
    (R : ∀ k, LevelReduction (N (k + 1)) (N k)) {t A : ℕ} (ht : t ≠ 0) (hAt : t + 1 ≤ A)
    (E : ∀ k, Loc k → Finset (Loc (k + 1)))
    (hE : ∀ k L, (R k).malignant L ⊆ (E k L).powersetCard (t + 1)) (hA : ∀ k L, #(E k L) ≤ A)
    {r : K → ℝ} (hr0 : 0 ≤ r) (hr : ∀ k, r k < thresholdRate (A.choose (t + 1)) t)
    [Finite K] [Nonempty K] : r ∈ thresholdRegion I N kind := by
  cases nonempty_fintype K
  obtain ⟨k₀, hk₀⟩ := Finite.exists_max r
  refine ⟨hr0, ToleratesRate.toleratesProfile ?_ hk₀⟩
  exact toleratesRate_of_lt_thresholdRate N R ht hAt E hE hA (hr0 k₀) (hr k₀)

/-! ### Level reduction with rate profiles -/

/-- Noise on `N₁` whose rate at a location of kind `k` is at most `r k` is simulated by noise on
`N₀` whose rate at a location of kind `k` is at most `r' k` (the profile version of
`LevelReduces`, for the coupled recurrences of Section 14.7.6). -/
def ProfileReduces {Loc₁ Loc₀ : Type*} [DecidableEq Loc₁] [DecidableEq Loc₀] (I : Type*)
    [Fintype I] (N₁ : NoisyCircuit Loc₁ Out) (N₀ : NoisyCircuit Loc₀ Out) (kind₁ : Loc₁ → K)
    (kind₀ : Loc₀ → K) (r r' : K → ℝ) : Prop :=
  ∀ ν : AdvNoise N₁ I, (∀ L, ν.rate L ≤ r (kind₁ L)) →
    ∃ ν' : AdvNoise N₀ I, ν'.out = ν.out ∧ ∀ L, ν'.rate L ≤ r' (kind₀ L)

/-- **Level reduction with rate profiles** (Gottesman, Theorem 14.6 with rates depending on the
kind of location): if the reduced rate of every location `L` of `N₀`, computed with the rates
`r (kind₁ l)` on `N₁`, is at most `r' (kind₀ L)`, the level reduction maps the profile `r` to the
profile `r'`. -/
theorem LevelReduction.profileReduces {Loc₁ Loc₀ : Type*} [DecidableEq Loc₁] [DecidableEq Loc₀]
    [Finite Loc₁] {N₁ : NoisyCircuit Loc₁ Out} {N₀ : NoisyCircuit Loc₀ Out}
    (R : LevelReduction N₁ N₀) {kind₁ : Loc₁ → K} {kind₀ : Loc₀ → K} {r r' : K → ℝ}
    (h : ∀ L, R.rate (fun l => r (kind₁ l)) L ≤ r' (kind₀ L)) :
    ProfileReduces I N₁ N₀ kind₁ kind₀ r r' := fun ν hν =>
  ⟨R.reduce ν, R.reduce_out ν, fun L => le_trans (sum_le_sum fun _ _ =>
    prod_le_prod₀ (fun l _ => ν.rate_nonneg l) fun l _ => hν l) (h L)⟩

/-- Iterated profile reduction: `l` levels map the profile `x` to `F^[l] x`. -/
theorem exists_advNoise_zero_of_profileReduces {F : (K → ℝ) → (K → ℝ)}
    (hF : Set.MapsTo F {x | 0 ≤ x} {x | 0 ≤ x})
    (hred : ∀ k r, 0 ≤ r → ProfileReduces I (N (k + 1)) (N k) (kind (k + 1)) (kind k) r (F r)) :
    ∀ (l : ℕ) (x : K → ℝ), 0 ≤ x → ∀ ν : AdvNoise (N l) I, (∀ L, ν.rate L ≤ x (kind l L)) →
      ∃ ν₀ : AdvNoise (N 0) I, ν₀.out = ν.out ∧ ∀ L, ν₀.rate L ≤ (F^[l] x) (kind 0 L) := by
  intro l
  induction l with
  | zero => exact fun x _ ν hν => ⟨ν, rfl, hν⟩
  | succ l ih =>
    intro x hx ν hν
    obtain ⟨ν', hout', hrate'⟩ := hred l x hx ν hν
    obtain ⟨ν₀, hout₀, hrate₀⟩ := ih (F x) (hF hx) ν' hrate'
    exact ⟨ν₀, hout₀.trans hout', fun L => by
      simpa only [Function.iterate_succ_apply] using hrate₀ L⟩

end Profile

/-! ### Section 14.7.6: the flow of coupled recurrences -/

section Flow

variable {K : Type*}

/-- **Inside the threshold surface** (Gottesman, Section 14.7.6, Figure 14.13): the rate vector
`x` flows to the noiseless fixed point `0` under the coupled recurrence `F` of the error rates of
the different kinds of location. -/
def InsideThresholdSurface (F : (K → ℝ) → (K → ℝ)) (x : K → ℝ) : Prop :=
  Tendsto (fun l => F^[l] x) atTop (𝓝 0)

variable {F : (K → ℝ) → (K → ℝ)}

/-- A recurrence monotone on the nonnegative orthant preserves the order of its iterates. -/
theorem iterate_le_iterate (hmono : MonotoneOn F {x | 0 ≤ x})
    (hmaps : Set.MapsTo F {x | 0 ≤ x} {x | 0 ≤ x}) {x y : K → ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    ∀ l, F^[l] x ≤ F^[l] y ∧ 0 ≤ F^[l] x := by
  intro l
  induction l with
  | zero => exact ⟨hxy, hx⟩
  | succ l ih =>
    obtain ⟨h1, h2⟩ := ih
    have hy : 0 ≤ F^[l] y := h2.trans h1
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact ⟨hmono h2 hy h1, hmaps h2⟩

/-- **The inside of the threshold surface is downward closed** (Gottesman, Figure 14.13): if `x`
flows to `0`, so does every `0 ≤ y ≤ x`. -/
theorem InsideThresholdSurface.of_le (hmono : MonotoneOn F {x | 0 ≤ x})
    (hmaps : Set.MapsTo F {x | 0 ≤ x} {x | 0 ≤ x}) {x y : K → ℝ} (h : InsideThresholdSurface F x)
    (hy : 0 ≤ y) (hyx : y ≤ x) : InsideThresholdSurface F y := by
  rw [InsideThresholdSurface, tendsto_pi_nhds] at h ⊢
  intro k
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h k) (fun l => ?_)
    fun l => ?_
  · exact (iterate_le_iterate hmono hmaps hy hyx l).2 k
  · exact (iterate_le_iterate hmono hmaps hy hyx l).1 k

/-- **The escape criterion** (Gottesman, Section 14.7.6: "the recurrence relations are monotonic
in the error rates, so once all error rates increase when adding a level, they will continue to
get worse and worse as we add more and more levels"): if no rate decreases from level `l` to level
`l + 1`, then no rate decreases at any later level. -/
theorem le_iterate_succ_of_le (hmono : MonotoneOn F {x | 0 ≤ x})
    (hmaps : Set.MapsTo F {x | 0 ≤ x} {x | 0 ≤ x}) {x : K → ℝ} (hx : 0 ≤ x) {l : ℕ}
    (hl : F^[l] x ≤ F^[l + 1] x) : ∀ m, F^[l + m] x ≤ F^[l + m + 1] x := by
  have h0 : 0 ≤ F^[l] x := (iterate_le_iterate hmono hmaps hx le_rfl l).2
  intro m
  have h := (iterate_le_iterate hmono hmaps h0 hl m).1
  rwa [← Function.iterate_add_apply, ← Function.iterate_add_apply, add_comm m l,
    add_comm m (l + 1), add_right_comm] at h

/-- Once no rate decreases, the rates at level `l` are lower bounds at all later levels. -/
theorem iterate_le_iterate_add_of_le (hmono : MonotoneOn F {x | 0 ≤ x})
    (hmaps : Set.MapsTo F {x | 0 ≤ x} {x | 0 ≤ x}) {x : K → ℝ} (hx : 0 ≤ x) {l : ℕ}
    (hl : F^[l] x ≤ F^[l + 1] x) : ∀ m, F^[l] x ≤ F^[l + m] x := by
  intro m
  induction m with
  | zero => exact le_rfl
  | succ m ih => exact ih.trans (le_iterate_succ_of_le hmono hmaps hx hl m)

/-- **A point whose rates all stop decreasing is outside the threshold surface** (Gottesman,
Section 14.7.6): if from some level `l` to `l + 1` no rate decreases, and some rate at level `l`
is positive, the rates do not flow to `0`. -/
theorem not_insideThresholdSurface_of_le (hmono : MonotoneOn F {x | 0 ≤ x})
    (hmaps : Set.MapsTo F {x | 0 ≤ x} {x | 0 ≤ x}) {x : K → ℝ} (hx : 0 ≤ x) {l : ℕ}
    (hl : F^[l] x ≤ F^[l + 1] x) {k : K} (hk : 0 < (F^[l] x) k) :
    ¬ InsideThresholdSurface F x := by
  intro h
  have hk' : Tendsto (fun m => (F^[m + l] x) k) atTop (𝓝 0) :=
    ((continuous_apply k).tendsto 0).comp (h.comp (tendsto_add_atTop_nat l))
  have hge : (F^[l] x) k ≤ 0 :=
    ge_of_tendsto' hk' fun m => by
      rw [add_comm]
      exact iterate_le_iterate_add_of_le hmono hmaps hx hl m k
  linarith

variable {Out : Type*} [Fintype Out] {Loc : ℕ → Type*} [∀ k, DecidableEq (Loc k)]
  {I : Type*} [Fintype I] {N : ∀ k, NoisyCircuit (Loc k) Out} {kind : ∀ k, Loc k → K}

/-- **Inside the threshold surface, arbitrarily long computations are possible** (Gottesman,
Section 14.7.6: "if the vector of error rates lies inside the threshold surface, arbitrarily long
quantum computation is possible via fault tolerance"): if every level of a tower maps the rate
profile `r` to `F r`, every nonnegative profile inside the threshold surface of `F` is
tolerated. -/
theorem toleratesProfile_of_insideThresholdSurface [Finite (Loc 0)]
    (hmaps : Set.MapsTo F {x | 0 ≤ x} {x | 0 ≤ x})
    (hred : ∀ k r, 0 ≤ r → ProfileReduces I (N (k + 1)) (N k) (kind (k + 1)) (kind k) r (F r))
    {x : K → ℝ} (hx : 0 ≤ x) (h : InsideThresholdSurface F x) : ToleratesProfile I N kind x := by
  cases nonempty_fintype (Loc 0)
  intro ε hε
  have hlim : Tendsto (fun l => ∑ L, (F^[l] x) (kind 0 L)) atTop (𝓝 0) := by
    have := tendsto_finsetSum (univ : Finset (Loc 0)) fun L _ =>
      ((continuous_apply (kind 0 L)).tendsto 0).comp h
    simpa using this
  obtain ⟨l₀, hl₀⟩ := eventually_atTop.mp (hlim.eventually (ge_mem_nhds hε))
  refine ⟨l₀, fun l hl ν hν => ?_⟩
  obtain ⟨ν₀, hout, hrate⟩ := exists_advNoise_zero_of_profileReduces hmaps hred l x hx ν hν
  rw [← hout]
  exact ν₀.totalVariationDistance_out_ideal_le_sum_rate.trans
    ((sum_le_sum fun L _ => hrate L).trans (hl₀ l hl))

end Flow

/-! ### The 7-qubit code: eq. (14.64) -/

namespace Steane7Surface

open PostSelect Steane7Counts

/-! #### Eq. (14.64) from the exRec layouts -/

section Derivation

variable {Loc : Type*}

/-- **The pair count with two kinds of location.** If `R` has at most `a` one-qubit locations
with rates at most `p_G` and at most `b` `CNOT` locations with rates at most `p_CNOT`, the sum over
the pairs of locations of `R` of the products of their rates is at most
`C(a, 2) p_G² + a b p_G p_CNOT + C(b, 2) p_CNOT²`. -/
theorem sum_powersetCard_two_le_kinds (R : Finset Loc) (isC : Loc → Prop) [DecidablePred isC]
    {p : Loc → ℝ} (hp0 : ∀ l, 0 ≤ p l) {pG pC : ℝ} (hpG : 0 ≤ pG) (hpC : 0 ≤ pC)
    (hG : ∀ l, ¬ isC l → p l ≤ pG) (hC : ∀ l, isC l → p l ≤ pC) {a b : ℕ}
    (ha : #{l ∈ R | ¬ isC l} ≤ a) (hb : #{l ∈ R | isC l} ≤ b) :
    ∑ S ∈ R.powersetCard 2, ∏ l ∈ S, p l ≤
      a.choose 2 * pG ^ 2 + a * b * pG * pC + b.choose 2 * pC ^ 2 := by
  set u : Loc → ℝ := fun l => if isC l then pC else pG
  have h1 : ∑ S ∈ R.powersetCard 2, ∏ l ∈ S, p l ≤ ∑ S ∈ R.powersetCard 2, ∏ l ∈ S, u l :=
    sum_le_sum fun _ _ => prod_le_prod₀ (fun l _ => hp0 l) fun l _ => by
      by_cases h : isC l
      · simpa [u, h] using hC l h
      · simpa [u, h] using hG l h
  set a' := #{l ∈ R | ¬ isC l}
  set b' := #{l ∈ R | isC l}
  have hsplit : ∀ f : ℝ → ℝ, ∑ l ∈ R, f (u l) = b' * f pC + a' * f pG := by
    intro f
    rw [← sum_filter_add_sum_filter_not R isC]
    have e1 : ∑ l ∈ R with isC l, f (u l) = ∑ l ∈ R with isC l, f pC :=
      sum_congr rfl fun l hl => by simp [u, (mem_filter.mp hl).2]
    have e2 : ∑ l ∈ R with ¬ isC l, f (u l) = ∑ l ∈ R with ¬ isC l, f pG :=
      sum_congr rfl fun l hl => by simp [u, (mem_filter.mp hl).2]
    rw [e1, e2, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have hs1 : ∑ l ∈ R, u l = b' * pC + a' * pG := hsplit id
  have hs2 : ∑ l ∈ R, u l ^ 2 = b' * pC ^ 2 + a' * pG ^ 2 := hsplit fun z => z ^ 2
  have h2 : ∑ S ∈ R.powersetCard 2, ∏ l ∈ S, u l =
      a'.choose 2 * pG ^ 2 + a' * b' * pG * pC + b'.choose 2 * pC ^ 2 := by
    rw [sum_powersetCard_two, hs1, hs2, Nat.cast_choose_two, Nat.cast_choose_two]
    ring
  rw [h2] at h1
  refine h1.trans (add_le_add (add_le_add ?_ ?_) ?_)
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_choose 2 ha) (by positivity)
  · have : (a' : ℝ) * b' ≤ a * b := by exact_mod_cast Nat.mul_le_mul ha hb
    have hpp : 0 ≤ pG * pC := mul_nonneg hpG hpC
    nlinarith
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_choose 2 hb) (by positivity)

/-- The total rate of a set with at most `g` one-qubit and `h` `CNOT` locations is at most
`g p_G + h p_CNOT`. -/
theorem sum_le_kinds {p : Loc → ℝ} (S : Finset Loc) (isC : Loc → Prop) [DecidablePred isC]
    {pG pC : ℝ} (hpG : 0 ≤ pG) (hpC : 0 ≤ pC) (hG : ∀ l, ¬ isC l → p l ≤ pG)
    (hC : ∀ l, isC l → p l ≤ pC)
    {g h : ℕ} (hg : #{l ∈ S | ¬ isC l} ≤ g) (hh : #{l ∈ S | isC l} ≤ h) :
    ∑ l ∈ S, p l ≤ g * pG + h * pC := by
  rw [← sum_filter_add_sum_filter_not S isC, add_comm]
  refine add_le_add ?_ ?_
  · calc ∑ l ∈ S with ¬ isC l, p l ≤ ∑ l ∈ S with ¬ isC l, pG :=
          sum_le_sum fun l hl => hG l (mem_filter.mp hl).2
      _ ≤ g * pG := by
          rw [sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hg) hpG
  · calc ∑ l ∈ S with isC l, p l ≤ ∑ l ∈ S with isC l, pC :=
          sum_le_sum fun l hl => hC l (mem_filter.mp hl).2
      _ ≤ h * pC := by
          rw [sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hh) hpC

variable [Fintype Loc] [DecidableEq Loc] {w : Finset Loc → ℝ} {p : Loc → ℝ}

open Classical in
/-- **A post-selected exRec under two-rate noise** (Gottesman, Section 14.7.6, the derivation of
eq. (14.64) from Section 14.5.3). Consider an exRec with post-selected ancillas `α` whose attempts
have at most `g` one-qubit and `h` `CNOT` locations, whose exRec with one attempt per ancilla has
at most `a` one-qubit and `b` `CNOT` locations and is correct when the used attempts are accepted
and at most one of its locations is faulty. Under local stochastic noise with rates at most `p_G`
on one-qubit and `p_CNOT` on `CNOT` locations, with `Q = g p_G + h p_CNOT < 1`, the exRec is
incorrect with probability at most
`(C(a, 2) p_G² + a b p_G p_CNOT + C(b, 2) p_CNOT²) / (1 - Q)^|α| + |α| Q^N`. -/
theorem _root_.PostSelect.Layout.sum_bad_le_two_rates {α : Type*} [Fintype α] (L : Layout Loc α)
    (hw : IsLocalStochastic w p)
    (hdisj : ∀ a i a' i', i < L.N → i' < L.N → (a, i) ≠ (a', i') →
      Disjoint (L.att a i) (L.att a' i'))
    (hacc : ∀ a i Φ, i < L.N → Disjoint Φ (L.att a i) → L.acc a i Φ)
    (R : (α → ℕ) → Finset Loc)
    (hgood : ∀ j Φ, (∀ a, j a < L.N) → (∀ a, L.acc a (j a) Φ) → #(Φ ∩ R j) ≤ 1 → L.good j Φ)
    (hR : ∀ j, (∀ a, j a < L.N) → ∀ a, ∀ i < j a, Disjoint (R j) (L.att a i))
    (isC : Loc → Prop) {a b g h : ℕ}
    (hRa : ∀ j, (∀ x, j x < L.N) → #{l ∈ R j | ¬ isC l} ≤ a)
    (hRb : ∀ j, (∀ x, j x < L.N) → #{l ∈ R j | isC l} ≤ b)
    (hatta : ∀ x, ∀ i < L.N, #{l ∈ L.att x i | ¬ isC l} ≤ g)
    (hattb : ∀ x, ∀ i < L.N, #{l ∈ L.att x i | isC l} ≤ h)
    {pG pC : ℝ} (hpG : 0 ≤ pG) (hpC : 0 ≤ pC) (hG : ∀ l, ¬ isC l → p l ≤ pG)
    (hC : ∀ l, isC l → p l ≤ pC) (hQ : g * pG + h * pC < 1) :
    ∑ Φ with L.Bad Φ, w Φ ≤
      (a.choose 2 * pG ^ 2 + a * b * pG * pC + b.choose 2 * pC ^ 2) /
          (1 - (g * pG + h * pC)) ^ Fintype.card α +
        Fintype.card α * (g * pG + h * pC) ^ L.N := by
  have hQ0 : 0 ≤ (g : ℝ) * pG + h * pC := by positivity
  have hmain := L.sum_bad_le_div hw hdisj hacc (fun j => (R j).powersetCard 2) ?_ ?_
    (P := a.choose 2 * pG ^ 2 + a * b * pG * pC + b.choose 2 * pC ^ 2) (by positivity) ?_
    (Q := fun _ => g * pG + h * pC) ?_ (fun _ => hQ0) fun _ => hQ
  · rwa [prod_const, sum_const, card_univ, nsmul_eq_mul] at hmain
  · intro j Φ hj hacc' hbad
    have hlt : 2 ≤ #(Φ ∩ R j) := by
      by_contra hc
      exact hbad (hgood j Φ hj hacc' (by omega))
    obtain ⟨S, hS, hcard⟩ := exists_subset_card_eq hlt
    exact ⟨S, mem_powersetCard.2 ⟨hS.trans inter_subset_right, hcard⟩,
      hS.trans inter_subset_left⟩
  · intro j hj S hS x i hi
    exact (hR j hj x i hi).mono_left (mem_powersetCard.1 hS).1
  · intro j hj
    exact sum_powersetCard_two_le_kinds (R j) isC hw.rate_nonneg hpG hpC hG hC (hRa j hj)
      (hRb j hj)
  · intro x i hi
    exact sum_le_kinds (L.att x i) isC hpG hpC hG hC (hatta x i hi) (hattb x i hi)

/-- **The location counts of eq. (14.64)** (Gottesman, Section 14.7.6: "the CNOT exRec contains
263 CNOT locations and 472 single-qubit locations ... a gate exRec ... contains 128 CNOT locations
and 243 single-qubit locations"; an ancilla preparation has 25 `CNOT`s and 38 other locations),
read off the inventories of Section 14.5.3, and the coefficients of eq. (14.64). -/
theorem kind_counts :
    cnotExRec 4 = 263 ∧ total cnotExRec - cnotExRec 4 = 472 ∧
      cliffordExRec 4 = 128 ∧ total cliffordExRec - cliffordExRec 4 = 243 ∧
      waitExRec 4 = 128 ∧ total waitExRec - waitExRec 4 = 243 ∧
      ancillaPrep 4 = 25 ∧ total ancillaPrep - ancillaPrep 4 = 38 ∧
      Nat.choose 472 2 = 111156 ∧ 472 * 263 = 124136 ∧ Nat.choose 263 2 = 34453 ∧
      Nat.choose 243 2 = 29403 ∧ 243 * 128 = 31104 ∧ Nat.choose 128 2 = 8128 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    ?_, by norm_num, ?_, ?_, by norm_num, ?_⟩ <;> simp [Nat.choose_two_right]

open Classical in
/-- **Eq. (14.64), the `CNOT` rate** (Gottesman, p. 276): the `CNOT` exRec (eight post-selected
ancillas, `472` one-qubit and `263` `CNOT` locations, ancillas with `38` one-qubit and `25` `CNOT`
locations) is incorrect with probability at most
`(111156 p_G² + 124136 p_G p_CNOT + 34453 p_CNOT²) / (1 - Q)⁸ + 8 Q^N`,
`Q = 38 p_G + 25 p_CNOT`. -/
theorem cnot_exRec_bad_le (L : Layout Loc (Fin 8)) (hw : IsLocalStochastic w p)
    (hdisj : ∀ a i a' i', i < L.N → i' < L.N → (a, i) ≠ (a', i') →
      Disjoint (L.att a i) (L.att a' i'))
    (hacc : ∀ a i Φ, i < L.N → Disjoint Φ (L.att a i) → L.acc a i Φ)
    (R : (Fin 8 → ℕ) → Finset Loc)
    (hgood : ∀ j Φ, (∀ a, j a < L.N) → (∀ a, L.acc a (j a) Φ) → #(Φ ∩ R j) ≤ 1 → L.good j Φ)
    (hR : ∀ j, (∀ a, j a < L.N) → ∀ a, ∀ i < j a, Disjoint (R j) (L.att a i))
    (isC : Loc → Prop)
    (hRa : ∀ j, (∀ x, j x < L.N) → #{l ∈ R j | ¬ isC l} ≤ 472)
    (hRb : ∀ j, (∀ x, j x < L.N) → #{l ∈ R j | isC l} ≤ 263)
    (hatta : ∀ x, ∀ i < L.N, #{l ∈ L.att x i | ¬ isC l} ≤ 38)
    (hattb : ∀ x, ∀ i < L.N, #{l ∈ L.att x i | isC l} ≤ 25)
    {pG pC : ℝ} (hpG : 0 ≤ pG) (hpC : 0 ≤ pC) (hG : ∀ l, ¬ isC l → p l ≤ pG)
    (hC : ∀ l, isC l → p l ≤ pC) (hQ : 38 * pG + 25 * pC < 1) :
    ∑ Φ with L.Bad Φ, w Φ ≤
      (111156 * pG ^ 2 + 124136 * pG * pC + 34453 * pC ^ 2) / (1 - (38 * pG + 25 * pC)) ^ 8 +
        8 * (38 * pG + 25 * pC) ^ L.N := by
  have h := L.sum_bad_le_two_rates hw hdisj hacc R hgood hR isC hRa hRb hatta hattb hpG hpC hG
    hC (by exact_mod_cast hQ)
  obtain ⟨-, -, -, -, -, -, -, -, h1, h2, h3, -⟩ := kind_counts
  rw [Fintype.card_fin, h1, h3] at h
  convert h using 3
  push_cast
  ring

open Classical in
/-- **Eq. (14.64), the one-qubit rate** (Gottesman, p. 276): a one-qubit gate exRec (four
post-selected ancillas, `243` one-qubit and `128` `CNOT` locations) is incorrect with probability
at most `(29403 p_G² + 31104 p_G p_CNOT + 8128 p_CNOT²) / (1 - Q)⁴ + 4 Q^N`. -/
theorem gate_exRec_bad_le (L : Layout Loc (Fin 4)) (hw : IsLocalStochastic w p)
    (hdisj : ∀ a i a' i', i < L.N → i' < L.N → (a, i) ≠ (a', i') →
      Disjoint (L.att a i) (L.att a' i'))
    (hacc : ∀ a i Φ, i < L.N → Disjoint Φ (L.att a i) → L.acc a i Φ)
    (R : (Fin 4 → ℕ) → Finset Loc)
    (hgood : ∀ j Φ, (∀ a, j a < L.N) → (∀ a, L.acc a (j a) Φ) → #(Φ ∩ R j) ≤ 1 → L.good j Φ)
    (hR : ∀ j, (∀ a, j a < L.N) → ∀ a, ∀ i < j a, Disjoint (R j) (L.att a i))
    (isC : Loc → Prop)
    (hRa : ∀ j, (∀ x, j x < L.N) → #{l ∈ R j | ¬ isC l} ≤ 243)
    (hRb : ∀ j, (∀ x, j x < L.N) → #{l ∈ R j | isC l} ≤ 128)
    (hatta : ∀ x, ∀ i < L.N, #{l ∈ L.att x i | ¬ isC l} ≤ 38)
    (hattb : ∀ x, ∀ i < L.N, #{l ∈ L.att x i | isC l} ≤ 25)
    {pG pC : ℝ} (hpG : 0 ≤ pG) (hpC : 0 ≤ pC) (hG : ∀ l, ¬ isC l → p l ≤ pG)
    (hC : ∀ l, isC l → p l ≤ pC) (hQ : 38 * pG + 25 * pC < 1) :
    ∑ Φ with L.Bad Φ, w Φ ≤
      (29403 * pG ^ 2 + 31104 * pG * pC + 8128 * pC ^ 2) / (1 - (38 * pG + 25 * pC)) ^ 4 +
        4 * (38 * pG + 25 * pC) ^ L.N := by
  have h := L.sum_bad_le_two_rates hw hdisj hacc R hgood hR isC hRa hRb hatta hattb hpG hpC hG
    hC (by exact_mod_cast hQ)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h4, -, h6⟩ := kind_counts
  rw [Fintype.card_fin, h4, h6] at h
  convert h using 3
  push_cast
  ring

end Derivation

/-! #### The flow of eq. (14.64) -/

section Flow

/-- The rate of a faulty attempt of an ancilla preparation, `Q = 38 p_G + 25 p_CNOT`
(eq. (14.64)), for the rate vector `x = (p_G, p_CNOT)`. -/
def ancQ (x : Fin 2 → ℝ) : ℝ :=
  38 * x 0 + 25 * x 1

/-- The numerator of the one-qubit rate of eq. (14.64). -/
def gPoly (x : Fin 2 → ℝ) : ℝ :=
  29403 * x 0 ^ 2 + 31104 * x 0 * x 1 + 8128 * x 1 ^ 2

/-- The numerator of the `CNOT` rate of eq. (14.64). -/
def cPoly (x : Fin 2 → ℝ) : ℝ :=
  111156 * x 0 ^ 2 + 124136 * x 0 * x 1 + 34453 * x 1 ^ 2

/-- **The recurrence of eq. (14.64)**: the rates `(p_G,l, p_CNOT,l)` of level `l` as functions of
the rates `x = (p_G,l−1, p_CNOT,l−1)` of level `l − 1`. -/
noncomputable def raw (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![gPoly x / (1 - ancQ x) ^ 4, cPoly x / (1 - ancQ x) ^ 8]

/-- **The flow of eq. (14.64)** on rates, which are probabilities: the recurrence capped at `1`,
and `1` where the bound is meaningless (`Q ≥ 1`). -/
noncomputable def step (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  fun k => if ancQ x < 1 then min 1 (raw x k) else 1

theorem raw_zero (x : Fin 2 → ℝ) : raw x 0 = gPoly x / (1 - ancQ x) ^ 4 := rfl

theorem raw_one (x : Fin 2 → ℝ) : raw x 1 = cPoly x / (1 - ancQ x) ^ 8 := rfl

theorem step_le_one (x : Fin 2 → ℝ) (k : Fin 2) : step x k ≤ 1 := by
  unfold step
  split_ifs
  · exact min_le_left _ _
  · exact le_rfl

theorem gPoly_nonneg {x : Fin 2 → ℝ} (hx : 0 ≤ x) : 0 ≤ gPoly x := by
  have h0 : 0 ≤ x 0 := hx 0
  have h1 : 0 ≤ x 1 := hx 1
  unfold gPoly; nlinarith [mul_nonneg h0 h1, sq_nonneg (x 0), sq_nonneg (x 1)]

theorem cPoly_nonneg {x : Fin 2 → ℝ} (hx : 0 ≤ x) : 0 ≤ cPoly x := by
  have h0 : 0 ≤ x 0 := hx 0
  have h1 : 0 ≤ x 1 := hx 1
  unfold cPoly; nlinarith [mul_nonneg h0 h1, sq_nonneg (x 0), sq_nonneg (x 1)]

theorem raw_nonneg {x : Fin 2 → ℝ} (hx : 0 ≤ x) (hQ : ancQ x < 1) : 0 ≤ raw x := by
  have h1 : 0 < 1 - ancQ x := by linarith
  intro k
  fin_cases k
  · exact div_nonneg (gPoly_nonneg hx) (by positivity)
  · exact div_nonneg (cPoly_nonneg hx) (by positivity)

theorem mapsTo_step : Set.MapsTo step {x | 0 ≤ x} {x | 0 ≤ x} := by
  intro x hx k
  simp only [step]
  split_ifs with hQ
  · exact le_min zero_le_one (raw_nonneg hx hQ k)
  · exact zero_le_one

theorem ancQ_mono {x y : Fin 2 → ℝ} (hxy : x ≤ y) : ancQ x ≤ ancQ y := by
  have := hxy 0; have := hxy 1; unfold ancQ; linarith

theorem gPoly_mono {x y : Fin 2 → ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : gPoly x ≤ gPoly y := by
  have h0 : 0 ≤ x 0 := hx 0
  have h1 : 0 ≤ x 1 := hx 1
  have h0' : x 0 ≤ y 0 := hxy 0
  have h1' : x 1 ≤ y 1 := hxy 1
  have : 0 ≤ y 0 := h0.trans h0'
  unfold gPoly; gcongr

theorem cPoly_mono {x y : Fin 2 → ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : cPoly x ≤ cPoly y := by
  have h0 : 0 ≤ x 0 := hx 0
  have h1 : 0 ≤ x 1 := hx 1
  have h0' : x 0 ≤ y 0 := hxy 0
  have h1' : x 1 ≤ y 1 := hxy 1
  have : 0 ≤ y 0 := h0.trans h0'
  unfold cPoly; gcongr

/-- **The recurrence (14.64) is monotone in the error rates** (Gottesman, p. 277: "the recurrence
relations are monotonic in the error rates"), where it is meaningful. -/
theorem raw_mono {x y : Fin 2 → ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hQ : ancQ y < 1) :
    raw x ≤ raw y := by
  have hQx := ancQ_mono hxy
  have h1 : 0 < 1 - ancQ y := by linarith
  intro k
  fin_cases k
  · exact div_le_div₀ (gPoly_nonneg (hx.trans hxy)) (gPoly_mono hx hxy) (by positivity)
      (pow_le_pow_left₀ h1.le (by linarith) 4)
  · exact div_le_div₀ (cPoly_nonneg (hx.trans hxy)) (cPoly_mono hx hxy) (by positivity)
      (pow_le_pow_left₀ h1.le (by linarith) 8)

/-- The flow of eq. (14.64) is monotone on the nonnegative rates. -/
theorem monotoneOn_step : MonotoneOn step {x | 0 ≤ x} := by
  intro x hx y _ hxy k
  by_cases hQ : ancQ y < 1
  · have hQx : ancQ x < 1 := (ancQ_mono hxy).trans_lt hQ
    simp only [step, hQ, hQx, ↓reduceIte]
    exact min_le_min_left 1 (raw_mono hx hxy hQ k)
  · simp only [step, hQ, ↓reduceIte]
    exact step_le_one x k

theorem step_eq_raw {x : Fin 2 → ℝ} (hQ : ancQ x < 1) (h : raw x ≤ 1) : step x = raw x := by
  funext k
  simp only [step, hQ, ↓reduceIte]
  exact min_eq_right (h k)

/-- **Both rates are at most the bound of the `CNOT` exRec at the larger rate**: if `0 ≤ x` and
both rates are at most `m ≤ 10⁻⁵`, both rates at the next level are at most
`269745 m² / (1 - 63 m)⁸` (eq. (14.62)), hence at most `272000 m²` (eq. (14.63)). -/
theorem step_le {x : Fin 2 → ℝ} (hx : 0 ≤ x) {m : ℝ} (hxm : ∀ k, x k ≤ m) (hm : m ≤ 1 / 100000)
    (k : Fin 2) : step x k ≤ 272000 * m ^ 2 := by
  have h0 := hx 0; have h1 := hx 1; have hm0 := hxm 0; have hm1 := hxm 1
  have hm0' : 0 ≤ m := h0.trans hm0
  have hQ : ancQ x ≤ 63 * m := by unfold ancQ; linarith
  have hd : 0 < 1 - 63 * m := by linarith
  have hQ1 : ancQ x < 1 := by linarith
  have hd' : (1 - 63 * m) ≤ 1 - ancQ x := by linarith
  have hsq0 : x 0 ^ 2 ≤ m ^ 2 := pow_le_pow_left₀ h0 hm0 2
  have hsq1 : x 1 ^ 2 ≤ m ^ 2 := pow_le_pow_left₀ h1 hm1 2
  have hpr : x 0 * x 1 ≤ m * m := mul_le_mul hm0 hm1 h1 hm0'
  have hc : cPoly x ≤ 269745 * m ^ 2 := by unfold cPoly; nlinarith
  have hg : gPoly x ≤ 269745 * m ^ 2 := by unfold gPoly; nlinarith
  have h8 : (1 - 63 * m) ^ 8 ≤ (1 - ancQ x) ^ 8 := pow_le_pow_left₀ hd.le hd' 8
  have h84 : (1 - 63 * m) ^ 8 ≤ (1 - ancQ x) ^ 4 := by
    calc (1 - 63 * m) ^ 8 ≤ (1 - 63 * m) ^ 4 :=
          pow_le_pow_of_le_one hd.le (by linarith) (by norm_num)
      _ ≤ (1 - ancQ x) ^ 4 := pow_le_pow_left₀ hd.le hd' 4
  have hbound : raw x k ≤ Steane7Threshold.cnotBound m := by
    rw [Steane7Threshold.cnotBound]
    fin_cases k
    · exact div_le_div₀ (by positivity) hg (by positivity) h84
    · exact div_le_div₀ (by positivity) hc (by positivity) h8
  simp only [step, hQ1, ↓reduceIte]
  exact (min_le_right _ _).trans (hbound.trans (Steane7Threshold.cnotBound_le hm0' hm))

/-- **The box `[0, 3.6 × 10⁻⁶]²` lies inside the threshold surface of eq. (14.64)**: the threshold
region contains a neighbourhood of the noiseless point, and the diagonal bound of eq. (14.63)
extends to the two-rate recurrence. -/
theorem insideThresholdSurface_of_le {x : Fin 2 → ℝ} (hx : 0 ≤ x)
    (hxδ : ∀ k, x k ≤ 36 / 10000000) : InsideThresholdSurface step x := by
  set e := ConcatThreshold.levelErr 272000 2 (36 / 10000000)
  have he0 : ∀ l, 0 ≤ e l := ConcatThreshold.levelErr_nonneg (by norm_num) (by norm_num) 2
  have key : ∀ l, (∀ k, (step^[l] x) k ≤ e l) ∧ e l ≤ 36 / 10000000 := by
    intro l
    induction l with
    | zero => exact ⟨hxδ, le_rfl⟩
    | succ l ih =>
      obtain ⟨h1, h2⟩ := ih
      have hnn : 0 ≤ step^[l] x := (iterate_le_iterate monotoneOn_step mapsTo_step hx le_rfl l).2
      refine ⟨fun k => ?_, ?_⟩
      · rw [Function.iterate_succ_apply']
        exact step_le hnn h1 (by linarith) k
      · change 272000 * e l ^ 2 ≤ _
        nlinarith [he0 l]
  rw [InsideThresholdSurface, tendsto_pi_nhds]
  intro k
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (ConcatThreshold.tendsto_zero_levelErr (by norm_num) (by norm_num) (by norm_num)) (fun l => ?_)
    fun l => (key l).1 k
  exact (iterate_le_iterate monotoneOn_step mapsTo_step hx le_rfl l).2 k

/-! #### The pseudothreshold example, eqs. (14.65)–(14.68) -/

/-- **Eq. (14.65)**: with `p_G,0 = 0`, the `CNOT` rate decreases from level `0` to level `1` for
every `0 < p_CNOT,0 ≤ 2.88 × 10⁻⁵`. -/
theorem raw_cnot_lt {c : ℝ} (hc0 : 0 < c) (hc : c ≤ 288 / 10000000) : raw ![0, c] 1 < c := by
  have hb := one_add_mul_le_pow (a := -(25 * c)) (by linarith) 8
  push_cast at hb
  have hpos : 0 < (1 - 25 * c) ^ 8 := by nlinarith
  rw [raw_one, div_lt_iff₀ (by simpa [ancQ] using hpos)]
  simp only [cPoly, ancQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  nlinarith

/-- `2.88 × 10⁻⁵` is close to the `CNOT` pseudothreshold: at `2.9 × 10⁻⁵` the `CNOT` rate
already increases. -/
theorem raw_cnot_gt : 29 / 1000000 < raw ![0, 29 / 1000000] 1 := by
  rw [raw_one]
  simp only [cPoly, ancQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  norm_num

/-- The starting point `(p_G,0, p_CNOT,0) = (0, 2.88 × 10⁻⁵)` of eq. (14.65). -/
noncomputable def pseudo : Fin 2 → ℝ :=
  ![0, 288 / 10000000]

theorem pseudo_nonneg : 0 ≤ pseudo := by
  intro k
  fin_cases k
  · simp [pseudo]
  · simp only [pseudo]; norm_num

/-- **Eqs. (14.65), (14.66): level 1.** From `(0, 2.88 × 10⁻⁵)` the `CNOT` rate decreases while
the one-qubit rate becomes `p_G,1 ≈ 6.76 × 10⁻⁶`. -/
theorem level_one :
    step pseudo 1 < pseudo 1 ∧ 676 / 100000000 < step pseudo 0 ∧
      step pseudo 0 < 677 / 100000000 := by
  have hQ : ancQ pseudo < 1 := by simp [ancQ, pseudo]; norm_num
  have hraw : raw pseudo ≤ 1 := by
    intro k
    fin_cases k <;> simp [raw, gPoly, cPoly, ancQ, pseudo] <;> norm_num
  rw [step_eq_raw hQ hraw]
  refine ⟨raw_cnot_lt (by norm_num) le_rfl, ?_, ?_⟩ <;>
    simp [raw, gPoly, ancQ, pseudo] <;> norm_num

/-- Rational bounds on the level-1 rates: `a ≤ step pseudo ≤ b`. -/
theorem level_one_mem :
    ![6761 / 1000000000, 28741 / 1000000000] ≤ step pseudo ∧
      step pseudo ≤ ![67612 / 10000000000, 28742 / 1000000000] := by
  have hQ : ancQ pseudo < 1 := by simp [ancQ, pseudo]; norm_num
  have hraw : raw pseudo ≤ 1 := by
    intro k
    fin_cases k <;> simp [raw, gPoly, cPoly, ancQ, pseudo] <;> norm_num
  rw [step_eq_raw hQ hraw]
  constructor <;> intro k <;> fin_cases k <;> simp [raw, gPoly, cPoly, ancQ, pseudo] <;> norm_num

/-- **Eqs. (14.67), (14.68), corrected: level 2.** Both rates increase from level 1 to level 2:
`p_G,2 ≈ 1.416 × 10⁻⁵` and `p_CNOT,2 ≈ 5.811 × 10⁻⁵` (the book's `1.41 × 10⁻⁵` and `5.77 × 10⁻⁵`
omit the denominators of eq. (14.64), see `level_two_numerators`). -/
theorem level_two_bounds :
    1415 / 100000000 < step (step pseudo) 0 ∧ step (step pseudo) 0 < 1416 / 100000000 ∧
      5811 / 100000000 < step (step pseudo) 1 ∧ step (step pseudo) 1 < 5812 / 100000000 := by
  obtain ⟨ha, hb⟩ := level_one_mem
  have ha0 : (0 : Fin 2 → ℝ) ≤ ![6761 / 1000000000, 28741 / 1000000000] := by
    intro k; fin_cases k <;> simp <;> norm_num
  have hlo := monotoneOn_step ha0 (ha0.trans ha) ha
  have hhi := monotoneOn_step (ha0.trans ha) (ha0.trans (ha.trans hb)) hb
  have hQa : ancQ ![(6761 : ℝ) / 1000000000, 28741 / 1000000000] < 1 := by
    simp [ancQ]; norm_num
  have hQb : ancQ ![(67612 : ℝ) / 10000000000, 28742 / 1000000000] < 1 := by
    simp [ancQ]; norm_num
  have hra : raw ![(6761 : ℝ) / 1000000000, 28741 / 1000000000] ≤ 1 := by
    intro k; fin_cases k <;> simp [raw, gPoly, cPoly, ancQ] <;> norm_num
  have hrb : raw ![(67612 : ℝ) / 10000000000, 28742 / 1000000000] ≤ 1 := by
    intro k; fin_cases k <;> simp [raw, gPoly, cPoly, ancQ] <;> norm_num
  rw [step_eq_raw hQa hra] at hlo
  rw [step_eq_raw hQb hrb] at hhi
  have l0 := hlo 0; have l1 := hlo 1; have u0 := hhi 0; have u1 := hhi 1
  simp only [raw, gPoly, cPoly, ancQ, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at l0 l1 u0 u1
  norm_num at l0 l1 u0 u1
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- **The book's level-2 values** `1.41 × 10⁻⁵` and `5.77 × 10⁻⁵` of eqs. (14.67), (14.68) are
the numerators of eq. (14.64) at the level-1 rates, without the factors `1 / (1 - Q)^4` and
`1 / (1 - Q)^8`. -/
theorem level_two_numerators :
    141 / 10000000 < gPoly (step pseudo) ∧ gPoly (step pseudo) < 1411 / 100000000 ∧
      576 / 10000000 < cPoly (step pseudo) ∧ cPoly (step pseudo) < 577 / 10000000 := by
  obtain ⟨ha, hb⟩ := level_one_mem
  have ha0 : (0 : Fin 2 → ℝ) ≤ ![6761 / 1000000000, 28741 / 1000000000] := by
    intro k; fin_cases k <;> simp <;> norm_num
  have g1 := gPoly_mono ha0 ha
  have g2 := gPoly_mono (ha0.trans ha) hb
  have c1 := cPoly_mono ha0 ha
  have c2 := cPoly_mono (ha0.trans ha) hb
  simp only [gPoly, cPoly, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at g1 g2 c1 c2 ⊢
  norm_num at g1 g2 c1 c2
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- **`(0, 2.88 × 10⁻⁵)` lies outside the threshold surface** (Gottesman, p. 277: "But
`(0, 2.88 × 10⁻⁵)` is actually outside the threshold surface! `2.88 × 10⁻⁵` is a CNOT
pseudothreshold, not an actual threshold"): the `CNOT` rate decreases at the first level, but
both rates increase at the second, and by the escape criterion they never flow to `0`. -/
theorem not_inside_pseudothreshold : ¬ InsideThresholdSurface step pseudo := by
  obtain ⟨ha, hb⟩ := level_one_mem
  obtain ⟨h0, -, h1, -⟩ := level_two_bounds
  refine not_insideThresholdSurface_of_le monotoneOn_step mapsTo_step pseudo_nonneg (l := 1)
    (k := 0) ?_ ?_
  · intro k
    have hb0 := hb 0; have hb1 := hb 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hb0 hb1
    fin_cases k
    · change step pseudo 0 ≤ step (step pseudo) 0
      linarith
    · change step pseudo 1 ≤ step (step pseudo) 1
      linarith
  · have := ha 0
    simp only [Matrix.cons_val_zero] at this
    change 0 < step pseudo 0
    linarith

/-- **Tolerated profiles of a two-kind tower with the recurrence (14.64)**: if every level of a
tower maps the rate profile `(p_G, p_CNOT)` to its image under the flow of eq. (14.64), every
profile with both rates at most `3.6 × 10⁻⁶` is tolerated. -/
theorem toleratesProfile_of_le {Out : Type*} [Fintype Out] {Loc : ℕ → Type*}
    [∀ k, DecidableEq (Loc k)] [Finite (Loc 0)] {I : Type*} [Fintype I]
    {N : ∀ k, NoisyCircuit (Loc k) Out} {kind : ∀ k, Loc k → Fin 2}
    (hred : ∀ k r, 0 ≤ r → ProfileReduces I (N (k + 1)) (N k) (kind (k + 1)) (kind k) r (step r))
    {x : Fin 2 → ℝ} (hx : 0 ≤ x) (hxδ : ∀ k, x k ≤ 36 / 10000000) :
    ToleratesProfile I N kind x :=
  toleratesProfile_of_insideThresholdSurface mapsTo_step hred hx
    (insideThresholdSurface_of_le hx hxδ)

end Flow

end Steane7Surface
