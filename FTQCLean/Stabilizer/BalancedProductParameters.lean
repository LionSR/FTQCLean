/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.BalancedProductExpansion
import FTQCLean.Stabilizer.LiftedExpanderFullRank
import FTQCLean.Stabilizer.DistanceBalancing
import FTQCLean.Codes.Quantum.CSSReindex

/-!
# The parameters `K ∈ Θ(N^{4/5})`, `D ∈ Ω(N^{3/5})` of the balanced product codes

The review (Breuckmann–Eberhardt, arXiv:2103.06309v2, §4.4, L584–585) states that the balanced
product of an LPS Tanner code with a cyclic repetition code gives `k ∈ Θ(n^{4/5})` and
`d ∈ Ω(n^{3/5})`. The primary source (Breuckmann–Eberhardt, *Balanced product quantum codes*,
arXiv:2012.09271v3) reaches these exponents in three steps, none of which is the bound
`d ≥ γ |H|` of `le_distance_beCode` alone:

1. **One distance is linear in `|G|`** (`sec_balancedproducts.tex`, Theorem `thm:distho`,
   lines 396–414, case 1, from Panteleev–Kalachev's case 1): a `Z`-logical `x = (u, v)` whose
   horizontal part, the image `u(1)` of `u` in the Tanner code of the quotient graph, is nonzero
   has `|x| ≥ min(α/2, αβ/4) |X₁|`, `|X₁| = |J| |G|` the number of edges of the Cayley graph.
   Only the logicals with `u(1) = 0` (the vertical classes) have the weaker bound `∝ |H|`.
2. **The vertical classes are removed** (§`sec:subsystemofourthing`, lines 381–394): the source
   declares them gauge qubits (a subsystem code), noting that they vanish when the checks of the
   quotient Tanner code `C(X/H, L)` are independent. Corollary `cor:distanceboundssybsystemcode`
   (lines 435–457): `N = 3|X₁|`, `K ≥ (2k_L/s − 1)|X₁|/ℓ`, `D_Z ≥ c |X₁|`, `D_X ≥ c' ℓ`.
   With `G = PGL(2, q)` and `H` the unipotent subgroup (`|G| = q(q² − 1)`, `ℓ = |H| = q`,
   `sec_explicit.tex`, Theorem `thm:explicitfamily`): `K ∈ Θ(N^{2/3})`, `D_X ∈ Ω(N^{1/3})`,
   `D_Z ∈ Θ(N)`.
3. **Distance balancing** (`sec_explicit.tex`, Corollary `cor:explicitfamily`, lines 7–11): the
   Evra–Kaufman–Zémor product with good classical codes `[N^{2/3}, Θ(N^{2/3}), Θ(N^{2/3})]`
   multiplies `K` and `D_X` by `Θ(N^{2/3})` and keeps `D_Z`, giving `N' ≍ q⁵`, `K' ≍ q⁴`,
   `D' ≍ q³`, i.e. `K' ∈ Θ(N'^{4/5})` and `D' ∈ Ω(N'^{3/5})`.

So the review's claim follows from the source's argument, but not from `d ≥ γ |H|`: it needs the
one-sided bound linear in `|G|` and the distance balancing. Before balancing, the distance of the
code itself is `Θ(|H|)` (it is at most `|H|`, `CSSCode.distance_groupLiftedProduct_onePlus_le`),
which with `k ∈ Θ(n/|H|)` gives `kd = O(n)`; that is the statement recorded earlier for BE-16,
and it remains true of the unbalanced code.

This file formalizes the three steps:

* step 1 exactly as in the source (`le_hammingNorm_of_horizontal`);
* step 2 in the case where the quotient Tanner code has independent checks, where it is a
  statement about the stabilizer code (`le_zDistance_beCode_of_ker`);
* step 3 with the library's distance balancing (`DistanceBalancing.code`, applied to the balanced
  product complex `beComplex`), giving explicit bounds on `N`, `K`, `D`
  (`parameters_beBalanced`) and the exponents as polynomial inequalities
  (`scaling_beBalanced`: `K⁵ ≳ N⁴`, `K⁵ ≲ N⁴`, `D⁵ ≳ N³`) when `|G| ≍ |H|³` and the classical
  code has length `≍ |H|²`, dimension and distance proportional to its length.

**Scope restriction (BE-16, independent quotient checks):** steps 2 and 3 assume that the checks
of the quotient Tanner code are independent (`ker T(X/H)ᵀ = 0`); the source's subsystem
construction for the general case, and its claim (stated without proof) that distance balancing
respects the subsystem splitting, are not formalized. The expansion of the Cayley Tanner matrix
is a hypothesis (derived from a spectral bound in `BalancedProductExpansion.lean`; the Ramanujan
property of the LPS graphs is quoted), and the good classical codes and the sizes `|G| ≍ |H|³`
are hypotheses. Recorded in `docs/paper-gaps/breuckmann_eberhardt_errata.tex`, section BE-16.

## Main statements

* `BalancedProductCodes.le_hammingNorm_of_horizontal`: BE's Theorem `thm:distho`, case 1.
* `BalancedProductCodes.le_zDistance_beCode_of_ker`: `d_Z ≥ ⌈min(α/2, αβ/4) |J| |G|⌉`.
* `BalancedProductCodes.beComplex`, `beBalanced`: the balanced product complex and its
  distance-balanced code; `card_qubits_beBalanced`, `numLogical_beBalanced`,
  `le_xDistance_beBalanced`, `le_zDistance_beBalanced`.
* `BalancedProductCodes.parameters_beBalanced`, `BalancedProductCodes.scaling_beBalanced`.
-/

open Finset Matrix LiftedExpander LiftedExpanderBound BalancedLifted

namespace BalancedProductCodes

/-! ### Scaling arithmetic -/

section Scaling

/-- **Rate exponent, lower bound** (arXiv:2012.09271v3, `sec_explicit.tex`, Corollary
`cor:explicitfamily`, lines 9–11): if `N ≤ a g m`, `b g l ≤ K h`, `l ≥ ρ m`, `g ≍ h³` and
`m ≍ h²` with constant `A`, then `(bρ)⁵ N⁴ ≤ (aA²)⁴ (A²K)⁵`, i.e. `K ≳ N^{4/5}`. -/
theorem scaling_rate {N K g h m l a b ρ A : ℝ} (hh : 0 < h) (hA : 0 < A) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hρ : 0 ≤ ρ) (hg : 0 ≤ g) (hm : 0 ≤ m) (hN0 : 0 ≤ N)
    (hN : N ≤ a * (g * m)) (hKl : b * g * l ≤ K * h) (hl : ρ * m ≤ l)
    (hg1 : h ^ 3 ≤ A * g) (hm1 : h ^ 2 ≤ A * m) (hg2 : g ≤ A * h ^ 3) (hm2 : m ≤ A * h ^ 2) :
    (b * ρ) ^ 5 * N ^ 4 ≤ (a * A ^ 2) ^ 4 * (A ^ 2 * K) ^ 5 := by
  have hlo : h ^ 5 ≤ A ^ 2 * (g * m) := by
    calc h ^ 5 = h ^ 3 * h ^ 2 := by ring
      _ ≤ (A * g) * (A * m) := mul_le_mul hg1 hm1 (by positivity) (by positivity)
      _ = A ^ 2 * (g * m) := by ring
  have hhi : g * m ≤ A ^ 2 * h ^ 5 := by
    calc g * m ≤ (A * h ^ 3) * (A * h ^ 2) := mul_le_mul hg2 hm2 hm (by positivity)
      _ = A ^ 2 * h ^ 5 := by ring
  have h1 : b * ρ * (g * m) ≤ K * h := by
    calc b * ρ * (g * m) = b * g * (ρ * m) := by ring
      _ ≤ b * g * l := mul_le_mul_of_nonneg_left hl (by positivity)
      _ ≤ K * h := hKl
  have h2 : b * ρ * h ^ 4 ≤ A ^ 2 * K := by
    have : b * ρ * h ^ 5 ≤ A ^ 2 * (K * h) := by
      calc b * ρ * h ^ 5 ≤ b * ρ * (A ^ 2 * (g * m)) :=
            mul_le_mul_of_nonneg_left hlo (by positivity)
        _ = A ^ 2 * (b * ρ * (g * m)) := by ring
        _ ≤ A ^ 2 * (K * h) := mul_le_mul_of_nonneg_left h1 (by positivity)
    have h5 : b * ρ * h ^ 5 = (b * ρ * h ^ 4) * h := by ring
    have h6 : A ^ 2 * (K * h) = (A ^ 2 * K) * h := by ring
    rw [h5, h6] at this
    exact le_of_mul_le_mul_right this hh
  have hN' : N ≤ a * A ^ 2 * h ^ 5 := by
    calc N ≤ a * (g * m) := hN
      _ ≤ a * (A ^ 2 * h ^ 5) := mul_le_mul_of_nonneg_left hhi ha
      _ = a * A ^ 2 * h ^ 5 := by ring
  calc (b * ρ) ^ 5 * N ^ 4 ≤ (b * ρ) ^ 5 * (a * A ^ 2 * h ^ 5) ^ 4 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hN0 hN' 4) (by positivity)
    _ = (a * A ^ 2) ^ 4 * (b * ρ * h ^ 4) ^ 5 := by ring
    _ ≤ (a * A ^ 2) ^ 4 * (A ^ 2 * K) ^ 5 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h2 5) (by positivity)

/-- **Rate exponent, upper bound** (arXiv:2012.09271v3, Corollary `cor:explicitfamily`): if
`a g m ≤ N`, `K h ≤ a g l`, `l ≤ m`, `g ≍ h³` and `m ≍ h²` with constant `A`, then
`a⁴ K⁵ ≤ (aA²)⁵ (A²N)⁴`, i.e. `K ≲ N^{4/5}`. -/
theorem scaling_rate_upper {N K g h m l a A : ℝ} (hh : 0 < h) (hA : 0 < A) (ha : 0 ≤ a)
    (hg : 0 ≤ g) (hl0 : 0 ≤ l) (hK : 0 ≤ K)
    (hN : a * (g * m) ≤ N) (hKl : K * h ≤ a * g * l) (hl : l ≤ m)
    (hg1 : h ^ 3 ≤ A * g) (hm1 : h ^ 2 ≤ A * m) (hg2 : g ≤ A * h ^ 3) (hm2 : m ≤ A * h ^ 2) :
    a ^ 4 * K ^ 5 ≤ (a * A ^ 2) ^ 5 * (A ^ 2 * N) ^ 4 := by
  have hm : 0 ≤ m := hl0.trans hl
  have hlo : h ^ 5 ≤ A ^ 2 * (g * m) := by
    calc h ^ 5 = h ^ 3 * h ^ 2 := by ring
      _ ≤ (A * g) * (A * m) := mul_le_mul hg1 hm1 (by positivity) (by positivity)
      _ = A ^ 2 * (g * m) := by ring
  have hhi : g * m ≤ A ^ 2 * h ^ 5 := by
    calc g * m ≤ (A * h ^ 3) * (A * h ^ 2) := mul_le_mul hg2 hm2 hm (by positivity)
      _ = A ^ 2 * h ^ 5 := by ring
  have h2 : K ≤ a * A ^ 2 * h ^ 4 := by
    have : K * h ≤ (a * A ^ 2 * h ^ 4) * h := by
      calc K * h ≤ a * g * l := hKl
        _ ≤ a * g * m := mul_le_mul_of_nonneg_left hl (by positivity)
        _ = a * (g * m) := by ring
        _ ≤ a * (A ^ 2 * h ^ 5) := mul_le_mul_of_nonneg_left hhi ha
        _ = (a * A ^ 2 * h ^ 4) * h := by ring
    exact le_of_mul_le_mul_right this hh
  have hN' : a * h ^ 5 ≤ A ^ 2 * N := by
    calc a * h ^ 5 ≤ a * (A ^ 2 * (g * m)) := mul_le_mul_of_nonneg_left hlo ha
      _ = A ^ 2 * (a * (g * m)) := by ring
      _ ≤ A ^ 2 * N := mul_le_mul_of_nonneg_left hN (by positivity)
  calc a ^ 4 * K ^ 5 ≤ a ^ 4 * (a * A ^ 2 * h ^ 4) ^ 5 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hK h2 5) (by positivity)
    _ = (a * A ^ 2) ^ 5 * (a * h ^ 5) ^ 4 := by ring
    _ ≤ (a * A ^ 2) ^ 5 * (A ^ 2 * N) ^ 4 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hN' 4) (by positivity)

/-- **Distance exponent** (arXiv:2012.09271v3, Corollary `cor:explicitfamily`): if `N ≤ a g m`,
`D ≥ min(γ h d_c, c g)`, `d_c ≥ δ m`, `g ≍ h³` and `m ≍ h²` with constant `A`, then
`min(γδ, c)⁵ N³ ≤ (aA²)³ (AD)⁵`, i.e. `D ≳ N^{3/5}`. -/
theorem scaling_distance {N D g h m dc a γ δ c A : ℝ} (hh : 0 < h) (hA : 0 < A) (ha : 0 ≤ a)
    (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hc : 0 ≤ c) (hm : 0 ≤ m) (hN0 : 0 ≤ N)
    (hN : N ≤ a * (g * m)) (hD : min (γ * h * dc) (c * g) ≤ D) (hdc : δ * m ≤ dc)
    (hg1 : h ^ 3 ≤ A * g) (hm1 : h ^ 2 ≤ A * m) (hg2 : g ≤ A * h ^ 3) (hm2 : m ≤ A * h ^ 2) :
    min (γ * δ) c ^ 5 * N ^ 3 ≤ (a * A ^ 2) ^ 3 * (A * D) ^ 5 := by
  have hhi : g * m ≤ A ^ 2 * h ^ 5 := by
    calc g * m ≤ (A * h ^ 3) * (A * h ^ 2) := mul_le_mul hg2 hm2 hm (by positivity)
      _ = A ^ 2 * h ^ 5 := by ring
  set μ := min (γ * δ) c with hμ
  have hμ0 : 0 ≤ μ := le_min (by positivity) hc
  have h1 : μ * h ^ 3 ≤ A * (γ * h * dc) := by
    calc μ * h ^ 3 ≤ γ * δ * h ^ 3 := mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
      _ = γ * δ * h * h ^ 2 := by ring
      _ ≤ γ * δ * h * (A * m) := mul_le_mul_of_nonneg_left hm1 (by positivity)
      _ = A * (γ * h * (δ * m)) := by ring
      _ ≤ A * (γ * h * dc) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hdc (by positivity)) hA.le
  have h2 : μ * h ^ 3 ≤ A * (c * g) := by
    calc μ * h ^ 3 ≤ c * h ^ 3 := mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ ≤ c * (A * g) := mul_le_mul_of_nonneg_left hg1 hc
      _ = A * (c * g) := by ring
  have h3 : μ * h ^ 3 ≤ A * D := by
    calc μ * h ^ 3 ≤ A * min (γ * h * dc) (c * g) := by
          rw [mul_min_of_nonneg _ _ hA.le]; exact le_min h1 h2
      _ ≤ A * D := mul_le_mul_of_nonneg_left hD hA.le
  have hN' : N ≤ a * A ^ 2 * h ^ 5 := by
    calc N ≤ a * (g * m) := hN
      _ ≤ a * (A ^ 2 * h ^ 5) := mul_le_mul_of_nonneg_left hhi ha
      _ = a * A ^ 2 * h ^ 5 := by ring
  calc μ ^ 5 * N ^ 3 ≤ μ ^ 5 * (a * A ^ 2 * h ^ 5) ^ 3 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hN0 hN' 3) (by positivity)
    _ = (a * A ^ 2) ^ 3 * (μ * h ^ 3) ^ 5 := by ring
    _ ≤ (a * A ^ 2) ^ 3 * (A * D) ^ 5 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h3 5) (by positivity)

end Scaling

variable {G : Type} [Group G] [Fintype G] [DecidableEq G] {J : Type} [Fintype J] [DecidableEq J]
variable (H : Subgroup G) [DecidablePred (· ∈ H)]

omit [DecidableEq G] in
/-- `|G ⧸ H| |H| = |G|`. -/
theorem card_quotient_mul_card : Fintype.card (G ⧸ H) * Fintype.card H = Fintype.card G := by
  rw [← Fintype.card_prod]; exact Fintype.card_congr (cosetCoord H)

/-! ### Step 1: logicals with a nonzero horizontal part -/

/-- **Breuckmann–Eberhardt, Theorem `thm:distho`, case 1** (arXiv:2012.09271v3,
`sec_balancedproducts.tex`, lines 396–414; from Panteleev–Kalachev, arXiv:2012.04068v2,
Proposition 2, case 1; review §4.4, L584–585). Let `s` generate `H` and let the Tanner matrix
of the Cayley graph of `(G, t)` with local code `h` be `(α, β)`-expanding with `β > 0`. If
`z = (u, v)` satisfies the `X`-checks of `beCode` and its horizontal part is nonzero, i.e. the
image `u(1)` of `u` in the edges of the quotient graph `X/H` (the sum of `u` over each orbit of
`H`) is nonzero, then `|z| ≥ min(α/2, αβ/4) |X₁|`, `|X₁| = |J| |G|` the number of edges of the
Cayley graph. No further hypothesis on `z` is needed: such a `z` is never a stabilizer. -/
theorem le_hammingNorm_of_horizontal {r : ℕ} (t : J → G) (h : Matrix (Fin r) (J ⊕ J) F2)
    {s : H} (hs : ∀ g, g ∈ Subgroup.zpowers s) {α β : ℝ} (hβ : 0 < β)
    (hexp : IsExpanding (tannerMatrix (cayleyEdge t) h) α β)
    {z : (((G ⧸ H) × J) × Unit × H) ⊕ (((G ⧸ H) × Fin r) × Unit × H) → F2}
    (hz : z ∈ (beCode H t h s).C_X.dual)
    (hhor : ∃ e : (G ⧸ H) × J, ∑ g : H, z (Sum.inl (e, (), g)) ≠ 0) :
    min (α / 2) (α * β / 4) * (Fintype.card J * Fintype.card G) ≤ hammingNorm z := by
  obtain ⟨e, he⟩ := hhor
  have hexp' : IsExpanding (blockMatrix (tannerLift (quotEdge H t) (quotVoltage H t) h)) α β := by
    rw [blockMatrix_tannerLift_quot]
    exact hexp.submatrix_equiv _ _
  have hc := caseOne (isRtInvariant_blockMatrix _) hs hβ hexp'
    (blockMatrix_mulVec_of_mem_dual _ s hz) (j₀ := e) he
  have hN : (Fintype.card (((G ⧸ H) × J) × H) : ℝ) = Fintype.card J * Fintype.card G := by
    rw [← card_quotient_mul_card H]
    simp only [Fintype.card_prod]
    push_cast; ring
  rw [hN] at hc
  rw [hammingNorm_sum_blocks]
  push_cast
  have h0 : (0 : ℝ) ≤ Fintype.card J * Fintype.card G := by positivity
  have hu : (0 : ℝ) ≤ hammingNorm (fun p : ((G ⧸ H) × J) × H => z (Sum.inl (p.1, (), p.2))) :=
    Nat.cast_nonneg _
  have hv : (0 : ℝ) ≤
      hammingNorm (fun p : ((G ⧸ H) × Fin r) × H => z (Sum.inr (p.1, (), p.2))) :=
    Nat.cast_nonneg _
  rcases hc with hc | hc
  · have := mul_le_mul_of_nonneg_right (min_le_left (α / 2) (α * β / 4)) h0
    linarith
  · have := mul_le_mul_of_nonneg_right (min_le_right (α / 2) (α * β / 4)) h0
    linarith

/-! ### Step 2: independent quotient checks -/

/-- **`D_Z` linear in `|G|`** (arXiv:2012.09271v3, Corollary `cor:distanceboundssybsystemcode`,
`sec_balancedproducts.tex`, lines 435–457, bound on `D_Z`; review §4.4, L584–585). If `s`
generates `H`, the Cayley Tanner matrix is `(α, β)`-expanding with `β > 0` and the checks of the
Tanner code of the quotient graph `X/H` are independent (`ker T(X/H)ᵀ = 0`, so that there are no
vertical classes, §`sec:subsystemofourthing`, lines 391–392), then
`d_Z (beCode) ≥ ⌈min(α/2, αβ/4) |J| |G|⌉`.

**Scope restriction (BE-16, independent quotient checks):** the source treats dependent quotient
checks by passing to a subsystem code; see `docs/paper-gaps/breuckmann_eberhardt_errata.tex`. -/
theorem le_zDistance_beCode_of_ker {r : ℕ} (t : J → G) (h : Matrix (Fin r) (J ⊕ J) F2)
    {s : H} (hs : ∀ g, g ∈ Subgroup.zpowers s) {α β : ℝ} (hβ : 0 < β)
    (hexp : IsExpanding (tannerMatrix (cayleyEdge t) h) α β)
    (hker : ∀ y, (tannerMatrix (quotEdge H t) h)ᵀ *ᵥ y = 0 → y = 0) :
    (⌈min (α / 2) (α * β / 4) * (Fintype.card J * Fintype.card G)⌉₊ : ℕ∞) ≤
      (beCode H t h s).zDistance := by
  have hexp' : IsExpanding (blockMatrix (tannerLift (quotEdge H t) (quotVoltage H t) h)) α β := by
    rw [blockMatrix_tannerLift_quot]
    exact hexp.submatrix_equiv _ _
  have := CSSCode.le_zDistance_groupLiftedProduct_onePlus_of_ker_transpose
    (tannerLift (quotEdge H t) (quotVoltage H t) h) hs hβ hexp'
    (by rw [augMatrix_tannerLift]; exact hker)
  have hN : min (α / 2) (α * β / 4) * Fintype.card H * Fintype.card ((G ⧸ H) × J) =
      min (α / 2) (α * β / 4) * (Fintype.card J * Fintype.card G) := by
    rw [← card_quotient_mul_card H, Fintype.card_prod]
    push_cast; ring
  rw [hN] at this
  exact this

/-! ### Step 3: distance balancing -/

/-- The balanced product complex `C(X, L) ⊗_H C(C_ℓ)` of the Tanner code of the Cayley graph and
the cyclic repetition code (arXiv:2012.09271v3, §`sec:balancedproductcomplex`; review §4.4,
L575–585), whose code at degree `1` is `beCode` (`css_beComplex`). -/
noncomputable abbrev beComplex {r : ℕ} (t : J → G) (h : Matrix (Fin r) (J ⊕ J) F2) (s : H) :
    BasedComplex :=
  (actA (tannerLift (quotEdge H t) (quotVoltage H t) h)).balancedProduct
    (actB (fun (_ : Unit) (_ : Unit) => onePlus s))

/-- The code of `beComplex` at degree `1` is `beCode`, relabelled. -/
theorem css_beComplex {r : ℕ} (t : J → G) (h : Matrix (Fin r) (J ⊕ J) F2) (s : H) :
    (beComplex H t h s).css 0 = (beCode H t h s).reindex (E₁ _ _).symm :=
  beCode_eq_balancedProduct H t h s

/-- `beComplex` has `(|J| + r) |G|` cells in degree `1`. -/
theorem card_cell_one_beComplex {r : ℕ} (t : J → G) (h : Matrix (Fin r) (J ⊕ J) F2) (s : H) :
    Fintype.card ((beComplex H t h s).Cell 1) = (Fintype.card J + r) * Fintype.card G := by
  rw [← card_qubits_beCode H (J := J) (r := r)]
  exact Fintype.card_congr (E₁ _ _)

/-- `beComplex` has `r |G|` cells in degree `0`. -/
theorem card_cell_zero_beComplex {r : ℕ} (t : J → G) (h : Matrix (Fin r) (J ⊕ J) F2) (s : H) :
    Fintype.card ((beComplex H t h s).Cell 0) = r * Fintype.card G := by
  rw [show Fintype.card ((beComplex H t h s).Cell 0) = _ from Fintype.card_congr (E₀ _ _),
    ← card_quotient_mul_card H]
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  ring

/-- The `X`-distance of the code of `beComplex` is that of `beCode`. -/
theorem xDistance_css_beComplex {r : ℕ} (t : J → G) (h : Matrix (Fin r) (J ⊕ J) F2) (s : H) :
    ((beComplex H t h s).css 0).xDistance = (beCode H t h s).xDistance := by
  rw [css_beComplex]
  exact CSSCode.xDistance_reindex _ _

/-- The `Z`-distance of the code of `beComplex` is that of `beCode`. -/
theorem zDistance_css_beComplex {r : ℕ} (t : J → G) (h : Matrix (Fin r) (J ⊕ J) F2) (s : H) :
    ((beComplex H t h s).css 0).zDistance = (beCode H t h s).zDistance := by
  rw [css_beComplex]
  exact CSSCode.zDistance_reindex _ _

variable {R M : Type} [Fintype R] [Fintype M] [DecidableEq R] [DecidableEq M]

/-- **The distance-balanced Breuckmann–Eberhardt code** (arXiv:2012.09271v3, `sec_explicit.tex`,
Corollary `cor:explicitfamily`, lines 7–11; Evra–Kaufman–Zémor, arXiv:2004.07935): the
distance balancing (`DistanceBalancing.code`) of `beComplex` with a classical code `ker Hc`.

Error Correction Zoo: <https://errorcorrectionzoo.org/c/balanced_product> -/
noncomputable abbrev beBalanced {r : ℕ} (t : J → G) (h : Matrix (Fin r) (J ⊕ J) F2) (s : H)
    (Hc : Matrix R M F2) : CSSCode (DistanceBalancing.Qubit (beComplex H t h s) R M) :=
  DistanceBalancing.code (beComplex H t h s) Hc

omit [DecidableEq R] [DecidableEq M] in
/-- The balanced code has `N = (|J| + r) |G| |M| + r |G| |R|` qubits. -/
theorem card_qubits_beBalanced {r : ℕ} (t : J → G) (h : Matrix (Fin r) (J ⊕ J) F2) (s : H) :
    Fintype.card (DistanceBalancing.Qubit (beComplex H t h s) R M) =
      (Fintype.card J + r) * Fintype.card G * Fintype.card M +
        r * Fintype.card G * Fintype.card R := by
  rw [DistanceBalancing.card_qubits, card_cell_one_beComplex, card_cell_zero_beComplex]

/-- With independent classical checks the balanced code encodes `K = k l` qubits, `k` the number
of logical qubits of `beCode` and `l = dim ker Hc`. -/
theorem numLogical_beBalanced {r : ℕ} (t : J → G) (h : Matrix (Fin r) (J ⊕ J) F2) (s : H)
    {Hc : Matrix R M F2} (hHc : Hc.rank = Fintype.card R) :
    (beBalanced H t h s Hc).toStabCode.numLogical =
      (beCode H t h s).toStabCode.numLogical * Module.finrank F2 (LinearCode.ofCheck Hc) := by
  rw [DistanceBalancing.numLogical_code_of_rank hHc, css_beComplex]
  congr 1
  exact CSSCode.numLogical_reindex _ _

/-- **`D_X` of the balanced code** (arXiv:2012.09271v3, Corollary `cor:explicitfamily`): the
`X`-distance `≥ ⌈γ |H|⌉` of `beCode` (`le_distance_beCode`) is multiplied by the distance `d_c`
of the classical code. -/
theorem le_xDistance_beBalanced {r : ℕ} (t : J → G) (h : Matrix (Fin r) (J ⊕ J) F2)
    {s : H} (hs : ∀ g, g ∈ Subgroup.zpowers s) {α β : ℝ} {w : ℕ} (hα : 0 < α) (hβ : 0 < β)
    (hrow : (tannerMatrix (cayleyEdge t) h).RowWeightLe w)
    (hcol : (tannerMatrix (cayleyEdge t) h).ColWeightLe w)
    (hexp : IsExpanding (tannerMatrix (cayleyEdge t) h) α β)
    (hexpT : IsExpanding (tannerMatrix (cayleyEdge t) h)ᵀ α β)
    {Hc : Matrix R M F2} (hHc : Hc.rank = Fintype.card R) {dc : ℕ}
    (hdc : ∀ v, Hc *ᵥ v = 0 → v ≠ 0 → dc ≤ hammingNorm v) :
    ((⌈min (min (α / 2) (α * β / 4)) (α * min β 1 / (4 * w)) * Fintype.card H⌉₊ * dc : ℕ) :
        ℕ∞) ≤ (beBalanced H t h s Hc).xDistance := by
  refine DistanceBalancing.le_xDistance_code hHc ?_ hdc
  rw [xDistance_css_beComplex]
  refine (le_distance_beCode H t h hs hα hβ hrow hcol hexp hexpT).trans ?_
  rw [CSSCode.distance_toStabCode]
  exact min_le_left _ _

/-- **`D_Z` of the balanced code** (arXiv:2012.09271v3, Corollary `cor:explicitfamily`): with
independent classical checks distance balancing keeps the `Z`-distance
`≥ ⌈min(α/2, αβ/4) |J| |G|⌉` of `le_zDistance_beCode_of_ker`.

**Scope restriction (BE-16, independent quotient checks):** as for
`le_zDistance_beCode_of_ker`; see `docs/paper-gaps/breuckmann_eberhardt_errata.tex`. -/
theorem le_zDistance_beBalanced {r : ℕ} (t : J → G) (h : Matrix (Fin r) (J ⊕ J) F2)
    {s : H} (hs : ∀ g, g ∈ Subgroup.zpowers s) {α β : ℝ} (hβ : 0 < β)
    (hexp : IsExpanding (tannerMatrix (cayleyEdge t) h) α β)
    (hker : ∀ y, (tannerMatrix (quotEdge H t) h)ᵀ *ᵥ y = 0 → y = 0)
    {Hc : Matrix R M F2} (hHc : Hc.rank = Fintype.card R) :
    (⌈min (α / 2) (α * β / 4) * (Fintype.card J * Fintype.card G)⌉₊ : ℕ∞) ≤
      (beBalanced H t h s Hc).zDistance := by
  refine CSSCode.le_zDistance_iff.2 (DistanceBalancing.zDistGE_code hHc ?_)
  rw [← CSSCode.le_zDistance_iff, zDistance_css_beComplex]
  exact le_zDistance_beCode_of_ker H t h hs hβ hexp hker

/-- **Parameters of the distance-balanced Breuckmann–Eberhardt codes** (arXiv:2012.09271v3,
`sec_explicit.tex`, Theorem `thm:explicitfamily` and Corollary `cor:explicitfamily`, lines 3–11;
review §4.4, L584–585). Let `s` generate `H`, let the Cayley Tanner matrix `T` have row and column
weights at most `w` and `T`, `Tᵀ` be `(α, β)`-expanding with `α, β > 0`, let the quotient Tanner
code have independent checks, and let the classical code `ker Hc` have independent checks and
distance at least `d_c`. With `k` the number of logical qubits of `beCode` and `l = dim ker Hc`,
the balanced code has

* `N = (|J| + r) |G| |M| + r |G| |R|` qubits,
* `K = k l` logical qubits with `(|J| − r) |G| l ≤ K |H| ≤ (|J| + r) |G| l`,
* distance at least `min(⌈γ |H|⌉ d_c, ⌈min(α/2, αβ/4) |J| |G|⌉)`,
  `γ = min(α/2, αβ/4, α min(β, 1)/(4w))`.

**Scope restriction (BE-16, independent quotient checks):** see the module docstring and
`docs/paper-gaps/breuckmann_eberhardt_errata.tex`. -/
theorem parameters_beBalanced {r : ℕ} (t : J → G) (h : Matrix (Fin r) (J ⊕ J) F2)
    {s : H} (hs : ∀ g, g ∈ Subgroup.zpowers s) {α β : ℝ} {w : ℕ} (hα : 0 < α) (hβ : 0 < β)
    (hrow : (tannerMatrix (cayleyEdge t) h).RowWeightLe w)
    (hcol : (tannerMatrix (cayleyEdge t) h).ColWeightLe w)
    (hexp : IsExpanding (tannerMatrix (cayleyEdge t) h) α β)
    (hexpT : IsExpanding (tannerMatrix (cayleyEdge t) h)ᵀ α β)
    (hker : ∀ y, (tannerMatrix (quotEdge H t) h)ᵀ *ᵥ y = 0 → y = 0)
    {Hc : Matrix R M F2} (hHc : Hc.rank = Fintype.card R) {dc : ℕ}
    (hdc : ∀ v, Hc *ᵥ v = 0 → v ≠ 0 → dc ≤ hammingNorm v) :
    Fintype.card (DistanceBalancing.Qubit (beComplex H t h s) R M) =
        (Fintype.card J + r) * Fintype.card G * Fintype.card M +
          r * Fintype.card G * Fintype.card R ∧
      (Fintype.card J - r) * Fintype.card G * Module.finrank F2 (LinearCode.ofCheck Hc) ≤
        (beBalanced H t h s Hc).toStabCode.numLogical * Fintype.card H ∧
      (beBalanced H t h s Hc).toStabCode.numLogical * Fintype.card H ≤
        (Fintype.card J + r) * Fintype.card G * Module.finrank F2 (LinearCode.ofCheck Hc) ∧
      ((min (⌈min (min (α / 2) (α * β / 4)) (α * min β 1 / (4 * w)) * Fintype.card H⌉₊ * dc)
          ⌈min (α / 2) (α * β / 4) * (Fintype.card J * Fintype.card G)⌉₊ : ℕ) : ℕ∞) ≤
        (beBalanced H t h s Hc).toStabCode.distance := by
  refine ⟨card_qubits_beBalanced H t h s, ?_, ?_, ?_⟩
  · rw [numLogical_beBalanced H t h s hHc]
    have := card_sub_mul_card_le_numLogical_beCode H t h hs
    calc (Fintype.card J - r) * Fintype.card G * Module.finrank F2 (LinearCode.ofCheck Hc)
        ≤ (beCode H t h s).toStabCode.numLogical * Fintype.card H *
            Module.finrank F2 (LinearCode.ofCheck Hc) := Nat.mul_le_mul_right _ this
      _ = _ := by ring
  · rw [numLogical_beBalanced H t h s hHc]
    have := numLogical_beCode_mul_card_le H t h hs
    calc (beCode H t h s).toStabCode.numLogical * Module.finrank F2 (LinearCode.ofCheck Hc) *
          Fintype.card H
        = (beCode H t h s).toStabCode.numLogical * Fintype.card H *
            Module.finrank F2 (LinearCode.ofCheck Hc) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ this
  · rw [CSSCode.distance_toStabCode]
    exact le_min ((Nat.cast_le.2 (min_le_left _ _)).trans
        (le_xDistance_beBalanced H t h hs hα hβ hrow hcol hexp hexpT hHc hdc))
      ((Nat.cast_le.2 (min_le_right _ _)).trans
        (le_zDistance_beBalanced H t h hs hβ hexp hker hHc))

/-- **`K ∈ Θ(N^{4/5})` and `D ∈ Ω(N^{3/5})`** (arXiv:2012.09271v3, `sec_explicit.tex`,
Corollary `cor:explicitfamily`, lines 9–11; review §4.4, L584–585), as explicit inequalities.
Under the hypotheses of `parameters_beBalanced`, suppose the sizes are those of the source's
family up to a constant `A > 0`: `|H|³ ≍ |G|` (for `G = PGL(2, q)` and `H` its unipotent
subgroup, `|G| = q(q² − 1)`, `|H| = q`, so `A = 2` works for `q ≥ 2`) and `|H|² ≍ |M|` (the
classical codes of length `N^{2/3}` of the source), and the classical code has
`l ≥ ρ |M|`, `d_c ≥ δ |M|`. Then, with `N`, `K` the numbers of physical and logical qubits of
the balanced code and `D₀ = min(⌈γ |H|⌉ d_c, ⌈min(α/2, αβ/4) |J| |G|⌉) ≤ D` its distance bound,

* `((|J| − r)ρ)⁵ N⁴ ≤ ((|J| + 2r)A²)⁴ (A²K)⁵`,
* `(|J| + r)⁴ K⁵ ≤ ((|J| + r)A²)⁵ (A²N)⁴`,
* `min(γδ, min(α/2, αβ/4)|J|)⁵ N³ ≤ ((|J| + 2r)A²)³ (A D₀)⁵`.

So `K ≍ N^{4/5}` and `D ≥ D₀ ≳ N^{3/5}` when `|J| > r` and the constants are positive.

**Scope restriction (BE-16, independent quotient checks):** see the module docstring and
`docs/paper-gaps/breuckmann_eberhardt_errata.tex`. -/
theorem scaling_beBalanced {r : ℕ} (t : J → G) (h : Matrix (Fin r) (J ⊕ J) F2)
    {s : H} (hs : ∀ g, g ∈ Subgroup.zpowers s) {α β : ℝ} {w : ℕ} (hα : 0 < α) (hβ : 0 < β)
    (hrow : (tannerMatrix (cayleyEdge t) h).RowWeightLe w)
    (hcol : (tannerMatrix (cayleyEdge t) h).ColWeightLe w)
    (hexp : IsExpanding (tannerMatrix (cayleyEdge t) h) α β)
    (hexpT : IsExpanding (tannerMatrix (cayleyEdge t) h)ᵀ α β)
    (hker : ∀ y, (tannerMatrix (quotEdge H t) h)ᵀ *ᵥ y = 0 → y = 0)
    {Hc : Matrix R M F2} (hHc : Hc.rank = Fintype.card R) {dc : ℕ}
    (hdc : ∀ v, Hc *ᵥ v = 0 → v ≠ 0 → dc ≤ hammingNorm v) {ρ δ A : ℝ} (hA : 0 < A)
    (hρ : 0 ≤ ρ) (hδ : 0 ≤ δ)
    (hl : ρ * Fintype.card M ≤ Module.finrank F2 (LinearCode.ofCheck Hc))
    (hdcm : δ * Fintype.card M ≤ dc)
    (hg1 : (Fintype.card H : ℝ) ^ 3 ≤ A * Fintype.card G)
    (hg2 : (Fintype.card G : ℝ) ≤ A * Fintype.card H ^ 3)
    (hm1 : (Fintype.card H : ℝ) ^ 2 ≤ A * Fintype.card M)
    (hm2 : (Fintype.card M : ℝ) ≤ A * Fintype.card H ^ 2) :
    let N : ℝ := Fintype.card (DistanceBalancing.Qubit (beComplex H t h s) R M)
    let K : ℝ := (beBalanced H t h s Hc).toStabCode.numLogical
    let γ : ℝ := min (min (α / 2) (α * β / 4)) (α * min β 1 / (4 * w))
    let c : ℝ := min (α / 2) (α * β / 4)
    let D₀ : ℕ := min (⌈γ * Fintype.card H⌉₊ * dc) ⌈c * (Fintype.card J * Fintype.card G)⌉₊
    (D₀ : ℕ∞) ≤ (beBalanced H t h s Hc).toStabCode.distance ∧
      (((Fintype.card J - r : ℕ) : ℝ) * ρ) ^ 5 * N ^ 4 ≤
        (((Fintype.card J + 2 * r : ℕ) : ℝ) * A ^ 2) ^ 4 * (A ^ 2 * K) ^ 5 ∧
      ((Fintype.card J + r : ℕ) : ℝ) ^ 4 * K ^ 5 ≤
        (((Fintype.card J + r : ℕ) : ℝ) * A ^ 2) ^ 5 * (A ^ 2 * N) ^ 4 ∧
      min (γ * δ) (c * Fintype.card J) ^ 5 * N ^ 3 ≤
        (((Fintype.card J + 2 * r : ℕ) : ℝ) * A ^ 2) ^ 3 * (A * D₀) ^ 5 := by
  intro N K γ c D₀
  obtain ⟨hNeq, hKlo, hKhi, hD⟩ :=
    parameters_beBalanced H t h hs hα hβ hrow hcol hexp hexpT hker hHc hdc
  have hhpos : (0 : ℝ) < Fintype.card H := by exact_mod_cast Fintype.card_pos
  have hR : Fintype.card R ≤ Fintype.card M := hHc ▸ Matrix.rank_le_card_width Hc
  have hlm : Module.finrank F2 (LinearCode.ofCheck Hc) ≤ Fintype.card M := by
    have := Submodule.finrank_le (LinearCode.ofCheck Hc)
    rwa [Module.finrank_fintype_fun_eq_card] at this
  have hNle : N ≤ ((Fintype.card J + 2 * r : ℕ) : ℝ) *
      ((Fintype.card G : ℝ) * Fintype.card M) := by
    have : Fintype.card (DistanceBalancing.Qubit (beComplex H t h s) R M) ≤
        (Fintype.card J + 2 * r) * (Fintype.card G * Fintype.card M) := by
      rw [hNeq]
      have := Nat.mul_le_mul_left (r * Fintype.card G) hR
      calc (Fintype.card J + r) * Fintype.card G * Fintype.card M +
            r * Fintype.card G * Fintype.card R
          ≤ (Fintype.card J + r) * Fintype.card G * Fintype.card M +
            r * Fintype.card G * Fintype.card M := Nat.add_le_add_left this _
        _ = _ := by ring
    change ((Fintype.card (DistanceBalancing.Qubit (beComplex H t h s) R M) : ℕ) : ℝ) ≤ _
    exact_mod_cast this
  have hNge : ((Fintype.card J + r : ℕ) : ℝ) * ((Fintype.card G : ℝ) * Fintype.card M) ≤ N := by
    have : (Fintype.card J + r) * (Fintype.card G * Fintype.card M) ≤
        Fintype.card (DistanceBalancing.Qubit (beComplex H t h s) R M) := by
      rw [hNeq, ← mul_assoc]
      exact Nat.le_add_right _ _
    change _ ≤ ((Fintype.card (DistanceBalancing.Qubit (beComplex H t h s) R M) : ℕ) : ℝ)
    exact_mod_cast this
  have hγ0 : 0 ≤ γ := le_min (le_min (by positivity) (by positivity))
    (div_nonneg (mul_nonneg hα.le (le_min hβ.le zero_le_one)) (by positivity))
  have hc0 : 0 ≤ c := le_min (by positivity) (by positivity)
  refine ⟨hD, ?_, ?_, ?_⟩
  · refine scaling_rate (K := K) hhpos hA (by positivity) (by positivity) hρ (by positivity)
      (by positivity) (by positivity) hNle ?_ hl hg1 hm1 hg2 hm2
    change _ ≤ (((beBalanced H t h s Hc).toStabCode.numLogical : ℕ) : ℝ) * _
    exact_mod_cast hKlo
  · refine scaling_rate_upper (K := K)
      (l := (Module.finrank F2 (LinearCode.ofCheck Hc) : ℝ)) hhpos hA (by positivity)
      (by positivity) (by positivity) (by positivity) hNge ?_ (by exact_mod_cast hlm) hg1 hm1
      hg2 hm2
    change (((beBalanced H t h s Hc).toStabCode.numLogical : ℕ) : ℝ) * _ ≤ _
    exact_mod_cast hKhi
  · refine scaling_distance (dc := (dc : ℝ)) (g := (Fintype.card G : ℝ)) hhpos hA
      (by positivity) hγ0 hδ (by positivity) (by positivity) (by positivity) hNle ?_ hdcm hg1
      hm1 hg2 hm2
    simp only [D₀, Nat.cast_min, Nat.cast_mul]
    refine min_le_min ?_ ?_
    · exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Nat.cast_nonneg _)
    · calc c * Fintype.card J * Fintype.card G = c * (Fintype.card J * Fintype.card G) := by ring
        _ ≤ _ := Nat.le_ceil _

end BalancedProductCodes
