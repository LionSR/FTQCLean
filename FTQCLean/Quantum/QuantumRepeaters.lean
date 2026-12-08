/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.EntanglementDistillation
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
# Nested quantum repeaters and entanglement routing

Gottesman's Chapter 18 (titled only in the 2026 draft) and Section 18.2 explain why a chain of
noisy Bell pairs cannot simply be swapped together: the Werner parameters `(4F - 1)/3` multiply
under swapping (`Repeater.swapFidelity_werner_param`), so the fidelity of `L` swapped segments
decays exponentially to `1/4` (`Repeater.chainFidelity_eq`). The quantum repeater of
Briegel–Dür–Cirac–Zoller interleaves swapping with purification in a *nested* protocol: over
`L = 2^n` elementary segments, at nesting level `j` two neighbouring pairs spanning `2^j`
segments are swapped into one pair spanning `2^{j+1}` segments, and this pair is purified by `r`
rounds of the recurrence protocol of Bennett et al. (BBPSSW) before going to the next level.

This file formalizes the protocol on Werner pairs (as in BDCZ, the pairs are depolarized to
Werner form after each step) and proves its two characteristic properties.

**Fidelity.** The fidelity at level `j + 1` is `F_{j+1} = P^r(F_j² + (1 - F_j)²/3)`, with `P` the
BBPSSW map (`Repeater.nestedFidelity`, `Repeater.nestedLabel_eq_werner`). The swapping map
`F ↦ F² + (1 - F)²/3` and `P` are monotone on `[1/4, 1]`, and the iterates of `P` converge to `1`
above `1/2`. Hence if the elementary fidelity `F₀` satisfies `F₀² + (1 - F₀)²/3 > 1/2`, that is
`F₀ > (1 + √3)/4 ≈ 0.683`, some fixed number `r` of purification rounds per level keeps the
fidelity at least `F₀` at **every** nesting level, independently of the distance
(`Repeater.nested_repeater_fidelity`); without purification (`r = 0`) the nested protocol
reproduces the exponential decay of the plain chain (`Repeater.nestedFidelity_zero_rounds`).

**Resources.** A round of the recurrence protocol consumes two pairs and succeeds with
probability `D(F) = F² + 2F(1 - F)/3 + 5((1 - F)/3)²`, which is at least `1/2` for every `F`
(`Repeater.half_le_bbpsswSucc`), so one purified pair costs on average `2/D ≤ 4` input pairs per
round. The expected number of elementary pairs per end-to-end pair over `L = 2^n` segments is
therefore at most `(2 · 4^r)^n = L^{2r+1}` (`Repeater.expectedPairs_le`): **polynomial in the
distance**, with an exponent that does not depend on it (`Repeater.nested_repeater`). In
general, a nested scheme consuming `M` pairs of each level per pair of the next uses
`M^n = L^{log₂ M}` elementary pairs (`Repeater.pow_eq_rpow_logb`), the scaling `L^{log₂ M}` of
BDCZ.

**Routing.** On a network graph whose edges carry Werner pairs of fidelities `F_e`, swapping
along a walk from `u` to `v` produces an end-to-end Werner pair whose Werner parameter is the
product of those of the edges (`Repeater.wernerParam_walkFidelity`, `Repeater.walkLabel_eq`);
in Hilbert space the Bell labels of the swapped pairs and of the Bell outcomes add up
(`Repeater.exists_routeSwap_eq`). The best route is therefore a shortest path for the edge
lengths `-log((4F_e - 1)/3)` (`Repeater.walkFidelity_le_walkFidelity_iff`), and removing loops
never lowers the fidelity (`Repeater.walkFidelity_le_walkFidelity_bypass`).

## Main definitions

* `Repeater.wernerParam F = (4F - 1)/3`.
* `Repeater.bbpsswSucc F`: the success probability of a BBPSSW round on Werner pairs.
* `Repeater.levelMap r F`, `Repeater.nestedFidelity F₀ r n`: one nesting level and the fidelity
  after `n` levels; `Repeater.purifyLabel`, `Repeater.nestedLabel`: the same protocol on Bell
  label distributions.
* `Repeater.levelCost`, `Repeater.expectedPairs`: the expected number of elementary pairs.
* `Repeater.walkFidelity F p`, `Repeater.walkLabel F p`, `Repeater.routingCost F p`: routing
  along a walk of a graph; `Repeater.routeSwap`: swapping along a chain of Bell pairs in
  Hilbert space.

## Main statements

* `Repeater.bbpsswMap_mono`, `Repeater.swapFidelity_self_mono`: monotonicity on `[1/4, 1]`.
* `Repeater.nestedLabel_eq_werner`: the protocol on label distributions follows the fidelity
  recursion.
* `Repeater.nestedFidelity_zero_rounds`: without purification, `1/4 + (3/4) w^{2^n}`.
* `Repeater.le_nestedFidelity`, `Repeater.exists_le_levelMap`,
  `Repeater.nested_repeater_fidelity`: the fidelity stays bounded below at every level.
* `Repeater.half_lt_swapFidelity_self_iff`: the threshold `F₀ > (1 + √3)/4`.
* `Repeater.expectedPairs_le`, `Repeater.nested_repeater`: polynomial resources `L^{2r+1}`.
* `Repeater.walkFidelity_append`, `Repeater.walkFidelity_eq_chainFidelity`,
  `Repeater.walkFidelity_le_of_mem_edges`: routing fidelities.
* `Repeater.walkFidelity_le_walkFidelity_iff`: routing is a shortest-path problem.
* `Repeater.walkFidelity_le_walkFidelity_bypass`: loops never help.
* `Repeater.exists_routeSwap_eq`: swapping along a chain of Bell pairs in Hilbert space.

Sources: H.-J. Briegel, W. Dür, J. I. Cirac, P. Zoller, *Quantum repeaters: the role of
imperfect local operations in quantum communication*, Phys. Rev. Lett. 81 (1998) 5932;
W. Dür, H.-J. Briegel, J. I. Cirac, P. Zoller, *Quantum repeaters based on entanglement
purification*, Phys. Rev. A 59 (1999) 169; C. H. Bennett, G. Brassard, S. Popescu,
B. Schumacher, J. A. Smolin, W. K. Wootters, *Purification of noisy entanglement and faithful
teleportation via noisy channels*, Phys. Rev. Lett. 76 (1996) 722; S. Pirandola, *End-to-end
capacities of a quantum communication network*, Commun. Phys. 2 (2019) 51, and M. Pant et al.,
*Routing entanglement in the quantum internet*, npj Quantum Inf. 5 (2019) 25, for routing;
D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft), Section 18.2
and Chapter 18.
-/

open Finset

namespace Repeater

open StabCode Recurrence

/-! ### Werner parameters and the BBPSSW round -/

section Maps

/-- The Werner parameter `(4F - 1)/3` of a Werner pair of fidelity `F`: the weight of `|Φ⁺⟩`
in the decomposition `w |Φ⁺⟩⟨Φ⁺| + (1 - w) 1/4`. -/
noncomputable def wernerParam (F : ℝ) : ℝ :=
  (4 * F - 1) / 3

theorem eq_wernerParam (F : ℝ) : F = 1 / 4 + 3 / 4 * wernerParam F := by
  unfold wernerParam
  ring

theorem wernerParam_injective : Function.Injective wernerParam := fun a b h => by
  rw [eq_wernerParam a, eq_wernerParam b, h]

/-- Swapping multiplies Werner parameters. -/
theorem wernerParam_swapFidelity (F₁ F₂ : ℝ) :
    wernerParam (swapFidelity F₁ F₂) = wernerParam F₁ * wernerParam F₂ :=
  swapFidelity_werner_param F₁ F₂

theorem wernerParam_one : wernerParam 1 = 1 := by norm_num [wernerParam]

theorem swapFidelity_one_left (F : ℝ) : swapFidelity 1 F = F := by
  unfold swapFidelity
  ring

/-- The success probability `D(F) = F² + 2F(1 - F)/3 + 5((1 - F)/3)²` of one round of the
recurrence protocol on two Werner pairs of fidelity `F` (`Recurrence.sum_recurrenceOut_werner`). -/
noncomputable def bbpsswSucc (F : ℝ) : ℝ :=
  F ^ 2 + 2 * F * (1 - F) / 3 + 5 * ((1 - F) / 3) ^ 2

theorem bbpsswSucc_eq_sum (F : ℝ) :
    bbpsswSucc F = ∑ a, recurrenceOut (werner F) (werner F) a :=
  (sum_recurrenceOut_werner F).symm

/-- **A recurrence round succeeds with probability at least one half**, for every Werner input:
`D(F) - 1/2 = (4F - 1)²/18`. -/
theorem half_le_bbpsswSucc (F : ℝ) : 1 / 2 ≤ bbpsswSucc F := by
  have h : bbpsswSucc F - 1 / 2 = (4 * F - 1) ^ 2 / 18 := by
    unfold bbpsswSucc
    ring
  nlinarith [sq_nonneg (4 * F - 1)]

theorem bbpsswSucc_pos (F : ℝ) : 0 < bbpsswSucc F :=
  lt_of_lt_of_le (by norm_num) (half_le_bbpsswSucc F)

theorem bbpsswMap_eq_div_succ (F : ℝ) :
    bbpsswMap F = (F ^ 2 + ((1 - F) / 3) ^ 2) / bbpsswSucc F :=
  rfl

/-- **The BBPSSW map is monotone on `[1/4, 1]`**: cross-multiplied,
`N(b) D(a) - N(a) D(b) = (b - a)(42(a + b) - 24ab - 6)/81 ≥ 0`. -/
theorem bbpsswMap_mono {a b : ℝ} (ha : 1 / 4 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    bbpsswMap a ≤ bbpsswMap b := by
  rw [bbpsswMap_eq_div_succ, bbpsswMap_eq_div_succ,
    div_le_div_iff₀ (bbpsswSucc_pos a) (bbpsswSucc_pos b)]
  have key : (b ^ 2 + ((1 - b) / 3) ^ 2) * bbpsswSucc a -
      (a ^ 2 + ((1 - a) / 3) ^ 2) * bbpsswSucc b =
        (b - a) * (42 * (a + b) - 24 * a * b - 6) / 81 := by
    unfold bbpsswSucc
    ring
  have h1 : 0 ≤ 42 * (a + b) - 24 * a * b - 6 := by nlinarith
  have h2 : 0 ≤ (b - a) * (42 * (a + b) - 24 * a * b - 6) / 81 :=
    div_nonneg (mul_nonneg (by linarith) h1) (by norm_num)
  linarith

theorem bbpsswMap_quarter : bbpsswMap (1 / 4) = 1 / 4 := by
  norm_num [bbpsswMap]

theorem bbpsswMap_one : bbpsswMap 1 = 1 := by
  norm_num [bbpsswMap]

/-- The BBPSSW map sends `[1/4, 1]` into itself. -/
theorem bbpsswMap_mem {F : ℝ} (h0 : 1 / 4 ≤ F) (h1 : F ≤ 1) :
    1 / 4 ≤ bbpsswMap F ∧ bbpsswMap F ≤ 1 :=
  ⟨bbpsswMap_quarter ▸ bbpsswMap_mono le_rfl h0 h1,
    bbpsswMap_le_one (by linarith) h1⟩

theorem iterate_bbpsswMap_mem (r : ℕ) {F : ℝ} (h0 : 1 / 4 ≤ F) (h1 : F ≤ 1) :
    1 / 4 ≤ bbpsswMap^[r] F ∧ bbpsswMap^[r] F ≤ 1 := by
  induction r with
  | zero => exact ⟨h0, h1⟩
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    exact bbpsswMap_mem ih.1 ih.2

theorem iterate_bbpsswMap_mono (r : ℕ) {a b : ℝ} (ha : 1 / 4 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    bbpsswMap^[r] a ≤ bbpsswMap^[r] b := by
  induction r with
  | zero => exact hab
  | succ r ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact bbpsswMap_mono (iterate_bbpsswMap_mem r ha (hab.trans hb)).1 ih
      (iterate_bbpsswMap_mem r (ha.trans hab) hb).2

/-- Swapping two pairs of fidelity `F`: `F² + (1 - F)²/3`. -/
theorem swapFidelity_self (F : ℝ) : swapFidelity F F = F ^ 2 + (1 - F) ^ 2 / 3 := by
  unfold swapFidelity
  ring

/-- Swapping two equal pairs is monotone on `[1/4, 1]`. -/
theorem swapFidelity_self_mono {a b : ℝ} (ha : 1 / 4 ≤ a) (hab : a ≤ b) :
    swapFidelity a a ≤ swapFidelity b b := by
  rw [swapFidelity_self, swapFidelity_self]
  nlinarith

theorem swapFidelity_self_mem {F : ℝ} (h0 : 1 / 4 ≤ F) (h1 : F ≤ 1) :
    1 / 4 ≤ swapFidelity F F ∧ swapFidelity F F ≤ 1 := by
  rw [swapFidelity_self]
  constructor <;> nlinarith

/-- **The repeater threshold.** For `F ≥ 0`, swapping two pairs of fidelity `F` gives a pair
above the purification threshold `1/2` exactly when `F > (1 + √3)/4 ≈ 0.683`. -/
theorem half_lt_swapFidelity_self_iff {F : ℝ} (h0 : 0 ≤ F) :
    1 / 2 < swapFidelity F F ↔ (1 + Real.sqrt 3) / 4 < F := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have key : swapFidelity F F - 1 / 2 =
      8 / 6 * (F - (1 + Real.sqrt 3) / 4) * (F - (1 - Real.sqrt 3) / 4) := by
    rw [swapFidelity_self]
    nlinarith
  have hpos : 0 < F - (1 - Real.sqrt 3) / 4 := by
    have : 1 < Real.sqrt 3 := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  constructor
  · intro h
    by_contra hF
    push Not at hF
    have : 8 / 6 * (F - (1 + Real.sqrt 3) / 4) * (F - (1 - Real.sqrt 3) / 4) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by nlinarith) hpos.le
    linarith
  · intro h
    have : 0 < 8 / 6 * (F - (1 + Real.sqrt 3) / 4) * (F - (1 - Real.sqrt 3) / 4) :=
      mul_pos (by nlinarith) hpos
    linarith

end Maps

/-! ### The nested protocol -/

section Nested

/-- One nesting level of the repeater: swap two pairs of fidelity `F` (spanning `2^j` segments
each) and purify the result by `r` rounds of the BBPSSW recurrence protocol. -/
noncomputable def levelMap (r : ℕ) (F : ℝ) : ℝ :=
  bbpsswMap^[r] (swapFidelity F F)

/-- The fidelity of the pairs at nesting level `n` (spanning `2^n` elementary segments) of the
nested repeater with elementary fidelity `F₀` and `r` purification rounds per level. -/
noncomputable def nestedFidelity (F₀ : ℝ) (r : ℕ) : ℕ → ℝ
  | 0 => F₀
  | n + 1 => levelMap r (nestedFidelity F₀ r n)

/-- **The fidelity recursion of the nested repeater**:
`F_{n+1} = P^r(F_n² + (1 - F_n)²/3)`. -/
theorem nestedFidelity_succ (F₀ : ℝ) (r n : ℕ) :
    nestedFidelity F₀ r (n + 1) =
      bbpsswMap^[r] (nestedFidelity F₀ r n ^ 2 + (1 - nestedFidelity F₀ r n) ^ 2 / 3) := by
  rw [nestedFidelity, levelMap, swapFidelity_self]

/-- The kept pair after a round of the recurrence protocol, conditioned on success and
depolarized back to Werner form (Bennett et al. 1996; Briegel et al. 1998): the twirl keeps the
weight of `|Φ⁺⟩`. -/
noncomputable def purifyLabel (p : F2 × F2 → ℝ) : F2 × F2 → ℝ :=
  werner (recurrenceOut p p 0 / ∑ a, recurrenceOut p p a)

theorem purifyLabel_werner (F : ℝ) : purifyLabel (werner F) = werner (bbpsswMap F) := by
  rw [purifyLabel, ← bbpsswMap_eq]

theorem iterate_purifyLabel_werner (r : ℕ) (F : ℝ) :
    purifyLabel^[r] (werner F) = werner (bbpsswMap^[r] F) := by
  induction r with
  | zero => rfl
  | succ r ih => rw [Function.iterate_succ_apply', ih, purifyLabel_werner,
      Function.iterate_succ_apply']

/-- The Bell-label distribution of the pairs at nesting level `n`: swap two pairs of the
previous level (the labels add, `Repeater.swapConv`) and purify `r` times. -/
noncomputable def nestedLabel (F₀ : ℝ) (r : ℕ) : ℕ → F2 × F2 → ℝ
  | 0 => werner F₀
  | n + 1 => purifyLabel^[r] (swapConv (nestedLabel F₀ r n) (nestedLabel F₀ r n))

/-- **The nested protocol follows the fidelity recursion**: at every level the pair is the
Werner pair of fidelity `nestedFidelity F₀ r n`. -/
theorem nestedLabel_eq_werner (F₀ : ℝ) (r n : ℕ) :
    nestedLabel F₀ r n = werner (nestedFidelity F₀ r n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [nestedLabel, ih, swapConv_werner, iterate_purifyLabel_werner]
    rfl

/-- **Without purification the nested protocol is the plain chain**: over `2^n` segments the
fidelity is `1/4 + (3/4) w^{2^n}` with `w = (4F₀ - 1)/3`, the fidelity of the chain of `2^n`
segments (`Repeater.chainFidelity_eq`). -/
theorem nestedFidelity_zero_rounds (F₀ : ℝ) (n : ℕ) :
    nestedFidelity F₀ 0 n = 1 / 4 + 3 / 4 * wernerParam F₀ ^ 2 ^ n ∧
      nestedFidelity F₀ 0 n = chainFidelity F₀ (2 ^ n - 1) := by
  have h : ∀ n, wernerParam (nestedFidelity F₀ 0 n) = wernerParam F₀ ^ 2 ^ n := by
    intro n
    induction n with
    | zero => simp [nestedFidelity]
    | succ n ih =>
      rw [nestedFidelity, levelMap, Function.iterate_zero, id, wernerParam_swapFidelity, ih,
        pow_succ, pow_mul, sq]
  have h1 : nestedFidelity F₀ 0 n = 1 / 4 + 3 / 4 * wernerParam F₀ ^ 2 ^ n := by
    rw [eq_wernerParam (nestedFidelity F₀ 0 n), h]
  refine ⟨h1, ?_⟩
  rw [h1, chainFidelity_eq, Nat.sub_add_cancel Nat.one_le_two_pow]
  rfl

theorem levelMap_mem (r : ℕ) {F : ℝ} (h0 : 1 / 4 ≤ F) (h1 : F ≤ 1) :
    1 / 4 ≤ levelMap r F ∧ levelMap r F ≤ 1 :=
  iterate_bbpsswMap_mem r (swapFidelity_self_mem h0 h1).1 (swapFidelity_self_mem h0 h1).2

theorem levelMap_mono (r : ℕ) {a b : ℝ} (ha : 1 / 4 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    levelMap r a ≤ levelMap r b :=
  iterate_bbpsswMap_mono r (swapFidelity_self_mem ha (hab.trans hb)).1
    (swapFidelity_self_mono ha hab) (swapFidelity_self_mem (ha.trans hab) hb).2

theorem nestedFidelity_mem {F₀ : ℝ} (h0 : 1 / 4 ≤ F₀) (h1 : F₀ ≤ 1) (r n : ℕ) :
    1 / 4 ≤ nestedFidelity F₀ r n ∧ nestedFidelity F₀ r n ≤ 1 := by
  induction n with
  | zero => exact ⟨h0, h1⟩
  | succ n ih => exact levelMap_mem r ih.1 ih.2

/-- **A fidelity restored by one level is kept at all levels.** If one level of swapping and
`r` rounds of purification does not lower the fidelity `F⋆ ∈ [1/4, 1]`, then starting from any
elementary fidelity `F₀ ≥ F⋆` every nesting level has fidelity at least `F⋆`. -/
theorem le_nestedFidelity {F₀ Fs : ℝ} {r : ℕ} (hs : 1 / 4 ≤ Fs) (hsF : Fs ≤ F₀) (h1 : F₀ ≤ 1)
    (hlev : Fs ≤ levelMap r Fs) (n : ℕ) : Fs ≤ nestedFidelity F₀ r n := by
  induction n with
  | zero => exact hsF
  | succ n ih =>
    exact hlev.trans (levelMap_mono r hs ih (nestedFidelity_mem (hs.trans hsF) h1 r n).2)

/-- When one level does not lower the elementary fidelity, the fidelities of the levels
increase. -/
theorem nestedFidelity_le_succ {F₀ : ℝ} {r : ℕ} (h0 : 1 / 4 ≤ F₀) (h1 : F₀ ≤ 1)
    (hlev : F₀ ≤ levelMap r F₀) (n : ℕ) :
    nestedFidelity F₀ r n ≤ nestedFidelity F₀ r (n + 1) := by
  induction n with
  | zero => exact hlev
  | succ n ih =>
    have hm := nestedFidelity_mem h0 h1 r n
    have hm' := nestedFidelity_mem h0 h1 r (n + 1)
    exact levelMap_mono r hm.1 ih hm'.2

/-- Above the threshold, enough rounds of purification restore the fidelity lost in one
swapping step: if `F₀² + (1 - F₀)²/3 > 1/2` then `P^r(F₀² + (1 - F₀)²/3) ≥ F₀` for some `r`, since
the iterates of the BBPSSW map converge to `1` above `1/2`. -/
theorem exists_le_levelMap {F₀ : ℝ} (h0 : 0 ≤ F₀) (h1 : F₀ ≤ 1)
    (hthr : 1 / 2 < swapFidelity F₀ F₀) :
    ∃ r, F₀ ≤ levelMap r F₀ := by
  rcases eq_or_lt_of_le h1 with rfl | hlt
  · refine ⟨0, ?_⟩
    simp [levelMap, swapFidelity]
  · have hs1 : swapFidelity F₀ F₀ ≤ 1 := by
      rw [swapFidelity_self]
      nlinarith [mul_nonneg h0 (sub_nonneg.2 h1)]
    have hlim := tendsto_iterate_bbpsswMap hthr hs1
    obtain ⟨r, hr⟩ := (hlim.eventually (lt_mem_nhds hlt)).exists
    exact ⟨r, hr.le⟩

/-- **The nested repeater keeps the fidelity bounded below at every distance**
(Briegel–Dür–Cirac–Zoller 1998). If the elementary pairs have fidelity `F₀ ≤ 1` with
`F₀² + (1 - F₀)²/3 > 1/2` (equivalently `F₀ > (1 + √3)/4`, `half_lt_swapFidelity_self_iff`),
then for some number `r` of purification rounds per level, the pairs of every nesting level
`n`, spanning `L = 2^n` segments, have fidelity at least `F₀`; the fidelities moreover increase
with the level. -/
theorem nested_repeater_fidelity {F₀ : ℝ} (h0 : 0 ≤ F₀) (h1 : F₀ ≤ 1)
    (hthr : 1 / 2 < swapFidelity F₀ F₀) :
    ∃ r, ∀ n, F₀ ≤ nestedFidelity F₀ r n ∧
      nestedFidelity F₀ r n ≤ nestedFidelity F₀ r (n + 1) := by
  have hq : 1 / 4 ≤ F₀ := by
    rw [swapFidelity_self] at hthr
    nlinarith
  obtain ⟨r, hr⟩ := exists_le_levelMap h0 h1 hthr
  exact ⟨r, fun n => ⟨le_nestedFidelity hq le_rfl h1 hr n,
    nestedFidelity_le_succ hq h1 hr n⟩⟩

end Nested

/-! ### Resources -/

section Resources

/-- The expected number of input pairs consumed per output pair by a round of the recurrence
protocol at fidelity `F`: each attempt uses two pairs and succeeds with probability `D(F)`, so
the number of attempts is geometric with mean `1/D(F)`. -/
noncomputable def roundCost (F : ℝ) : ℝ :=
  2 / bbpsswSucc F

theorem roundCost_pos (F : ℝ) : 0 < roundCost F :=
  div_pos two_pos (bbpsswSucc_pos F)

/-- A round costs at most four pairs on average, since it succeeds with probability at least
one half. -/
theorem roundCost_le_four (F : ℝ) : roundCost F ≤ 4 := by
  rw [roundCost, div_le_iff₀ (bbpsswSucc_pos F)]
  linarith [half_le_bbpsswSucc F]

/-- The expected number of pairs of one level consumed per pair of the next level: two pairs
are swapped, and the swapped pair goes through `r` purification rounds. -/
noncomputable def levelCost (r : ℕ) (F : ℝ) : ℝ :=
  2 * ∏ i ∈ range r, roundCost (bbpsswMap^[i] (swapFidelity F F))

theorem levelCost_pos (r : ℕ) (F : ℝ) : 0 < levelCost r F :=
  mul_pos two_pos (prod_pos fun _ _ => roundCost_pos _)

theorem levelCost_le (r : ℕ) (F : ℝ) : levelCost r F ≤ 2 * 4 ^ r := by
  unfold levelCost
  have : ∏ i ∈ range r, roundCost (bbpsswMap^[i] (swapFidelity F F)) ≤ ∏ _i ∈ range r, 4 :=
    Finset.prod_le_prod₀ (fun _ _ => (roundCost_pos _).le) fun _ _ => roundCost_le_four _
  rw [prod_const, card_range] at this
  linarith

/-- The expected number of elementary pairs consumed per pair of nesting level `n` (spanning
`2^n` segments) of the nested repeater. -/
noncomputable def expectedPairs (F₀ : ℝ) (r : ℕ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => levelCost r (nestedFidelity F₀ r n) * expectedPairs F₀ r n

theorem expectedPairs_pos (F₀ : ℝ) (r n : ℕ) : 0 < expectedPairs F₀ r n := by
  induction n with
  | zero => exact one_pos
  | succ n ih => exact mul_pos (levelCost_pos _ _) ih

/-- **Polynomial resources** (Briegel–Dür–Cirac–Zoller 1998): over `L = 2^n` segments the
expected number of elementary pairs per end-to-end pair is at most `(2 · 4^r)^n = L^{2r+1}`. -/
theorem expectedPairs_le (F₀ : ℝ) (r n : ℕ) :
    expectedPairs F₀ r n ≤ ((2 : ℝ) ^ n) ^ (2 * r + 1) := by
  have h : expectedPairs F₀ r n ≤ (2 * 4 ^ r : ℝ) ^ n := by
    induction n with
    | zero => simp [expectedPairs]
    | succ n ih =>
      rw [expectedPairs, pow_succ']
      exact mul_le_mul (levelCost_le r _) ih (expectedPairs_pos F₀ r n).le (by positivity)
  refine h.trans (le_of_eq ?_)
  rw [← pow_mul, mul_comm n, pow_mul, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_succ']

/-- **The `L^{log₂ M}` scaling.** A nested scheme over `L = 2^n` segments that consumes `M` pairs
of each level per pair of the next level uses `M^n = L^{log₂ M}` elementary pairs. -/
theorem pow_eq_rpow_logb {M : ℝ} (hM : 0 < M) (n : ℕ) :
    M ^ n = ((2 : ℝ) ^ n) ^ Real.logb 2 M := by
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm,
    Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hM]

/-- **The nested quantum repeater** (Briegel–Dür–Cirac–Zoller 1998). If the elementary pairs have
fidelity `F₀ ∈ [0, 1]` above the threshold `F₀² + (1 - F₀)²/3 > 1/2`, there is a number `r` of
purification rounds per level such that, over every distance `L = 2^n` segments, the nested
protocol delivers end-to-end pairs of fidelity at least `F₀` using on average at most
`L^{2r+1}` elementary pairs: a fidelity independent of the distance at a polynomial cost, while
the unpurified chain decays to `1/4` (`Repeater.chainFidelity_eq`). -/
theorem nested_repeater {F₀ : ℝ} (h0 : 0 ≤ F₀) (h1 : F₀ ≤ 1)
    (hthr : 1 / 2 < swapFidelity F₀ F₀) :
    ∃ r : ℕ, ∀ n : ℕ, F₀ ≤ nestedFidelity F₀ r n ∧
      expectedPairs F₀ r n ≤ ((2 : ℝ) ^ n) ^ (2 * r + 1) := by
  obtain ⟨r, hr⟩ := nested_repeater_fidelity h0 h1 hthr
  exact ⟨r, fun n => ⟨(hr n).1, expectedPairs_le F₀ r n⟩⟩

end Resources

/-! ### Entanglement routing on a network graph -/

section Routing

variable {V : Type*} {G : SimpleGraph V}

/-- The fidelity of the end-to-end pair obtained by swapping the elementary Werner pairs along
the edges of a walk, the edge `e` carrying a pair of fidelity `F e`. -/
noncomputable def walkFidelity (F : Sym2 V → ℝ) {u v : V} (p : G.Walk u v) : ℝ :=
  (p.edges.map F).foldr swapFidelity 1

/-- The Bell-label distribution of the end-to-end pair: the labels of the swapped pairs add, so
the distribution is the convolution of those of the edges. -/
noncomputable def walkLabel (F : Sym2 V → ℝ) {u v : V} (p : G.Walk u v) : F2 × F2 → ℝ :=
  (p.edges.map F).foldr (fun f acc => swapConv (werner f) acc) (werner 1)

@[simp] theorem walkFidelity_nil (F : Sym2 V → ℝ) {u : V} :
    walkFidelity F (SimpleGraph.Walk.nil : G.Walk u u) = 1 :=
  rfl

@[simp] theorem walkFidelity_cons (F : Sym2 V → ℝ) {u v w : V} (h : G.Adj u v)
    (p : G.Walk v w) :
    walkFidelity F (SimpleGraph.Walk.cons h p) = swapFidelity (F s(u, v)) (walkFidelity F p) := by
  simp [walkFidelity, SimpleGraph.Walk.edges_cons]

theorem foldr_swapFidelity_wernerParam (l : List ℝ) :
    wernerParam (l.foldr swapFidelity 1) = (l.map wernerParam).prod := by
  induction l with
  | nil => exact wernerParam_one
  | cons a l ih => rw [List.foldr_cons, wernerParam_swapFidelity, ih, List.map_cons,
      List.prod_cons]

/-- **Swapping along a route multiplies the Werner parameters of its edges.** -/
theorem wernerParam_walkFidelity (F : Sym2 V → ℝ) {u v : V} (p : G.Walk u v) :
    wernerParam (walkFidelity F p) = (p.edges.map fun e => wernerParam (F e)).prod := by
  rw [walkFidelity, foldr_swapFidelity_wernerParam, List.map_map]
  rfl

theorem walkFidelity_eq (F : Sym2 V → ℝ) {u v : V} (p : G.Walk u v) :
    walkFidelity F p = 1 / 4 + 3 / 4 * (p.edges.map fun e => wernerParam (F e)).prod := by
  rw [eq_wernerParam (walkFidelity F p), wernerParam_walkFidelity]

/-- **Swapping along a route yields an end-to-end Werner pair** whose fidelity is given by the
chain formula. -/
theorem walkLabel_eq (F : Sym2 V → ℝ) {u v : V} (p : G.Walk u v) :
    walkLabel F p = werner (walkFidelity F p) := by
  unfold walkLabel walkFidelity
  induction p.edges.map F with
  | nil => rfl
  | cons a l ih => rw [List.foldr_cons, List.foldr_cons, ih, swapConv_werner]

/-- Concatenating two routes is swapping their end-to-end pairs. -/
theorem walkFidelity_append (F : Sym2 V → ℝ) {u v w : V} (p : G.Walk u v) (q : G.Walk v w) :
    walkFidelity F (p.append q) = swapFidelity (walkFidelity F p) (walkFidelity F q) := by
  apply wernerParam_injective
  rw [wernerParam_swapFidelity, wernerParam_walkFidelity, wernerParam_walkFidelity,
    wernerParam_walkFidelity, SimpleGraph.Walk.edges_append, List.map_append, List.prod_append]

/-- A route of length `ℓ + 1` whose edges all carry pairs of fidelity `f` is the repeater chain
of `ℓ + 1` segments. -/
theorem walkFidelity_eq_chainFidelity (F : Sym2 V → ℝ) {u v : V} (p : G.Walk u v) {f : ℝ}
    (hf : ∀ e ∈ p.edges, F e = f) {ℓ : ℕ} (hℓ : p.length = ℓ + 1) :
    walkFidelity F p = chainFidelity f ℓ := by
  rw [walkFidelity_eq, chainFidelity_eq, List.map_congr_left fun e he => by rw [hf e he],
    List.map_const', List.prod_replicate, SimpleGraph.Walk.length_edges, hℓ]
  rfl

theorem prod_wernerParam_mem {l : List ℝ} (hl : ∀ f ∈ l, 1 / 4 ≤ f ∧ f ≤ 1) :
    0 ≤ (l.map wernerParam).prod ∧ (l.map wernerParam).prod ≤ 1 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := hl a (by simp)
    obtain ⟨h0, h1⟩ := ih fun f hf => hl f (by simp [hf])
    have hw0 : 0 ≤ wernerParam a := by unfold wernerParam; linarith
    have hw1 : wernerParam a ≤ 1 := by unfold wernerParam; linarith
    rw [List.map_cons, List.prod_cons]
    refine ⟨mul_nonneg hw0 h0, ?_⟩
    calc wernerParam a * (l.map wernerParam).prod ≤ 1 * 1 := mul_le_mul hw1 h1 h0 zero_le_one
      _ = 1 := one_mul 1

/-- A route is no better than its worst edge: with all fidelities in `[1/4, 1]`, the end-to-end
fidelity is at most the fidelity of each edge used. -/
theorem walkFidelity_le_of_mem_edges (F : Sym2 V → ℝ) {u v : V} (p : G.Walk u v)
    (hF : ∀ e ∈ p.edges, 1 / 4 ≤ F e ∧ F e ≤ 1) {e : Sym2 V} (he : e ∈ p.edges) :
    walkFidelity F p ≤ F e := by
  have key : ∀ l : List (Sym2 V), (∀ e ∈ l, 1 / 4 ≤ F e ∧ F e ≤ 1) → e ∈ l →
      (l.map fun e => wernerParam (F e)).prod ≤ wernerParam (F e) := by
    intro l hl hel
    induction l with
    | nil => simp at hel
    | cons a l ih =>
      have hrest : ∀ f ∈ l.map F, 1 / 4 ≤ f ∧ f ≤ 1 := by
        intro f hf
        obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hf
        exact hl g (by simp [hg])
      have hP := prod_wernerParam_mem hrest
      rw [List.map_map] at hP
      have ha := hl a (by simp)
      have hw0 : 0 ≤ wernerParam (F a) := by unfold wernerParam; linarith
      have hw1 : wernerParam (F a) ≤ 1 := by unfold wernerParam; linarith
      rw [List.map_cons, List.prod_cons]
      rcases List.mem_cons.1 hel with rfl | hel
      · exact mul_le_of_le_one_right hw0 hP.2
      · have := ih (fun g hg => hl g (by simp [hg])) hel
        calc wernerParam (F a) * _ ≤ 1 * _ := mul_le_mul_of_nonneg_right hw1 hP.1
          _ ≤ _ := by rw [one_mul]; exact this
  have h := key p.edges hF he
  rw [walkFidelity_eq, eq_wernerParam (F e)]
  linarith

/-- The routing cost of a walk: the sum of the edge lengths `-log((4F_e - 1)/3)`. -/
noncomputable def routingCost (F : Sym2 V → ℝ) {u v : V} (p : G.Walk u v) : ℝ :=
  -(p.edges.map fun e => Real.log (wernerParam (F e))).sum

theorem log_prod_map {α : Type*} (l : List α) (g : α → ℝ) (hg : ∀ a ∈ l, 0 < g a) :
    Real.log (l.map g).prod = (l.map fun a => Real.log (g a)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have hpos : 0 < (l.map g).prod := List.prod_pos fun x hx => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      exact hg y (by simp [hy])
    rw [List.map_cons, List.prod_cons, Real.log_mul (hg a (by simp)).ne' hpos.ne',
      ih fun b hb => hg b (by simp [hb]), List.map_cons, List.sum_cons]

theorem routingCost_eq (F : Sym2 V → ℝ) {u v : V} (p : G.Walk u v)
    (hF : ∀ e ∈ p.edges, 1 / 4 < F e) :
    routingCost F p = -Real.log (wernerParam (walkFidelity F p)) := by
  rw [wernerParam_walkFidelity, log_prod_map _ _ fun e he => by
    have := hF e he; unfold wernerParam; linarith, routingCost]

/-- **Entanglement routing is a shortest-path problem.** If every edge carries a pair of
fidelity above `1/4`, the route `q` gives an end-to-end fidelity at least that of the route `p`
exactly when its total length for the edge lengths `-log((4F_e - 1)/3)` is at most that of `p`. -/
theorem walkFidelity_le_walkFidelity_iff (F : Sym2 V → ℝ) {u v : V} (p q : G.Walk u v)
    (hp : ∀ e ∈ p.edges, 1 / 4 < F e) (hq : ∀ e ∈ q.edges, 1 / 4 < F e) :
    walkFidelity F p ≤ walkFidelity F q ↔ routingCost F q ≤ routingCost F p := by
  have pos : ∀ {a b : V} (r : G.Walk a b), (∀ e ∈ r.edges, 1 / 4 < F e) →
      0 < wernerParam (walkFidelity F r) := by
    intro a b r hr
    rw [wernerParam_walkFidelity]
    exact List.prod_pos fun x hx => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
      have := hr e he
      unfold wernerParam
      linarith
  rw [routingCost_eq F p hp, routingCost_eq F q hq, neg_le_neg_iff,
    Real.log_le_log_iff (pos p hp) (pos q hq)]
  unfold wernerParam
  constructor <;> intro h <;> linarith

theorem prod_map_le_prod_map_of_subset {α : Type*} {l l' : List α} (w : α → ℝ)
    (hw : ∀ e ∈ l, 0 ≤ w e ∧ w e ≤ 1) (hnd : l'.Nodup) (hsub : l' ⊆ l) :
    (l.map w).prod ≤ (l'.map w).prod := by
  classical
  rw [prod_list_map_count, prod_list_map_count]
  have h1 : ∏ m ∈ l.toFinset, w m ^ l.count m ≤ ∏ m ∈ l.toFinset, w m := by
    refine Finset.prod_le_prod₀ (fun m hm => pow_nonneg (hw m (List.mem_toFinset.1 hm)).1 _)
      fun m hm => ?_
    have hm' := List.mem_toFinset.1 hm
    exact pow_le_of_le_one (hw m hm').1 (hw m hm').2 (List.count_pos_iff.2 hm').ne'
  have hsub' : l'.toFinset ⊆ l.toFinset := fun m hm =>
    List.mem_toFinset.2 (hsub (List.mem_toFinset.1 hm))
  have h2 : ∏ m ∈ l.toFinset, w m ≤ ∏ m ∈ l'.toFinset, w m := by
    rw [← prod_sdiff hsub']
    refine mul_le_of_le_one_left (prod_nonneg fun m hm => (hw m (List.mem_toFinset.1
      (hsub' hm))).1) (Finset.prod_le_one₀ (fun m hm => (hw m (List.mem_toFinset.1
        (mem_sdiff.1 hm).1)).1) fun m hm => (hw m (List.mem_toFinset.1 (mem_sdiff.1 hm).1)).2)
  have h3 : ∏ m ∈ l'.toFinset, w m = ∏ m ∈ l'.toFinset, w m ^ l'.count m :=
    prod_congr rfl fun m hm => by
      rw [List.count_eq_one_of_mem hnd (List.mem_toFinset.1 hm), pow_one]
  linarith

/-- **Loops never help**: removing the loops of a route (`SimpleGraph.Walk.bypass`, a path) does
not lower the end-to-end fidelity, when all fidelities lie in `[1/4, 1]`. So optimal routes can be
taken to be paths. -/
theorem walkFidelity_le_walkFidelity_bypass [DecidableEq V] (F : Sym2 V → ℝ) {u v : V}
    (p : G.Walk u v) (hF : ∀ e ∈ p.edges, 1 / 4 ≤ F e ∧ F e ≤ 1) :
    walkFidelity F p ≤ walkFidelity F p.bypass := by
  rw [walkFidelity_eq, walkFidelity_eq]
  have h := prod_map_le_prod_map_of_subset (fun e => wernerParam (F e))
    (fun e he => ⟨by have := hF e he; unfold wernerParam; linarith,
      by have := hF e he; unfold wernerParam; linarith⟩)
    p.bypass_isPath.edges_nodup p.edges_bypass_subset_edges
  linarith

end Routing

/-! ### Swapping along a chain of Bell pairs in Hilbert space -/

section RouteSwap

open BellPair

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem swapContract_smul_right (χ ψ φ : ι × ι → ℂ) (c : ℂ) :
    swapContract χ ψ (c • φ) = c • swapContract χ ψ φ := by
  funext x
  simp only [swapContract, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ => ?_
  ring

/-- Swapping along a chain of Bell pairs of qubit registers: the first pair has Bell label `u`;
each further entry `(w, u')` of the list is a Bell measurement with outcome `w` at the next
repeater station, joining the pair of label `u'` of the next segment. The result is the
(unnormalized) state of the two end stations. -/
noncomputable def routeSwap : List (Symp ι F2 × Symp ι F2) → Symp ι F2 → (ι → F2) × (ι → F2) → ℂ
  | [], u => pauliBell u
  | (w, u') :: l, u => swapContract (pauliBell w) (pauliBell u) (routeSwap l u')

/-- **Swapping along a route in Hilbert space.** The end stations share the Bell state whose
label is the sum of the labels of all elementary pairs and of all Bell outcomes, up to a nonzero
factor: after the end station applies the Pauli correction of the outcomes, the label is the sum
of the elementary labels, which is the convolution `Repeater.walkLabel` of the label
distributions. -/
theorem exists_routeSwap_eq (l : List (Symp ι F2 × Symp ι F2)) (u : Symp ι F2) :
    ∃ c : ℂ, c ≠ 0 ∧ routeSwap l u = c • pauliBell (u + (l.map fun x => x.1 + x.2).sum) := by
  induction l generalizing u with
  | nil => exact ⟨1, one_ne_zero, by simp [routeSwap]⟩
  | cons x l ih =>
    obtain ⟨w, u'⟩ := x
    obtain ⟨c, hc, hl⟩ := ih u'
    obtain ⟨e, he, hsw⟩ := exists_swapContract_pauliBell u (u' + (l.map fun x => x.1 + x.2).sum) w
    refine ⟨c * ((Fintype.card (ι → F2) : ℂ)⁻¹ * e), ?_, ?_⟩
    · have he0 : e ≠ 0 := by
        rintro rfl
        simp at he
      exact mul_ne_zero hc (mul_ne_zero (inv_ne_zero (by simp)) he0)
    · rw [routeSwap, hl, swapContract_smul_right, hsw, smul_smul, smul_smul, List.map_cons,
        List.sum_cons]
      rw [mul_assoc]
      congr 2
      simp only
      abel

end RouteSwap

end Repeater
