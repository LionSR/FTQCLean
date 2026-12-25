/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Crypto.QKD
import FTQCLean.Classical.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-!
# BB84: parameter estimation, random CSS codes and the key rate `1 - 2 H(δ)`

This file proves the classical half of the security of BB84 in the form of Shor and Preskill,
with explicit finite-size bounds. The quantum half (the fidelity of the distilled pairs depends
only on the Bell-basis statistics of the state, and fidelity bounds Eve's information) is in
`FTQCLean.Crypto.BB84Security`.

**The protocol on Bell labels.** In the entanglement-based version of BB84 (Lo-Chau, Shor-Preskill)
Alice prepares `3 N` Bell pairs, keeps one half of each and sends the other half to Bob through
Eve. The transmitted pairs are grouped into `N` triples. *After* the transmission, Alice draws for
every triple a uniformly random permutation `ω g` of its three positions and announces it: the
position `ω g 0` carries key, at `ω g 1` both parties measure `Z` (a bit-error test) and at
`ω g 2` both measure `X` (a phase-error test). Every measurement made by Alice and Bob commutes with
the bilateral Pauli operators, so the outcomes are those of the Bell label of the state, a pair
`(x, z)` of a bit-flip and a phase-flip pattern on the `3 N` positions, distributed according to an
arbitrary law `P` chosen by Eve (her attack is over before `ω` is drawn). The test *passes* if at
most `s` bit errors and at most `s` phase errors are seen.

**Parameter estimation with an exponential tail** (`BB84.card_passes_not_typical_le`). Whatever the
error pattern, the fraction of role assignments for which the test passes while the key positions
carry more than `t ≥ s` bit errors or more than `t` phase errors is at most
`2 exp (-(t + 1 - s)² / (2 N))`. The proof is Hoeffding's argument: the difference between the
number of key errors and test errors is a sum of independent symmetric variables in `[-1, 1]`
(exchanging the two roles is a bijection of the permutations of a triple), and
`cosh x ≤ exp (x² / 2)`. The polynomial (Chebyshev) bound of `FTQCLean.Crypto.QKD` for a fixed
number of tested positions is restated for an arbitrary attack in
`BB84.sum_card_rate_deviation_le`.

**Random CSS codes and typical-set decoding** (`BB84.card_not_decodes_le`). After the test, Alice
announces a CSS code drawn at random: an invertible matrix `M` over `𝔽₂` is drawn uniformly, the
`Z` checks are the rows of `M` indexed by a set `R_Z` of positions and the `X` checks are the rows
of `(M⁻¹)ᵀ` indexed by a disjoint set `R_X` (they commute because `M M⁻¹ = 1`). For every nonzero
error `u`, `M u` is uniformly distributed on the nonzero vectors (the general linear group acts
transitively on them), so `u` has trivial `Z` syndrome for at most the fraction `2^{-|R_Z|}` of the
codes (`BB84.card_mulVec_restrict_eq_zero_mul_le`), and likewise for the `X` checks. Decoding each
syndrome to an error of weight at most `t` with that syndrome therefore fails on a given
pattern of weight at most `t` for at most the fraction `V(N, t) (2^{-|R_Z|} + 2^{-|R_X|})` of the
codes, `V(N, t)` being the volume of a Hamming ball. The code encodes at least
`N - |R_X| - |R_Z|` logical qubits (`BB84.numLogical_cssCode_add_le`).

**End to end** (`BB84.average_passes_not_decodes_le`). For every attack, averaged over the roles
and the codes, the probability that the test passes but the Bell label of the key pairs is not
corrected exactly is at most
`2 exp (-(t + 1 - s)² / (2 N)) + V(N, t) (2^{-|R_Z|} + 2^{-|R_X|})`.

**The key rate `1 - 2 H(δ)`** (`BB84.keyRate`). For an error-rate threshold `δ < 1/2` and every
rate `R` with `R < 1 - 2 H₂(δ)` (here `R log 2 + 2 h(δ) < log 2`, natural logarithms), for every
`ε > 0` and all large `N` there are check sets such that every code of the ensemble encodes at
least `R N` key bits and, for every attack, the probability that the test with threshold `δ N`
passes and the key pairs are not corrected is at most `ε`. This is the asymptotic key rate of
Shor and Preskill, achieved by random CSS codes. The Gilbert-Varshamov bound on minimum distance
(`FTQCLean.Stabilizer.RandomCodes`) would only give the rate `1 - 2 H(2 δ)`: as in Shor-Preskill
the codes need only correct the *typical* errors, and the randomness of the code is chosen after
Eve's attack.

Sources:
* P. W. Shor, J. Preskill, *Simple proof of security of the BB84 quantum key distribution
  protocol*, Phys. Rev. Lett. 85, 441 (2000).
* H.-K. Lo, H. F. Chau, *Unconditional security of quantum key distribution over arbitrarily long
  distances*, Science 283, 2050 (1999).
* W. Hoeffding, *Probability inequalities for sums of bounded random variables*, J. Amer. Statist.
  Assoc. 58 (1963) 13.
* Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft), Section 21.1
  (title only); Section 5.1 (CSS codes) and Section 4.5 (Hamming balls and entropy).

## Main definitions

* `BB84.Roles G`: the role assignments of the triples; `BB84.keyLabel ω e`, `BB84.Passes s ω e`,
  `BB84.IsTypical t v`.
* `BB84.zChecks M R`, `BB84.xChecks M R`, `BB84.cssCode M RX RZ h`: the random CSS code.
* `BB84.typDecoder H t`: decoding to an error of weight at most `t`; `BB84.Decodes`.

## Main statements

* `BB84.sum_exp_perm_le`, `BB84.card_le_exp`, `BB84.card_le_exp_sq`: Hoeffding's bound for
  random roles.
* `BB84.card_passes_not_typical_le`, `BB84.sum_passes_not_typical_le`: parameter estimation.
* `BB84.sum_card_rate_deviation_le`: the Chebyshev bound for an arbitrary attack.
* `BB84.exists_unit_mulVec_eq`, `BB84.card_mulVec_restrict_eq_zero_mul_le`: random invertible
  matrices.
* `BB84.xChecks_mul_transpose_zChecks`, `BB84.numLogical_cssCode_add_le`,
  `BB84.typDecoder_eq`, `BB84.card_not_decodes_le`: random CSS codes.
* `BB84.average_passes_not_decodes_le`: the end-to-end failure bound.
* `BB84.keyRate`: the key rate `1 - 2 H(δ)`.
-/

open Finset
open scoped Matrix

namespace BB84

/-! ### Hoeffding's bound for random roles -/

section Roles

/-- A **role assignment**: for each triple `g`, a permutation `ω g` of its three positions. The
position `ω g 0` carries key, `ω g 1` is tested for bit errors and `ω g 2` for phase errors. -/
abbrev Roles (G : Type) := G → Equiv.Perm (Fin 3)

theorem card_perm_fin_three : Fintype.card (Equiv.Perm (Fin 3)) = 6 := by
  rw [Fintype.card_perm, Fintype.card_fin]
  rfl

/-- **One triple.** For `f` with values in `[0, 1]` and two roles `i`, `j`, the
exponential moment of `f (π i) - f (π j)` over the six permutations `π` is at most `6 e^{l²/2}`:
exchanging the roles `i` and `j` negates the difference, and `cosh x ≤ e^{x²/2}`. -/
theorem sum_exp_perm_le (f : Fin 3 → ℝ) (hf0 : ∀ k, 0 ≤ f k) (hf1 : ∀ k, f k ≤ 1) (i j : Fin 3)
    (l : ℝ) :
    ∑ π : Equiv.Perm (Fin 3), Real.exp (l * (f (π i) - f (π j))) ≤ 6 * Real.exp (l ^ 2 / 2) := by
  set d : Equiv.Perm (Fin 3) → ℝ := fun π => f (π i) - f (π j) with hd
  have hneg : ∑ π, Real.exp (l * d π) = ∑ π, Real.exp (-(l * d π)) := by
    refine Fintype.sum_equiv (Equiv.mulRight (Equiv.swap i j)) _ _ fun π => ?_
    simp only [hd, Equiv.coe_mulRight, Equiv.Perm.coe_mul, Function.comp_apply,
      Equiv.swap_apply_left, Equiv.swap_apply_right]
    ring_nf
  have hcosh : ∀ π, Real.exp (l * d π) + Real.exp (-(l * d π)) ≤ 2 * Real.exp (l ^ 2 / 2) := by
    intro π
    have hd1 : (d π) ^ 2 ≤ 1 := by
      have := hf0 (π i)
      have := hf1 (π i)
      have := hf0 (π j)
      have := hf1 (π j)
      simp only [hd]
      nlinarith
    have h1 : Real.exp (l * d π) + Real.exp (-(l * d π)) = 2 * Real.cosh (l * d π) := by
      rw [Real.cosh_eq]
      ring
    have h2 : Real.exp ((l * d π) ^ 2 / 2) ≤ Real.exp (l ^ 2 / 2) := by
      apply Real.exp_le_exp.2
      rw [mul_pow]
      nlinarith [sq_nonneg l]
    rw [h1]
    linarith [Real.cosh_le_exp_half_sq (l * d π)]
  have h2 : 2 * ∑ π, Real.exp (l * d π) ≤ 2 * (6 * Real.exp (l ^ 2 / 2)) := by
    calc 2 * ∑ π, Real.exp (l * d π)
        = ∑ π, (Real.exp (l * d π) + Real.exp (-(l * d π))) := by
          rw [Finset.sum_add_distrib, ← hneg]
          ring
      _ ≤ ∑ _π : Equiv.Perm (Fin 3), 2 * Real.exp (l ^ 2 / 2) :=
          Finset.sum_le_sum fun π _ => hcosh π
      _ = 2 * (6 * Real.exp (l ^ 2 / 2)) := by
          rw [Finset.sum_const, Finset.card_univ, card_perm_fin_three, nsmul_eq_mul]
          push_cast
          ring
  linarith

variable {G : Type} [Fintype G] [DecidableEq G]

/-- **Hoeffding's bound for random roles.** For `f` with values in `[0, 1]`, two roles `i`, `j`
and every `l ≥ 0`, the number of role assignments `ω` for which
`∑_g (f g (ω g i) - f g (ω g j)) ≥ a` is at most `6^N exp (N l² / 2 - l a)`. -/
theorem card_le_exp (f : G → Fin 3 → ℝ) (hf0 : ∀ g k, 0 ≤ f g k) (hf1 : ∀ g k, f g k ≤ 1)
    (i j : Fin 3) (a : ℝ) {l : ℝ} (hl : 0 ≤ l) :
    (#{ω : Roles G | a ≤ ∑ g, (f g (ω g i) - f g (ω g j))} : ℝ) ≤
      6 ^ Fintype.card G * Real.exp (Fintype.card G * l ^ 2 / 2 - l * a) := by
  set D : Roles G → ℝ := fun ω => ∑ g, (f g (ω g i) - f g (ω g j)) with hD
  have h1 : (#{ω : Roles G | a ≤ D ω} : ℝ) ≤ ∑ ω : Roles G, Real.exp (l * D ω - l * a) := by
    calc (#{ω : Roles G | a ≤ D ω} : ℝ) = ∑ ω ∈ univ.filter (fun ω => a ≤ D ω), (1 : ℝ) := by
          simp
      _ ≤ ∑ ω ∈ univ.filter (fun ω => a ≤ D ω), Real.exp (l * D ω - l * a) :=
          sum_le_sum fun ω hω => by
            rw [mem_filter] at hω
            exact Real.one_le_exp (by nlinarith [hω.2])
      _ ≤ ∑ ω, Real.exp (l * D ω - l * a) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => (Real.exp_pos _).le
  have h2 : ∑ ω : Roles G, Real.exp (l * D ω) =
      ∏ g, ∑ π : Equiv.Perm (Fin 3), Real.exp (l * (f g (π i) - f g (π j))) := by
    rw [Fintype.prod_sum]
    refine sum_congr rfl fun ω _ => ?_
    simp only [hD, mul_sum, Real.exp_sum]
  have h3 : ∏ g, ∑ π : Equiv.Perm (Fin 3), Real.exp (l * (f g (π i) - f g (π j))) ≤
      ∏ _g : G, 6 * Real.exp (l ^ 2 / 2) :=
    Finset.prod_le_prod₀ (fun g _ => sum_nonneg fun _ _ => (Real.exp_pos _).le)
      fun g _ => sum_exp_perm_le (f g) (hf0 g) (hf1 g) i j l
  rw [prod_const, card_univ, mul_pow, ← Real.exp_natCast_mul] at h3
  calc (#{ω : Roles G | a ≤ D ω} : ℝ) ≤ ∑ ω : Roles G, Real.exp (l * D ω - l * a) := h1
    _ = Real.exp (-(l * a)) * ∑ ω : Roles G, Real.exp (l * D ω) := by
        rw [mul_sum]
        refine sum_congr rfl fun ω _ => ?_
        rw [← Real.exp_add]
        ring_nf
    _ ≤ Real.exp (-(l * a)) *
          (6 ^ Fintype.card G * Real.exp (Fintype.card G * (l ^ 2 / 2))) := by
        rw [h2]
        exact mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
    _ = 6 ^ Fintype.card G * Real.exp (Fintype.card G * l ^ 2 / 2 - l * a) := by
        rw [mul_left_comm, ← Real.exp_add]
        ring_nf

/-- Hoeffding's bound with the optimal `l = a / N`: at most `6^N exp (-a² / (2 N))`. -/
theorem card_le_exp_sq (f : G → Fin 3 → ℝ) (hf0 : ∀ g k, 0 ≤ f g k) (hf1 : ∀ g k, f g k ≤ 1)
    (i j : Fin 3) {a : ℝ} (ha : 0 ≤ a) (hN : 0 < Fintype.card G) :
    (#{ω : Roles G | a ≤ ∑ g, (f g (ω g i) - f g (ω g j))} : ℝ) ≤
      6 ^ Fintype.card G * Real.exp (-(a ^ 2 / (2 * Fintype.card G))) := by
  have hNr : (0 : ℝ) < Fintype.card G := by exact_mod_cast hN
  refine (card_le_exp f hf0 hf1 i j a (l := a / Fintype.card G) (by positivity)).trans
    (le_of_eq ?_)
  congr 2
  field_simp
  ring

end Roles

/-! ### Parameter estimation on Bell labels -/

section Estimation

variable {G : Type} [Fintype G] [DecidableEq G]

/-- The Bell label of the key pairs: the bit-flip and phase-flip errors at the key position
`ω g 0` of each triple. -/
def keyLabel (ω : Roles G) (e : Symp (G × Fin 3) F2) : Symp G F2 :=
  Symp.mk (fun g => Symp.x e (g, ω g 0)) (fun g => Symp.z e (g, ω g 0))

/-- The number of bit errors seen by the `Z` tests. -/
def testBitCount (ω : Roles G) (e : Symp (G × Fin 3) F2) : ℕ :=
  #{g | Symp.x e (g, ω g 1) ≠ 0}

/-- The number of phase errors seen by the `X` tests. -/
def testPhaseCount (ω : Roles G) (e : Symp (G × Fin 3) F2) : ℕ :=
  #{g | Symp.z e (g, ω g 2) ≠ 0}

/-- The test **passes** with threshold `s`: at most `s` bit errors and at most `s` phase errors
are seen. -/
def Passes (s : ℕ) (ω : Roles G) (e : Symp (G × Fin 3) F2) : Prop :=
  testBitCount ω e ≤ s ∧ testPhaseCount ω e ≤ s

/-- A Bell label is **typical** for the threshold `t`: at most `t` bit flips and at most `t`
phase flips. -/
def IsTypical (t : ℕ) (v : Symp G F2) : Prop :=
  hammingNorm (Symp.x v) ≤ t ∧ hammingNorm (Symp.z v) ≤ t

instance (s : ℕ) (ω : Roles G) (e : Symp (G × Fin 3) F2) : Decidable (Passes s ω e) :=
  inferInstanceAs (Decidable (_ ∧ _))

instance (t : ℕ) (v : Symp G F2) : Decidable (IsTypical t v) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The value of a bit as a real number. -/
theorem val_le_one (b : F2) : (b.val : ℝ) ≤ 1 := by
  rcases F2.eq_zero_or_eq_one b with rfl | rfl <;> simp [ZMod.val_one]

omit [DecidableEq G] in
/-- The number of nonzero bits of a word is the sum of their values. -/
theorem card_ne_zero_eq_sum (b : G → F2) : (#{g | b g ≠ 0} : ℝ) = ∑ g, ((b g).val : ℝ) := by
  rw [Finset.card_filter, Nat.cast_sum]
  refine sum_congr rfl fun g _ => ?_
  rcases F2.eq_zero_or_eq_one (b g) with h | h <;> simp [h, ZMod.val_one]

omit [DecidableEq G] in
/-- If the key carries more than `t` errors of a kind but the test sees at most `s`, the
difference of the counts is at least `t + 1 - s`. -/
theorem le_sum_sub_of_lt {b : G → Fin 3 → F2} {ω : Roles G} {i : Fin 3} {s t : ℕ} (hst : s ≤ t)
    (hT : #{g | b g (ω g i) ≠ 0} ≤ s) (hK : t < #{g | b g (ω g 0) ≠ 0}) :
    ((t + 1 - s : ℕ) : ℝ) ≤ ∑ g, (((b g (ω g 0)).val : ℝ) - ((b g (ω g i)).val : ℝ)) := by
  rw [sum_sub_distrib, ← card_ne_zero_eq_sum (fun g => b g (ω g 0)),
    ← card_ne_zero_eq_sum (fun g => b g (ω g i))]
  have : t + 1 - s + #{g | b g (ω g i) ≠ 0} ≤ #{g | b g (ω g 0) ≠ 0} := by omega
  have h' : (((t + 1 - s : ℕ) + #{g | b g (ω g i) ≠ 0} : ℕ) : ℝ) ≤ #{g | b g (ω g 0) ≠ 0} := by
    exact_mod_cast this
  push_cast at h'
  linarith

/-- **Parameter estimation with an exponential tail** (Shor-Preskill 2000, with Hoeffding's
inequality). For every Bell label `e` of the `3 N` transmitted pairs and thresholds `s ≤ t`,
the number of role assignments for which the test passes while the key pairs carry more than
`t` bit errors or more than `t` phase errors is at most `2 · 6^N exp (-(t + 1 - s)² / (2 N))`. -/
theorem card_passes_not_typical_le (e : Symp (G × Fin 3) F2) {s t : ℕ} (hst : s ≤ t)
    (hN : 0 < Fintype.card G) :
    (#{ω : Roles G | Passes s ω e ∧ ¬ IsTypical t (keyLabel ω e)} : ℝ) ≤
      2 * 6 ^ Fintype.card G * Real.exp (-(((t + 1 - s : ℕ) : ℝ) ^ 2 / (2 * Fintype.card G))) := by
  set a : ℝ := ((t + 1 - s : ℕ) : ℝ)
  set fx : G → Fin 3 → ℝ := fun g k => ((Symp.x e (g, k)).val : ℝ)
  set fz : G → Fin 3 → ℝ := fun g k => ((Symp.z e (g, k)).val : ℝ)
  have hsub : (univ.filter fun ω : Roles G => Passes s ω e ∧ ¬ IsTypical t (keyLabel ω e)) ⊆
      (univ.filter fun ω : Roles G => a ≤ ∑ g, (fx g (ω g 0) - fx g (ω g 1))) ∪
        (univ.filter fun ω : Roles G => a ≤ ∑ g, (fz g (ω g 0) - fz g (ω g 2))) := by
    intro ω hω
    simp only [mem_filter, mem_univ, true_and, Passes, IsTypical, not_and_or, not_le] at hω
    obtain ⟨⟨hb, hp⟩, hx | hz⟩ := hω
    · refine mem_union_left _ (mem_filter.2 ⟨mem_univ _, ?_⟩)
      exact le_sum_sub_of_lt (b := fun g k => Symp.x e (g, k)) hst hb hx
    · refine mem_union_right _ (mem_filter.2 ⟨mem_univ _, ?_⟩)
      exact le_sum_sub_of_lt (b := fun g k => Symp.z e (g, k)) hst hp hz
  have hfx0 : ∀ g k, 0 ≤ fx g k := fun _ _ => Nat.cast_nonneg _
  have hfz0 : ∀ g k, 0 ≤ fz g k := fun _ _ => Nat.cast_nonneg _
  have hfx1 : ∀ g k, fx g k ≤ 1 := fun _ _ => val_le_one _
  have hfz1 : ∀ g k, fz g k ≤ 1 := fun _ _ => val_le_one _
  have ha : 0 ≤ a := Nat.cast_nonneg _
  calc (#{ω : Roles G | Passes s ω e ∧ ¬ IsTypical t (keyLabel ω e)} : ℝ)
      ≤ (#((univ.filter fun ω : Roles G => a ≤ ∑ g, (fx g (ω g 0) - fx g (ω g 1))) ∪
          (univ.filter fun ω : Roles G => a ≤ ∑ g, (fz g (ω g 0) - fz g (ω g 2)))) : ℝ) := by
        exact_mod_cast card_le_card hsub
    _ ≤ (#(univ.filter fun ω : Roles G => a ≤ ∑ g, (fx g (ω g 0) - fx g (ω g 1))) : ℝ) +
          #(univ.filter fun ω : Roles G => a ≤ ∑ g, (fz g (ω g 0) - fz g (ω g 2))) := by
        exact_mod_cast card_union_le _ _
    _ ≤ 6 ^ Fintype.card G * Real.exp (-(a ^ 2 / (2 * Fintype.card G))) +
          6 ^ Fintype.card G * Real.exp (-(a ^ 2 / (2 * Fintype.card G))) :=
        add_le_add (card_le_exp_sq fx hfx0 hfx1 0 1 ha hN) (card_le_exp_sq fz hfz0 hfz1 0 2 ha hN)
    _ = _ := by ring

/-- **Parameter estimation against an arbitrary attack.** For every law `P` of the Bell label
of the transmitted pairs (fixed by Eve before the roles are drawn), the probability over the
roles and the label that the test passes while the key pairs are not typical is at most
`2 exp (-(t + 1 - s)² / (2 N))` times the total mass of `P`. -/
theorem sum_passes_not_typical_le (P : Symp (G × Fin 3) F2 → ℝ) (hP : ∀ e, 0 ≤ P e)
    {s t : ℕ} (hst : s ≤ t) (hN : 0 < Fintype.card G) :
    ((6 : ℝ) ^ Fintype.card G)⁻¹ * ∑ ω : Roles G, ∑ e,
        (if Passes s ω e ∧ ¬ IsTypical t (keyLabel ω e) then P e else 0) ≤
      (∑ e, P e) * (2 * Real.exp (-(((t + 1 - s : ℕ) : ℝ) ^ 2 / (2 * Fintype.card G)))) := by
  have h6 : (0 : ℝ) < 6 ^ Fintype.card G := by positivity
  rw [inv_mul_le_iff₀ h6, Finset.sum_comm, sum_mul, mul_sum]
  refine sum_le_sum fun e _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have := card_passes_not_typical_le e hst hN
  nlinarith [hP e]

end Estimation

/-! ### The Chebyshev bound for a fixed number of tested positions -/

section Chebyshev

open ShorPreskill

variable {α : Type} [Fintype α] [DecidableEq α]

/-- **Random sampling against an arbitrary attack** (the polynomial bound of
`ShorPreskill.card_rate_deviation_le`, averaged over a law `P` of error sets fixed before the
test set is drawn): the probability that the error rate on `m` uniformly random tested positions
and the error rate on the others differ by at least `δ` is at most
`N² / (4 (N - 1) m (N - m) δ²)` times the mass of `P`. -/
theorem sum_card_rate_deviation_le (P : Finset α → ℝ) (hP : ∀ E, 0 ≤ P E) {m : ℕ} (hm : 0 < m)
    (hmN : m < Fintype.card α) {δ : ℝ} (hδ : 0 < δ) :
    (((Fintype.card α).choose m : ℕ) : ℝ)⁻¹ * ∑ T ∈ testSets α m, ∑ E,
        (if δ ≤ |(#(E ∩ T) : ℝ) / m - (#(E \ T) : ℝ) / ((Fintype.card α : ℝ) - m)| then P E
          else 0) ≤
      (∑ E, P E) * ((Fintype.card α : ℝ) ^ 2 /
        (4 * ((Fintype.card α : ℝ) - 1) * m * ((Fintype.card α : ℝ) - m) * δ ^ 2)) := by
  set N : ℝ := (Fintype.card α : ℝ) with hNdef
  have hC : (0 : ℝ) < ((Fintype.card α).choose m : ℕ) := by
    exact_mod_cast Nat.choose_pos hmN.le
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hNm : (0 : ℝ) < N - m := by
    have : (m : ℝ) < N := by rw [hNdef]; exact_mod_cast hmN
    linarith
  have hN1 : (0 : ℝ) < N - 1 := by
    have : (1 : ℝ) < N := by rw [hNdef]; exact_mod_cast (show 1 < Fintype.card α by omega)
    linarith
  rw [inv_mul_le_iff₀ hC, Finset.sum_comm, sum_mul, mul_sum]
  refine sum_le_sum fun E _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have h1 := card_rate_deviation_le E hm hmN hδ
  have hw : (#E : ℝ) * (N - #E) ≤ N ^ 2 / 4 := by nlinarith [sq_nonneg (N - 2 * #E)]
  have hden : (0 : ℝ) < (N - 1) * m * (N - m) * δ ^ 2 := by positivity
  have h2 : ((Fintype.card α).choose m : ℕ) * ((#E : ℝ) * (N - #E)) /
      ((N - 1) * m * (N - m) * δ ^ 2) ≤
      ((Fintype.card α).choose m : ℕ) * (N ^ 2 / (4 * (N - 1) * m * (N - m) * δ ^ 2)) := by
    rw [div_le_iff₀ hden]
    have : ((Fintype.card α).choose m : ℕ) * (N ^ 2 / (4 * (N - 1) * m * (N - m) * δ ^ 2)) *
        ((N - 1) * m * (N - m) * δ ^ 2) = ((Fintype.card α).choose m : ℕ) * (N ^ 2 / 4) := by
      field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_left hw hC.le
  have h3 := h1.trans h2
  nlinarith [hP E]

end Chebyshev

/-! ### Random invertible matrices over `𝔽₂` -/

section RandomMatrix

variable {G : Type} [Fintype G] [DecidableEq G]

/-- **The general linear group acts transitively on the nonzero vectors**: for nonzero `u` and
`w` there is an invertible matrix `h` with `h u = w`. -/
theorem exists_unit_mulVec_eq {u w : G → F2} (hu : u ≠ 0) (hw : w ≠ 0) :
    ∃ h : (Matrix G G F2)ˣ, (h : Matrix G G F2) *ᵥ u = w := by
  let f : (F2 ∙ u) ≃ₗ[F2] (F2 ∙ w) :=
    (LinearEquiv.toSpanNonzeroSingleton F2 (G → F2) u hu).symm ≪≫ₗ
      LinearEquiv.toSpanNonzeroSingleton F2 (G → F2) w hw
  obtain ⟨g, hg⟩ := Submodule.exists_linearEquiv_restrict_eq f
  have hgu : g u = w := by
    have h1 := hg ⟨u, Submodule.mem_span_singleton_self u⟩
    have h2 : f ⟨u, Submodule.mem_span_singleton_self u⟩ =
        ⟨w, Submodule.mem_span_singleton_self w⟩ := by
      simp only [f, LinearEquiv.trans_apply]
      rw [← LinearEquiv.toSpanNonzeroSingleton_one F2 (G → F2) u hu,
        LinearEquiv.symm_apply_apply, LinearEquiv.toSpanNonzeroSingleton_one]
    rw [h2] at h1
    exact h1.symm
  refine ⟨⟨LinearMap.toMatrix' g.toLinearMap, LinearMap.toMatrix' g.symm.toLinearMap, ?_, ?_⟩,
    ?_⟩
  · rw [← LinearMap.toMatrix'_comp, g.comp_symm, LinearMap.toMatrix'_id]
  · rw [← LinearMap.toMatrix'_comp, g.symm_comp, LinearMap.toMatrix'_id]
  · change LinearMap.toMatrix' g.toLinearMap *ᵥ u = w
    rw [LinearMap.toMatrix'_mulVec, LinearEquiv.coe_toLinearMap, hgu]

/-- An invertible matrix maps a nonzero vector to a nonzero vector. -/
theorem mulVec_ne_zero (M : (Matrix G G F2)ˣ) {u : G → F2} (hu : u ≠ 0) :
    (M : Matrix G G F2) *ᵥ u ≠ 0 := by
  intro h
  apply hu
  have : ((M⁻¹ : (Matrix G G F2)ˣ) : Matrix G G F2) *ᵥ ((M : Matrix G G F2) *ᵥ u) = u := by
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
  rw [← this, h, Matrix.mulVec_zero]

/-- For a nonzero `u`, the invertible matrices mapping `u` to a given nonzero `w` are as many as
those fixing `u`: `M u` is uniformly distributed on the nonzero vectors. -/
theorem card_mulVec_eq_eq {u w : G → F2} (hu : u ≠ 0) (hw : w ≠ 0) :
    #{M : (Matrix G G F2)ˣ | (M : Matrix G G F2) *ᵥ u = w} =
      #{M : (Matrix G G F2)ˣ | (M : Matrix G G F2) *ᵥ u = u} := by
  obtain ⟨h, hh⟩ := exists_unit_mulVec_eq hu hw
  symm
  refine card_bij (fun M _ => h * M) ?_ ?_ ?_
  · intro M hM
    simp only [mem_filter, mem_univ, true_and] at hM ⊢
    rw [Units.val_mul, ← Matrix.mulVec_mulVec, hM, hh]
  · intro M₁ _ M₂ _ h12
    exact mul_left_cancel h12
  · intro M hM
    refine ⟨h⁻¹ * M, ?_, by simp⟩
    simp only [mem_filter, mem_univ, true_and] at hM ⊢
    rw [Units.val_mul, ← Matrix.mulVec_mulVec, hM, ← hh, Matrix.mulVec_mulVec, ← Units.val_mul,
      inv_mul_cancel, Units.val_one, Matrix.one_mulVec]

/-- Counting invertible matrices through the image `M u` of a nonzero vector. -/
theorem card_filter_mulVec (Q : (G → F2) → Prop) [DecidablePred Q] {u : G → F2} (hu : u ≠ 0) :
    #{M : (Matrix G G F2)ˣ | Q ((M : Matrix G G F2) *ᵥ u)} =
      #{w : G → F2 | Q w ∧ w ≠ 0} * #{M : (Matrix G G F2)ˣ | (M : Matrix G G F2) *ᵥ u = u} := by
  rw [card_eq_sum_card_fiberwise (f := fun M : (Matrix G G F2)ˣ => (M : Matrix G G F2) *ᵥ u)
    (t := univ.filter fun w => Q w ∧ w ≠ 0) ?_]
  · rw [card_eq_sum_ones (univ.filter fun w => Q w ∧ w ≠ 0), sum_mul, one_mul]
    refine sum_congr rfl fun w hw => ?_
    have hw' := (mem_filter.1 hw).2
    rw [← card_mulVec_eq_eq hu hw'.2, filter_filter]
    congr 1
    ext M
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨_, h⟩
      exact h
    · intro h
      exact ⟨h ▸ hw'.1, h⟩
  · intro M hM
    rw [mem_coe, mem_filter] at hM
    rw [mem_coe, mem_filter]
    exact ⟨mem_univ _, hM.2, mulVec_ne_zero M hu⟩

/-- The words vanishing on a set `S` of positions number at most `2^(n - |S|)`. -/
theorem card_restrict_eq_zero_le (S : Finset G) :
    #{w : G → F2 | ∀ b ∈ S, w b = 0} ≤ 2 ^ (Fintype.card G - #S) := by
  have hinj : Set.InjOn (fun w : G → F2 => fun i : {i // i ∉ S} => w i)
      ↑(univ.filter fun w : G → F2 => ∀ b ∈ S, w b = 0) := by
    intro w₁ h₁ w₂ h₂ h
    funext i
    by_cases hi : i ∈ S
    · simp only [coe_filter, mem_univ, true_and] at h₁ h₂
      rw [h₁ i hi, h₂ i hi]
    · exact congrFun h ⟨i, hi⟩
  calc #{w : G → F2 | ∀ b ∈ S, w b = 0}
      ≤ #(univ : Finset ({i // i ∉ S} → F2)) :=
        card_le_card_of_injOn _ (fun _ _ => mem_univ _) hinj
    _ = 2 ^ (Fintype.card G - #S) := by
        rw [card_univ, Fintype.card_fun, ZMod.card, Fintype.card_subtype_compl,
          Fintype.card_coe]

/-- **Random invertible matrices annihilate a fixed nonzero vector on `S` rarely**: for `u ≠ 0`,
the number of invertible `M` with `(M u)_b = 0` for all `b ∈ S` is at most `|GL| / 2^|S|`. -/
theorem card_mulVec_restrict_eq_zero_mul_le {u : G → F2} (hu : u ≠ 0) (S : Finset G) :
    #{M : (Matrix G G F2)ˣ | ∀ b ∈ S, ((M : Matrix G G F2) *ᵥ u) b = 0} * 2 ^ #S ≤
      Fintype.card (Matrix G G F2)ˣ := by
  set c := #{M : (Matrix G G F2)ˣ | (M : Matrix G G F2) *ᵥ u = u}
  have hall := card_filter_mulVec (fun _ => True) hu
  have hS := card_filter_mulVec (fun w => ∀ b ∈ S, w b = 0) hu
  have hall' : #{M : (Matrix G G F2)ˣ | True} = Fintype.card (Matrix G G F2)ˣ := by simp
  rw [hall'] at hall
  have hnz : #{w : G → F2 | True ∧ w ≠ 0} = 2 ^ Fintype.card G - 1 := by
    simp only [true_and]
    rw [filter_ne', card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fun, ZMod.card]
  have hW : #{w : G → F2 | (∀ b ∈ S, w b = 0) ∧ w ≠ 0} + 1 ≤ 2 ^ (Fintype.card G - #S) := by
    have h0 : (0 : G → F2) ∈ univ.filter fun w : G → F2 => ∀ b ∈ S, w b = 0 := by simp
    have : #{w : G → F2 | (∀ b ∈ S, w b = 0) ∧ w ≠ 0} + 1 =
        #{w : G → F2 | ∀ b ∈ S, w b = 0} := by
      rw [← filter_filter, filter_ne', card_erase_of_mem h0]
      have : 0 < #{w : G → F2 | ∀ b ∈ S, w b = 0} := card_pos.2 ⟨0, h0⟩
      omega
    rw [this]
    exact card_restrict_eq_zero_le S
  have hSn : #S ≤ Fintype.card G := card_le_univ S
  have hpow : 2 ^ (Fintype.card G - #S) * 2 ^ #S = 2 ^ Fintype.card G := by
    rw [← pow_add, Nat.sub_add_cancel hSn]
  have h1 : (#{w : G → F2 | (∀ b ∈ S, w b = 0) ∧ w ≠ 0} + 1) * 2 ^ #S ≤ 2 ^ Fintype.card G := by
    rw [← hpow]
    exact Nat.mul_le_mul_right _ hW
  have h2 : #{w : G → F2 | (∀ b ∈ S, w b = 0) ∧ w ≠ 0} * 2 ^ #S ≤ 2 ^ Fintype.card G - 1 := by
    have : 1 ≤ 2 ^ #S := Nat.one_le_two_pow
    rw [add_mul, one_mul] at h1
    omega
  rw [hS, hall, hnz, mul_right_comm]
  exact Nat.mul_le_mul_right _ h2

/-- The **inverse transpose** of an invertible matrix. -/
def invTranspose (M : (Matrix G G F2)ˣ) : (Matrix G G F2)ˣ :=
  ⟨((M⁻¹ : (Matrix G G F2)ˣ) : Matrix G G F2)ᵀ, (M : Matrix G G F2)ᵀ,
    by rw [← Matrix.transpose_mul, M.mul_inv, Matrix.transpose_one],
    by rw [← Matrix.transpose_mul, M.inv_mul, Matrix.transpose_one]⟩

theorem invTranspose_invTranspose (M : (Matrix G G F2)ˣ) : invTranspose (invTranspose M) = M := by
  ext i j
  simp [invTranspose]

/-- The inverse transpose is a bijection of the general linear group, so it preserves counts. -/
theorem card_filter_invTranspose (Q : (Matrix G G F2)ˣ → Prop) [DecidablePred Q] :
    #{M : (Matrix G G F2)ˣ | Q (invTranspose M)} = #{M : (Matrix G G F2)ˣ | Q M} := by
  refine card_bij (fun M _ => invTranspose M) ?_ ?_ ?_
  · intro M hM
    simpa using hM
  · intro M₁ _ M₂ _ h
    rw [← invTranspose_invTranspose M₁, h, invTranspose_invTranspose]
  · intro M hM
    exact ⟨invTranspose M, by simpa [invTranspose_invTranspose] using hM,
      invTranspose_invTranspose M⟩

end RandomMatrix

/-! ### Random CSS codes and typical-set decoding -/

section RandomCSS

variable {G : Type} [Fintype G] [DecidableEq G]

/-- The `Z` checks of the random CSS code: the rows of `M` indexed by `R`. -/
def zChecks (M : (Matrix G G F2)ˣ) (R : Finset G) : Matrix R G F2 :=
  fun b j => (M : Matrix G G F2) b j

/-- The `X` checks of the random CSS code: the rows of `(M⁻¹)ᵀ` indexed by `R`. -/
def xChecks (M : (Matrix G G F2)ˣ) (R : Finset G) : Matrix R G F2 :=
  fun a j => ((M⁻¹ : (Matrix G G F2)ˣ) : Matrix G G F2) j a

/-- **The checks commute**: for disjoint row sets, `H_X H_Zᵀ = 0`, because `M M⁻¹ = 1`. -/
theorem xChecks_mul_transpose_zChecks (M : (Matrix G G F2)ˣ) {RX RZ : Finset G}
    (h : Disjoint RX RZ) : xChecks M RX * (zChecks M RZ)ᵀ = 0 := by
  ext a b
  have hab : (b : G) ≠ a := fun hba => Finset.disjoint_left.1 h a.property (hba ▸ b.property)
  have hM := congrFun (congrFun M.mul_inv b) a
  rw [Matrix.mul_apply, Matrix.one_apply_ne hab] at hM
  simp only [Matrix.mul_apply, Matrix.transpose_apply, xChecks, zChecks, Matrix.zero_apply]
  rw [← hM]
  exact sum_congr rfl fun j _ => mul_comm _ _

/-- The `Z` syndrome of `u` vanishes exactly when `M u` vanishes on `R`. -/
theorem zChecks_mulVec_eq_zero_iff (M : (Matrix G G F2)ˣ) (R : Finset G) (u : G → F2) :
    zChecks M R *ᵥ u = 0 ↔ ∀ b ∈ R, ((M : Matrix G G F2) *ᵥ u) b = 0 := by
  rw [funext_iff]
  exact ⟨fun h b hb => h ⟨b, hb⟩, fun h b => h b b.property⟩

/-- The `X` syndrome of `u` vanishes exactly when `(M⁻¹)ᵀ u` vanishes on `R`. -/
theorem xChecks_mulVec_eq_zero_iff (M : (Matrix G G F2)ˣ) (R : Finset G) (u : G → F2) :
    xChecks M R *ᵥ u = 0 ↔ ∀ a ∈ R, ((invTranspose M : Matrix G G F2) *ᵥ u) a = 0 := by
  rw [funext_iff]
  exact ⟨fun h a ha => h ⟨a, ha⟩, fun h a => h a a.property⟩

/-- For `u ≠ 0`, at most the fraction `2^{-|R|}` of the codes have `u` with trivial `Z`
syndrome. -/
theorem card_zChecks_mulVec_eq_zero_mul_le {u : G → F2} (hu : u ≠ 0) (R : Finset G) :
    #{M : (Matrix G G F2)ˣ | zChecks M R *ᵥ u = 0} * 2 ^ #R ≤ Fintype.card (Matrix G G F2)ˣ := by
  simp only [zChecks_mulVec_eq_zero_iff]
  exact card_mulVec_restrict_eq_zero_mul_le hu R

/-- For `u ≠ 0`, at most the fraction `2^{-|R|}` of the codes have `u` with trivial `X`
syndrome. -/
theorem card_xChecks_mulVec_eq_zero_mul_le {u : G → F2} (hu : u ≠ 0) (R : Finset G) :
    #{M : (Matrix G G F2)ˣ | xChecks M R *ᵥ u = 0} * 2 ^ #R ≤ Fintype.card (Matrix G G F2)ˣ := by
  have h := card_filter_invTranspose
    (fun M : (Matrix G G F2)ˣ => ∀ a ∈ R, ((M : Matrix G G F2) *ᵥ u) a = 0)
  simp only [xChecks_mulVec_eq_zero_iff]
  rw [h]
  exact card_mulVec_restrict_eq_zero_mul_le hu R

/-- The **random CSS code** with `X` checks the rows `RX` of `(M⁻¹)ᵀ` and `Z` checks the rows `RZ`
of `M`. -/
def cssCode (M : (Matrix G G F2)ˣ) (RX RZ : Finset G) (h : Disjoint RX RZ) : CSSCode G :=
  CSSCode.ofCheck (xChecks M RX) (zChecks M RZ) (xChecks_mul_transpose_zChecks M h)

/-- The random CSS code encodes at least `n - |R_X| - |R_Z|` qubits: the key has at least that
many bits. -/
theorem numLogical_cssCode_add_le (M : (Matrix G G F2)ˣ) {RX RZ : Finset G} (h : Disjoint RX RZ) :
    Fintype.card G ≤ (cssCode M RX RZ h).toStabCode.numLogical + #RX + #RZ := by
  have h0 := CSSCode.numLogical_ofCheck_add (xChecks M RX) (zChecks M RZ)
    (xChecks_mul_transpose_zChecks M h)
  have h1 := Matrix.rank_le_card_height (xChecks M RX)
  have h2 := Matrix.rank_le_card_height (zChecks M RZ)
  rw [Fintype.card_coe] at h1 h2
  rw [cssCode]
  omega

open Classical in
/-- **Typical-set decoding**: the syndrome `s` is decoded to some word of weight at most `t` with
that syndrome, if there is one. -/
noncomputable def typDecoder {R : Type} [Fintype R] (H : Matrix R G F2) (t : ℕ) (s : R → F2) :
    G → F2 :=
  if h : ∃ x : G → F2, hammingNorm x ≤ t ∧ H *ᵥ x = s then h.choose else 0

/-- Typical-set decoding recovers every word of weight at most `t` that no other such word
shares its syndrome with. -/
theorem typDecoder_eq {R : Type} [Fintype R] (H : Matrix R G F2) {t : ℕ} {x : G → F2}
    (hx : hammingNorm x ≤ t)
    (huniq : ∀ y : G → F2, hammingNorm y ≤ t → H *ᵥ y = H *ᵥ x → y = x) :
    typDecoder H t (H *ᵥ x) = x := by
  classical
  have h : ∃ y : G → F2, hammingNorm y ≤ t ∧ H *ᵥ y = H *ᵥ x := ⟨x, hx, rfl⟩
  unfold typDecoder
  split_ifs
  exact huniq _ h.choose_spec.1 h.choose_spec.2

/-- The random CSS code **corrects** the Bell label `v` with threshold `t`: typical-set decoding
of the `Z` syndrome recovers the bit flips and of the `X` syndrome the phase flips. -/
def Decodes (M : (Matrix G G F2)ˣ) (RX RZ : Finset G) (t : ℕ) (v : Symp G F2) : Prop :=
  typDecoder (zChecks M RZ) t (zChecks M RZ *ᵥ Symp.x v) = Symp.x v ∧
    typDecoder (xChecks M RX) t (xChecks M RX *ᵥ Symp.z v) = Symp.z v

/-- The words of weight at most `t` number `V(n, t)`. -/
theorem card_hammingNorm_le (t : ℕ) :
    #{y : G → F2 | hammingNorm y ≤ t} = hammingBallCard 2 (Fintype.card G) t := by
  have h := card_hammingDist_le (0 : G → F2) t
  simp only [hammingDist_zero_left, ZMod.card] at h
  exact h

/-- **Confusable errors are rare.** If for every nonzero `u` at most the fraction `2^{-r}` of the
codes `H M` annihilate `u`, then for a fixed `x` at most the fraction `V(n, t) 2^{-r}` of the codes
give some other word of weight at most `t` the syndrome of `x`. -/
theorem card_confusable_mul_le {R : Type} [Fintype R] (H : (Matrix G G F2)ˣ → Matrix R G F2)
    {r : ℕ} (hH : ∀ u : G → F2, u ≠ 0 →
      #{M : (Matrix G G F2)ˣ | H M *ᵥ u = 0} * 2 ^ r ≤ Fintype.card (Matrix G G F2)ˣ)
    (x : G → F2) (t : ℕ) :
    #{M : (Matrix G G F2)ˣ | ∃ y : G → F2, hammingNorm y ≤ t ∧ H M *ᵥ y = H M *ᵥ x ∧ y ≠ x} *
        2 ^ r ≤ hammingBallCard 2 (Fintype.card G) t * Fintype.card (Matrix G G F2)ˣ := by
  set B := univ.filter fun y : G → F2 => hammingNorm y ≤ t
  have hsub : (univ.filter fun M : (Matrix G G F2)ˣ =>
      ∃ y : G → F2, hammingNorm y ≤ t ∧ H M *ᵥ y = H M *ᵥ x ∧ y ≠ x) ⊆
      (B.erase x).biUnion fun y => univ.filter fun M : (Matrix G G F2)ˣ => H M *ᵥ (y - x) = 0 := by
    intro M hM
    simp only [mem_filter, mem_univ, true_and] at hM
    obtain ⟨y, hy, hyx, hne⟩ := hM
    refine mem_biUnion.2 ⟨y, mem_erase.2 ⟨hne, by simp [B, hy]⟩, ?_⟩
    simp [Matrix.mulVec_sub, hyx]
  calc #{M : (Matrix G G F2)ˣ | ∃ y : G → F2, hammingNorm y ≤ t ∧ H M *ᵥ y = H M *ᵥ x ∧ y ≠ x} *
        2 ^ r
      ≤ (∑ y ∈ B.erase x, #{M : (Matrix G G F2)ˣ | H M *ᵥ (y - x) = 0}) * 2 ^ r :=
        Nat.mul_le_mul_right _ ((card_le_card hsub).trans card_biUnion_le)
    _ = ∑ y ∈ B.erase x, #{M : (Matrix G G F2)ˣ | H M *ᵥ (y - x) = 0} * 2 ^ r := sum_mul _ _ _
    _ ≤ ∑ _y ∈ B.erase x, Fintype.card (Matrix G G F2)ˣ :=
        sum_le_sum fun y hy => hH _ (sub_ne_zero.2 (ne_of_mem_erase hy))
    _ = #(B.erase x) * Fintype.card (Matrix G G F2)ˣ := by rw [sum_const, smul_eq_mul]
    _ ≤ hammingBallCard 2 (Fintype.card G) t * Fintype.card (Matrix G G F2)ˣ := by
        rw [← card_hammingNorm_le]
        exact Nat.mul_le_mul_right _ (card_erase_le)

open Classical in
/-- **Random CSS codes correct typical errors** (Shor-Preskill 2000). For a typical Bell label `v`
(at most `t` bit flips and at most `t` phase flips) the fraction of codes of the ensemble that
fail to correct it by typical-set decoding is at most `V(n, t) (2^{-|R_Z|} + 2^{-|R_X|})`. -/
theorem card_not_decodes_le (RX RZ : Finset G) {t : ℕ} {v : Symp G F2} (hv : IsTypical t v) :
    (#{M : (Matrix G G F2)ˣ | ¬ Decodes M RX RZ t v} : ℝ) ≤
      hammingBallCard 2 (Fintype.card G) t * Fintype.card (Matrix G G F2)ˣ *
        (((2 : ℝ) ^ #RZ)⁻¹ + ((2 : ℝ) ^ #RX)⁻¹) := by
  have hZ := card_confusable_mul_le (fun M => zChecks M RZ)
    (fun u hu => card_zChecks_mulVec_eq_zero_mul_le hu RZ) (Symp.x v) t
  have hX := card_confusable_mul_le (fun M => xChecks M RX)
    (fun u hu => card_xChecks_mulVec_eq_zero_mul_le hu RX) (Symp.z v) t
  set A := univ.filter fun M : (Matrix G G F2)ˣ => ∃ y : G → F2, hammingNorm y ≤ t ∧
    zChecks M RZ *ᵥ y = zChecks M RZ *ᵥ Symp.x v ∧ y ≠ Symp.x v
  set B := univ.filter fun M : (Matrix G G F2)ˣ => ∃ y : G → F2, hammingNorm y ≤ t ∧
    xChecks M RX *ᵥ y = xChecks M RX *ᵥ Symp.z v ∧ y ≠ Symp.z v
  have hsub : (univ.filter fun M : (Matrix G G F2)ˣ => ¬ Decodes M RX RZ t v) ⊆ A ∪ B := by
    intro M hM
    simp only [A, B, mem_filter, mem_univ, true_and, mem_union] at hM ⊢
    by_contra hcon
    push Not at hcon
    exact hM ⟨typDecoder_eq _ hv.1 fun y hy hyx => hcon.1 y hy hyx,
      typDecoder_eq _ hv.2 fun y hy hyx => hcon.2 y hy hyx⟩
  have hc : (#(univ.filter fun M : (Matrix G G F2)ˣ => ¬ Decodes M RX RZ t v) : ℝ) ≤
      (#A : ℝ) + #B := by
    exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
  have h2Z : (0 : ℝ) < 2 ^ #RZ := by positivity
  have h2X : (0 : ℝ) < 2 ^ #RX := by positivity
  have hA : (#A : ℝ) ≤ hammingBallCard 2 (Fintype.card G) t * Fintype.card (Matrix G G F2)ˣ *
      ((2 : ℝ) ^ #RZ)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ h2Z]
    exact_mod_cast hZ
  have hB : (#B : ℝ) ≤ hammingBallCard 2 (Fintype.card G) t * Fintype.card (Matrix G G F2)ˣ *
      ((2 : ℝ) ^ #RX)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ h2X]
    exact_mod_cast hX
  rw [mul_add]
  linarith

end RandomCSS

/-! ### End to end -/

section EndToEnd

variable {G : Type} [Fintype G] [DecidableEq G]

open Classical in
/-- **BB84 in the form of Shor and Preskill, the classical bound.** Let `P` be any law of the Bell
label of the `3 N` transmitted pairs (Eve's attack). The roles `ω` and then the CSS code `M` are
drawn uniformly after the transmission. The probability that the test with threshold `s` passes
but typical-set decoding with threshold `t ≥ s` does not correct the Bell label of the key pairs
is at most `2 exp (-(t + 1 - s)² / (2 N)) + V(N, t) (2^{-|R_Z|} + 2^{-|R_X|})`. -/
theorem average_passes_not_decodes_le (P : Symp (G × Fin 3) F2 → ℝ) (hP : ∀ e, 0 ≤ P e)
    (hP1 : ∑ e, P e = 1) {s t : ℕ} (hst : s ≤ t) (hN : 0 < Fintype.card G)
    (RX RZ : Finset G) :
    ((6 : ℝ) ^ Fintype.card G * Fintype.card (Matrix G G F2)ˣ)⁻¹ *
        ∑ ω : Roles G, ∑ M : (Matrix G G F2)ˣ, ∑ e,
          (if Passes s ω e ∧ ¬ Decodes M RX RZ t (keyLabel ω e) then P e else 0) ≤
      2 * Real.exp (-(((t + 1 - s : ℕ) : ℝ) ^ 2 / (2 * Fintype.card G))) +
        hammingBallCard 2 (Fintype.card G) t * (((2 : ℝ) ^ #RZ)⁻¹ + ((2 : ℝ) ^ #RX)⁻¹) := by
  set NG : ℝ := (Fintype.card (Matrix G G F2)ˣ : ℝ) with hNGdef
  set c : ℝ := ((2 : ℝ) ^ #RZ)⁻¹ + ((2 : ℝ) ^ #RX)⁻¹
  set V : ℝ := (hammingBallCard 2 (Fintype.card G) t : ℝ) with hVdef
  have hNG : 0 < NG := by
    have : 0 < Fintype.card (Matrix G G F2)ˣ := Fintype.card_pos
    rw [hNGdef]
    exact_mod_cast this
  have h6 : (0 : ℝ) < 6 ^ Fintype.card G := by positivity
  have hsplit : ∀ ω M e, (if Passes s ω e ∧ ¬ Decodes M RX RZ t (keyLabel ω e) then P e else 0) ≤
      (if Passes s ω e ∧ ¬ IsTypical t (keyLabel ω e) then P e else 0) +
        (if IsTypical t (keyLabel ω e) ∧ ¬ Decodes M RX RZ t (keyLabel ω e) then P e else 0) := by
    intro ω M e
    have := hP e
    split_ifs <;> first | linarith | tauto
  -- the sampling part
  have h1 : ∑ ω : Roles G, ∑ _M : (Matrix G G F2)ˣ, ∑ e,
      (if Passes s ω e ∧ ¬ IsTypical t (keyLabel ω e) then P e else 0) ≤
      NG * (6 ^ Fintype.card G *
        (2 * Real.exp (-(((t + 1 - s : ℕ) : ℝ) ^ 2 / (2 * Fintype.card G))))) := by
    simp only [sum_const, card_univ, nsmul_eq_mul]
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ hNG.le
    have := sum_passes_not_typical_le P hP hst hN
    rw [hP1, one_mul, inv_mul_le_iff₀ h6] at this
    exact this
  -- the coding part
  have h2 : ∑ ω : Roles G, ∑ M : (Matrix G G F2)ˣ, ∑ e,
      (if IsTypical t (keyLabel ω e) ∧ ¬ Decodes M RX RZ t (keyLabel ω e) then P e else 0) ≤
      6 ^ Fintype.card G * (V * NG * c) := by
    have hω : ∀ ω : Roles G, ∑ M : (Matrix G G F2)ˣ, ∑ e,
        (if IsTypical t (keyLabel ω e) ∧ ¬ Decodes M RX RZ t (keyLabel ω e) then P e else 0) ≤
        V * NG * c := by
      intro ω
      rw [Finset.sum_comm]
      calc ∑ e, ∑ M : (Matrix G G F2)ˣ,
            (if IsTypical t (keyLabel ω e) ∧ ¬ Decodes M RX RZ t (keyLabel ω e) then P e else 0)
          ≤ ∑ e, P e * (V * NG * c) := by
            refine sum_le_sum fun e _ => ?_
            by_cases hty : IsTypical t (keyLabel ω e)
            · simp only [hty, true_and]
              rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
              exact mul_le_mul_of_nonneg_left (card_not_decodes_le RX RZ hty) (hP e)
            · simp only [hty, false_and, ↓reduceIte, sum_const_zero]
              have : 0 ≤ V * NG * c := by positivity
              exact mul_nonneg (hP e) this
        _ = V * NG * c := by rw [← sum_mul, hP1, one_mul]
    calc _ ≤ ∑ _ω : Roles G, V * NG * c := sum_le_sum fun ω _ => hω ω
      _ = 6 ^ Fintype.card G * (V * NG * c) := by
          rw [sum_const, card_univ, nsmul_eq_mul]
          simp [card_perm_fin_three]
  have htot : ∑ ω : Roles G, ∑ M : (Matrix G G F2)ˣ, ∑ e,
      (if Passes s ω e ∧ ¬ Decodes M RX RZ t (keyLabel ω e) then P e else 0) ≤
      ∑ ω : Roles G, ∑ _M : (Matrix G G F2)ˣ, ∑ e,
        (if Passes s ω e ∧ ¬ IsTypical t (keyLabel ω e) then P e else 0) +
      ∑ ω : Roles G, ∑ M : (Matrix G G F2)ˣ, ∑ e,
        (if IsTypical t (keyLabel ω e) ∧ ¬ Decodes M RX RZ t (keyLabel ω e) then P e else 0) := by
    simp only [← sum_add_distrib]
    exact sum_le_sum fun ω _ => sum_le_sum fun M _ => sum_le_sum fun e _ => hsplit ω M e
  rw [inv_mul_le_iff₀ (by positivity)]
  calc _ ≤ _ := htot
    _ ≤ NG * (6 ^ Fintype.card G *
          (2 * Real.exp (-(((t + 1 - s : ℕ) : ℝ) ^ 2 / (2 * Fintype.card G))))) +
        6 ^ Fintype.card G * (V * NG * c) := add_le_add h1 h2
    _ = _ := by ring

end EndToEnd

/-! ### The key rate `1 - 2 H(δ)` -/

section Rate

/-- Two disjoint sets of `r` positions among `N ≥ 2 r`. -/
theorem exists_disjoint_card {N r : ℕ} (h : 2 * r ≤ N) :
    ∃ RX RZ : Finset (Fin N), Disjoint RX RZ ∧ #RX = r ∧ #RZ = r := by
  obtain ⟨RZ, -, hRZ⟩ := exists_subset_card_eq (s := (univ : Finset (Fin N))) (n := r)
    (by rw [card_univ, Fintype.card_fin]; omega)
  obtain ⟨RX, hRX, hRXc⟩ := exists_subset_card_eq (s := univ \ RZ) (n := r)
    (by rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]; omega)
  exact ⟨RX, RZ, disjoint_of_subset_left hRX sdiff_disjoint, hRXc, hRZ⟩

/-- The volume of a Hamming ball of radius `t ≤ n / 2` is at most `exp (n h(t / n))`. -/
theorem hammingBallCard_two_le {n t : ℕ} (ht : 2 * t ≤ n) :
    (hammingBallCard 2 n t : ℝ) ≤ Real.exp (n * Real.binEntropy (t / n)) := by
  have h := hammingBallCard_le_exp_qaryEntropy (q := 2) (n := n) (t := t) le_rfl (by omega)
  simpa using h

/-- A decreasing exponential in `N` tends to zero. -/
theorem tendsto_exp_neg_mul {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto (fun N : ℕ => Real.exp (-(c * N))) Filter.atTop (nhds 0) := by
  refine Real.tendsto_exp_atBot.comp ?_
  refine Filter.tendsto_neg_atTop_atBot.comp ?_
  exact (tendsto_natCast_atTop_atTop).const_mul_atTop hc

/-- **The parameters of BB84 at the key rate `1 - 2 H(δ)`**: for `δ < 1/2`, `R < 1 - 2 H₂(δ)` and
`ε > 0`, for all large `N` there are a decoding threshold `t ≥ ⌊δ N⌋` and disjoint check sets of at
most `(1 - R) N` positions together such that
`2 exp (-(t + 1 - ⌊δ N⌋)² / (2 N)) + V(N, t) (2^{-|R_Z|} + 2^{-|R_X|}) ≤ ε`. -/
theorem exists_params {δ R : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < 1 / 2) (hR0 : 0 ≤ R)
    (hR : R * Real.log 2 + 2 * Real.binEntropy δ < Real.log 2) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ (t : ℕ) (RX RZ : Finset (Fin N)), Disjoint RX RZ ∧
      ⌊δ * N⌋₊ ≤ t ∧ 0 < N ∧ 2 * t ≤ N ∧ R * N + (#RX + #RZ : ℕ) ≤ N ∧
      2 * Real.exp (-(((t + 1 - ⌊δ * N⌋₊ : ℕ) : ℝ) ^ 2 / (2 * N))) +
        hammingBallCard 2 N t * (((2 : ℝ) ^ #RZ)⁻¹ + ((2 : ℝ) ^ #RX)⁻¹) ≤ ε := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- a margin `γ` keeping the rate below `1 - 2 H(δ + γ)`
  have hev : ∀ᶠ x in nhds δ, R * Real.log 2 + 2 * Real.binEntropy x < Real.log 2 :=
    ((Real.binEntropy_continuous.const_smul (2 : ℝ)).const_add (R * Real.log 2)
      |>.tendsto δ).eventually (gt_mem_nhds (by simpa using hR))
  obtain ⟨ρ, hρ, hρev⟩ := Metric.eventually_nhds_iff.1 hev
  set γ : ℝ := min (ρ / 2) (1 / 2 - δ) with hγdef
  have hγ0 : 0 < γ := lt_min (by linarith) (by linarith)
  have hγ1 : δ + γ ≤ 1 / 2 := by linarith [min_le_right (ρ / 2) (1 / 2 - δ)]
  have hγR : R * Real.log 2 + 2 * Real.binEntropy (δ + γ) < Real.log 2 := by
    refine hρev ?_
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hγ0]
    linarith [min_le_left (ρ / 2) (1 / 2 - δ)]
  set D : ℝ := Real.log 2 - R * Real.log 2 - 2 * Real.binEntropy (δ + γ) with hDdef
  have hD : 0 < D := by linarith
  have hR1 : R < 1 := by
    have := Real.binEntropy_nonneg hδ0 (by linarith : δ ≤ 1)
    nlinarith
  -- the failure bound tends to zero
  have hlim : Filter.Tendsto (fun N : ℕ => 2 * Real.exp (-(γ ^ 2 / 2 * N)) +
      4 * Real.exp (-(D / 2 * N))) Filter.atTop (nhds 0) := by
    have h1 := (tendsto_exp_neg_mul (c := γ ^ 2 / 2) (by positivity)).const_mul 2
    have h2 := (tendsto_exp_neg_mul (c := D / 2) (by positivity)).const_mul 4
    simpa using h1.add h2
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.1 ((tendsto_order.1 hlim).2 ε hε)
  refine ⟨max N₁ 1, fun N hN => ?_⟩
  have hN1 : 1 ≤ N := le_of_max_le_right hN
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN1
  set s := ⌊δ * N⌋₊
  set t := ⌊(δ + γ) * N⌋₊
  set r := ⌊(1 - R) * N / 2⌋₊
  have hr : (r : ℝ) ≤ (1 - R) * N / 2 := Nat.floor_le (by nlinarith)
  have hr' : (1 - R) * N / 2 < r + 1 := Nat.lt_floor_add_one _
  have h2r : 2 * r ≤ N := by
    have : (2 * r : ℝ) ≤ N := by nlinarith
    exact_mod_cast this
  obtain ⟨RX, RZ, hdisj, hRX, hRZ⟩ := exists_disjoint_card h2r
  have hs : (s : ℝ) ≤ δ * N := Nat.floor_le (by positivity)
  have ht : (t : ℝ) ≤ (δ + γ) * N := Nat.floor_le (by positivity)
  have ht' : (δ + γ) * N < t + 1 := Nat.lt_floor_add_one _
  have hst : s ≤ t := Nat.floor_le_floor (by nlinarith)
  have h2t : 2 * t ≤ N := by
    have : (2 * t : ℝ) ≤ N := by nlinarith
    exact_mod_cast this
  refine ⟨t, RX, RZ, hdisj, hst, by omega, h2t, ?_, ?_⟩
  · rw [hRX, hRZ]
    push_cast
    nlinarith
  refine le_trans ?_ (hN₁ N (le_of_max_le_left hN)).le
  rw [hRX, hRZ]
  -- the sampling term
  have hgap : γ * N ≤ ((t + 1 - s : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    nlinarith
  have hterm1 : Real.exp (-(((t + 1 - s : ℕ) : ℝ) ^ 2 / (2 * N))) ≤
      Real.exp (-(γ ^ 2 / 2 * N)) := by
    apply Real.exp_le_exp.2
    rw [neg_le_neg_iff, le_div_iff₀ (by positivity)]
    have h0 : 0 ≤ γ * N := by positivity
    nlinarith [mul_self_le_mul_self h0 hgap]
  -- the coding term
  have hV : (hammingBallCard 2 N t : ℝ) ≤ Real.exp (N * Real.binEntropy (δ + γ)) := by
    refine (hammingBallCard_two_le h2t).trans (Real.exp_le_exp.2 ?_)
    refine mul_le_mul_of_nonneg_left ?_ hNr.le
    have htN : (t : ℝ) / N ≤ δ + γ := by rw [div_le_iff₀ hNr]; exact ht
    exact Real.binEntropy_strictMonoOn.monotoneOn ⟨by positivity, htN.trans (by linarith)⟩
      ⟨by linarith, by linarith⟩ htN
  have h2pow : ((2 : ℝ) ^ r)⁻¹ = Real.exp (-(r * Real.log 2)) := by
    rw [Real.exp_neg, ← Real.log_pow, Real.exp_log (by positivity)]
  have hterm2 : (hammingBallCard 2 N t : ℝ) * (((2 : ℝ) ^ r)⁻¹ + ((2 : ℝ) ^ r)⁻¹) ≤
      4 * Real.exp (-(D / 2 * N)) := by
    rw [← two_mul, h2pow]
    calc (hammingBallCard 2 N t : ℝ) * (2 * Real.exp (-(r * Real.log 2)))
        ≤ Real.exp (N * Real.binEntropy (δ + γ)) * (2 * Real.exp (-(r * Real.log 2))) :=
          mul_le_mul_of_nonneg_right hV (by positivity)
      _ = 2 * Real.exp (N * Real.binEntropy (δ + γ) - r * Real.log 2) := by
          rw [sub_eq_add_neg, Real.exp_add]
          ring
      _ ≤ 2 * Real.exp (Real.log 2 - D / 2 * N) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num)
          rw [hDdef]
          nlinarith
      _ = 4 * Real.exp (-(D / 2 * N)) := by
          rw [sub_eq_add_neg, Real.exp_add, Real.exp_log (by norm_num)]
          ring
  linarith

open Classical in
/-- **The key rate `1 - 2 H(δ)` of BB84** (Shor-Preskill 2000). Let `δ < 1/2` be the tolerated
error rate and `R ≥ 0` a rate with `R < 1 - 2 H₂(δ)`, that is `R log 2 + 2 h(δ) < log 2` in
natural units. For every `ε > 0` and all large `N` there are a decoding threshold `t` and disjoint
check sets `R_X`, `R_Z` among the `N` key positions such that every CSS code of the random
ensemble encodes at least `R N` key bits, and for **every attack** (every law `P` of the Bell
label of the `3 N` transmitted pairs) the probability that the test with threshold `⌊δ N⌋`
passes but the key pairs are not corrected is at most `ε`. -/
theorem keyRate {δ R : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < 1 / 2) (hR0 : 0 ≤ R)
    (hR : R * Real.log 2 + 2 * Real.binEntropy δ < Real.log 2) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ (t : ℕ) (RX RZ : Finset (Fin N)) (h : Disjoint RX RZ),
      (∀ M : (Matrix (Fin N) (Fin N) F2)ˣ,
        R * N ≤ (cssCode M RX RZ h).toStabCode.numLogical) ∧
      ∀ P : Symp (Fin N × Fin 3) F2 → ℝ, (∀ e, 0 ≤ P e) → ∑ e, P e = 1 →
        ((6 : ℝ) ^ N * Fintype.card (Matrix (Fin N) (Fin N) F2)ˣ)⁻¹ *
          ∑ ω : Roles (Fin N), ∑ M : (Matrix (Fin N) (Fin N) F2)ˣ, ∑ e,
            (if Passes ⌊δ * N⌋₊ ω e ∧ ¬ Decodes M RX RZ t (keyLabel ω e) then P e else 0) ≤
          ε := by
  obtain ⟨N₀, h⟩ := exists_params hδ0 hδ hR0 hR hε
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨t, RX, RZ, hdisj, hst, hN0, h2t, hk, hb⟩ := h N hN
  refine ⟨t, RX, RZ, hdisj, fun M => ?_, fun P hP hP1 => ?_⟩
  · have hk' := numLogical_cssCode_add_le M hdisj
    rw [Fintype.card_fin, add_assoc] at hk'
    rify at hk hk'
    linarith
  · have hmain := average_passes_not_decodes_le P hP hP1 hst
      (by rwa [Fintype.card_fin]) RX RZ
    rw [Fintype.card_fin] at hmain
    refine hmain.trans (le_trans (le_of_eq ?_) hb)
    ring

end Rate

end BB84
