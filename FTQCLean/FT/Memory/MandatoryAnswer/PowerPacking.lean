/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Memory.CheckBudget.Sphere
import FTQCLean.FT.Noise.Risk.SharpAlternatives

/-!
# Lower bounds when an answer is mandatory

In the sparse regime, assigning a full support its entire allowed
probability gives an exact layer converse. If the tolerated loss
is a small fraction of the second layer, the independent check
count is at least twice the binary address length.
-/

open Finset IsLocalStochastic IsLocalStochastic.Count QHBCrude

namespace StabCode.Memory

variable {ι κ J B : Type*} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
  [Nonempty J] [DecidableEq B] {S : StabCode ι} {M : κ → Pauli ι} {p ε : ℝ}
  {block : J → B} {t : ℕ}

/-- A multiplicative form of partial packing for the sparse regime.
A decoder required to answer must assign enough syndromes to the
good labeled words, allowing only the discarded support mass. -/
theorem Reliable.power_packing (h : Reliable S M block p ε) (hm : S.IsGeneratedBy M)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (he : ε < 1) (he₀ : 0 ≤ ε) (ht : t ≤ S.numLogical)
    (hl : p * (S.numLogical - (t : ℝ) + 1) < 1) :
    Fintype.card J * p ^ t * (3 ^ t * (S.numLogical.choose t : ℝ) - 2 ^ S.rank) ≤
      ε * 3 ^ t := by
  have hh := h.layer_packing hm hp hp' he he₀ ht
  rw [sharp_eq_choose ht hp hp' hl, w, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hh
  apply le_of_mul_le_mul_right _ (by exact_mod_cast Nat.choose_pos ht :
    0 < (S.numLogical.choose t : ℝ))
  linarith only [hh]

private theorem square_pow {r : ℕ} (h : 16 ≤ r) : (4 * r) ^ 2 ≤ 2 ^ r := by
  induction r, h using Nat.le_induction with
  | base => decide
  | succ r hr ih =>
    rw [pow_succ (2 : ℕ)]
    nlinarith

/-- **Two checks per address bit.** No flags are allowed in
`Reliable`. Neither a distance assumption nor a bound on the
size of the generator list is used. -/
theorem Reliable.two_addresses (h : Reliable S M block p ε) (hm : S.IsGeneratedBy M)
    (hn : 64 ≤ Fintype.card ι) (hp : 0 < p) (hs : (Fintype.card ι : ℝ) * p ≤ 1)
    (he : ε < 1) (he₀ : 0 ≤ ε)
    (ht : ε ≤ Fintype.card J * p ^ 2 * (Fintype.card ι : ℝ) ^ 2 / 16) :
    Fintype.card ι ^ 2 ≤ 2 ^ S.rank := by
  have hk := S.rank_add_numLogical
  rcases le_total (Fintype.card ι) (4 * S.rank) with hr | hr
  · exact (Nat.pow_le_pow_left hr 2).trans (square_pow (by omega))
  have hp' : p ≤ 1 := (le_mul_of_one_le_left hp.le
    (show (1 : ℝ) ≤ Fintype.card ι by exact_mod_cast (show 1 ≤ Fintype.card ι by omega))).trans hs
  have hd : 2 ≤ S.numLogical := by omega
  have hx : (S.numLogical : ℝ) ≤ Fintype.card ι :=
    Nat.cast_le.mpr (by omega)
  have hh := h.power_packing hm hp.le hp' he he₀ hd (by
    push_cast
    linarith [mul_le_mul_of_nonneg_right hx hp.le])
  have h₁ : 3 * (Fintype.card ι : ℝ) / 4 ≤ S.numLogical := by
    rw [div_le_iff₀ (by norm_num)]
    exact_mod_cast (by omega : 3 * Fintype.card ι ≤ S.numLogical * 4)
  have h₂ : (Fintype.card ι : ℝ) / 2 ≤ S.numLogical - (1 : ℝ) := by
    linarith [show (64 : ℝ) ≤ Fintype.card ι by exact_mod_cast hn]
  have h₃ : 3 * (Fintype.card ι : ℝ) ^ 2 / 16 ≤ S.numLogical.choose 2 := by
    rw [Nat.cast_choose_two]
    linarith only [mul_le_mul h₁ h₂ (by positivity) (Nat.cast_nonneg _)]
  apply Nat.cast_le (α := ℝ) |>.mp
  push_cast
  apply le_of_mul_le_mul_left _ (by positivity : 0 < Fintype.card J * p ^ 2)
  linarith only [hh, ht, mul_le_mul_of_nonneg_left h₃
    (by positivity : 0 ≤ Fintype.card J * p ^ 2),
    show 0 ≤ Fintype.card J * p ^ 2 * (Fintype.card ι : ℝ) ^ 2 by positivity]

end StabCode.Memory
