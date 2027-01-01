/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Bounds.CSSAsymmetricSingleton
import FTQCLean.Stabilizer.Concatenation.InterleavedTensor

/-!
# A sharp rate bound at bounded component length

New converse for interleaving CSS codes. Suppose every component
has at most `m` physical qubits. To achieve sector distances `a,b`
the rate is at most `(1 - 1/m) ^ (⌈log₂ a⌉ + ⌈log₂ b⌉)`. This also
holds for degenerate components, unequal lengths, arbitrary logical
bases and any depth. See `InterleavedCapacity` for matching codes.

The proof first charges the two ceiling logarithms against the
redundancy in the asymmetric Singleton bound. Bernoulli's inequality
converts this charge into a rate bound. Exact tensor witnesses imply
that the property is preserved by interleaving.
-/

open Finset

namespace CSSCode

variable {m : ℕ} {ι : Type*} [Fintype ι]

/-- The largest possible rate at prescribed X and Z distances when
the component codes have length at most `m ≥ 2`. -/
noncomputable def maxInterleavedRate (m a b : ℕ) : ℝ :=
  (1 - 1 / (m : ℝ)) ^ (Nat.clog 2 a + Nat.clog 2 b)

theorem nonneg_factor (hm : 2 ≤ m) : 0 ≤ 1 - 1 / (m : ℝ) := by
  have h : 1 ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
  exact sub_nonneg.mpr (one_div_le_one_div_of_le (by norm_num) h |>.trans (by norm_num))

theorem maxInterleavedRate_nonneg (hm : 2 ≤ m) (a b : ℕ) : 0 ≤ maxInterleavedRate m a b :=
  pow_nonneg (nonneg_factor hm) _

private theorem clog_charge {a : ℕ} (ha : 1 ≤ a) : Nat.clog 2 a + 1 ≤ a := by
  have hp : a - 1 < 2 ^ (a - 1) := Nat.lt_two_pow_self
  have h : a ≤ 2 ^ (a - 1) := by omega
  have := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr h
  omega

theorem redundancy_cost {n k t : ℕ} (hm : 2 ≤ m) (hn : n ≤ m) (ht : k + t ≤ n) :
    (k : ℝ) ≤ n * (1 - 1 / (m : ℝ)) ^ t := by
  have hn' : (n : ℝ) ≤ m := by exact_mod_cast hn
  have ht' : (k : ℝ) + t ≤ n := by exact_mod_cast ht
  have hm' : 0 < (m : ℝ) := by positivity
  have hb := one_add_mul_le_pow (a := -(1 / (m : ℝ))) (by linarith [nonneg_factor hm]) t
  rw [← sub_eq_add_neg] at hb
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg n))
  have he : (n : ℝ) * t / m ≤ t := (div_le_iff₀ hm').mpr (by nlinarith)
  linarith [show (n : ℝ) * (1 + t * -(1 / (m : ℝ))) = n - n * t / m by ring]

/-- Each level needs at least one check per bit of distance
in each sector, rounding the two costs upwards separately. -/
theorem clog_add_le_rank (C : CSSCode ι) (hk : 0 < C.toStabCode.numLogical)
    {a b : ℕ} (hx : C.XDistGE a) (hz : C.ZDistGE b) :
    Nat.clog 2 a + Nat.clog 2 b ≤ C.toStabCode.rank := by
  have hr := C.toStabCode.rank_add_numLogical
  have h1 := distGE_toStabCode_iff.mp C.toStabCode.distGE_one
  have hx' : C.XDistGE (max a 1) :=
    fun x h hw => (lt_max_iff.mp hw).elim (hx x h) (h1.1 x h)
  have hz' : C.ZDistGE (max b 1) :=
    fun x h hw => (lt_max_iff.mp hw).elim (hz x h) (h1.2 x h)
  have hs := C.asymmetric_singleton hk hx' hz'
  have ha := (Nat.add_le_add_left (Nat.clog_mono_right 2 (le_max_left a 1)) 1)
  have hb := (Nat.add_le_add_left (Nat.clog_mono_right 2 (le_max_left b 1)) 1)
  have := clog_charge (le_max_right a 1)
  have := clog_charge (le_max_right b 1)
  omega

theorem clog_two_mul_le (a b : ℕ) :
    Nat.clog 2 (a * b) ≤ Nat.clog 2 a + Nat.clog 2 b := by
  rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2), pow_add]
  exact Nat.mul_le_mul (Nat.le_pow_clog (by decide : 1 < 2) _) (Nat.le_pow_clog (by decide) _)

variable {Q K : ℕ → Type} [∀ i, Fintype (Q i)] [∀ i, Fintype (K i)]
  [∀ i, DecidableEq (K i)] (C : ∀ i, CSSCode (Q i)) {lx lz : ∀ i, K i → Q i → F2}
  (f : ∀ i, (C i).IsLogicalBasis (lx i) (lz i))

/-- **Additive converse.** The sum of the individual component ranks
pays for the two rounded logarithms of the actual output distances. -/
theorem clog_add_le_sum_rank (L : ℕ) (hk : 0 < (iterate C f L).toStabCode.numLogical)
    {a b : ℕ} (hx : (iterate C f L).XDistGE a) (hz : (iterate C f L).ZDistGE b) :
    Nat.clog 2 a + Nat.clog 2 b ≤ ∑ i ∈ range L, (C i).toStabCode.rank := by
  induction L generalizing a b with
  | zero =>
    have h := clog_add_le_rank unitCode hk hx hz
    have hr := unitCode.toStabCode.rank_add_numLogical
    rw [numLogical_unitCode, Fintype.card_unit] at hr
    simp only [range_zero, sum_empty]
    omega
  | succ L ih =>
    let B := iterate C f L
    let g : B.IsLogicalBasis (iterBits lx L) (iterBits lz L) := isLogicalBasis_iterate C f L
    change 0 < ((C L).interleave B g).toStabCode.numLogical at hk
    rw [numLogical_interleave] at hk
    have ha := Nat.pos_of_mul_pos_right hk
    have hb := Nat.pos_of_mul_pos_left hk
    obtain ⟨x, hx'⟩ := ENat.ne_top_iff_exists.mp (mt xDistance_eq_top_iff.mp ha.ne')
    obtain ⟨y, hy'⟩ := ENat.ne_top_iff_exists.mp (mt zDistance_eq_top_iff.mp ha.ne')
    obtain ⟨u, hu'⟩ := ENat.ne_top_iff_exists.mp (mt xDistance_eq_top_iff.mp hb.ne')
    obtain ⟨v, hv'⟩ := ENat.ne_top_iff_exists.mp (mt zDistance_eq_top_iff.mp hb.ne')
    change ((C L).interleave B g).XDistGE a at hx
    change ((C L).interleave B g).ZDistGE b at hz
    rw [← le_xDistance_iff, xDistance_interleave g hx'.symm hu'.symm, Nat.cast_le] at hx
    rw [← le_zDistance_iff, zDistance_interleave g hy'.symm hv'.symm, Nat.cast_le] at hz
    have h1 := clog_add_le_rank (C L) ha (le_xDistance_iff.mp hx'.le) (le_zDistance_iff.mp hy'.le)
    have h2 := ih hb (a := u) (b := v) (le_xDistance_iff.mp hu'.le) (le_zDistance_iff.mp hv'.le)
    have := (Nat.clog_mono_right 2 hx).trans (clog_two_mul_le _ _)
    have := (Nat.clog_mono_right 2 hz).trans (clog_two_mul_le _ _)
    rw [sum_range_succ]
    omega

/-- **Rate converse.** Only the active layers are subject to the length cap. -/
theorem interleavedRateBound_iterate (hm : 2 ≤ m) (L : ℕ) (h : ∀ i < L, Fintype.card (Q i) ≤ m)
    (a b : ℕ) (hx : (iterate C f L).XDistGE a) (hz : (iterate C f L).ZDistGE b) :
    ((iterate C f L).toStabCode.numLogical : ℝ) ≤
      Fintype.card (IterIndex Q L) * maxInterleavedRate m a b := by
  by_cases hk : (iterate C f L).toStabCode.numLogical = 0
  · rw [hk, Nat.cast_zero]
    exact mul_nonneg (by positivity) (maxInterleavedRate_nonneg hm _ _)
  have hc := clog_add_le_sum_rank C f L (Nat.pos_of_ne_zero hk) hx hz
  rw [numLogical_iterate, card_iterIndex, Nat.cast_prod, Nat.cast_prod]
  have hpow := pow_le_pow_of_le_one (nonneg_factor hm) (sub_le_self _ (by positivity)) hc
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hpow (by positivity))
  rw [← prod_pow_eq_pow_sum, ← prod_mul_distrib]
  apply prod_le_prod₀ (fun _ _ => by positivity)
  intro i hi
  exact redundancy_cost hm (h i (mem_range.mp hi))
    (by rw [add_comm, (C i).toStabCode.rank_add_numLogical])

/-- Actual lengths and dimensions of iterated CSS codes under a
component length cap and two sector distance requirements. -/
inductive InterleavedParameters (m a b : ℕ) : ℕ → ℕ → Prop where
  | code {Q K : ℕ → Type} [∀ i, Fintype (Q i)] [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]
      (C : ∀ i, CSSCode (Q i)) {lx lz : ∀ i, K i → Q i → F2}
      (f : ∀ i, (C i).IsLogicalBasis (lx i) (lz i)) (L : ℕ)
      (hc : ∀ i < L, Fintype.card (Q i) ≤ m)
      (hx : (iterate C f L).XDistGE a) (hz : (iterate C f L).ZDistGE b) :
      InterleavedParameters m a b (Fintype.card (IterIndex Q L))
        (iterate C f L).toStabCode.numLogical

end CSSCode
