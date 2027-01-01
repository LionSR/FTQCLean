/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.Small.SmallestCSS
import FTQCLean.Stabilizer.Concatenation.InterleavedCapacity

/-!
# A lower bound on block length at positive rate

New converse for interleaved CSS codes. A long component that contributes
more than one bit to the logarithm of the X distance must spend at least
a logarithmic number of independent checks, by the degenerate CSS Hamming
bound. This limits the benefit of using components of large distance.

For any scale `h ≥ 1`, the code has at most one bit of log distance per
`h` bits of log length, plus a correction proportional to its redundancy.
All logarithms here have base two.
-/

namespace CSSCode.Length

variable {h m a b n k : ℕ}

/-- The coefficient of the redundancy term. The two branches
correspond to short components and components of large rank. -/
def cost (h m : ℕ) := max (h * 2 ^ h) (m * (Nat.clog 2 (h + 1) + 1))

private theorem charge {r : ℕ} (hh : 0 < h) (hr : h ≤ r) (ha : a ≤ r + 1) :
    h * Nat.clog 2 a ≤ r * (Nat.clog 2 (h + 1) + 1) := by
  have hu : Nat.clog 2 a ≤ Nat.clog 2 (h + 1) + r / h := by
    rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2), pow_add]
    have h1 := Nat.lt_mul_div_succ r hh
    have h2 : r / h + 1 ≤ 2 ^ (r / h) := Nat.lt_two_pow_self
    exact ha.trans ((Nat.succ_le_of_lt h1).trans
      (Nat.mul_le_mul ((Nat.le_succ h).trans (Nat.le_pow_clog (by decide) _)) h2))
  refine (Nat.mul_le_mul_left h hu).trans ?_
  rw [Nat.mul_add, Nat.mul_add r, Nat.mul_one]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ hr) (Nat.mul_div_le r h)

variable {ι η κ : Type*} [Fintype ι] [Fintype η] [Fintype κ]

/-- The full rank dominates the logarithm of the length as soon as
one sector has distance at least three. This allows degeneracy. -/
theorem length_lt_pow_rank {C : CSSCode ι} (hx : C.XDistGE 3) :
    Fintype.card ι < 2 ^ C.toStabCode.rank := by
  have hl := C.card_add_one_le_two_pow_add_finrank' hx
  rw [rank_toStabCode, pow_add, mul_comm]
  have hx' : Module.finrank F2 C.C_X + 1 ≤ 2 ^ Module.finrank F2 C.C_X :=
    Nat.lt_two_pow_self
  have hz : 1 ≤ 2 ^ Module.finrank F2 C.C_Z := Nat.one_le_two_pow
  exact lt_of_lt_of_le hl (by nlinarith [Nat.mul_le_mul_left (2 ^ Module.finrank F2 C.C_Z) hx'])

/-- A form closed under interleaving. -/
def Bound (h m : ℕ) (C : CSSCode ι) : Prop :=
  ∀ a, C.XDistGE a →
    C.toStabCode.numLogical * (h * Nat.clog 2 a) ≤
      C.toStabCode.numLogical * Nat.log 2 (Fintype.card ι) + cost h m * C.toStabCode.rank

theorem bound_of_card (C : CSSCode ι) (hh : 0 < h) (hn : Fintype.card ι ≤ m) :
    Bound h m C := by
  intro a hx
  by_cases hk : C.toStabCode.numLogical = 0
  · simp [hk]
  have hr := C.toStabCode.rank_add_numLogical
  have hk' := Nat.pos_of_ne_zero hk
  have hz := (distGE_toStabCode_iff.mp C.toStabCode.distGE_one).2
  by_cases hs : Fintype.card ι ≤ 2 ^ h
  · have hl := clog_add_le_rank C hk' hx hz
    rw [← mul_assoc]
    apply le_add_left
    apply Nat.mul_le_mul _ (by omega : Nat.clog 2 a ≤ C.toStabCode.rank)
    rw [mul_comm]
    exact le_trans (Nat.mul_le_mul_left _ (show C.toStabCode.numLogical ≤ 2 ^ h by omega))
      (le_max_left _ _)
  by_cases ha : a ≤ 2
  · have h1 := (Nat.clog_le_iff_le_pow (by decide : 1 < 2) (y := 1)).mpr ha
    have h2 := (Nat.le_log_iff_pow_le (by decide : 1 < 2)
      (show Fintype.card ι ≠ 0 by omega)).mpr (le_of_not_ge hs)
    exact le_add_right (Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left h h1).trans (by simpa)))
  have h3 : C.XDistGE 3 := fun _ hx' hw => hx _ hx' (by omega)
  have h4 : h ≤ C.toStabCode.rank :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      ((le_of_not_ge hs).trans (length_lt_pow_rank h3).le)
  have h5 := C.asymmetric_singleton hk' hx hz
  have h6 := charge (a := a) hh h4 (by omega)
  apply le_add_left
  refine (Nat.mul_le_mul_left _ h6).trans ?_
  rw [mul_left_comm C.toStabCode.numLogical, mul_comm C.toStabCode.rank]
  exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right _
    (show C.toStabCode.numLogical ≤ m by omega)).trans (le_max_right _ _))

private theorem log_mul {n p : ℕ} (hn : 0 < n) (hp : 0 < p) :
    Nat.log 2 n + Nat.log 2 p ≤ Nat.log 2 (n * p) := by
  rw [Nat.le_log_iff_pow_le (by decide : 1 < 2) (Nat.mul_pos hn hp).ne', pow_add]
  exact Nat.mul_le_mul (Nat.pow_log_le_self _ hn.ne') (Nat.pow_log_le_self _ hp.ne')

theorem Bound.interleave {A : CSSCode ι} {B : CSSCode η} (hA : Bound h m A) (hB : Bound h m B)
    {lx lz : κ → η → F2} (f : B.IsLogicalBasis lx lz) : Bound h m (A.interleave B f) := by
  intro a hx
  rw [numLogical_interleave, Fintype.card_prod]
  by_cases h0 : A.toStabCode.numLogical = 0 ∨ B.toStabCode.numLogical = 0
  · rcases h0 with h' | h' <;> simp [h']
  push Not at h0
  obtain ⟨x, hx'⟩ := ENat.ne_top_iff_exists.mp (mt xDistance_eq_top_iff.mp h0.1)
  obtain ⟨y, hy'⟩ := ENat.ne_top_iff_exists.mp (mt xDistance_eq_top_iff.mp h0.2)
  rw [← le_xDistance_iff, xDistance_interleave f hx'.symm hy'.symm, Nat.cast_le] at hx
  have h1 := hA x (le_xDistance_iff.mp hx'.le)
  have h2 := hB y (le_xDistance_iff.mp hy'.le)
  have ha := A.toStabCode.rank_add_numLogical
  have hb := B.toStabCode.rank_add_numLogical
  have hlog := log_mul (show 0 < Fintype.card ι by omega) (show 0 < Fintype.card η by omega)
  have hr := (A.interleave B f).toStabCode.rank_add_numLogical
  rw [numLogical_interleave, Fintype.card_prod, ← ha, ← hb] at hr
  have h3 : B.toStabCode.numLogical * A.toStabCode.rank +
      A.toStabCode.numLogical * B.toStabCode.rank ≤ (A.interleave B f).toStabCode.rank := by
    nlinarith
  refine le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left h
    ((Nat.clog_mono_right _ hx).trans (clog_two_mul_le x y)))) ?_
  refine le_trans ?_ (Nat.add_le_add (Nat.mul_le_mul_left _ hlog) (Nat.mul_le_mul_left _ h3))
  linarith [Nat.mul_le_mul_left B.toStabCode.numLogical h1, Nat.mul_le_mul_left
    A.toStabCode.numLogical h2]

/-- **Finite length converse.** At any dyadic scale, the product length
controls the output distance with a correction for redundant sites. -/
theorem lower (hP : InterleavedParameters m a b n k) (hm : 1 ≤ m) (hh : 0 < h) :
    k * (h * Nat.clog 2 a) ≤ k * Nat.log 2 n + cost h m * (n - k) := by
  cases hP with
  | code C f L hc hx hz =>
    have hI : Bound h m (iterate C f L) := by
      clear hx hz
      induction L with
      | zero => exact bound_of_card unitCode hh (by simpa)
      | succ L ih =>
        exact (bound_of_card (C L) hh (hc L (by omega))).interleave
          (ih fun i hi => hc i (by omega)) (iterateAux C f L).property
    have hr := (iterate C f L).toStabCode.rank_add_numLogical
    rw [show Fintype.card _ - (iterate C f L).toStabCode.numLogical =
        (iterate C f L).toStabCode.rank from by omega]
    exact hI a hx

end CSSCode.Length
