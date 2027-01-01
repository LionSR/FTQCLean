/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.Bounds.DepthUpper
import FTQCLean.FT.Readout.Bounds.DepthLower

/-!
# Minimum depth and minimum gate count for direct readout

Work at every length, with a check budget within eight of the
Hamming minimum. The lower bound charges for both the time to
copy the controls and the number of remaining data interactions.
In the upper bound one presentation achieves both resource bounds.
The two optima themselves need not have the same optimizer.
-/

noncomputable section

namespace PauliReadout

/-- Least depth allowing at most `A` controls. Use `leastDepth_spec`
with a feasible plan to ensure the set is nonempty. -/
def leastDepth (n k A : ℕ) := sInf {T : ℕ | ∃ G, Direct n k A G T}

/-- Least gate count allowing at most `A` controls. -/
def leastGates (n k A : ℕ) := sInf {G : ℕ | ∃ T, Direct n k A G T}

variable {n k A G T s c : ℕ}

theorem leastDepth_spec (h : Direct n k A G T) :
    (∃ G', Direct n k A G' (leastDepth n k A)) ∧ leastDepth n k A ≤ T :=
  ⟨Nat.sInf_mem (s := {t | ∃ g, Direct n k A g t}) ⟨_, _, h⟩, Nat.sInf_le ⟨_, h⟩⟩

theorem leastGates_spec (h : Direct n k A G T) :
    (∃ T', Direct n k A (leastGates n k A) T') ∧ leastGates n k A ≤ G :=
  ⟨Nat.sInf_mem (s := {g | ∃ t, Direct n k A g t}) ⟨_, _, h⟩, Nat.sInf_le ⟨_, h⟩⟩

/-- Convenient scale for all sufficiently large binary blocks. -/
def level (n : ℕ) := Nat.clog 4 (4 * n)

/-- The four elementary bounds on the log length used below. -/
structure Scale (n s : ℕ) : Prop where
  large : 16 ≤ s
  room : 16 * s ^ 2 + 24 * s ≤ n
  lo : 4 * n ≤ 4 ^ s
  hi : 4 ^ s ≤ 16 * n

theorem scale_of_large (hn : 4 ^ 14 < n) : Scale n (level n) := by
  have h₁ : 15 < level n := Nat.lt_clog_iff_pow_lt (by decide) |>.mpr (by norm_num at hn ⊢; omega)
  have h₂ : 4 ^ level n ≤ 16 * n := by
    have hh := Nat.pow_lt_of_lt_clog (show level n - 1 < Nat.clog 4 (4 * n) by
      unfold level at h₁ ⊢
      omega)
    rw [← Nat.sub_add_cancel (by omega : 1 ≤ level n), pow_succ]
    omega
  have h₃ (t : ℕ) (ht : 16 ≤ t) : 16 * (16 * t ^ 2 + 24 * t) ≤ 4 ^ t := by
    induction t, ht using Nat.le_induction with
    | base => decide
    | succ t ht ih =>
      rw [pow_succ 4 t]
      nlinarith
  exact ⟨h₁, by have := h₃ _ h₁; omega, Nat.le_pow_clog (by decide) _, h₂⟩

namespace Scale

theorem rows_le (hs : Scale n s) : 2 * s + 6 ≤ n := by
  have := hs.large
  have := hs.room
  omega

/-- A fanout height depending only on the code parameters. -/
def height (n s : ℕ) := Nat.clog 2 (n / (2 * s + 6))

/-- Whole groups of equal width under the control and site limits. -/
def width (n s A : ℕ) := min A n / (2 * s + 6)

theorem width_pos (hs : Scale n s) (ha : 2 * s + 6 ≤ A) : 0 < width n s A :=
  Nat.div_pos (le_min ha hs.rows_le) (by omega)

theorem lower (hs : Scale n s) (h : Relaxed n (n - (2 * s + 6)) A G T) :
    3 * s * n ≤ 2 * G + (9 * s.sqrt + 8) * n ∧
    2 * height n s * min A n + 3 * s * n ≤ 2 * T * min A n + (9 * s.sqrt + 12) * n :=
  h.packed_lower hs.large hs.room hs.hi (Nat.div_pos hs.rows_le (by omega)) (Nat.mul_div_le _ _)

/-- **Upper bound with the width rounding cost explicit.** The
leading depth term is `height + 3sn/(2 min(A,n))`. The rounding
factor `(c+1)/c` on the data term can be omitted for whole groups. -/
theorem upper (hs : Scale n s) (ha : 2 * s + 6 ≤ A) :
    let c := width n s A
    ∃ G T, Direct n (n - (2 * s + 6)) A G T ∧
      2 * G + s.sqrt / 2 * n ≤ (3 * s + 15) * n ∧
      2 * T * min A n * c + s.sqrt / 2 * n * (c + 1) ≤
        2 * height n s * min A n * c + (3 * s + 17) * n * (c + 1) := by
  let c := width n s A
  let r := 2 * s + 6
  let B := min A n
  have hr : 0 < r := by unfold r; omega
  have hc : 0 < c := hs.width_pos ha
  have ha' : r * c ≤ B := Nat.mul_div_le _ _
  have hc' : B < r * (c + 1) := (Nat.lt_mul_div_succ _ hr)
  have hw : Nat.clog 2 c ≤ height n s :=
    Nat.clog_mono_right _ (Nat.div_le_div_right (min_le_right _ _))
  obtain ⟨S, hk, _, _, h⟩ := packed_plans (show 4 ≤ s by have := hs.large; omega) hs.room hs.lo
  obtain ⟨P, hS, hA, hG, hT⟩ := h c hc (ha'.trans (min_le_right _ _))
  refine ⟨P.gates, P.depth, ⟨P, by rw [hS]; omega,
    hA.trans_le (ha'.trans (min_le_left _ _)), le_rfl, le_rfl⟩, hG, ?_⟩
  change 2 * P.depth * B * c + s.sqrt / 2 * n * (c + 1) ≤
    2 * height n s * B * c + (3 * s + 17) * n * (c + 1)
  have hd : 2 * P.depth * (r * c) + s.sqrt / 2 * n ≤
      2 * height n s * (r * c) + (3 * s + 17) * n := by
    rw [hA] at hT
    exact hT.trans (Nat.add_le_add_right (by gcongr) _)
  by_cases ht : P.depth ≤ height n s
  · exact Nat.add_le_add (by gcongr)
      (by have hh := Nat.sqrt_le_self s; gcongr; omega)
  have hh := Nat.mul_le_mul_right (c + 1) hd
  have hp := Nat.mul_le_mul_right c (Nat.mul_le_mul_left (P.depth - height n s) hc'.le)
  have he := Nat.sub_add_cancel (le_of_not_ge ht)
  linarith [congrArg (· * B * c) he, congrArg (· * r * (c + 1) * c) he]

/-- **Minimum number of gates.** The interval has width `O(n√s)`
and its upper endpoint is itself below `3sn/2` by order `n√s`. -/
theorem gate_interval (hs : Scale n s) (ha : 2 * s + 6 ≤ A) :
    let g := leastGates n (n - (2 * s + 6)) A
    3 * s * n ≤ 2 * g + (9 * s.sqrt + 8) * n ∧
    2 * g + s.sqrt / 2 * n ≤ (3 * s + 15) * n := by
  obtain ⟨G, T, h, hG, _⟩ := hs.upper ha
  obtain ⟨⟨T', h'⟩, hg⟩ := leastGates_spec h
  exact ⟨(hs.lower h'.relaxed).1, (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hg) _).trans hG⟩

/-- **Minimum depth at all whole-group budgets.** A lower bound at
the same fanout height holds even allowing unequal widths, arbitrary
redundant generating lists and overlap. -/
theorem whole_interval (hs : Scale n s) (hc : 0 < c) (ha : (2 * s + 6) * c ≤ n) :
    let a := (2 * s + 6) * c
    let t := leastDepth n (n - (2 * s + 6)) a
    2 * Nat.clog 2 c * a + 3 * s * n ≤ 2 * t * a + (9 * s.sqrt + 12) * n ∧
    2 * t * a + s.sqrt / 2 * n ≤ 2 * Nat.clog 2 c * a + (3 * s + 17) * n := by
  obtain ⟨S, hk, _, _, h⟩ := packed_plans (show 4 ≤ s by have := hs.large; omega) hs.room hs.lo
  obtain ⟨P, hS, hA, _, hT⟩ := h c hc ha
  have hp : Direct n (n - (2 * s + 6)) ((2 * s + 6) * c) P.gates P.depth :=
    ⟨P, by rw [hS]; omega, hA.le, le_rfl, le_rfl⟩
  obtain ⟨⟨G, hG⟩, ht⟩ := leastDepth_spec hp
  have hl := (hG.relaxed.packed_lower hs.large hs.room hs.hi hc ha).2
  rw [min_eq_left ha] at hl
  rw [hA] at hT
  exact ⟨hl, (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 ht)) _).trans hT⟩

/-- **Uniform depth law** for all budgets above order `s^(3/2)`,
including all budgets exceeding the data width. The useful width
`B` is capped by the number of sites. No divisibility is assumed. -/
theorem wide_interval (hs : Scale n s) (ha : 16 * (s.sqrt + 1) ≤ width n s A) :
    let B := min A n
    let t := leastDepth n (n - (2 * s + 6)) A
    2 * height n s * B + 3 * s * n ≤ 2 * t * B + (9 * s.sqrt + 12) * n ∧
    8 * t * B + s.sqrt * n ≤ 8 * height n s * B + (12 * s + 72) * n := by
  let c := width n s A
  have hc : 0 < c := show 0 < width n s A by omega
  have hrow : 2 * s + 6 ≤ A := by
    have hi : (2 * s + 6) * c ≤ A := (Nat.mul_div_le _ _).trans (min_le_left _ _)
    exact (Nat.le_mul_of_pos_right _ hc).trans hi
  obtain ⟨G, T, h, _, hT⟩ := hs.upper hrow
  obtain ⟨⟨G', h'⟩, ht⟩ := leastDepth_spec h
  refine ⟨(hs.lower h'.relaxed).2, ?_⟩
  have hh : (s.sqrt + 2) * c ≥ 12 * s + 68 := by
    have hu : 4 ≤ s.sqrt := Nat.le_sqrt'.mpr hs.large
    have hv : 16 * (s.sqrt + 1) ≤ c := ha
    nlinarith [Nat.sqrt_le_add s]
  have hw : 8 * T * min A n + s.sqrt * n ≤
      8 * height n s * min A n + (12 * s + 72) * n := by
    apply Nat.le_of_mul_le_mul_right _ hc
    have hl : s.sqrt ≤ 2 * (s.sqrt / 2) + 1 := by omega
    change 2 * T * min A n * c + s.sqrt / 2 * n * (c + 1) ≤
      2 * height n s * min A n * c + (3 * s + 17) * n * (c + 1) at hT
    linarith [Nat.mul_le_mul_right n hh, Nat.mul_le_mul_right (n * c) hl,
      Nat.zero_le (s.sqrt / 2 * n)]
  exact (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 8 ht)) _).trans hw

end Scale
end PauliReadout
