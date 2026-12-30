/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.Qudit.QutritLoad

/-!
# A finite cover for the qutrit ratio test

New proof of the inner-shell comparison in the length range left open
between the short and long bounds for Zhang–Chen (arXiv:2606.22538v2,
eq. (8)). A chain of adjacent rational intervals covers every radius.
There are 21 bands shared by all `s ≥ 15`, and 31 for smaller shells.
The endpoints, quadratic tests and load certificates are checked by
kernel reduction.
-/

open QuditCrude QuditLong

namespace QuditBridge

variable {t n s : ℕ}

/-- Steps where the same factor compares the Lloyd polynomials and,
after squaring, bounds the ratio of the crude counts. -/
def Matched (t n s : ℕ) : Prop :=
  ∃ b : ℚ, 3 / 10 ≤ b ∧ b ≤ 1 ∧ b ^ 2 ≤ 27 / 50 ∧ RatioTest t n s b ∧
    (Bq 8 t n (s + 1) : ℚ) ≤ b ^ 2 * Bq 8 t n s

namespace Band

private structure Entry where
  upper : ℕ
  ratio : ℕ
  load : ℕ
  centre : ℕ

/-- Parameters are given in units of 1/10000. Each upper endpoint
becomes the next lower endpoint. Index 0 is shared by all `s ≥ 15`. -/
private def table : ℕ → List Entry
  | 0 => [⟨440, 7311, 2240, 3952⟩,
      ⟨873, 7278, 2211, 3906⟩,
      ⟨1307, 7244, 2182, 3859⟩,
      ⟨1742, 7209, 2152, 3810⟩,
      ⟨2178, 7173, 2122, 3761⟩,
      ⟨2614, 7136, 2092, 3710⟩,
      ⟨3049, 7098, 2061, 3663⟩,
      ⟨3723, 7037, 2000, 3628⟩,
      ⟨4664, 6947, 1918, 3566⟩,
      ⟨5876, 6822, 1811, 3468⟩,
      ⟨7258, 6665, 1692, 3323⟩,
      ⟨8719, 6479, 1566, 3138⟩,
      ⟨10229, 6260, 1431, 2916⟩,
      ⟨11763, 6002, 1287, 2658⟩,
      ⟨13282, 5699, 1137, 2361⟩,
      ⟨14760, 5339, 978, 2031⟩,
      ⟨16138, 4911, 813, 1670⟩,
      ⟨17324, 4407, 646, 1296⟩,
      ⟨18166, 3847, 490, 942⟩,
      ⟨18530, 3329, 369, 671⟩,
      ⟨18550, 3061, 315, 548⟩]
  | 2 => [⟨3841, 7026, 1837, 0⟩]
  | 3 => [⟨1470, 7231, 2122, 0⟩]
  | 4 => [⟨387, 7315, 2246, 0⟩]
  | 5 => [⟨132, 7334, 2274, 0⟩, ⟨280, 7323, 2264, 0⟩, ⟨440, 7311, 2253, 0⟩]
  | 6 => [⟨559, 7302, 2227, 0⟩, ⟨1091, 7261, 2192, 0⟩]
  | 7 => [⟨267, 7324, 2260, 0⟩, ⟨559, 7302, 2239, 0⟩, ⟨886, 7277, 2215, 0⟩]
  | 8 => [⟨387, 7315, 2246, 0⟩, ⟨769, 7286, 2221, 0⟩, ⟨1155, 7256, 2195, 0⟩]
  | 9 => [⟨651, 7295, 2217, 0⟩, ⟨1370, 7239, 2164, 0⟩]
  | 10 => [⟨559, 7302, 2227, 0⟩, ⟨1129, 7258, 2187, 0⟩, ⟨1730, 7210, 2145, 0⟩]
  | 11 => [⟨821, 7282, 2197, 0⟩, ⟨1582, 7222, 2147, 0⟩, ⟨2309, 7162, 2098, 0⟩]
  | 12 => [⟨808, 7283, 2198, 0⟩, ⟨1668, 7215, 2137, 0⟩, ⟨2591, 7138, 2069, 0⟩]
  | 13 => [⟨911, 7275, 2187, 0⟩, ⟨1791, 7205, 2128, 0⟩, ⟨2660, 7132, 2067, 0⟩]
  | 14 => [⟨1078, 7262, 2168, 0⟩, ⟨2154, 7175, 2093, 0⟩, ⟨3150, 7089, 2026, 0⟩]
  | _ => []

private def delta (x : ℚ) : ℚ := 1 / max 15 (48 * x + 3)

private def passes (i : ℕ) (x y b θ z : ℚ) : Bool :=
  decide (0 ≤ y) && decide (x ≤ 371 / 200) && decide (3 / 10 ≤ b) && decide (b ≤ 1) &&
    decide (b ^ 2 ≤ 27 / 50) && decide (9 * b ≤ (1 - b) * (8 * (72 / 17 - y) * b - y)) &&
    goodB8 (b ^ 2) (mu x 0) θ && decide (3 / 100 ≤ θ) &&
    (if i = 0 then checkCubic x (delta x) θ z else checkSmall i x θ)

private def reaches (i : ℕ) (y : ℚ) : Bool :=
  if i = 0 then decide (371 / 200 ≤ y) else decide ((i : ℚ) ≤ 48 * y + 3)

private def covers (i : ℕ) (x : ℚ) : List Entry → Bool
  | [] => false
  | e :: es =>
    let y := (e.upper : ℚ) / 10000
    passes i x y (e.ratio / 10000) (e.load / 10000) (e.centre / 10000) &&
      (reaches i y || covers i y es)

private theorem cover_wide : covers 0 0 (table 0) := by decide +kernel

private theorem cover_small :
    (List.range' 2 13).all (fun i => covers i 0 (table i)) := by decide +kernel

variable {i : ℕ} {x y b θ z : ℚ}

private theorem apply_band (h : Middle t n) (hs : 2 ≤ s) (hu : s + 1 ≤ 2 * t)
    (hi : (i = 0 ∧ 15 ≤ s) ∨ (i = s)) (hx : 0 ≤ x) (hl : x * t + 1 ≤ s)
    (hl' : i = 0 → 48 * x + 3 ≤ (s : ℚ))
    (he : passes i x y b θ z) (hy : (s : ℚ) ≤ y * t + 3) :
    Matched t n s := by
  simp only [passes,Bool.and_eq_true,decide_eq_true_eq] at he
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨-,hx'⟩,hb⟩,hb'⟩,hb2⟩,hr⟩,hg⟩,hθ⟩,hc⟩ := he
  refine ⟨b,hb,hb',hb2,ratio h hy hb hb' hr,step h hu hx hx' hl ?_ (good8_of_goodB8 hg)⟩
  by_cases hz : i = 0
  · rw [ite_eq_left hz] at hc
    have h15 : (15 : ℚ) ≤ s := by exact_mod_cast (by omega : 15 ≤ s)
    have hd : max 15 (48 * x + 3) ≤ (s : ℚ) := max_le h15 (hl' hz)
    have hd' : 15 ≤ max 15 (48 * x + 3) := le_max_left _ _
    refine loads_of_cubic hc hx hx' hθ ?_ ?_ (by omega)
    · exact div_le_div_of_nonneg_left zero_le_one (by linarith) hd
    · rw [delta,div_le_one (by linarith)]
      linarith
  · rw [ite_eq_right hz,show i = s by omega] at hc
    exact loads_of_small hc (by linarith)

private theorem covered (h : Middle t n) (hs : 2 ≤ s) (hs' : 200 * s ≤ 371 * t + 400)
    (hi : (i = 0 ∧ 15 ≤ s) ∨ (i = s)) (hx : 0 ≤ x) (hl : x * t + 1 ≤ s)
    (hl' : i = 0 → 48 * x + 3 ≤ (s : ℚ)) (es : List Entry) (he : covers i x es) :
    Matched t n s := by
  have ht : (48 : ℚ) ≤ t := by exact_mod_cast h.radius
  have hu : s + 1 ≤ 2 * t := by have := h.radius; omega
  induction es generalizing x with
  | nil => simp [covers] at he
  | cons e es ih =>
    simp only [covers,Bool.and_eq_true,Bool.or_eq_true] at he
    let y := (e.upper : ℚ) / 10000
    by_cases hy : (s : ℚ) ≤ y * t + 3
    · exact apply_band h hs hu hi hx hl hl' he.1 hy
    have hy0 : 0 ≤ y := by unfold y; positivity
    have hy1 : 48 * y + 3 < (s : ℚ) := by linarith [mul_le_mul_of_nonneg_right ht hy0]
    refine ih hy0 (by linarith) (fun _ => hy1.le) (he.2.resolve_left ?_)
    intro hr
    by_cases hz : i = 0
    · have hy2 : 371 / 200 ≤ y :=
        of_decide_eq_true (by simpa only [reaches,ite_eq_left hz] using hr)
      have hs2 : 200 * (s : ℚ) ≤ 371 * t + 400 := by exact_mod_cast hs'
      linarith [mul_le_mul_of_nonneg_right hy2 (Nat.cast_nonneg (α := ℚ) t)]
    · have hy2 : (i : ℚ) ≤ 48 * y + 3 :=
        of_decide_eq_true (by simpa only [reaches,ite_eq_right hz] using hr)
      rw [show i = s by omega] at hy2
      exact (not_le.mpr hy1) hy2

end Band

open Band

/-- **Matched ratios throughout the inner range**, except for the
separately bounded first step. -/
theorem Middle.matched (h : Middle t n) (hs : 2 ≤ s) (hs' : 200 * s ≤ 371 * t + 400) :
    Matched t n s := by
  have hs1 : (2 : ℚ) ≤ s := by exact_mod_cast hs
  by_cases hs2 : 15 ≤ s
  · have hs3 : (15 : ℚ) ≤ s := by exact_mod_cast hs2
    exact covered h hs hs' (Or.inl ⟨rfl,hs2⟩) le_rfl (by linarith) (fun _ => by linarith)
      _ cover_wide
  · have he : covers s 0 (table s) := List.all_eq_true.mp cover_small s
      (List.mem_range'_1.mpr (by omega))
    exact covered h hs hs' (Or.inr rfl) le_rfl (by linarith) (by omega) _ he

theorem Middle.first (h : Middle t n) :
    RatioTest t n 1 (367 / 500) ∧ (Bq 8 t n 2 : ℚ) ≤ 149 / 250 * Bq 8 t n 1 := by
  refine ⟨ratio (y := 0) h (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    step (x := 0) (θ := 2 / 7) (s := 1) h (by have := h.radius; omega) le_rfl
      (by norm_num) (by norm_num) (loads_of_small (by decide +kernel) (by norm_num))
      (good8_of_goodB8 (by decide +kernel))⟩

end QuditBridge
