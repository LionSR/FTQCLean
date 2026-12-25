/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Data.Rat.Floor

/-!
# Timing prototype: the region checks of `qhb_qudit_uniform.md` §7 as kernel computations

Boolean checks, in exact rational arithmetic, of the sufficient condition (*) of
`docs/research/qhb_qudit_uniform.md`: region I (`t ≤ T`, every `s`, `n = 4t + 1`) and region II
(intervals in `x = s/t`). Square roots are replaced by the rational lower bound
`sqrtLo p q = ⌊√(p q 10¹²)⌋ / (q 10⁶) ≤ √(p/q)`, which turns `θ` into a rational upper bound.

This file is a prototype for timing `decide +kernel`; it proves nothing about codes, and the
link from these checks to the crude inequality is not in Lean.
-/

namespace QHBQuditCert

/-- A rational lower bound for `√(p/q)`. -/
def sqrtLo (p q : ℕ) : ℚ := (Nat.sqrt (p * q * 10 ^ 12) : ℚ) / ((q : ℚ) * 10 ^ 6)

def β : ℚ := 5 / 2

/-- (*) with strict margin. -/
def starOK (c : ℕ) (ρ κ θ : ℚ) : Bool :=
  decide (((c : ℚ) + 1) * (1 - ρ) * (1 + θ) / (κ - 1) + (2 - ρ) * θ < ρ)

/-- The closed-form θ for `s`, with `μ = μ.num/μ.den`. -/
def thetaClosed (c s : ℕ) (μ : ℚ) : ℚ :=
  if s = 1 then 2 / ((c : ℚ) - 1) else if s = 2 then 4 / ((c : ℚ) - 1) else
    max (2 / sqrtLo (c * μ.num.toNat * (s - 1)) (μ.den * (2 * s))) (2 / ((c : ℚ) - 1))

/-- Region I: every `(t, s)` with `t ≤ T`, at `n = 4t + 1`. -/
def regionI (c T : ℕ) : Bool :=
  (List.range T).all fun t' =>
    let t := t' + 1
    let n := 4 * t + 1
    (List.range (2 * t - 1)).all fun s' =>
      let s := s' + 1
      let u : ℚ := t / ((c : ℚ) * n - ((c : ℚ) + β) * s + β)
      let ρ := (1 - ((c : ℚ) + 1) * u) ^ 2
      let κ : ℚ := (c : ℚ) * ((2 * n - 2 * t - s - 1 : ℕ) : ℚ) / ((2 * t - s : ℕ) : ℚ)
      let μ : ℚ := ((6 * t + 1 - s : ℕ) : ℚ) / ((2 * t + 1 - s : ℕ) : ℚ)
      starOK c ρ κ (thetaClosed c s μ)

/-- Region II, intervals `i0 ≤ i < i1` of `NI` on `[0, 2]`, `t > T`, exact `g_s` for `s ≤ S1`. -/
def regionII (c T S1 NI i0 i1 : ℕ) : Bool :=
  (List.range' i0 (i1 - i0)).all fun i =>
    let x0 : ℚ := 2 * i / NI
    let x1 : ℚ := 2 * (i + 1) / NI
    let ρ := (1 - ((c : ℚ) + 1) / (4 * c - ((c : ℚ) + β) * x1)) ^ 2
    let κ := (c : ℚ) * (6 - x0) / (2 - x0)
    let μ := 1 + 4 / (2 - x0 + 1 / (T : ℚ))
    let gS : ℚ := ((S1 - 1 : ℕ) : ℚ) / (2 * S1)
    let big := max (2 / sqrtLo (c * (μ * gS).num.toNat) (μ * gS).den) (2 / ((c : ℚ) - 1))
    let lo := max 3 ((x0 * T).floor.toNat + 1)
    let small := (List.range' lo (S1 + 1 - lo)).map fun s => thetaClosed c s μ
    let θ := (small ++ [big, 2 / ((c : ℚ) - 1), 4 / ((c : ℚ) - 1)]).foldl max 0
    starOK c ρ κ θ

/-- The fractional-split θ of §8 with the exact `(m − j)/(j + 1)` per source, at `n = 4t + 1`. -/
def thetaSplit (c t s : ℕ) : ℚ :=
  let m := 4 * t - s
  let M := 2 * t - s
  let loads := (List.range s).filterMap fun r =>
    if (r + s + 1) % 2 = 0 ∧ r + 1 ≤ M then
      let j := (M - 1 - r) / 2
      let R1 : ℚ := ((s - r) * (c - 1) : ℕ) / (2 * (r + 1) : ℕ)
      if r = 0 then some (0, 1 / R1) else
        let R2 : ℚ := (2 * r * c * (m - j) : ℕ) / ((c - 1) * (s - r + 1) * (j + 1) : ℕ)
        some (r, 1 / (R1 + R2))
    else none
  -- target `r'` receives from `r' − 1` and `r' + 1` (and `r = 0` sends to `1`)
  let tgt := (List.range (s + 1)).map fun r' =>
    (loads.filter fun p => p.1 + 1 = r' ∨ (p.1 = r' + 1 ∧ p.1 ≠ 0)).foldl
      (fun a p => a + p.2) 0
  tgt.foldl max 0

/-- Region I for a fixed `c` with the fractional-split θ. -/
def regionISplit (c T : ℕ) : Bool :=
  (List.range T).all fun t' =>
    let t := t' + 1
    let n := 4 * t + 1
    (List.range (2 * t - 1)).all fun s' =>
      let s := s' + 1
      let u : ℚ := t / ((c : ℚ) * n - ((c : ℚ) + β) * s + β)
      let ρ := (1 - ((c : ℚ) + 1) * u) ^ 2
      let κ : ℚ := (c : ℚ) * ((2 * n - 2 * t - s - 1 : ℕ) : ℚ) / ((2 * t - s : ℕ) : ℚ)
      starOK c ρ κ (thetaSplit c t s)

end QHBQuditCert
