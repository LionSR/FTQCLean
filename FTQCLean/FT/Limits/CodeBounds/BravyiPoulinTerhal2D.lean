/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Limits.CodeBounds.BravyiPoulinTerhalD

/-!
# The Bravyi–Poulin–Terhal tradeoff `k d² = O(n)` in two dimensions

**Theorem** (`BravyiKoenig.GridD.numLogical_mul_sq_le`). A stabilizer code on the `L × L` grid
with generators of `ℓ^∞`-diameter less than `r`, distance at least `d` and `k` logical qubits
satisfies `k d² ≤ 8192 r⁴ (5 r + 1)² L²`. For fixed locality this is `k d² = O(n)`, so a local
two-dimensional code cannot have both a constant rate and a growing distance. In `D` dimensions,
`BravyiKoenig.GridD.numLogical_mul_sq_le_of_tile` gives `k s² = O(L^D)` for every tile size `s`
with `s^(D-1) r^D ≲ d`, i.e. `k d^(2/(D-1)) = O(n)`.

The proof chooses tiles of side `s ≈ d / (16 r²)` in `numLogical_le`, which bounds `k` by the
size `≈ 2 (L / s)² (4 r + 1)²` of the corners of the tiling, and uses the Bravyi–Terhal bound
`d ≤ r L` (`le_of_distGE`) to keep the tiles inside the grid. For small `d` it uses `k ≤ n`.

Source: S. Bravyi, D. Poulin and B. Terhal, *Tradeoffs for reliable quantum information storage
in 2D systems*, Phys. Rev. Lett. 104, 050503 (2010), arXiv:0909.5200.
-/

open LocalCode

namespace BravyiKoenig

namespace GridD

variable {L r d : ℕ}

/-- **Bravyi–Poulin–Terhal.** A range-`r` local stabilizer code on the `L × L` grid with
distance at least `d` encodes `k` qubits with `k d² ≤ 8192 r⁴ (5 r + 1)² L²`. -/
theorem numLogical_mul_sq_le {S : StabCode (Fin 2 → Fin L)}
    (hloc : LocalCode.IsLocal gridDist r S) (hr : 1 ≤ r) (hd : S.DistGE d) :
    S.numLogical * d ^ 2 ≤ 8192 * r ^ 4 * (5 * r + 1) ^ 2 * L ^ 2 := by
  have hkn : S.numLogical ≤ L ^ 2 := by
    simp [StabCode.numLogical]
  have hr2 : 0 < 16 * r ^ 2 := Nat.mul_pos (by norm_num) (pow_pos hr 2)
  rcases Nat.eq_zero_or_pos S.numLogical with hk0 | hk
  · simp [hk0]
  by_cases hdr : d < 16 * r ^ 2 * (5 * r + 1)
  · -- small distance: `k ≤ n`
    calc S.numLogical * d ^ 2 ≤ L ^ 2 * (16 * r ^ 2 * (5 * r + 1)) ^ 2 :=
          Nat.mul_le_mul hkn (Nat.pow_le_pow_left hdr.le 2)
      _ = 256 * r ^ 4 * (5 * r + 1) ^ 2 * L ^ 2 := by ring
      _ ≤ 8192 * r ^ 4 * (5 * r + 1) ^ 2 * L ^ 2 := by gcongr; omega
  push Not at hdr
  -- tiles of side `s = d / (16 r²)`
  set s := d / (16 * r ^ 2) with hs_def
  have hs1 : 16 * r ^ 2 * s ≤ d := by
    rw [mul_comm]; exact Nat.div_mul_le_self d _
  have hs2 : d < 16 * r ^ 2 * (s + 1) := by
    have := Nat.lt_div_mul_add (a := d) hr2
    rw [mul_add, mul_one, mul_comm]
    omega
  have hs3 : 5 * r + 1 ≤ s := (Nat.le_div_iff_mul_le hr2).mpr (by rw [mul_comm]; exact hdr)
  have hsd : 2 * 2 * r * (2 * s * r) ^ (2 - 1) < d := by
    have e1 : 2 * 2 * r * (2 * s * r) ^ (2 - 1) = 8 * (r ^ 2 * s) := by ring
    have e2 : 16 * r ^ 2 * s = 16 * (r ^ 2 * s) := by ring
    rw [e1]
    have : 0 < r ^ 2 * s := Nat.mul_pos (pow_pos hr 2) (by omega)
    omega
  have hk' := numLogical_le (D := 2) (by omega) hloc hr hd (s := s) (by omega) hsd
  norm_num at hk'
  -- the tiles fit in the grid
  have hdL := le_of_distGE (D := 2) (by omega) hloc hr hd hk
  norm_num at hdL
  have hsL : s ≤ L := by
    have h1 : r * (16 * r * s) ≤ r * L := by
      calc r * (16 * r * s) = 16 * r ^ 2 * s := by ring
        _ ≤ d := hs1
        _ ≤ r * L := hdL
    have := Nat.le_of_mul_le_mul_left h1 (by omega)
    have : s ≤ 16 * r * s := Nat.le_mul_of_pos_left s (by omega)
    omega
  have hAs : (L / s + 1) * s ≤ 2 * L := by
    have := Nat.div_mul_le_self L s
    rw [add_mul, one_mul]
    omega
  have hd32 : d ≤ 32 * r ^ 2 * s := by
    have e1 : 16 * r ^ 2 * (s + 1) = 16 * (r ^ 2 * s) + 16 * r ^ 2 := by ring
    have e2 : 32 * r ^ 2 * s = 32 * (r ^ 2 * s) := by ring
    have : r ^ 2 ≤ r ^ 2 * s := Nat.le_mul_of_pos_right _ (by omega)
    omega
  calc S.numLogical * d ^ 2 ≤ S.numLogical * (32 * r ^ 2 * s) ^ 2 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hd32 2)
    _ ≤ 2 * ((L / s + 1) * (4 * r + 1)) ^ 2 * (32 * r ^ 2 * s) ^ 2 :=
        Nat.mul_le_mul_right _ hk'
    _ = 2 * (4 * r + 1) ^ 2 * (32 * r ^ 2) ^ 2 * ((L / s + 1) * s) ^ 2 := by ring
    _ ≤ 2 * (4 * r + 1) ^ 2 * (32 * r ^ 2) ^ 2 * (2 * L) ^ 2 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hAs 2)
    _ = 8192 * r ^ 4 * (4 * r + 1) ^ 2 * L ^ 2 := by ring
    _ ≤ 8192 * r ^ 4 * (5 * r + 1) ^ 2 * L ^ 2 := by gcongr; omega

/-- **Bravyi–Poulin–Terhal in `D` dimensions.** For every tile size `s` with `5 r < s ≤ L` and
`2 D r (2 s r)^(D - 1) < d` (so `s` can be taken `≈ d^(1/(D-1)) / r²`), a range-`r` local code on
`(Fin L)^D` of distance at least `d` satisfies `k s² ≤ 4 D (D - 1) (4 r + 1)² L^D`: that is,
`k d^(2/(D-1)) = O(n)`. -/
theorem numLogical_mul_sq_le_of_tile {D : ℕ} {S : StabCode (Fin D → Fin L)} (hD : 1 ≤ D)
    (hloc : LocalCode.IsLocal gridDist r S) (hr : 1 ≤ r) (hd : S.DistGE d) {s : ℕ}
    (hs : 5 * r < s) (hsL : s ≤ L) (hsd : 2 * D * r * (2 * s * r) ^ (D - 1) < d) :
    S.numLogical * s ^ 2 ≤ 4 * D * (D - 1) * (4 * r + 1) ^ 2 * L ^ D := by
  have hk := numLogical_le hD hloc hr hd hs hsd
  have hAs : (L / s + 1) * s ≤ 2 * L := by
    have := Nat.div_mul_le_self L s
    rw [add_mul, one_mul]
    omega
  rcases Nat.lt_or_ge D 2 with hD2 | hD2
  · have : D = 1 := by omega
    subst this
    simp at hk
    simp [hk]
  calc S.numLogical * s ^ 2
      ≤ D * (D - 1) * ((L / s + 1) * (4 * r + 1)) ^ 2 * L ^ (D - 2) * s ^ 2 :=
        Nat.mul_le_mul_right _ hk
    _ = D * (D - 1) * (4 * r + 1) ^ 2 * L ^ (D - 2) * ((L / s + 1) * s) ^ 2 := by ring
    _ ≤ D * (D - 1) * (4 * r + 1) ^ 2 * L ^ (D - 2) * (2 * L) ^ 2 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hAs 2)
    _ = 4 * D * (D - 1) * (4 * r + 1) ^ 2 * (L ^ (D - 2) * L ^ 2) := by ring
    _ = 4 * D * (D - 1) * (4 * r + 1) ^ 2 * L ^ D := by
        rw [← pow_add, Nat.sub_add_cancel hD2]

end GridD

end BravyiKoenig
