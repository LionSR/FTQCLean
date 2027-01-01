/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.LatticeSurgery.PatchRotation.Regions

/-!
# The last two merged patches of the patch rotation encode one qubit

* `PatchRotation.RegionCode.merged3_encodesOne`, `merged4_encodesOne`: the last two merged
  patches encode one qubit with `X`- and `Z`-distance at least `L`, for every `L ≥ 2`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World*, 2026 draft,
§17.3 (lattice surgery, patch rotation, Figure 17.24).
-/

open Matrix Finset

namespace PatchRotation

namespace RegionCode

section Stages

variable {L : ℕ}

/-! ### The patches after the merges -/

/-- The `X` strings after the lower merge: the column `a - 1` across the lower ancilla, and
the columns `a + 2j - 1` (`j ≥ 1`) across the whole cross. -/
def m3X (L j : ℕ) : Region :=
  if j = 0 then vrun (a L - 1) (b L - 2 * L) (b L)
  else vrun (a L + 2 * j - 1) (b L - 2 * L) (b L + 4 * L)

theorem merged3_xpar0 (x y : ℕ) (h : merged3 L x y = true) (hc : isCheck false x y = true) :
    nbP (vrun (a L - 1) (b L - 2 * L) (b L)) x y = 0 := by
  par_runs

theorem merged3_xpar (j : ℕ) (hj : j < L) (x y : ℕ) (h : merged3 L x y = true)
    (hc : isCheck false x y = true) :
    nbP (vrun (a L + 2 * j - 1) (b L - 2 * L) (b L + 4 * L)) x y = 0 := by
  par_runs

/-- The patch after the lower merge lies in the box `[a - 1, a + 4L - 1] × [b - 2L, b + 4L]`. -/
theorem merged3_bbox {x y : ℕ} (h : merged3 L x y = true) :
    a L - 1 ≤ x ∧ x ≤ a L + 4 * L - 1 ∧ b L - 2 * L ≤ y ∧ y ≤ b L + 4 * L := by
  reg_simp; omega

theorem merged3_zpar (i : ℕ) (hi : i < L) (x y : ℕ)
    (h : a L - 1 ≤ x ∧ x ≤ a L + 4 * L - 1 ∧ b L - 2 * L ≤ y ∧ y ≤ b L + 4 * L)
    (hc : isCheck true x y = true) :
    nbP (uni (hrun (a L - 1) (a L + 2 * i - 1) (b L - 2 * i))
      (uni (vrun (a L + 2 * i) (b L - 2 * i + 1) (b L + 2 * i - 1))
        (hrun (a L + 2 * i + 1) (a L + 4 * L - 1) (b L + 2 * i)))) x y = 0 := by
  simp only [isCheck, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hc
  simp only [a_def, b_def] at h ⊢
  rw [nbP_uni (fun u v h1 h2 => by reg_simp; omega), nbP_uni (fun u v h1 h2 => by reg_simp; omega),
    nbP_hrun (by omega) (by omega) (by omega) (by omega) (by omega),
    nbP_vrun (by omega) (by omega) (by omega) (by omega) (by omega),
    nbP_hrun (by omega) (by omega) (by omega) (by omega) (by omega)]
  simp only [ind_decide]
  split_ifs <;> first | decide | (exfalso; omega)

theorem merged3_encodesOne (hL : 2 ≤ L) : EncodesOneIn (W L) (H L) (merged3 L) L := by
  refine encodesOneIn_of (fun x y h => by reg_simp; omega) (merged3_diag hL)
    (chi_merged3 hL) true true true false merged3_quadX merged3_quadZ (m3X L)
    (fun i => uni (hrun (a L - 1) (a L + 2 * i - 1) (b L - 2 * i))
      (uni (vrun (a L + 2 * i) (b L - 2 * i + 1) (b L + 2 * i - 1))
        (hrun (a L + 2 * i + 1) (a L + 4 * L - 1) (b L + 2 * i))))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by omega)
  · intro j hj u v h; simp only [m3X] at h; split_ifs at h <;> box_pick
  · intro i hi u v h; box_pick
  · intro j hj x y h hc
    simp only [m3X]
    split_ifs with h0
    · exact merged3_xpar0 x y h hc
    · exact merged3_xpar j hj x y h hc
  · intro i hi x y h hc; exact merged3_zpar i hi x y (merged3_bbox h) hc
  · intro i hi j hj hij x y h1 h2
    simp only [m3X] at h1 h2
    split_ifs at h1 h2 <;> reg_simp <;> omega
  · intro i hi j hj hij x y h1 h2; reg_simp; omega
  · intro i hi; simp only [m3X, ↓reduceIte]; cross_tac (a L - 1) (b L - 2 * i)
  · intro j hj
    simp only [m3X]
    split_ifs with h0
    · subst h0; cross_tac (a L - 1) (b L)
    · cross_tac (a L + 2 * j - 1) (b L)

theorem merged4_encodesOne (hL : 2 ≤ L) : EncodesOneIn (W L) (H L) (merged4 L) L := by
  refine encodesOneIn_of (fun x y h => merged4_bounds h) (merged4_diag hL)
    (chi_merged4 hL) true true true false ?_ ?_
    (fun j => if 1 ≤ j then vrun (a L + 2 * j - 1) (b L - 2 * L) (b L + 4 * L)
      else vrun (a L - 1) (b L - 2 * L) (b L + 2 * L))
    (zRow L (a L + 4 * L - 1)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by omega)
  · exact merged4_quadX
  · exact merged4_quadZ
  · intro j hj u v h; split_ifs at h <;> box_pick
  · intro i hi u v h; box_pick
  · intro j hj x y h hc; par_runs
  · intro i hi x y h hc; par_runs
  · intro i hi j hj hij x y h1 h2; split_ifs at h1 h2 <;> reg_simp <;> omega
  · intro i hi j hj hij x y h1 h2; reg_simp; omega
  · intro i hi; split_ifs <;> cross_tac (a L - 1) (b L + 2 * i)
  · intro j hj; split_ifs <;> cross_tac (a L + 2 * j - 1) (b L)

end Stages

end RegionCode

end PatchRotation
