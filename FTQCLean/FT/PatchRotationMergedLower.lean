/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.PatchRotationRegions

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

set_option maxHeartbeats 1000000 in
-- case analysis over the boxes of the region and the sites of the string
theorem merged3_xpar0 (x y : ℕ) (h : merged3 L x y = true) (hc : isCheck false x y = true) :
    nbP (vrun (a L - 1) (b L - 2 * L) (b L)) x y = 0 := by
  par_omega

set_option maxHeartbeats 1000000 in
-- case analysis over the boxes of the region and the sites of the string
theorem merged3_xpar (j : ℕ) (hj : j < L) (x y : ℕ) (h : merged3 L x y = true)
    (hc : isCheck false x y = true) :
    nbP (vrun (a L + 2 * j - 1) (b L - 2 * L) (b L + 4 * L)) x y = 0 := by
  par_omega

/-- The patch after the lower merge lies in the box `[a - 1, a + 4L - 1] × [b - 2L, b + 4L]`. -/
theorem merged3_bbox {x y : ℕ} (h : merged3 L x y = true) :
    a L - 1 ≤ x ∧ x ≤ a L + 4 * L - 1 ∧ b L - 2 * L ≤ y ∧ y ≤ b L + 4 * L := by
  reg_simp; omega

/-- The overlap parity is additive over disjoint strings. -/
theorem nbP_uni {P Q : Region} (hd : ∀ u v, P u v = true → Q u v = true → False) (x y : ℕ) :
    nbP (uni P Q) x y = nbP P x y + nbP Q x y := by
  have key : ∀ u v, ind (uni P Q u v) = ind (P u v) + ind (Q u v) := by
    intro u v
    simp only [uni]
    cases hP : P u v <;> cases hQ : Q u v
    · decide
    · decide
    · decide
    · exact (hd u v hP hQ).elim
  simp only [nbP, key]
  ring

/-- A horizontal run meets a check between its qubits evenly, except next to its two ends. -/
theorem nbP_hrun {x0 x1 y0 x y : ℕ} (hx : x % 2 ≠ x0 % 2) (hy : y % 2 = y0 % 2)
    (h01 : x0 ≤ x1 + 2) (hp : x1 % 2 = x0 % 2) (hx0 : 1 ≤ x0) :
    nbP (hrun x0 x1 y0) x y =
      ind (decide (y = y0 ∧ x + 1 = x0)) + ind (decide (y = y0 ∧ x = x1 + 1)) := by
  simp only [nbP, hrun, ind_decide]
  split_ifs <;> first | decide | (exfalso; omega)

/-- A vertical run meets a check between its qubits evenly, except next to its two ends. -/
theorem nbP_vrun {x0 y0 y1 x y : ℕ} (hx : x % 2 = x0 % 2) (hy : y % 2 ≠ y0 % 2)
    (h01 : y0 ≤ y1 + 2) (hp : y1 % 2 = y0 % 2) (hy0 : 1 ≤ y0) :
    nbP (vrun x0 y0 y1) x y =
      ind (decide (x = x0 ∧ y + 1 = y0)) + ind (decide (x = x0 ∧ y = y1 + 1)) := by
  simp only [nbP, vrun, ind_decide]
  split_ifs <;> first | decide | (exfalso; omega)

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

set_option maxHeartbeats 4000000 in
-- case analysis over the boxes of the region and the sites of the strings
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

set_option maxHeartbeats 4000000 in
-- case analysis over the boxes of the region and the sites of the strings
theorem merged4_encodesOne (hL : 2 ≤ L) : EncodesOneIn (W L) (H L) (merged4 L) L := by
  refine encodesOneIn_of (fun x y h => merged4_bounds h) (merged4_diag hL)
    (chi_merged4 hL) true true true false ?_ ?_
    (fun j x y => decide (x = a L + 2 * j - 1 ∧ b L - 2 * L ≤ y ∧ y % 2 = 0 ∧
      (y ≤ b L + 2 * L ∨ (1 ≤ j ∧ y ≤ b L + 4 * L))))
    (zRow L (a L + 4 * L - 1)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by omega)
  · exact merged4_quadX
  · exact merged4_quadZ
  · intro j hj u v h; box_pick
  · intro i hi u v h; box_pick
  · intro j hj x y h hc; par_omega
  · intro i hi x y h hc; par_omega
  · intro i hi j hj hij x y h1 h2; reg_simp; omega
  · intro i hi j hj hij x y h1 h2; reg_simp; omega
  · intro i hi; cross_tac (a L - 1) (b L + 2 * i)
  · intro j hj; cross_tac (a L + 2 * j - 1) (b L)

end Stages

end RegionCode

end PatchRotation
