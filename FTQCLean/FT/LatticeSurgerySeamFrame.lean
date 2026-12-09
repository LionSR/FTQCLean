/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LatticeSurgerySeam

/-!
# The Pauli frame of the rough split and the grown code on the physical qubits

draft
-/

open Finset Matrix

namespace LatticeSurgery

open CSSCode

/-! ### The local form of the `Z` checks of an open hypergraph product -/

/-- The `Z` check `(r, j)` of `CSSCode.hgp (openRepCheck a) (openRepCheck b)` reads the two
horizontal qubits `(r, j)`, `(r, j + 1)` and the vertical qubits above and below
(Horsman et al., arXiv:1111.4022, Fig. 6: a face of the planar code). -/
theorem hgpHZ_openRep_mulVec_apply (a b : ℕ)
    (v : (Fin (a + 1) × Fin (b + 1)) ⊕ (Fin a × Fin b) → F2) (r : Fin (a + 1)) (j : Fin b) :
    (hgpHZ (openRepCheck a) (openRepCheck b) *ᵥ v) (r, j) =
      v (.inl (r, j.castSucc)) + v (.inl (r, j.succ)) +
      ((if 0 < r.val then ext0 (fun i => v (.inr (i, j))) (r.val - 1) else 0) +
        (if r.val < a then ext0 (fun i => v (.inr (i, j))) r.val else 0)) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
    hgpHZ_apply_inl, hgpHZ_apply_inr]
  congr 1
  · rw [Finset.sum_eq_single r]
    · simp only [ite_true]
      rw [← sum_mul_openRepCheck_row b (fun c => v (.inl (r, c))) j]
      exact Finset.sum_congr rfl fun c _ => mul_comm _ _
    · intro x _ hx; simp [Ne.symm hx]
    · simp
  · rw [← sum_mul_openRepCheck a (ext0 fun i => v (.inr (i, j))) r]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single j]
    · simp [mul_comm]
    · intro k _ hk; simp [Ne.symm hk]
    · simp

variable (m : ℕ)

/-! ### The frame -/

/-- The prefix sum `∑_{j < c} s_j` of the seam outcomes, the value of the frame string at column
`c` (Horsman et al., arXiv:1111.4022, §3: the seam outcomes are the syndromes of the faces
next to the seam, and a string along the boundary row clears them). -/
def seamPrefix (s : Fin m → F2) (c : Fin (m + 1)) : F2 :=
  ∑ k : Fin m, if k.val < c.val then s k else 0

/-- Two neighbouring prefix sums differ by one outcome. -/
theorem seamPrefix_castSucc_add_succ (s : Fin m → F2) (j : Fin m) :
    seamPrefix m s j.castSucc + seamPrefix m s j.succ = s j := by
  rw [seamPrefix, seamPrefix, ← Finset.sum_add_distrib, Finset.sum_eq_single j]
  · simp
  · intro k _ hk
    have hk' : k.val ≠ j.val := fun e => hk (Fin.ext e)
    simp only [Fin.val_castSucc, Fin.val_succ]
    by_cases h : k.val < j.val
    · simp [h, show k.val < j.val + 1 by omega, CharTwo.add_self_eq_zero]
    · simp [h, show ¬ k.val < j.val + 1 by omega]
  · simp

/-- **The frame on the top patch.** The `X` string on the bottom row (`r = m`) of the top patch
with value `seamPrefix s c` at column `c`. Its only nonzero face syndromes are `s_j` at the faces
`(m, j)` of the bottom row (`syndrome_seamFrameTop`). -/
def seamFrameTop (s : Fin m → F2) : SurfaceQubit m → F2 :=
  Sum.elim (fun p => if p.1 = Fin.last m then seamPrefix m s p.2 else 0) 0

/-- **The frame on the bottom patch.** The `X` string on the top row (`r = 0`) of the bottom
patch with value `seamPrefix s c` at column `c`. -/
def seamFrameBot (s : Fin m → F2) : SurfaceQubit m → F2 :=
  Sum.elim (fun p => if p.1 = 0 then seamPrefix m s p.2 else 0) 0

/-- The face syndromes of the top frame: `s_j` on the faces of the bottom row, `0` elsewhere. -/
theorem syndrome_seamFrameTop (s : Fin m → F2) (r : Fin (m + 1)) (j : Fin m) :
    (hgpHZ (openRepCheck m) (openRepCheck m) *ᵥ seamFrameTop m s) (r, j) =
      if r = Fin.last m then s j else 0 := by
  rw [hgpHZ_openRep_mulVec_apply]
  by_cases h : r = Fin.last m
  · simp [seamFrameTop, ext0, h, seamPrefix_castSucc_add_succ]
  · simp [seamFrameTop, ext0, h]

/-- The face syndromes of the bottom frame: `s_j` on the faces of the top row, `0` elsewhere. -/
theorem syndrome_seamFrameBot (s : Fin m → F2) (r : Fin (m + 1)) (j : Fin m) :
    (hgpHZ (openRepCheck m) (openRepCheck m) *ᵥ seamFrameBot m s) (r, j) =
      if r = 0 then s j else 0 := by
  rw [hgpHZ_openRep_mulVec_apply]
  by_cases h : r = 0
  · simp [seamFrameBot, ext0, h, seamPrefix_castSucc_add_succ]
  · simp [seamFrameBot, ext0, h]

/-- The face syndromes of the top patch of a configuration of the merged patch are the merged
face syndromes, except at the faces of the bottom row, which also read the seam qubit below
(Horsman et al., arXiv:1111.4022, Fig. 6). -/
theorem syndrome_embTop (w : RoughQubit m → F2) (r : Fin (m + 1)) (j : Fin m) :
    (hgpHZ (openRepCheck m) (openRepCheck m) *ᵥ (w ∘ embTop m)) (r, j) =
      (hgpHZ (openRepCheck (2 * m + 1)) (openRepCheck m) *ᵥ w) (⟨r.val, by omega⟩, j) +
        if r = Fin.last m then w (seam m j) else 0 := by
  rw [hgpHZ_openRep_mulVec_apply, hgpHZ_openRep_mulVec_apply]
  have hr := r.isLt
  by_cases h : r = Fin.last m
  · subst h
    simp only [Fin.val_last, ite_true]
    by_cases h0 : 0 < m
    · simp [ext0, embTop, seam, h0, show m - 1 < m by omega, show m < 2 * m + 1 by omega,
        show m - 1 < 2 * m + 1 by omega]
      ring_nf
      simp [show (2 : F2) = 0 from rfl]
    · exact absurd j.isLt (by omega)
  · have hlt : r.val < m := by
      rcases Nat.lt_or_ge r.val m with h' | h'
      · exact h'
      · exact absurd (Fin.ext (by simp; omega)) h
    simp only [h, ite_false, add_zero]
    simp [ext0, embTop, hlt, show r.val < 2 * m + 1 by omega,
      show r.val - 1 < m by omega, show r.val - 1 < 2 * m + 1 by omega]

/-- The face syndromes of the bottom patch of a configuration of the merged patch are the
merged face syndromes, except at the faces of the top row, which also read the seam qubit
above (Horsman et al., arXiv:1111.4022, Fig. 6). -/
theorem syndrome_embBot (w : RoughQubit m → F2) (r : Fin (m + 1)) (j : Fin m) :
    (hgpHZ (openRepCheck m) (openRepCheck m) *ᵥ (w ∘ embBot m)) (r, j) =
      (hgpHZ (openRepCheck (2 * m + 1)) (openRepCheck m) *ᵥ w) (⟨r.val + (m + 1), by omega⟩, j) +
        if r = 0 then w (seam m j) else 0 := by
  rw [hgpHZ_openRep_mulVec_apply, hgpHZ_openRep_mulVec_apply]
  have hr := r.isLt
  by_cases h : r = 0
  · have hm : 0 < m := by have := j.isLt; omega
    simp only [h, ite_true]
    simp [ext0, embBot, seam, hm, show m ≤ 2 * m by omega, show m < 2 * m by omega]
    ring_nf
    simp [show (2 : F2) = 0 from rfl]
  · have hpos : 0 < r.val := by
      rcases Nat.eq_zero_or_pos r.val with h' | h'
      · exact absurd (Fin.ext h') h
      · exact h'
    simp only [h, ite_false, add_zero]
    have e : r.val - 1 + (m + 1) = r.val + m := by omega
    simp [ext0, embBot, hpos, e, show r.val - 1 < m by omega, show r.val + m ≤ 2 * m by omega,
      show r.val + (m + 1) ≤ 2 * m ↔ r.val < m by omega]

end LatticeSurgery
