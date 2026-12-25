/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LatticeSurgeryMultiLayout
import FTQCLean.FT.MultiCornerPatch

/-!
# A surface-code patch with `2N + 2` corners

Litinski, *A Game of Surface Codes*, arXiv:1808.02892, Appendix "Extended rules"
(`parallelproducts.tex` lines 1103–1105 and Fig. `oldpatches`): "A patch with `2N+2` corners
represents `N` qubits. ... Going clockwise, the dashed boundaries correspond to
`X_1, X_1X_2, X_2X_3, …, X_{N-1}X_N` and `X_N`. Starting to the right of `X_1`, the solid edges
correspond to `Z_1, Z_2, …, Z_N` and the product `Z_1Z_2⋯Z_N`." `FTQCLean.FT.MultiCornerPatch`
records this edge assignment of the tile game (`xEdge`, `zEdge`). This file constructs a
surface-code patch with `2N + 2` corners as a CSS code and identifies its boundary strings with
those edges.

## The patch

The comb of `FTQCLean.FT.LatticeSurgeryMultiLayout`: `N + 1` patches `surfaceCode m`, stacked,
joined along their right columns by a strip of `N (m + 1) + m` qubits (the merged code of the
multi-patch measurement). Its boundary, read clockwise, alternates between `N + 1` segments of one
type, the left sides of the teeth (each carrying the `Z̄` column `surfaceZLogLeft` of its patch),
and `N + 1` segments of the other type, the `N` gaps between consecutive teeth and the outer side
(each carrying `X̄_p X̄_{p'}` of the two adjacent teeth, joined through the strip): `2N + 2`
corners. With `R = N`:

* `MultiCornerPatch.combCode R m`: the CSS code, `X` checks `combHX` (the patch `X` checks, those
  on the right columns extended by the strip qubit between their two boundary qubits) and `Z`
  checks `combHZ` (the patch `Z` checks and the seam checks).
* `MultiCornerPatch.numLogical_combCode`: **it encodes `N` logical qubits**, from the independence
  of its checks (`linearIndependent_combHX_row`, `linearIndependent_combHZ_row`).
* `MultiCornerPatch.zStr k`: the solid edge `k`, the left column of tooth `k + 1` (cyclically).
  `MultiCornerPatch.xStr j`: the dashed edge `j`, the top rows of teeth `j` and `j + 1` with the
  strip qubits between them (for `j = N`, teeth `N` and `0` and the whole strip between them).
* `MultiCornerPatch.zStr_mem`, `MultiCornerPatch.xStr_mem`: the boundary strings commute with all
  checks (they are logical operators or stabilizers).
* `MultiCornerPatch.xStr_dotProduct_zStr`: **for `0 < N` the boundary strings commute and
  anticommute exactly as the edges `xEdge`, `zEdge` of the tile game**: a dashed and a solid
  string anticommute exactly when they meet at a corner.
* `MultiCornerPatch.sum_xStr`: the dashed strings multiply to the identity;
  `MultiCornerPatch.sum_zStr_mem`: the solid strings multiply to a stabilizer.

Together with `MultiCornerPatch.span_xEdge_castSucc` and `span_zEdge_castSucc`, the first `N`
strings of each kind carry the pairing of a full logical frame of the `N` encoded qubits.

**Scope restriction (comb geometry):** the patch is the comb of stacked `surfaceCode m` patches
joined by one strip, not an arbitrary planar region with `2N + 2` boundary segments; the
identification is through the commutation pattern and the products of the strings (pairing with
`xEdge`, `zEdge`), not through an explicit isomorphism of the logical space with `N` qubits. See
`docs/paper-gaps/litinski19_multicorner_patch.tex`.
-/

open Matrix

namespace MultiCornerPatch

open LatticeSurgery CodeDeformation

variable {R m : ℕ}

variable (R m) in
/-- The `X` checks of the comb: the patch `X` checks, those on the right columns extended by
the strip qubit between their two boundary qubits. -/
def combHX : Matrix (Fin (R + 1) × (Fin m × Fin (m + 1))) (StripQubit R m) F2 :=
  Matrix.of fun x => Sum.elim (stackGX R m x) (stackAX R m x)

variable (R m) in
/-- The `Z` checks of the comb: the patch `Z` checks and the seam checks. -/
def combHZ : Matrix ((Fin (R + 1) × (Fin (m + 1) × Fin m)) ⊕ (Fin (R + 1) × Fin (m + 1)))
    (StripQubit R m) F2 :=
  Matrix.of fun y => Sum.elim (fun q => Sum.elim (stackGZ R m q) 0)
    (fun s => Sum.elim (stackSZ R m s) (stackSA R m s)) y

/-- The `X` and `Z` checks of the comb commute. -/
theorem combHX_mul_combHZ_transpose : combHX R m * (combHZ R m)ᵀ = 0 := by
  ext x y
  rw [Matrix.mul_apply', Matrix.zero_apply]
  rcases y with y | y
  · simp only [combHX, combHZ, Matrix.transpose_apply, Matrix.of_apply, Sum.elim_inl]
    change Sum.elim (stackGX R m x) (stackAX R m x) ⬝ᵥ Sum.elim (stackGZ R m y) 0 = 0
    rw [sumElim_dotProduct_sumElim, stack_hxz]; simp
  · simp only [combHX, combHZ, Matrix.transpose_apply, Matrix.of_apply, Sum.elim_inr]
    change Sum.elim (stackGX R m x) (stackAX R m x) ⬝ᵥ
      Sum.elim (stackSZ R m y) (stackSA R m y) = 0
    rw [sumElim_dotProduct_sumElim, stack_hxs]

variable (R m) in
/-- The surface-code patch with `2R + 2` corners: the comb of `R + 1` stacked patches
`surfaceCode m` joined by the strip (Litinski, arXiv:1808.02892, Appendix "Extended rules"). -/
def combCode : CSSCode (StripQubit R m) :=
  CSSCode.ofCheck (combHX R m) (combHZ R m) combHX_mul_combHZ_transpose

/-- The solid edge `k` (Litinski's `Z_{k+1}` for `k < R`, `Z_1 ⋯ Z_R` for `k = R`, up to
stabilizers): the left column of tooth `k + 1`, cyclically. -/
def zStr (k : Fin (R + 1)) : StripQubit R m → F2 :=
  Sum.elim (onPatch (k + 1) (surfaceZLogLeft m)) 0

/-- The strip path of dashed edge `j`. -/
def xPath (j : Fin (R + 1)) : Fin (stripLen R m) → F2 :=
  if (j : ℕ) < R then stackXA m j (j + 1) else stackXA m 0 j

/-- The dashed edge `j`: the top rows of teeth `j` and `j + 1` (cyclically), joined through
the strip. -/
def xStr (j : Fin (R + 1)) : StripQubit R m → F2 :=
  Sum.elim (stackXL m j (j + 1)) (xPath j)

/-- An entry of a matrix-vector product as a dot product. -/
theorem mulVec_apply_eq_dotProduct {ρ κ : Type*} [Fintype κ] (H : Matrix ρ κ F2) (v : κ → F2)
    (i : ρ) : (H *ᵥ v) i = (fun q => H i q) ⬝ᵥ v := rfl

/-- The solid strings commute with every `X` check. -/
theorem zStr_mem (k : Fin (R + 1)) : zStr (m := m) k ∈ (combCode R m).C_X.dual := by
  rw [combCode, CSSCode.ofCheck_C_X, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck]
  funext x
  rw [mulVec_apply_eq_dotProduct, Pi.zero_apply]
  change Sum.elim (stackGX R m x) (stackAX R m x) ⬝ᵥ zStr k = 0
  have h := surfaceZLogLeft_mem_dual_C_X m
  rw [surfaceCode, CSSCode.hgp, CSSCode.ofCheck_C_X, LinearCode.dual_ofGenerator,
    LinearCode.mem_ofCheck] at h
  have h2 := congrFun h x.2
  rw [mulVec_apply_eq_dotProduct, Pi.zero_apply] at h2
  rw [zStr, sumElim_dotProduct_sumElim, dotProduct_zero, add_zero, stackGX, onPatch_dotProduct]
  split_ifs
  · exact h2
  · rfl

/-- `X̄_j X̄_{j'}` is symmetric in `j`, `j'`. -/
theorem stackXL_comm (j j' : Fin (R + 1)) : stackXL m j j' = stackXL m j' j := by
  simp only [stackXL, add_comm]

/-- `X̄_j X̄_j` is the identity. -/
theorem stackXL_self (j : Fin (R + 1)) : stackXL m j j = 0 := by
  simp only [stackXL, F2.vec_add_self]

/-- The empty strip path. -/
theorem stackXA_self (j : Fin (R + 1)) : stackXA m j j = 0 := by
  funext a; simp only [stackXA]; split_ifs <;> first | rfl | omega

/-- `j + 1` does not wrap around below the last index. -/
theorem val_add_one_of_lt {j : Fin (R + 1)} (h : (j : ℕ) < R) :
    ((j + 1 : Fin (R + 1)) : ℕ) = j + 1 := by
  rw [Fin.val_add_one_of_lt (by rw [Fin.lt_last_iff_ne_last]; intro e; rw [e] at h; simp at h)]

/-- An index not below `R` is the last one. -/
theorem eq_last_of_not_lt {j : Fin (R + 1)} (h : ¬ (j : ℕ) < R) : j = Fin.last R :=
  Fin.ext (by have := j.isLt; simp only [Fin.val_last]; omega)

/-- The seam relation for a boundary `X` string. -/
theorem xStr_seam (j : Fin (R + 1)) (s : Fin (R + 1) × Fin (m + 1)) :
    stackXL m j (j + 1) ⬝ᵥ stackSZ R m s + xPath j ⬝ᵥ stackSA R m s = 0 := by
  by_cases hj : (j : ℕ) < R
  · rw [xPath, ite_eq_left hj]
    exact stack_hls j (j + 1) (Fin.lt_def.2 (by rw [val_add_one_of_lt hj]; omega)) s
  · rw [xPath, ite_eq_right hj]
    have hl := eq_last_of_not_lt hj
    rw [hl, Fin.last_add_one, stackXL_comm]
    rcases Nat.eq_zero_or_pos R with hR | hR
    · subst hR
      rw [show Fin.last 0 = 0 from rfl, stackXL_self, stackXA_self]
      simp
    · exact stack_hls 0 (Fin.last R) (Fin.lt_def.2 (by simp; omega)) s

/-- The dashed strings commute with every `Z` check. -/
theorem xStr_mem (j : Fin (R + 1)) : xStr (m := m) j ∈ (combCode R m).C_Z.dual := by
  rw [combCode, CSSCode.ofCheck_C_Z, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck]
  funext y
  rw [mulVec_apply_eq_dotProduct, Pi.zero_apply]
  rcases y with y | y
  · change Sum.elim (stackGZ R m y) 0 ⬝ᵥ xStr j = 0
    rw [xStr, sumElim_dotProduct_sumElim, zero_dotProduct, add_zero, dotProduct_comm,
      stack_hlz]
  · change Sum.elim (stackSZ R m y) (stackSA R m y) ⬝ᵥ xStr j = 0
    rw [xStr, sumElim_dotProduct_sumElim, dotProduct_comm, dotProduct_comm (stackSA R m y)]
    exact xStr_seam j y

/-- In `Fin (R + 1)` with `0 < R`, adding one moves every index. -/
theorem add_one_ne_self (hR : 0 < R) (k : Fin (R + 1)) : k + 1 ≠ k := by
  intro e
  have := congrArg Fin.val e
  rw [Fin.val_add_one] at this
  split_ifs at this with h
  · rw [h] at this; simp at this; omega
  · omega

/-- **The boundary strings meet as the edges of the tile game** (Litinski, arXiv:1808.02892,
Appendix "Extended rules", lines 1104–1105): for `0 < R` the dashed string `j` and the solid
string `k` anticommute exactly when `xEdge j` and `zEdge k` do, that is, when they meet at a
corner. -/
theorem xStr_dotProduct_zStr (hR : 0 < R) (j k : Fin (R + 1)) :
    xStr (m := m) j ⬝ᵥ zStr k = xEdge j ⬝ᵥ zEdge k := by
  rw [xEdge_dotProduct_zEdge hR, xStr, zStr, sumElim_dotProduct_sumElim, dotProduct_zero,
    add_zero, stackXL, add_dotProduct, onPatch_dotProduct, onPatch_dotProduct,
    surfaceXLog_dotProduct_surfaceZLogLeft]
  simp only [add_left_inj]
  by_cases h1 : j = k + 1 <;> by_cases h2 : j = k
  · exact absurd (h2 ▸ h1) (add_one_ne_self hR k).symm
  · simp [h1]; omega
  · simp [h2]; omega
  · simp [h1, h2]

/-- Sums of vectors on `ι ⊕ α` are componentwise. -/
theorem sum_sumElim {ι α : Type*} {P : Type*} [Fintype P] (f : P → ι → F2) (g : P → α → F2) :
    ∑ p, (Sum.elim (f p) (g p) : ι ⊕ α → F2) = Sum.elim (∑ p, f p) (∑ p, g p) := by
  funext q; rcases q with q | q <;> simp [Finset.sum_apply]

/-- The blocks `[M i, M (i + 1))`, `i < R`, partition `[0, M R)`. -/
theorem sum_interval_blocks (M R a : ℕ) (hM : 0 < M) :
    ∑ i : Fin R, (if M * (i : ℕ) ≤ a ∧ a < M * ((i : ℕ) + 1) then (1 : F2) else 0) =
      if a < M * R then 1 else 0 := by
  have hc : ∀ i : ℕ, (M * i ≤ a ∧ a < M * (i + 1)) ↔ i = a / M := by
    intro i
    have h1 : i ≤ a / M ↔ i * M ≤ a := Nat.le_div_iff_mul_le hM
    have h2 : a / M < i + 1 ↔ a < (i + 1) * M := Nat.div_lt_iff_lt_mul hM
    rw [mul_comm i M] at h1
    rw [mul_comm (i + 1) M] at h2
    rw [mul_add, mul_one] at h2 ⊢
    constructor
    · rintro ⟨h3, h4⟩; have := h1.2 h3; have := h2.2 h4; omega
    · intro h; exact ⟨h1.1 (by omega), h2.1 (by omega)⟩
  simp only [hc]
  rw [sum_fin_ite_val_eq R (a / M) fun _ => 1]
  congr 1
  rw [Nat.div_lt_iff_lt_mul hM, mul_comm]

/-- **The dashed strings multiply to the identity**: every tooth is the end of two of them, and
the strip paths of the first `R` add up to that of the last. -/
theorem sum_xStr : ∑ j : Fin (R + 1), xStr (m := m) j = 0 := by
  simp only [xStr]
  rw [sum_sumElim]
  have h1 : ∑ j : Fin (R + 1), stackXL m j (j + 1) = 0 := by
    simp only [stackXL, Finset.sum_add_distrib]
    have hs := Equiv.sum_comp (Equiv.addRight (1 : Fin (R + 1))) fun j => onPatch j (surfaceXLog m)
    simp only [Equiv.coe_addRight] at hs
    rw [hs, F2.vec_add_self]
  have h2 : ∑ j : Fin (R + 1), xPath (m := m) j = 0 := by
    funext a
    rw [Finset.sum_apply, Fin.sum_univ_castSucc, Pi.zero_apply]
    have hl : xPath (m := m) (Fin.last R) a =
        if (a : ℕ) < (m + 1) * R then 1 else 0 := by
      simp [xPath, stackXA]
    have hc : ∀ i : Fin R, xPath (m := m) (Fin.castSucc i) a =
        if (m + 1) * (i : ℕ) ≤ a ∧ (a : ℕ) < (m + 1) * ((i : ℕ) + 1) then 1 else 0 := by
      intro i
      have hi : ((Fin.castSucc i : Fin (R + 1)) : ℕ) < R := by simp
      rw [xPath, ite_eq_left hi, stackXA, val_add_one_of_lt hi, Fin.val_castSucc]
    simp only [hc, hl, sum_interval_blocks (m + 1) R a (Nat.succ_pos m)]
    split_ifs <;> decide
  rw [h1, h2]
  funext q; rcases q with q | q <;> rfl

/-- The column sums of the open repetition check: every inner bit lies on two checks, the two
end bits on one. -/
theorem sum_openRepCheck_col (c : Fin (m + 1)) :
    ∑ j : Fin m, openRepCheck m j c =
      (if c = 0 then 1 else 0) + if c = Fin.last m then 1 else 0 := by
  have hsplit : ∀ j : Fin m, openRepCheck m j c =
      (if (j : ℕ) = c then 1 else 0) + if (j : ℕ) = (c : ℕ) - 1 ∧ 0 < (c : ℕ) then 1 else 0 := by
    intro j
    simp only [openRepCheck, Matrix.of_apply]
    split_ifs <;> first | rfl | omega
  simp only [hsplit, Finset.sum_add_distrib]
  rw [sum_fin_ite_val_eq m c fun _ => 1]
  have h2 : ∑ j : Fin m, (if (j : ℕ) = (c : ℕ) - 1 ∧ 0 < (c : ℕ) then (1 : F2) else 0) =
      if 0 < (c : ℕ) then 1 else 0 := by
    by_cases hc : 0 < (c : ℕ)
    · simp only [hc, and_true]
      rw [sum_fin_ite_val_eq m ((c : ℕ) - 1) fun _ => 1]
      simp only [ite_true]
      rw [ite_eq_left (by omega)]
    · simp [hc]
  rw [h2]
  have hc := c.isLt
  simp only [Fin.ext_iff, Fin.val_zero, Fin.val_last]
  split_ifs <;> first | rfl | omega

/-- The row sums of the open repetition check: every check has two bits. -/
theorem sum_openRepCheck_row (i : Fin m) : ∑ r : Fin (m + 1), openRepCheck m i r = 0 := by
  have hsplit : ∀ r : Fin (m + 1), openRepCheck m i r =
      (if (r : ℕ) = i then 1 else 0) + if (r : ℕ) = (i : ℕ) + 1 then 1 else 0 := by
    intro r
    simp only [openRepCheck, Matrix.of_apply]
    split_ifs <;> first | rfl | omega
  simp only [hsplit, Finset.sum_add_distrib]
  rw [sum_fin_ite_val_eq (m + 1) i fun _ => 1, sum_fin_ite_val_eq (m + 1) ((i : ℕ) + 1) fun _ => 1]
  have := i.isLt
  rw [ite_eq_left (by omega), ite_eq_left (by omega)]
  decide

/-- The `Z` checks of `surfaceCode m` multiply to the product of its two `Z̄` columns. -/
theorem sum_hgpHZ_row :
    ∑ y, (fun q => hgpHZ (openRepCheck m) (openRepCheck m) y q) =
      surfaceZLogLeft m + surfaceZLogRight m := by
  funext q
  rcases q with ⟨r', c'⟩ | ⟨i, j'⟩
  · simp only [Finset.sum_apply, Fintype.sum_prod_type, hgpHZ_apply_inl, Pi.add_apply,
      surfaceZLogLeft, surfaceZLogRight, Sum.elim_inl]
    rw [Finset.sum_eq_single r']
    · simp only [ite_true]
      exact sum_openRepCheck_col c'
    · intro b _ hb; simp [hb]
    · simp
  · simp only [Finset.sum_apply, Fintype.sum_prod_type, hgpHZ_apply_inr, Pi.add_apply,
      surfaceZLogLeft, surfaceZLogRight, Sum.elim_inr, add_zero]
    rw [Finset.sum_comm, Finset.sum_eq_single j']
    · simp only [ite_true]
      exact sum_openRepCheck_row i
    · intro b _ hb; simp [hb]
    · simp

/-- **The solid strings multiply to a stabilizer**: the left column of a patch is its right column
times all its `Z` checks, and the right columns multiply to the product of the seam checks. -/
theorem sum_zStr_mem : ∑ k : Fin (R + 1), zStr (m := m) k ∈ (combCode R m).C_Z := by
  rw [combCode, CSSCode.ofCheck_C_Z]
  have he : ∑ k : Fin (R + 1), zStr (m := m) k =
      ∑ q, (Sum.elim (stackGZ R m q) 0 : StripQubit R m → F2) +
        ∑ s, Sum.elim (stackSZ R m s) (stackSA R m s) := by
    simp only [zStr]
    rw [sum_sumElim, sum_sumElim, sum_sumElim, sumElim_add_sumElim, stack_hsa, stack_hsz,
      Finset.sum_const_zero, add_zero]
    have hs := Equiv.sum_comp (Equiv.addRight (1 : Fin (R + 1)))
      fun p => onPatch (m := m) p (surfaceZLogLeft m)
    simp only [Equiv.coe_addRight] at hs
    rw [hs, Finset.sum_const_zero]
    congr 1
    have hgz : ∑ q, stackGZ R m q =
        ∑ p, onPatch p (surfaceZLogLeft m + surfaceZLogRight m) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← sum_hgpHZ_row, onPatch_sum]
      rfl
    rw [hgz, stackZProd, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    funext x
    simp only [onPatch, Pi.add_apply]
    split_ifs
    · rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
    · simp
  rw [he]
  refine Submodule.add_mem _ (Submodule.sum_mem _ fun q _ => ?_)
    (Submodule.sum_mem _ fun s _ => ?_)
  · exact LinearCode.row_mem_ofGenerator (combHZ R m) (Sum.inl q)
  · exact LinearCode.row_mem_ofGenerator (combHZ R m) (Sum.inr s)

/-! ### The number of logical qubits -/

/-- Rows are independent when the rank is their number. -/
theorem linearIndependent_row_of_rank {ρ κ : Type*} [Fintype ρ] [Finite κ] {H : Matrix ρ κ F2}
    (h : H.rank = Fintype.card ρ) : LinearIndependent F2 H.row := by
  rw [linearIndependent_iff_card_eq_finrank_span, ← h, ← Matrix.finrank_span_range_row]
  rfl

/-- The `X` checks of `surfaceCode m` are independent. -/
theorem linearIndependent_hgpHX_row :
    LinearIndependent F2 (hgpHX (openRepCheck m) (openRepCheck m)).row := by
  refine linearIndependent_row_of_rank ?_
  have h := finrank_mul_add_rank_hgpHX (openRepCheck m) (openRepCheck m)
  rw [finrank_ofCheck_openRepCheck_transpose, zero_mul, zero_add] at h
  rw [h, Fintype.card_prod]

/-- The `Z` checks of `surfaceCode m` are independent. -/
theorem linearIndependent_hgpHZ_row :
    LinearIndependent F2 (hgpHZ (openRepCheck m) (openRepCheck m)).row := by
  refine linearIndependent_row_of_rank ?_
  have h := finrank_mul_add_rank_hgpHZ (openRepCheck m) (openRepCheck m)
  rw [finrank_ofCheck_openRepCheck_transpose, mul_zero, zero_add] at h
  rw [h, Fintype.card_prod]

/-- Independent families placed on the patches stay independent. -/
theorem eq_zero_of_sum_onPatch {ρ : Type*} [Fintype ρ] {v : ρ → SurfaceQubit m → F2}
    (hv : LinearIndependent F2 v) (c : Fin (R + 1) × ρ → F2)
    (h : ∑ x, c x • onPatch x.1 (v x.2) = 0) : c = 0 := by
  funext ⟨p, y⟩
  have hp : ∑ y, c (p, y) • v y = 0 := by
    funext q
    have := congrFun h (p, q)
    simp only [Finset.sum_apply, Pi.smul_apply, onPatch, smul_eq_mul, mul_ite, mul_zero,
      Fintype.sum_prod_type, Pi.zero_apply] at this
    rw [Finset.sum_eq_single p (fun b _ hb => by simp [Ne.symm hb]) (by simp)] at this
    simpa [Finset.sum_apply] using this
  exact Fintype.linearIndependent_iff.1 hv _ hp y

/-- The `X` checks of the comb are independent. -/
theorem linearIndependent_combHX_row : LinearIndependent F2 (combHX R m).row := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hd : ∑ x, c x • onPatch x.1
      ((hgpHX (openRepCheck m) (openRepCheck m)).row x.2) = 0 := by
    funext q
    have := congrFun hc (Sum.inl q)
    simpa [Finset.sum_apply, combHX, Matrix.row, stackGX] using this
  exact congrFun (eq_zero_of_sum_onPatch linearIndependent_hgpHX_row c hd)

/-- The `Z` checks of the comb are independent: a relation among them is one among the
seam checks alone on the strip, so all or none of them; all of them multiply to `Z̄₀ ⋯ Z̄_R` on the
patches, which is not a product of patch checks. -/
theorem linearIndependent_combHZ_row : LinearIndependent F2 (combHZ R m).row := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hdata : ∑ q, c (Sum.inl q) • stackGZ R m q + ∑ s, c (Sum.inr s) • stackSZ R m s = 0 := by
    funext x
    have := congrFun hc (Sum.inl x)
    simpa [Finset.sum_apply, combHZ, Matrix.row, Fintype.sum_sum_type] using this
  have hanc : ∑ s, c (Sum.inr s) • stackSA R m s = 0 := by
    funext a
    have := congrFun hc (Sum.inr a)
    simpa [Finset.sum_apply, combHZ, Matrix.row, Fintype.sum_sum_type] using this
  let κ : Fin (stripLen R m + 1) → F2 := fun g => c (Sum.inr ((bIdx R m).symm g))
  have hκ : ∑ g, κ g • stripAnc (stripLen R m) g = 0 := by
    rw [← hanc, ← Equiv.sum_comp (bIdx R m)]
    simp [κ, stackSA]
  have hseam : ∀ s, c (Sum.inr s) = κ (bIdx R m s) := fun s => by simp [κ]
  have hz : ∀ s, c (Sum.inr s) = 0 := by
    intro s
    rcases stripAnc_ker _ κ hκ with h0 | h1
    · rw [hseam, h0]; rfl
    · exfalso
      have hS : ∑ s, c (Sum.inr s) • stackSZ R m s = stackZProd R m := by
        rw [← stack_hsz]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [hseam, h1, one_smul]
      rw [hS] at hdata
      have h := congrArg (· ⬝ᵥ onPatch (0 : Fin (R + 1)) (surfaceXLog m)) hdata
      simp only [add_dotProduct, sum_dotProduct, smul_dotProduct, zero_dotProduct] at h
      have h2 : ∀ q, stackGZ R m q ⬝ᵥ onPatch (0 : Fin (R + 1)) (surfaceXLog m) = 0 := by
        intro q
        rw [stackGZ, onPatch_dotProduct, dotProduct_comm, surfaceXLog_dotProduct_hgpHZ, ite_self]
      have h3 : stackZProd R m ⬝ᵥ onPatch (0 : Fin (R + 1)) (surfaceXLog m) = 1 := by
        simp only [stackZProd, sum_dotProduct, onPatch_dotProduct, Finset.sum_ite_eq',
          Finset.mem_univ, ite_true]
        rw [dotProduct_comm, surfaceXLog_dotProduct_surfaceZLogRight]
      simp only [h2, smul_zero, Finset.sum_const_zero, zero_add, h3] at h
      exact one_ne_zero h
  have hd : ∑ x, c (Sum.inl x) • onPatch x.1
      ((hgpHZ (openRepCheck m) (openRepCheck m)).row x.2) = 0 := by
    have hS : ∑ s, c (Sum.inr s) • stackSZ R m s = 0 :=
      Finset.sum_eq_zero fun s _ => by rw [hz, zero_smul]
    rw [hS, add_zero] at hdata
    exact hdata
  have hl := eq_zero_of_sum_onPatch linearIndependent_hgpHZ_row (fun x => c (Sum.inl x)) hd
  intro i
  rcases i with i | i
  · exact congrFun hl i
  · exact hz i

/-- **The patch with `2R + 2` corners encodes `R` logical qubits** (Litinski, arXiv:1808.02892,
Appendix "Extended rules", line 1103). -/
theorem numLogical_combCode : (combCode R m).toStabCode.numLogical = R := by
  have h := CSSCode.numLogical_ofCheck_add (combHX R m) (combHZ R m) combHX_mul_combHZ_transpose
  rw [linearIndependent_combHX_row.rank_matrix, linearIndependent_combHZ_row.rank_matrix] at h
  change (combCode R m).toStabCode.numLogical + _ + _ = _ at h
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at h
  simp only [stripLen] at h
  have e : (R + 1) * ((m + 1) * (m + 1) + m * m) + (R * (m + 1) + m) =
      R + (R + 1) * (m * (m + 1)) + ((R + 1) * ((m + 1) * m) + (R + 1) * (m + 1)) := by ring
  omega

end MultiCornerPatch
