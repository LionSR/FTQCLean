/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LatticeSurgeryMultiLayout
import FTQCLean.FT.MultiCornerPatch
import FTQCLean.Stabilizer.CSSLogicalBasis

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

* `MultiCornerPatch.combLX`, `MultiCornerPatch.combLZ`, `MultiCornerPatch.isLogicalBasis_combCode`,
  `MultiCornerPatch.combLogicalFrame`: explicit CSS logical basis and stabilizer logical frame of
  `N` qubits, giving the explicit isomorphism `N(S) / S ≃* Pauli (Fin N)`
  (`combLogicalFrame.quotientEquiv`).
* `MultiCornerPatch.logicalHom_xStr`, `MultiCornerPatch.logicalHom_zStr`: under
  `combLogicalFrame.logicalHom`, every dashed boundary string `xStr j` performs
  `Pauli.ofX (xEdge j)` and every solid boundary string `zStr k` performs `Pauli.ofZ (zEdge k)`,
  and the first `N` strings of each kind are linearly independent modulo stabilizers
  (`eq_zero_of_sum_xStr_castSucc_mem`, `eq_zero_of_sum_zStr_castSucc_mem`).
* `MultiCornerPatch.xDistGE_combCode`, `MultiCornerPatch.zDistance_combCode_eq_one`,
  `MultiCornerPatch.distance_combCode_eq_one`: the `X`-distance is at least `m + 1`, while for
  `0 < N` the `Z`-distance (and stabilizer distance) is `1` because adjacent teeth are joined by a
  one-qubit-wide neck (`bridgeZ p`) that lies in no `X` check.

**Scope restriction (comb geometry and neck width):** the patch is the comb of stacked
`surfaceCode m` patches joined by a one-qubit-wide strip, not an arbitrary planar region with
`2N + 2` boundary segments (and because the strip is one qubit wide between adjacent teeth, its
`Z`-distance is `1` for `0 < N`). See `docs/paper-gaps/litinski19_multicorner_patch.tex`.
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

/-! ### Logical basis, explicit edge identification, and distance -/

/-- The `j`-th logical `X` basis string `X̄_{j+1}` (one-indexed) of the comb patch: the product of
the first `j + 1` dashed boundary strings `xStr 0, …, xStr j` (Litinski, arXiv:1808.02892,
Appendix "Extended rules", Fig. `oldpatches`d). -/
def combLX (j : Fin R) : StripQubit R m → F2 :=
  ∑ i ∈ Finset.univ.filter (· ≤ j), xStr (Fin.castSucc i)

/-- The `k`-th logical `Z` basis string `Z̄_{k+1}` (one-indexed) of the comb patch: the solid
boundary string `zStr k` (Litinski, arXiv:1808.02892, Appendix "Extended rules",
Fig. `oldpatches`d). -/
def combLZ (k : Fin R) : StripQubit R m → F2 :=
  zStr (Fin.castSucc k)

/-- Each basis string `combLX j` commutes with every `Z` check of the comb. -/
theorem combLX_mem (j : Fin R) : combLX (m := m) j ∈ (combCode R m).C_Z.dual :=
  Submodule.sum_mem _ fun i _ => xStr_mem (Fin.castSucc i)

/-- Each basis string `combLZ k` commutes with every `X` check of the comb. -/
theorem combLZ_mem (k : Fin R) : combLZ (m := m) k ∈ (combCode R m).C_X.dual :=
  zStr_mem (Fin.castSucc k)

/-- The canonical logical strings `combLX` and `combLZ` pair as a Kronecker delta:
`combLZ k ⬝ combLX j = δ_{k j}`. -/
theorem combLZ_dotProduct_combLX (k j : Fin R) :
    combLZ (m := m) k ⬝ᵥ combLX j = if k = j then 1 else 0 := by
  have hR : 0 < R := Nat.pos_of_ne_zero fun h => by subst h; exact Fin.elim0 k
  rw [dotProduct_comm, combLX, combLZ, sum_dotProduct]
  have hterm : ∀ i : Fin R, xStr (m := m) (Fin.castSucc i) ⬝ᵥ zStr (Fin.castSucc k) =
      if k.val = i.val ∨ k.val + 1 = i.val then 1 else 0 := by
    intro i
    rw [xStr_dotProduct_zStr hR, zEdge_castSucc, dotProduct_single, mul_one, xEdge,
      Fin.val_castSucc]
  simp only [hterm]
  rcases lt_trichotomy k j with hlt | rfl | hgt
  · rw [ite_eq_right hlt.ne]
    rw [Finset.sum_boole]
    let k' : Fin R := ⟨k.val + 1, by omega⟩
    have hfilt : (Finset.univ.filter (· ≤ j)).filter
        (fun i : Fin R => k.val = i.val ∨ k.val + 1 = i.val) = {k, k'} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Fin.ext_iff, Fin.le_def, k']
      have : k.val < j.val := hlt
      omega
    rw [hfilt, Finset.card_pair (by simp [Fin.ext_iff, k'])]
    decide
  · rw [ite_eq_left rfl, Finset.sum_eq_single k]
    · simp
    · intro i hi hik
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def] at hi
      have : i.val ≠ k.val := fun h => hik (Fin.ext h)
      have : ¬ (k.val = i.val ∨ k.val + 1 = i.val) := by omega
      simp [this]
    · simp
  · rw [ite_eq_right hgt.ne']
    refine Finset.sum_eq_zero fun i hi => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def] at hi
    have : j.val < k.val := hgt
    have : ¬ (k.val = i.val ∨ k.val + 1 = i.val) := by omega
    simp [this]

/-- **Explicit CSS logical basis of the `2R + 2`-corner comb patch** (Litinski, arXiv:1808.02892,
Appendix "Extended rules", lines 1103–1105). -/
theorem isLogicalBasis_combCode :
    (combCode R m).IsLogicalBasis (combLX (m := m)) combLZ :=
  CSSCode.IsLogicalBasis.ofPairing combLX_mem combLZ_mem combLZ_dotProduct_combLX
    (by rw [Fintype.card_fin, numLogical_combCode])

/-- **Explicit stabilizer logical frame of the `2R + 2`-corner comb patch**: gives the explicit
isomorphism `N(S) / S ≃* Pauli (Fin R)` (`combLogicalFrame.quotientEquiv`) and logical readout
`combLogicalFrame.logicalHom` (Litinski, arXiv:1808.02892, Appendix "Extended rules"). -/
def combLogicalFrame : (combCode R m).toStabCode.LogicalFrame (Fin R) :=
  (isLogicalBasis_combCode (R := R) (m := m)).toLogicalFrame

/-- Every dashed boundary string `xStr j` equals the exact sum of logical `X` basis strings
specified by the tile-game edge `xEdge j` (Litinski, arXiv:1808.02892, Fig. `oldpatches`d). -/
theorem xStr_eq_sum_combLX (j : Fin (R + 1)) :
    xStr (m := m) j = ∑ i : Fin R, xEdge j i • combLX i := by
  induction j using Fin.lastCases with
  | last =>
    rcases Nat.eq_zero_or_pos R with rfl | hR
    · simp only [Finset.univ_eq_empty, Finset.sum_empty]
      have h0 := sum_xStr (R := 0) (m := m)
      simpa using h0
    · let l : Fin R := ⟨R - 1, by omega⟩
      have hxe : ∀ i : Fin R, xEdge (Fin.last R) i = if i = l then 1 else 0 := by
        intro i
        simp only [xEdge, Fin.val_last, Fin.ext_iff, l]
        have := i.isLt
        split_ifs <;> first | rfl | omega
      simp only [hxe, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      have hle : Finset.univ.filter (· ≤ l) = Finset.univ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Fin.le_def]
        change i.val ≤ R - 1
        have := i.isLt; omega
      rw [combLX, hle]
      have hsum := sum_xStr (R := R) (m := m)
      rw [Fin.sum_univ_castSucc] at hsum
      exact (CharTwo.add_eq_zero.mp hsum).symm
  | cast a =>
    rcases Nat.eq_zero_or_pos a.val with ha0 | hapos
    · have ha : a = ⟨0, a.pos⟩ := Fin.ext ha0
      have hxe : ∀ i : Fin R, xEdge (Fin.castSucc a) i = if i = a then 1 else 0 := by
        intro i
        simp only [xEdge, Fin.val_castSucc, Fin.ext_iff]
        split_ifs <;> first | rfl | omega
      simp only [hxe, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      have hle : Finset.univ.filter (· ≤ a) = {a} := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.le_def, Fin.ext_iff]; omega
      rw [combLX, hle, Finset.sum_singleton]
    · let b : Fin R := ⟨a.val - 1, by omega⟩
      have hba : b ≠ a := fun h => by have := congrArg Fin.val h; simp [b] at this; omega
      have hxe : ∀ i : Fin R, xEdge (Fin.castSucc a) i =
          (if i = a then 1 else 0) + (if i = b then 1 else 0) := by
        intro i
        simp only [xEdge, Fin.val_castSucc, Fin.ext_iff, b]
        split_ifs <;> first | rfl | omega
      simp only [hxe, add_smul, Finset.sum_add_distrib, ite_smul, one_smul, zero_smul,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      have hle : Finset.univ.filter (· ≤ a) = insert a (Finset.univ.filter (· ≤ b)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.le_def, Fin.ext_iff, b]; omega
      have ha_not : a ∉ Finset.univ.filter (· ≤ b) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, b]; omega
      rw [combLX, hle, Finset.sum_insert ha_not]
      change xStr (Fin.castSucc a) = xStr (Fin.castSucc a) + combLX b + combLX b
      rw [add_assoc, F2.vec_add_self, add_zero]

/-- Every solid boundary string `zStr k` equals the sum of logical `Z` basis strings specified by
the tile-game edge `zEdge k`, up to a `Z` stabilizer of the comb patch (Litinski, arXiv:1808.02892,
Fig. `oldpatches`d). -/
theorem zStr_sub_sum_combLZ_mem (k : Fin (R + 1)) :
    zStr (m := m) k - ∑ i : Fin R, zEdge k i • combLZ i ∈ (combCode R m).C_Z := by
  induction k using Fin.lastCases with
  | last =>
    have hze : ∀ i : Fin R, zEdge (Fin.last R) i = 1 := by
      intro i; simp [zEdge]
    simp only [hze, one_smul, combLZ]
    have heq : zStr (m := m) (Fin.last R) - ∑ i : Fin R, zStr (Fin.castSucc i) =
        ∑ k : Fin (R + 1), zStr k := by
      rw [Fin.sum_univ_castSucc, sub_eq_add_neg, CharTwo.neg_eq, add_comm]
    rw [heq]
    exact sum_zStr_mem
  | cast i₀ =>
    rw [zEdge_castSucc]
    simp only [Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, combLZ, sub_self]
    exact (combCode R m).C_Z.zero_mem

private theorem toHom_ofX_comb (u : Fin R → F2) :
    (combLogicalFrame (R := R) (m := m)).toHom (Pauli.ofX u) =
      Pauli.ofX (∑ i : Fin R, u i • combLX i) := by
  have haux : ∀ s : Finset (Fin R),
      (combLogicalFrame (R := R) (m := m)).toHom
        (Pauli.ofX (∑ i ∈ s, u i • Pi.single i (1 : F2))) =
        Pauli.ofX (∑ i ∈ s, u i • combLX i) := by
    intro s
    induction s using Finset.induction with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, GenPauli.ofX_add, GenPauli.ofX_add,
        map_mul, ih]
      congr 1
      rcases F2.eq_zero_or_eq_one (u a) with h0 | h1
      · simp [h0]
      · simp only [h1, one_smul]
        change (combLogicalFrame (R := R) (m := m)).toHom (Pauli.X a) = Pauli.ofX (combLX a)
        rw [StabCode.LogicalFrame.toHom_X]
        rfl
  have hu : u = ∑ i : Fin R, u i • Pi.single i (1 : F2) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hu]
  exact haux Finset.univ

private theorem toHom_ofZ_comb (v : Fin R → F2) :
    (combLogicalFrame (R := R) (m := m)).toHom (Pauli.ofZ v) =
      Pauli.ofZ (∑ i : Fin R, v i • combLZ i) := by
  have haux : ∀ s : Finset (Fin R),
      (combLogicalFrame (R := R) (m := m)).toHom
        (Pauli.ofZ (∑ i ∈ s, v i • Pi.single i (1 : F2))) =
        Pauli.ofZ (∑ i ∈ s, v i • combLZ i) := by
    intro s
    induction s using Finset.induction with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, GenPauli.ofZ_add, GenPauli.ofZ_add,
        map_mul, ih]
      congr 1
      rcases F2.eq_zero_or_eq_one (v a) with h0 | h1
      · simp [h0]
      · simp only [h1, one_smul]
        change (combLogicalFrame (R := R) (m := m)).toHom (Pauli.Z a) = Pauli.ofZ (combLZ a)
        rw [StabCode.LogicalFrame.toHom_Z]
        rfl
  have hv : v = ∑ i : Fin R, v i • Pi.single i (1 : F2) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  exact haux Finset.univ

/-- **Every dashed boundary string performs its tile-game edge operator** under the logical
isomorphism `combLogicalFrame.logicalHom` (Litinski, arXiv:1808.02892, Appendix "Extended rules",
Fig. `oldpatches`d). -/
theorem logicalHom_xStr (j : Fin (R + 1)) :
    (combLogicalFrame (R := R) (m := m)).logicalHom
      ⟨Pauli.ofX (xStr j), CSSCode.ofX_mem_normalizer_toStabCode_iff.2 (xStr_mem j)⟩ =
      Pauli.ofX (xEdge j) := by
  have h : (⟨Pauli.ofX (xStr (m := m) j),
      CSSCode.ofX_mem_normalizer_toStabCode_iff.2 (xStr_mem j)⟩ :
      (combCode R m).toStabCode.normalizer) =
      ⟨(combLogicalFrame (R := R) (m := m)).toHom (Pauli.ofX (xEdge j)),
        (combLogicalFrame (R := R) (m := m)).toHom_mem_normalizer _⟩ := by
    ext1
    dsimp only
    rw [toHom_ofX_comb, ← xStr_eq_sum_combLX]
  rw [h, StabCode.LogicalFrame.logicalHom_toHom]

/-- **Every solid boundary string performs its tile-game edge operator** under the logical
isomorphism `combLogicalFrame.logicalHom` (Litinski, arXiv:1808.02892, Appendix "Extended rules",
Fig. `oldpatches`d). -/
theorem logicalHom_zStr (k : Fin (R + 1)) :
    (combLogicalFrame (R := R) (m := m)).logicalHom
      ⟨Pauli.ofZ (zStr k), CSSCode.ofZ_mem_normalizer_toStabCode_iff.2 (zStr_mem k)⟩ =
      Pauli.ofZ (zEdge k) := by
  let N : (combCode R m).toStabCode.normalizer :=
    ⟨Pauli.ofZ (zStr k), CSSCode.ofZ_mem_normalizer_toStabCode_iff.2 (zStr_mem k)⟩
  let L := combLogicalFrame (R := R) (m := m)
  let M : (combCode R m).toStabCode.normalizer :=
    ⟨L.toHom (Pauli.ofZ (zEdge k)), L.toHom_mem_normalizer _⟩⁻¹ * N
  have hM : (M : Pauli (StripQubit R m)) ∈ (combCode R m).toStabCode := by
    change (L.toHom (Pauli.ofZ (zEdge k)))⁻¹ * Pauli.ofZ (zStr k) ∈ (combCode R m).toStabCode
    rw [toHom_ofZ_comb, GenPauli.ofZ_inv, ← GenPauli.ofZ_add]
    have hvec : -∑ i : Fin R, zEdge k i • combLZ (m := m) i + zStr k =
        zStr k - ∑ i : Fin R, zEdge k i • combLZ i := by rw [sub_eq_add_neg, add_comm]
    rw [hvec]
    exact CSSCode.ofZ_mem_toStabCode (zStr_sub_sum_combLZ_mem k)
  have h1 : L.logicalHom M = 1 := L.logicalHom_eq_one_iff.2 hM
  simp only [M, map_mul, map_inv, L.logicalHom_toHom] at h1
  exact (inv_mul_eq_one.mp h1).symm

/-- The first `R` solid boundary strings are linearly independent modulo `Z` stabilizers. -/
theorem eq_zero_of_sum_zStr_castSucc_mem {c : Fin R → F2}
    (h : ∑ k : Fin R, c k • zStr (m := m) (Fin.castSucc k) ∈ (combCode R m).C_Z) : c = 0 :=
  (isLogicalBasis_combCode (R := R) (m := m)).dual.eq_zero_of_sum_smul_mem h

/-- The first `R` dashed boundary strings are linearly independent modulo `X` stabilizers. -/
theorem eq_zero_of_sum_xStr_castSucc_mem {c : Fin R → F2}
    (h : ∑ j : Fin R, c j • xStr (m := m) (Fin.castSucc j) ∈ (combCode R m).C_X) : c = 0 := by
  have hdot : ∀ k : Fin R, (∑ j : Fin R, c j • xStr (m := m) (Fin.castSucc j)) ⬝ᵥ combLZ k = 0 :=
    fun k => (isLogicalBasis_combCode (R := R) (m := m)).dotProduct_lz_eq_zero h k
  have hrec : ∀ d (hd : d < R), c ⟨R - 1 - d, by omega⟩ = 0 := by
    intro d
    induction d with
    | zero =>
      intro hd
      have hR : 0 < R := by omega
      let k : Fin R := ⟨R - 1, by omega⟩
      have hk := hdot k
      rw [sum_dotProduct] at hk
      have hterm : ∀ j : Fin R, (c j • xStr (m := m) (Fin.castSucc j)) ⬝ᵥ combLZ k =
          if j = k then c k else 0 := by
        intro j
        rw [smul_dotProduct, combLZ, xStr_dotProduct_zStr hR, zEdge_castSucc, dotProduct_single,
          mul_one, xEdge, Fin.val_castSucc]
        by_cases hjk : j = k
        · subst hjk; simp [k]
        · have hjne : j.val ≠ R - 1 := fun h => hjk (Fin.ext (by simp [k, h]))
          have := j.isLt
          have h1 : ¬ (k.val = j.val ∨ k.val + 1 = j.val) := by simp [k]; omega
          simp [hjk, h1]
      simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hk
      simpa [k] using hk
    | succ d ih =>
      intro hd
      have hR : 0 < R := by omega
      let k : Fin R := ⟨R - 1 - (d + 1), by omega⟩
      let k' : Fin R := ⟨R - 1 - d, by omega⟩
      have hk' : c k' = 0 := ih (by omega)
      have hk := hdot k
      rw [sum_dotProduct] at hk
      have hterm : ∀ j : Fin R, (c j • xStr (m := m) (Fin.castSucc j)) ⬝ᵥ combLZ k =
          if j = k then c k else 0 := by
        intro j
        rw [smul_dotProduct, combLZ, xStr_dotProduct_zStr hR, zEdge_castSucc, dotProduct_single,
          mul_one, xEdge, Fin.val_castSucc]
        by_cases hjk : j = k
        · subst hjk; simp [k]
        · by_cases hjk' : j = k'
          · subst hjk'; simp [hk', hjk]
          · have h1 : ¬ (k.val = j.val ∨ k.val + 1 = j.val) := by
              intro hor
              rcases hor with h0 | h1
              · exact hjk (Fin.ext h0.symm)
              · exact hjk' (Fin.ext (by simp [k, k'] at h1 ⊢; omega))
            simp [h1, hjk]
      simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hk
      exact hk
  funext j
  have hj := hrec (R - 1 - j.val) (by omega)
  have heq : (⟨R - 1 - (R - 1 - j.val), by omega⟩ : Fin R) = j := Fin.ext (by dsimp; omega)
  rwa [heq] at hj

/-- **The `X`-distance of the `2R + 2`-corner comb patch is at least `m + 1`**: every `X`-type
operator commuting with the `Z` checks and anticommuting with a solid edge `combLZ k` restricts on
tooth `k + 1` to a nontrivial `X`-logical of `surfaceCode m`, hence has weight at least `m + 1`. -/
theorem xDistGE_combCode : (combCode R m).XDistGE (m + 1) := by
  intro v hv hwt
  refine (isLogicalBasis_combCode (R := R) (m := m)).mem_C_X_of_forall hv fun k => ?_
  let p : Fin (R + 1) := Fin.succ k
  have hp_eq : Fin.castSucc k + 1 = p :=
    Fin.ext (by rw [val_add_one_of_lt k.isLt]; simp [p])
  let vp : SurfaceQubit m → F2 := fun q => v (Sum.inl (p, q))
  have hvp_dual : vp ∈ (surfaceCode m).C_Z.dual := by
    rw [surfaceCode, CSSCode.hgp, CSSCode.ofCheck_C_Z, LinearCode.dual_ofGenerator,
      LinearCode.mem_ofCheck]
    funext y
    rw [mulVec_apply_eq_dotProduct, Pi.zero_apply]
    rw [combCode, CSSCode.ofCheck_C_Z, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck] at hv
    have hvy := congrFun hv (Sum.inl (p, y))
    rw [mulVec_apply_eq_dotProduct, Pi.zero_apply] at hvy
    have heq : (fun q => combHZ R m (Sum.inl (p, y)) q) ⬝ᵥ v =
        (fun q => hgpHZ (openRepCheck m) (openRepCheck m) y q) ⬝ᵥ vp := by
      have hv_eq : v = Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) := by
        funext q; rcases q with q | q <;> rfl
      conv_lhs => rw [hv_eq]
      change Sum.elim (stackGZ R m (p, y)) 0 ⬝ᵥ Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) = _
      rw [sumElim_dotProduct_sumElim, zero_dotProduct, add_zero]
      simp only [dotProduct, stackGZ, onPatch, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single p]
      · simp [vp]
      · intro b _ hb; exact Finset.sum_eq_zero fun q _ => by simp [hb]
      · simp
    rw [← heq]
    exact hvy
  have hvp_wt : hammingNorm vp < m + 1 := by
    refine lt_of_le_of_lt ?_ hwt
    have hinj : Function.Injective (fun q : SurfaceQubit m => (Sum.inl (p, q) : StripQubit R m)) :=
      fun _ _ h => (Prod.mk.inj (Sum.inl.inj h)).2
    have hsub : (Finset.univ.filter fun q : SurfaceQubit m => vp q ≠ 0).image
        (fun q => (Sum.inl (p, q) : StripQubit R m)) ⊆
        Finset.univ.filter fun q : StripQubit R m => v q ≠ 0 := by
      intro x hx
      rcases Finset.mem_image.1 hx with ⟨q, hq, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, vp] at hq ⊢
      exact hq
    calc hammingNorm vp
        = ((Finset.univ.filter fun q : SurfaceQubit m => vp q ≠ 0).image
            (fun q => (Sum.inl (p, q) : StripQubit R m))).card := by
            rw [Finset.card_image_of_injective _ hinj]; rfl
      _ ≤ hammingNorm v := Finset.card_le_card hsub
  have hvp_mem : vp ∈ (surfaceCode m).C_X :=
    (CSSCode.le_xDistance_iff.mp (by rw [xDistance_surfaceCode])) vp hvp_dual hvp_wt
  have hdot : vp ⬝ᵥ surfaceZLogLeft m = 0 :=
    LinearCode.mem_dual.1 (surfaceZLogLeft_mem_dual_C_X m) vp hvp_mem
  have heq : v ⬝ᵥ combLZ k = vp ⬝ᵥ surfaceZLogLeft m := by
    rw [combLZ, zStr, hp_eq, dotProduct_comm]
    have hv_eq : v = Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) := by
      funext q; rcases q with q | q <;> rfl
    conv_lhs => rw [hv_eq]
    rw [sumElim_dotProduct_sumElim, zero_dotProduct, add_zero]
    simp only [dotProduct, onPatch, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single p]
    · simp [vp, mul_comm]
    · intro b _ hb; exact Finset.sum_eq_zero fun q _ => by simp [hb]
    · simp
  rw [heq, hdot]

/-- The single strip qubit bridging tooth `p` and tooth `p + 1`: index `(m + 1) * p + m` along
the strip. Because `stackAX` only touches `ancIdx p' i = (m + 1) * p' + i` with `i < m`, this
neck qubit lies in no `X` check of `combCode R m`. -/
def bridgeQubit (p : Fin R) : Fin (stripLen R m) :=
  ⟨(m + 1) * p + m, by
    simp only [stripLen]
    have hp : (p : ℕ) + 1 ≤ R := p.isLt
    have : (m + 1) * (p : ℕ) + (m + 1) ≤ (m + 1) * R := by
      rw [← mul_add_one]; exact Nat.mul_le_mul_left _ hp
    rw [mul_comm (m + 1) R] at this
    omega⟩

/-- The weight-`1` `Z` operator supported on the single neck qubit `bridgeQubit p`. -/
def bridgeZ (p : Fin R) : StripQubit R m → F2 :=
  Sum.elim 0 (Pi.single (bridgeQubit p) 1)

/-- The neck operator `bridgeZ p` commutes with every `X` check of `combCode R m`. -/
theorem bridgeZ_mem (p : Fin R) : bridgeZ (m := m) p ∈ (combCode R m).C_X.dual := by
  rw [combCode, CSSCode.ofCheck_C_X, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck]
  funext ⟨p', i, c⟩
  rw [mulVec_apply_eq_dotProduct, Pi.zero_apply]
  change Sum.elim (stackGX R m (p', i, c)) (stackAX R m (p', i, c)) ⬝ᵥ bridgeZ p = 0
  rw [bridgeZ, sumElim_dotProduct_sumElim, dotProduct_zero, zero_add, dotProduct_single, mul_one,
    stackAX]
  by_cases hc : c = Fin.last m
  · simp only [hc, ite_true, Pi.single_apply]
    have hne : bridgeQubit (m := m) p ≠ ancIdx p' i := by
      intro h
      have hv : (m + 1) * (p : ℕ) + m = (m + 1) * (p' : ℕ) + i := congrArg Fin.val h
      have hp : (p : ℕ) = (p' : ℕ) :=
        eq_of_mul_add_eq (M := m + 1) (by omega) (by omega) hv
      rw [hp] at hv
      exact absurd (show (i : ℕ) = m by omega) (Nat.ne_of_lt i.isLt)
    simp [hne]
  · simp [hc]

/-- The neck operator `bridgeZ p` anticommutes with the dashed boundary string `xStr p`, so it is
a nontrivial `Z`-logical operator of weight `1`. -/
theorem bridgeZ_notMem (p : Fin R) : bridgeZ (m := m) p ∉ (combCode R m).C_Z := by
  intro hmem
  have h0 := LinearCode.mem_dual.1 (xStr_mem (m := m) (Fin.castSucc p)) _ hmem
  have h1 : bridgeZ (m := m) p ⬝ᵥ xStr (Fin.castSucc p) = 1 := by
    have hp : ((Fin.castSucc p : Fin (R + 1)) : ℕ) < R := p.isLt
    rw [bridgeZ, xStr, sumElim_dotProduct_sumElim, zero_dotProduct, zero_add, single_dotProduct,
      one_mul, xPath, ite_eq_left hp, stackXA, val_add_one_of_lt hp, Fin.val_castSucc,
      bridgeQubit]
    have : (m + 1) * (p : ℕ) ≤ (m + 1) * (p : ℕ) + m ∧
        (m + 1) * (p : ℕ) + m < (m + 1) * ((p : ℕ) + 1) := by
      rw [mul_add, mul_one]; omega
    simp [this]
  rw [h1] at h0
  exact one_ne_zero h0

/-- The Hamming weight of `bridgeZ p` is `1`. -/
theorem hammingNorm_bridgeZ (p : Fin R) : hammingNorm (bridgeZ (m := m) p) = 1 := by
  have hfilt : (Finset.univ.filter fun q : StripQubit R m => bridgeZ (m := m) p q ≠ 0) =
      {Sum.inr (bridgeQubit p)} := by
    ext q
    rcases q with q | a
    · simp [bridgeZ]
    · simp [bridgeZ, Pi.single_apply, eq_comm]
  change (Finset.univ.filter fun q : StripQubit R m => bridgeZ (m := m) p q ≠ 0).card = 1
  rw [hfilt, Finset.card_singleton]

/-- **The `Z`-distance of the `2R + 2`-corner comb patch is `1` for `0 < R`**: the connecting
strip between adjacent teeth is one qubit wide, so `Z` on any neck qubit `bridgeQubit p` is a
weight-`1` logical operator. -/
theorem zDistance_combCode_eq_one (hR : 0 < R) : (combCode R m).zDistance = 1 := by
  have hge : (combCode R m).ZDistGE 1 := by
    intro z _ hwt
    have hz : z = 0 := hammingNorm_eq_zero.mp (Nat.lt_one_iff.mp hwt)
    rw [hz]
    exact (combCode R m).C_Z.zero_mem
  exact hge.zDistance_eq (bridgeZ_mem ⟨0, hR⟩) (bridgeZ_notMem ⟨0, hR⟩)
    (hammingNorm_bridgeZ ⟨0, hR⟩)

/-- **The stabilizer distance of the `2R + 2`-corner comb patch is `1` for `0 < R`**
(limited by the one-qubit-wide neck between teeth, while its `X`-distance is at least `m + 1`). -/
theorem distance_combCode_eq_one (hR : 0 < R) : (combCode R m).toStabCode.distance = 1 := by
  rw [CSSCode.distance_toStabCode, zDistance_combCode_eq_one hR]
  have hx : (1 : ℕ∞) ≤ (combCode R m).xDistance :=
    le_trans (Nat.cast_le.2 (Nat.succ_pos m)) (CSSCode.le_xDistance_iff.2 xDistGE_combCode)
  exact min_eq_right hx

end MultiCornerPatch
