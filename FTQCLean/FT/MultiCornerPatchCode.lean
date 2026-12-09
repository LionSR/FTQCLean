/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LatticeSurgeryMultiLayout
import FTQCLean.FT.MultiCornerPatch

/-!
# test
-/

open Matrix

namespace MultiCornerPatch

open LatticeSurgery CodeDeformation

variable {R m : ℕ}

variable (R m) in
/-- The `X` checks of the comb. -/
def combHX : Matrix (Fin (R + 1) × (Fin m × Fin (m + 1))) (StripQubit R m) F2 :=
  Matrix.of fun x => Sum.elim (stackGX R m x) (stackAX R m x)

variable (R m) in
/-- The `Z` checks of the comb. -/
def combHZ : Matrix ((Fin (R + 1) × (Fin (m + 1) × Fin m)) ⊕ (Fin (R + 1) × Fin (m + 1)))
    (StripQubit R m) F2 :=
  Matrix.of fun y => Sum.elim (fun q => Sum.elim (stackGZ R m q) 0)
    (fun s => Sum.elim (stackSZ R m s) (stackSA R m s)) y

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
/-- The comb. -/
def combCode : CSSCode (StripQubit R m) :=
  CSSCode.ofCheck (combHX R m) (combHZ R m) combHX_mul_combHZ_transpose

/-- The boundary `Z` string `k`. -/
def zStr (k : Fin (R + 1)) : StripQubit R m → F2 :=
  Sum.elim (onPatch (k + 1) (surfaceZLogLeft m)) 0

/-- The strip path of dashed edge `j`. -/
def xPath (j : Fin (R + 1)) : Fin (stripLen R m) → F2 :=
  if (j : ℕ) < R then stackXA m j (j + 1) else stackXA m 0 j

/-- The boundary `X` string `j`. -/
def xStr (j : Fin (R + 1)) : StripQubit R m → F2 :=
  Sum.elim (stackXL m j (j + 1)) (xPath j)

theorem mulVec_apply_eq_dotProduct {ρ κ : Type*} [Fintype κ] (H : Matrix ρ κ F2) (v : κ → F2)
    (i : ρ) : (H *ᵥ v) i = (fun q => H i q) ⬝ᵥ v := rfl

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

theorem stackXL_comm (j j' : Fin (R + 1)) : stackXL m j j' = stackXL m j' j := by
  simp only [stackXL, add_comm]

theorem stackXL_self (j : Fin (R + 1)) : stackXL m j j = 0 := by
  simp only [stackXL, F2.vec_add_self]

theorem stackXA_self (j : Fin (R + 1)) : stackXA m j j = 0 := by
  funext a; simp only [stackXA]; split_ifs <;> first | rfl | omega

theorem val_add_one_of_lt {j : Fin (R + 1)} (h : (j : ℕ) < R) : ((j + 1 : Fin (R + 1)) : ℕ) = j + 1 := by
  rw [Fin.val_add_one_of_lt (by rw [Fin.lt_last_iff_ne_last]; intro e; rw [e] at h; simp at h)]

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

theorem add_one_ne_self (hR : 0 < R) (k : Fin (R + 1)) : k + 1 ≠ k := by
  intro e
  have := congrArg Fin.val e
  rw [Fin.val_add_one] at this
  split_ifs at this with h
  · rw [h] at this; simp at this; omega
  · omega

/-- **The boundary strings meet as the edges of the tile game.** -/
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

theorem sum_sumElim {ι α : Type*} {P : Type*} [Fintype P] (f : P → ι → F2) (g : P → α → F2) :
    ∑ p, (Sum.elim (f p) (g p) : ι ⊕ α → F2) = Sum.elim (∑ p, f p) (∑ p, g p) := by
  funext q; rcases q with q | q <;> simp [Finset.sum_apply]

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

/-- **The dashed edges multiply to the identity.** -/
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

/-- **The solid edges multiply to a stabilizer.** -/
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

theorem linearIndependent_row_of_rank {ρ κ : Type*} [Fintype ρ] [Fintype κ] {H : Matrix ρ κ F2}
    (h : H.rank = Fintype.card ρ) : LinearIndependent F2 H.row := by
  rw [linearIndependent_iff_card_eq_finrank_span, ← h, Matrix.rank_eq_finrank_span_row]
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

theorem linearIndependent_combHX_row : LinearIndependent F2 (combHX R m).row := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hd : ∑ x, c x • onPatch x.1
      ((hgpHX (openRepCheck m) (openRepCheck m)).row x.2) = 0 := by
    funext q
    have := congrFun hc (Sum.inl q)
    simpa [Finset.sum_apply, combHX, Matrix.row, stackGX] using this
  exact congrFun (eq_zero_of_sum_onPatch linearIndependent_hgpHX_row c hd)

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
      have h1 : ∀ q, stackGZ R m q ⬝ᵥ onPatch (0 : Fin (R + 1)) (surfaceXLog m) = 0 := by
        intro q
        rw [dotProduct_comm]
        exact stack_hlz 0 0 q ▸ (by
          rw [stackXL, add_dotProduct, CharTwo.add_self_eq_zero])
      sorry
  sorry

end MultiCornerPatch
