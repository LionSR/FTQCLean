/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Gadget.CodeSurgery.HGPSurgeryDressed

/-!
# The number of logical qubits of the merged patch

Xu et al., arXiv:2308.08648, SI §IV, Def. *Merged Patch* and Prop. `prop:merged-params`.

The `(A, ℓ)`-merged patch `mergedCode` measures `X̄_A X̄_C` (`jointX_mem_mergedCode`). The source
uses, but does not state, that the merge removes exactly one logical qubit: the `A` code and the
ancilla patch together encode `k_A + 1` qubits and the merged patch encodes `k_A`. This file
proves it for the non-degenerate ancilla patch.

## Main statements

* `finrank_ofGenerator_mergedHX`: `dim C_X^M = dim C_X^A + dim C_X^C + m_A`: the interface
  checks are independent of each other and of the split `X`-checks, because `ker H_Ā = {0, 𝟏}` and
  `X̄_A ∉ C_X^A`.
* `finrank_ofGenerator_mergedHZ`: `dim C_Z^M = dim C_Z^A + dim C_Z^C + dim ker H_Āᵀ`: the merged
  `Z`-checks project onto the split `Z`-checks, and the merged `Z`-stabilizers supported on the
  interface are exactly `ker H_Āᵀ` (they commute with the interface checks; conversely
  `w ∈ ker H_Āᵀ` is the product of the checks `s^Z_{C,(b,j)} Z_{T(j)}^{[b = ℓ]}` with weights
  `w_j`).
* `numLogical_mergedCode`: `k_M = k_A`.

All three use rank–nullity for `H_Ā` and `H_Āᵀ` (`rank H_Ā = m_A − 1`).
-/

open Matrix

namespace HGPSurgery

section Generic

variable {ι κ τ : Type*} [Finite ι] [Finite κ] [Finite τ]

omit [Finite τ] in
/-- The embeddings of the `A` and ancilla qubits have independent images, and the sum of the
images of two codes has dimension the sum of their dimensions. -/
theorem finrank_map_embA_sup_map_embC (X : LinearCode F2 ι) (Y : LinearCode F2 κ) :
    Module.finrank F2 (X.map (embA (κ := κ) (τ := τ)) ⊔ Y.map (embC (ι := ι) (τ := τ)) :
      LinearCode F2 (JoinQubit ι κ τ)) = Module.finrank F2 X + Module.finrank F2 Y := by
  have hA : Function.Injective (embA (κ := κ) (τ := τ) : (ι → F2) →ₗ[F2] _) := fun v w h =>
    funext fun q => by simpa using congrFun h (.inl q)
  have hC : Function.Injective (embC (ι := ι) (τ := τ) : (κ → F2) →ₗ[F2] _) := fun v w h =>
    funext fun k => by simpa using congrFun h (.inr (.inl k))
  have hinf : X.map (embA (κ := κ) (τ := τ)) ⊓ Y.map (embC (ι := ι) (τ := τ)) = ⊥ := by
    rw [eq_bot_iff]
    rintro v ⟨⟨a, -, rfl⟩, ⟨b, -, hb⟩⟩
    rw [Submodule.mem_bot]
    funext q
    rcases q with q | k | t
    · simpa using (congrFun hb (.inl q)).symm
    · simp
    · simp
  have h := Submodule.finrank_sup_add_finrank_inf_eq (X.map (embA (κ := κ) (τ := τ)))
    (Y.map (embC (ι := ι) (τ := τ)))
  rw [hinf, finrank_bot, add_zero, ← (Submodule.equivMapOfInjective _ hA X).finrank_eq,
    ← (Submodule.equivMapOfInjective _ hC Y).finrank_eq] at h
  exact h

omit [Finite ι] [Finite κ] [Finite τ] in
/-- Elements of the sum of the images of `X` and `Y` vanish on the interface, and their `A`- and
ancilla parts lie in `X` and `Y`. -/
theorem mem_map_embA_sup_map_embC {X : LinearCode F2 ι} {Y : LinearCode F2 κ}
    {v : JoinQubit ι κ τ → F2} (hv : v ∈ X.map embA ⊔ Y.map embC) :
    (fun q => v (.inl q)) ∈ X ∧ (fun k => v (.inr (.inl k))) ∈ Y ∧
      ∀ t, v (.inr (.inr t)) = 0 := by
  obtain ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hv
  refine ⟨?_, ?_, fun t => by simp⟩
  · have e : (fun q => (embA a + embC b : JoinQubit ι κ τ → F2) (.inl q)) = a := by
      funext q; simp
    rw [e]; exact ha
  · have e : (fun k => (embA a + embC b : JoinQubit ι κ τ → F2) (.inr (.inl k))) = b := by
      funext k; simp
    rw [e]; exact hb

omit [Finite ι] [Finite κ] [Finite τ] in
/-- The image of the interface embedding meets the sum of the images of `X` and `Y` trivially. -/
theorem map_sup_inf_range_embT (X : LinearCode F2 ι) (Y : LinearCode F2 κ) :
    (X.map (embA (κ := κ) (τ := τ)) ⊔ Y.map embC) ⊓ LinearMap.range embT = ⊥ := by
  rw [eq_bot_iff]
  rintro v ⟨hv, ⟨w, rfl⟩⟩
  obtain ⟨-, -, hT⟩ := mem_map_embA_sup_map_embC hv
  rw [Submodule.mem_bot]
  funext q
  rcases q with q | k | t
  · simp
  · simp
  · simpa using hT t

omit [Finite ι] [Finite κ] [Finite τ] in
theorem embT_injective : Function.Injective (embT (ι := ι) (κ := κ) (τ := τ)) :=
  fun v w h => funext fun t => by simpa using congrFun h (.inr (.inr t))

end Generic

section HGP

variable {ι ρX ρZ rA mA rB mB : Type*} [Fintype ι] [DecidableEq ι] [Fintype ρX] [Fintype ρZ]
  [DecidableEq ρZ] [Fintype rA] [Fintype mA] [Fintype rB] [Fintype mB]
  [DecidableEq rA] [DecidableEq mA] [DecidableEq rB] [DecidableEq mB]

/-! ### The `X`-checks -/

omit [DecidableEq ρZ] in
/-- **Dimension of the merged `X`-stabilizers** (arXiv:2308.08648, SI, Def. *Merged Patch*):
`dim C_X^M = dim C_X^A + dim C_X^C + m_A` when `ker H_Ā = {0, 𝟏}` and `X̄_A = ∑_i e_{e(i)}` is
not an `X`-stabilizer of `A`. -/
theorem finrank_ofGenerator_mergedHX (HX : Matrix ρX ι F2) (HZ : Matrix ρZ ι F2)
    (h : HX * HZᵀ = 0) (HA : Matrix rA mA F2) (HB : Matrix rB mB F2) (e : mA → ι) (ℓ : mB)
    (hA : ∀ v, HA *ᵥ v = 0 ↔ v = 0 ∨ v = 1) (hxX : pushMat e *ᵥ 1 ∉ LinearCode.ofGenerator HX) :
    Module.finrank F2 (LinearCode.ofGenerator (mergedHX HX HA HB e ℓ)) =
      Module.finrank F2 (CSSCode.ofCheck HX HZ h).C_X +
        Module.finrank F2 (CSSCode.hgp HB HA).C_X + Fintype.card mA := by
  rw [← gaugeX_hgp_eq_ofGenerator_mergedHX HX HZ h HA HB e ℓ, gaugeX]
  set I := interfaceMat e (fun i => (Sum.inl (ℓ, i) : (mB × mA) ⊕ (rB × rA))) HA
  set P := (CSSCode.ofCheck HX HZ h).C_X.map (embA (κ := (mB × mA) ⊕ (rB × rA)) (τ := rA)) ⊔
    (CSSCode.hgp HB HA).C_X.map embC
  -- the interface part of `I l` is `H_Ā l`, its `A` part is `e_* l`
  have hIT : ∀ l t, (I *ᵥ l) (.inr (.inr t)) = (HA *ᵥ l) t := fun l t => by
    simp [I, Matrix.mulVec, dotProduct, interfaceMat]
  have hIA : ∀ l q, (I *ᵥ l) (.inl q) = (pushMat e *ᵥ l) q := fun l q => by
    simp [I, Matrix.mulVec, dotProduct, interfaceMat]
  -- `I l` with `l ∈ {0, 𝟏}` and `l = 𝟏` has `A` part `X̄_A`
  have hkey : ∀ l, HA *ᵥ l = 0 → (pushMat e *ᵥ l) ∈ LinearCode.ofGenerator HX → l = 0 := by
    intro l hl hX
    rcases (hA l).1 hl with h0 | h1
    · exact h0
    · exact absurd (h1 ▸ hX) hxX
  have hinj : Function.Injective I.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro l hl
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hl
    rw [Submodule.mem_bot]
    refine hkey l (funext fun t => by simpa [hIT] using congrFun hl (.inr (.inr t))) ?_
    have : pushMat e *ᵥ l = 0 := funext fun q => by simpa [hIA] using congrFun hl (.inl q)
    rw [this]; exact Submodule.zero_mem _
  have hinf : P ⊓ LinearMap.range I.mulVecLin = ⊥ := by
    rw [eq_bot_iff]
    rintro v ⟨hv, ⟨l, rfl⟩⟩
    obtain ⟨hvA, -, hvT⟩ := mem_map_embA_sup_map_embC hv
    rw [Submodule.mem_bot, Matrix.mulVecLin_apply]
    have hl : l = 0 := by
      refine hkey l (funext fun t => by simpa [Matrix.mulVecLin_apply, hIT] using hvT t) ?_
      have e : pushMat e *ᵥ l = fun q => (I.mulVecLin l) (.inl q) := by
        funext q; simp [hIA]
      rw [e]; exact hvA
    rw [hl, Matrix.mulVec_zero]
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq P (LinearMap.range I.mulVecLin)
  rw [hinf, finrank_bot, add_zero, LinearMap.finrank_range_of_inj hinj,
    Module.finrank_fintype_fun_eq_card] at hsum
  rw [hsum, finrank_map_embA_sup_map_embC]

/-! ### The `Z`-checks -/

omit [DecidableEq ι] [DecidableEq ρZ] [DecidableEq mA] [DecidableEq rB] [Fintype ι] [Fintype ρZ]
  [Fintype rA] [Fintype mA] [Fintype rB] [Fintype mB] in
/-- The rows of `mergedHZ`: the selected `A` checks times `Z_{T(j)}`. -/
theorem mergedHZ_row_inl (HZ : Matrix ρZ ι F2) (HA : Matrix rA mA F2) (HB : Matrix rB mB F2)
    (f : rA → ρZ) (ℓ : mB) (j : rA) :
    (mergedHZ HZ HA HB f ℓ).row (.inl j) =
      embA (HZ.row (f j)) + embT (κ := (mB × mA) ⊕ (rB × rA)) (Pi.single j 1) := by
  funext q
  rcases q with q | k | t
  · simp [mergedHZ, Matrix.row]
  · simp [mergedHZ, Matrix.row]
  · simp [mergedHZ, Matrix.row, Pi.single_apply]

omit [DecidableEq ι] [DecidableEq ρZ] [DecidableEq mA] [DecidableEq rB] [Fintype ι] [Fintype ρZ]
  [Fintype rA] [Fintype mA] [Fintype rB] [Fintype mB] in
/-- The rows of `mergedHZ`: the ancilla checks, times `Z_{T(j)}` on the column `ℓ`. -/
theorem mergedHZ_row_inr_inl (HZ : Matrix ρZ ι F2) (HA : Matrix rA mA F2)
    (HB : Matrix rB mB F2) (f : rA → ρZ) (ℓ : mB) (p : mB × rA) :
    (mergedHZ HZ HA HB f ℓ).row (.inr (.inl p)) =
      embC ((hgpHZ HB HA).row p) +
        embT (ι := ι) (fun t => if p.1 = ℓ ∧ p.2 = t then 1 else 0) := by
  funext q
  rcases q with q | k | t
  · simp [mergedHZ, Matrix.row]
  · simp [mergedHZ, Matrix.row]
  · simp [mergedHZ, Matrix.row]

omit [DecidableEq ι] [DecidableEq ρZ] [DecidableEq mA] [DecidableEq rB] [Fintype ι] [Fintype ρZ]
  [Fintype rA] [Fintype mA] [Fintype rB] [Fintype mB] in
/-- The rows of `mergedHZ`: the checks of `A` that do not meet `supp X̄_A`. -/
theorem mergedHZ_row_inr_inr (HZ : Matrix ρZ ι F2) (HA : Matrix rA mA F2)
    (HB : Matrix rB mB F2) (f : rA → ρZ) (ℓ : mB) (k : {k : ρZ // ∀ j, f j ≠ k}) :
    (mergedHZ HZ HA HB f ℓ).row (.inr (.inr k)) =
      embA (κ := (mB × mA) ⊕ (rB × rA)) (τ := rA) (HZ.row k.val) := by
  funext q
  rcases q with q | k | t
  · simp [mergedHZ, Matrix.row]
  · simp [mergedHZ, Matrix.row]
  · simp [mergedHZ, Matrix.row]

omit [DecidableEq ι] [DecidableEq mA] [DecidableEq rB] [Fintype ι] [Fintype mA] [Fintype rB] in
/-- An element of `ker H_Āᵀ` on the interface is a merged `Z`-stabilizer: the product of the
checks `s^Z_{C,(b,j)} Z_{T(j)}^{[b = ℓ]}` with weights `w_j` (arXiv:2308.08648, SI, Def. *Merged
Patch*, eqs. `A-merged-stabilizers-3`, `-4`), using `𝟏 ∈ ker H_B̄`. -/
theorem embT_eq_vecMul_mergedHZ (HZ : Matrix ρZ ι F2) (HA : Matrix rA mA F2)
    (HB : Matrix rB mB F2) (f : rA → ρZ) (ℓ : mB) (hB1 : HB *ᵥ 1 = 0) {w : rA → F2}
    (hw : HAᵀ *ᵥ w = 0) :
    embT (ι := ι) (κ := (mB × mA) ⊕ (rB × rA)) w =
      (Sum.elim 0 (Sum.elim (fun p : mB × rA => w p.2) 0) :
        rA ⊕ ((mB × rA) ⊕ {k : ρZ // ∀ j, f j ≠ k}) → F2) ᵥ* mergedHZ HZ HA HB f ℓ := by
  funext q
  rcases q with q | (⟨b', a⟩ | ⟨j, t'⟩) | t
  · simp [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, mergedHZ]
  · have h := congrFun hw a
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply] at h
    simp only [embT_apply, Sum.elim_inr, Sum.elim_inl, Pi.zero_apply, Matrix.vecMul, dotProduct,
      Fintype.sum_sum_type, zero_mul, Finset.sum_const_zero, zero_add, add_zero,
      Fintype.sum_prod_type]
    simp only [mergedHZ, Matrix.of_apply, hgpHZ_apply_inl, mul_ite, mul_zero]
    rw [Finset.sum_eq_single b']
    · simpa [mul_comm] using h.symm
    · intro b _ hb; simp [hb]
    · simp
  · have h := congrFun hB1 j
    simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one, Pi.zero_apply] at h
    simp only [embT_apply, Sum.elim_inr, Sum.elim_inl, Pi.zero_apply, Matrix.vecMul, dotProduct,
      Fintype.sum_sum_type, zero_mul, Finset.sum_const_zero, zero_add, add_zero,
      Fintype.sum_prod_type]
    simp only [mergedHZ, Matrix.of_apply, hgpHZ_apply_inr, mul_ite, mul_zero]
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single t']
    · simp only [↓reduceIte]
      rw [← Finset.mul_sum, h, mul_zero]
    · intro t _ ht; simp [ht]
    · simp
  · simp only [embT_apply, Sum.elim_inr, Matrix.vecMul, dotProduct, Fintype.sum_sum_type,
      Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add, add_zero, Sum.elim_inl,
      Fintype.sum_prod_type]
    simp only [mergedHZ, Matrix.of_apply, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single ℓ]
    · rw [Finset.sum_eq_single t]
      · simp
      · intro t' _ ht'; simp [ht']
      · simp
    · intro b _ hb; simp [hb]
    · simp

omit [DecidableEq ι] [DecidableEq ρZ] in
/-- **Dimension of the merged `Z`-stabilizers** (arXiv:2308.08648, SI, Def. *Merged Patch*):
`dim C_Z^M = dim C_Z^A + dim C_Z^C + dim ker H_Āᵀ`. The merged `Z`-checks project onto the split
`Z`-checks, and the merged `Z`-stabilizers supported on the interface are exactly
`ker H_Āᵀ`. -/
theorem finrank_ofGenerator_mergedHZ (HX : Matrix ρX ι F2) (HZ : Matrix ρZ ι F2)
    (h : HX * HZᵀ = 0) (HA : Matrix rA mA F2) (HB : Matrix rB mB F2) (e : mA → ι) (f : rA → ρZ)
    (ℓ : mB) (hres : ∀ j i, HZ (f j) (e i) = HA j i)
    (hout : ∀ k i, (∀ j, f j ≠ k) → HZ k (e i) = 0) (hB1 : HB *ᵥ 1 = 0) :
    Module.finrank F2 (LinearCode.ofGenerator (mergedHZ HZ HA HB f ℓ)) =
      Module.finrank F2 (CSSCode.ofCheck HX HZ h).C_Z +
        Module.finrank F2 (CSSCode.hgp HB HA).C_Z +
          Module.finrank F2 (LinearCode.ofCheck HAᵀ) := by
  classical
  set Z := LinearCode.ofGenerator (mergedHZ HZ HA HB f ℓ)
  set T := LinearMap.range (embT (ι := ι) (κ := (mB × mA) ⊕ (rB × rA)) (τ := rA))
  set Q := (LinearCode.ofGenerator HZ).map (embA (κ := (mB × mA) ⊕ (rB × rA)) (τ := rA)) ⊔
    (CSSCode.hgp HB HA).C_Z.map embC
  have hTmem : ∀ w, embT (ι := ι) (κ := (mB × mA) ⊕ (rB × rA)) w ∈ T :=
    fun w => LinearMap.mem_range_self _ w
  have hrowZ : ∀ r, (mergedHZ HZ HA HB f ℓ).row r ∈ Z := LinearCode.row_mem_ofGenerator _
  have hCZ : (CSSCode.hgp HB HA).C_Z = LinearCode.ofGenerator (hgpHZ HB HA) := rfl
  have hsup : Z ⊔ T = Q ⊔ T := by
    apply le_antisymm
    · refine sup_le (Submodule.span_le.2 ?_) le_sup_right
      rintro _ ⟨r, rfl⟩
      rcases r with j | p | k
      · rw [SetLike.mem_coe, mergedHZ_row_inl]
        exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.mem_sup_left
          (Submodule.mem_map_of_mem (LinearCode.row_mem_ofGenerator _ _))))
          (Submodule.mem_sup_right (hTmem _))
      · rw [SetLike.mem_coe, mergedHZ_row_inr_inl]
        refine Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.mem_sup_right
          (Submodule.mem_map_of_mem ?_))) (Submodule.mem_sup_right (hTmem _))
        rw [hCZ]; exact LinearCode.row_mem_ofGenerator _ _
      · rw [SetLike.mem_coe, mergedHZ_row_inr_inr]
        exact Submodule.mem_sup_left (Submodule.mem_sup_left
          (Submodule.mem_map_of_mem (LinearCode.row_mem_ofGenerator _ _)))
    · refine sup_le (sup_le ?_ ?_) le_sup_right
      · rw [LinearCode.ofGenerator, Submodule.map_span]
        refine Submodule.span_le.2 ?_
        rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
        rw [SetLike.mem_coe]
        by_cases hk : ∃ j, f j = k
        · obtain ⟨j, rfl⟩ := hk
          have := mergedHZ_row_inl HZ HA HB f ℓ j
          rw [← sub_eq_iff_eq_add] at this
          rw [← this]
          exact Submodule.sub_mem _ (Submodule.mem_sup_left (hrowZ _))
            (Submodule.mem_sup_right (hTmem _))
        · push Not at hk
          rw [← mergedHZ_row_inr_inr HZ HA HB f ℓ ⟨k, hk⟩]
          exact Submodule.mem_sup_left (hrowZ _)
      · rw [hCZ, LinearCode.ofGenerator, Submodule.map_span]
        refine Submodule.span_le.2 ?_
        rintro _ ⟨_, ⟨p, rfl⟩, rfl⟩
        rw [SetLike.mem_coe]
        have := mergedHZ_row_inr_inl (ι := ι) HZ HA HB f ℓ p
        rw [← sub_eq_iff_eq_add] at this
        rw [← this]
        exact Submodule.sub_mem _ (Submodule.mem_sup_left (hrowZ _))
          (Submodule.mem_sup_right (hTmem _))
  have hinf : Z ⊓ T = (LinearCode.ofCheck HAᵀ).map
      (embT (ι := ι) (κ := (mB × mA) ⊕ (rB × rA))) := by
    apply le_antisymm
    · rintro v ⟨hvZ, ⟨w, rfl⟩⟩
      refine Submodule.mem_map_of_mem (LinearCode.mem_ofCheck.2 ?_)
      have horth := (mergedCode HX HZ h HA HB e f ℓ hres hout).C_Z_le_C_X_dual hvZ
      funext i
      have hi := LinearCode.mem_dual.1 horth _
        (LinearCode.row_mem_ofGenerator (mergedHX HX HA HB e ℓ) (.inr (.inr i)))
      simpa [dotProduct, Fintype.sum_sum_type, mergedHX, Matrix.row, Matrix.mulVec,
        mul_comm] using hi
    · rintro _ ⟨w, hw, rfl⟩
      refine ⟨?_, hTmem w⟩
      rw [embT_eq_vecMul_mergedHZ HZ HA HB f ℓ hB1 (LinearCode.mem_ofCheck.1 hw)]
      exact LinearCode.vecMul_mem_ofGenerator _ _
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq Z T
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq Q T
  rw [map_sup_inf_range_embT, finrank_bot, add_zero, finrank_map_embA_sup_map_embC] at h2
  rw [hinf, ← (Submodule.equivMapOfInjective _ embT_injective _).finrank_eq, hsup] at h1
  rw [h2] at h1
  have h3 : Module.finrank F2 Z + Module.finrank F2 T =
      Module.finrank F2 (CSSCode.ofCheck HX HZ h).C_Z + Module.finrank F2 (CSSCode.hgp HB HA).C_Z +
        Module.finrank F2 T + Module.finrank F2 (LinearCode.ofCheck HAᵀ) := h1.symm
  omega

/-! ### The logical count -/

/-- **The merged patch encodes `k_A` logical qubits** (arXiv:2308.08648, SI, Def. *Merged Patch*
and Prop. `prop:merged-params`; the count is used, not stated, by the source). For the
non-degenerate ancilla patch (`ker H_Ā = ker H_B̄ = {0, 𝟏}`, `ker H_B̄ᵀ = 0`) joined to
`A = ofCheck HX HZ` along a logical `X̄_A = ∑_i e_{e(i)}` that is not an `X`-stabilizer, the
merged code has `k_M = k_A`: the two codes encode `k_A + 1` qubits and the merge measures
`X̄_A X̄_C`. -/
theorem numLogical_mergedCode (HX : Matrix ρX ι F2) (HZ : Matrix ρZ ι F2) (h : HX * HZᵀ = 0)
    (HA : Matrix rA mA F2) (HB : Matrix rB mB F2) (e : mA → ι) (f : rA → ρZ) (ℓ : mB)
    (hres : ∀ j i, HZ (f j) (e i) = HA j i) (hout : ∀ k i, (∀ j, f j ≠ k) → HZ k (e i) = 0)
    [Nonempty mA] (hA : ∀ v, HA *ᵥ v = 0 ↔ v = 0 ∨ v = 1)
    (hB : ∀ v, HB *ᵥ v = 0 ↔ v = 0 ∨ v = 1) (hBt : LinearCode.ofCheck HBᵀ = ⊥)
    {x : ι → F2} (hx : ∀ q, x q = ∑ i, if q = e i then 1 else 0)
    (hxX : x ∉ (CSSCode.ofCheck HX HZ h).C_X) :
    (mergedCode HX HZ h HA HB e f ℓ hres hout).toStabCode.numLogical =
      (CSSCode.ofCheck HX HZ h).toStabCode.numLogical := by
  have : Nonempty mB := ⟨ℓ⟩
  have hpx : pushMat e *ᵥ 1 = x := by
    funext q; rw [hx q]; simp [Matrix.mulVec, dotProduct, pushMat]
  have hkC := numLogical_ancillaPatch HA HB (finrank_ofCheck_eq_one HA hA)
    (finrank_ofCheck_eq_one HB hB) hBt
  have hM := (mergedCode HX HZ h HA HB e f ℓ hres hout).numLogical_toStabCode_add
  have hAk := (CSSCode.ofCheck HX HZ h).numLogical_toStabCode_add
  have hCk := (CSSCode.hgp HB HA).numLogical_toStabCode_add
  have hX := finrank_ofGenerator_mergedHX HX HZ h HA HB e ℓ hA (hpx ▸ hxX)
  have hZ := finrank_ofGenerator_mergedHZ HX HZ h HA HB e f ℓ hres hout ((hB 1).2 (Or.inr rfl))
  have hr1 := LinearCode.finrank_ofCheck_add_rank HA
  have hr2 := LinearCode.finrank_ofCheck_add_rank HAᵀ
  rw [Matrix.rank_transpose, finrank_ofCheck_eq_one HA hA] at *
  have hMX : (mergedCode HX HZ h HA HB e f ℓ hres hout).C_X =
      LinearCode.ofGenerator (mergedHX HX HA HB e ℓ) := rfl
  have hMZ : (mergedCode HX HZ h HA HB e f ℓ hres hout).C_Z =
      LinearCode.ofGenerator (mergedHZ HZ HA HB f ℓ) := rfl
  rw [hMX, hMZ, hX, hZ] at hM
  rw [hkC] at hCk
  simp only [MergedQubit, Fintype.card_sum] at hM hCk
  omega

/-! ### The `Z`-gauge code -/

omit [DecidableEq ι] [DecidableEq ρZ] in
/-- **The `Z`-gauge code is generated by `S_S ∪ S_M ∪ {Z̄_A}`** (arXiv:2308.08648, SI,
Thm. `prop:subsystem-distance`: `𝒢 = ⟨S_S ∪ S_M ∪ Z̄_A⟩`, and `𝒢_Z = ⟨S_{S,Z},
{Z_{T(i)}}, Z̄_A⟩`). The `Z`-part of the gauge group generated by the split `Z`-checks of `A`
and of the ancilla patch, the merged `Z`-checks `mergedHZ` and `Z̄_A` is `gaugeZ`. Together with
`gaugeX_hgp_eq_ofGenerator_mergedHX` this identifies `surgeryCode` with the source's subsystem
code. -/
theorem gaugeZ_hgp_eq (HX : Matrix ρX ι F2) (HZ : Matrix ρZ ι F2) (h : HX * HZᵀ = 0)
    (HA : Matrix rA mA F2) (HB : Matrix rB mB F2) (f : rA → ρZ) (ℓ : mB) (zA : ι → F2) :
    gaugeZ (τ := rA) (CSSCode.ofCheck HX HZ h) (CSSCode.hgp HB HA) zA =
      (CSSCode.ofCheck HX HZ h).C_Z.map embA ⊔ (CSSCode.hgp HB HA).C_Z.map embC ⊔
        LinearCode.ofGenerator (mergedHZ HZ HA HB f ℓ) ⊔ Submodule.span F2 {embA zA} := by
  classical
  set Z := LinearCode.ofGenerator (mergedHZ HZ HA HB f ℓ)
  set T := LinearMap.range (embT (ι := ι) (κ := (mB × mA) ⊕ (rB × rA)) (τ := rA))
  set Q := (CSSCode.ofCheck HX HZ h).C_Z.map
    (embA (κ := (mB × mA) ⊕ (rB × rA)) (τ := rA)) ⊔ (CSSCode.hgp HB HA).C_Z.map embC
  have hTmem : ∀ w, embT (ι := ι) (κ := (mB × mA) ⊕ (rB × rA)) w ∈ T :=
    fun w => LinearMap.mem_range_self _ w
  have hCZ : (CSSCode.hgp HB HA).C_Z = LinearCode.ofGenerator (hgpHZ HB HA) := rfl
  have hAZ : (CSSCode.ofCheck HX HZ h).C_Z = LinearCode.ofGenerator HZ := rfl
  have hZle : Z ≤ Q ⊔ T := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨r, rfl⟩
    rcases r with j | p | k
    · rw [SetLike.mem_coe, mergedHZ_row_inl]
      refine Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.mem_sup_left
        (Submodule.mem_map_of_mem ?_))) (Submodule.mem_sup_right (hTmem _))
      rw [hAZ]; exact LinearCode.row_mem_ofGenerator _ _
    · rw [SetLike.mem_coe, mergedHZ_row_inr_inl]
      refine Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.mem_sup_right
        (Submodule.mem_map_of_mem ?_))) (Submodule.mem_sup_right (hTmem _))
      rw [hCZ]; exact LinearCode.row_mem_ofGenerator _ _
    · rw [SetLike.mem_coe, mergedHZ_row_inr_inr]
      refine Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_map_of_mem ?_))
      rw [hAZ]; exact LinearCode.row_mem_ofGenerator _ _
  have hTle : T ≤ Q ⊔ Z := by
    rintro _ ⟨w, rfl⟩
    rw [pi_eq_sum_univ w, map_sum]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [map_smul]
    refine Submodule.smul_mem _ _ ?_
    have hrow := mergedHZ_row_inl (ι := ι) HZ HA HB f ℓ j
    rw [← sub_eq_iff_eq_add'] at hrow
    have hsingle : (fun i => if j = i then (1 : F2) else 0) = Pi.single j 1 := by
      funext i; by_cases hi : i = j
      · subst hi; simp
      · simp [hi, Ne.symm hi]
    rw [hsingle, ← hrow]
    refine Submodule.sub_mem _ (Submodule.mem_sup_right (LinearCode.row_mem_ofGenerator _ _))
      (Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_map_of_mem ?_)))
    rw [hAZ]; exact LinearCode.row_mem_ofGenerator _ _
  have hQT : Q ⊔ T = Q ⊔ Z :=
    le_antisymm (sup_le le_sup_left hTle) (sup_le le_sup_left (hZle.trans le_rfl))
  change Q ⊔ T ⊔ _ = Q ⊔ Z ⊔ _
  rw [hQT]

end HGP

end HGPSurgery
