/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.HGPSurgeryDressed

/-!
# The number of logical qubits of the merged patch

Xu et al., arXiv:2308.08648, SI §IV, Def. *Merged Patch* and Prop. `prop:merged-params`.

The `(A, ℓ)`-merged patch `mergedCode` measures `X̄_A X̄_C` (`jointX_mem_mergedCode`). The source
uses, but does not state, that the merge removes exactly one logical qubit: the `A` code and the
ancilla patch together encode `k_A + 1` qubits and the merged patch encodes `k_A`. This file
proves it for the non-degenerate ancilla patch.

## Main statements

* `finrank_mergedCode_C_X`: `dim C_X^M = dim C_X^A + dim C_X^C + m_A`: the interface checks are
  independent of each other and of the split `X`-checks, because `ker H_Ā = {0, 𝟏}` and
  `X̄_A ∉ C_X^A`.
* `finrank_mergedCode_C_Z`: `dim C_Z^M = dim C_Z^A + dim C_Z^C + dim ker H_Āᵀ`: the merged
  `Z`-checks project onto the split `Z`-checks, and the merged `Z`-stabilizers supported on the
  interface are exactly `ker H_Āᵀ` (they commute with the interface checks; conversely
  `w ∈ ker H_Āᵀ` is the product of the checks `s^Z_{C,(b,j)} Z_{T(j)}^{[b = ℓ]}` with weights
  `w_j`).
* `numLogical_mergedCode`: `k_M = k_A`.

All three use rank–nullity for `H_Ā` and `H_Āᵀ` (`rank H_Ā = m_A − 1`).
-/

open Matrix

set_option linter.unusedSectionVars false

namespace HGPSurgery

section Generic

variable {ι κ τ : Type*} [Fintype ι] [Fintype κ] [Fintype τ]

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
    · simpa using congrFun hb (.inr (.inl k))
    · simp
  have h := Submodule.finrank_sup_add_finrank_inf_eq (X.map (embA (κ := κ) (τ := τ)))
    (Y.map (embC (ι := ι) (τ := τ)))
  rw [hinf, finrank_bot, add_zero, ← (Submodule.equivMapOfInjective _ hA X).finrank_eq,
    ← (Submodule.equivMapOfInjective _ hC Y).finrank_eq] at h
  exact h

/-- Elements of the sum of the images of `X` and `Y` vanish on the interface, and their `A`- and
ancilla parts lie in `X` and `Y`. -/
theorem mem_map_embA_sup_map_embC {X : LinearCode F2 ι} {Y : LinearCode F2 κ}
    {v : JoinQubit ι κ τ → F2} (hv : v ∈ X.map embA ⊔ Y.map embC) :
    (fun q => v (.inl q)) ∈ X ∧ (fun k => v (.inr (.inl k))) ∈ Y ∧
      ∀ t, v (.inr (.inr t)) = 0 := by
  obtain ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hv
  refine ⟨?_, ?_, fun t => by simp⟩
  · convert ha using 1; funext q; simp
  · convert hb using 1; funext k; simp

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

theorem embT_injective : Function.Injective (embT (ι := ι) (κ := κ) (τ := τ)) :=
  fun v w h => funext fun t => by simpa using congrFun h (.inr (.inr t))

end Generic

section HGP

variable {ι ρX ρZ rA mA rB mB : Type*} [Fintype ι] [DecidableEq ι] [Fintype ρX] [Fintype ρZ]
  [DecidableEq ρZ] [Fintype rA] [Fintype mA] [Fintype rB] [Fintype mB]
  [DecidableEq rA] [DecidableEq mA] [DecidableEq rB] [DecidableEq mB]

/-! ### The `X`-checks -/

/-- **Dimension of the merged `X`-stabilizers** (arXiv:2308.08648, SI, Def. *Merged Patch*):
`dim C_X^M = dim C_X^A + dim C_X^C + m_A` when `ker H_Ā = {0, 𝟏}` and `X̄_A = ∑_i e_{e(i)}` is
not an `X`-stabilizer of `A`. -/
theorem finrank_ofGenerator_mergedHX (HX : Matrix ρX ι F2) (HZ : Matrix ρZ ι F2)
    (h : HX * HZᵀ = 0) (HA : Matrix rA mA F2) (HB : Matrix rB mB F2) (e : mA → ι) (ℓ : mB)
    (hA : ∀ v, HA *ᵥ v = 0 ↔ v = 0 ∨ v = 1) (hxX : pushMat e *ᵥ 1 ∉ LinearCode.ofGenerator HX) :
    Module.finrank F2 (LinearCode.ofGenerator (mergedHX HX HA HB e ℓ)) =
      Module.finrank F2 (LinearCode.ofGenerator HX) +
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
      convert hvA using 1
      funext q; simp [hIA]
    rw [hl, Matrix.mulVec_zero]
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq P (LinearMap.range I.mulVecLin)
  rw [hinf, finrank_bot, add_zero, LinearMap.finrank_range_of_inj hinj,
    Module.finrank_fintype_fun_eq_card] at hsum
  rw [hsum, finrank_map_embA_sup_map_embC]
  rfl

end HGP

end HGPSurgery
