/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Code.Comparison

/-!
# Allow coherent combinations of damaged blocks at the gate input
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

variable {c : Code Q S} {u : Script G S S}

def correlated (c : Code Q S) (k : ℕ) (A : Ports) :
    Submodule ℂ (Matrix (Wire A (words S Q)) (Wire A Q) ℂ) :=
  Submodule.span ℂ {M | ∃ R : A → Mat (words S Q) Q,
    (∀ i, (cut c k).write (R i)) ∧ M = bank R}

theorem columns_correlated (c : Code Q S) (k : ℕ) (A : Ports) :
    groupOutputs (c.columns A) ∈ correlated c k A := by
  rw [group_columns]
  exact Submodule.subset_span ⟨_, fun _ => code_writes c k, rfl⟩

theorem supported_correlated (c : Code Q S)
    {s : Finset (grid A S)} (hs : Limited (blocksOf A S) k s)
    {M : Act Q (grid A S) (grid A S)}
    (hm : Matrix.IsSupportedOn (X := fun _ : grid A S => Q) M s) :
    groupOutputs (M * c.columns A) ∈ correlated c k A := by
  let L : Act Q (grid A S) (grid A S) →ₗ[ℂ]
      Matrix (Wire A (words S Q)) (Wire A Q) ℂ :=
    { toFun := fun N => groupOutputs (N * c.columns A)
      map_add' := by intros; rw [Matrix.add_mul]; rfl
      map_smul' := by intros; rw [Matrix.smul_mul]; rfl }
  change M ∈ (correlated c k A).comap L
  refine Matrix.IsSupportedOn.mem_of_placeOn_single_mem (fun d b => ?_) hm
  have he := (placed_unit s d b).symm.trans ((overwrite_patch s d b).symm.trans
    (overwrite_bank s d b).symm)
  change groupOutputs ((show Act Q (grid A S) (grid A S) from
    Matrix.placeOn (X := fun _ : grid A S => Q) s (Matrix.single d b 1)) *
    c.columns A) ∈ correlated c k A
  rw [he, group_error]
  exact Submodule.subset_span ⟨_, factors_write c hs d b, rfl⟩

theorem Corrects.correlated_cut (hc : Corrects c q u) (hk : k ≤ q)
    {Y : Space Q B A} {M : Act Q (grid B S) (grid A S)}
    (hm : blocks M ∈ (cut c k).through (Clean A) (Clean B) Y)
    (i : (compareBlocks c u B).Index)
    {T : Act Q (grid A S) A} (ht : groupOutputs T ∈ correlated c k A) :
    (compareBlocks c u B).op i * M * T ∈ Y := by
  rw [compare_matrix]
  let f := Fits.good (b := cut c k) (U := Y)
    (show (cut c k).through (Clean A) (Clean B) Y ≤
      (cut c k).through (Clean A) (Clean B) Y from le_rfl)
  let R := bank (fun a : B => (useBlock c u).op (i a)) * blocks M
  refine Submodule.span_induction (p := fun N _ => R * N ∈ Y) ?_ ?_ ?_ ?_ ht
  · rintro _ ⟨L, hl, rfl⟩
    exact f.remove (fun a => hc.use_reads hk (i a)) hl hm
  · simp
  · intro x y _ _ hx hy
    rw [Matrix.mul_add]
    exact Y.add_mem hx hy
  intro a x _ hx
  rw [Matrix.mul_smul]
  exact Y.smul_mem a hx

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
