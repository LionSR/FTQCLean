/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Code.OnePass

/-!
# Clean parallel recovery preserves the logical channel on correlated inputs
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

variable {c : Code Q S} {u : Script G S S}

theorem Corrects.clean_columns [Nonempty A] (hc : Corrects c q u) (hk : k ≤ q)
    {M : Act Q (grid A S) (grid A S)} (hm : Branch (parallelRecovery u A) 0 M)
    {T : Act Q (grid A S) A} (ht : groupOutputs T ∈ correlated c k A) :
    ∃ a : ℂ, M * T = a • c.columns A := by
  obtain ⟨w, H, hw, hh, he⟩ := (parallel_runs u A).split hm
  have h₀ : ∀ i, w i = 0 := fun i =>
    Nat.eq_zero_of_le_zero ((single_le_sum (f := w) (fun _ _ => Nat.zero_le _)
      (mem_univ i)).trans hw.le)
  let X := bank (fun _ : A => outputBlock c.embed)
  let V := Submodule.span ℂ ({X} : Set (Matrix (Wire A (words S Q)) (Wire A Q) ℂ))
  have hy : groupOutputs (M * T) ∈ V := by
    rw [group_mul, he]
    refine Submodule.span_induction (p := fun N _ => bank H * N ∈ V) ?_ ?_ ?_ ?_ ht
    · rintro _ ⟨L, hl, rfl⟩
      choose R hr e using hl
      choose a ha using fun i => hc.restored hk (h₀ i ▸ hh i : Branch u 0 (H i)) (hr i)
      have hv : bank H * bank L = (∏ i, a i) • X := by
        rw [funext e, stacked_apply H R]
        simp_rw [ha]
        ext x y
        change (∏ i, a i * c.embed (x i) ((oneBasis Q).symm (y i))) =
          (∏ i, a i) * ∏ i, c.embed (x i) ((oneBasis Q).symm (y i))
        exact prod_mul_distrib
      exact Submodule.mem_span_singleton.mpr ⟨_, hv.symm⟩
    · simp
    · intro a b _ _ ha hb
      rw [Matrix.mul_add]
      exact V.add_mem ha hb
    intro a x _ hx
    rw [Matrix.mul_smul]
    exact V.smul_mem a hx
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hy
  refine ⟨a, ?_⟩
  have e := congrArg flattenOutputs ha.symm
  rw [flat_group] at e
  exact e

theorem Corrects.parallel_channel [Nonempty Q] [Nonempty A]
    (hc : Corrects c q u) (hk : k ≤ q) {D : Device Q A (grid A S)} (hd : D.IsTP)
    (hs : ∀ i, groupOutputs (D.op i) ∈ correlated c k A) :
    ((parallelRecovery u A).ideal.comp D).map = (KrausFamily.single (c.columns A)).map := by
  have hg : (KrausFamily.single (c.columns A)).IsTP := by
    rw [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect_single, c.columns_gram]
  exact line_agreement (fun _ => Classical.arbitrary Q)
    ((parallelRecovery u A).ideal_tp.comp hd) hg (c.columns A)
    (fun i => hc.clean_columns hk (ideal_branch _ i.1) (hs i.2))
    (fun _ => ⟨1, (one_smul _ _).symm⟩)

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
