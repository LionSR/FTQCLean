/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Code.GateRows

/-!
# Comparison channels for the block boundary

The decoder is quantum. There is no premise that a logical letter
can be read directly from an encoded computational basis string.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

variable {c : Code Q S} {u : Script G S S}

def useBlock (c : Code Q S) (u : Script G S S) : KrausFamily (words S Q) Q :=
  (logical c u).reindex (Equiv.refl _) (oneBasis Q).symm

def compareBlocks (c : Code Q S) (u : Script G S S) (A : Ports) :
    Device Q (grid A S) A :=
  (KrausFamily.pi (fun _ : A => useBlock c u)).reindex (collect A S Q) (Equiv.refl _)

theorem RecoveryRange.use_tp [Nonempty Q] (hr : RecoveryRange c u) : (useBlock c u).IsTP :=
  hr.logical_tp.reindex _ _

theorem RecoveryRange.compare_tp [Nonempty Q] (hr : RecoveryRange c u) (A : Ports) :
    (compareBlocks c u A).IsTP :=
  (KrausFamily.isTP_pi (fun _ : A => hr.use_tp)).reindex _ _

theorem Corrects.use_reads (hc : Corrects c q u) (hk : k ≤ q) (i : (useBlock c u).Index) :
    (cut c k).read ((useBlock c u).op i) :=
  ⟨_, hc.logical_reads hk i, rfl⟩

theorem code_writes (c : Code Q S) (k : ℕ) : (cut c k).write (outputBlock c.embed) :=
  ⟨_, sector_own c k, rfl⟩

theorem compare_matrix (c : Code Q S) (u : Script G S S)
    (M : Act Q (grid B S) (grid A S)) (i : (compareBlocks c u B).Index)
    (T : Act Q (grid A S) A) :
    (compareBlocks c u B).op i * M * T =
    bank (fun a : B => (useBlock c u).op (i a)) * blocks M * groupOutputs T := by
  rw [Matrix.mul_assoc, Matrix.mul_assoc, ← group_mul]
  let L := bank (fun a : B => (useBlock c u).op (i a))
  let p := collect B S Q
  change L.submatrix (Equiv.refl _) p * (M * T) = L * groupOutputs (M * T)
  conv_lhs => rw [← flat_group (M * T)]
  rw [flattenOutputs, Matrix.submatrix_mul_equiv]
  rfl

theorem Corrects.at_cut (hc : Corrects c q u) (hk : k ≤ q)
    {Y : Space Q B A} {M : Act Q (grid B S) (grid A S)}
    (hm : blocks M ∈ (cut c k).through (Clean A) (Clean B) Y)
    (i : (compareBlocks c u B).Index) :
    (compareBlocks c u B).op i * M * c.columns A ∈ Y := by
  rw [compare_matrix, group_columns]
  let f := Fits.good (b := cut c k) (U := Y)
    (show (cut c k).through (Clean A) (Clean B) Y ≤
      (cut c k).through (Clean A) (Clean B) Y from le_rfl)
  exact f.remove (fun a => hc.use_reads hk (i a)) (fun _ => code_writes c k) hm

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
