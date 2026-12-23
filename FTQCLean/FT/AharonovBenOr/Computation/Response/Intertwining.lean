/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Response.QuantumStability
import FTQCLean.FT.AharonovBenOr.Computation.Book.CompareBank

/-!
# Passing a quantum test through the encoded output
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

variable {α : A → Bool} {β : B → Bool} {U : Space Q B A}
    {V : Space (words S Q) B A} {c : Code Q S}
    {W : Space Q (grid B S) (grid A S)}
    {P : Book G S m} {R : Reader G S m}

variable {D : Act Q B B} {v : Script H S S}

theorem pull_intertwining {K : KrausFamily (Wire B X) (Wire B Q)} (ht : K.IsTP)
    {M N : Matrix (Wire B X) (Wire A Q) ℂ}
    (h : ∀ i, D * (K.op i * M) = K.op i * N) : K.adjoint.map D * M = N := by
  calc
    _ = K.effect * N := by
      change (∑ i, (K.op i)ᴴ * D * ((K.op i)ᴴ)ᴴ) * M = _
      rw [KrausFamily.effect, Matrix.sum_mul, Matrix.sum_mul]
      refine sum_congr rfl fun i _ => ?_
      rw [Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, Matrix.mul_assoc, h,
        Matrix.mul_assoc]
    _ = _ := by rw [KrausFamily.isTP_iff_effect_eq_one.mp ht, Matrix.one_mul]

theorem Corrects.intertwines [Nonempty Q] (hc : Corrects c q v) (hr : RecoveryRange c v)
    (hk : k ≤ q) {M : Act Q B A} {T : B → Mat (words S Q) Q}
    (ht : Allows (cut c k).write β T) (hm : M ∈ U) (hd : CommutesOn U β D) :
    (groupedRead c v B).adjoint.map D * (bank T * M) = bank T * (D * M) := by
  have hp : (groupedRead c v B).IsTP :=
    KrausFamily.isTP_pi (fun _ : B => hr.use_tp)
  apply pull_intertwining (X := words S Q) hp
  intro j
  let L : B → Mat Q (words S Q) := fun i => (useBlock c v).op (j i)
  change D * (bank L * (bank T * M)) = bank L * (bank T * (D * M))
  rw [← Matrix.mul_assoc (bank L), ← Matrix.mul_assoc (bank L), bank_mul]
  exact hd hm (fun i hi => (cut c k).pair (hc.use_reads hk _) (ht i hi))

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
