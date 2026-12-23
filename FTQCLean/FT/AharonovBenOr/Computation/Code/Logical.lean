/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Code.PhysicalReset
import FTQCLean.FT.AharonovBenOr.Network.Channel.Outputs

/-!
# A comparison decoder built from clean recovery

The comparison channel need not be performed in hardware. Its read
operators come from factoring the actual clean recovery on all inputs.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

variable {c : Code Q S} {u : Script G S S}

theorem ideal_branch (v : Script G A B) (i : v.ideal.Index) :
    Branch v 0 (v.ideal.op i) := by
  have hv : v.forget = v := by
    clear i
    induction v <;> simp_all only [Net.forget, Net.index]
  have h := v.run_branch (fun _ => false) (G.intact Unit) i
  rw [hv, Net.fired_false] at h
  exact h

def logical (c : Code Q S) (u : Script G S S) : Device Q S one where
  Index := u.ideal.Index
  op i := c.embedᴴ * u.ideal.op i

variable [Nonempty Q]

theorem RecoveryRange.logical_eq (hr : RecoveryRange c u) (i : u.ideal.Index) :
    u.ideal.op i = c.embed * (logical c u).op i := by
  obtain ⟨L, hl⟩ := hr.branch (ideal_branch u i)
  change _ = c.embed * (c.embedᴴ * u.ideal.op i)
  rw [hl, ← Matrix.mul_assoc c.embedᴴ, c.gram, Matrix.one_mul]

theorem RecoveryRange.logical_tp (hr : RecoveryRange c u) : (logical c u).IsTP := by
  rw [KrausFamily.isTP_iff_effect_eq_one, ← KrausFamily.isTP_iff_effect_eq_one.mp u.ideal_tp]
  refine sum_congr rfl (fun i _ => ?_)
  rw [hr.logical_eq i, Matrix.conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc c.embedᴴ, c.gram, Matrix.one_mul]

omit [Nonempty Q] in
theorem Corrects.logical_reads (hc : Corrects c q u) (hk : k ≤ q)
    (i : (logical c u).Index) : Reads c k ((logical c u).op i) := by
  intro T ht
  obtain ⟨a, ha⟩ := hc.restored hk (ideal_branch u i) ht
  change ∃ z : ℂ, c.embedᴴ * u.ideal.op i * T = _
  rw [Matrix.mul_assoc, ha, Matrix.mul_smul, c.gram]
  exact ⟨a, rfl⟩

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
