/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Book.Basic
import FTQCLean.FT.AharonovBenOr.Network.Channel.Induction
import FTQCLean.FT.AharonovBenOr.Network.Response.JointOutput

/-!
# Nested mathematical comparisons for a general computation code
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

def repeatedEncode (c : Code Q S) : (r : ℕ) → (A : Ports) → Device Q A (region S r A)
  | 0, A => KrausFamily.single (1 : Act Q A A)
  | r + 1, A =>
    (repeatedEncode c r (grid A S)).comp (KrausFamily.single (c.columns A))

def repeatedRead (c : Code Q S) (v : Script H S S) :
    (r : ℕ) → (A : Ports) → Device Q (region S r A) A
  | 0, A => KrausFamily.single (1 : Act Q A A)
  | r + 1, A => (compareBlocks c v A).comp (repeatedRead c v r (grid A S))

variable {P : Book G S m} {c : Code Q S} {v : Script H S S}

theorem repeatedEncode_tp (c : Code Q S) (r : ℕ) (A : Ports) :
    (repeatedEncode c r A).IsTP := by
  induction r generalizing A with
  | zero => exact Coding.identity_tp _ _
  | succ r ih => exact (ih _).comp (c.columns_tp _)

theorem RecoveryRange.repeatedRead_tp [Nonempty Q] (hr : RecoveryRange c v)
    (r : ℕ) (A : Ports) : (repeatedRead c v r A).IsTP := by
  induction r generalizing A with
  | zero => exact Coding.identity_tp _ _
  | succ r ih => exact (hr.compare_tp _).comp (ih _)

theorem repeated_closed (c : Code Q S) (r : ℕ) : (repeatedEncode c r start).map 1 = 1 := by
  have he := region_empty S start r ⟨fun x => Empty.elim x⟩
  let _ : Unique (Wire (region S r start) Q) :=
    ⟨⟨fun i => (he.false i).elim⟩, fun _ => funext fun i => (he.false i).elim⟩
  have ht := KrausFamily.trace_map (repeatedEncode_tp c r start) 1
  rw [closed_identity, Matrix.trace, Fintype.sum_unique] at ht
  ext i j
  rw [Subsingleton.elim i default, Subsingleton.elim j default, Matrix.one_apply_eq]
  exact ht

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
