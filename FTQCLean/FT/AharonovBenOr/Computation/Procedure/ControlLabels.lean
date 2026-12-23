/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Procedure.LabelRecovery

/-!
# A single transversal control fixes the logical names away from the blank
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

local instance emptyLabelStart : IsEmpty start.Carrier := ⟨fun x => Empty.elim x⟩

namespace Code

variable (c : Code Q S) {a b : Q} {z z' : ℂ}

theorem extract (a : Q) : c.embedᴴ * c.column a = loadWord (A := one) (fun _ => a) := by
  rw [column, ← Matrix.mul_assoc, c.gram, Matrix.one_mul]

theorem column_ne (a : Q) : c.column a ≠ 0 := by
  intro h
  have he := c.extract a
  rw [h, Matrix.mul_zero] at he
  have hh := congrArg (fun M => M (fun _ => a) default) he
  simp [loadWord] at hh

theorem separate (hne : a ≠ b) (h : z • c.column a = z' • c.column b) : z = 0 := by
  have he := congrArg (fun M => c.embedᴴ * M) h
  rw [Matrix.mul_smul, Matrix.mul_smul, extract, extract] at he
  have hab : (fun _ : one => a) ≠ fun _ => b := fun e => hne (congrFun e ())
  have hh := congrArg (fun M => M (fun _ => a) default) he
  simpa [loadWord, hab] using hh

end Code

namespace Control

variable {D : Control G} {c : Code Q S} {o : Q}

theorem Acts.unique (hd : D.Acts c o) (e : Equiv.Perm Q) (ho : e o = o)
    (he : D.Acts (c.reindex e) o) (a : Q) : e a = a := by
  by_contra hn
  obtain ⟨z, hz⟩ := hd a
  obtain ⟨w, hw⟩ := he a
  let V := bank (fun _ : S => (D.shift a).val)
  let W := bank (fun _ : S => (D.shift a).valᴴ)
  have hl : (D.shift a).valᴴ * (D.shift a).val = 1 := (D.shift a).property.1
  have h₁ : W * V = 1 := by
    unfold W V
    simp only [bank_mul, hl, bank_one]
  change V * c.column o = z • c.column a at hz
  change V * (c.reindex e).column o = w • (c.reindex e).column a at hw
  rw [c.same_blank e ho, c.reindex_column] at hw
  have h₀ := c.separate hn (hw.symm.trans hz)
  have h₂ := congrArg (fun M => W * M) hw
  rw [h₀, zero_smul, Matrix.mul_zero, ← Matrix.mul_assoc, h₁, Matrix.one_mul] at h₂
  exact c.column_ne o h₂

end Control

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
