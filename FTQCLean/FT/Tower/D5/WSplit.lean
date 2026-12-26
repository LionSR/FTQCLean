/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.CSS.NumCertW

/-!
# Splitting the wide finite checks into kernel decisions of bounded size

The wide checks `CSS.WNumbering.kindOK` and `CSS.WNumbering.ecOK` are Boolean computations whose
kernel evaluation on the `[[17, 1, 5]]` fragments is too large for one decision. This file
splits and rewrites them, with no change of the checks themselves, into pieces that the kernel
decides one at a time:

* `D5.certData_ext`: a certificate (`Reflect.CertData`) from its fields;
* `D5.indOK_eq_all`: the check of an initial tableau (`CSS.Numbering.indOK`) with the parities
  of an operator without `X` part skipped (`D5.indCheckF`), which are trivially even.

Source: Gottesman, *Surviving as a Quantum Computer in a Classical World*, Sections 5.1 and 6.4
(stabilizer tableaux).
-/

namespace FTQCLean.Tower.D5

open Reflect

/-- **A certificate from its fields.** -/
theorem certData_ext {D D' : CertData} (h₁ : D.dg = D'.dg) (h₂ : D.tr = D'.tr)
    (h₃ : D.rd = D'.rd) (h₄ : D.ab = D'.ab) (h₅ : D.rep = D'.rep) : D = D' := by
  cases D
  cases D'
  simp only at h₁ h₂ h₃ h₄ h₅
  rw [h₁, h₂, h₃, h₄, h₅]

/-! ### Operators fixing an indicator -/

/-- The parity of any operator against the operator without `X` part is even. -/
theorem dotM_zero_right (pos : List ℕ) (a : ℕ) : dotM pos a 0 = false := by
  induction pos with
  | nil => rfl
  | cons i pos ih =>
    unfold dotM at ih ⊢
    rw [List.foldr_cons, ih, Nat.zero_testBit, Bool.and_false, Bool.xor_false]

/-- `Reflect.indCheck` with the parities against an operator without `X` part skipped. -/
def indCheckF (pos H : List ℕ) (m : MP) (sel : ℕ) : Bool :=
  m.r.isEmpty && (m.x == 0 || H.all (fun h => !dotM pos h m.x)) && m.z == xorSel sel H &&
    (m.ph + (if m.x == 0 then 0 else if dotM pos m.z m.x then 2 else 0)) % 4 == 0

/-- `Reflect.indCheck` agrees with `D5.indCheckF`. -/
theorem indCheck_eq (pos H : List ℕ) (m : MP) (sel : ℕ) :
    indCheck pos H m sel = indCheckF pos H m sel := by
  by_cases hx : m.x = 0
  · have ht : (H.all fun _ => true) = true := List.all_eq_true.2 fun _ _ => rfl
    simp [indCheck, indCheckF, hx, dotM_zero_right, ht]
  · have hx' : (m.x == 0) = false := by simpa using hx
    simp only [indCheck, indCheckF, hx', Bool.false_or, Bool.false_eq_true, ↓reduceIte]

/-- **The check of an initial tableau** (`CSS.Numbering.indOK`) through `D5.indCheckF`. -/
theorem indOK_eq_all (pos H : List ℕ) (S : List MP) :
    CSS.Numbering.indOK pos H S = S.all fun m => indCheckF pos H m (indSearch H m) := by
  unfold CSS.Numbering.indOK
  simp only [indCheck_eq]

end FTQCLean.Tower.D5
