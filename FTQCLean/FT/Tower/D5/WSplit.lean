/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.CSS.NumCertW

/-!
# Splitting the wide finite checks into kernel decisions of bounded size

The wide checks `CSS.WNumbering.kindOK` and `CSS.WNumbering.ecOK` are Boolean computations whose
kernel evaluation on the `[[17, 1, 5]]` fragments exceeds the memory of one decision. This file
splits them, with no change of the checks themselves, into pieces that the kernel decides one
at a time:

* `D5.all_drop_of_take`, `D5.all_drop_of_length_le`: a check `l.all f` on consecutive slices;
* `D5.runM_drop_of_take`, `D5.runM_drop_of_length_le`: a mirrored run (`Reflect.runM`) through
  consecutive slices of its instruction list, each slice ending at a tableau given as a literal;
* `D5.checkCert_eq_true`: the conjuncts of a certificate check (`Reflect.checkCert`);
* `D5.certData_ext`: a certificate (`Reflect.CertData`) from its fields;
* `D5.indOK_eq_all`: the check of an initial tableau (`CSS.Numbering.indOK`) with the parities
  of an operator without `X` part skipped (`D5.indCheckF`), which are trivially even.

Source: Gottesman, *Surviving as a Quantum Computer in a Classical World*, Sections 5.1 and 6.4
(stabilizer tableaux).
-/

namespace FTQCLean.Tower.D5

open Reflect

/-- **A check on a list, slice by slice**: the slice of length `n` at `a`, then the rest. -/
theorem all_drop_of_take {α : Type*} (l : List α) (f : α → Bool) (a n : ℕ)
    (h₁ : ((l.drop a).take n).all f = true) (h₂ : (l.drop (a + n)).all f = true) :
    (l.drop a).all f = true := by
  rw [← List.take_append_drop n (l.drop a), List.all_append, h₁, List.drop_drop, h₂]
  rfl

/-- A check on the empty end of a list. -/
theorem all_drop_of_length_le {α : Type*} (l : List α) (f : α → Bool) (a : ℕ)
    (h : l.length ≤ a) : (l.drop a).all f = true := by
  rw [List.drop_eq_nil_of_le h]
  rfl

/-- **A mirrored run, slice by slice**: the slice of length `n` at `a` ends at `S'`, and the
rest of the run starts there. -/
theorem runM_drop_of_take (pos : List ℕ) (L : List RawOp) (k a n : ℕ) (S S' T : List MP)
    (hn : a + n ≤ L.length) (h₁ : runM pos ((L.drop a).take n) (k + a) S = S')
    (h₂ : runM pos (L.drop (a + n)) (k + (a + n)) S' = T) :
    runM pos (L.drop a) (k + a) S = T := by
  have hl : ((L.drop a).take n).length = n := by
    rw [List.length_take, List.length_drop]
    omega
  rw [← List.take_append_drop n (L.drop a), runM_append, h₁, hl, List.drop_drop,
    Nat.add_assoc, h₂]

/-- The run through the empty end of an instruction list. -/
theorem runM_drop_of_length_le (pos : List ℕ) (L : List RawOp) (k a : ℕ) (S : List MP)
    (h : L.length ≤ a) : runM pos (L.drop a) (k + a) S = S := by
  rw [List.drop_eq_nil_of_le h]
  rfl

/-- **A certificate from its fields.** -/
theorem certData_ext {D D' : CertData} (h₁ : D.dg = D'.dg) (h₂ : D.tr = D'.tr)
    (h₃ : D.rd = D'.rd) (h₄ : D.ab = D'.ab) (h₅ : D.rep = D'.rep) : D = D' := by
  cases D
  cases D'
  simp only at h₁ h₂ h₃ h₄ h₅
  rw [h₁, h₂, h₃, h₄, h₅]

/-- **The check of a certificate, conjunct by conjunct** (`Reflect.checkCert`). -/
theorem checkCert_eq_true {pos anc : List ℕ} {runL Tm : List MP} {cm : ℕ} {D : CertData}
    (h₁ : (D.rd.length == (D.tr.map (prodIdx pos Tm)).length) = true)
    (h₂ : (List.range (D.dg.map (prodIdx pos Tm)).length).all (fun i =>
      (getM (D.dg.map (prodIdx pos Tm)) i).x == 0 &&
        (getM (D.dg.map (prodIdx pos Tm)) i).ph % 2 == 0 &&
        usableOK pos anc runL (getM (D.dg.map (prodIdx pos Tm)) i) (D.rep.getD i [])) = true)
    (h₃ : (List.range (D.tr.map (prodIdx pos Tm)).length).all (fun j =>
      usableOK pos anc runL (getM (D.tr.map (prodIdx pos Tm)) j)
        (D.rep.getD ((D.dg.map (prodIdx pos Tm)).length + j) [])) = true)
    (h₄ : (List.range (D.tr.map (prodIdx pos Tm)).length).all (fun j =>
      (List.range (D.tr.map (prodIdx pos Tm)).length).all fun k =>
        dotM pos (D.rd.getD j 0) (getM (D.tr.map (prodIdx pos Tm)) k).x == (j == k)) = true)
    (h₅ : (List.range (D.dg.map (prodIdx pos Tm)).length).all (fun i =>
      (List.range (D.tr.map (prodIdx pos Tm)).length).all fun j =>
        !dotM pos (getM (D.dg.map (prodIdx pos Tm)) i).z
          (getM (D.tr.map (prodIdx pos Tm)) j).x) = true)
    (h₆ : pos.all (fun n => force (xorSel (D.ab.getD n (0, 0)).1
        ((D.dg.map (prodIdx pos Tm)).map (·.z)) ^^^ xorSel (D.ab.getD n (0, 0)).2 D.rd)
        (spanAt pos n)) = true)
    (h₇ : (List.range (D.tr.map (prodIdx pos Tm)).length).all
      (fun j => !dotM pos (D.rd.getD j 0) cm) = true) :
    checkCert pos anc runL Tm cm D = true := by
  simp only [checkCert, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩, h₆⟩, h₇⟩

/-! ### Operators fixing an indicator -/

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
