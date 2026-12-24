/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Code.RenewedGate
import FTQCLean.FT.AharonovBenOr.Computation.Concatenation.ManyFaultsLibrary

/-!
# Computation codes that tolerate one fault with spread one

A set of gadgets that tolerate one fault, two corrections as in `Renewal`, and a coherent reader
give a computation code of Definition 20 of Aharonov and Ben-Or with one fault and spread one.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

open Target

noncomputable section

variable {Q S : Ports} {c : Code Q S} {m : ℕ}

theorem rename_columns_start (c : Code Q S) :
    rename (emptyInput S).symm (Equiv.refl _) (c.columns start) = 1 := by
  ext x y
  rw [show y = x from funext fun a => Empty.elim a, Matrix.one_apply_eq]
  exact Fintype.prod_empty fun a : Empty => (c.embed.submatrix id (oneBasis Q).symm)
    (fun s => x (Empty.elim a)) (x a)

theorem rename_columns_one (c : Code Q S) :
    rename (Panel.oneRow S).symm (Equiv.refl _) (c.columns one) = c.embed := by
  ext x y
  exact Fintype.prod_unique fun _ : Unit => c.embed x y

theorem space_single {A B : Ports} (T : Act Q B A) :
    Submodule.span ℂ (Set.range (KrausFamily.single T).op) = Submodule.span ℂ {T} :=
  congrArg _ (Set.range_const (ι := Unit) (c := T))

theorem isometry_of_tp {A B : Ports} {T : Act Q B A} (h : (KrausFamily.single T).IsTP) :
    Tᴴ * T = 1 := by
  rwa [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect_single] at h

section Library

variable [Nonempty Q] {W : SetUp Q} {P : Book (alphabet W).clocked S m}
  (hP : P.LocalRule (cut c 1) 1) {w p : ℕ} (hs : P.Schedule w p)
  {v r d : Script (alphabet W).clocked S S} (h : Renewal c v r)

instance freshOutput : Nonempty ((alphabet W).clocked.output (some .fresh)) := ⟨()⟩

instance letterOutput [Nonempty W.arity] (g : W.letters) :
    Nonempty ((alphabet W).clocked.output (some (.apply g))) :=
  inferInstanceAs (Nonempty W.arity)

/-- The preparation of a block: the gadget of a fresh letter and the corrections. -/
def renewedStart (P : Book (alphabet W).clocked S m) (v r : Script (alphabet W).clocked S S) :
    Script (alphabet W).clocked start S :=
  (renewed P v r (some .fresh)).wires (emptyInput S).symm (Panel.oneRow S).symm

omit [Nonempty Q] in
include hP h in
theorem renewedStart_oneSite : OneSite (renewedStart P v r) (1 : Act Q start start)
    (c.embed * loadWord (A := one) fun _ => W.blank) := by
  let fresh : (alphabet W).clocked.Symbol := some .fresh
  have h₁ := (renewed_oneSite (g := fresh) hP h (space_single _)
    (isometry_of_tp (loadWord_tp (A := one) fun _ => W.blank))).wires
      (emptyInput S).symm (Panel.oneRow S).symm
  have h₂ := rename_mul (Panel.oneRow S).symm (Equiv.refl one) (Equiv.refl start)
    (c.columns one) (loadWord (A := one) fun _ => W.blank)
  rw [rename_columns_one] at h₂
  have h₃ : OneSite _ (rename (emptyInput S).symm (Equiv.refl _) (c.columns start))
    (rename (Panel.oneRow S).symm (Equiv.refl _)
      (c.columns one * loadWord (A := one) fun _ => W.blank)) := h₁
  rw [rename_columns_start, ← h₂] at h₃
  exact h₃

omit [Nonempty Q] in
include hP h in
theorem renewedGate_oneSite [Nonempty W.arity] (g : W.letters) :
    OneSite (renewed P v r (some (.apply g))) (c.columns W.arity)
      (c.columns W.arity * g.val.val) := by
  let a : (alphabet W).clocked.Symbol := some (.apply g)
  exact renewed_oneSite (g := a) hP h (space_single g.val.val)
    (isometry_of_tp (T := g.val.val) (Instruction.tp (T := W) (.apply g)))

variable (hW : W.Valid) (hv : v.Timed) (hr : r.Timed) (hc : RecoveryRange c v) (ht : d.Timed)
  (hd : OneSite d c.embed (Code.repeat Q S))

/-- The gates `P`, the corrections `v` and `r`, and the reader `d` as a computation code. -/
def unitCode : Definition20 (alphabet W) W S 1 1 :=
  let _ : Nonempty W.arity := hW.fan_in.to_nonempty
  { code := c
    positive := one_pos
    universal := hW
    uses := target_letters W
    recovery := v.thenDo r
    repairTime := ⟨hv, hr⟩
    corrects := h.corrects
    range := h.range hc
    prepare := renewedStart P v r
    zero := (renewedStart_oneSite hP h).performs
    prepareSpread := ((renewedStart_oneSite hP h).stepwise
      (renewed_timed hs hv hr (some .fresh)) _ _).spread
    decode := d
    copies := hd.performs
    readSpread := (hd.stepwise ht _ _).spread
    procedure := fun g => renewed P v r (some (.apply g))
    timed := fun _ => renewed_timed hs hv hr _
    realizes := fun g => (renewedGate_oneSite hP h g).performs
    repairSpread := fun _ => (h.oneSite.stepwise ⟨hv, hr⟩ _ _).spread
    gateSpread := fun _ g =>
      ((renewedGate_oneSite hP h g).stepwise (renewed_timed hs hv hr _) _ _).spread
    rectangleSpread := fun h => absurd h (lt_irrefl 1) }

/-- The computation code for one fault satisfies the spread clauses as printed. -/
theorem unitCode_stepwise : (unitCode hP hs h hW hv hr hc ht hd).Stepwise :=
  let _ : Nonempty W.arity := hW.fan_in.to_nonempty
  { prepare := (renewedStart_oneSite hP h).stepwise (renewed_timed hs hv hr (some .fresh)) _ _
    read := hd.stepwise ht _ _
    repair := fun _ => h.oneSite.stepwise ⟨hv, hr⟩ _ _
    gate := fun _ g => (renewedGate_oneSite hP h g).stepwise (renewed_timed hs hv hr _) _ _
    rectangle := fun h => absurd h (lt_irrefl 1) }

end Library

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
