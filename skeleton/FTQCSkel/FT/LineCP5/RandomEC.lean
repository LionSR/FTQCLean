/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.LineCP5.RandomGadget

/-!
# Bare logical operators through the EC gadget of the `[[25, 1, 5]]` code

Gottesman, Section 15.8.3 (Lemma 15.7) for the distance-5 Bacon–Shor code of Section 15.2.2.
The EC gadget measures the forty gauge operators nine times (`BS5Tower.ecOpsL`). A bare logical
operator, `X` on a column or `Z` on a row, commutes with every gauge operator: it passes through
every check with a trivial frame on the ancilla before and after the check, and flips no record.
Hence it avoids every location of a check whose data qubit lies off the column and the row.

In a round without avoided locations the row and the column can be changed: the product of `Z`
on two rows is a product of `Z ⊗ Z` gauge operators, each injected at the preparation of the
ancilla of its check (a preparation of `|0⟩` leaves the `Z` bit free), and dually for the
columns in the `X ⊗ X` half of the round. This is what lets the lift of Lemma 15.7 use, in each
gadget, a column and a row that the faults of its extended rectangle miss.

## Main definitions

* `BS5Line.ecPart P k ops`: the locations `ops` of the EC gadget of the link `k` on the compact
  blocks of `BS5Line.ftC`.

## Main statements

* `BS5Line.half_spath_keep`: a bare logical operator passes through a half round avoiding
  locations whose data qubits lie off its column and row.
* `BS5Line.half_spath_row`, `BS5Line.half_spath_col`: in a half round without avoided
  locations the row (the column) is changed.
* `BS5Line.ec_spath` (**the EC gadget on encoded frames**) and `BS5Line.ec_spath_zero`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3 (Lemma 15.7), Section 15.2.2 (p. 284), Section 18.3 (Bacon–Shor codes).
-/

open Finset QCoh BS5Tower CSSLine
open CSSTower (Op Lnk)

namespace BS5Line

variable {Q L : Type} [DecidableEq Q] [DecidableEq L]
variable (P : List (L × Op Q)) (β : L → Bool)

/-- **A part of the EC gadget of the link `k`** on the compact blocks: the locations `ops` of
the local program of the EC gadget, placed on the block of the qubit of `k` and its ancilla
site. -/
def ecPart (k : Lnk P) (ops : List (ELab × Op EQ)) : List (Site P × Op (Q × Fin 26)) :=
  (ops.map fun x => (es P k x.1, x.2.map (ιE P k.val.2 k) (ιE_injective P k.val.2 k))).map (gC P)

theorem ecProg_map_gC (k : Lnk P) : (ecProg P k).map (gC P) = ecPart P k ecOpsL := rfl

theorem ecPart_append (k : Lnk P) (o₁ o₂ : List (ELab × Op EQ)) :
    ecPart P k (o₁ ++ o₂) = ecPart P k o₁ ++ ecPart P k o₂ := by
  simp [ecPart]

variable [DecidableEq (Site P)]

-- SKEL unit=g15.lr_ec size=S route=spath_of_zero; every location acts on the block or its ancilla
/-- **An EC gadget on a trivial block**: a frame vanishing on the block of the link passes
through its EC gadget unchanged, without record flips, whatever locations are avoided. -/
theorem ec_spath_zero (k : Lnk P) (S : Finset (Site P)) (W : Fr (Q × Fin 26))
    (hW : ∀ i, W.1 (k.val.2, i) = 0 ∧ W.2 (k.val.2, i) = 0) :
    SPath (ftBasis P β false) (fun _ => false) (fun _ => false) S ((ecProg P k).map (gC P))
      W W (fun _ => false) := by
  sorry

-- SKEL unit=g15.lr_ec size=M route=check by check: the ancilla is trivial after each check
/-- **A bare logical operator passes through a half round.** The block of the link carries a
bare logical operator on the column and the row `cr`, and every avoided `CNOT` of a check of the
half round `(ρ, d)` acts on a data qubit off `cr`. Then the frame passes through the half round
unchanged, without record flips. -/
theorem half_spath_keep (k : Lnk P) (S : Finset (Site P)) (ρ : Fin 9) (d : Bool)
    (cr : Fin 5 × Fin 5)
    (hS : ∀ ch : Chk, ch.1 = ρ → ch.2.1 = d →
      (es P k (ch, 1) ∈ S → Off (p1 ch) cr) ∧ (es P k (ch, 2) ∈ S → Off (p2 ch) cr))
    (W : Fr (Q × Fin 26)) (u : F2 × F2) (hW : EncAt W k.val.2 cr.1 cr.2 u) :
    SPath (ftBasis P β false) (fun _ => false) (fun _ => false) S (ecPart P k (halfOps ρ d))
      W W (fun _ => false) := by
  sorry

-- SKEL unit=g15.lr_ec size=M route=inject Z ⊗ Z at the preparations between the two rows
/-- **The row is changed in a `Z ⊗ Z` half round without avoided locations**: the frame of a
bare logical operator on the column `c` and the row `r` passes, without record flips, to the
frame of the same operator on the column `c` and the row `r'`. -/
theorem half_spath_row (k : Lnk P) (S : Finset (Site P)) (ρ : Fin 9)
    (hS : ∀ e : ELab, e.1.1 = ρ → e.1.2.1 = false → es P k e ∉ S) (c r r' : Fin 5)
    (W : Fr (Q × Fin 26)) (u : F2 × F2) (hW : EncAt W k.val.2 c r u) :
    ∃ W' : Fr (Q × Fin 26),
      SPath (ftBasis P β false) (fun _ => false) (fun _ => false) S
        (ecPart P k (halfOps ρ false)) W W' (fun _ => false) ∧ EncAt W' k.val.2 c r' u ∧
        ∀ s : Q × Fin 26, s.1 ≠ k.val.2 → W'.1 s = W.1 s ∧ W'.2 s = W.2 s := by
  sorry

-- SKEL unit=g15.lr_ec size=M route=inject X ⊗ X at the preparations between the two columns
/-- **The column is changed in an `X ⊗ X` half round without avoided locations**: the frame of
a bare logical operator on the column `c` and the row `r` passes, without record flips, to the
frame of the same operator on the column `c'` and the row `r`. -/
theorem half_spath_col (k : Lnk P) (S : Finset (Site P)) (ρ : Fin 9)
    (hS : ∀ e : ELab, e.1.1 = ρ → e.1.2.1 = true → es P k e ∉ S) (c c' r : Fin 5)
    (W : Fr (Q × Fin 26)) (u : F2 × F2) (hW : EncAt W k.val.2 c r u) :
    ∃ W' : Fr (Q × Fin 26),
      SPath (ftBasis P β false) (fun _ => false) (fun _ => false) S
        (ecPart P k (halfOps ρ true)) W W' (fun _ => false) ∧ EncAt W' k.val.2 c' r u ∧
        ∀ s : Q × Fin 26, s.1 ≠ k.val.2 → W'.1 s = W.1 s ∧ W'.2 s = W.2 s := by
  sorry

-- SKEL unit=g15.lr_ec size=M route=ecUpTo by rounds: keep, the round ρ by row and col, keep
/-- **The EC gadget on encoded frames** (Lemma 15.7 for the bare logical operators). Let the
round `ρ` of the EC gadget of the link `k` contain no avoided location, let the avoided `CNOT`s
of the earlier rounds act on data qubits off the column and row `cr`, and those of the later
rounds on data qubits off `cr'`. Then the frame of a bare logical operator on `cr` passes
through the EC gadget, without record flips, to the frame of the same operator on `cr'`. -/
theorem ec_spath (k : Lnk P) (S : Finset (Site P)) (ρ : Fin 9) (cr cr' : Fin 5 × Fin 5)
    (hρ : ∀ e : ELab, e.1.1 = ρ → es P k e ∉ S)
    (hlt : ∀ ch : Chk, ch.1 < ρ →
      (es P k (ch, 1) ∈ S → Off (p1 ch) cr) ∧ (es P k (ch, 2) ∈ S → Off (p2 ch) cr))
    (hgt : ∀ ch : Chk, ρ < ch.1 →
      (es P k (ch, 1) ∈ S → Off (p1 ch) cr') ∧ (es P k (ch, 2) ∈ S → Off (p2 ch) cr'))
    (W : Fr (Q × Fin 26)) (u : F2 × F2) (hW : EncAt W k.val.2 cr.1 cr.2 u) :
    ∃ W' : Fr (Q × Fin 26),
      SPath (ftBasis P β false) (fun _ => false) (fun _ => false) S ((ecProg P k).map (gC P))
        W W' (fun _ => false) ∧ EncAt W' k.val.2 cr'.1 cr'.2 u ∧
        ∀ s : Q × Fin 26, s.1 ≠ k.val.2 → W'.1 s = W.1 s ∧ W'.2 s = W.2 s := by
  sorry

end BS5Line
