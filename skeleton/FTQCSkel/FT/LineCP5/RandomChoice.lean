/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.LineCP5.RandomGadget

/-!
# A free column, row and round in every good extended rectangle

Gottesman, Section 15.8.3 (Lemma 15.7) with Definitions 14.2 and 14.3, for the distance-5
Bacon–Shor code. The Gram form of Lemma 14.5 compares two fault paths. If both leave the
extended rectangle of a location good (at most two faults each, after the truncation of
Procedure 14.1), the rectangle contains at most four faulty locations of the two paths
together. Each acts on at most one data qubit of a block, so one of the five columns and one
of the five rows of the block contain no such qubit, and one of the nine rounds of an EC
gadget between two good rectangles contains no faulty location. The lift of a spacetime
stabilizer uses the bare logical operators on these columns and rows and changes them in
these rounds.

## Main definitions

* `BS5Line.LineOK C Ψ S cl sw`: the columns and rows `cl` of the locations and the rounds `sw`
  of the links are free of the locations of `S`, outside the locations of `Ψ`.

## Main statements

* `BS5Line.exists_off_of_card_le`, `BS5Line.exists_round_of_card_le`: the two countings.
* `BS5Line.exists_lineOK`: free columns, rows and rounds exist for two fault paths whose bad
  locations lie in `Ψ`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3 (Lemma 15.7), Section 14.1 (Definitions 14.2, 14.3, Procedure 14.1),
Section 15.2.2 (p. 284).
-/

open Finset BS5Tower
open CSSTower (Op Lnk Circuit wir)

namespace BS5Line

-- SKEL unit=g15.lr_choice size=S route=the columns (rows) of T are at most four of five
/-- **Four positions leave a column and a row free**: at most four positions of the `5 × 5`
block all lie off some column and row. -/
theorem exists_off_of_card_le (T : Finset Pos) (hT : T.card ≤ 4) :
    ∃ cr : Fin 5 × Fin 5, ∀ p ∈ T, Off p cr := by
  sorry

-- SKEL unit=g15.lr_choice size=S route=the rounds of T are at most four of nine
/-- **Four locations leave a round free**: at most four locations of an EC gadget all lie
outside some round. -/
theorem exists_round_of_card_le (T : Finset ELab) (hT : T.card ≤ 4) :
    ∃ ρ : Fin 9, ∀ e ∈ T, e.1.1 ≠ ρ := by
  sorry

variable {Out : Type}

/-- **Free columns, rows and rounds.** For a set `Ψ` of locations of `C` and a set `S` of
locations of `FT(C)`: outside `Ψ`, the locations of `S` in the gadget of `l` lie off the column
and row `cl l`; in the EC gadget of a link `k` between two locations outside `Ψ`, the round
`sw k` contains no location of `S`, the `CNOT`s of `S` in the earlier rounds act on data qubits
off the column and row of the producer of `k`, and those in the later rounds on data qubits off
the column and row of its consumer. -/
structure LineOK (C : Circuit Out) [DecidableEq (Site C.prog)] (Ψ : Finset C.L)
    (S : Finset (Site C.prog)) (cl : C.L → Fin 5 × Fin 5) (sw : Lnk C.prog → Fin 9) : Prop where
  /-- The gadget of a location outside `Ψ`. -/
  gad : ∀ l, l ∉ Ψ → ∀ p, gs C.prog l p ∈ S → Off p (cl l)
  /-- The round where the column and the row are changed. -/
  free : ∀ k, (wir C.nodup).prod k ∉ Ψ → (wir C.nodup).cons k ∉ Ψ →
    ∀ e : ELab, e.1.1 = sw k → es C.prog k e ∉ S
  /-- The earlier rounds. -/
  before : ∀ k, (wir C.nodup).prod k ∉ Ψ → (wir C.nodup).cons k ∉ Ψ → ∀ ch : Chk, ch.1 < sw k →
    (es C.prog k (ch, 1) ∈ S → Off (p1 ch) (cl ((wir C.nodup).prod k))) ∧
      (es C.prog k (ch, 2) ∈ S → Off (p2 ch) (cl ((wir C.nodup).prod k)))
  /-- The later rounds. -/
  after : ∀ k, (wir C.nodup).prod k ∉ Ψ → (wir C.nodup).cons k ∉ Ψ → ∀ ch : Chk, sw k < ch.1 →
    (es C.prog k (ch, 1) ∈ S → Off (p1 ch) (cl ((wir C.nodup).cons k))) ∧
      (es C.prog k (ch, 2) ∈ S → Off (p2 ch) (cl ((wir C.nodup).cons k)))

-- SKEL unit=g15.lr_choice size=M route=card_faultsIn_le_of_notMem_bad for A and A'; countings
/-- **Free columns, rows and rounds exist** (Gottesman, Section 15.8.3, the counting of
Lemma 15.7 for two fault paths): if the bad locations of the fault paths `A` and `A'` of
`FT(C)` (Procedure 14.1 with `t = 2`) lie in `Ψ`, every location outside `Ψ` has a column and
a row, and every link between two such locations a round, free of `A ∪ A'`. -/
theorem exists_lineOK (C : Circuit Out) [DecidableEq (Site C.prog)] (Ψ : Finset C.L)
    (A A' : Finset (Site C.prog))
    (h : (wir C.nodup).bad (Le := ELab) (Lg := fun _ => Pos) 2 A ∪
      (wir C.nodup).bad (Le := ELab) (Lg := fun _ => Pos) 2 A' ⊆ Ψ) :
    ∃ (cl : C.L → Fin 5 × Fin 5) (sw : Lnk C.prog → Fin 9), LineOK C Ψ (A ∪ A') cl sw := by
  sorry

end BS5Line
