/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.Attempts.CSSAttempts

/-!
# The number of locations of the simulation with several attempts per verified ancilla

The simulation `FT(D)` with `M + 1` attempts per verified ancilla (`AGP.Compile.ftN`) has at most
`376 (M + 1)` locations per location of `D`: at most `M + 1` copies of each of the at most `341`
locations of the simulation with one attempt (a gadget of at most `57` locations and at most two
EC gadgets of `142` locations, `AGP.Compile.card_ft_le`), and seven placeholders for each of the
`M + 1` attempts of each of the at most five ancilla instances (two in each EC gadget, one in a
preparation gadget). The bound does not depend on `D`, so the size of the simulation of level `k`
is at most `(376 (M + 1)) ^ k` times the size of the circuit.

## Main statements

* `AGP.Compile.card_attT_le`, `AGP.Compile.card_aInst_le`: the numbers of the sites with attempts of
  one gadget and of the ancilla instances.
* `AGP.Compile.card_ftN_L_le`: the size of `FT(D)` with `M + 1` attempts per ancilla.

Source: P. Aliferis, D. Gottesman and J. Preskill, arXiv:quant-ph/0504218, §§5, 8.3.
-/

open Finset

namespace AGP

namespace Compile

/-- **The sites with `N` attempts of a gadget** are at most `N` copies of its locations. -/
theorem card_attT_le {Le α : Type} [Fintype Le] (s : Le → Option α) (N : ℕ) :
    Fintype.card (PSWiring.AttT Le s N) ≤ Fintype.card Le * N := by
  refine (Fintype.card_subtype_le _).trans ?_
  rw [Fintype.card_prod, Fintype.card_fin]

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] [Fintype Q] [Fintype L]

/-- **The number of ancilla instances**: two for every link and at most one for every location. -/
theorem card_aInst_le (P : List (L × CSSTower.Op Q)) :
    Fintype.card (AInst P) ≤ 2 * Fintype.card (CSSTower.Lnk P) + Fintype.card L := by
  have h : ∑ j : L, Fintype.card (PrepAt P j) ≤ ∑ _j : L, 1 :=
    sum_le_sum fun j _ => (Fintype.card_subtype_le _).trans (by simp)
  simp only [sum_const, card_univ, smul_eq_mul, mul_one] at h
  simp only [AInst, PSWiring.Inst, Fintype.card_sum, Fintype.card_prod, Fintype.card_sigma,
    Fintype.card_bool]
  omega

open CSSTower (SelectCircuit Lnk) in
/-- **The size of the simulation with `M + 1` attempts per verified ancilla**: at most
`376 (M + 1)` locations of `FT(D)` per location of `D`. -/
theorem card_ftN_L_le {Out : Type} (D : SelectCircuit Out) (zf : Lnk D.prog → Bool) (M : ℕ) :
    Fintype.card (ftN D zf M).L ≤ (M + 1) * 376 * Fintype.card D.L := by
  have hk := BitTower.card_link_le D.toBit
  change Fintype.card (LN D.prog M) ≤ _
  change Fintype.card (Lnk D.prog) ≤ 2 * Fintype.card D.L at hk
  have hi := card_aInst_le D.prog
  have he : Fintype.card (PSWiring.AttT (Fin 142) ecAnc (M + 1)) ≤ 142 * (M + 1) :=
    (card_attT_le ecAnc (M + 1)).trans (by rw [Fintype.card_fin])
  have hg : ∑ j : D.L, Fintype.card
      (PSWiring.AttT (Fin (gadLen (D.prog.lookup j))) (gadAnc D.prog j) (M + 1)) ≤
      ∑ _j : D.L, 57 * (M + 1) :=
    sum_le_sum fun j _ => (card_attT_le _ (M + 1)).trans
      (by rw [Fintype.card_fin]; exact Nat.mul_le_mul_right _ (gadLen_le _))
  simp only [sum_const, card_univ, smul_eq_mul] at hg
  have hs : Fintype.card (SiteN D.prog M) ≤
      Fintype.card (Lnk D.prog) * (142 * (M + 1)) + Fintype.card D.L * (57 * (M + 1)) := by
    simp only [SiteN, PSWiring.SN, DagExRec.Site, Fintype.card_sum, Fintype.card_prod,
      Fintype.card_sigma]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ he) hg
  have hl : Fintype.card (LN D.prog M) =
      Fintype.card (SiteN D.prog M) + Fintype.card (AInst D.prog) * ((M + 1) * 7) := by
    simp only [LN, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  rw [hl]
  nlinarith

end Compile

end AGP
