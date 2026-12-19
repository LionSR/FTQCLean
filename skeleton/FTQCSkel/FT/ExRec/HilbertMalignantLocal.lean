/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.ExRec.HilbertMalignantF

/-!
# Malignancy in Hilbert space is a property of the exRec

Gottesman's Definition 14.7 speaks of a set of locations *of an exRec* and of faults at those
locations. The definitions `MBSim.Malignant` and `MBSim.MalignantF` quantify over fault paths
and realizations of the whole `FT(C)`. This file proves that they only see the exRec:

* correctness of the exRec of `j` in a realization depends only on the maps of the gadget of `j`,
  of its leading EC gadgets and of its trailing EC gadgets that are not cut
  (`Realization.correctAtF_congr`, `Realization.correctAt_congr`);
* a realization can be replaced by one whose fault path is the set of its faults inside the exRec,
  given any fault-free realization for the other locations (`Realization.exists_restrict`);
* so, when `FT(C)` has a fault-free realization, a set `S` is malignant exactly when it lies in
  the (truncated) exRec and some realization of the fault path `S` makes the exRec incorrect
  (`malignantF_iff_exists_realization`, `malignant_iff_exists_realization`).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 14.2, 14.3, 14.5–14.8.
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertMB

namespace MBSim

open HilbertStrip

variable {n : ℕ} {L Out : Type} [Fintype L] [DecidableEq L] {C : StripCircuit n L Out}
  {B Lk : Type} {Λ : Layout n B Lk} {Xb : B → Type} [Fintype B] [DecidableEq B]
  [∀ b, Fintype (Xb b)] [∀ b, DecidableEq (Xb b)] {R Le Lg : Type} [Fintype R] [DecidableEq R]
  [Fintype Lk] [DecidableEq Lk] [Fintype Le] [DecidableEq Le] [Fintype Lg] [DecidableEq Lg]
  {P : MBSim C Λ Xb R Le Lg}

namespace Realization

variable {Φ Φ' : Finset (Site n Lk Le Lg)}

/-- The rectangle of `j` truncated by `cut` only depends on the gadget of `j` and on the EC
gadgets of its output links that are not cut. -/
theorem rectK_congr (r' : P.Realization Φ') (r : P.Realization Φ) (j : Fin (n + 2))
    (cut : Lk → Bool) (hg : r'.gad j = r.gad j)
    (hout : ∀ k, Λ.W.prod k = j → cut k = false → r'.ec k = r.ec k) :
    r'.rectK j cut = r.rectK j cut := by
  unfold rectK listK
  rw [hg]
  congr 2
  refine List.map_congr_left fun k hk => ?_
  have := (Finset.mem_filter.1 (Finset.mem_toList.1 hk)).2
  exact hout k this.1 this.2

-- SKEL unit=g14.hm_local size=M route=transport GoodData along rectK_congr and hin
/-- **Correctness of an exRec with fresh blocks only depends on the maps of the exRec**: two
realizations (of any fault paths) with the same gadget of `j`, the same leading EC gadgets and
the same trailing EC gadgets that are not cut are correct together. -/
theorem correctAtF_congr (r' : P.Realization Φ') (r : P.Realization Φ) (j : Fin (n + 2))
    (cut : Lk → Bool) (hg : r'.gad j = r.gad j)
    (hin : ∀ k, Λ.W.cons k = j → r'.ec k = r.ec k)
    (hout : ∀ k, Λ.W.prod k = j → cut k = false → r'.ec k = r.ec k) :
    r'.CorrectAtF j cut ↔ r.CorrectAtF j cut := by
  sorry

-- SKEL unit=g14.hm_local size=S route=as correctAtF_congr, on the existential of `CorrectAt`
/-- **Correctness of an exRec only depends on the maps of the exRec** (blocks prepared at the
first location). -/
theorem correctAt_congr (r' : P.Realization Φ') (r : P.Realization Φ) (j : Fin (n + 2))
    (cut : Lk → Bool) (hg : r'.gad j = r.gad j)
    (hin : ∀ k, Λ.W.cons k = j → r'.ec k = r.ec k)
    (hout : ∀ k, Λ.W.prod k = j → cut k = false → r'.ec k = r.ec k) :
    r'.CorrectAt j cut ↔ r.CorrectAt j cut := by
  sorry

-- SKEL unit=g14.hm_local size=M route=maps of r on the exRec, of r0 elsewhere
omit [Fintype Lk] in
/-- **Restriction of a realization to an exRec**: given a fault-free realization `r0`, every
realization `r` has a companion whose fault path is the set of the faults of `r` inside the
exRec of `j` truncated by `cut`, with the same maps on that exRec. -/
theorem exists_restrict (r0 : P.Realization ∅) (r : P.Realization Φ) (j : Fin (n + 2))
    (cut : Lk → Bool) :
    ∃ r' : P.Realization (Λ.W.faultsIn Φ j cut), r'.gad j = r.gad j ∧
      (∀ k, Λ.W.cons k = j → r'.ec k = r.ec k) ∧
      ∀ k, Λ.W.prod k = j → cut k = false → r'.ec k = r.ec k := by
  sorry

end Realization

-- SKEL unit=g14.hm_local size=S route=exists_restrict and correctAtF_congr; converse with Φ := S
/-- **Definition 14.7 on the exRec, per-block preparation**: when `FT(C)` has a fault-free
realization, `S` is malignant for the exRec of `j` truncated by `cut` exactly when it is a set of
locations of that exRec and some realization of the fault path `S` makes the exRec incorrect. -/
theorem malignantF_iff_exists_realization (h0 : Nonempty (P.Realization ∅)) {j : Fin (n + 2)}
    {cut : Lk → Bool} {S : Finset (Site n Lk Le Lg)} :
    P.MalignantF j cut S ↔
      S ⊆ Λ.W.exRec j cut ∧ ∃ r : P.Realization S, ¬ r.CorrectAtF j cut := by
  sorry

-- SKEL unit=g14.hm_local size=S route=as malignantF_iff_exists_realization with correctAt_congr
/-- **Definition 14.7 on the exRec** (blocks prepared at the first location). -/
theorem malignant_iff_exists_realization (h0 : Nonempty (P.Realization ∅)) {j : Fin (n + 2)}
    {cut : Lk → Bool} {S : Finset (Site n Lk Le Lg)} :
    P.Malignant j cut S ↔
      S ⊆ Λ.W.exRec j cut ∧ ∃ r : P.Realization S, ¬ r.CorrectAt j cut := by
  sorry

end MBSim

end HilbertMB
