/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.MFUniversal.DistMerge
import FTQCSkel.FT.MFUniversal.DistInj
import FTQCLean.FT.MFUniversal.FragTower
/-!
# Clifford+`T` circuits without measurement, compiled to magic state injections (§15.3.1)

Gottesman, Section 15.3.1 (pp. 286–291) with Sections 13.3 and 13.5: a universal set of gates
is obtained from the Clifford group and the gate `T`, and `T` is applied by magic state
injection, whose Clifford correction is controlled by a bit instead of a measurement outcome.

A Clifford+`T` circuit without measurement (`MFGad.CTSpec`) is a circuit with classical wires
whose locations are those that have a measurement-free gadget (`MFGad.mfDom`: `CNOT`,
Hadamard gate, powers of the phase gate, preparations of `|0⟩`, resets, reversible gates on
bits, copies, Pauli and phase gates controlled by bits) and the gate `T` on a qubit. Its
compilation (`MFGad.CTSpec.comp`) replaces every `T` on the qubit `q` by the preparation of the
magic state on an ancilla of `q` and the injection through a bit of `q`: a circuit with
preparations of magic states (`MFGad.LvlT`), with the same ideal outcome distribution.

## Main definitions

* `MFGad.CTLoc`, `MFGad.CTSpec`, `MFGad.CTSpec.circuit`: Clifford+`T` circuits.
* `MFGad.CTSpec.comp`: the compilation to magic state injections.

## Main statements

* `MFGad.CTSpec.ideal_comp`: the compilation has the ideal outcome distribution of the
  circuit.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 15.3.1 (pp. 286–291), Sections 13.3, 13.5.
-/

open Finset Matrix

namespace HilbertMB

open HilbertStrip SteaneCh Wire

namespace MFGad

/-- **A location of a Clifford+`T` circuit without measurement**: a location of a circuit
with classical wires, or the gate `T` on a qubit. -/
inductive CTLoc (W : Type)
  /-- A location of a circuit with classical wires. -/
  | cl (k : WLoc W)
  /-- The gate `T` on the qubit `q`. -/
  | t (q : W)

namespace CTLoc

variable {W : Type}

/-- The wires of a location. -/
def supp [DecidableEq W] : CTLoc W → Finset W
  | cl k => k.supp
  | t q => {q}

/-- **The ideal channel of a location**: the gate `T = diag(1, e^{iπ/4})` for `t q`. -/
noncomputable def fam [Fintype W] [DecidableEq W] : CTLoc W → KFam (W → F2)
  | cl k => k.fam
  | t q => labFam (on1 q tM) ∅

/-- **Well-typed locations**: a location with a measurement-free gadget, or `T` on a
qubit. -/
def Ok [Fintype W] [DecidableEq W] (bit : W → Bool) : CTLoc W → Prop
  | cl k => k ∈ mfDom bit
  | t q => bit q = false

/-- The gates `T` among the locations. -/
def isT : CTLoc W → Bool
  | cl _ => false
  | t _ => true

/-- The ideal channel of a well-typed location is a projective instrument. -/
theorem isProj_fam [Fintype W] [DecidableEq W] {bit : W → Bool} {k : CTLoc W}
    (h : k.Ok bit) : k.fam.IsProj := by
  cases k with
  | cl k => exact WLoc.isProj_fam h.1
  | t q => exact isProj_labFam (conjTranspose_on1_tM_mul_self q) ∅

end CTLoc

/-- **A Clifford+`T` circuit without measurement** (Gottesman, Section 15.3.1): wires `W`,
each a qubit or a bit; `n + 2` well-typed locations in time order, every copy onto a fresh
bit; an input state; the final readout of all wires followed by a classical map. -/
structure CTSpec (W : Type) [Fintype W] [DecidableEq W] (n : ℕ) (Out : Type) where
  /-- The wires that are bits. -/
  bit : W → Bool
  /-- The locations. -/
  kind : Fin (n + 2) → CTLoc W
  /-- The locations are well typed. -/
  ok : ∀ j, (kind j).Ok bit
  /-- Every copy writes onto a fresh bit: one reset earlier and not touched since. -/
  fresh : ∀ j q c, kind j = CTLoc.cl (WLoc.copy q c) →
    ∃ i : Fin (n + 2), i.val < j.val ∧ kind i = CTLoc.cl (WLoc.reset c) ∧
      ∀ l : Fin (n + 2), i.val < l.val → l.val < j.val → c ∉ (kind l).supp
  /-- The input state. -/
  input : (W → F2) → ℂ
  input_norm : star input ⬝ᵥ input = 1
  /-- The classical post-processing of the final readout. -/
  read : (W → F2) → Out

namespace CTSpec

variable {W : Type} [Fintype W] [DecidableEq W] {n : ℕ} {Out : Type} (X : CTSpec W n Out)

/-- **The channel circuit of a Clifford+`T` circuit**: its ideal outcome distribution is the
one of the circuit with exact gates `T`. -/
noncomputable def circuit : ChCircuit n (W → F2) Out where
  gate j := (X.kind j).fam
  gate_proj j := CTLoc.isProj_fam (X.ok j)
  input := X.input
  input_norm := X.input_norm
  read := X.read

/-- **The wires of each location.** -/
def supp (j : Fin (n + 2)) : Finset W :=
  (X.kind j).supp

end CTSpec

variable {W : Type}

/-- **The segment of a location in the compilation to injections**: for `T` on the qubit
`q`, the preparation of the magic state on the ancilla `(q, 1)` and the injection through the
bit `(q, 2)`; otherwise the location itself, followed by locations on no wire. -/
noncomputable def ctSeg : CTLoc W → ℕ → WLoc (W × Fin 3)
  | CTLoc.cl k, s => if s = 0 then k.map (Function.Embedding.sectL W 0) else WLoc.idle ∅
  | CTLoc.t q, s => (tInjL (q, 0) (q, 1) (q, 2)).getD s (WLoc.idle ∅)

/-- **The bits of the compilation**: the wire `(w, 0)` is the wire `w`, `(w, 1)` is a qubit
and `(w, 2)` a bit. -/
def ctBit (bit : W → Bool) (p : W × Fin 3) : Bool :=
  if p.2 = 0 then bit p.1 else decide (p.2 = 2)

variable [Fintype W] [DecidableEq W] {n : ℕ} {Out : Type}

omit [Fintype W] [DecidableEq W] in
/-- The wire `(w, 0)` of the compilation is a bit exactly when `w` is. -/
theorem ctBit_zero (bit : W → Bool) (w : W) : ctBit bit (w, 0) = bit w :=
  ite_eq_left rfl

omit [Fintype W] [DecidableEq W] in
/-- The wire `(w, 1)` of the compilation is a qubit. -/
theorem ctBit_one (bit : W → Bool) (w : W) : ctBit bit (w, 1) = false := by
  simp [ctBit]

omit [Fintype W] [DecidableEq W] in
/-- The wire `(w, 2)` of the compilation is a bit. -/
theorem ctBit_two (bit : W → Bool) (w : W) : ctBit bit (w, 2) = true := by
  simp [ctBit]

omit [DecidableEq W] in
/-- A location with a gadget in the table with magic states is well typed. -/
theorem ok_of_mem_mfDomT [DecidableEq W] {bit : W → Bool} {k : WLoc W}
    (hk : k ∈ mfDomT bit) : k.Ok bit := by
  rcases hk with hk | ⟨a, ha, rfl⟩
  · exact hk.1
  · exact prepT_ok ha

/-- **The locations of the segment of a well-typed location have gadgets** in the table with
magic states. -/
theorem ctSeg_mem_mfDomT {bit : W → Bool} {k : CTLoc W} (hk : k.Ok bit) (s : ℕ) :
    ctSeg k s ∈ mfDomT (ctBit bit) := by
  have hidle : (WLoc.idle ∅ : WLoc (W × Fin 3)) ∈ mfDomT (ctBit bit) :=
    mem_mfDomT_of_mem_mfDom ⟨fun w hw => absurd hw (Finset.notMem_empty w), fun _ _ e => nomatch e⟩
  cases k with
  | cl k =>
    by_cases hs : s = 0
    · rw [ctSeg, ite_eq_left hs]
      exact mem_mfDomT_of_mem_mfDom ⟨WLoc.ok_map _ (ctBit_zero bit) hk.1, IsPrep0.map _ hk.2⟩
    · rw [ctSeg, ite_eq_right hs]
      exact hidle
  | t q =>
    rcases getD_mem_or (tInjL (q, (0 : Fin 3)) (q, 1) (q, 2)) s (WLoc.idle ∅) with h | h
    · exact mem_mfDomT_of_mem_injT ((ctBit_zero bit q).trans hk) (ctBit_one bit q)
        (ctBit_two bit q) (by simp) h
    · rw [ctSeg, h]
      exact hidle

omit [Fintype W] in
/-- The wires of the segment of a location are copies of the wires of the location. -/
theorem fst_mem_supp_of_mem_ctSeg {k : CTLoc W} {s : ℕ} {x : W × Fin 3}
    (hx : x ∈ (ctSeg k s).supp) : x.1 ∈ k.supp := by
  cases k with
  | cl k =>
    by_cases hs : s = 0
    · rw [ctSeg, ite_eq_left hs, WLoc.supp_map] at hx
      obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 hx
      exact hw
    · rw [ctSeg, ite_eq_right hs] at hx
      exact absurd hx (Finset.notMem_empty x)
  | t q =>
    rw [CTLoc.supp, Finset.mem_singleton]
    rw [ctSeg] at hx
    generalize hL : (tInjL (q, (0 : Fin 3)) (q, 1) (q, 2)).getD s (WLoc.idle ∅) = L at hx
    rcases getD_mem_or (tInjL (q, (0 : Fin 3)) (q, 1) (q, 2)) s (WLoc.idle ∅) with h | h <;>
      rw [hL] at h
    · simp only [tInjL, injL, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl <;>
        simp only [prepT, WLoc.supp, Finset.mem_insert, Finset.mem_singleton,
          Option.toFinset_some] at hx <;>
        rcases hx with rfl | rfl <;> rfl
    · subst h
      exact absurd hx (Finset.notMem_empty x)

omit [Fintype W] in
/-- The segment of a location acts on at most as many wires as the location, or on at most
fifteen. -/
theorem card_supp_ctSeg_le (k : CTLoc W) (s : ℕ) :
    (ctSeg k s).supp.card ≤ max k.supp.card 15 := by
  cases k with
  | cl k =>
    by_cases hs : s = 0
    · rw [ctSeg, ite_eq_left hs, WLoc.supp_map, Finset.card_map]
      exact le_max_left _ _
    · rw [ctSeg, ite_eq_right hs]
      simp [WLoc.supp]
  | t q =>
    have hsub : (ctSeg (CTLoc.t q) s).supp ⊆ ({q} : Finset W) ×ˢ univ := fun x hx =>
      Finset.mem_product.2 ⟨fst_mem_supp_of_mem_ctSeg hx, Finset.mem_univ _⟩
    refine (Finset.card_le_card hsub).trans ?_
    rw [Finset.card_product, Finset.card_singleton, Finset.card_univ, Fintype.card_fin]
    exact le_max_of_le_right (by norm_num)

/-- The slot `s` of the segment of a well-typed location is the preparation of a magic state
exactly when the location is a gate `T` and `s = 0`. -/
theorem ctSeg_mem_tFr_iff {bit : W → Bool} {k : CTLoc W} (hk : k.Ok bit) {s : ℕ} (hs : s < 5) :
    ctSeg k s ∈ (tFr : Set (WLoc (W × Fin 3))) ↔ k.isT = true ∧ s = 0 := by
  cases k with
  | cl k =>
    simp only [CTLoc.isT, Bool.false_eq_true, false_and, iff_false]
    by_cases h0 : s = 0
    · rw [ctSeg, ite_eq_left h0]
      exact notMem_tFr_of_isPrep0 (IsPrep0.map _ hk.2)
    · rw [ctSeg, ite_eq_right h0]
      rintro ⟨a, ha⟩
      simp [prepT] at ha
  | t q =>
    simp only [CTLoc.isT, true_and]
    interval_cases s <;> simp [ctSeg, tInjL, injL, tFr, prepT]

/-- The locations of the compilation are well typed. -/
theorem CTSpec.comp_ok (X : CTSpec W n Out) (p : Fin (slotN n 5 + 2)) :
    (slotKind (fun j => ctSeg (X.kind j)) p).Ok (ctBit X.bit) :=
  ok_of_mem_mfDomT (ctSeg_mem_mfDomT (X.ok _) _)

/-- Every copy of the compilation writes onto a fresh bit. -/
theorem CTSpec.comp_fresh (X : CTSpec W n Out) (p : Fin (slotN n 5 + 2)) (q c : W × Fin 3)
    (h : slotKind (fun j => ctSeg (X.kind j)) p = WLoc.copy q c) :
    FreshAt (slotKind (K := 5) fun j => ctSeg (X.kind j)) p.val c := by
  have hl : ∀ l : Fin (slotN n 5 + 2), ∃ j s, l = slotIx n 5 (j, s) :=
    fun l => ⟨_, _, ((slotIx n 5).apply_symm_apply l).symm⟩
  obtain ⟨⟨j, s⟩, rfl⟩ := (slotIx n 5).surjective p
  rw [slotKind_slotIx] at h
  rw [slotIx_val]
  have hs5 := s.isLt
  rcases hk : X.kind j with k | q'
  · rw [hk] at h
    by_cases hs : s.val = 0
    · rw [ctSeg, ite_eq_left hs] at h
      obtain ⟨q₀, c₀, rfl, -, rfl⟩ := WLoc.exists_eq_copy_of_map_eq_copy h
      obtain ⟨i, hi, hik, hil⟩ := X.fresh j q₀ c₀ hk
      refine ⟨slotIx n 5 (i, 0), ?_, ?_, fun l h1 h2 => ?_⟩
      · rw [slotIx_val, Fin.val_zero]
        omega
      · rw [slotKind_slotIx, hik]
        rfl
      · obtain ⟨j', s', rfl⟩ := hl l
        simp only [slotIx_val] at h1 h2
        rw [Fin.val_zero] at h1
        have hs'5 := s'.isLt
        rw [slotKind_slotIx]
        rcases Nat.lt_or_ge i.val j'.val with hij | hij
        · exact fun hm => hil j' hij (by omega) (fst_mem_supp_of_mem_ctSeg hm)
        · obtain rfl : j' = i := Fin.ext (by omega)
          rw [hik, ctSeg, ite_eq_right (by omega)]
          exact Finset.notMem_empty _
    · rw [ctSeg, ite_eq_right hs] at h
      exact absurd h (by simp)
  · rw [hk] at h
    obtain ⟨i, hi, hir, him⟩ := copyFresh_tInjL (q := (q', (0 : Fin 3))) (a := (q', 1))
      (c := (q', 2)) (by simp) (by simp) s.val q c h
    refine ⟨slotIx n 5 (j, ⟨i, by omega⟩), ?_, ?_, fun l h1 h2 => ?_⟩
    · rw [slotIx_val]
      exact Nat.add_lt_add_right hi _
    · rw [slotKind_slotIx, hk]
      exact hir
    · obtain ⟨j', s', rfl⟩ := hl l
      simp only [slotIx_val] at h1 h2
      have hs'5 := s'.isLt
      change i + 5 * j.val < s'.val + 5 * j'.val at h1
      obtain rfl : j' = j := Fin.ext (by omega)
      rw [slotKind_slotIx, hk]
      exact him s'.val (by omega) (by omega)

/-- **The compilation of a Clifford+`T` circuit to magic state injections**, as a circuit
with classical wires: the ancillas start in `|0⟩` and are not read. -/
noncomputable def CTSpec.compWs (X : CTSpec W n Out) : WSpec (W × Fin 3) (slotN n 5) Out where
  bit := ctBit X.bit
  kind := slotKind fun j => ctSeg (X.kind j)
  ok := X.comp_ok
  fresh := X.comp_fresh
  input := ancInput 0 X.input
  input_norm := ancInput_norm 0 X.input_norm
  read σ := X.read fun w => σ (w, 0)

/-- The locations of the compilation have gadgets in the table with magic states. -/
theorem CTSpec.comp_mem_dom (X : CTSpec W n Out) (p : Fin (slotN n 5 + 2)) :
    X.compWs.kind p ∈ mfDomT X.compWs.bit :=
  ctSeg_mem_mfDomT (X.ok _) _

variable [Fintype Out] [DecidableEq Out]

/-- **The compilation of a Clifford+`T` circuit without measurement to magic state
injections** (Gottesman, Sections 13.3, 15.3.1): every gate `T` is replaced by the
preparation of a magic state and its injection with a phase gate controlled by a bit. -/
noncomputable def CTSpec.comp (X : CTSpec W n Out) : LvlT Out where
  W := W × Fin 3
  n := slotN n 5
  Ws := X.compWs
  hdom := X.comp_mem_dom

-- SKEL unit=g15.md_ct size=L route=exists_cohReal_merge, F' = F = ∅; listProds_tInjL; out_eq_ideal
/-- **The compilation to magic state injections has the ideal outcome distribution of the
Clifford+`T` circuit** (Gottesman, Sections 13.3, 15.3.1): an injection without measurement
is the gate `T` on the data qubit whatever the copy of the magic qubit reads. -/
theorem CTSpec.ideal_comp (X : CTSpec W n Out) :
    X.comp.Ws.circuit.ideal = X.circuit.ideal := by
  sorry

/-- If every location of a Clifford+`T` circuit acts on at most `m` wires, every location of
its compilation acts on at most `max m 15` wires. -/
theorem CTSpec.card_supp_comp_le (X : CTSpec W n Out) {m : ℕ}
    (hm : ∀ j, (X.supp j).card ≤ m) (p : Fin (X.comp.n + 2)) :
    (X.comp.Ws.supp p).card ≤ max m 15 := by
  obtain ⟨⟨j, s⟩, rfl⟩ := (slotIx n 5).surjective p
  change (slotKind (fun j => ctSeg (X.kind j)) (slotIx n 5 (j, s))).supp.card ≤ _
  rw [slotKind_slotIx]
  exact (card_supp_ctSeg_le _ _).trans (max_le_max (hm j) le_rfl)

/-- **The compilation has one preparation of a magic state for every gate `T`.** -/
theorem CTSpec.card_isT_comp (X : CTSpec W n Out) :
    #(univ.filter fun p => X.comp.isT p = true) =
      #(univ.filter fun j => (X.kind j).isT = true) := by
  have hT : ∀ j (s : Fin 5),
      X.comp.isT (slotIx n 5 (j, s)) = true ↔ (X.kind j).isT = true ∧ s.val = 0 := by
    intro j s
    simp only [LvlT.isT, decide_eq_true_eq]
    change slotKind (fun j => ctSeg (X.kind j)) (slotIx n 5 (j, s)) ∈ tFr ↔ _
    rw [slotKind_slotIx]
    exact ctSeg_mem_tFr_iff (X.ok j) s.isLt
  symm
  refine Finset.card_nbij (fun j => slotIx n 5 (j, 0))
    (fun j hj => Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _,
      (hT j 0).2 ⟨(Finset.mem_filter.1 (Finset.mem_coe.1 hj)).2, rfl⟩⟩))
    (fun j _ j' _ e => congrArg Prod.fst ((slotIx n 5).injective e)) (fun p hp => ?_)
  obtain ⟨⟨j, s⟩, rfl⟩ := (slotIx n 5).surjective p
  obtain ⟨hj, hs⟩ := (hT j s).1 (Finset.mem_filter.1 (Finset.mem_coe.1 hp)).2
  refine ⟨j, Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩), ?_⟩
  rw [show s = 0 from Fin.ext hs]

end MFGad

end HilbertMB
