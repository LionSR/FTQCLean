/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MeasurementFree.Universal.Magic.Merge
import FTQCLean.FT.MeasurementFree.Universal.Magic.Inj
import FTQCLean.FT.MeasurementFree.Universal.Magic.FragTower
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

/-- A location with a gadget in the table with magic states is well typed. -/
theorem ok_of_mem_mfDomT {bit : W → Bool} {k : WLoc W}
    (hk : k ∈ mfDomT bit) : k.Ok bit := by
  rcases hk with hk | ⟨a, ha, rfl⟩
  · exact hk.1
  · exact prepT_ok ha

/-- **The locations of the segment of a well-typed location have gadgets** in the table with
magic states. -/
theorem ctSeg_mem_mfDomT {bit : W → Bool} {k : CTLoc W} (hk : k.Ok bit) (s : ℕ) :
    ctSeg k s ∈ mfDomT (ctBit bit) := by
  have hidle : (WLoc.idle ∅ : WLoc (W × Fin 3)) ∈ mfDomT (ctBit bit) :=
    mem_mfDomT_of_mem_mfDom
      ⟨fun w hw => absurd hw (Finset.notMem_empty w), fun _ _ e => nomatch e⟩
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

/-- A transition of a Kraus operator of a location changes only wires of the location. -/
theorem CTLoc.apply_off_supp (k : CTLoc W) (a : k.fam.idx) {x y : W → F2}
    (h : k.fam.op a y x ≠ 0) {w : W} (hw : w ∉ k.supp) : y w = x w := by
  cases k with
  | cl k => exact WLoc.apply_off_supp k a h hw
  | t q =>
    have h1 := (labFam_op_ne_zero (U := on1 q tM) (D := ∅) h).2
    rw [on1_eq_ctl1] at h1
    exact eq_of_ctl1_ne_zero h1 w fun e => hw (Finset.mem_singleton.2 e)

/-- **The Kraus operators of a well-typed location are injective on the values of the
bits.** -/
theorem CTLoc.cfg_inj {bit : W → Bool} {k : CTLoc W} (h : k.Ok bit) (a : k.fam.idx)
    {x y x' y' : W → F2} (hy : k.fam.op a y x ≠ 0) (hy' : k.fam.op a y' x' ≠ 0)
    (hc : bcfg bit y = bcfg bit y') : bcfg bit x = bcfg bit x' := by
  cases k with
  | cl k => exact WLoc.cfg_inj h.1 a hy hy' hc
  | t q =>
    funext w
    by_cases hb : bit w = true
    · have hw : w ∉ (CTLoc.t q).supp := fun hw => by
        rw [CTLoc.supp, Finset.mem_singleton] at hw
        subst hw
        exact Bool.false_ne_true (h.symm.trans hb)
      simp only [bcfg, hb, ite_true]
      rw [← CTLoc.apply_off_supp _ a hy hw, ← CTLoc.apply_off_supp _ a hy' hw]
      simpa [bcfg, hb] using congrFun hc w
    · simp [bcfg, hb]

/-- **Two labels of a well-typed location with orthogonal ranges lead to different values of
the bits**, for a copy provided its bit holds `0` before. -/
theorem CTLoc.cfg_sep {bit : W → Bool} {k : CTLoc W} (h : k.Ok bit) {a b : k.fam.idx}
    (hab : a ≠ b) (horth : (k.fam.op a)ᴴ * k.fam.op b = 0) {x y x' y' : W → F2}
    (hx : ∀ q c, k = CTLoc.cl (WLoc.copy q c) → x c = 0)
    (hx' : ∀ q c, k = CTLoc.cl (WLoc.copy q c) → x' c = 0)
    (hy : k.fam.op a y x ≠ 0) (hy' : k.fam.op b y' x' ≠ 0) : bcfg bit y ≠ bcfg bit y' := by
  cases k with
  | cl k =>
    exact WLoc.cfg_sep h.1 hab horth (fun q c e => hx q c (congrArg CTLoc.cl e))
      (fun q c e => hx' q c (congrArg CTLoc.cl e)) hy hy'
  | t q =>
    refine absurd (Subtype.ext (funext fun w => ?_)) hab
    exact (a.property w (Finset.notMem_empty w)).trans (b.property w (Finset.notMem_empty w)).symm

omit [Fintype W] in
/-- The values of the bits that can occur before the location `m` of a Clifford+`T` circuit:
the fresh bits hold `0`. -/
def CTSpec.inv (X : CTSpec W n Out) (m : ℕ) (t : W → F2) : Prop :=
  ∀ c, (∃ i : Fin (n + 2), i.val < m ∧ X.kind i = CTLoc.cl (WLoc.reset c) ∧
    ∀ l : Fin (n + 2), i.val < l.val → l.val < m → c ∉ (X.kind l).supp) → t c = 0

/-- **The values of the bits are a classical record of a Clifford+`T` circuit.** -/
theorem CTSpec.isClassical (X : CTSpec W n Out) :
    X.circuit.IsClassical (bcfg X.bit) X.inv where
  inv_input x _ c hc := by
    obtain ⟨i, hi, -⟩ := hc
    exact absurd hi (Nat.not_lt_zero _)
  inv_step j a x y hx h := by
    intro c hc
    obtain ⟨i, hi, hk, hl⟩ := hc
    simp only [bcfg]
    split_ifs with hb
    · rcases lt_or_eq_of_le (Nat.lt_add_one_iff.1 hi) with hij | hij
      · rw [CTLoc.apply_off_supp (X.kind j) a h (hl j hij (Nat.lt_add_one _))]
        have := hx c ⟨i, hij, hk, fun l h1 h2 => hl l h1 (h2.trans (Nat.lt_add_one _))⟩
        simpa [bcfg, hb] using this
      · obtain rfl : i = j := Fin.ext hij
        have key : ∀ (k : CTLoc W) (a : k.fam.idx), k = CTLoc.cl (WLoc.reset c) →
            k.fam.op a y x ≠ 0 → y c = 0 := by
          rintro k a rfl h
          exact WLoc.reset_out c a h
        exact key _ a hk h
    · rfl
  inj j a x y x' y' hy hy' hc := CTLoc.cfg_inj (X.ok j) a hy hy' hc
  sep j a b hab horth x y x' y' hx hx' hy hy' := by
    have key : ∀ z : W → F2, X.inv j (bcfg X.bit z) →
        ∀ q c, X.kind j = CTLoc.cl (WLoc.copy q c) → z c = 0 := by
      intro z hz q c hk
      have hb : X.bit c = true := by
        have := X.ok j
        rw [hk] at this
        exact this.1.2
      have h0 := hz c (X.fresh j q c hk)
      simpa [bcfg, hb] using h0
    exact CTLoc.cfg_sep (X.ok j) hab horth (key x hx) (key x' hx') hy hy'

/-- **A segment without fault acts as its location**: every product of one Kraus operator
per location of the segment of `k` is a sum over the labels `a` of `k` of the Kraus operator
`a` on the wires `(w, 0)` times an operator on the other wires. For the gate `T` this is
magic state injection without measurement. -/
theorem exists_prodUpTo_ctSeg (k : CTLoc W)
    (Y : ℕ → Matrix (W × Fin 3 → F2) (W × Fin 3 → F2) ℂ)
    (hY : ∀ s : Fin 5, Y s.val ∈ Set.range (ctSeg k s.val).fam.op) :
    ∃ R : k.fam.idx → Matrix (W × Fin 3 → F2) (W × Fin 3 → F2) ℂ,
      (∀ a, Matrix.IsSupportedOn (X := fun _ : W × Fin 3 => F2) (R a)
        (univ.filter fun x : W × Fin 3 => x.2 ≠ 0)) ∧
      prodUpTo Y 5 = ∑ a, liftI (fun w : W => (w, (0 : Fin 3))) (k.fam.op a) * R a := by
  cases k with
  | cl k =>
    have key : ∀ L : WLoc (W × Fin 3), L = WLoc.idle ∅ → ∀ t : L.fam.idx,
        L.fam.op t = 1 := by
      rintro L rfl t
      exact (Matrix.one_mul _).trans (projOn_empty _)
    have hidle : ∀ s, 1 ≤ s → s < 5 → Y s = 1 := by
      intro s h1 hs
      obtain ⟨t, ht⟩ : Y s ∈ Set.range (ctSeg (CTLoc.cl k) s).fam.op := hY ⟨s, hs⟩
      rw [← ht]
      exact key _ (by rw [ctSeg, ite_eq_right (by omega)]) t
    obtain ⟨b, hb⟩ :
        Y 0 ∈ Set.range (k.map (Function.Embedding.sectL W (0 : Fin 3))).fam.op := hY 0
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1
      (WLoc.spanLE_map_liftK (Function.Embedding.sectL W (0 : Fin 3)) k b)
    refine ⟨fun a => c a • 1, fun a => IsSupportedOn.smul (c a) (isSupportedOn_one _), ?_⟩
    have h5 : prodUpTo Y 5 = Y 0 := by
      rw [show prodUpTo Y 5 = Y 4 * (Y 3 * (Y 2 * (Y 1 * (Y 0 * 1)))) from rfl,
        hidle 4 (by norm_num) (by norm_num), hidle 3 (by norm_num) (by norm_num),
        hidle 2 (by norm_num) (by norm_num), hidle 1 le_rfl (by norm_num)]
      simp only [Matrix.one_mul, Matrix.mul_one]
    rw [h5, ← hb, ← hc]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.mul_smul, Matrix.mul_one]
    rfl
  | t q =>
    have hP : prodUpTo Y 5 ∈ listProds (tInjL (q, (0 : Fin 3)) (q, 1) (q, 2)) ∅ := by
      refine ⟨Y, fun l hl => ?_, rfl⟩
      beta_reduce
      rw [locSet, ite_eq_right (Finset.notMem_empty l)]
      exact hY ⟨l, hl⟩
    obtain ⟨R, hR, hPR⟩ := listProds_tInjL (by simp) (by simp) (by simp) hP
    have hU : liftI (fun w : W => (w, (0 : Fin 3))) (on1 q tM) = on1 (q, 0) tM := by
      rw [on1_eq_ctl1, on1_eq_ctl1]
      exact liftI_ctl1 (Function.Embedding.sectL W (0 : Fin 3)) (Finset.map_empty _) q
        fun _ => rfl
    have h0 : ∀ b : Lab (∅ : Finset W), b = ⟨0, fun _ _ => rfl⟩ := fun b =>
      Subtype.ext (funext fun w => b.property w (Finset.notMem_empty w))
    refine ⟨fun _ => R, fun _ => hR.mono fun x hx => ?_, ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hx with rfl | rfl <;> simp
    · rw [hPR]
      refine Eq.trans ?_ (Fintype.sum_eq_single (⟨0, fun _ _ => rfl⟩ : Lab (∅ : Finset W))
        fun b hb => absurd (h0 b) hb).symm
      change on1 (q, 0) tM * R = liftI _ (on1 q tM * projOn ∅ _) * R
      rw [projOn_empty, Matrix.mul_one, hU]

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
        · exact fun hm => absurd (fst_mem_supp_of_mem_ctSeg hm) (hil j' hij (by omega))
        · obtain rfl : j' = i := Fin.ext (by omega)
          rw [hik, ctSeg, ite_eq_right (by omega)]
          exact fun hm => absurd hm (Finset.notMem_empty _)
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
      exact fun hm => absurd hm (him s'.val (by omega) (by omega))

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

/-- **The compilation to magic state injections has the ideal outcome distribution of the
Clifford+`T` circuit** (Gottesman, Sections 13.3, 15.3.1): an injection without measurement
is the gate `T` on the data qubit whatever the copy of the magic qubit reads. -/
theorem CTSpec.ideal_comp (X : CTSpec W n Out) :
    X.comp.Ws.circuit.ideal = X.circuit.ideal := by
  obtain ⟨r⟩ := X.comp.Ws.nonempty_real
  have hblk : ∀ (j : Fin (n + 2)) (s : Fin 5), ∀ x ∈ X.compWs.supp (slotIx n 5 (j, s)),
      x.1 ∈ X.supp j := by
    intro j s x hx
    change x ∈ (slotKind (fun j => ctSeg (X.kind j)) (slotIx n 5 (j, s))).supp at hx
    rw [slotKind_slotIx] at hx
    exact fst_mem_supp_of_mem_ctSeg hx
  obtain ⟨r0, hr0⟩ := exists_cohReal_merge X.circuit X.supp X.compWs (0 : Fin 3) rfl
    (fun _ => rfl) hblk ∅ ∅ (fun j _ Y hY => exists_prodUpTo_ctSeg (X.kind j) Y fun s => by
      have h := hY s
      rw [locSet, ite_eq_right (Finset.notMem_empty _)] at h
      change Y s.val ∈ Set.range
        (slotKind (fun j => ctSeg (X.kind j)) (slotIx n 5 (j, s))).fam.op at h
      rwa [slotKind_slotIx] at h) r
  calc X.comp.Ws.circuit.ideal = X.comp.Ws.noisy.out r := (X.comp.Ws.noisy.out_empty r).symm
    _ = r0.real.toCohRealization.out := hr0.symm
    _ = X.circuit.ideal :=
      ChCircuit.CohRealization.out_eq_ideal X.isClassical r0.real.toCohRealization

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
