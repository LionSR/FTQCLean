/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.HadamardBack

/-!
# The Steane simulation of circuits with Hadamard gates, and its ideal statistics

This file defines the fault-tolerant simulation `FT(C)` (`HTower.ft`) of a circuit with Hadamard
gates (`FTQCLean.FT.Tower.HadamardCircuit`) by the Steane code, and proves that **without faults
`FT(C)` has, after decoding, exactly the Born-rule record statistics of `C`**, in the form needed
by the threshold theorem of `FTQCLean.FT.Tower.HadamardThreshold`.

## `FT(C)`

`FT(C)` is the CSS simulation `CSSTower.ft` of `FTQCLean.FT.Tower.Steane` (gadgets of
preparations, `CNOT`s, measurements and waits, Steane error correction on every link), in which the
transversal locations of the wait gadget of every Hadamard gate of `C` are flagged as Hadamard
gates (`HTower.ftHad`): the Steane code has the transversal Hadamard `H̄ = H^⊗7`. The decoder
(`HTower.trackH`) runs the trackers of the two pictures of `FTQCLean.FT.Tower.Steane` and
exchanges the tracked frames of a block at its Hadamard gadgets.

## The ideal statistics, in the Heisenberg picture

By `HTower.Circuit.fourier_recDist` the record distribution is determined by the Heisenberg
evolutions of the identity. For every *admissible* character `c` of the records of `FT(C)` (its
words on the transversal measurements of the EC gadgets are simplex codewords, on the logical
measurements and on the comparisons of the verified ancillas Hamming codewords, `HTower.Adm`),
the Heisenberg evolution through `FT(C)` is a lift of the Heisenberg evolution through `C` with the
decoded character `aOf c` (the parities of the logical measurement words): on every data block the
words are Hamming codewords whose parities are the bits of the operator of `C`, with the same
sign, and the ancillas are free (`HTower.Lift`). This is proved gadget by gadget
(`HTower.lift_block`) from the computations of `FTQCLean.FT.Tower.HadamardBack`; the transversal
Hadamard works because the dot product of two Hamming codewords is the product of their parities
(`HTower.ham_dot`).

## Main statements

* `HTower.ft`: `FT(C)`, `HTower.card_ft_le`: at most `450` locations per location.
* `HTower.decRec`: the decoder (Pauli-frame tracker) of `FT(C)`.
* `HTower.lift_suffix`, `HTower.heis_ft` (**the ideal simulation**): for admissible `c`, the
  Heisenberg evolution of `FT(C)` with `c` has the vacuum value of that of `C` with `aOf c`, when
  every location of `C` acts on prepared qubits (`CSSTower.PrepFirstS`).
* `HTower.fhat_ft`: the same for the Fourier transforms of the record distributions.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definition 10.6, Sections 12.3, 13.1.2, 14.5.
-/

open Finset

namespace HTower

open CSSTower

/-! ### `FT(C)` -/

section FTDef

variable {Q L : Type} [DecidableEq Q] [DecidableEq L]

/-- Whether a location is a wait. -/
def opWait : Op Q → Bool
  | .wait _ => true
  | _ => false

/-- **The location `l` of the program is a Hadamard gate**: a flagged wait. -/
def isHAt (P : List (L × Op Q)) (had : L → Bool) (l : L) : Bool :=
  had l && P.any fun x => decide (x.1 = l) && opWait x.2

omit [DecidableEq Q] in
theorem isHAt_of_mem {P : List (L × Op Q)} (hP : (P.map Prod.fst).Nodup) (had : L → Bool)
    {l : L} {op : Op Q} (hx : (l, op) ∈ P) : isHAt P had l = (had l && opWait op) := by
  unfold isHAt
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨y, hy, hyl, hw⟩
    have : y = (l, op) := by
      have := List.inj_on_of_nodup_map hP hy hx hyl
      exact this
    rw [this] at hw
    exact hw
  · intro hw
    exact ⟨(l, op), hx, rfl, hw⟩

variable (P : List (L × Op Q)) (had : L → Bool)

/-- **The Hadamard flags of `FT(C)`**: the transversal locations of the wait gadget of every
Hadamard gate of `C`. -/
def ftHad : Site P → Bool
  | Sum.inr ⟨l, Sum.inr (false, _)⟩ => isHAt P had l
  | _ => false

/-- **The decoder of `FT(C)` through the block of a location**: the trackers of the two pictures
(`CSSTower.trStep`, reading the records `rX` and `rZ`); at a Hadamard gate the tracked frames of
the block are exchanged before the EC gadgets. -/
def trStepH (β : L → Bool) (o : Bool) (rX rZ : Site P → Bool) (t : TrSt Q L × TrSt Q L)
    (x : L × Op Q) : TrSt Q L × TrSt Q L :=
  match x.2 with
  | .wait q =>
    if had x.1 then
      (trEcs P o x.1 rX ⟨Function.update t.1.est q (t.2.est q), t.1.reg⟩ [q],
        trEcs P (!o) x.1 rZ ⟨Function.update t.2.est q (t.1.est q), t.2.reg⟩ [q])
    else (trStep P β o rX t.1 x, trStep P (fun l => !β l) (!o) rZ t.2 x)
  | _ => (trStep P β o rX t.1 x, trStep P (fun l => !β l) (!o) rZ t.2 x)

/-- **The decoder of `FT(C)`** along a list of locations, from the trackers `t`. -/
def trackH (β : L → Bool) (o : Bool) (rX rZ : Site P → Bool) (xs : List (L × Op Q))
    (t : TrSt Q L × TrSt Q L) : TrSt Q L × TrSt Q L :=
  xs.foldl (trStepH P had β o rX rZ) t

/-- The decoded record of `C`: the `Z` measurements from the X picture, the `X` measurements from
the Z picture. -/
def decRec (β : L → Bool) (o : Bool) (r : Site P → Bool) (l : L) : Bool :=
  if β l then (trackH P had β o r r P (⟨0, 0⟩, ⟨0, 0⟩)).2.reg l
  else (trackH P had β o r r P (⟨0, 0⟩, ⟨0, 0⟩)).1.reg l

end FTDef

variable {Out : Type}

/-- **The fault-tolerant simulation `FT(C)` of a circuit with Hadamard gates by the Steane code**
(Gottesman, Definition 10.6): the CSS simulation `CSSTower.ft` with the transversal Hadamard
`H̄ = H^⊗7` as the gadget of a Hadamard gate, and the decoder `trackH`. -/
noncomputable def ft (C : Circuit Out) : Circuit Out where
  toCircuit := { CSSTower.ft false C.toCircuit with
    readout := fun r => C.readout (decRec C.prog C.had C.basis false r) }
  had := ftHad C.prog C.had

theorem ft_prog (C : Circuit Out) : (ft C).prog = ftProg C.prog := rfl

theorem ft_basis (C : Circuit Out) : (ft C).basis = ftBasis C.prog C.basis false := rfl

theorem ft_had (C : Circuit Out) : (ft C).had = ftHad C.prog C.had := rfl

theorem ft_readout (C : Circuit Out) (r : (ft C).L → Bool) :
    (ft C).readout r = C.readout (decRec C.prog C.had C.basis false r) := rfl

/-- **The size of `FT(C)`**: at most 450 locations per location of `C`. -/
theorem card_ft_le (C : Circuit Out) : Fintype.card (ft C).L ≤ 450 * Fintype.card C.L :=
  CSSTower.card_ft_le false C.toCircuit

/-! ### Lifts -/

section Lift

variable {Q L : Type} [Fintype Q] [DecidableEq Q] [Fintype L] [DecidableEq L]
  {P : List (L × Op Q)}

/-- **A signed Pauli operator of `FT(C)` lifting one of `C`**: the same sign, on every data block
Hamming codewords whose parities are the bits of the operator of `C`, nothing on the ancillas. -/
def LiftS (w : HV Q) (x : HV (FQ P)) : Prop :=
  x.1 = w.1 ∧
  (∀ q, syn (getU x (Sum.inl q)) = 0 ∧ par (getU x (Sum.inl q)) = w.2.1 q ∧
    syn (getV x (Sum.inl q)) = 0 ∧ par (getV x (Sum.inl q)) = w.2.2 q) ∧
  ∀ b i, x.2.1 (Sum.inr b, i) = false ∧ x.2.2 (Sum.inr b, i) = false

/-- A lift of an operator or of zero. -/
def Lift : HW Q → HW (FQ P) → Prop
  | none, none => True
  | some w, some x => LiftS w x
  | _, _ => False

variable (P) in
/-- **The admissible characters on the EC gadget of `k`**: simplex codewords on the transversal
measurements, Hamming codewords on the comparisons of the ancillas. -/
def AdmEC (c : Site P → Bool) (k : Lnk P) : Prop :=
  Exact (hRec (es P k false) c) 0 ∧ Exact (hRec (es P k true) c) 0 ∧
    ∀ h j, syn (pRec (es P k h) c j) = 0

theorem exact_syn {x : W7} (h : Exact x 0) : syn x = 0 := h.1

theorem lift_ec (β had : L → Bool) (c : Site P → Bool) (k : Lnk P) (hc : AdmEC P c k)
    (w : HV Q) (x : HV (FQ P)) (hx : LiftS w x) :
    ∃ x', hback (ftBasis P β false) (ftHad P had) c 0 (ecProg P k) (some x) = some x' ∧
      LiftS w x' ∧ ∀ q', q' ≠ k.val.2 →
        getU x' (Sum.inl q') = getU x (Sum.inl q') ∧
          getV x' (Sum.inl q') = getV x (Sum.inl q') := by
  obtain ⟨s, u, v⟩ := x
  obtain ⟨hs, hd, ha⟩ := hx
  simp only [getU_mk, getV_mk] at hd ha hs
  obtain ⟨e0, e1, ec⟩ := hc
  unfold hRec at e0 e1
  set q := k.val.2
  have hdq : ∀ c', (Sum.inl q : BN Q L (Lnk P)) ≠ eb k true c' := fun c' h => by simp [eb] at h
  have hdq' : ∀ c', (Sum.inl q : BN Q L (Lnk P)) ≠ eb k false c' := fun c' h => by simp [eb] at h
  rw [ecProg, hback_append]
  have h1 := hback_hList false true (Sum.inl q) (eb k true) (eb_injective k true) hdq
    (es P k true) (ftBasis P β false) (ftHad P had) c (fun g => rfl) (fun j => ec true j) s u v
    (fun c' i => (ha _ i).1) (fun c' i => (ha _ i).2)
  rw [show gProg (es P k true) (ecOp q k true) = hList (Sum.inl q) (eb k true)
    (eb_injective k true) hdq (es P k true) from rfl, h1]
  simp only [↓reduceIte]
  have hV := hd q
  rw [ite_of_pos ⟨e1, hV.2.2.1⟩]
  set u' := setW u (Sum.inl q) (fun i => u (Sum.inl q, i) + c (es P k true (Sum.inr (true, i))))
  have hu' : ∀ c' i, u' (eb k false c', i) = false := fun c' i => by
    simp only [u']; rw [setW_other _ (fun h => by simp [eb] at h)]; exact (ha _ i).1
  have h0 := hback_hList true false (Sum.inl q) (eb k false) (eb_injective k false) hdq'
    (es P k false) (ftBasis P β false) (ftHad P had) c (fun g => rfl) (fun j => ec false j) s u'
    v hu' (fun c' i => (ha _ i).2)
  rw [show gProg (es P k false) (ecOp q k false) = hList (Sum.inl q) (eb k false)
    (eb_injective k false) hdq' (es P k false) from rfl, h0]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hU : syn (fun i => u' (Sum.inl q, i)) = 0 := by
    simp only [u', setW_same]
    exact (syn_add _ _).trans (by rw [(hd q).1, e1.1, add_zero])
  rw [ite_of_pos ⟨hU, e0⟩]
  have hne : ∀ b : (L × Fin 3) ⊕ (Lnk P × Bool × Fin 3), (Sum.inr b : BN Q L (Lnk P)) ≠
      Sum.inl q := fun b h => by simp at h
  refine ⟨_, rfl, ⟨hs, fun q' => ?_, fun b i => ?_⟩, fun q' hq' => ?_⟩
  · by_cases hq : q' = q
    · subst hq
      simp only [getU_mk, getV_mk, u', setW_same]
      obtain ⟨d1, d2, d3, d4⟩ := hd k.val.2
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [show (fun i => u (Sum.inl k.val.2, i) + c (es P k true (Sum.inr (true, i)))) =
          (fun i => u (Sum.inl k.val.2, i)) + (fun i => c (es P k true (Sum.inr (true, i))))
          from rfl, syn_add, d1, e1.1, add_zero]
      · rw [show (fun i => u (Sum.inl k.val.2, i) + c (es P k true (Sum.inr (true, i)))) =
          (fun i => u (Sum.inl k.val.2, i)) + (fun i => c (es P k true (Sum.inr (true, i))))
          from rfl, par_add, d2, e1.2, add_zero]
      · rw [show (fun i => v (Sum.inl k.val.2, i) + c (es P k false (Sum.inr (true, i)))) =
          (fun i => v (Sum.inl k.val.2, i)) + (fun i => c (es P k false (Sum.inr (true, i))))
          from rfl, syn_add, d3, e0.1, add_zero]
      · rw [show (fun i => v (Sum.inl k.val.2, i) + c (es P k false (Sum.inr (true, i)))) =
          (fun i => v (Sum.inl k.val.2, i)) + (fun i => c (es P k false (Sum.inr (true, i))))
          from rfl, par_add, d4, e0.2, add_zero]
    · have hq2 : (Sum.inl q' : BN Q L (Lnk P)) ≠ Sum.inl q := fun h => hq (Sum.inl_injective h)
      simp only [getU_mk, getV_mk, u', setW_other _ hq2]
      exact hd q'
  · simp only [u', setW_other _ (hne b)]
    exact ha b i
  · have hq2 : (Sum.inl q' : BN Q L (Lnk P)) ≠ Sum.inl q := fun h => hq' (Sum.inl_injective h)
    simp only [getU_mk, getV_mk, u', setW_other _ hq2, and_self]

theorem lift_ecs (β had : L → Bool) (c : Site P → Bool) (hc : ∀ k, AdmEC P c k) (l : L)
    (w : HV Q) : ∀ (qs : List Q) (x : HV (FQ P)), LiftS w x →
      ∃ x', hback (ftBasis P β false) (ftHad P had) c 0 (ecsOf P l qs) (some x) = some x' ∧
        LiftS w x' ∧ ∀ q', q' ∉ qs →
          getU x' (Sum.inl q') = getU x (Sum.inl q') ∧ getV x' (Sum.inl q') = getV x (Sum.inl q')
  | [], x, hx => ⟨x, rfl, hx, fun _ _ => ⟨rfl, rfl⟩⟩
  | q :: qs, x, hx => by
    obtain ⟨x₁, e₁, l₁, d₁⟩ := lift_ecs β had c hc l w qs x hx
    have hsplit : ecsOf P l (q :: qs) = (if h : BitTower.IsLink (skel P) (l, q) then
        ecProg P ⟨(l, q), h⟩ else []) ++ ecsOf P l qs := by
      simp [ecsOf, List.flatMap_cons]
    rw [hsplit, hback_append, e₁]
    by_cases hk : BitTower.IsLink (skel P) (l, q)
    · rw [dite_eq_left hk]
      obtain ⟨x₂, e₂, l₂, d₂⟩ := lift_ec β had c ⟨(l, q), hk⟩ (hc _) w x₁ l₁
      refine ⟨x₂, e₂, l₂, fun q' hq' => ?_⟩
      simp only [List.mem_cons, not_or] at hq'
      obtain ⟨a1, a2⟩ := d₂ q' hq'.1
      obtain ⟨b1, b2⟩ := d₁ q' hq'.2
      exact ⟨a1.trans b1, a2.trans b2⟩
    · rw [dite_eq_right hk]
      refine ⟨x₁, rfl, l₁, fun q' hq' => ?_⟩
      simp only [List.mem_cons, not_or] at hq'
      exact d₁ q' hq'.2

variable (P) in
/-- **The admissible characters on the gadget of `l`**: Hamming codewords on its transversal
measurement and on the comparisons of its ancilla. -/
def AdmG (c : Site P → Bool) (l : L) : Prop :=
  syn (hRec (gs P l) c) = 0 ∧ ∀ j, syn (pRec (gs P l) c j) = 0

variable (P) in
/-- **The decoded character**: the parity of the word of the transversal measurement of the
gadget of every location. -/
def aOf (c : Site P → Bool) (l : L) : Bool :=
  par (hRec (gs P l) c)

/-- **The dot product of two Hamming codewords is the product of their parities** (the
transversal Hadamard has the sign of the logical one). -/
theorem ham_dot : ∀ x z : W7, syn x = 0 → syn z = 0 → x ⬝ᵥ z = par x * par z := by
  decide +kernel

theorem okX_false_iff {x : W7} (hx : syn x = 0) : okX false x ↔ par x = false :=
  ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩

theorem okZ_true_iff {x : W7} (hx : syn x = 0) : okZ true x ↔ par x = false :=
  ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩

omit [Fintype Q] [Fintype L] in
theorem ftHad_false (had : L → Bool) (l : L) (i : Fin 7) :
    ftHad P had (gs P l (Sum.inr (false, i))) = isHAt P had l := rfl

theorem hback_idle (β had : L → Bool) (a : Site P → Bool) (l : L) (b : Bool)
    (hb : b = true ∨ isHAt P had l = false) (W : HW (FQ P)) :
    hback (ftBasis P β false) (ftHad P had) a 0 (idleW l b) W = W := by
  refine hback_waits _ _ _ _ (fun x hx => ?_) (fun x hx => ?_) W
  · obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
    exact ⟨_, rfl⟩
  · obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
    rcases hb with rfl | hb
    · rfl
    · cases b
      · exact hb
      · rfl

theorem hback_dummy (β had : L → Bool) (a : Site P → Bool) (l : L) (W : HW (FQ P)) :
    hback (ftBasis P β false) (ftHad P had) a 0
      (pLabels.map fun p => (gs P l (Sum.inl p), .wait (idle l))) W = W := by
  refine hback_waits _ _ _ _ (fun x hx => ?_) (fun x hx => ?_) W
  · obtain ⟨p, -, rfl⟩ := List.mem_map.mp hx
    exact ⟨_, rfl⟩
  · obtain ⟨p, -, rfl⟩ := List.mem_map.mp hx
    rfl

omit [Fintype Q] [Fintype L] [DecidableEq L] in
theorem st3_word_off {B : Type} [DecidableEq B] {blk : Fin 3 → B} {b : B} (h : ∀ c, b ≠ blk c)
    (u₀ : B × Fin 7 → Bool) (a : Fin 3 → W7) :
    (fun i => st3 blk u₀ a (b, i)) = fun i => u₀ (b, i) :=
  funext fun i => st3_off (p := (b, i)) u₀ a h

omit [Fintype Q] [Fintype L] in
theorem prepBlk_ne (q q' : Q) (l : L) (h : q' ≠ q) (c : Fin 3) :
    (Sum.inl q' : BN Q L (Lnk P)) ≠ prepBlk q l c := by
  fin_cases c <;> simp [prepBlk, gb, h]

/-- **The preparation gadget lifts the preparation.** -/
theorem lift_prep (β had : L → Bool) (c : Site P → Bool) (l : L) (q : Q)
    (hH : isHAt P had l = false) (hc : AdmG P c l) (w : HV Q) (x : HV (FQ P)) (hx : LiftS w x) :
    Lift (hbase (β l) (had l) (aOf P c l) (.prep q) w)
      (hback (ftBasis P β false) (ftHad P had) c 0 (gadProg P l (.prep q)) (some x)) ∧
    ∀ y, hback (ftBasis P β false) (ftHad P had) c 0 (gadProg P l (.prep q)) (some x) = some y →
      (getU y (Sum.inl q) = 0 ∧ getV y (Sum.inl q) = 0) ∧
      ∀ q', q' ≠ q → getU y (Sum.inl q') = getU x (Sum.inl q') ∧
        getV y (Sum.inl q') = getV x (Sum.inl q') := by
  obtain ⟨s, u, v⟩ := x
  obtain ⟨hs, hd, ha⟩ := hx
  simp only [getU_mk, getV_mk] at hd ha hs
  set blk : Fin 3 → BN Q L (Lnk P) := prepBlk q l
  have hblk : Function.Injective blk := prepBlk_injective q l
  rw [gadProg_prep, hback_append, hback_append, hback_idle β had c l true (Or.inl rfl),
    hback_idle β had c l false (Or.inr hH)]
  have e : (some (s, u, v) : HW (FQ P)) =
      pst blk s u v (fun c i => u (blk c, i)) (fun c i => v (blk c, i)) := by
    rw [pst, st3_eq hblk, st3_eq hblk]
  have hb1 : blk 1 = Sum.inr (Sum.inl (l, 1)) := rfl
  have hb2 : blk 2 = Sum.inr (Sum.inl (l, 2)) := rfl
  rw [e, hback_pList (β l) blk hblk (gs P l ∘ Sum.inl) _ _ c (fun p => rfl) (fun j => hc.2 j)
    s u v _ _ (funext fun i => by simp only [hb1]; exact (ha _ i).1)
    (funext fun i => by simp only [hb2]; exact (ha _ i).1)
    (funext fun i => by simp only [hb1]; exact (ha _ i).2)
    (funext fun i => by simp only [hb2]; exact (ha _ i).2)]
  have hb0 : blk 0 = Sum.inl q := rfl
  simp only [hb0]
  obtain ⟨d1, d2, d3, d4⟩ := hd q
  have hlift : ∀ s' (u' v' : Q → Bool), s' = s → u' q = false → v' q = false →
      (∀ q'', q'' ≠ q → u' q'' = w.2.1 q'' ∧ v' q'' = w.2.2 q'') →
      LiftS (s', u', v') ((s, st3 blk u 0, st3 blk v 0) : HV (FQ P)) := by
    intro s' u' v' hs' hu hv hother
    refine ⟨hs'.symm, fun q'' => ?_, fun b i => ?_⟩
    · by_cases hq : q'' = q
      · subst hq
        simp only [getU_mk, getV_mk, ← hb0, st3_words hblk]
        exact ⟨syn_zero, by rw [hu]; rfl, syn_zero, by rw [hv]; rfl⟩
      · have hne' : ∀ c, (Sum.inl q'' : BN Q L (Lnk P)) ≠ blk c := prepBlk_ne q q'' l hq
        rw [getU_mk, getV_mk, st3_word_off hne', st3_word_off hne']
        obtain ⟨o1, o2⟩ := hother q'' hq
        exact ⟨(hd q'').1, (hd q'').2.1.trans o1.symm, (hd q'').2.2.1,
          (hd q'').2.2.2.trans o2.symm⟩
    · by_cases hb : ∃ c', (Sum.inr b : BN Q L (Lnk P)) = blk c'
      · obtain ⟨c', hc'⟩ := hb
        simp only
        rw [hc', st3_blk hblk, st3_blk hblk]
        exact ⟨rfl, rfl⟩
      · push Not at hb
        simp only
        rw [st3_off (p := (Sum.inr b, i)) _ _ hb, st3_off (p := (Sum.inr b, i)) _ _ hb]
        exact ha b i
  have hloc : ∀ q', q' ≠ q →
      (fun i => st3 blk u 0 (Sum.inl q', i)) = (fun i => u (Sum.inl q', i)) ∧
      (fun i => st3 blk v 0 (Sum.inl q', i)) = (fun i => v (Sum.inl q', i)) := fun q' hq =>
    ⟨st3_word_off (prepBlk_ne q q' l hq) _ _, st3_word_off (prepBlk_ne q q' l hq) _ _⟩
  cases hβ : β l
  · simp only [hbase, Bool.false_eq_true, ↓reduceIte]
    by_cases hu : w.2.1 q = true
    · have : ¬ (okX false (fun i => u (Sum.inl q, i)) ∧ okZ false (fun i => v (Sum.inl q, i))) :=
        fun h => by rw [(okX_false_iff d1).mp h.1] at d2; rw [← d2] at hu; cases hu
      rw [ite_of_neg this, ite_of_pos hu]
      exact ⟨trivial, fun y hy => by cases hy⟩
    · have : okX false (fun i => u (Sum.inl q, i)) ∧ okZ false (fun i => v (Sum.inl q, i)) :=
        ⟨(okX_false_iff d1).mpr (by rw [d2]; simpa using hu), d3⟩
      rw [ite_of_pos this, ite_of_neg hu]
      refine ⟨hlift _ _ _ hs.symm (by simpa using hu) (by simp) fun q'' hq => ⟨rfl, by
        simp [Function.update_of_ne hq]⟩, fun y hy => ?_⟩
      cases hy
      exact ⟨⟨st3_words hblk u 0 0, st3_words hblk v 0 0⟩, hloc⟩
  · simp only [hbase, ↓reduceIte]
    by_cases hv : w.2.2 q = true
    · have : ¬ (okX true (fun i => u (Sum.inl q, i)) ∧ okZ true (fun i => v (Sum.inl q, i))) :=
        fun h => by rw [(okZ_true_iff d3).mp h.2] at d4; rw [← d4] at hv; cases hv
      rw [ite_of_neg this, ite_of_pos hv]
      exact ⟨trivial, fun y hy => by cases hy⟩
    · have : okX true (fun i => u (Sum.inl q, i)) ∧ okZ true (fun i => v (Sum.inl q, i)) :=
        ⟨d1, (okZ_true_iff d3).mpr (by rw [d4]; simpa using hv)⟩
      rw [ite_of_pos this, ite_of_neg hv]
      refine ⟨hlift _ _ _ hs.symm (by simp) (by simpa using hv) fun q'' hq => ⟨by
        simp [Function.update_of_ne hq], rfl⟩, fun y hy => ?_⟩
      cases hy
      exact ⟨⟨st3_words hblk u 0 0, st3_words hblk v 0 0⟩, hloc⟩

omit [Fintype Q] [Fintype L] in
theorem inl_ne_inl {q q' : Q} (h : q ≠ q') : (Sum.inl q : BN Q L (Lnk P)) ≠ Sum.inl q' :=
  fun he => h (Sum.inl_injective he)

omit [Fintype Q] [Fintype L] in
theorem inr_ne_inl (b : (L × Fin 3) ⊕ (Lnk P × Bool × Fin 3)) (q : Q) :
    (Sum.inr b : BN Q L (Lnk P)) ≠ Sum.inl q := fun he => by cases he

/-- **The transversal `CNOT` lifts the `CNOT`.** -/
theorem lift_cnot (β had : L → Bool) (c : Site P → Bool) (l : L) (a a' : Q) (h : a ≠ a')
    (w : HV Q) (x : HV (FQ P)) (hx : LiftS w x) :
    Lift (hbase (β l) (had l) (aOf P c l) (.cnot a a' h) w)
      (hback (ftBasis P β false) (ftHad P had) c 0 (gadProg P l (.cnot a a' h)) (some x)) ∧
    ∀ y, hback (ftBasis P β false) (ftHad P had) c 0 (gadProg P l (.cnot a a' h)) (some x) =
      some y → ∀ q', q' ≠ a → q' ≠ a' → getU y (Sum.inl q') = getU x (Sum.inl q') ∧
        getV y (Sum.inl q') = getV x (Sum.inl q') := by
  obtain ⟨s, u, v⟩ := x
  obtain ⟨hs, hd, ha⟩ := hx
  simp only [getU_mk, getV_mk] at hd ha hs
  have hne : (Sum.inl a : BN Q L (Lnk P)) ≠ Sum.inl a' := inl_ne_inl h
  rw [gadProg_cnot, hback_append, hback_append, hback_idle β had c l true (Or.inl rfl),
    hback_tcnot (β l) (Sum.inl a) (Sum.inl a') hne _ _ _ c (fun i => rfl), hback_dummy]
  obtain ⟨da1, da2, da3, da4⟩ := hd a
  obtain ⟨dc1, dc2, dc3, dc4⟩ := hd a'
  cases hβ : β l
  · simp only [hbase, Bool.false_eq_true, ↓reduceIte]
    refine ⟨⟨hs, fun q => ?_, fun b i => ?_⟩, fun y hy q' h1 h2 => ?_⟩
    · by_cases hq : q = a'
      · subst hq
        simp only [getU_mk, getV_mk, setW_same, setW_other _ (inl_ne_inl (Ne.symm h)),
          Function.update_self, Function.update_of_ne (Ne.symm h)]
        refine ⟨?_, ?_, dc3, dc4⟩
        · rw [show (fun i => u (Sum.inl q, i) + u (Sum.inl a, i)) =
            (fun i => u (Sum.inl q, i)) + (fun i => u (Sum.inl a, i)) from rfl, syn_add, dc1,
            da1, add_zero]
        · rw [show (fun i => u (Sum.inl q, i) + u (Sum.inl a, i)) =
            (fun i => u (Sum.inl q, i)) + (fun i => u (Sum.inl a, i)) from rfl, par_add, dc2, da2]
      · by_cases hqa : q = a
        · subst hqa
          simp only [getU_mk, getV_mk, setW_same, setW_other _ hne, Function.update_self,
            Function.update_of_ne hq]
          refine ⟨da1, da2, ?_, ?_⟩
          · rw [show (fun i => v (Sum.inl q, i) + v (Sum.inl a', i)) =
              (fun i => v (Sum.inl q, i)) + (fun i => v (Sum.inl a', i)) from rfl, syn_add, da3,
              dc3, add_zero]
          · rw [show (fun i => v (Sum.inl q, i) + v (Sum.inl a', i)) =
              (fun i => v (Sum.inl q, i)) + (fun i => v (Sum.inl a', i)) from rfl, par_add, da4,
              dc4]
        · simp only [getU_mk, getV_mk, setW_other _ (inl_ne_inl hq),
            setW_other _ (inl_ne_inl hqa), Function.update_of_ne hq, Function.update_of_ne hqa]
          exact hd q
    · simp only [setW_other _ (inr_ne_inl b _)]
      exact ha b i
    · cases hy
      simp only [getU_mk, getV_mk, setW_other _ (inl_ne_inl h1), setW_other _ (inl_ne_inl h2),
        and_self]
  · simp only [hbase, ↓reduceIte]
    refine ⟨⟨hs, fun q => ?_, fun b i => ?_⟩, fun y hy q' h1 h2 => ?_⟩
    · by_cases hqa : q = a
      · subst hqa
        simp only [getU_mk, getV_mk, setW_same, setW_other _ hne, Function.update_self,
          Function.update_of_ne h]
        refine ⟨?_, ?_, da3, da4⟩
        · rw [show (fun i => u (Sum.inl q, i) + u (Sum.inl a', i)) =
            (fun i => u (Sum.inl q, i)) + (fun i => u (Sum.inl a', i)) from rfl, syn_add, da1,
            dc1, add_zero]
        · rw [show (fun i => u (Sum.inl q, i) + u (Sum.inl a', i)) =
            (fun i => u (Sum.inl q, i)) + (fun i => u (Sum.inl a', i)) from rfl, par_add, da2,
            dc2]
      · by_cases hq : q = a'
        · subst hq
          simp only [getU_mk, getV_mk, setW_same, setW_other _ (inl_ne_inl (Ne.symm h)),
            Function.update_self, Function.update_of_ne (Ne.symm h)]
          refine ⟨dc1, dc2, ?_, ?_⟩
          · rw [show (fun i => v (Sum.inl q, i) + v (Sum.inl a, i)) =
              (fun i => v (Sum.inl q, i)) + (fun i => v (Sum.inl a, i)) from rfl, syn_add, dc3,
              da3, add_zero]
          · rw [show (fun i => v (Sum.inl q, i) + v (Sum.inl a, i)) =
              (fun i => v (Sum.inl q, i)) + (fun i => v (Sum.inl a, i)) from rfl, par_add, dc4,
              da4]
        · simp only [getU_mk, getV_mk, setW_other _ (inl_ne_inl hq),
            setW_other _ (inl_ne_inl hqa), Function.update_of_ne hq, Function.update_of_ne hqa]
          exact hd q
    · simp only [setW_other _ (inr_ne_inl b _)]
      exact ha b i
    · cases hy
      simp only [getU_mk, getV_mk, setW_other _ (inl_ne_inl h1), setW_other _ (inl_ne_inl h2),
        and_self]

/-- **The coupling gadget lifts the measurement**, with the decoded character. -/
theorem lift_meas (β had : L → Bool) (c : Site P → Bool) (l : L) (q : Q) (hc : AdmG P c l)
    (w : HV Q) (x : HV (FQ P)) (hx : LiftS w x) :
    Lift (hbase (β l) (had l) (aOf P c l) (.meas q) w)
      (hback (ftBasis P β false) (ftHad P had) c 0 (gadProg P l (.meas q)) (some x)) ∧
    ∀ y, hback (ftBasis P β false) (ftHad P had) c 0 (gadProg P l (.meas q)) (some x) = some y →
      ∀ q', q' ≠ q → getU y (Sum.inl q') = getU x (Sum.inl q') ∧
        getV y (Sum.inl q') = getV x (Sum.inl q') := by
  obtain ⟨s, u, v⟩ := x
  obtain ⟨hs, hd, ha⟩ := hx
  simp only [getU_mk, getV_mk] at hd ha hs
  obtain ⟨d1, d2, d3, d4⟩ := hd q
  have hwS : syn (fun i => c (gs P l (Sum.inr (true, i)))) = 0 := hc.1
  have hwP : par (fun i => c (gs P l (Sum.inr (true, i)))) = aOf P c l := rfl
  have hd' : ∀ c', (Sum.inl q : BN Q L (Lnk P)) ≠ gb l c' := fun c' h => by simp [gb] at h
  rw [gadProg_meas]
  cases hβ : β l
  · rw [hback_hList false false (Sum.inl q) (gb l) (gb_injective l) hd' (gs P l) _ _ c
      (fun g => by change hBasis (β l) (β l) g = _; rw [hβ]) (fun j => hc.2 j) s u v
      (fun c' i => (ha _ i).1) (fun c' i => (ha _ i).2)]
    simp only [hbase, Bool.false_eq_true, ↓reduceIte]
    by_cases hu : w.2.1 q = true
    · have : ¬ (okX false (fun i => u (Sum.inl q, i)) ∧
          okZ false (fun i => c (gs P l (Sum.inr (true, i))))) :=
        fun h => by rw [(okX_false_iff d1).mp h.1] at d2; rw [← d2] at hu; cases hu
      rw [ite_of_neg this, ite_of_pos hu]
      exact ⟨trivial, fun y hy => by cases hy⟩
    · have hok : okX false (fun i => u (Sum.inl q, i)) ∧
          okZ false (fun i => c (gs P l (Sum.inr (true, i)))) :=
        ⟨(okX_false_iff d1).mpr (by rw [d2]; simpa using hu), hwS⟩
      rw [ite_of_pos hok, ite_of_neg hu]
      refine ⟨⟨hs, fun q'' => ?_, fun b i => ?_⟩, fun y hy q' hq' => ?_⟩
      · by_cases hq : q'' = q
        · subst hq
          simp only [getU_mk, getV_mk, setW_same, Function.update_self]
          refine ⟨d1, d2, ?_, ?_⟩
          · rw [show (fun i => v (Sum.inl q'', i) + c (gs P l (Sum.inr (true, i)))) =
              (fun i => v (Sum.inl q'', i)) + (fun i => c (gs P l (Sum.inr (true, i)))) from rfl,
              syn_add, d3, hwS, add_zero]
          · rw [show (fun i => v (Sum.inl q'', i) + c (gs P l (Sum.inr (true, i)))) =
              (fun i => v (Sum.inl q'', i)) + (fun i => c (gs P l (Sum.inr (true, i)))) from rfl,
              par_add, d4, hwP]
        · simp only [getU_mk, getV_mk, setW_other _ (inl_ne_inl hq), Function.update_of_ne hq]
          exact hd q''
      · simp only [setW_other _ (inr_ne_inl b _)]
        exact ha b i
      · cases hy
        simp only [getU_mk, getV_mk, setW_other _ (inl_ne_inl hq'), and_self]
  · rw [hback_hList true true (Sum.inl q) (gb l) (gb_injective l) hd' (gs P l) _ _ c
      (fun g => by change hBasis (β l) (β l) g = _; rw [hβ]) (fun j => hc.2 j) s u v
      (fun c' i => (ha _ i).1) (fun c' i => (ha _ i).2)]
    simp only [hbase, ↓reduceIte]
    by_cases hv : w.2.2 q = true
    · have : ¬ (okX true (fun i => c (gs P l (Sum.inr (true, i)))) ∧
          okZ true (fun i => v (Sum.inl q, i))) :=
        fun h => by rw [(okZ_true_iff d3).mp h.2] at d4; rw [← d4] at hv; cases hv
      rw [ite_of_neg this, ite_of_pos hv]
      exact ⟨trivial, fun y hy => by cases hy⟩
    · have hok : okX true (fun i => c (gs P l (Sum.inr (true, i)))) ∧
          okZ true (fun i => v (Sum.inl q, i)) :=
        ⟨hwS, (okZ_true_iff d3).mpr (by rw [d4]; simpa using hv)⟩
      rw [ite_of_pos hok, ite_of_neg hv]
      refine ⟨⟨hs, fun q'' => ?_, fun b i => ?_⟩, fun y hy q' hq' => ?_⟩
      · by_cases hq : q'' = q
        · subst hq
          simp only [getU_mk, getV_mk, setW_same, Function.update_self]
          refine ⟨?_, ?_, d3, d4⟩
          · rw [show (fun i => u (Sum.inl q'', i) + c (gs P l (Sum.inr (true, i)))) =
              (fun i => u (Sum.inl q'', i)) + (fun i => c (gs P l (Sum.inr (true, i)))) from rfl,
              syn_add, d1, hwS, add_zero]
          · rw [show (fun i => u (Sum.inl q'', i) + c (gs P l (Sum.inr (true, i)))) =
              (fun i => u (Sum.inl q'', i)) + (fun i => c (gs P l (Sum.inr (true, i)))) from rfl,
              par_add, d2, hwP]
        · simp only [getU_mk, getV_mk, setW_other _ (inl_ne_inl hq), Function.update_of_ne hq]
          exact hd q''
      · simp only [setW_other _ (inr_ne_inl b _)]
        exact ha b i
      · cases hy
        simp only [getU_mk, getV_mk, setW_other _ (inl_ne_inl hq'), and_self]

/-- **The transversal wait lifts the wait.** -/
theorem lift_wait (β had : L → Bool) (c : Site P → Bool) (l : L) (q : Q)
    (hH : isHAt P had l = false) (hh : had l = false) (w : HV Q) (x : HV (FQ P))
    (hx : LiftS w x) :
    Lift (hbase (β l) (had l) (aOf P c l) (.wait q) w)
      (hback (ftBasis P β false) (ftHad P had) c 0 (gadProg P l (.wait q)) (some x)) ∧
    hback (ftBasis P β false) (ftHad P had) c 0 (gadProg P l (.wait q)) (some x) = some x := by
  have e : hback (ftBasis P β false) (ftHad P had) c 0 (gadProg P l (.wait q)) (some x) =
      some x := by
    refine hback_waits _ _ _ _ (fun y hy => ?_) (fun y hy => ?_) _
    · obtain ⟨g, -, rfl⟩ := List.mem_map.mp hy
      rcases g with p | ⟨_ | _, i⟩ <;> exact ⟨_, rfl⟩
    · obtain ⟨g, -, rfl⟩ := List.mem_map.mp hy
      rcases g with p | ⟨_ | _, i⟩
      · rfl
      · exact hH
      · rfl
  rw [e, hh]
  exact ⟨hx, rfl⟩

/-- **The transversal Hadamard lifts the Hadamard gate**: the sign of the dot product of the
words is that of the product of their parities (`ham_dot`). -/
theorem lift_had (β had : L → Bool) (c : Site P → Bool) (l : L) (q : Q)
    (hH : isHAt P had l = true) (hh : had l = true) (w : HV Q) (x : HV (FQ P))
    (hx : LiftS w x) :
    Lift (hbase (β l) (had l) (aOf P c l) (.wait q) w)
      (hback (ftBasis P β false) (ftHad P had) c 0 (gadProg P l (.wait q)) (some x)) ∧
    ∀ y, hback (ftBasis P β false) (ftHad P had) c 0 (gadProg P l (.wait q)) (some x) = some y →
      ∀ q', q' ≠ q → getU y (Sum.inl q') = getU x (Sum.inl q') ∧
        getV y (Sum.inl q') = getV x (Sum.inl q') := by
  obtain ⟨s, u, v⟩ := x
  obtain ⟨hs, hd, ha⟩ := hx
  simp only [getU_mk, getV_mk] at hd ha hs
  obtain ⟨d1, d2, d3, d4⟩ := hd q
  rw [gadProg_wait, hback_append, hback_append, hback_idle β had c l true (Or.inl rfl),
    hback_thad (Sum.inl q) (fun i => gs P l (Sum.inr (false, i))) _ _ c (fun i => hH),
    hback_dummy, hh]
  simp only [hbase, ↓reduceIte]
  refine ⟨⟨?_, fun q'' => ?_, fun b i => ?_⟩, fun y hy q' hq' => ?_⟩
  · simp only
    rw [ham_dot _ _ d1 d3, d2, d4, hs]
    rfl
  · by_cases hq : q'' = q
    · subst hq
      simp only [getU_mk, getV_mk, setW_same, Function.update_self]
      exact ⟨d3, d4, d1, d2⟩
    · simp only [getU_mk, getV_mk, setW_other _ (inl_ne_inl hq), Function.update_of_ne hq]
      exact hd q''
  · simp only [setW_other _ (inr_ne_inl b _)]
    exact ha b i
  · cases hy
    simp only [getU_mk, getV_mk, setW_other _ (inl_ne_inl hq'), and_self]

variable (P) in
/-- **The admissible characters of `FT(C)`** (see the module docstring). -/
def Adm (c : Site P → Bool) : Prop :=
  (∀ l, AdmG P c l) ∧ ∀ k, AdmEC P c k

/-- **A block of `FT(C)` lifts its location**: the gadget and the EC gadgets of the outgoing links
change only the data blocks of the location. -/
theorem lift_block (hP : (P.map Prod.fst).Nodup) (β had : L → Bool) (c : Site P → Bool)
    (hc : Adm P c) {l : L} {op : Op Q} (hx : (l, op) ∈ P) (w : HV Q) (x : HV (FQ P))
    (hl : LiftS w x) :
    Lift (hbase (β l) (had l) (aOf P c l) op w)
      (hback (ftBasis P β false) (ftHad P had) c 0 (blockProg P (l, op)) (some x)) ∧
    ∀ y, hback (ftBasis P β false) (ftHad P had) c 0 (blockProg P (l, op)) (some x) = some y →
      ((∀ q, op = .prep q → getU y (Sum.inl q) = 0 ∧ getV y (Sum.inl q) = 0) ∧
      ∀ q', q' ∉ op.supp → getU y (Sum.inl q') = getU x (Sum.inl q') ∧
        getV y (Sum.inl q') = getV x (Sum.inl q')) := by
  obtain ⟨x₁, e₁, l₁, d₁⟩ := lift_ecs β had c hc.2 l w op.supp x hl
  rw [blockProg, hback_append, e₁]
  have hH := isHAt_of_mem hP had hx
  have comb : ∀ y : HV (FQ P), (∀ q', q' ∉ op.supp → getU y (Sum.inl q') = getU x₁ (Sum.inl q') ∧
      getV y (Sum.inl q') = getV x₁ (Sum.inl q')) → ∀ q', q' ∉ op.supp →
      getU y (Sum.inl q') = getU x (Sum.inl q') ∧ getV y (Sum.inl q') = getV x (Sum.inl q') :=
    fun y h q' hq' => ⟨(h q' hq').1.trans (d₁ q' hq').1, (h q' hq').2.trans (d₁ q' hq').2⟩
  cases op with
  | prep q =>
    obtain ⟨L1, L2⟩ := lift_prep β had c l q (by rw [hH]; simp [opWait]) (hc.1 l) w x₁ l₁
    refine ⟨L1, fun y hy => ⟨fun q₀ hq₀ => ?_, comb y fun q' hq' => (L2 y hy).2 q'
      (by simpa [Op.supp] using hq')⟩⟩
    cases hq₀
    exact (L2 y hy).1
  | cnot a a' h =>
    obtain ⟨L1, L2⟩ := lift_cnot β had c l a a' h w x₁ l₁
    refine ⟨L1, fun y hy => ⟨fun q₀ hq₀ => (by cases hq₀), comb y fun q' hq' => L2 y hy q'
      (fun he => hq' (by simp [Op.supp, he])) (fun he => hq' (by simp [Op.supp, he]))⟩⟩
  | meas q =>
    obtain ⟨L1, L2⟩ := lift_meas β had c l q (hc.1 l) w x₁ l₁
    exact ⟨L1, fun y hy => ⟨fun q₀ hq₀ => (by cases hq₀), comb y fun q' hq' => L2 y hy q'
      (by simpa [Op.supp] using hq')⟩⟩
  | wait q =>
    cases hh : had l
    · have hH' : isHAt P had l = false := by rw [hH, hh]; rfl
      obtain ⟨L1, L2⟩ := lift_wait β had c l q hH' hh w x₁ l₁
      rw [hh] at L1
      refine ⟨L1, fun y hy => ⟨fun q₀ hq₀ => (by cases hq₀), comb y fun q' _ => ?_⟩⟩
      rw [L2] at hy
      cases hy
      exact ⟨rfl, rfl⟩
    · have hH' : isHAt P had l = true := by rw [hH, hh]; rfl
      obtain ⟨L1, L2⟩ := lift_had β had c l q hH' hh w x₁ l₁
      rw [hh] at L1
      exact ⟨L1, fun y hy => ⟨fun q₀ hq₀ => (by cases hq₀), comb y fun q' hq' => L2 y hy q'
        (by simpa [Op.supp] using hq')⟩⟩

omit [Fintype Q] [Fintype L] in
theorem liftS_one : LiftS (P := P) ((false, 0, 0) : HV Q) (false, 0, 0) :=
  ⟨rfl, fun _ => ⟨syn_zero, rfl, syn_zero, rfl⟩, fun _ _ => ⟨rfl, rfl⟩⟩

/-- **The ideal simulation along a suffix of `C`**: the Heisenberg evolution of the identity
through the blocks of `FT(C)` of the locations of `rest` lifts that through `rest`, both vanish on
the qubits not prepared before `rest` (`CSSTower.PrepFirstS`). -/
theorem lift_suffix (hP : (P.map Prod.fst).Nodup) (β had : L → Bool) (c : Site P → Bool)
    (hc : Adm P c) : ∀ (rest pre : List (L × Op Q)) (S : Set Q), pre ++ rest = P →
      PrepFirstS S rest →
      Lift (hback β had (aOf P c) 0 rest (some (false, 0, 0)))
        (hback (ftBasis P β false) (ftHad P had) c 0 (rest.flatMap (blockProg P))
          (some (false, 0, 0))) ∧
      ZeroOut S (hback β had (aOf P c) 0 rest (some (false, 0, 0))) ∧
      ∀ y, hback (ftBasis P β false) (ftHad P had) c 0 (rest.flatMap (blockProg P))
          (some (false, 0, 0)) = some y → ∀ q, q ∉ S →
        getU y (Sum.inl q) = 0 ∧ getV y (Sum.inl q) = 0
  | [], _, _, _, _ => ⟨liftS_one, fun w hw q _ => by cases hw; exact ⟨rfl, rfl⟩,
      fun y hy q _ => by cases hy; exact ⟨rfl, rfl⟩⟩
  | (l, op) :: rest, pre, S, hpre, hS => by
    have hmem : (l, op) ∈ P := by rw [← hpre]; simp
    have hpre' : (pre ++ [(l, op)]) ++ rest = P := by simpa using hpre
    -- the prepared set after the location, and the conditions on its qubits
    obtain ⟨S', hS', hsub, hsupp, hnew⟩ : ∃ S' : Set Q, PrepFirstS S' rest ∧ S ⊆ S' ∧
        (∀ q ∈ op.supp, q ∈ S ∨ op = .prep q) ∧ ∀ q, q ∈ S' → q ∉ S → op = .prep q := by
      cases op with
      | prep q =>
        refine ⟨insert q S, hS, Set.subset_insert _ _, fun q' hq' => Or.inr ?_,
          fun q' h1 h2 => ?_⟩
        · simp only [Op.supp, List.mem_singleton] at hq'; rw [hq']
        · rcases h1 with rfl | h1
          · rfl
          · exact absurd h1 h2
      | cnot a b h =>
        obtain ⟨ha, hb, hS⟩ := hS
        refine ⟨S, hS, subset_rfl, fun q hq => Or.inl ?_, fun q h1 h2 => absurd h1 h2⟩
        simp only [Op.supp, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl
        · exact ha
        · exact hb
      | meas q =>
        obtain ⟨hq, hS⟩ := hS
        refine ⟨S, hS, subset_rfl, fun q' hq' => Or.inl ?_, fun q h1 h2 => absurd h1 h2⟩
        simp only [Op.supp, List.mem_singleton] at hq'; rw [hq']; exact hq
      | wait q =>
        obtain ⟨hq, hS⟩ := hS
        refine ⟨S, hS, subset_rfl, fun q' hq' => Or.inl ?_, fun q h1 h2 => absurd h1 h2⟩
        simp only [Op.supp, List.mem_singleton] at hq'; rw [hq']; exact hq
    obtain ⟨L1, Z1, D1⟩ := lift_suffix hP β had c hc rest (pre ++ [(l, op)]) S' hpre' hS'
    rw [hback_zero_cons, List.flatMap_cons, hback_append]
    cases hW : hback β had (aOf P c) 0 rest (some (false, 0, 0)) with
    | none =>
      rw [hW] at L1
      cases hV : hback (ftBasis P β false) (ftHad P had) c 0 (rest.flatMap (blockProg P))
        (some (false, 0, 0)) with
      | none =>
        rw [hback_none]
        refine ⟨trivial, fun w hw => ?_, fun y hy => ?_⟩
        · simp at hw
        · simp at hy
      | some x => rw [hV] at L1; exact L1.elim
    | some w =>
      rw [hW] at L1 Z1
      cases hV : hback (ftBasis P β false) (ftHad P had) c 0 (rest.flatMap (blockProg P))
        (some (false, 0, 0)) with
      | none => rw [hV] at L1; exact L1.elim
      | some x =>
        rw [hV] at L1 D1
        obtain ⟨B1, B2⟩ := lift_block hP β had c hc hmem w x L1
        refine ⟨B1, fun w' hw' q hq => ?_, fun y hy q hq => ?_⟩
        · rw [Option.bind_some] at hw'
          have hw'' : hstep (β l) (had l) (aOf P c l) op 0 w = some w' := by
            rw [hstep_zero]; exact hw'
          by_cases hqs : q ∈ op.supp
          · rcases hsupp q hqs with h | h
            · exact absurd h hq
            · subst h; exact hstep_prep_clear hw''
          · obtain ⟨e1, e2⟩ := hstep_local hw'' hqs
            have hqS' : q ∉ S' := fun h => hqs (by rw [hnew q h hq]; simp [Op.supp])
            obtain ⟨z1, z2⟩ := Z1 w rfl q hqS'
            exact ⟨e1.trans z1, e2.trans z2⟩
        · obtain ⟨B3, B4⟩ := B2 y hy
          by_cases hqs : q ∈ op.supp
          · rcases hsupp q hqs with h | h
            · exact absurd h hq
            · exact B3 q h
          · obtain ⟨e1, e2⟩ := B4 q hqs
            have hqS' : q ∉ S' := fun h => hqs (by rw [hnew q h hq]; simp [Op.supp])
            obtain ⟨z1, z2⟩ := D1 x rfl q hqS'
            exact ⟨e1.trans z1, e2.trans z2⟩

end Lift

/-! ### The ideal statistics of `FT(C)` -/

section Ideal

theorem hmatO_zero_zero {Q : Type} [Fintype Q] [DecidableEq Q] (W : HW Q) :
    hmatO W 0 0 = match W with
      | none => 0
      | some w => if w.2.1 = 0 then sg (bf w.1) else 0 := by
  rcases W with _ | ⟨s, u, v⟩
  · simp [hmatO]
  · simp only [hmatO, hmat, Matrix.smul_apply, pmat_apply, smul_eq_mul, zero_add, dotProduct_zero,
      sg_zero]
    by_cases hu : u = 0
    · subst hu; simp
    · have h0 : ¬ (0 : Q → F2) = toF u := fun h => hu (toF_injective (by rw [← h, toF_zero]))
      simp [h0, hu]

variable {Out : Type}

/-- **The ideal simulation in the Heisenberg picture**: for every admissible character `c` of the
records of `FT(C)`, the vacuum value of the Heisenberg evolution of the identity through `FT(C)`
is that through `C` with the decoded character `aOf c`, when every location of `C` acts on
prepared qubits. -/
theorem heis_ft (C : Circuit Out) (hC : PrepFirstS ∅ C.prog) (c : (ft C).L → Bool)
    (hc : Adm C.prog c) :
    hmatO ((ft C).heis 0 c) 0 0 = hmatO (C.heis 0 (aOf C.prog c)) 0 0 := by
  obtain ⟨L1, Z1, D1⟩ := lift_suffix C.nodup C.basis C.had c hc C.prog [] ∅ rfl hC
  change hmatO (hback (ftBasis C.prog C.basis false) (ftHad C.prog C.had) c 0
    (C.prog.flatMap (blockProg C.prog)) (some (false, 0, 0))) 0 0 = _
  rw [Circuit.heis, hmatO_zero_zero, hmatO_zero_zero]
  cases hW : hback C.basis C.had (aOf C.prog c) 0 C.prog (some (false, 0, 0)) with
  | none =>
    rw [hW] at L1
    cases hV : hback (ftBasis C.prog C.basis false) (ftHad C.prog C.had) c 0
      (C.prog.flatMap (blockProg C.prog)) (some (false, 0, 0)) with
    | none => rfl
    | some x => rw [hV] at L1; exact L1.elim
  | some w =>
    rw [hW] at L1 Z1
    cases hV : hback (ftBasis C.prog C.basis false) (ftHad C.prog C.had) c 0
      (C.prog.flatMap (blockProg C.prog)) (some (false, 0, 0)) with
    | none => rw [hV] at L1; exact L1.elim
    | some x =>
      rw [hV] at L1 D1
      obtain ⟨hs, -, ha⟩ := L1
      have hw : w.2.1 = 0 := funext fun q => (Z1 w rfl q (Set.notMem_empty q)).1
      have hx : x.2.1 = 0 := by
        funext p
        obtain ⟨b, i⟩ := p
        rcases b with q | b
        · exact congrFun (D1 x rfl q (Set.notMem_empty q)).1 i
        · exact (ha b i).1
      simp only [hw, hx, ↓reduceIte, hs]

/-- **The ideal statistics of `FT(C)`, decoded**: the Fourier transform of the ideal record
distribution of `FT(C)` at an admissible character is that of `C` at the decoded character. -/
theorem fhat_ft (C : Circuit Out) (hC : PrepFirstS ∅ C.prog) (c : (ft C).L → Bool)
    (hc : Adm C.prog c) :
    fhat ((ft C).recDist 0) c = fhat (C.recDist 0) (aOf C.prog c) := by
  apply Complex.ofReal_injective
  rw [(ft C).fourier_recDist, C.fourier_recDist]
  exact heis_ft C hC c hc

end Ideal

end HTower
