/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MeasurementFree.QuantumGadgets

/-!
# The measurement-free simulation `FT(C)` of a circuit with dephased classical gates

Gottesman's Section 15.3.1 asks for fault tolerance without measurements: syndromes are
computed coherently and corrections are applied by classical reversible gates acting on the
ancillas as classical bits. `FTQCLean.FT.MeasurementFree.QuantumModel` sets up a circuit class
closed under this construction (CSS locations and dephased two-bit classical gates `cg a c g`) and
`FTQCLean.FT.MeasurementFree.QuantumGadgets` its gadgets for the `[[9, 1, 3]]` Bacon–Shor code.
This file assembles them into the simulation `FT(C)` of an arbitrary circuit `C` of the class,
which is again a circuit of the class (`MFQ.ftM`), so that the simulation can be iterated
(`FTQCLean.FT.MeasurementFree.QuantumTowerThreshold`).

## `FT(C)`

The wiring is that of the CSS skeleton of `C` (`MFQ.sk`: a classical gate counts as a `CNOT` on
its two qubits). Every location `l` of `C` is replaced by a gadget with the 45 labels of the
classical-gate gadget (`CGL = Fin 3 × Fin 15`):

* a classical gate `cg a c g` by `MFQ.cgProg` (three lines, each computing `g` on the line
  parities of the two blocks with a dephased classical gate on two fresh ancillas);
* a CSS location by the gadget of `FTQCLean.FT.Tower.BaconShorTower` (cat-state preparation,
  parity measurement through ancillas, transversal `CNOT` and wait) on the labels `(ℓ, 0..4)`,
  padded by waits on an idle ancilla on the labels `(ℓ, 5..14)` (`MFQ.cssGad`).

Every link carries the 192-location measurement-free EC gadget `MFQ.ecM` (`MFQ.ecPm`); it has no
measurement, its corrections are applied by its coherent decoders, so `FT(C)` keeps no frame and
no classical decoder: its readout is the readout of `C` applied to the majorities of the three
records of every measurement gadget (`MFQ.mRecM`). The gadget of a location of basis `b` uses the
lines of direction `b xor o`, so that the Z picture of `FT(C)` is the X picture of the dual
orientation (`MFQ.ftB_dual`, `MFQ.ftProgM_dual`).

## Main definitions

* `MFQ.sk`, `MFQ.MLnk`, `MFQ.MSite`, `MFQ.MQ`: skeleton, links, locations and qubits of `FT(C)`.
* `MFQ.cssGad`, `MFQ.cgGad`, `MFQ.gadM`, `MFQ.ecPm`, `MFQ.blockM`, `MFQ.ftProgM`, `MFQ.ftB`.
* `MFQ.ftM`: `FT(C)` as a circuit of the class.

## Main statements

* `MFQ.exists_run_genM`: Lemma 14.5 along a circuit of the class, for any invariant.
* `MFQ.run_congr_tape`, `MFQ.run_r_of`, `MFQ.run_c_of`, `MFQ.exists_faultM`: runs of the class.
* `MFQ.ecM_c`: **the EC logs are `(0, 0)` on an exact input** (fault-free, codeword input: the
  coherent decoders see no syndrome).
* `MFQ.nodup_ftProgM`, `MFQ.mem_ftProgM`: the locations of `FT(C)` are its sites, each once.
* `MFQ.card_exRecM_le` (`A = 4 · 192 + 45 = 813`), `MFQ.card_ftM_le` (at most `429` locations
  per location of `C`).
* The placed gadgets: `MFQ.gadM_prep`, `MFQ.gadM_meas`, `MFQ.gadM_cnot`, `MFQ.gadM_wait`,
  `MFQ.cgGad_loc`, `MFQ.ecPm_x` (ECRP, ECCP and the logs), with their locality
  (`MFQ.gadM_bw_of_notMem`, `MFQ.gadM_rc_of_ne`, `MFQ.gadM_css_rc`, `MFQ.gadM_cg_rc`,
  `MFQ.ecPm_local`).

## Restrictions

As in `FTQCLean.FT.MeasurementFree.QuantumModel`: the semantics is the two-bit phase-space model
of the class (Pauli faults fixed per realization, uniform tape), not derived here from the
Hilbert-space model; the code is the `3 × 3` Bacon–Shor code with `t = 1`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.3.1 (pp. 286–289), Section 18.3, Definition 10.6; P. Aliferis, A. W. Cross,
Phys. Rev. Lett. 98, 220502 (2007).
-/

open Finset

set_option synthInstance.maxSize 4096

namespace MFQ

open CSSTower PhaseTower BSTower

/-! ### Kinds of locations -/

namespace MOp

variable {Q : Type}

/-- The location is a measurement. -/
def isMeas : MOp Q → Bool
  | css (.meas _) => true
  | _ => false

/-- The location is a classical gate. -/
def isCg : MOp Q → Bool
  | cg .. => true
  | css _ => false

theorem isMeas_map {Q₂ : Type} (ι : Q → Q₂) (hι : Function.Injective ι) (op : MOp Q) :
    (op.map ι hι).isMeas = op.isMeas := by
  cases op with
  | css op => cases op <;> rfl
  | cg => rfl

theorem isMeas_css_map {Q₂ : Type} (ι : Q → Q₂) (hι : Function.Injective ι) (op : Op Q) :
    (css (op.map ι hι)).isMeas = (css op).isMeas := by
  cases op <;> rfl

theorem isCg_map {Q₂ : Type} (ι : Q → Q₂) (hι : Function.Injective ι) (op : MOp Q) :
    (op.map ι hι).isCg = op.isCg := by
  cases op <;> rfl

end MOp

/-! ### Generic facts about runs of the class -/

section Gen

variable {Q L : Type} [DecidableEq Q] [DecidableEq L]

/-- **The CSS skeleton of a program**: a classical gate is replaced by a `CNOT` on its qubits
(`MOp.skelOp`). It carries the supports, hence the wiring. -/
def sk (P : List (L × MOp Q)) : List (L × Op Q) :=
  P.map fun x => (x.1, x.2.skelOp)

omit [DecidableEq Q] [DecidableEq L] in
@[simp]
theorem map_fst_sk (P : List (L × MOp Q)) : (sk P).map Prod.fst = P.map Prod.fst := by
  simp [sk, Function.comp_def]

omit [DecidableEq Q] [DecidableEq L] in
@[simp]
theorem sk_cons (x : L × MOp Q) (P : List (L × MOp Q)) :
    sk (x :: P) = (x.1, x.2.skelOp) :: sk P := rfl

omit [DecidableEq Q] [DecidableEq L] in
@[simp]
theorem sk_append (P P' : List (L × MOp Q)) : sk (P ++ P') = sk P ++ sk P' :=
  List.map_append ..

omit [DecidableEq Q] [DecidableEq L] in
theorem nodup_sk {P : List (L × MOp Q)} (hP : (P.map Prod.fst).Nodup) :
    ((sk P).map Prod.fst).Nodup := by
  rwa [map_fst_sk]

/-- A location writes the log only if it is a classical gate of basis `false`. -/
theorem step_c_eq (b : Bool) (l : L) (op : MOp Q) (f : PF) (w w' : Bool) (s : St Q L)
    (h : ∀ a c hac g, op = .cg a c hac g → b = true) : (step b l op f w w' s).c = s.c := by
  cases op with
  | css => rfl
  | cg a c hac g =>
    rw [h a c hac g rfl]
    rfl

/-- **A run without classical gate of basis `false`** does not write the log. -/
theorem run_c_eq {β : L → Bool} {P : List (L × MOp Q)} {F : L → PF} {ω : L × Bool → Bool}
    (h : ∀ x ∈ P, ∀ a c hac g, x.2 = .cg a c hac g → β x.1 = true) (s : St Q L) :
    (run β P F ω s).c = s.c := by
  induction P generalizing s with
  | nil => rfl
  | cons x P ih =>
    rw [run_cons, ih fun y hy => h y (List.mem_cons_of_mem _ hy)]
    exact step_c_eq _ _ _ _ _ _ _ (h x List.mem_cons_self)

/-- A location writes the record only if it is a measurement of basis `false`. -/
theorem step_r_eq (b : Bool) (l : L) (op : MOp Q) (f : PF) (w w' : Bool) (s : St Q L)
    (h : ∀ q, op = .css (.meas q) → b = true) : (step b l op f w w' s).r = s.r := by
  cases op with
  | css op =>
    cases op with
    | meas q =>
      rw [h q rfl]
      rfl
    | _ => cases b <;> rfl
  | cg a c hac g => cases b <;> rfl

/-- **A run without measurement of basis `false`** does not write the record. -/
theorem run_r_eq {β : L → Bool} {P : List (L × MOp Q)} {F : L → PF} {ω : L × Bool → Bool}
    (h : ∀ x ∈ P, ∀ q, x.2 = .css (.meas q) → β x.1 = true) (s : St Q L) :
    (run β P F ω s).r = s.r := by
  induction P generalizing s with
  | nil => rfl
  | cons x P ih =>
    rw [run_cons, ih fun y hy => h y (List.mem_cons_of_mem _ hy)]
    exact step_r_eq _ _ _ _ _ _ _ (h x List.mem_cons_self)

/-- A run writes the record at `l'` only by a measurement of basis `false` labelled `l'`. -/
theorem run_r_of {β : L → Bool} {P : List (L × MOp Q)} {F : L → PF} {ω : L × Bool → Bool}
    {l' : L} (h : ∀ x ∈ P, x.1 = l' → x.2.isMeas = true → β x.1 = true) (s : St Q L) :
    (run β P F ω s).r l' = s.r l' := by
  induction P generalizing s with
  | nil => rfl
  | cons x P ih =>
    rw [run_cons, ih fun y hy => h y (List.mem_cons_of_mem _ hy)]
    by_cases hx : x.1 = l'
    · refine congrFun (step_r_eq _ _ _ _ _ _ _ fun q hq => ?_) l'
      exact h x List.mem_cons_self hx (by rw [hq]; rfl)
    · exact step_r_of_ne _ (Ne.symm hx) _ _ _ _ _

/-- A run writes the log at `l'` only by a classical gate of basis `false` labelled `l'`. -/
theorem run_c_of {β : L → Bool} {P : List (L × MOp Q)} {F : L → PF} {ω : L × Bool → Bool}
    {l' : L} (h : ∀ x ∈ P, x.1 = l' → x.2.isCg = true → β x.1 = true) (s : St Q L) :
    (run β P F ω s).c l' = s.c l' := by
  induction P generalizing s with
  | nil => rfl
  | cons x P ih =>
    rw [run_cons, ih fun y hy => h y (List.mem_cons_of_mem _ hy)]
    by_cases hx : x.1 = l'
    · refine congrFun (step_c_eq _ _ _ _ _ _ _ fun a c hac g hg => ?_) l'
      exact h x List.mem_cons_self hx (by rw [hg]; rfl)
    · exact step_c_of_ne _ (Ne.symm hx) _ _ _ _ _

theorem step_false_tape (l : L) (op : MOp Q) (f : PF) (w w' : Bool) (s : St Q L) :
    step false l op f w w' s = step false l op f false false s := by
  cases op with
  | css op => cases op <;> rfl
  | cg => rfl

/-- **A run in one picture reads the tape at the locations of basis `true` only.** -/
theorem run_congr_tape {β : L → Bool} {P : List (L × MOp Q)} {F : L → PF}
    {τ τ' : L × Bool → Bool}
    (h : ∀ x ∈ P, β x.1 = true → τ (x.1, false) = τ' (x.1, false) ∧ τ (x.1, true) = τ' (x.1, true))
    (s : St Q L) : run β P F τ s = run β P F τ' s := by
  induction P generalizing s with
  | nil => rfl
  | cons x P ih =>
    rw [run_cons, run_cons, ih fun y hy => h y (List.mem_cons_of_mem _ hy)]
    cases hb : β x.1
    · rw [step_false_tape, step_false_tape (w := τ' (x.1, false))]
    · obtain ⟨h1, h2⟩ := h x List.mem_cons_self hb
      rw [h1, h2]

/-- **A bad location of `C` can be given any outputs by a fault**, and any record if it is a
measurement of basis `false`. -/
theorem exists_faultM (b : Bool) (l : L) (op : MOp Q) (w w' : Bool) (s : St Q L) (dv : Q → Bool)
    (dr : Bool) : ∃ f : PF, (∀ q ∈ op.supp, (step b l op f w w' s).v q = dv q) ∧
      ∀ q, op = .css (.meas q) → b = false → (step b l op f w w' s).r l = dr := by
  cases op with
  | css op =>
    obtain ⟨f, h1, h2⟩ := CSSTower.exists_fault b l op w s.toP dv dr
    exact ⟨f, h1, fun q hq hb => h2 q (by cases hq; rfl) hb⟩
  | cg a c hac g =>
    cases b
    · refine ⟨((dv a + (g (s.v a) (s.v c)).1, dv c + (g (s.v a) (s.v c)).2), 0),
        fun q hq => ?_, fun _ h => by cases h⟩
      simp only [MOp.supp, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · simp only [step, Bool.false_eq_true, ↓reduceIte, Function.update_of_ne hac,
          Function.update_self]
        grind
      · simp only [step, Bool.false_eq_true, ↓reduceIte, Function.update_self]
        grind
    · refine ⟨((dv a + s.v a + w, dv c + s.v c + w'), 0), fun q hq => ?_, fun _ h => by cases h⟩
      simp only [MOp.supp, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · simp only [step, ↓reduceIte, Function.update_of_ne hac, Function.update_self]
        grind
      · simp only [step, ↓reduceIte, Function.update_self]
        grind

/-- **Lemma 14.5 along the circuit, for any invariant** (the class version of
`PhaseTower.exists_run_gen`): if every location keeps the invariant `Inv` between the run of `C`
(bases `β`) and the run of the simulation (blocks `blk`), with a fault of `C` only at the bad
locations `B`, then the run of `C` with faults at bad locations only (and the tape `τ`) keeps
it to the end; when `I` holds the tape is `pT`. -/
theorem exists_run_genM {Qf Lf : Type} [DecidableEq Qf] [DecidableEq Lf]
    {P : List (L × MOp Q)} (hP : (P.map Prod.fst).Nodup) (β : L → Bool)
    (blk : L × MOp Q → List (Lf × MOp Qf)) (βf : Lf → Bool) (Ff : Lf → PF)
    (ωf : Lf × Bool → Bool) (Inv : List (L × MOp Q) → St Q L → St Qf Lf → Prop) (B : Finset L)
    (pT : L × Bool → Bool) (I : Prop)
    (hstep : ∀ {pre rest : List (L × MOp Q)} {l : L} {op : MOp Q} {sC : St Q L}
      {sF : St Qf Lf}, pre ++ (l, op) :: rest = P → Inv ((l, op) :: rest) sC sF →
      ∃ (f : PF) (w w' : Bool), (l ∉ B → f = 0) ∧ (I → w = pT (l, false) ∧ w' = pT (l, true)) ∧
        Inv rest (step (β l) l op f w w' sC) (run βf (blk (l, op)) Ff ωf sF)) :
    ∀ (rest pre : List (L × MOp Q)), pre ++ rest = P → ∀ (sC : St Q L) (sF : St Qf Lf),
      Inv rest sC sF → ∃ (G : L → PF) (τ : L × Bool → Bool), (∀ l, l ∉ B → G l = 0) ∧
        Inv [] (run β rest G τ sC) (run βf (rest.flatMap blk) Ff ωf sF) ∧
        (I → ∀ x ∈ rest, τ (x.1, false) = pT (x.1, false) ∧ τ (x.1, true) = pT (x.1, true)) := by
  intro rest
  induction rest with
  | nil =>
    intro _ _ sC sF hinv
    exact ⟨0, 0, fun _ _ => rfl, hinv, fun _ _ h => absurd h List.not_mem_nil⟩
  | cons x rest ih =>
    intro pre hpre sC sF hinv
    obtain ⟨l, op⟩ := x
    have hnd : ((pre ++ (l, op) :: rest).map Prod.fst).Nodup := hpre ▸ hP
    rw [List.map_append, List.nodup_append, List.map_cons, List.nodup_cons] at hnd
    have hne : ∀ y ∈ rest, y.1 ≠ l := fun y hy he =>
      hnd.2.1.1 (he ▸ List.mem_map.mpr ⟨y, hy, rfl⟩)
    obtain ⟨f, w, w', hf, hw, hinv'⟩ := hstep hpre hinv
    obtain ⟨G, τ, hG, hrun, hid⟩ := ih (pre ++ [(l, op)]) (by simpa using hpre) _ _ hinv'
    refine ⟨Function.update G l f, fun y => if y.1 = l then (if y.2 then w' else w) else τ y,
      fun l' hl' => ?_, ?_, fun hI y hy => ?_⟩
    · by_cases h : l' = l
      · subst h
        simp [hf hl']
      · simp [h, hG l' hl']
    · rw [run_cons, List.flatMap_cons, run_append]
      simp only [Function.update_self, ↓reduceIte, Bool.false_eq_true]
      rw [run_congr (β' := β) (F' := G) (ω' := τ) fun y hy => ⟨rfl, ?_, ?_, ?_⟩]
      · exact hrun
      · simp [hne y hy]
      · simp [hne y hy]
      · simp [hne y hy]
    · rcases List.mem_cons.mp hy with rfl | hy
      · simp [(hw hI).1, (hw hI).2]
      · simp only [hne y hy, ↓reduceIte]
        exact (hid hI) y hy

end Gen

/-! ### The logs of the measurement-free EC gadget on a codeword -/

section ECLog

/-- **A fault-free decoder logs `(0, 0)` when its accumulators hold no syndrome** (the decoders of
the other direction act in the conjugate basis and log nothing in this picture). -/
theorem decLine_c (o t : Bool) (c : Fin 3) (ω : ELm × Bool → Bool) (s : St EQm ELm)
    (h : t = o → ∀ r k, s.v (acc (t, c, r, k)) = false)
    (hc : ∀ i, s.c (.inr (.inr (t, c, i))) = 0) :
    (run (ecB o) (decLine t c) 0 ω s).c = s.c := by
  by_cases ht : t = o
  · subst ht
    have h00 := h rfl 0 0
    have h01 := h rfl 0 1
    have h10 := h rfl 1 0
    have h11 := h rfl 1 1
    have c0 := hc 0
    have c1 := hc 1
    have c2 := hc 2
    simp only [acc] at h00 h01 h10 h11
    funext e
    cases t <;> fin_cases c <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, decLine, decOp, acc,
        List.finRange_succ, Nat.reduceAdd, List.finRange_zero, List.map_nil, List.map_cons,
        Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.reduceSucc, run_cons, step, ecB,
        bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, gOr, Pi.zero_apply, Prod.fst_zero,
        add_zero, Prod.snd_zero, gCor, corrS, ne_eq, Sum.inr.injEq, Prod.mk.injEq, one_ne_zero,
        zero_ne_one, and_self, and_false, not_false_eq_true, Function.update_of_ne, and_true,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val, gAnd,
        Function.update_self, CSSTower.step, St.toP, Function.update_idem, Function.update_apply,
        run_nil] at c0 c1 c2 ⊢ <;>
      split_ifs <;> simp_all <;> rfl
  · refine run_c_eq (fun x hx a c' h' g hg => ?_) s
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
    simp only [ecB]
    cases t <;> cases o <;> simp_all

/-- The fault-free decoders of a list of lines, from accumulators holding no syndrome. -/
theorem decPh_c (o : Bool) (ω : ELm × Bool → Bool) : ∀ (ℓs : List (Bool × Fin 3)), ℓs.Nodup →
    ∀ s : St EQm ELm, (∀ y ∈ ℓs, y.1 = o → ∀ r k, s.v (acc (o, y.2, r, k)) = false) →
      (∀ y ∈ ℓs, ∀ i, s.c (.inr (.inr (y.1, y.2, i))) = 0) →
      (run (ecB o) (ℓs.flatMap fun x => decLine x.1 x.2) 0 ω s).c = s.c
  | [], _, _, _, _ => rfl
  | x :: ℓs, hl, s, hv, hc => by
    rw [List.nodup_cons] at hl
    rw [List.flatMap_cons, run_append]
    have h1 := decLine_c o x.1 x.2 ω s (fun hx r k => by
      have := hv x List.mem_cons_self hx r k
      rwa [hx]) (hc x List.mem_cons_self)
    rw [decPh_c o ω ℓs hl.2 _ (fun y hy hyo r k => ?_) (fun y hy i => ?_), h1]
    · rw [acc_decLine o x.1 x.2 0 ω s _ fun he => hl.1 (by
        rw [show x = (o, y.2) from he.symm, ← hyo]; exact hy)]
      exact hv y (List.mem_cons_of_mem _ hy) hyo r k
    · rw [h1]
      exact hc y (List.mem_cons_of_mem _ hy) i

/-- **The EC logs are `(0, 0)` on an exact input**: without fault and on a codeword, the coherent
decoders of the measurement-free EC gadget see no syndrome, and the log is not changed. -/
theorem ecM_c (o : Bool) (ω : ELm × Bool → Bool) (s : St EQm ELm) {x : Bool}
    (hx : lp o (dwm s.v) = cst3 x) (hc : ∀ e, s.c e = 0) :
    (run (ecB o) ecM 0 ω s).c = s.c := by
  set ω0 : ELm → Bool := fun l => ω (l, false)
  set s0 := CSSTower.run (ecB o) (roundM 0) 0 ω0 s.toP
  set s1 := CSSTower.run (ecB o) (roundM 1) 0 ω0 s0
  set sL := CSSTower.run (ecB o) (accPhR 1) 0 ω0 (CSSTower.run (ecB o) (accPhR 0) 0 ω0 s1)
  have hrun : run (ecB o) ecM 0 ω s = run (ecB o) decPh 0 ω ⟨sL.v, sL.r, s.c⟩ := by
    rw [ecM, run_append, run_ofCSS]
    simp only [linM, CSSTower.run_append]
    rfl
  have hsyn : synW (lp o (dwm s.v)) = 0 := by rw [hx, synW_cst3]
  have hl0 : lp o (dwm s0.v) = lp o (dwm s.v) := (roundM_clean o 0 ω0 s.toP).1
  have hs0 : sigm o 0 s0.v = 0 := by rw [(roundM_clean o 0 ω0 s.toP).2]; exact hsyn
  have hs1 : sigm o 1 s1.v = 0 := by rw [(roundM_clean o 1 ω0 s0).2, hl0]; exact hsyn
  have hA : ∀ c r k, sL.v (acc (o, c, r, k)) = false := by
    intro c r k
    rcases fin2_cases r with rfl | rfl
    · rw [lin_acc0 o 0 ω0 s1 (fun _ _ _ => rfl), sig0_round1, hs0]
      rfl
    · rw [lin_acc1 o 0 ω0 s1 (fun _ _ _ => rfl), hs1]
      rfl
  rw [hrun, decPh]
  exact decPh_c o ω lineList nodup_lineList _ (fun y _ _ r k => hA y.2 r k)
    fun y _ i => hc _

end ECLog

/-! ### `FT(C)` -/

section FT

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] (P : List (L × MOp Q))

/-- The links of a program: those of its CSS skeleton. -/
abbrev MLnk : Type := Lnk (sk P)

/-- **The locations of `FT(C)`**: the 192 locations of the measurement-free EC gadget of every
link and the 45 locations of the gadget of every location. -/
abbrev MSite : Type := DagExRec.Site (Loc := L) (MLnk P) ELm fun _ => CGL

/-- **The qubits of `FT(C)`**: the data blocks, six ancillas for the gadget of every location and
the 24 check ancillas and 24 accumulators of the EC gadget of every link. -/
abbrev MQ : Type := (Q × Pos) ⊕ (L × (Fin 3 × Bool)) ⊕ (MLnk P × (Chk ⊕ Acc))

/-- The site of the label `g` of the gadget of `l`. -/
abbrev gsm (l : L) (g : CGL) : MSite P := DagExRec.Site.gad l g

/-- The site of the label `e` of the EC gadget of `k`. -/
abbrev esm (k : MLnk P) (e : ELm) : MSite P := DagExRec.Site.ec k e

theorem gsm_injective (l : L) : Function.Injective (gsm P l) :=
  DagExRec.Site.gad_injective (Lk := MLnk P) (Le := ELm) (Lg := fun _ => CGL) l

theorem esm_injective (k : MLnk P) : Function.Injective (esm P k) := fun _ _ h =>
  (DagExRec.Site.ec_injective2 (Lg := fun _ : L => CGL) h).2

/-- The placement of the EC gadget of the link `k` on its block. -/
def ιEm (k : MLnk P) : EQm → MQ P
  | .inl p => .inl (k.val.2, p)
  | .inr x => .inr (.inr (k, x))

theorem ιEm_injective (k : MLnk P) : Function.Injective (ιEm P k) := by
  rintro (i | i) (j | j) h <;> simp_all [ιEm]

/-- The placement of a one-block CSS gadget of `l` on the block `q`. -/
def ι1m (q : Q) (l : L) : G1 → MQ P
  | .inl p => .inl (q, p)
  | .inr i => .inr (.inl (l, (i, false)))

theorem ι1m_injective (q : Q) (l : L) : Function.Injective (ι1m P q l) := by
  rintro (i | i) (j | j) h <;> simp_all [ι1m]

/-- The placement of the `CNOT` gadget of `l` on the blocks `a` and `c`. -/
def ι2m (a c : Q) (l : L) : G2 → MQ P
  | .inl (.inl p) => .inl (a, p)
  | .inl (.inr p) => .inl (c, p)
  | .inr i => .inr (.inl (l, (i, false)))

theorem ι2m_injective {a c : Q} (h : a ≠ c) (l : L) : Function.Injective (ι2m P a c l) := by
  rintro ((i | i) | i) ((j | j) | j) he <;> simp_all [ι2m]

/-- The placement of the gadget of a classical gate `l` on the blocks `a` and `c`. -/
def ιgm (a c : Q) (l : L) : Gc → MQ P
  | .inl (.inl p) => .inl (a, p)
  | .inl (.inr p) => .inl (c, p)
  | .inr x => .inr (.inl (l, x))

theorem ιgm_injective {a c : Q} (h : a ≠ c) (l : L) : Function.Injective (ιgm P a c l) := by
  rintro ((i | i) | i) ((j | j) | j) he <;> simp_all [ιgm]

/-- The idle ancilla of the gadget of `l`, on which the padding waits act. -/
def dum (l : L) : MQ P := .inr (.inl (l, (0, true)))

/-- The labels of a CSS gadget among those of the classical-gate gadget. -/
def emb (g : GLab) : CGL := (g.1, Fin.castLE (by norm_num) g.2)

theorem emb_injective : Function.Injective emb := by
  decide

/-- The padding labels of a CSS gadget: the steps `5` to `14` of every line. -/
def padL : List CGL :=
  (List.finRange 3).flatMap fun ℓ => ((List.finRange 15).filter fun i => 5 ≤ i.val).map
    fun i => (ℓ, i)

/-- The padding of a CSS gadget: waits on its idle ancilla. -/
def padP (l : L) : List (MSite P × MOp (MQ P)) :=
  padL.map fun g => (gsm P l g, .css (.wait (dum P l)))

/-- A local CSS gadget placed as the gadget of `l`. -/
def placeC {X : Type} (l : L) (ι : X → MQ P) (hι : Function.Injective ι) (f : GLab → Op X) :
    List (MSite P × MOp (MQ P)) :=
  (ofCSS (progG f)).map fun x => (gsm P l (emb x.1), x.2.map ι hι)

/-- **The gadget of a CSS location** with lines of direction `d`: the gadget of
`FTQCLean.FT.Tower.BaconShorTower`, padded by waits to the labels of the classical-gate
gadget. -/
def cssGad (l : L) (d : Bool) : Op Q → List (MSite P × MOp (MQ P))
  | .prep q => placeC P l (ι1m P q l) (ι1m_injective P q l) (prepOpL d) ++ padP P l
  | .cnot a c h => placeC P l (ι2m P a c l) (ι2m_injective P h l) cnotOpL ++ padP P l
  | .meas q => placeC P l (ι1m P q l) (ι1m_injective P q l) (measOpL d) ++ padP P l
  | .wait q => placeC P l (ι1m P q l) (ι1m_injective P q l) waitOpL ++ padP P l

/-- The gadget of a classical gate, placed. -/
def cgGad (l : L) (d : Bool) (a c : Q) (h : a ≠ c) (g : Bool → Bool → Bool × Bool) :
    List (MSite P × MOp (MQ P)) :=
  (cgProg d g).map fun x => (gsm P l x.1, x.2.map (ιgm P a c l) (ιgm_injective P h l))

/-- **The gadget of a location** with label `l` and lines of direction `d`. -/
def gadM (l : L) (d : Bool) : MOp Q → List (MSite P × MOp (MQ P))
  | .css op => cssGad P l d op
  | .cg a c h g => cgGad P l d a c h g

/-- **The measurement-free EC gadget of the link `k`** (on the block of its qubit). -/
def ecPm (k : MLnk P) : List (MSite P × MOp (MQ P)) :=
  ecM.map fun x => (esm P k x.1, x.2.map (ιEm P k) (ιEm_injective P k))

/-- The EC gadgets of the outgoing links of the location `l`, on its qubits `qs`. -/
def ecsOfM (l : L) (qs : List Q) : List (MSite P × MOp (MQ P)) :=
  qs.flatMap fun q => if h : BitTower.IsLink (skel (sk P)) (l, q) then ecPm P ⟨(l, q), h⟩ else []

/-- The part of `FT(C)` replacing the location `x`: its gadget with lines of direction `δ x.1` and
the EC gadgets of its outgoing links. -/
def blockM (δ : L → Bool) (x : L × MOp Q) : List (MSite P × MOp (MQ P)) :=
  gadM P x.1 (δ x.1) x.2 ++ ecsOfM P x.1 x.2.supp

/-- **The program of `FT(C)`** (Gottesman, Definition 10.6 with the gadgets of Section 15.3.1),
with the direction `δ l` of the lines of the gadget of `l`. -/
def ftProgM (δ : L → Bool) : List (MSite P × MOp (MQ P)) :=
  P.flatMap (blockM P δ)

/-- **The bases of `FT(C)`** for the bases `β` of `C` and the orientation `o`. -/
def ftB (β : L → Bool) (o : Bool) : MSite P → Bool
  | Sum.inl (_, e) => ecB o e
  | Sum.inr ⟨l, g⟩ => lB (β l) g.2

/-- **The Z picture is the X picture of the dual orientation.** -/
theorem ftB_dual (β : L → Bool) (o : Bool) (s : MSite P) :
    ftB P (fun l => !β l) (!o) s = !ftB P β o s := by
  rcases s with ⟨k, (⟨c, _⟩ | ⟨a, _⟩ | ⟨t, _, _⟩)⟩ | ⟨l, g⟩
  · simp only [ftB, ecB]
    cases c.2.1 <;> cases o <;> rfl
  · simp only [ftB, ecB]
    cases a.1 <;> cases o <;> rfl
  · simp only [ftB, ecB]
    cases t <;> cases o <;> rfl
  · simp only [ftB, lB]
    split_ifs <;> rfl

theorem ftProgM_dual (β : L → Bool) (o : Bool) :
    ftProgM P (fun l => xor (!β l) (!o)) = ftProgM P (fun l => xor (β l) o) := by
  congr 1
  funext l
  cases β l <;> cases o <;> rfl

/-- The three records of the measurement gadget of `l`. -/
def mRecM (l : L) (r : MSite P → Bool) : W3 :=
  fun ℓ => r (gsm P l (ℓ, 4))

/-! ### The labels of `FT(C)` -/

/-- The labels of a CSS gadget. -/
def cssLabs : List CGL := gList.map emb ++ padL

/-- The labels of the gadget of a classical gate. -/
def cgLabs : List CGL := (List.finRange 3).flatMap fun ℓ => (List.finRange 15).map fun i => (ℓ, i)

theorem nodup_cssLabs : cssLabs.Nodup := by
  decide

theorem mem_cssLabs (g : CGL) : g ∈ cssLabs := by
  have h : ∀ g : CGL, cssLabs.contains g = true := by decide
  simpa using h g

theorem nodup_cgLabs : cgLabs.Nodup := by
  decide

theorem mem_cgLabs (g : CGL) : g ∈ cgLabs := by
  have h : ∀ g : CGL, cgLabs.contains g = true := by decide
  simpa using h g

/-- The labels of the gadget of a location. -/
def gLabs {Q : Type} : MOp Q → List CGL
  | .css _ => cssLabs
  | .cg .. => cgLabs

theorem nodup_gLabs {Q : Type} (op : MOp Q) : (gLabs op).Nodup := by
  cases op
  · exact nodup_cssLabs
  · exact nodup_cgLabs

theorem mem_gLabs {Q : Type} (op : MOp Q) (g : CGL) : g ∈ gLabs op := by
  cases op
  · exact mem_cssLabs g
  · exact mem_cgLabs g

variable {P}

theorem placeC_fst {X : Type} (l : L) (ι : X → MQ P) (hι : Function.Injective ι)
    (f : GLab → Op X) : (placeC P l ι hι f).map Prod.fst = (gList.map emb).map (gsm P l) := by
  simp [placeC, ofCSS, progG, Function.comp_def]

theorem padP_fst (l : L) : (padP P l).map Prod.fst = padL.map (gsm P l) := by
  simp [padP, Function.comp_def]

theorem gadM_fst (l : L) (d : Bool) (op : MOp Q) :
    (gadM P l d op).map Prod.fst = (gLabs op).map (gsm P l) := by
  cases op with
  | css op =>
    cases op <;>
    simp only [gadM, cssGad, List.map_append, placeC_fst, padP_fst, gLabs, cssLabs]
  | cg a c h g =>
    simp [gadM, cgGad, gLabs, cgLabs, cgProg, cgLine, List.map_flatMap, Function.comp_def]

theorem ecPm_fst (k : MLnk P) : (ecPm P k).map Prod.fst = (ecM.map Prod.fst).map (esm P k) := by
  simp [ecPm, Function.comp_def]

theorem nodup_ecPm (k : MLnk P) : ((ecPm P k).map Prod.fst).Nodup := by
  rw [ecPm_fst]
  exact nodup_ecM.map (esm_injective P k)

theorem mem_ecPm {k : MLnk P} {s : MSite P} (h : s ∈ (ecPm P k).map Prod.fst) :
    ∃ e, s = DagExRec.Site.ec k e := by
  rw [ecPm_fst] at h
  obtain ⟨e, -, rfl⟩ := List.mem_map.mp h
  exact ⟨e, rfl⟩

theorem mem_dite_ecPm {l : L} {q : Q} {s : MSite P}
    (h : s ∈ (if h : BitTower.IsLink (skel (sk P)) (l, q) then ecPm P ⟨(l, q), h⟩ else []).map
      Prod.fst) :
    ∃ (k : MLnk P) (e : ELm), k.val = (l, q) ∧ s = DagExRec.Site.ec k e := by
  by_cases hl : BitTower.IsLink (skel (sk P)) (l, q)
  · rw [dite_eq_left hl] at h
    obtain ⟨e, he⟩ := mem_ecPm h
    exact ⟨_, e, rfl, he⟩
  · rw [dite_eq_right hl] at h
    simp at h

theorem mem_ecsOfM {l : L} {qs : List Q} {s : MSite P} (h : s ∈ (ecsOfM P l qs).map Prod.fst) :
    ∃ (k : MLnk P) (e : ELm), k.val.1 = l ∧ k.val.2 ∈ qs ∧ s = DagExRec.Site.ec k e := by
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
  obtain ⟨q, hq, hy⟩ := List.mem_flatMap.mp hy
  obtain ⟨k, e, hk, he⟩ := mem_dite_ecPm (List.mem_map.mpr ⟨y, hy, rfl⟩)
  exact ⟨k, e, by rw [hk], by rw [hk]; exact hq, he⟩

theorem nodup_ecsOfM (l : L) {qs : List Q} (hqs : qs.Nodup) :
    ((ecsOfM P l qs).map Prod.fst).Nodup := by
  rw [ecsOfM, List.map_flatMap, List.nodup_flatMap]
  refine ⟨fun q _ => ?_, (List.Nodup.pairwise_of_forall_ne hqs fun q _ q' _ hne => ?_)⟩
  · by_cases hl : BitTower.IsLink (skel (sk P)) (l, q)
    · rw [dite_eq_left hl]
      exact nodup_ecPm _
    · rw [dite_eq_right hl]
      simp
  · intro s hs hs'
    obtain ⟨k, c, hk, rfl⟩ := mem_dite_ecPm hs
    obtain ⟨k', c', hk', he⟩ := mem_dite_ecPm hs'
    have := (DagExRec.Site.ec_injective2 he).1
    subst this
    exact hne ((congrArg Prod.snd hk).symm.trans (congrArg Prod.snd hk'))

theorem blockM_fst (δ : L → Bool) (x : L × MOp Q) : (blockM P δ x).map Prod.fst =
    (gLabs x.2).map (gsm P x.1) ++ (ecsOfM P x.1 x.2.supp).map Prod.fst := by
  rw [blockM, List.map_append, gadM_fst]

theorem nodup_blockM (δ : L → Bool) (x : L × MOp Q) : ((blockM P δ x).map Prod.fst).Nodup := by
  rw [blockM_fst, List.nodup_append]
  refine ⟨(nodup_gLabs x.2).map (gsm_injective P x.1), nodup_ecsOfM x.1 x.2.supp_nodup,
    fun a ha b hb => ?_⟩
  obtain ⟨k, c, -, -, rfl⟩ := mem_ecsOfM hb
  obtain ⟨g, -, rfl⟩ := List.mem_map.mp ha
  exact (DagExRec.Site.ec_ne_gad (Lg := fun _ : L => CGL) k c x.1 g).symm

variable (P) in
/-- The location of `C` whose block a site belongs to. -/
def ownerM : MSite P → L
  | Sum.inl (k, _) => k.val.1
  | Sum.inr ⟨j, _⟩ => j

theorem ownerM_of_mem_block {δ : L → Bool} {x : L × MOp Q} {s : MSite P}
    (h : s ∈ (blockM P δ x).map Prod.fst) : ownerM P s = x.1 := by
  rw [blockM_fst, List.mem_append] at h
  rcases h with h | h
  · obtain ⟨g, -, rfl⟩ := List.mem_map.mp h
    rfl
  · obtain ⟨k, a, hk, -, rfl⟩ := mem_ecsOfM h
    exact hk

/-- **The locations of `FT(C)` are pairwise distinct.** -/
theorem nodup_ftProgM (δ : L → Bool) (hP : (P.map Prod.fst).Nodup) :
    ((ftProgM P δ).map Prod.fst).Nodup := by
  rw [ftProgM, List.map_flatMap, List.nodup_flatMap]
  refine ⟨fun x _ => nodup_blockM δ x, ?_⟩
  have hpw : P.Pairwise fun x y => x.1 ≠ y.1 := List.pairwise_map.mp hP
  refine hpw.imp fun {x y} hne s hs hs' => hne ?_
  rw [← ownerM_of_mem_block hs, ← ownerM_of_mem_block hs']

theorem mem_ecsOfM_of {l : L} {qs : List Q} {k : MLnk P} (hk : k.val.1 = l) (hq : k.val.2 ∈ qs)
    (e : ELm) : (DagExRec.Site.ec k e : MSite P) ∈ (ecsOfM P l qs).map Prod.fst := by
  obtain ⟨⟨l', q⟩, hkl⟩ := k
  simp only at hk hq
  subst hk
  have hs : (DagExRec.Site.ec (⟨(l', q), hkl⟩ : MLnk P) e : MSite P) ∈
      (ecPm P ⟨(l', q), hkl⟩).map Prod.fst := by
    rw [ecPm_fst]
    exact List.mem_map.mpr ⟨e, mem_ecM e, rfl⟩
  obtain ⟨y, hy, hye⟩ := List.mem_map.mp hs
  refine List.mem_map.mpr ⟨y, List.mem_flatMap.mpr ⟨q, hq, ?_⟩, hye⟩
  rw [dite_eq_left hkl]
  exact hy

/-- **Every site is a location of `FT(C)`.** -/
theorem mem_ftProgM (δ : L → Bool) (hc : ∀ l : L, l ∈ P.map Prod.fst) (s : MSite P) :
    s ∈ (ftProgM P δ).map Prod.fst := by
  rw [ftProgM, List.map_flatMap, List.mem_flatMap]
  rcases s with ⟨k, e⟩ | ⟨j, g⟩
  · obtain ⟨ins, hmem, hq⟩ := BitTower.exists_of_mem_outs k.property.1
    obtain ⟨⟨l', op⟩, hmem', he⟩ := List.mem_map.mp hmem
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    obtain ⟨⟨l'', op'⟩, hmem'', he'⟩ := List.mem_map.mp hmem'
    simp only [Prod.mk.injEq] at he'
    obtain ⟨rfl, rfl⟩ := he'
    rw [Op.hasSupp_toBit, MOp.supp_skelOp] at hq
    refine ⟨(k.val.1, op'), hmem'', ?_⟩
    rw [blockM_fst, List.mem_append]
    exact Or.inr (mem_ecsOfM_of rfl hq e)
  · obtain ⟨⟨j', op⟩, hmem, hj⟩ := List.mem_map.mp (hc j)
    simp only at hj
    subst hj
    refine ⟨(j', op), hmem, ?_⟩
    rw [blockM_fst, List.mem_append]
    exact Or.inl (List.mem_map.mpr ⟨g, mem_gLabs op g, rfl⟩)

end FT

/-! ### `FT(C)` as a circuit of the class -/

namespace Circuit

variable {Out : Type}

/-- **The CSS skeleton of a circuit of the class**, which carries its wiring. -/
def skc (C : Circuit Out) : CSSTower.Circuit Out where
  Q := C.Q
  L := C.L
  prog := sk C.prog
  nodup := nodup_sk C.nodup
  complete l := by simpa using C.complete l
  basis := C.basis
  readout := C.readout

end Circuit

variable {Out : Type}

/-- **The measurement-free simulation `FT(C)` by the `[[9, 1, 3]]` Bacon–Shor code** of a
circuit of the class, in the orientation `o`: the sites of the wiring of `C` as locations, the
gadget of a location of basis `b` with lines of direction `b xor o`, the measurement-free EC
gadget `ecM` on every link, and the readout of `C` applied to the majorities of the three
records of every measurement gadget. No record is read before the end: the corrections are
applied by the coherent decoders of `ecM`. -/
noncomputable def ftM (o : Bool) (C : Circuit Out) : Circuit Out where
  Q := MQ C.prog
  L := MSite C.prog
  prog := ftProgM C.prog fun l => xor (C.basis l) o
  nodup := nodup_ftProgM _ C.nodup
  complete := mem_ftProgM _ C.complete
  basis := ftB C.prog C.basis o
  readout r := C.readout fun l => maj3 (mRecM C.prog l r)

theorem ftM_prog (o : Bool) (C : Circuit Out) :
    (ftM o C).prog = ftProgM C.prog fun l => xor (C.basis l) o := rfl

theorem ftM_basis (o : Bool) (C : Circuit Out) : (ftM o C).basis = ftB C.prog C.basis o := rfl

/-! ### Sizes -/

theorem card_CGL : Fintype.card CGL = 45 := rfl

/-- **The size of an exRec of `FT(C)`**: at most four EC gadgets of 192 locations and a gadget
of 45. -/
theorem card_exRecM_le (C : Circuit Out) (j : C.L) (cut : MLnk C.prog → Bool) :
    ((wir (nodup_sk C.nodup)).exRec (Le := ELm) (Lg := fun _ => CGL) j cut).card ≤ 813 := by
  refine ((wir (nodup_sk C.nodup)).card_exRec_le j cut).trans ?_
  have : (wir (nodup_sk C.nodup)).deg j ≤ 4 :=
    BitTower.deg_wiring_le (nodup_skel' (nodup_sk C.nodup)) j
  rw [card_ELm, card_CGL]
  omega

/-- **The size of `FT(C)`**: at most `429` locations per location of `C` (the gadget and at most
two EC gadgets). -/
theorem card_ftM_le (o : Bool) (C : Circuit Out) :
    Fintype.card (ftM o C).L ≤ 429 * Fintype.card C.L := by
  have h := BitTower.card_link_le C.skc.toBit
  change Fintype.card (MSite C.prog) ≤ _
  change Fintype.card (MLnk C.prog) ≤ 2 * Fintype.card C.L at h
  simp only [MSite, DagExRec.Site, Fintype.card_sum, Fintype.card_prod, Fintype.card_sigma,
    sum_const, card_univ, smul_eq_mul, Fintype.card_fin, Fintype.card_bool]
  omega

/-! ### The gadgets placed in `FT(C)` -/

section Placed

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] {P : List (L × MOp Q)}
  {βf : MSite P → Bool} {F : MSite P → PF} {ω : MSite P × Bool → Bool}

/-- The data block `q` in a state of `FT(C)`. -/
def bwm (s : St (MQ P) (MSite P)) (q : Q) : Pos → Bool :=
  fun p => s.v (.inl (q, p))

variable (P) in
/-- **The fresh logical bit of the gadget of `l`** (first block): the sum of the fresh bits of the
roots of its three lines. -/
def phTm (ω : MSite P × Bool → Bool) (l : L) : Bool :=
  ω (gsm P l (0, 0), false) + ω (gsm P l (1, 0), false) + ω (gsm P l (2, 0), false)

variable (P) in
/-- The fresh logical bit of the gadget of `l` for its second block. -/
def phTm3 (ω : MSite P × Bool → Bool) (l : L) : Bool :=
  ω (gsm P l (0, 3), false) + ω (gsm P l (1, 3), false) + ω (gsm P l (2, 3), false)

theorem lB_emb : ∀ (b : Bool) (g : GLab), lB b (emb g).2 = BSTower.gBasis b g := by
  decide

theorem emb_four (ℓ : Fin 3) : emb (ℓ, 4) = (ℓ, 4) := rfl

theorem emb_zero (ℓ : Fin 3) : emb (ℓ, 0) = (ℓ, 0) := rfl

/-! #### Supports and labels -/

theorem supp_placeC {X : Type} {l : L} {ι : X → MQ P} {hι : Function.Injective ι}
    {f : GLab → Op X} {x : MSite P × MOp (MQ P)} (hx : x ∈ placeC P l ι hι f) {u : MQ P}
    (hu : u ∈ x.2.supp) : ∃ y, u = ι y := by
  obtain ⟨z, -, rfl⟩ := List.mem_map.mp hx
  rw [MOp.supp_map] at hu
  obtain ⟨y, -, rfl⟩ := List.mem_map.mp hu
  exact ⟨y, rfl⟩

theorem supp_padP {l : L} {x : MSite P × MOp (MQ P)} (hx : x ∈ padP P l) {u : MQ P}
    (hu : u ∈ x.2.supp) : u = dum P l := by
  obtain ⟨g, -, rfl⟩ := List.mem_map.mp hx
  simpa [MOp.supp, Op.supp] using hu

/-- **A gadget acts on the blocks of its location and its own ancillas only.** -/
theorem supp_gadM {l : L} {d : Bool} {op : MOp Q} {x : MSite P × MOp (MQ P)}
    (hx : x ∈ gadM P l d op) {u : MQ P} (hu : u ∈ x.2.supp) :
    (∃ q ∈ op.supp, ∃ p, u = .inl (q, p)) ∨ ∃ y, u = .inr (.inl (l, y)) := by
  cases op with
  | css op =>
    cases op with
    | prep q =>
      rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨y | y, rfl⟩ := supp_placeC hx hu
        · exact Or.inl ⟨q, by simp [MOp.supp, Op.supp], y, rfl⟩
        · exact Or.inr ⟨_, rfl⟩
      · exact Or.inr ⟨_, supp_padP hx hu⟩
    | cnot a c h =>
      rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨(y | y) | y, rfl⟩ := supp_placeC hx hu
        · exact Or.inl ⟨a, by simp [MOp.supp, Op.supp], y, rfl⟩
        · exact Or.inl ⟨c, by simp [MOp.supp, Op.supp], y, rfl⟩
        · exact Or.inr ⟨_, rfl⟩
      · exact Or.inr ⟨_, supp_padP hx hu⟩
    | meas q =>
      rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨y | y, rfl⟩ := supp_placeC hx hu
        · exact Or.inl ⟨q, by simp [MOp.supp, Op.supp], y, rfl⟩
        · exact Or.inr ⟨_, rfl⟩
      · exact Or.inr ⟨_, supp_padP hx hu⟩
    | wait q =>
      rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨y | y, rfl⟩ := supp_placeC hx hu
        · exact Or.inl ⟨q, by simp [MOp.supp, Op.supp], y, rfl⟩
        · exact Or.inr ⟨_, rfl⟩
      · exact Or.inr ⟨_, supp_padP hx hu⟩
  | cg a c h g =>
    obtain ⟨z, -, rfl⟩ := List.mem_map.mp hx
    rw [MOp.supp_map] at hu
    obtain ⟨(y | y) | y, -, rfl⟩ := List.mem_map.mp hu
    · exact Or.inl ⟨a, by simp [MOp.supp], y, rfl⟩
    · exact Or.inl ⟨c, by simp [MOp.supp], y, rfl⟩
    · exact Or.inr ⟨_, rfl⟩

theorem lab_of_mem_gadM {l : L} {d : Bool} {op : MOp Q} {x : MSite P × MOp (MQ P)}
    (hx : x ∈ gadM P l d op) : ∃ g, x.1 = gsm P l g := by
  have h : x.1 ∈ (gadM P l d op).map Prod.fst := List.mem_map.mpr ⟨x, hx, rfl⟩
  rw [gadM_fst] at h
  obtain ⟨g, -, hg⟩ := List.mem_map.mp h
  exact ⟨g, hg.symm⟩

/-- **A gadget acts on the blocks of its location only.** -/
theorem gadM_bw_of_notMem (l : L) (d : Bool) (op : MOp Q) {q : Q} (hq : q ∉ op.supp)
    (s : St (MQ P) (MSite P)) : bwm (run βf (gadM P l d op) F ω s) q = bwm s q := by
  funext p
  refine run_v_of_notMem (fun x hx hu => ?_) s
  rcases supp_gadM hx hu with ⟨q', hq', p', he⟩ | ⟨y, he⟩
  · simp only [Sum.inl.injEq, Prod.mk.injEq] at he
    exact hq (he.1 ▸ hq')
  · simp at he

theorem gadM_v_anc (l : L) (d : Bool) (op : MOp Q) {u : MQ P}
    (hu : ∀ q p, u ≠ .inl (q, p)) (hu' : ∀ y, u ≠ .inr (.inl (l, y)))
    (s : St (MQ P) (MSite P)) : (run βf (gadM P l d op) F ω s).v u = s.v u := by
  refine run_v_of_notMem (fun x hx hx' => ?_) s
  rcases supp_gadM hx hx' with ⟨q', -, p', he⟩ | ⟨y, he⟩
  · exact hu _ _ he
  · exact hu' _ he

/-- A gadget writes the records and the log of its own sites only. -/
theorem gadM_rc_of_ne (l : L) (d : Bool) (op : MOp Q) {l' : MSite P}
    (hl : ∀ g, l' ≠ gsm P l g) (s : St (MQ P) (MSite P)) :
    (run βf (gadM P l d op) F ω s).r l' = s.r l' ∧
      (run βf (gadM P l d op) F ω s).c l' = s.c l' := by
  have h : l' ∉ (gadM P l d op).map Prod.fst := fun hm => by
    rw [gadM_fst] at hm
    obtain ⟨g, -, hg⟩ := List.mem_map.mp hm
    exact hl g hg.symm
  exact ⟨run_r_of_notMem h s, run_c_of_notMem h s⟩

theorem supp_ecPm {k : MLnk P} {x : MSite P × MOp (MQ P)} (hx : x ∈ ecPm P k) {u : MQ P}
    (hu : u ∈ x.2.supp) : (∃ p, u = .inl (k.val.2, p)) ∨ ∃ y, u = .inr (.inr (k, y)) := by
  obtain ⟨z, -, rfl⟩ := List.mem_map.mp hx
  rw [MOp.supp_map] at hu
  obtain ⟨y | y, -, rfl⟩ := List.mem_map.mp hu
  · exact Or.inl ⟨y, rfl⟩
  · exact Or.inr ⟨y, rfl⟩

/-! #### The CSS gadgets -/

theorem run_padP (l : L) (s : St (MQ P) (MSite P)) :
    (∀ u, u ≠ dum P l → (run βf (padP P l) F ω s).v u = s.v u) ∧
    (run βf (padP P l) F ω s).r = s.r ∧ (run βf (padP P l) F ω s).c = s.c := by
  refine ⟨fun u hu => run_v_of_notMem (fun x hx hx' => hu (supp_padP hx hx')) s,
    run_r_eq (fun x hx q hq => ?_) s, run_c_eq (fun x hx a c h g hg => ?_) s⟩
  · obtain ⟨g, -, rfl⟩ := List.mem_map.mp hx
    cases hq
  · obtain ⟨g, -, rfl⟩ := List.mem_map.mp hx
    cases hg

theorem placeC_loc {X : Type} [DecidableEq X] (l : L) (ι : X → MQ P) (hι : Function.Injective ι)
    (f : GLab → Op X) (s : St (MQ P) (MSite P)) :
    (run βf (placeC P l ι hι f) F ω s).loc ι (fun g => gsm P l (emb g)) =
      ⟨(CSSTower.run (fun g => βf (gsm P l (emb g))) (progG f) (fun g => F (gsm P l (emb g)))
          (fun g => ω (gsm P l (emb g), false)) ⟨s.v ∘ ι, fun g => s.r (gsm P l (emb g))⟩).v,
        (CSSTower.run (fun g => βf (gsm P l (emb g))) (progG f) (fun g => F (gsm P l (emb g)))
          (fun g => ω (gsm P l (emb g), false)) ⟨s.v ∘ ι, fun g => s.r (gsm P l (emb g))⟩).r,
        fun g => s.c (gsm P l (emb g))⟩ := by
  have h := run_loc ι hι (fun g => gsm P l (emb g))
    (fun a b he => emb_injective (gsm_injective P l he)) βf (ofCSS (progG f)) F ω s
  rw [run_ofCSS] at h
  exact h

/-- The fault-free and faulty parts of the gadgets of `FTQCLean.FT.Tower.BaconShorTower`, on their
local qubits. -/
theorem prepL (o b : Bool) (F' : GLab → PF) (ω' : GLab → Bool) (s : PSt G1 GLab) :
    lp o (bw1 (CSSTower.run (BSTower.gBasis b) (progG (prepOpL (xor b o))) F' ω' s)) =
      cst3 (if b then phL ω' else 0) + ePrep o b F' := by
  rw [run_split, show ∀ s s' : PSt G1 GLab, bw1 (s + s') = bw1 s + bw1 s' from fun _ _ => rfl,
    lp_add, prepL_clean]
  rfl

theorem measL (o b : Bool) (F' : GLab → PF) (ω' : GLab → Bool) (s : PSt G1 GLab) :
    lp o (bw1 (CSSTower.run (BSTower.gBasis b) (progG (measOpL (xor b o))) F' ω' s)) =
      lp o (bw1 s) + cst3 (if b then phL ω' else 0) + eMeasD o b F' ∧
    (b = false → (fun ℓ => (CSSTower.run (BSTower.gBasis b) (progG (measOpL (xor b o))) F' ω' s).r
      (ℓ, 4)) = lp o (bw1 s) + eMeasR o F') := by
  refine ⟨?_, fun hb => ?_⟩
  · rw [run_split, show ∀ s s' : PSt G1 GLab, bw1 (s + s') = bw1 s + bw1 s' from
      fun _ _ => rfl, lp_add, (measL_clean o b _ s).1]
    rfl
  · subst hb
    rw [run_split]
    have h2 := (measL_clean o false ω' s).2 rfl
    funext ℓ
    have := congrFun h2 ℓ
    simp only [PSt.add_r, Pi.add_apply, eMeasR] at this ⊢
    rw [this]

theorem cnotL (o b : Bool) (F' : GLab → PF) (ω' : GLab → Bool) (s : PSt G2 GLab) :
    lp o (bwa (CSSTower.run (BSTower.gBasis b) (progG cnotOpL) F' ω' s)) =
      lp o (bwa s) + (if b then lp o (bwc s) else 0) + eCnotA o b F' ∧
    lp o (bwc (CSSTower.run (BSTower.gBasis b) (progG cnotOpL) F' ω' s)) =
      lp o (bwc s) + (if b then 0 else lp o (bwa s)) + eCnotC o b F' := by
  have sa : ∀ s s' : PSt G2 GLab, bwa (s + s') = bwa s + bwa s' := fun _ _ => rfl
  have sc : ∀ s s' : PSt G2 GLab, bwc (s + s') = bwc s + bwc s' := fun _ _ => rfl
  refine ⟨?_, ?_⟩
  · rw [run_split, sa, lp_add, cnotL_clean_a]
    rfl
  · rw [run_split, sc, lp_add, cnotL_clean_c]
    rfl

theorem waitL (o b : Bool) (F' : GLab → PF) (ω' : GLab → Bool) (s : PSt G1 GLab) :
    lp o (bw1 (CSSTower.run (BSTower.gBasis b) (progG waitOpL) F' ω' s)) =
      lp o (bw1 s) + eWait o b F' := by
  rw [run_split, show ∀ s s' : PSt G1 GLab, bw1 (s + s') = bw1 s + bw1 s' from fun _ _ => rfl,
    lp_add, waitL_clean]
  rfl

variable {l : L} {b : Bool}

/-- The faults of a CSS gadget, on its local labels. -/
abbrev Fe (F : MSite P → PF) (l : L) : GLab → PF := fun g => F (gsm P l (emb g))

theorem basis_emb (hβ : ∀ g, βf (gsm P l g) = lB b g.2) :
    (fun g => βf (gsm P l (emb g))) = BSTower.gBasis b := funext fun g => by rw [hβ, lB_emb]

theorem phL_emb (ω : MSite P × Bool → Bool) (l : L) :
    phL (fun g => ω (gsm P l (emb g), false)) = phTm P ω l := rfl

/-- The block of a one-block CSS gadget, through its local run. -/
theorem bw_css1 (hβ : ∀ g, βf (gsm P l g) = lB b g.2) (q : Q) (f : GLab → Op G1)
    (s : St (MQ P) (MSite P)) :
    bwm (run βf (placeC P l (ι1m P q l) (ι1m_injective P q l) f ++ padP P l) F ω s) q =
      bw1 (CSSTower.run (BSTower.gBasis b) (progG f) (Fe F l) (fun g => ω (gsm P l (emb g), false))
        ⟨s.v ∘ ι1m P q l, fun g => s.r (gsm P l (emb g))⟩) := by
  funext p
  rw [run_append, bwm, (run_padP l _).1 _ (by simp [dum])]
  have h := congrArg (fun t : St G1 GLab => t.v (.inl p))
    (placeC_loc (βf := βf) (F := F) (ω := ω) l (ι1m P q l) (ι1m_injective P q l) f s)
  rw [basis_emb hβ] at h
  exact h

/-- **The preparation gadget**: the codeword of `0` or of the fresh bit `phTm`, up to the error
of its faults. -/
theorem gadM_prep (o : Bool) (hβ : ∀ g, βf (gsm P l g) = lB b g.2) (q : Q)
    (s : St (MQ P) (MSite P)) :
    lp o (bwm (run βf (gadM P l (xor b o) (.css (.prep q))) F ω s) q) =
      cst3 (if b then phTm P ω l else 0) + ePrep o b (Fe F l) := by
  change lp o (bwm (run βf (placeC P l (ι1m P q l) _ (prepOpL (xor b o)) ++ padP P l) F ω s) q) =
    _
  rw [bw_css1 hβ, prepL]
  rfl

/-- **The measurement gadget**: basis `false` keeps the logical word and records it, basis
`true` adds the fresh bit `phTm`, up to the errors of its faults. -/
theorem gadM_meas (o : Bool) (hβ : ∀ g, βf (gsm P l g) = lB b g.2) (q : Q)
    (s : St (MQ P) (MSite P)) :
    lp o (bwm (run βf (gadM P l (xor b o) (.css (.meas q))) F ω s) q) =
      lp o (bwm s q) + cst3 (if b then phTm P ω l else 0) + eMeasD o b (Fe F l) ∧
    (b = false → mRecM P l (run βf (gadM P l (xor b o) (.css (.meas q))) F ω s).r =
      lp o (bwm s q) + eMeasR o (Fe F l)) := by
  change lp o (bwm (run βf (placeC P l (ι1m P q l) _ (measOpL (xor b o)) ++ padP P l) F ω s)
    q) = _ ∧ (b = false → mRecM P l (run βf (placeC P l (ι1m P q l) _ (measOpL (xor b o)) ++
      padP P l) F ω s).r = _)
  refine ⟨?_, fun hb => ?_⟩
  · rw [bw_css1 hβ, (measL o b _ _ _).1]
    rfl
  · have h := congrArg (fun t : St G1 GLab => fun ℓ : Fin 3 => t.r (ℓ, 4))
      (placeC_loc (βf := βf) (F := F) (ω := ω) l (ι1m P q l) (ι1m_injective P q l)
        (measOpL (xor b o)) s)
    rw [basis_emb hβ] at h
    simp only at h
    rw [(measL o b _ _ _).2 hb] at h
    funext ℓ
    rw [mRecM, run_append, (run_padP l _).2.1]
    exact congrFun h ℓ

theorem bw_css2a (hβ : ∀ g, βf (gsm P l g) = lB b g.2) {a c : Q} (h : a ≠ c)
    (s : St (MQ P) (MSite P)) :
    bwm (run βf (placeC P l (ι2m P a c l) (ι2m_injective P h l) cnotOpL ++ padP P l) F ω s) a =
      bwa (CSSTower.run (BSTower.gBasis b) (progG cnotOpL) (Fe F l)
        (fun g => ω (gsm P l (emb g), false)) ⟨s.v ∘ ι2m P a c l, fun g => s.r (gsm P l (emb g))⟩)
    ∧ bwm (run βf (placeC P l (ι2m P a c l) (ι2m_injective P h l) cnotOpL ++ padP P l) F ω s) c =
      bwc (CSSTower.run (BSTower.gBasis b) (progG cnotOpL) (Fe F l)
        (fun g => ω (gsm P l (emb g), false)) ⟨s.v ∘ ι2m P a c l, fun g => s.r (gsm P l (emb g))⟩)
    := by
  have h' := placeC_loc (βf := βf) (F := F) (ω := ω) l (ι2m P a c l) (ι2m_injective P h l)
    cnotOpL s
  rw [basis_emb hβ] at h'
  refine ⟨funext fun p => ?_, funext fun p => ?_⟩
  · rw [run_append, bwm, (run_padP l _).1 _ (by simp [dum])]
    exact congrArg (fun t : St G2 GLab => t.v (.inl (.inl p))) h'
  · rw [run_append, bwm, (run_padP l _).1 _ (by simp [dum])]
    exact congrArg (fun t : St G2 GLab => t.v (.inl (.inr p))) h'

/-- **The `CNOT` gadget**: a logical `CNOT` (from `a` to `c` for basis `false`) on the logical
words, up to the errors of its faults. -/
theorem gadM_cnot (o d : Bool) (hβ : ∀ g, βf (gsm P l g) = lB b g.2) {a c : Q} (h : a ≠ c)
    (s : St (MQ P) (MSite P)) :
    lp o (bwm (run βf (gadM P l d (.css (.cnot a c h))) F ω s) a) =
      lp o (bwm s a) + (if b then lp o (bwm s c) else 0) + eCnotA o b (Fe F l) ∧
    lp o (bwm (run βf (gadM P l d (.css (.cnot a c h))) F ω s) c) =
      lp o (bwm s c) + (if b then 0 else lp o (bwm s a)) + eCnotC o b (Fe F l) := by
  obtain ⟨ha, hc⟩ := bw_css2a (F := F) (ω := ω) hβ h s
  change lp o (bwm (run βf (placeC P l (ι2m P a c l) _ cnotOpL ++ padP P l) F ω s) a) = _ ∧
    lp o (bwm (run βf (placeC P l (ι2m P a c l) _ cnotOpL ++ padP P l) F ω s) c) = _
  rw [ha, hc, (cnotL o b _ _ _).1, (cnotL o b _ _ _).2]
  exact ⟨rfl, rfl⟩

/-- **The wait gadget** keeps the logical word, up to the error of its faults. -/
theorem gadM_wait (o d : Bool) (hβ : ∀ g, βf (gsm P l g) = lB b g.2) (q : Q)
    (s : St (MQ P) (MSite P)) :
    lp o (bwm (run βf (gadM P l d (.css (.wait q))) F ω s) q) =
      lp o (bwm s q) + eWait o b (Fe F l) := by
  change lp o (bwm (run βf (placeC P l (ι1m P q l) _ waitOpL ++ padP P l) F ω s) q) = _
  rw [bw_css1 hβ, waitL]
  rfl

theorem mem_placeC {X : Type} {l : L} {ι : X → MQ P} {hι : Function.Injective ι}
    {f : GLab → Op X} {x : MSite P × MOp (MQ P)} (hx : x ∈ placeC P l ι hι f) :
    ∃ g, x.1 = gsm P l (emb g) ∧ x.2 = .css ((f g).map ι hι) := by
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
  obtain ⟨g, -, rfl⟩ := List.mem_map.mp hy
  exact ⟨g, rfl, rfl⟩

theorem isMeas_prepOpL : ∀ (d : Bool) (g : GLab), (MOp.css (prepOpL d g)).isMeas = false := by
  decide

theorem isMeas_cnotOpL : ∀ g : GLab, (MOp.css (cnotOpL g)).isMeas = false := by
  decide

theorem isMeas_waitOpL : ∀ g : GLab, (MOp.css (waitOpL g)).isMeas = false := by
  decide

theorem isMeas_measOpL : ∀ (d : Bool) (g : GLab), (MOp.css (measOpL d g)).isMeas = true →
    g.2 = 4 := by
  decide

/-- **A CSS gadget writes no log, and no record unless it is a measurement of basis `false`.** -/
theorem gadM_css_rc (hβ : ∀ g, βf (gsm P l g) = lB b g.2) (d : Bool) (op : Op Q)
    (s : St (MQ P) (MSite P)) :
    (run βf (gadM P l d (.css op)) F ω s).c = s.c ∧
    ((∀ q, op = .meas q → b = true) → (run βf (gadM P l d (.css op)) F ω s).r = s.r) := by
  have hc : ∀ x ∈ gadM P l d (.css op), ∀ a c h g, x.2 = MOp.cg a c h g → βf x.1 = true := by
    intro x hx a c h g hg
    cases op <;> rcases List.mem_append.mp hx with hx | hx <;>
    first
    | (obtain ⟨g', -, he⟩ := mem_placeC hx
       rw [he] at hg
       cases hg)
    | (obtain ⟨z, -, rfl⟩ := List.mem_map.mp hx
       cases hg)
  have hpad : ∀ x ∈ padP P l, x.2.isMeas = false := fun x hx => by
    obtain ⟨z, -, rfl⟩ := List.mem_map.mp hx
    rfl
  refine ⟨run_c_eq hc s, fun hm => run_r_eq (fun x hx q hq => ?_) s⟩
  have hq' : x.2.isMeas = true := by rw [hq]; rfl
  cases op with
  | prep q₀ =>
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨g, -, he⟩ := mem_placeC hx
      rw [he, MOp.isMeas_css_map, isMeas_prepOpL] at hq'
      cases hq'
    · rw [hpad x hx] at hq'
      cases hq'
  | cnot a c h =>
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨g, -, he⟩ := mem_placeC hx
      rw [he, MOp.isMeas_css_map, isMeas_cnotOpL] at hq'
      cases hq'
    · rw [hpad x hx] at hq'
      cases hq'
  | wait q₀ =>
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨g, -, he⟩ := mem_placeC hx
      rw [he, MOp.isMeas_css_map, isMeas_waitOpL] at hq'
      cases hq'
    · rw [hpad x hx] at hq'
      cases hq'
  | meas q₀ =>
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨g, h1, he⟩ := mem_placeC hx
      rw [he, MOp.isMeas_css_map] at hq'
      have h4 := isMeas_measOpL d g hq'
      rw [h1, hβ, lB_emb, hm q₀ rfl]
      obtain ⟨ℓ, i⟩ := g
      simp only at h4
      subst h4
      rfl
    · rw [hpad x hx] at hq'
      cases hq'

/-! #### The gadget of a classical gate -/

/-- **The gadget of a classical gate, through its local run** (`MFQ.cgProg`). -/
theorem cgGad_loc (hβ : ∀ g, βf (gsm P l g) = lB b g.2) (d : Bool) {a c : Q} (h : a ≠ c)
    (g : Bool → Bool → Bool × Bool) (s : St (MQ P) (MSite P)) :
    (run βf (gadM P l d (.cg a c h g)) F ω s).loc (ιgm P a c l) (gsm P l) =
      run (gB b) (cgProg d g) (fun x => F (gsm P l x)) (fun x => ω (gsm P l x.1, x.2))
        (s.loc (ιgm P a c l) (gsm P l)) := by
  have e := run_loc (ιgm P a c l) (ιgm_injective P h l) (gsm P l) (gsm_injective P l) βf
    (cgProg d g) F ω s
  have hb : βf ∘ gsm P l = gB b := funext fun x => hβ x
  rw [hb] at e
  exact e

theorem lwA_loc {a c : Q} (l : L) (o : Bool) (s : St (MQ P) (MSite P)) :
    lwA o (s.loc (ιgm P a c l) (gsm P l)).v = lp o (bwm s a) := rfl

theorem lwC_loc {a c : Q} (l : L) (o : Bool) (s : St (MQ P) (MSite P)) :
    lwC o (s.loc (ιgm P a c l) (gsm P l)).v = lp o (bwm s c) := rfl

/-- **The gadget of a classical gate writes no record**, and no log in the conjugate basis. -/
theorem gadM_cg_rc (hβ : ∀ g, βf (gsm P l g) = lB b g.2) (d : Bool) {a c : Q} (h : a ≠ c)
    (g : Bool → Bool → Bool × Bool) (s : St (MQ P) (MSite P)) :
    (run βf (gadM P l d (.cg a c h g)) F ω s).r = s.r ∧
    (b = true → (run βf (gadM P l d (.cg a c h g)) F ω s).c = s.c) ∧
    (∀ x : CGL, x.2 ≠ 12 → (run βf (gadM P l d (.cg a c h g)) F ω s).c (gsm P l x) =
      s.c (gsm P l x)) := by
  have hmem : ∀ x ∈ gadM P l d (.cg a c h g), ∃ y : CGL, x.1 = gsm P l y ∧
      x.2 = MOp.map (ιgm P a c l) (ιgm_injective P h l)
        (MOp.map (ιl d y.1) (ιl_injective d y.1) (cgLineOp g y.2)) := by
    intro x hx
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
    obtain ⟨ℓ, -, hz⟩ := List.mem_flatMap.mp hz
    obtain ⟨⟨_, i⟩, hi, rfl⟩ := List.mem_map.mp hz
    obtain ⟨i', -, he⟩ := List.mem_map.mp hi
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨(ℓ, i'), rfl, rfl⟩
  have hmeas : ∀ i : Fin 15, (cgLineOp g i).isMeas = false := by
    intro i
    fin_cases i <;> rfl
  have hcg : ∀ i : Fin 15, (cgLineOp g i).isCg = true → i = 12 := by
    intro i hi
    fin_cases i <;> first | rfl | cases hi
  refine ⟨run_r_eq (fun x hx q hq => ?_) s, fun hb => run_c_eq (fun x hx a' c' h' g' hg => ?_) s,
    fun y hy => run_c_of (fun x hx hxy hc => ?_) s⟩
  · obtain ⟨y, -, he⟩ := hmem x hx
    have := hmeas y.2
    rw [← MOp.isMeas_map (ιl d y.1) (ιl_injective d y.1), ← MOp.isMeas_map (ιgm P a c l)
      (ιgm_injective P h l), ← he, hq] at this
    cases this
  · obtain ⟨y, h1, he⟩ := hmem x hx
    have hc : (cgLineOp g y.2).isCg = true := by
      rw [← MOp.isCg_map (ιl d y.1) (ιl_injective d y.1), ← MOp.isCg_map (ιgm P a c l)
        (ιgm_injective P h l), ← he, hg]
      rfl
    rw [h1, hβ, hcg _ hc, hb]
    rfl
  · obtain ⟨y', h1, he⟩ := hmem x hx
    rw [h1] at hxy
    have hyy := gsm_injective P l hxy
    subst hyy
    have hc' : (cgLineOp g y'.2).isCg = true := by
      rw [← MOp.isCg_map (ιl d y'.1) (ιl_injective d y'.1), ← MOp.isCg_map (ιgm P a c l)
        (ιgm_injective P h l), ← he]
      exact hc
    exact absurd (hcg _ hc') hy

/-! #### The measurement-free EC gadget -/

/-- **The EC gadget of the link `k`, through its local run** (`MFQ.ecM`). -/
theorem ecPm_loc {o : Bool} (k : MLnk P) (hβ : ∀ e, βf (esm P k e) = ecB o e)
    (s : St (MQ P) (MSite P)) :
    (run βf (ecPm P k) F ω s).loc (ιEm P k) (esm P k) =
      run (ecB o) ecM (fun e => F (esm P k e)) (fun x => ω (esm P k x.1, x.2))
        (s.loc (ιEm P k) (esm P k)) := by
  have e := run_loc (ιEm P k) (ιEm_injective P k) (esm P k) (esm_injective P k) βf ecM F ω s
  have hb : βf ∘ esm P k = ecB o := funext fun x => hβ x
  rw [hb] at e
  exact e

theorem dwm_loc (k : MLnk P) (s : St (MQ P) (MSite P)) :
    dwm (s.loc (ιEm P k) (esm P k)).v = bwm s k.val.2 := rfl

set_option maxRecDepth 100000 in
theorem isMeas_ecM : ∀ x ∈ ecM, x.2.isMeas = false := by
  decide

/-- **The EC gadget writes no record**, and acts on its block, its ancillas and its log only. -/
theorem ecPm_local (k : MLnk P) (s : St (MQ P) (MSite P)) :
    (run βf (ecPm P k) F ω s).r = s.r ∧
    (∀ q, q ≠ k.val.2 → bwm (run βf (ecPm P k) F ω s) q = bwm s q) ∧
    (∀ u, (∀ p, u ≠ .inl (k.val.2, p)) → (∀ y, u ≠ .inr (.inr (k, y))) →
      (run βf (ecPm P k) F ω s).v u = s.v u) ∧
    (∀ l', (∀ e, l' ≠ esm P k e) → (run βf (ecPm P k) F ω s).c l' = s.c l') := by
  refine ⟨run_r_eq (fun x hx q hq => ?_) s, fun q hq => funext fun p => ?_,
    fun u h1 h2 => run_v_of_notMem (fun x hx hu => ?_) s, fun l' hl' => run_c_of_notMem ?_ s⟩
  · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
    have h1 := isMeas_ecM z hz
    have h2 : (MOp.map (ιEm P k) (ιEm_injective P k) z.2).isMeas = true := by
      simp only at hq
      rw [hq]
      rfl
    rw [MOp.isMeas_map, h1] at h2
    cases h2
  · refine run_v_of_notMem (fun x hx hu => ?_) s
    rcases supp_ecPm hx hu with ⟨p', he⟩ | ⟨y, he⟩
    · simp only [Sum.inl.injEq, Prod.mk.injEq] at he
      exact hq he.1
    · simp at he
  · rcases supp_ecPm hx hu with ⟨p', he⟩ | ⟨y, he⟩
    · exact h1 _ he
    · exact h2 _ he
  · intro hm
    rw [ecPm_fst] at hm
    obtain ⟨e, -, he⟩ := List.mem_map.mp hm
    exact hl' e he.symm

/-- **The measurement-free EC gadget of the link `k`** in the X picture (orientation `o`):
fault-free it maps its block to the codeword of the majority of its input (ECRP) and, on a
codeword, logs `(0, 0)`; with at most one fault it maps a codeword to a word within one error of
it (ECCP). -/
theorem ecPm_x {o : Bool} (k : MLnk P) (hβ : ∀ e, βf (esm P k e) = ecB o e)
    (s : St (MQ P) (MSite P)) :
    ((∀ e, F (esm P k e) = 0) →
      lp o (bwm (run βf (ecPm P k) F ω s) k.val.2) = cst3 (maj3 (lp o (bwm s k.val.2)))) ∧
    (∀ x, lp o (bwm s k.val.2) = cst3 x → SingleOn F (esm P k) →
      maj3 (lp o (bwm (run βf (ecPm P k) F ω s) k.val.2)) = x) ∧
    ((∀ e, F (esm P k e) = 0) → (∃ x, lp o (bwm s k.val.2) = cst3 x) →
      (∀ e, s.c (esm P k e) = 0) → ∀ e, (run βf (ecPm P k) F ω s).c (esm P k e) = 0) := by
  have h := ecPm_loc (F := F) (ω := ω) k hβ s
  have hw : bwm (run βf (ecPm P k) F ω s) k.val.2 = dwm (run (ecB o) ecM (fun e => F (esm P k e))
      (fun x => ω (esm P k x.1, x.2)) (s.loc (ιEm P k) (esm P k))).v := by
    rw [← h]
    rfl
  obtain ⟨E1, E2⟩ := ecM_x o (fun e => F (esm P k e)) (fun x => ω (esm P k x.1, x.2))
    (s.loc (ιEm P k) (esm P k))
  refine ⟨fun hc => by rw [hw, E1 hc]; rfl, fun x hx ⟨e₀, he₀⟩ => ?_, fun hc ⟨x, hx⟩ h0 e => ?_⟩
  · have := E2 x hx e₀ he₀
    rw [maj3_add_cst3, ← hw] at this
    revert this
    cases maj3 (lp o (bwm (run βf (ecPm P k) F ω s) k.val.2)) <;> cases x <;> simp
  · have hF : (fun e => F (esm P k e)) = 0 := funext hc
    have h' : (run βf (ecPm P k) F ω s).c (esm P k e) = (run (ecB o) ecM (fun e => F (esm P k e))
        (fun x => ω (esm P k x.1, x.2)) (s.loc (ιEm P k) (esm P k))).c e :=
      congrArg (fun t : St EQm ELm => t.c e) h
    rw [h', hF, ecM_c o (fun x => ω (esm P k x.1, x.2)) (s.loc (ιEm P k) (esm P k)) hx
      fun e => h0 e]
    exact h0 e

end Placed

end MFQ
