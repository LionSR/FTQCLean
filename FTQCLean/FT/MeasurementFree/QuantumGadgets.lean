/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MeasurementFree.QuantumModel

/-!
# A measurement-free error-correction gadget for the Bacon–Shor code

Gottesman's Section 15.3.1 asks for error correction without measurements: the syndrome is
computed coherently into fresh ancillas and the correction is applied by classical reversible
(Toffoli-type) gates controlled by these ancillas. This file builds such a gadget for the
`[[9, 1, 3]]` Bacon–Shor code in the circuit class of `FTQCLean.FT.MeasurementFree.QuantumModel`
(CSS locations and dephased classical gates) and proves its fault-tolerance properties for
`t = 1` (ECCP and ECRP), together with a measurement-free gadget for an arbitrary two-bit
classical gate on two encoded blocks.

## The measurement-free EC gadget (`MFQ.ecM`, 192 locations)

Orientation `o` and the code are those of `FTQCLean.FT.Tower.BaconShorTower` (`BSTower.lp`,
`BSTower.synW`, `BSTower.corrS`). The gadget is

1. two rounds of the twelve weight-two gauge checks of Aliferis and Cross (`MFQ.roundM`), each a
   fresh ancilla coupled to its pair by two `CNOT`s and **never measured**;
2. for each direction `t`, each line `c` and each round `r`, two fresh **accumulators** receive by
   `CNOT`s the sums of the three gauge ancillas of the two stabilizer bits of the round
   (`MFQ.accPhR`): every line gets its own copies of the two syndromes;
3. for each direction and line, a **coherent decoder** of three dephased classical gates on its
   accumulators (`MFQ.decOp`): `a₀ := a₀ ∨ a₁` (the first round saw a syndrome),
   `b₀ := corrS (b₀, b₁) c` (the correction of the second syndrome on the line `c`),
   `b₀ := a₀ ∧ b₀` (a Toffoli gate), and a `CNOT` from `b₀` onto the first qubit of the line.

This is the Aliferis–Cross decoding rule ("if the first syndrome is trivial do nothing, else
correct by the second one") computed coherently. The checks, accumulators and decoders of
direction `t` have basis `t xor o` (`MFQ.ecB`), so that the X picture of the orientation `o` is
the Z picture of the orientation `!o`, and the analysis of one picture for every orientation
covers both. In the X picture the decoders of the other direction only dephase their own
accumulators.

## The classical-gate gadget (`MFQ.cgProg`, 45 locations)

For a location `cg a c g` of a circuit of the class: on each line of the two blocks (the lines of
direction `b xor o` for basis `b`), the two line parities are copied into two fresh ancillas,
removed from the blocks by a `CNOT` onto their first qubits, `g` acts on the two ancillas (a
dephased classical gate), and the results are added back. In the computational basis every line
computes `g` on its two parities, whatever the faults of the other lines (`MFQ.cg_false`); in the
conjugate basis the gadget adds a fresh random logical bit to each block (`MFQ.cg_true`), which
is the dephasing of the encoded gate.

## Main statements

* `MFQ.ecM_x`: **ECCP and ECRP of the measurement-free EC gadget** (`t = 1`, X picture, every
  orientation): fault-free it maps any input to the codeword of its majority; with one faulty
  location it maps a codeword to a word within one error of it.
* `MFQ.roundM_single`, `MFQ.accFold`, `MFQ.decFold`, `MFQ.decFold_one`: the rounds, the
  accumulation and the decoders.
* `MFQ.cg_false`, `MFQ.cg_true`: the classical-gate gadget, both bases, with the inputs seen by its
  classical gates; `MFQ.run_loc_flatMap`: disjoint placed copies of a program.

## Restrictions

The model is the phase-space model of the class (Pauli faults fixed per realization, uniform
tape); `t = 1` and the `3 × 3` Bacon–Shor code only. The simulation `FT(C)` of a whole circuit of
the class with these gadgets, its Lemma 14.5 and the tower are not formalized here.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.3.1 (measurement-free fault tolerance, pp. 286–289), Definitions 14.2–14.4 (ECRP,
ECCP); P. Aliferis, A. W. Cross, Phys. Rev. Lett. 98, 220502 (2007); D. Aharonov,
M. Ben-Or, Proc. STOC 1997 (coherent error correction).
-/

open Finset

set_option synthInstance.maxSize 1024

namespace MFQ

open CSSTower PhaseTower BSTower

/-! ### The local qubits and labels -/

/-- **The accumulators** `(t, c, r, k)`: for the checks of direction `t`, the copy for the line
`c` of the bit `k` of the syndrome of the round `r`. -/
abbrev Acc : Type := Bool × Fin 3 × Fin 2 × Fin 2

/-- The local qubits of the gadget: the data block, one ancilla per gauge check, and the
accumulators. -/
abbrev EQm : Type := Pos ⊕ Chk ⊕ Acc

/-- The labels of the gadget: three locations per gauge check, four per accumulator, four per
decoder of a line. -/
abbrev ELm : Type := (Chk × Fin 3) ⊕ (Acc × Fin 4) ⊕ (Bool × Fin 3 × Fin 4)

/-- A data qubit. -/
def dat (p : Pos) : EQm := .inl p

/-- The ancilla of a gauge check. -/
def anc (c : Chk) : EQm := .inr (.inl c)

/-- An accumulator. -/
def acc (a : Acc) : EQm := .inr (.inr a)

/-- **A gauge check without measurement** (three locations): the ancilla is prepared and
coupled to the two qubits of the pair; it is never measured. -/
def chkOpM (c : Chk) : Fin 3 → Op EQm
  | 0 => .prep (anc c)
  | 1 => .cnot (dat (p1 c)) (anc c) (by simp [dat, anc])
  | 2 => .cnot (dat (p2 c)) (anc c) (by simp [dat, anc])

/-- The round `r` of gauge checks. -/
def roundM (r : Fin 2) : List (ELm × Op EQm) :=
  (roundList r).flatMap fun c => (List.finRange 3).map fun i => (.inl (c, i), chkOpM c i)

/-- The gauge check read by the accumulator `a` at its step `m`. -/
def src (a : Acc) (m : Fin 3) : Chk := (a.2.2.1, a.1, a.2.2.2, m)

/-- **An accumulator** (four locations): prepared, then the sum of the three gauge ancillas of
its syndrome bit is copied into it. -/
def accOp (a : Acc) : Fin 4 → Op EQm
  | 0 => .prep (acc a)
  | 1 => .cnot (anc (src a 0)) (acc a) (by simp [anc, acc])
  | 2 => .cnot (anc (src a 1)) (acc a) (by simp [anc, acc])
  | 3 => .cnot (anc (src a 2)) (acc a) (by simp [anc, acc])

/-- The accumulators of the round `r`, in order. -/
def accListR (r : Fin 2) : List Acc :=
  [false, true].flatMap fun t => (List.finRange 3).flatMap fun c =>
    (List.finRange 2).map fun k => (t, c, r, k)

/-- The program of an accumulator. -/
def chunk (a : Acc) : List (ELm × Op EQm) :=
  (List.finRange 4).map fun i => (.inr (.inl (a, i)), accOp a i)

/-- The accumulation of the syndromes of the round `r`. -/
def accPhR (r : Fin 2) : List (ELm × Op EQm) :=
  (accListR r).flatMap chunk

/-- **The linear part of the gadget**: the two rounds of gauge checks and the accumulation. -/
def linM : List (ELm × Op EQm) :=
  roundM 0 ++ (roundM 1 ++ (accPhR 0 ++ accPhR 1))

/-- The classical gate `(x, y) ↦ (x ∨ y, y)`. -/
def gOr : Bool → Bool → Bool × Bool := fun x y => (x || y, y)

/-- The classical gate writing the correction of the line `c` for the syndrome `(x, y)`. -/
def gCor (c : Fin 3) : Bool → Bool → Bool × Bool := fun x y => (corrS ![x, y] c, y)

/-- The classical gate `(x, y) ↦ (x, x ∧ y)` (a Toffoli gate onto a fresh bit, in place). -/
def gAnd : Bool → Bool → Bool × Bool := fun x y => (x, x && y)

/-- **The coherent decoder of the line `c`** for the checks of direction `t` (four locations):
`a₀ := a₀ ∨ a₁` (the first round saw a syndrome), `b₀ := corrS (b₀, b₁) c` (the correction of
the second syndrome on the line `c`), `b₀ := a₀ ∧ b₀`, and a `CNOT` from `b₀` onto the first
qubit of the line `c`. -/
def decOp (t : Bool) (c : Fin 3) : Fin 4 → MOp EQm
  | 0 => .cg (acc (t, c, 0, 0)) (acc (t, c, 0, 1)) (by simp [acc]) gOr
  | 1 => .cg (acc (t, c, 1, 0)) (acc (t, c, 1, 1)) (by simp [acc]) (gCor c)
  | 2 => .cg (acc (t, c, 0, 0)) (acc (t, c, 1, 0)) (by simp [acc]) gAnd
  | 3 => .css (.cnot (acc (t, c, 1, 0)) (dat (cell t c 0)) (by simp [acc, dat]))

/-- The decoder of a line. -/
def decLine (t : Bool) (c : Fin 3) : List (ELm × MOp EQm) :=
  (List.finRange 4).map fun i => (.inr (.inr (t, c, i)), decOp t c i)

/-- The lines of the decoders, in order. -/
def lineList : List (Bool × Fin 3) :=
  [false, true].flatMap fun t => (List.finRange 3).map fun c => (t, c)

/-- The decoding phase. -/
def decPh : List (ELm × MOp EQm) :=
  lineList.flatMap fun x => decLine x.1 x.2

/-- **The measurement-free EC gadget** (192 locations). -/
def ecM : List (ELm × MOp EQm) :=
  ofCSS linM ++ decPh

/-- **The bases of the gadget** in the orientation `o`: the checks, accumulators and decoders of
direction `o` act in the computational basis (they extract and correct the errors of the X
picture), the others in the conjugate basis. -/
def ecB (o : Bool) : ELm → Bool
  | .inl (c, _) => xor c.2.1 o
  | .inr (.inl (a, _)) => xor a.1 o
  | .inr (.inr (t, _, _)) => xor t o

set_option maxRecDepth 100000 in
theorem nodup_ecM : (ecM.map Prod.fst).Nodup := by
  decide

set_option maxRecDepth 100000 in
theorem mem_ecM (e : ELm) : e ∈ ecM.map Prod.fst := by
  have h : ∀ e : ELm, (ecM.map Prod.fst).contains e = true := by decide
  simpa using h e

theorem card_ELm : Fintype.card ELm = 192 := by
  simp [Fintype.card_sum, Fintype.card_prod]

/-! ### The rounds of gauge checks -/

/-- The data block of a local state. -/
def dwm (v : EQm → Bool) : Pos → Bool := fun p => v (dat p)

/-- **The syndrome held by the ancillas of the round `r`** (orientation `o`): for each pair of
adjacent lines of direction `o`, the sum of the three ancillas of the checks between them. -/
def sigm (o : Bool) (r : Fin 2) (v : EQm → Bool) : Fin 2 → Bool :=
  fun k => v (anc (r, o, k, 0)) + v (anc (r, o, k, 1)) + v (anc (r, o, k, 2))

theorem roundM0_lp (o : Bool) (ω : ELm → Bool) (s : PSt EQm ELm) :
    lp o (dwm (CSSTower.run (ecB o) (roundM 0) 0 ω s).v) = lp o (dwm s.v) := by
  funext k
  cases o <;> fin_cases k <;>
    simp [dwm, dat, anc, BSTower.lp, cell, roundM, roundList, chkOpM, p1, p2, ecB,
        CSSTower.run_cons,
      CSSTower.step, List.finRange_succ] <;> grind

theorem roundM1_lp (o : Bool) (ω : ELm → Bool) (s : PSt EQm ELm) :
    lp o (dwm (CSSTower.run (ecB o) (roundM 1) 0 ω s).v) = lp o (dwm s.v) := by
  funext k
  cases o <;> fin_cases k <;>
    simp [dwm, dat, anc, BSTower.lp, cell, roundM, roundList, chkOpM, p1, p2, ecB,
        CSSTower.run_cons,
      CSSTower.step, List.finRange_succ] <;> grind

theorem roundM0_sig (o : Bool) (ω : ELm → Bool) (s : PSt EQm ELm) :
    sigm o 0 (CSSTower.run (ecB o) (roundM 0) 0 ω s).v = synW (lp o (dwm s.v)) := by
  funext k
  cases o <;> fin_cases k <;>
    simp [dwm, dat, anc, sigm, BSTower.lp, cell, roundM, roundList, chkOpM, p1, p2, ecB,
      CSSTower.run_cons, CSSTower.step, List.finRange_succ, synW] <;> grind

theorem roundM1_sig (o : Bool) (ω : ELm → Bool) (s : PSt EQm ELm) :
    sigm o 1 (CSSTower.run (ecB o) (roundM 1) 0 ω s).v = synW (lp o (dwm s.v)) := by
  funext k
  cases o <;> fin_cases k <;>
    simp [dwm, dat, anc, sigm, BSTower.lp, cell, roundM, roundList, chkOpM, p1, p2, ecB,
      CSSTower.run_cons, CSSTower.step, List.finRange_succ, synW] <;> grind

/-- **One fault in a round of gauge checks** leaves at most one error on the logical word. -/
theorem roundM_single : ∀ (o : Bool) (r : Fin 2) (c : Chk) (i : Fin 3) (x : PF),
    maj3 (lp o (dwm (CSSTower.run (ecB o) (roundM r) (Pi.single (.inl (c, i)) x) 0 0).v)) =
      false := by
  unfold dwm
  decide +kernel

/-! ### The accumulation -/

/-- The sum of the three gauge ancillas read by an accumulator. -/
def accSum (a : Acc) (v : EQm → Bool) : Bool :=
  v (anc (src a 0)) + v (anc (src a 1)) + v (anc (src a 2))

theorem chunk_o_eq {o : Bool} {a : Acc} (ha : a.1 = o) (ω : ELm → Bool) (s : PSt EQm ELm) :
    (CSSTower.run (ecB o) (chunk a) 0 ω s).v = Function.update s.v (acc a) (accSum a s.v) := by
  obtain ⟨t, c, r, k⟩ := a
  simp only at ha
  subst ha
  funext u
  by_cases hu : u = acc (t, c, r, k)
  · subst hu
    simp [chunk, accOp, accSum, src, ecB, CSSTower.run_cons, CSSTower.step, List.finRange_succ,
      acc, anc]
  · rw [Function.update_of_ne hu]
    simp [chunk, accOp, ecB, CSSTower.run_cons, CSSTower.step, List.finRange_succ,
      Function.update_eq_self, Function.update_of_ne hu]

theorem chunk_o {o : Bool} {a : Acc} (ha : a.1 = o) (ω : ELm → Bool) (s : PSt EQm ELm) :
    (CSSTower.run (ecB o) (chunk a) 0 ω s).v (acc a) = accSum a s.v ∧
      ∀ u, u ≠ acc a → (CSSTower.run (ecB o) (chunk a) 0 ω s).v u = s.v u := by
  rw [chunk_o_eq ha]
  exact ⟨Function.update_self _ _ _, fun u hu => Function.update_of_ne hu _ _⟩

theorem supp_chunk (a : Acc) : ∀ x ∈ chunk a, ∀ u ∈ x.2.supp,
    u = acc a ∨ ∃ m, u = anc (src a m) := by
  obtain ⟨t, c, r, k⟩ := a
  revert t c r k
  decide

/-- **The fault-free accumulation of a list of accumulators** (X picture, orientation `o`) keeps
the data and the ancillas of direction `o` and writes into every accumulator of direction `o`
the sum of its three ancillas. -/
theorem accFold (o : Bool) (ω : ELm → Bool) : ∀ (l : List Acc), l.Nodup → ∀ (s : PSt EQm ELm),
    (∀ p, (CSSTower.run (ecB o) (l.flatMap chunk) 0 ω s).v (dat p) = s.v (dat p)) ∧
    (∀ ch : Chk, ch.2.1 = o →
      (CSSTower.run (ecB o) (l.flatMap chunk) 0 ω s).v (anc ch) = s.v (anc ch)) ∧
    ∀ a ∈ l, a.1 = o → (CSSTower.run (ecB o) (l.flatMap chunk) 0 ω s).v (acc a) = accSum a s.v
  | [], _, s => ⟨fun _ => rfl, fun _ _ => rfl, fun _ h => absurd h List.not_mem_nil⟩
  | a :: l, hl, s => by
    rw [List.nodup_cons] at hl
    rw [List.flatMap_cons, CSSTower.run_append]
    set s1 := CSSTower.run (ecB o) (chunk a) 0 ω s
    obtain ⟨i1, i2, i3⟩ := accFold o ω l hl.2 s1
    have hd : ∀ p, s1.v (dat p) = s.v (dat p) := fun p =>
      CSSTower.run_v_of_notMem (fun x hx hu => by
        rcases supp_chunk a x hx _ hu with h | ⟨m, h⟩ <;> simp [dat, acc, anc] at h) s
    have ha : ∀ ch : Chk, ch.2.1 = o → s1.v (anc ch) = s.v (anc ch) := by
      intro ch hch
      by_cases hao : a.1 = o
      · exact (chunk_o hao ω s).2 _ (by simp [anc, acc])
      · refine CSSTower.run_v_of_notMem (fun x hx hu => ?_) s
        rcases supp_chunk a x hx _ hu with h | ⟨m, h⟩
        · simp [anc, acc] at h
        · simp only [anc, src, Sum.inr.injEq, Sum.inl.injEq] at h
          rw [h] at hch
          exact hao hch
    have hsum : ∀ b : Acc, b.1 = o → accSum b s1.v = accSum b s.v := fun b hb => by
      simp only [accSum, ha (src b 0) hb, ha (src b 1) hb, ha (src b 2) hb]
    refine ⟨fun p => (i1 p).trans (hd p), fun ch hch => (i2 ch hch).trans (ha ch hch),
      fun b hb hbo => ?_⟩
    rcases List.mem_cons.mp hb with rfl | hb
    · rw [CSSTower.run_v_of_notMem, (chunk_o hbo ω s).1]
      intro x hx hu
      obtain ⟨b', hb', hx'⟩ := List.mem_flatMap.mp hx
      rcases supp_chunk b' x hx' _ hu with h | ⟨m, h⟩
      · simp only [acc, Sum.inr.injEq] at h
        exact hl.1 (h ▸ hb')
      · simp [acc, anc] at h
    · rw [i3 b hb hbo, hsum b hbo]

theorem accPhR_eq (r : Fin 2) : accPhR r = (accListR r).flatMap chunk := rfl

theorem nodup_accListR (r : Fin 2) : (accListR r).Nodup := by
  revert r
  decide

theorem mem_accListR (o : Bool) (c : Fin 3) (r : Fin 2) (k : Fin 2) :
    (o, c, r, k) ∈ accListR r := by
  revert o c r k
  decide

/-- The accumulation of one round does not touch the ancillas and accumulators of the other. -/
theorem notMem_supp_accPhR (r : Fin 2) (x : ELm × Op EQm) (hx : x ∈ accPhR r) (t : Bool)
    (c : Fin 3) (k : Fin 2) (ch : Chk) (hch : ch.1 ≠ r) :
    acc (t, c, ch.1, k) ∉ x.2.supp ∧ anc ch ∉ x.2.supp ∧ ∀ p, dat p ∉ x.2.supp := by
  obtain ⟨a, ha, hx⟩ := List.mem_flatMap.mp hx
  have har : a.2.2.1 = r := by
    have h : ∀ r : Fin 2, ∀ a ∈ accListR r, a.2.2.1 = r := by decide
    exact h r a ha
  refine ⟨fun hu => ?_, fun hu => ?_, fun p hu => ?_⟩
  · rcases supp_chunk a x hx _ hu with h | ⟨m, h⟩
    · simp only [acc, Sum.inr.injEq] at h
      exact hch (by rw [← har, ← h])
    · simp [acc, anc] at h
  · rcases supp_chunk a x hx _ hu with h | ⟨m, h⟩
    · simp [acc, anc] at h
    · simp only [anc, src, Sum.inr.injEq, Sum.inl.injEq] at h
      exact hch (by rw [← har, h])
  · rcases supp_chunk a x hx _ hu with h | ⟨m, h⟩ <;> simp [acc, anc, dat] at h

/-! ### The coherent decoders -/

/-- The correction written by the decoder of the line `c` from the two syndromes `(a₀, a₁)` and
`(b₀, b₁)` of its accumulators. -/
def decF (c : Fin 3) (a₀ a₁ b₀ b₁ : Bool) : Bool :=
  (a₀ || a₁) && corrS ![b₀, b₁] c

/-- The corrections of the decoders of direction `o`, from the accumulators. -/
def decW (o : Bool) (v : EQm → Bool) : W3 :=
  fun c => decF c (v (acc (o, c, 0, 0))) (v (acc (o, c, 0, 1))) (v (acc (o, c, 1, 0)))
    (v (acc (o, c, 1, 1)))

/-- The line of direction `o` through a position. -/
def lineIdx (o : Bool) (p : Pos) : Fin 3 := if o then p.2 else p.1

theorem lp_single : ∀ (o : Bool) (p : Pos) (δ : Bool),
    lp o (Pi.single p δ) = Pi.single (lineIdx o p) δ := by
  decide

theorem maj3_single : ∀ (j : Fin 3) (δ : Bool), maj3 (Pi.single j δ) = false := by
  decide

theorem decLine_lp (o t : Bool) (c : Fin 3) (ω : ELm × Bool → Bool) (s : St EQm ELm) :
    lp o (dwm (run (ecB o) (decLine t c) 0 ω s).v) = lp o (dwm s.v) +
      if t = o then Pi.single c (decW o s.v c) else 0 := by
  funext k
  cases t <;> cases o <;> fin_cases c <;> fin_cases k <;>
    simp [dwm, dat, acc, BSTower.lp, cell, decLine, decOp, decW, decF, gOr, gCor, gAnd, ecB,
        run_cons,
      step, St.toP, CSSTower.step, List.finRange_succ] <;> grind

theorem supp_decLine : ∀ (t : Bool) (c : Fin 3), ∀ x ∈ decLine t c, ∀ u ∈ x.2.supp,
    u = dat (cell t c 0) ∨ ∃ r k, u = acc (t, c, r, k) := by
  decide

/-- **Any decoder of a line**, with any faults, changes one data qubit only. -/
theorem decLine_any (o t : Bool) (c : Fin 3) (F : ELm → PF) (ω : ELm × Bool → Bool)
    (s : St EQm ELm) : ∃ δ, lp o (dwm (run (ecB o) (decLine t c) F ω s).v) =
      lp o (dwm s.v) + Pi.single (lineIdx o (cell t c 0)) δ := by
  set v' := (run (ecB o) (decLine t c) F ω s).v
  refine ⟨v' (dat (cell t c 0)) + s.v (dat (cell t c 0)), ?_⟩
  have h : dwm v' = dwm s.v + Pi.single (cell t c 0)
      (v' (dat (cell t c 0)) + s.v (dat (cell t c 0))) := by
    funext p
    by_cases hp : p = cell t c 0
    · subst hp
      simp only [dwm, Pi.add_apply, Pi.single_eq_same]
      cases v' (dat (cell t c 0)) <;> cases s.v (dat (cell t c 0)) <;> rfl
    · rw [Pi.add_apply, Pi.single_eq_of_ne hp, add_zero]
      refine run_v_of_notMem (fun x hx hu => ?_) s
      rcases supp_decLine t c x hx _ hu with h | ⟨r, k, h⟩
      · exact hp (Sum.inl.inj h)
      · simp [dat, acc] at h
  rw [h, lp_add, lp_single]

theorem acc_decLine (o t : Bool) (c : Fin 3) (F : ELm → PF) (ω : ELm × Bool → Bool)
    (s : St EQm ELm) (a : Acc) (ha : (a.1, a.2.1) ≠ (t, c)) :
    (run (ecB o) (decLine t c) F ω s).v (acc a) = s.v (acc a) := by
  refine run_v_of_notMem (fun x hx hu => ?_) s
  rcases supp_decLine t c x hx _ hu with h | ⟨r, k, h⟩
  · simp [dat, acc] at h
  · simp only [acc, Sum.inr.injEq] at h
    exact ha (by rw [h])

/-- The corrections of the decoders of direction `o` among the lines `ℓs`. -/
def decV (o : Bool) (ℓs : List (Bool × Fin 3)) (v : EQm → Bool) : W3 :=
  fun c => if (o, c) ∈ ℓs then decW o v c else false

/-- **The fault-free decoders of a list of lines** correct the logical word by their
corrections. -/
theorem decFold (o : Bool) (ω : ELm × Bool → Bool) : ∀ (ℓs : List (Bool × Fin 3)), ℓs.Nodup →
    ∀ s : St EQm ELm, lp o (dwm (run (ecB o) (ℓs.flatMap fun x => decLine x.1 x.2) 0 ω s).v) =
      lp o (dwm s.v) + decV o ℓs s.v
  | [], _, s => by
    funext c
    simp [decV]
    rfl
  | x :: ℓs, hl, s => by
    rw [List.nodup_cons] at hl
    rw [List.flatMap_cons, run_append, decFold o ω ℓs hl.2, decLine_lp]
    have hv : decV o ℓs (run (ecB o) (decLine x.1 x.2) 0 ω s).v = decV o ℓs s.v := by
      funext c
      simp only [decV]
      split_ifs with hc
      · simp only [decW]
        have hne : ∀ r k, (run (ecB o) (decLine x.1 x.2) 0 ω s).v (acc (o, c, r, k)) =
            s.v (acc (o, c, r, k)) := fun r k =>
          acc_decLine o x.1 x.2 0 ω s _ fun he => hl.1 (by
            rw [show x = (o, c) from he.symm]; exact hc)
        rw [hne, hne, hne, hne]
      · rfl
    rw [hv]
    funext c
    obtain ⟨t, d⟩ := x
    simp only [decV, Pi.add_apply, List.mem_cons, Prod.mk.injEq]
    by_cases ht : t = o
    · subst ht
      by_cases hc : c = d
      · subst hc
        have : (t, c) ∉ ℓs := hl.1
        simp [this]
        rfl
      · simp [hc]
    · have : ¬(o = t) := fun h => ht h.symm
      simp [ht, this]

theorem decF_zero (c : Fin 3) (b₀ b₁ : Bool) : decF c false false b₀ b₁ = false := rfl

/-- **The decoders with one faulty line**: if the accumulators of direction `o` of the other
lines hold no syndrome, the logical word changes on one line only. -/
theorem decFold_one (o : Bool) (ω : ELm × Bool → Bool) (F : ELm → PF) (x₀ : Bool × Fin 3) :
    ∀ (ℓs : List (Bool × Fin 3)), ℓs.Nodup →
      (∀ y ∈ ℓs, y ≠ x₀ → ∀ i, F (.inr (.inr (y.1, y.2, i))) = 0) → ∀ s : St EQm ELm,
      (∀ y ∈ ℓs, y ≠ x₀ → y.1 = o → ∀ k, s.v (acc (o, y.2, 0, k)) = false) →
      ∃ j δ, lp o (dwm (run (ecB o) (ℓs.flatMap fun x => decLine x.1 x.2) F ω s).v) =
        lp o (dwm s.v) + Pi.single j δ
  | [], _, _, s, _ => ⟨0, 0, by funext c; simp⟩
  | x :: ℓs, hl, hF, s, hs => by
    rw [List.nodup_cons] at hl
    rw [List.flatMap_cons, run_append]
    have hFx : ∀ y ∈ ℓs, y ≠ x₀ → ∀ i, F (.inr (.inr (y.1, y.2, i))) = 0 := fun y hy hne =>
      hF y (List.mem_cons_of_mem _ hy) hne
    by_cases hx : x = x₀
    · subst hx
      obtain ⟨δ, hδ⟩ := decLine_any o x.1 x.2 F ω s
      have hcl : ∀ y ∈ ℓs.flatMap (fun x => decLine x.1 x.2), F y.1 = 0 := by
        intro y hy
        obtain ⟨z, hz, hy⟩ := List.mem_flatMap.mp hy
        obtain ⟨i, -, rfl⟩ := List.mem_map.mp hy
        exact hFx z hz (fun he => hl.1 (he ▸ hz)) i
      rw [run_congr (β' := ecB o) (F' := 0) (ω' := ω)
        (fun y hy => ⟨rfl, hcl y hy, rfl, rfl⟩), decFold o ω ℓs hl.2, hδ]
      have hz : decV o ℓs (run (ecB o) (decLine x.1 x.2) F ω s).v = 0 := by
        funext c
        simp only [decV, Pi.zero_apply]
        split_ifs with hc
        · have hne : ∀ r k, (run (ecB o) (decLine x.1 x.2) F ω s).v (acc (o, c, r, k)) =
              s.v (acc (o, c, r, k)) := fun r k =>
            acc_decLine o x.1 x.2 F ω s _ fun he => hl.1 (by
              rw [show x = (o, c) from he.symm]; exact hc)
          simp only [decW, hne, hs (o, c) (List.mem_cons_of_mem _ hc)
            (fun he => hl.1 (he ▸ hc)) rfl, decF_zero]
          rfl
        · rfl
      exact ⟨_, δ, by rw [hz, add_zero]⟩
    · have hFl : ∀ i, F (.inr (.inr (x.1, x.2, i))) = 0 := hF x List.mem_cons_self hx
      rw [run_congr (P := decLine x.1 x.2) (β' := ecB o) (F' := 0) (ω' := ω)
        (fun y hy => by
          obtain ⟨i, -, rfl⟩ := List.mem_map.mp hy
          exact ⟨rfl, hFl i, rfl, rfl⟩)]
      have hs' : ∀ y ∈ ℓs, y ≠ x₀ → y.1 = o → ∀ k,
          (run (ecB o) (decLine x.1 x.2) 0 ω s).v (acc (o, y.2, 0, k)) = false := by
        intro y hy hne hyo k
        rw [acc_decLine o x.1 x.2 0 ω s _ (fun he => hl.1 (by
          rw [show x = (o, y.2) from he.symm, ← hyo]; exact hy))]
        exact hs y (List.mem_cons_of_mem _ hy) hne hyo k
      have hlp : lp o (dwm (run (ecB o) (decLine x.1 x.2) 0 ω s).v) = lp o (dwm s.v) := by
        rw [decLine_lp]
        split_ifs with hxo
        · have h0 : decW o s.v x.2 = false := by
            have := hs x List.mem_cons_self hx hxo
            simp only [decW, this, decF_zero]
          rw [h0, show (Pi.single x.2 false : W3) = 0 from Pi.single_zero _, add_zero]
        · rw [add_zero]
      obtain ⟨j, δ, h⟩ := decFold_one o ω F x₀ ℓs hl.2 hFx _ hs'
      exact ⟨j, δ, by rw [h, hlp]⟩

/-! ### ECRP and ECCP -/

theorem fst_of_mem_roundList : ∀ (r : Fin 2), ∀ c ∈ roundList r, c.1 = r := by
  decide

theorem lab_of_mem_roundM {r : Fin 2} {x : ELm × Op EQm} (hx : x ∈ roundM r) :
    ∃ c i, c.1 = r ∧ x = (.inl (c, i), chkOpM c i) := by
  obtain ⟨c, hc, hx⟩ := List.mem_flatMap.mp hx
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
  exact ⟨c, i, fst_of_mem_roundList r c hc, rfl⟩

theorem supp_roundM {r : Fin 2} {x : ELm × Op EQm} (hx : x ∈ roundM r) {u : EQm}
    (hu : u ∈ x.2.supp) : (∃ p, u = dat p) ∨ ∃ ch : Chk, ch.1 = r ∧ u = anc ch := by
  obtain ⟨c, i, hc, rfl⟩ := lab_of_mem_roundM hx
  fin_cases i <;> simp only [chkOpM, Op.supp, List.mem_cons, List.not_mem_nil, or_false] at hu <;>
    first
    | exact Or.inr ⟨c, hc, hu⟩
    | (rcases hu with hu | hu
       exacts [Or.inl ⟨_, hu⟩, Or.inr ⟨c, hc, hu⟩])

theorem lab_of_mem_accPhR {r : Fin 2} {x : ELm × Op EQm} (hx : x ∈ accPhR r) :
    ∃ a i, a.2.2.1 = r ∧ x.1 = .inr (.inl (a, i)) := by
  obtain ⟨a, ha, hx⟩ := List.mem_flatMap.mp hx
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
  have h : ∀ r : Fin 2, ∀ a ∈ accListR r, a.2.2.1 = r := by decide
  exact ⟨a, i, h r a ha, rfl⟩

theorem lab_of_mem_decPh {x : ELm × MOp EQm} (hx : x ∈ decPh) :
    ∃ t c i, x.1 = .inr (.inr (t, c, i)) := by
  obtain ⟨y, -, hx⟩ := List.mem_flatMap.mp hx
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
  exact ⟨y.1, y.2, i, rfl⟩

/-- The logical error left by the faults of the round `r`. -/
def eRdM (o : Bool) (r : Fin 2) (F : ELm → PF) : W3 :=
  lp o (dwm (CSSTower.run (ecB o) (roundM r) F 0 0).v)

theorem roundM_clean (o : Bool) (r : Fin 2) (ω : ELm → Bool) (s : PSt EQm ELm) :
    lp o (dwm (CSSTower.run (ecB o) (roundM r) 0 ω s).v) = lp o (dwm s.v) ∧
      sigm o r (CSSTower.run (ecB o) (roundM r) 0 ω s).v = synW (lp o (dwm s.v)) := by
  rcases fin2_cases r with rfl | rfl
  · exact ⟨roundM0_lp o ω s, roundM0_sig o ω s⟩
  · exact ⟨roundM1_lp o ω s, roundM1_sig o ω s⟩

/-- **A round of gauge checks, with faults**: the logical word moves by the error of the faults;
without fault in the round, the ancillas hold the syndrome of the input. -/
theorem roundM_gen (o : Bool) (r : Fin 2) (F : ELm → PF) (ω : ELm → Bool) (s : PSt EQm ELm) :
    lp o (dwm (CSSTower.run (ecB o) (roundM r) F ω s).v) = lp o (dwm s.v) + eRdM o r F ∧
    ((∀ c i, c.1 = r → F (.inl (c, i)) = 0) →
      sigm o r (CSSTower.run (ecB o) (roundM r) F ω s).v = synW (lp o (dwm s.v))) := by
  refine ⟨?_, fun h => ?_⟩
  · rw [run_split, eRdM]
    have e : dwm (CSSTower.run (ecB o) (roundM r) 0 ω s + CSSTower.run (ecB o) (roundM r) F 0 0).v =
        dwm (CSSTower.run (ecB o) (roundM r) 0 ω s).v +
          dwm (CSSTower.run (ecB o) (roundM r) F 0 0).v := rfl
    rw [e, lp_add, (roundM_clean o r ω s).1]
  · rw [CSSTower.run_congr (β' := ecB o) (F' := 0) (ω' := ω) fun x hx => ⟨rfl, by
      obtain ⟨c, i, hc, rfl⟩ := lab_of_mem_roundM hx
      exact h c i hc, rfl⟩]
    exact (roundM_clean o r ω s).2

theorem eRdM_zero {o : Bool} {r : Fin 2} {F : ELm → PF}
    (h : ∀ c i, c.1 = r → F (.inl (c, i)) = 0) : eRdM o r F = 0 := by
  rw [eRdM, run_faults_zero _ fun x hx => by
    obtain ⟨c, i, hc, rfl⟩ := lab_of_mem_roundM hx
    exact h c i hc]
  exact lp_zero o

theorem eRdM_single {o : Bool} {r : Fin 2} {F : ELm → PF} {e₀ : ELm}
    (h : ∀ e, e ≠ e₀ → F e = 0) : maj3 (eRdM o r F) = false := by
  rw [eRdM, run_faults_single (g₀ := e₀) _ fun x _ hne => h _ hne]
  by_cases he : ∃ c i, c.1 = r ∧ e₀ = .inl (c, i)
  · obtain ⟨c, i, -, rfl⟩ := he
    exact roundM_single o r c i (F (.inl (c, i)))
  · rw [run_faults_zero _ fun x hx => ?_]
    · rw [show dwm (0 : PSt EQm ELm).v = 0 from rfl, lp_zero]
      rfl
    obtain ⟨c, i, hc, rfl⟩ := lab_of_mem_roundM hx
    rw [Pi.single_apply]
    split_ifs with h'
    · exact absurd ⟨c, i, hc, h'.symm⟩ he
    · rfl

theorem dat_notMem_accPhR (r : Fin 2) (x : ELm × Op EQm) (hx : x ∈ accPhR r) (p : Pos) :
    dat p ∉ x.2.supp :=
  (notMem_supp_accPhR r x hx false 0 0 (1 - r, false, 0, 0) (by
    rcases fin2_cases r with rfl | rfl <;> decide)).2.2 p

/-- **The accumulators of the round `0` after the linear part**, if its accumulation is
fault-free: the syndrome held by the ancillas of the round `0`. -/
theorem lin_acc0 (o : Bool) (F : ELm → PF) (ω : ELm → Bool) (s1 : PSt EQm ELm)
    (h : ∀ a i, a.2.2.1 = 0 → F (.inr (.inl (a, i))) = 0) (c : Fin 3) (k : Fin 2) :
    (CSSTower.run (ecB o) (accPhR 1) F ω (CSSTower.run (ecB o) (accPhR 0) F ω s1)).v
      (acc (o, c, 0, k)) = sigm o 0 s1.v k := by
  rw [CSSTower.run_v_of_notMem fun x hx =>
    (notMem_supp_accPhR 1 x hx o c k (0, false, 0, 0) (by decide)).1]
  rw [CSSTower.run_congr (β' := ecB o) (F' := 0) (ω' := ω) fun x hx => ⟨rfl, by
    obtain ⟨a, i, ha, hx1⟩ := lab_of_mem_accPhR hx
    rw [hx1]
    exact h a i ha, rfl⟩]
  rw [accPhR_eq 0]
  exact (accFold o ω (accListR 0) (nodup_accListR 0) s1).2.2 _ (mem_accListR o c 0 k) rfl

/-- See `lin_acc0`: the accumulators of the round `1`. -/
theorem lin_acc1 (o : Bool) (F : ELm → PF) (ω : ELm → Bool) (s1 : PSt EQm ELm)
    (h : ∀ a i, a.2.2.1 = 1 → F (.inr (.inl (a, i))) = 0) (c : Fin 3) (k : Fin 2) :
    (CSSTower.run (ecB o) (accPhR 1) F ω (CSSTower.run (ecB o) (accPhR 0) F ω s1)).v
      (acc (o, c, 1, k)) = sigm o 1 s1.v k := by
  rw [CSSTower.run_congr (β' := ecB o) (F' := 0) (ω' := ω) fun x hx => ⟨rfl, by
    obtain ⟨a, i, ha, hx1⟩ := lab_of_mem_accPhR hx
    rw [hx1]
    exact h a i ha, rfl⟩]
  rw [accPhR_eq 1, (accFold o ω (accListR 1) (nodup_accListR 1) _).2.2 _ (mem_accListR o c 1 k)
    rfl]
  simp only [accSum, src]
  rw [CSSTower.run_v_of_notMem fun x hx =>
      (notMem_supp_accPhR 0 x hx o c k (1, o, k, 0) (by simp)).2.1,
    CSSTower.run_v_of_notMem fun x hx =>
      (notMem_supp_accPhR 0 x hx o c k (1, o, k, 1) (by simp)).2.1,
    CSSTower.run_v_of_notMem fun x hx =>
      (notMem_supp_accPhR 0 x hx o c k (1, o, k, 2) (by simp)).2.1]
  rfl

theorem sig0_round1 (o : Bool) (F : ELm → PF) (ω : ELm → Bool) (s0 : PSt EQm ELm) :
    sigm o 0 (CSSTower.run (ecB o) (roundM 1) F ω s0).v = sigm o 0 s0.v := by
  have h : ∀ (k : Fin 2) (m : Fin 3), (CSSTower.run (ecB o) (roundM 1) F ω s0).v
      (anc (0, o, k, m)) = s0.v (anc (0, o, k, m)) := fun k m =>
    CSSTower.run_v_of_notMem (fun x hx hu => by
      rcases supp_roundM hx hu with ⟨p, h⟩ | ⟨ch, hch, h⟩
      · simp [anc, dat] at h
      · simp only [anc, Sum.inr.injEq, Sum.inl.injEq] at h
        rw [← h] at hch
        simp at hch) s0
  funext k
  simp only [sigm, h]

theorem decV_lineList (o : Bool) (v : EQm → Bool) : decV o lineList v = decW o v := by
  funext c
  have : (o, c) ∈ lineList := by revert o c; decide
  simp [decV, this]

theorem nodup_lineList : lineList.Nodup := by decide

theorem decW_of {o : Bool} {v : EQm → Bool} {a₀ a₁ b₀ b₁ : Bool}
    (h0 : ∀ c, v (acc (o, c, 0, 0)) = a₀ ∧ v (acc (o, c, 0, 1)) = a₁)
    (h1 : ∀ c, v (acc (o, c, 1, 0)) = b₀ ∧ v (acc (o, c, 1, 1)) = b₁) :
    decW o v = fun c => decF c a₀ a₁ b₀ b₁ := by
  funext c
  simp only [decW, (h0 c).1, (h0 c).2, (h1 c).1, (h1 c).2]

theorem eccp_core : ∀ u : W3,
    u + (fun c => decF c (synW u 0) (synW u 1) (synW u 0) (synW u 1)) = cst3 (maj3 u) := by
  decide

theorem ecrp_r0 : ∀ (x : Bool) (e : W3) (a b : Bool), maj3 e = false →
    maj3 (cst3 x + e + (fun c => decF c a b (synW (cst3 x + e) 0) (synW (cst3 x + e) 1)) +
      cst3 x) = false := by
  decide

theorem ecrp_r1 : ∀ (x : Bool) (e : W3) (a b : Bool), maj3 e = false →
    maj3 (cst3 x + e + (fun c => decF c (synW (cst3 x) 0) (synW (cst3 x) 1) a b) + cst3 x) =
      false := by
  decide

theorem ecrp_acc : ∀ (x a b : Bool),
    cst3 x + (fun c => decF c a b (synW (cst3 x) 0) (synW (cst3 x) 1)) = cst3 x := by
  decide

theorem ecrp_dec : ∀ (x : Bool) (j : Fin 3) (δ : Bool),
    maj3 (cst3 x + Pi.single j δ + cst3 x) = false := by
  decide

theorem decF_zero2 : ∀ (c : Fin 3) (a b : Bool), decF c a b false false = false := by
  decide

theorem maj3_cst3_add_zero : ∀ x : Bool, maj3 (cst3 x + 0 + cst3 x) = false := by
  decide

/-- **ECCP and ECRP of the measurement-free EC gadget** (X picture, orientation `o`, `t = 1`).
Without fault, the gadget maps any input to the codeword of its majority (the coherent decoders
act on the syndromes held by the accumulators, no measurement is made). With at most one faulty
location, it maps a codeword to a word within one error of it. -/
theorem ecM_x (o : Bool) (F : ELm → PF) (ω : ELm × Bool → Bool) (s : St EQm ELm) :
    ((∀ e, F e = 0) → lp o (dwm (run (ecB o) ecM F ω s).v) = cst3 (maj3 (lp o (dwm s.v)))) ∧
    (∀ x, lp o (dwm s.v) = cst3 x → ∀ e₀, (∀ e, e ≠ e₀ → F e = 0) →
      maj3 (lp o (dwm (run (ecB o) ecM F ω s).v) + cst3 x) = false) := by
  set ω0 : ELm → Bool := fun l => ω (l, false)
  set s0 := CSSTower.run (ecB o) (roundM 0) F ω0 s.toP
  set s1 := CSSTower.run (ecB o) (roundM 1) F ω0 s0
  set sL := CSSTower.run (ecB o) (accPhR 1) F ω0 (CSSTower.run (ecB o) (accPhR 0) F ω0 s1)
  have hrun : run (ecB o) ecM F ω s = run (ecB o) decPh F ω ⟨sL.v, sL.r, s.c⟩ := by
    rw [ecM, run_append, run_ofCSS]
    simp only [linM, CSSTower.run_append]
    rfl
  have hdat : dwm sL.v = dwm s1.v := funext fun p => by
    simp only [dwm, sL]
    rw [CSSTower.run_v_of_notMem fun x hx => dat_notMem_accPhR 1 x hx p,
      CSSTower.run_v_of_notMem fun x hx => dat_notMem_accPhR 0 x hx p]
  have hlp0 : lp o (dwm s0.v) = lp o (dwm s.v) + eRdM o 0 F := (roundM_gen o 0 F ω0 s.toP).1
  have hlp1 : lp o (dwm s1.v) = lp o (dwm s0.v) + eRdM o 1 F := (roundM_gen o 1 F ω0 s0).1
  have hdec : (∀ t c i, F (.inr (.inr (t, c, i))) = 0) →
      lp o (dwm (run (ecB o) ecM F ω s).v) = lp o (dwm s1.v) + decW o sL.v := fun h => by
    rw [hrun, run_congr (β' := ecB o) (F' := 0) (ω' := ω) fun x hx => ⟨rfl, by
      obtain ⟨t, c, i, hx1⟩ := lab_of_mem_decPh hx
      rw [hx1]
      exact h t c i, rfl, rfl⟩, decPh, decFold o ω lineList nodup_lineList, decV_lineList]
    change lp o (dwm sL.v) + _ = _
    rw [hdat]
  have hA0 : (∀ a i, a.2.2.1 = 0 → F (.inr (.inl (a, i))) = 0) →
      ∀ c, sL.v (acc (o, c, 0, 0)) = sigm o 0 s0.v 0 ∧ sL.v (acc (o, c, 0, 1)) = sigm o 0 s0.v 1 :=
    fun h c => by
      simp only [sL]
      rw [lin_acc0 o F ω0 s1 h, lin_acc0 o F ω0 s1 h, sig0_round1]
      exact ⟨rfl, rfl⟩
  have hA1 : (∀ a i, a.2.2.1 = 1 → F (.inr (.inl (a, i))) = 0) →
      ∀ c, sL.v (acc (o, c, 1, 0)) = sigm o 1 s1.v 0 ∧ sL.v (acc (o, c, 1, 1)) = sigm o 1 s1.v 1 :=
    fun h c => by
      simp only [sL]
      rw [lin_acc1 o F ω0 s1 h, lin_acc1 o F ω0 s1 h]
      exact ⟨rfl, rfl⟩
  have hs0 : (∀ c i, c.1 = 0 → F (.inl (c, i)) = 0) → sigm o 0 s0.v = synW (lp o (dwm s.v)) :=
    (roundM_gen o 0 F ω0 s.toP).2
  have hs1 : (∀ c i, c.1 = 1 → F (.inl (c, i)) = 0) → sigm o 1 s1.v = synW (lp o (dwm s0.v)) :=
    (roundM_gen o 1 F ω0 s0).2
  refine ⟨fun hF => ?_, fun x hx e₀ hF => ?_⟩
  · have r0 : ∀ c i, c.1 = 0 → F (.inl (c, i)) = 0 := fun _ _ _ => hF _
    have r1 : ∀ c i, c.1 = 1 → F (.inl (c, i)) = 0 := fun _ _ _ => hF _
    have hl0 : lp o (dwm s0.v) = lp o (dwm s.v) := by rw [hlp0, eRdM_zero r0, add_zero]
    rw [hdec fun _ _ _ => hF _, hlp1, eRdM_zero r1, add_zero, hl0,
      decW_of (hA0 fun _ _ _ => hF _) (hA1 fun _ _ _ => hF _), hs0 r0, hs1 r1, hl0]
    exact eccp_core _
  · have hsyn : synW (lp o (dwm s.v)) = 0 := by rw [hx, synW_cst3]
    rcases e₀ with ⟨c₀, i₀⟩ | ⟨a₀, i₀⟩ | ⟨t₀, c₀, i₀⟩
    · have hd : ∀ t c i, F (.inr (.inr (t, c, i))) = 0 := fun _ _ _ => hF _ (by simp)
      have ha : ∀ a i, F (.inr (.inl (a, i))) = 0 := fun _ _ => hF _ (by simp)
      rcases fin2_cases c₀.1 with h0 | h1
      · have r1 : ∀ c i, c.1 = 1 → F (.inl (c, i)) = 0 := fun c i hc => hF _ (by
          intro he
          simp only [Sum.inl.injEq, Prod.mk.injEq] at he
          rw [he.1, h0] at hc
          exact absurd hc (by decide))
        have he0 : maj3 (eRdM o 0 F) = false := eRdM_single hF
        rw [hdec hd, hlp1, eRdM_zero r1, add_zero,
          decW_of (hA0 fun a i _ => ha a i) (hA1 fun a i _ => ha a i), hs1 r1, hlp0, hx]
        exact ecrp_r0 x _ _ _ he0
      · have r0 : ∀ c i, c.1 = 0 → F (.inl (c, i)) = 0 := fun c i hc => hF _ (by
          intro he
          simp only [Sum.inl.injEq, Prod.mk.injEq] at he
          rw [he.1, h1] at hc
          exact absurd hc (by decide))
        have he1 : maj3 (eRdM o 1 F) = false := eRdM_single hF
        have hl0 : lp o (dwm s0.v) = lp o (dwm s.v) := by rw [hlp0, eRdM_zero r0, add_zero]
        rw [hdec hd, hlp1, hl0, decW_of (hA0 fun a i _ => ha a i) (hA1 fun a i _ => ha a i),
          hs0 r0, hx]
        exact ecrp_r1 x _ _ _ he1
    · have hd : ∀ t c i, F (.inr (.inr (t, c, i))) = 0 := fun _ _ _ => hF _ (by simp)
      have r0 : ∀ c i, c.1 = 0 → F (.inl (c, i)) = 0 := fun _ _ _ => hF _ (by simp)
      have r1 : ∀ c i, c.1 = 1 → F (.inl (c, i)) = 0 := fun _ _ _ => hF _ (by simp)
      have hl0 : lp o (dwm s0.v) = lp o (dwm s.v) := by rw [hlp0, eRdM_zero r0, add_zero]
      have hw : decW o sL.v = 0 := by
        rcases fin2_cases a₀.2.2.1 with h0 | h1
        · have h : ∀ a i, a.2.2.1 = 1 → F (.inr (.inl (a, i))) = 0 := fun a i ha => hF _ (by
            intro he
            simp only [Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at he
            rw [he.1, h0] at ha
            exact absurd ha (by decide))
          funext c
          simp only [decW, (hA1 h c).1, (hA1 h c).2, hs1 r1, hl0, hsyn, Pi.zero_apply]
          exact decF_zero2 c _ _
        · have h : ∀ a i, a.2.2.1 = 0 → F (.inr (.inl (a, i))) = 0 := fun a i ha => hF _ (by
            intro he
            simp only [Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at he
            rw [he.1, h1] at ha
            exact absurd ha (by decide))
          funext c
          simp only [decW, (hA0 h c).1, (hA0 h c).2, hs0 r0, hsyn, Pi.zero_apply]
          exact decF_zero c _ _
      rw [hdec hd, hlp1, eRdM_zero r1, add_zero, hl0, hw, hx]
      exact maj3_cst3_add_zero x
    · have r0 : ∀ c i, c.1 = 0 → F (.inl (c, i)) = 0 := fun _ _ _ => hF _ (by simp)
      have r1 : ∀ c i, c.1 = 1 → F (.inl (c, i)) = 0 := fun _ _ _ => hF _ (by simp)
      have ha : ∀ a i, a.2.2.1 = 0 → F (.inr (.inl (a, i))) = 0 := fun _ _ _ => hF _ (by simp)
      have hFd : ∀ y ∈ lineList, y ≠ (t₀, c₀) → ∀ i, F (.inr (.inr (y.1, y.2, i))) = 0 :=
        fun y _ hy i => hF _ (by
          intro he
          simp only [Sum.inr.injEq, Prod.mk.injEq] at he
          exact hy (Prod.ext he.1 he.2.1))
      have hs : ∀ y ∈ lineList, y ≠ (t₀, c₀) → y.1 = o → ∀ k,
          (⟨sL.v, sL.r, s.c⟩ : St EQm ELm).v (acc (o, y.2, 0, k)) = false := by
        intro y _ _ _ k
        change sL.v (acc (o, y.2, 0, k)) = false
        have h := hA0 ha y.2
        rw [hs0 r0, hsyn] at h
        rcases fin2_cases k with rfl | rfl
        · exact h.1
        · exact h.2
      rw [hrun, decPh]
      obtain ⟨j, δ, h⟩ := decFold_one o ω F (t₀, c₀) lineList nodup_lineList hFd _ hs
      rw [h]
      change maj3 (lp o (dwm sL.v) + _ + _) = _
      rw [hdat, hlp1, eRdM_zero r1, add_zero, hlp0, eRdM_zero r0, add_zero, hx]
      exact ecrp_dec x j δ

/-! ### The classical-gate gadget -/

/-- The labels of the gadget of a classical gate: fifteen locations on each of three lines. -/
abbrev CGL : Type := Fin 3 × Fin 15

/-- The local qubits of the gadget of a classical gate: the two blocks and two ancillas per
line. -/
abbrev Gc : Type := (Pos ⊕ Pos) ⊕ (Fin 3 × Bool)

/-- A qubit of the first block. -/
def bA (p : Pos) : Gc := .inl (.inl p)

/-- A qubit of the second block. -/
def bC (p : Pos) : Gc := .inl (.inr p)

/-- The ancilla of the line `ℓ` for the first block. -/
def pa (ℓ : Fin 3) : Gc := .inr (ℓ, false)

/-- The ancilla of the line `ℓ` for the second block. -/
def qa (ℓ : Fin 3) : Gc := .inr (ℓ, true)

/-! #### One line of the gadget, on its own qubits -/

/-- The qubits of one line of the gadget: the three qubits of the line in each block and the two
ancillas. -/
abbrev LQ : Type := (Fin 3 ⊕ Fin 3) ⊕ Bool

/-- **One line of the gadget of the classical gate `g`**: the parities of the line of both blocks
are copied into two fresh ancillas, removed from the blocks (a `CNOT` onto their first qubits),
the gate `g` acts on the two ancillas, and the results are added back. The steps `1` and `2` are
waits (they have the opposite basis). -/
def cgLineOp (g : Bool → Bool → Bool × Bool) : Fin 15 → MOp LQ
  | 0 => .css (.prep (.inr false))
  | 1 => .css (.wait (.inr true))
  | 2 => .css (.wait (.inr true))
  | 3 => .css (.prep (.inr true))
  | 4 => .css (.cnot (.inl (.inl 0)) (.inr false) (by simp))
  | 5 => .css (.cnot (.inl (.inl 1)) (.inr false) (by simp))
  | 6 => .css (.cnot (.inl (.inl 2)) (.inr false) (by simp))
  | 7 => .css (.cnot (.inl (.inr 0)) (.inr true) (by simp))
  | 8 => .css (.cnot (.inl (.inr 1)) (.inr true) (by simp))
  | 9 => .css (.cnot (.inl (.inr 2)) (.inr true) (by simp))
  | 10 => .css (.cnot (.inr false) (.inl (.inl 0)) (by simp))
  | 11 => .css (.cnot (.inr true) (.inl (.inr 0)) (by simp))
  | 12 => .cg (.inr false) (.inr true) (by simp) g
  | 13 => .css (.cnot (.inr false) (.inl (.inl 0)) (by simp))
  | 14 => .css (.cnot (.inr true) (.inl (.inr 0)) (by simp))

/-- The program of one line. -/
def cgLine (g : Bool → Bool → Bool × Bool) : List (Fin 15 × MOp LQ) :=
  (List.finRange 15).map fun i => (i, cgLineOp g i)

/-- The bases of one line of a gadget of basis `b`. -/
def lB (b : Bool) (i : Fin 15) : Bool :=
  if i = 1 ∨ i = 2 then !b else b

/-- The parity of the line of the first block. -/
def parA (v : LQ → Bool) : Bool := v (.inl (.inl 0)) + v (.inl (.inl 1)) + v (.inl (.inl 2))

/-- The parity of the line of the second block. -/
def parC (v : LQ → Bool) : Bool := v (.inl (.inr 0)) + v (.inl (.inr 1)) + v (.inl (.inr 2))

/-- **One fault-free line in the computational basis** computes the gate on the two parities
(and its classical gate sees them). -/
theorem cgLine_false (g : Bool → Bool → Bool × Bool) (ω : Fin 15 × Bool → Bool)
    (s : St LQ (Fin 15)) :
    parA (run (lB false) (cgLine g) 0 ω s).v = (g (parA s.v) (parC s.v)).1 ∧
    parC (run (lB false) (cgLine g) 0 ω s).v = (g (parA s.v) (parC s.v)).2 ∧
    (run (lB false) (cgLine g) 0 ω s).c 12 = (parA s.v, parC s.v) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [parA, parC, cgLine, cgLineOp, lB, run_cons, step, St.toP, CSSTower.step,
      List.finRange_succ] <;> grind

/-- **One fault-free line in the conjugate basis** (X picture) adds the fresh bit of the first
(second) ancilla to every qubit of the line of the first (second) block. -/
theorem cgLine_true (g : Bool → Bool → Bool × Bool) (ω : Fin 15 × Bool → Bool)
    (s : St LQ (Fin 15)) (m : Fin 3) :
    (run (lB true) (cgLine g) 0 ω s).v (.inl (.inl m)) = s.v (.inl (.inl m)) + ω (0, false) ∧
    (run (lB true) (cgLine g) 0 ω s).v (.inl (.inr m)) = s.v (.inl (.inr m)) + ω (3, false) := by
  fin_cases m <;> refine ⟨?_, ?_⟩ <;>
    simp [cgLine, cgLineOp, lB, run_cons, step, St.toP, CSSTower.step, List.finRange_succ]

/-! #### Disjoint placed copies of a program -/

section Copies

variable {Q L Q₁ L₁ I : Type} [DecidableEq Q] [DecidableEq L] [DecidableEq Q₁] [DecidableEq L₁]
  [DecidableEq I]

omit [DecidableEq Q₁] [DecidableEq L₁] [DecidableEq I] in
/-- A program that touches neither the qubits nor the labels seen through `ι`, `lab` leaves the
state seen through them unchanged. -/
theorem loc_run_of_disjoint (ι : Q₁ → Q) (lab : L₁ → L) {β : L → Bool} {P : List (L × MOp Q)}
    {F : L → PF} {ω : L × Bool → Bool} (hv : ∀ x ∈ P, ∀ q, ι q ∉ x.2.supp)
    (hl : ∀ x ∈ P, ∀ b, x.1 ≠ lab b) (s : St Q L) : (run β P F ω s).loc ι lab = s.loc ι lab := by
  have hl' : ∀ b, lab b ∉ P.map Prod.fst := fun b hb => by
    obtain ⟨x, hx, he⟩ := List.mem_map.mp hb
    exact hl x hx b he
  refine St.ext (funext fun q => run_v_of_notMem (fun x hx => hv x hx q) s)
    (funext fun b => run_r_of_notMem (hl' b) s) (funext fun b => run_c_of_notMem (hl' b) s)

omit [DecidableEq I] in
/-- **Disjoint placed copies of a program**: seen through the placement of one copy, the run of
all copies is the run of the local program. -/
theorem run_loc_flatMap (β : L → Bool) (F : L → PF) (ω : L × Bool → Bool)
    (Pl : List (L₁ × MOp Q₁)) (ι : I → Q₁ → Q) (hι : ∀ i, Function.Injective (ι i))
    (lab : I → L₁ → L) (hlab : ∀ i, Function.Injective (lab i))
    (hdQ : ∀ i j, i ≠ j → ∀ q q', ι i q ≠ ι j q') (hdL : ∀ i j, i ≠ j → ∀ a b, lab i a ≠ lab j b) :
    ∀ (is : List I), is.Nodup → ∀ i ∈ is, ∀ s : St Q L,
      (run β (is.flatMap fun j => Pl.map fun x => (lab j x.1, x.2.map (ι j) (hι j))) F ω s).loc
        (ι i) (lab i) =
      run (β ∘ lab i) Pl (F ∘ lab i) (fun x => ω (lab i x.1, x.2)) (s.loc (ι i) (lab i))
  | [], _, i, hi, _ => absurd hi List.not_mem_nil
  | j :: is, hnd, i, hi, s => by
    rw [List.nodup_cons] at hnd
    rw [List.flatMap_cons, run_append]
    have hrest : ∀ i', i' ∉ is → ∀ s' : St Q L,
        (run β (is.flatMap fun j => Pl.map fun x => (lab j x.1, x.2.map (ι j) (hι j))) F ω
          s').loc (ι i') (lab i') = s'.loc (ι i') (lab i') := fun i' hi' s' => by
      refine loc_run_of_disjoint _ _ (fun x hx q hq => ?_) (fun x hx b hb => ?_) s'
      · obtain ⟨j', hj', hx⟩ := List.mem_flatMap.mp hx
        obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
        rw [MOp.supp_map] at hq
        obtain ⟨q', -, hq'⟩ := List.mem_map.mp hq
        exact hdQ j' i' (fun h => hi' (h ▸ hj')) q' q hq'
      · obtain ⟨j', hj', hx⟩ := List.mem_flatMap.mp hx
        obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
        exact hdL j' i' (fun h => hi' (h ▸ hj')) y.1 b hb
    classical
    by_cases hji : j = i
    · subst hji
      rw [hrest j hnd.1, run_loc (ι j) (hι j) (lab j) (hlab j)]
    · have hi' : i ∈ is := (List.mem_cons.mp hi).resolve_left (Ne.symm hji)
      rw [run_loc_flatMap β F ω Pl ι hι lab hlab hdQ hdL is hnd.2 i hi']
      congr 1
      refine loc_run_of_disjoint _ _ (fun x hx q hq => ?_) (fun x hx b hb => ?_) s
      · obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
        rw [MOp.supp_map] at hq
        obtain ⟨q', -, hq'⟩ := List.mem_map.mp hq
        exact hdQ j i hji q' q hq'
      · obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
        exact hdL j i hji y.1 b hb

end Copies

/-! #### The gadget of a classical gate -/

/-- The placement of the line `ℓ` (direction `d`) on the local qubits of the gadget. -/
def ιl (d : Bool) (ℓ : Fin 3) : LQ → Gc
  | .inl (.inl m) => bA (cell d ℓ m)
  | .inl (.inr m) => bC (cell d ℓ m)
  | .inr b => .inr (ℓ, b)

theorem ιl_injective : ∀ (d : Bool) (ℓ : Fin 3), Function.Injective (ιl d ℓ) := by
  decide

theorem ιl_disjoint : ∀ (d : Bool) (ℓ ℓ' : Fin 3), ℓ ≠ ℓ' → ∀ q q', ιl d ℓ q ≠ ιl d ℓ' q' := by
  decide

/-- **The gadget of the classical gate `g`** with lines of direction `d` (45 locations): the
lines of `cgLine` placed on the lines of direction `d` of the two blocks. -/
def cgProg (d : Bool) (g : Bool → Bool → Bool × Bool) : List (CGL × MOp Gc) :=
  (List.finRange 3).flatMap fun ℓ =>
    (cgLine g).map fun x => ((ℓ, x.1), x.2.map (ιl d ℓ) (ιl_injective d ℓ))

/-- The bases of a gadget of a location of basis `b`. -/
def gB (b : Bool) (x : CGL) : Bool := lB b x.2

/-- The logical words of the two blocks of a local state, in the orientation `o`. -/
def lwA (o : Bool) (v : Gc → Bool) : W3 := lp o fun p => v (bA p)

/-- See `lwA`. -/
def lwC (o : Bool) (v : Gc → Bool) : W3 := lp o fun p => v (bC p)

theorem cgProg_loc (d b : Bool) (g : Bool → Bool → Bool × Bool) (F : CGL → PF)
    (ω : CGL × Bool → Bool) (s : St Gc CGL) (ℓ : Fin 3) :
    (run (gB b) (cgProg d g) F ω s).loc (ιl d ℓ) (fun i => (ℓ, i)) =
      run (lB b) (cgLine g) (fun i => F (ℓ, i)) (fun x => ω ((ℓ, x.1), x.2))
        (s.loc (ιl d ℓ) fun i => (ℓ, i)) :=
  run_loc_flatMap (gB b) F ω (cgLine g) (ιl d) (ιl_injective d) (fun ℓ i => (ℓ, i))
    (fun ℓ i j h => by simpa using h) (ιl_disjoint d) (fun ℓ ℓ' h a b he => h (by
      simp only [Prod.mk.injEq] at he
      exact he.1)) _ (List.nodup_finRange 3) ℓ (List.mem_finRange ℓ) s

/-- **The classical-gate gadget in the computational basis** (X picture, orientation `o`, lines of
direction `o`): every line without fault computes the gate on the parities of that line of the
two blocks (and its classical gate sees them), whatever the faults on the other lines. -/
theorem cg_false (o : Bool) (g : Bool → Bool → Bool × Bool) (F : CGL → PF)
    (ω : CGL × Bool → Bool) (s : St Gc CGL) (ℓ : Fin 3) (hF : ∀ i, F (ℓ, i) = 0) :
    lwA o (run (gB false) (cgProg o g) F ω s).v ℓ = (g (lwA o s.v ℓ) (lwC o s.v ℓ)).1 ∧
    lwC o (run (gB false) (cgProg o g) F ω s).v ℓ = (g (lwA o s.v ℓ) (lwC o s.v ℓ)).2 ∧
    (run (gB false) (cgProg o g) F ω s).c (ℓ, 12) = (lwA o s.v ℓ, lwC o s.v ℓ) := by
  have h := cgProg_loc o false g F ω s ℓ
  rw [show (fun i => F (ℓ, i)) = 0 from funext hF] at h
  have h' := cgLine_false g (fun x => ω ((ℓ, x.1), x.2)) (s.loc (ιl o ℓ) fun i => (ℓ, i))
  rw [← h] at h'
  exact h'

theorem cell_not (o : Bool) (k m : Fin 3) : cell (!o) m k = cell o k m := by
  cases o <;> rfl

/-- **The classical-gate gadget in the conjugate basis** (X picture, orientation `o`, lines of
the other direction), fault-free: the logical word of each block moves by the sum of the fresh
bits of its three ancillas (the random logical `X`'s of the dephasing). -/
theorem cg_true (o : Bool) (g : Bool → Bool → Bool × Bool) (ω : CGL × Bool → Bool)
    (s : St Gc CGL) :
    lwA o (run (gB true) (cgProg (!o) g) 0 ω s).v =
      lwA o s.v + cst3 (ω ((0, 0), false) + ω ((1, 0), false) + ω ((2, 0), false)) ∧
    lwC o (run (gB true) (cgProg (!o) g) 0 ω s).v =
      lwC o s.v + cst3 (ω ((0, 3), false) + ω ((1, 3), false) + ω ((2, 3), false)) := by
  have hm : ∀ m k : Fin 3,
      (run (gB true) (cgProg (!o) g) 0 ω s).v (bA (cell o k m)) =
        s.v (bA (cell o k m)) + ω ((m, 0), false) ∧
      (run (gB true) (cgProg (!o) g) 0 ω s).v (bC (cell o k m)) =
        s.v (bC (cell o k m)) + ω ((m, 3), false) := fun m k => by
    have h := cgProg_loc (!o) true g 0 ω s m
    have h' := cgLine_true g (fun x => ω ((m, x.1), x.2)) (s.loc (ιl (!o) m) fun i => (m, i)) k
    have h0 : (fun i : Fin 15 => (0 : CGL → PF) (m, i)) = 0 := rfl
    rw [h0] at h
    rw [← h] at h'
    simp only [St.loc, Function.comp_apply, ιl, cell_not] at h'
    exact h'
  refine ⟨funext fun k => ?_, funext fun k => ?_⟩
  · simp only [lwA, BSTower.lp, Pi.add_apply, cst3, (hm _ k).1]
    abel
  · simp only [lwC, BSTower.lp, Pi.add_apply, cst3, (hm _ k).2]
    abel

theorem maj3_of_one : ∀ (w : W3) (ℓ₀ : Fin 3), (∀ ℓ, ℓ ≠ ℓ₀ → w ℓ = false) → maj3 w = false := by
  decide

/-- **The classical-gate gadget for `t = 1`** (computational basis, X picture): if every line but
one is fault-free and carries the parities `xA`, `xC` in the two blocks (one fault in the gadget
and codeword inputs, or no fault and one wrong line in one input), both outputs are within one
error of the codewords of `g xA xC`. -/
theorem cg_false_near (o : Bool) (g : Bool → Bool → Bool × Bool) (F : CGL → PF)
    (ω : CGL × Bool → Bool) (s : St Gc CGL) (xA xC : Bool) (ℓ₀ : Fin 3)
    (hgood : ∀ ℓ, ℓ ≠ ℓ₀ → (∀ i, F (ℓ, i) = 0) ∧ lwA o s.v ℓ = xA ∧ lwC o s.v ℓ = xC) :
    maj3 (lwA o (run (gB false) (cgProg o g) F ω s).v + cst3 (g xA xC).1) = false ∧
    maj3 (lwC o (run (gB false) (cgProg o g) F ω s).v + cst3 (g xA xC).2) = false := by
  refine ⟨maj3_of_one _ ℓ₀ fun ℓ hℓ => ?_, maj3_of_one _ ℓ₀ fun ℓ hℓ => ?_⟩ <;>
    obtain ⟨hF, hA, hC⟩ := hgood ℓ hℓ <;>
    simp only [Pi.add_apply, cst3, (cg_false o g F ω s ℓ hF).1, (cg_false o g F ω s ℓ hF).2.1,
      hA, hC] <;>
    cases (g xA xC).1 <;> cases (g xA xC).2 <;> rfl

end MFQ
