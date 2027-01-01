/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MeasurementFree.Universal.Magic.Inj
import FTQCLean.FT.MeasurementFree.Universal.Magic.FragGad
/-!
# A magic state factory without measurement (Sections 13.5, 15.3.1)

Gottesman, Section 13.5 (magic state distillation) and Section 15.3.1 (pp. 288–291: without
measurement the decisions of a protocol are taken by a classical reversible circuit on the
records, and corrections are gates controlled by bits).

The factory of this file makes one magic state `T|+⟩` from fifteen, with the 15-qubit
punctured Reed–Muller code `[[15, 1, 3]]`, on which the transversal `T` is the logical `T†`:

* fifteen qubits are prepared in `|0⟩` and encoded in the logical `|+⟩` by Hadamard gates on
  five of them and `CNOT`s;
* the gate `T` is applied to each of the fifteen qubits by a magic state injection without
  measurement, each consuming one magic state;
* the encoding `CNOT`s are undone: the logical qubit is on the qubit `2`, the four generators
  of the `X` stabilizer on the qubits `0, 1, 3, 7`, which Hadamard gates turn into the syndrome
  of the phase errors, copied onto four bits;
* the decision is a `Z` on the output qubit controlled by the four bits (applied when the
  syndrome is not zero: every single phase error flips the logical qubit), and a phase gate
  turns `T†|+⟩` into `T|+⟩`.

Nothing is measured and nothing is discarded: one wrong magic state among the fifteen is
corrected (`MFGad.listProds_facL`, in `FTQCLean.FT.MeasurementFree.Universal.Magic.Fac`).

## Main definitions

* `MFGad.FW`: the wires of a factory; `MFGad.FW.out`: its output qubit.
* `MFGad.facL`: the locations of the factory; `MFGad.facK = 193` their number.
* `MFGad.tSlots`: the positions of the fifteen preparations of magic states.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 13.5, Section 15.3.1 (pp. 286–291).
-/

open Finset Matrix

namespace HilbertMB

open HilbertStrip SteaneCh Wire

namespace MFGad

/-- **The wires of a magic state factory**: the fifteen qubits `q i` of the code, the
fifteen qubits `m i` of the magic states, the fifteen bits `c i` of the injections and the
four bits `s k` of the syndrome. -/
inductive FW
  /-- A qubit of the code. -/
  | q (i : Fin 15)
  /-- The qubit of a magic state. -/
  | m (i : Fin 15)
  /-- The bit of an injection. -/
  | c (i : Fin 15)
  /-- A bit of the syndrome. -/
  | s (k : Fin 4)
  deriving DecidableEq, Fintype

/-- The bits among the wires of a factory. -/
def FW.isBit : FW → Bool
  | FW.q _ => false
  | FW.m _ => false
  | FW.c _ => true
  | FW.s _ => true

/-- **The output qubit of a factory**: the qubit `2` of the code. -/
def FW.out : FW := FW.q 2

/-- **The columns of the check matrix**: the qubit `i` of the code has the column `i + 1` in
binary, so that the fifteen columns are the nonzero vectors of four bits. -/
def rmH (i : Fin 15) (k : Fin 4) : Bool := (i.val + 1).testBit k.val

/-- The qubit of the code that holds the generator `k` of the `X` stabilizer after decoding:
the qubits `0, 1, 3, 7`, whose columns are the unit vectors. -/
def synQ (k : Fin 4) : Fin 15 := ![0, 1, 3, 7] k

/-- The qubits of the code on which the encoder acts by Hadamard gates. -/
def infoQ : List (Fin 15) := [0, 1, 3, 7, 2]

/-- The `CNOT`s from the stabilizer qubits onto the ten other qubits of the code. -/
def rmStA : List (WLoc FW) :=
  (List.finRange 15).flatMap fun i =>
    if i ∈ infoQ then [] else
      (List.finRange 4).filterMap fun k =>
        if rmH i k then some (WLoc.cnot (FW.q (synQ k)) (FW.q i)) else none

/-- The `CNOT`s from the logical qubit onto the fourteen other qubits of the code. -/
def rmStB : List (WLoc FW) :=
  (List.finRange 15).filterMap fun i =>
    if i = 2 then none else some (WLoc.cnot (FW.q 2) (FW.q i))

/-- The `CNOT`s from the first two stabilizer qubits onto the logical qubit. -/
def rmStC : List (WLoc FW) :=
  [WLoc.cnot (FW.q 0) (FW.q 2), WLoc.cnot (FW.q 1) (FW.q 2)]

/-- **The encoder of the logical `|+⟩`** of the 15-qubit code. -/
noncomputable def rmEnc : List (WLoc FW) :=
  (List.finRange 15).map (fun i => prep0 (FW.q i)) ++ infoQ.map (fun i => WLoc.had (FW.q i)) ++
    rmStA ++ rmStB ++ rmStC

/-- **The transversal `T`**: an injection without measurement on each qubit of the code. -/
noncomputable def rmT : List (WLoc FW) :=
  (List.finRange 15).flatMap fun i => tInjL (FW.q i) (FW.m i) (FW.c i)

/-- **The decoder**: the `CNOT`s of the encoder in the reverse order of the stages. -/
def rmDec : List (WLoc FW) :=
  rmStC ++ rmStB ++ rmStA

/-- The syndrome bits. -/
def synS : Finset FW := univ.image FW.s

/-- **The reading of the syndrome and the decision**: Hadamard gates on the stabilizer
qubits, their copies onto the syndrome bits, the `Z` on the output qubit controlled by the
syndrome bits, applied when the syndrome is not zero, and the phase gate. -/
def rmSyn : List (WLoc FW) :=
  (List.finRange 4).map (fun k => WLoc.had (FW.q (synQ k))) ++
    (List.finRange 4).map (fun k => WLoc.reset (FW.s k)) ++
    (List.finRange 4).map (fun k => WLoc.copy (FW.q (synQ k)) (FW.s k)) ++
    [WLoc.cpauli synS FW.out (fun _ => 0) (fun l => if ∀ k, l.val (FW.s k) = 0 then 0 else 1),
      phaseL FW.out]

/-- **The locations of the magic state factory** (Gottesman, Sections 13.5, 15.3.1). -/
noncomputable def facL : List (WLoc FW) :=
  rmEnc ++ rmT ++ rmDec ++ rmSyn

/-- **The number of locations of the factory.** -/
def facK : ℕ := 193

instance : NeZero facK := ⟨by decide⟩

/-- **The positions of the preparations of the magic states** in the factory. -/
def tSlots : Finset (Fin facK) :=
  univ.filter fun s => ∃ i : Fin 15, s.val = 62 + 5 * i.val

theorem card_tSlots : #tSlots = 15 := by
  decide

/-- **The weights of the code words**: a word of the classical code spanned by the rows of
the check matrix and the all-ones word has a weight divisible by `8` if the all-ones word does
not occur in it, and congruent to `7` modulo `8` if it does. Hence the transversal `T` is the
logical `T†`. -/
theorem card_rmWord_mod (u₀ : Bool) (u : Fin 4 → Bool) :
    #(univ.filter fun i : Fin 15 =>
      (u₀ ^^ (univ.filter fun k => u k && rmH i k).card % 2 == 1) = true) % 8 =
      if u₀ then 7 else 0 := by
  revert u₀ u
  decide

/-- The factory has `193` locations: `62` of the encoder, `75` of the injections, `42` of
the decoder and `14` of the syndrome and the decision. -/
theorem length_facL : facL.length = facK := by
  have h1 : rmStA.length = 26 := by decide
  have h2 : rmStB.length = 14 := by decide
  simp only [facL, rmEnc, rmT, rmDec, rmSyn, List.length_append, List.length_map,
    List.length_finRange, infoQ, List.length_cons, List.length_nil, List.length_flatMap,
    length_tInjL, h1, h2, rmStC]
  simp [facK]

/-! ### The parts of the factory -/

/-- An entry of the concatenation of lists of the same length `n`: the entry `n j + r` is the
entry `r` of the list `j`. -/
theorem getD_flatMap_of_length {α β : Type*} (f : α → List β) {L : List α} {n : ℕ}
    (hf : ∀ a ∈ L, (f a).length = n) {j r : ℕ} (hj : j < L.length) (hr : r < n) (d : β) :
    (L.flatMap f).getD (n * j + r) d = (f L[j]).getD r d := by
  induction L generalizing j with
  | nil => simp at hj
  | cons a L ih =>
    have ha := hf a List.mem_cons_self
    rw [List.flatMap_cons]
    rcases j with _ | j
    · rw [List.getD_append _ _ _ _ (by omega)]
      simp
    · rw [List.getD_append_right _ _ _ _ (by rw [ha, Nat.mul_succ]; omega), ha,
        show n * (j + 1) + r - n = n * j + r by rw [Nat.mul_succ]; omega]
      exact ih (fun b hb => hf b (List.mem_cons_of_mem a hb)) (by simpa using hj)

/-- The encoder has `62` locations. -/
theorem length_rmEnc : rmEnc.length = 62 := by
  have h1 : rmStA.length = 26 := by decide
  have h2 : rmStB.length = 14 := by decide
  simp [rmEnc, infoQ, h1, h2, rmStC]

/-- The injections have `75` locations. -/
theorem length_rmT : rmT.length = 75 := by
  simp [rmT, List.length_flatMap, length_tInjL]

/-- The decoder has `42` locations. -/
theorem length_rmDec : rmDec.length = 42 := by
  have h1 : rmStA.length = 26 := by decide
  have h2 : rmStB.length = 14 := by decide
  simp [rmDec, h1, h2, rmStC]

/-- The location `5 j + r` of the injections is the location `r` of the injection `j`. -/
theorem rmT_getD (j : Fin 15) {r : ℕ} (hr : r < 5) (d : WLoc FW) :
    rmT.getD (5 * j.val + r) d = (tInjL (FW.q j) (FW.m j) (FW.c j)).getD r d := by
  rw [rmT, getD_flatMap_of_length _ (fun i _ => length_tInjL _ _ _) (by simp) hr]
  simp

/-- The reading of the syndrome and the decision, location by location. -/
theorem rmSyn_eq : rmSyn = [WLoc.had (FW.q 0), WLoc.had (FW.q 1), WLoc.had (FW.q 3),
    WLoc.had (FW.q 7), WLoc.reset (FW.s 0), WLoc.reset (FW.s 1), WLoc.reset (FW.s 2),
    WLoc.reset (FW.s 3), WLoc.copy (FW.q 0) (FW.s 0), WLoc.copy (FW.q 1) (FW.s 1),
    WLoc.copy (FW.q 3) (FW.s 2), WLoc.copy (FW.q 7) (FW.s 3),
    WLoc.cpauli synS FW.out (fun _ => 0) (fun l => if ∀ k, l.val (FW.s k) = 0 then 0 else 1),
    phaseL FW.out] :=
  rfl

/-- The stabilizer qubits are among the qubits of the encoder's Hadamard gates. -/
theorem synQ_mem_infoQ (k : Fin 4) : synQ k ∈ infoQ := by
  revert k
  decide

/-- **A `CNOT` between two different qubits of the code.** -/
def IsQCnot (k : WLoc FW) : Prop :=
  ∃ i j : Fin 15, i ≠ j ∧ k = WLoc.cnot (FW.q i) (FW.q j)

/-- The `CNOT`s from the stabilizer qubits are between different qubits. -/
theorem isQCnot_of_mem_rmStA {k : WLoc FW} (hk : k ∈ rmStA) : IsQCnot k := by
  obtain ⟨i, -, hi⟩ := List.mem_flatMap.1 hk
  by_cases h : i ∈ infoQ
  · rw [ite_eq_left h] at hi
    exact absurd hi List.not_mem_nil
  · rw [ite_eq_right h] at hi
    obtain ⟨k', -, hk'⟩ := List.mem_filterMap.1 hi
    by_cases h' : rmH i k' = true
    · rw [ite_eq_left h'] at hk'
      exact ⟨synQ k', i, fun e => h (e ▸ synQ_mem_infoQ k'), (Option.some.inj hk').symm⟩
    · rw [ite_eq_right h'] at hk'
      cases hk'

/-- The `CNOT`s from the logical qubit are between different qubits. -/
theorem isQCnot_of_mem_rmStB {k : WLoc FW} (hk : k ∈ rmStB) : IsQCnot k := by
  obtain ⟨i, -, hi⟩ := List.mem_filterMap.1 hk
  by_cases h : i = 2
  · rw [ite_eq_left h] at hi
    cases hi
  · rw [ite_eq_right h] at hi
    exact ⟨2, i, Ne.symm h, (Option.some.inj hi).symm⟩

/-- The `CNOT`s onto the logical qubit are between different qubits. -/
theorem isQCnot_of_mem_rmStC {k : WLoc FW} (hk : k ∈ rmStC) : IsQCnot k := by
  simp only [rmStC, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl
  · exact ⟨0, 2, by decide, rfl⟩
  · exact ⟨1, 2, by decide, rfl⟩

/-- The locations of the decoder are `CNOT`s between different qubits of the code. -/
theorem isQCnot_of_mem_rmDec {k : WLoc FW} (hk : k ∈ rmDec) : IsQCnot k := by
  simp only [rmDec, List.mem_append] at hk
  rcases hk with (hk | hk) | hk
  exacts [isQCnot_of_mem_rmStC hk, isQCnot_of_mem_rmStB hk, isQCnot_of_mem_rmStA hk]

/-- The locations of the encoder are preparations of qubits of the code in `|0⟩`, Hadamard
gates on them and `CNOT`s between two of them. -/
theorem mem_rmEnc {k : WLoc FW} (hk : k ∈ rmEnc) :
    (∃ i, k = prep0 (FW.q i)) ∨ (∃ i, k = WLoc.had (FW.q i)) ∨ IsQCnot k := by
  simp only [rmEnc, List.mem_append, List.mem_map, List.mem_finRange, true_and] at hk
  rcases hk with (((⟨i, rfl⟩ | ⟨i, -, rfl⟩) | hk) | hk) | hk
  · exact Or.inl ⟨i, rfl⟩
  · exact Or.inr (Or.inl ⟨i, rfl⟩)
  · exact Or.inr (Or.inr (isQCnot_of_mem_rmStA hk))
  · exact Or.inr (Or.inr (isQCnot_of_mem_rmStB hk))
  · exact Or.inr (Or.inr (isQCnot_of_mem_rmStC hk))

/-- A `CNOT` between two different qubits of the code has a measurement-free gadget. -/
theorem IsQCnot.mem_mfDom {k : WLoc FW} (h : IsQCnot k) : k ∈ mfDom FW.isBit := by
  obtain ⟨i, j, hij, rfl⟩ := h
  exact ⟨⟨fun e => hij (FW.q.inj e), rfl, rfl⟩, fun _ _ e => nomatch e⟩

/-- A `CNOT` between two qubits of the code is not a copy. -/
theorem IsQCnot.ne_copy {k : WLoc FW} (h : IsQCnot k) (q c : FW) : k ≠ WLoc.copy q c := by
  obtain ⟨i, j, -, rfl⟩ := h
  exact fun e => nomatch e

/-- A `CNOT` acts on at most two wires. -/
theorem IsQCnot.card_supp_le {k : WLoc FW} (h : IsQCnot k) : k.supp.card ≤ 2 := by
  obtain ⟨i, j, -, rfl⟩ := h
  exact Finset.card_le_two

/-- The location on no wire has a measurement-free gadget. -/
theorem idle_empty_mem_mfDom : (WLoc.idle ∅ : WLoc FW) ∈ mfDom FW.isBit :=
  ⟨fun _ hw => absurd hw (Finset.notMem_empty _), fun _ _ e => nomatch e⟩

/-- An entry of a list of locations with measurement-free gadgets, padded by the location on no
wire, has a measurement-free gadget. -/
theorem getD_mem_mfDom {L : List (WLoc FW)} (h : ∀ k ∈ L, k ∈ mfDom FW.isBit) (l : ℕ) :
    L.getD l (WLoc.idle ∅) ∈ mfDom FW.isBit := by
  rcases getD_mem_or L l (WLoc.idle ∅) with hm | he
  · exact h _ hm
  · rw [he]
    exact idle_empty_mem_mfDom

/-- The locations of the encoder have measurement-free gadgets. -/
theorem mem_mfDom_of_mem_rmEnc {k : WLoc FW} (hk : k ∈ rmEnc) : k ∈ mfDom FW.isBit := by
  rcases mem_rmEnc hk with ⟨i, rfl⟩ | ⟨i, rfl⟩ | h
  · exact ⟨⟨fun w hw => by rw [Finset.mem_singleton.1 hw]; rfl, sum_normSq_reset _⟩,
      isPrep0_prep0 _⟩
  · exact ⟨rfl, fun _ _ e => nomatch e⟩
  · exact h.mem_mfDom

/-- The locations of the reading of the syndrome and of the decision have measurement-free
gadgets. -/
theorem mem_mfDom_of_mem_rmSyn {k : WLoc FW} (hk : k ∈ rmSyn) : k ∈ mfDom FW.isBit := by
  simp only [rmSyn, List.mem_append, List.mem_map, List.mem_finRange, true_and, List.mem_cons,
    List.not_mem_nil, or_false] at hk
  rcases hk with ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩) | rfl | rfl
  · exact ⟨rfl, fun _ _ e => nomatch e⟩
  · exact ⟨rfl, fun _ _ e => nomatch e⟩
  · exact ⟨⟨rfl, rfl⟩, fun _ _ e => nomatch e⟩
  · refine ⟨⟨fun w hw => ?_, rfl⟩, fun _ _ e => nomatch e⟩
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hw
    rfl
  · exact phaseL_mem_mfDom rfl

/-- The locations of an injection with its magic state act on at most two wires. -/
theorem card_supp_le_of_mem_tInjL {q a c : FW} {k : WLoc FW} (hk : k ∈ tInjL q a c) :
    k.supp.card ≤ 2 := by
  simp only [tInjL, injL, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl <;> simp [WLoc.supp, prepT, Finset.card_le_two]

/-- **Every copy of the reading of the syndrome writes onto a bit reset before it**: the copy
`k` is at the position `8 + k`, the reset of its bit at `4 + k`, and in between are only
resets and copies of the other syndrome bits. -/
theorem copyFresh_rmSyn : CopyFresh rmSyn := by
  rw [rmSyn_eq]
  intro l q c h
  rcases l with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | l <;>
    simp only [List.getD_cons_succ, List.getD_cons_zero, reduceCtorEq, WLoc.copy.injEq,
      List.getD_nil, phaseL] at h
  all_goals obtain ⟨-, rfl⟩ := h
  · refine ⟨4, by norm_num, rfl, fun m h1 h2 => ?_⟩
    interval_cases m <;> simp [WLoc.supp]
  · refine ⟨5, by norm_num, rfl, fun m h1 h2 => ?_⟩
    interval_cases m <;> simp [WLoc.supp]
  · refine ⟨6, by norm_num, rfl, fun m h1 h2 => ?_⟩
    interval_cases m <;> simp [WLoc.supp]
  · refine ⟨7, by norm_num, rfl, fun m h1 h2 => ?_⟩
    interval_cases m <;> simp [WLoc.supp]

/-! ### The locations of the factory -/

/-- The locations of the factory before the decoder are those of the encoder and of the
injections. -/
theorem facL_getD_of_lt {l : ℕ} (hl : l < 137) (d : WLoc FW) :
    facL.getD l d = (rmEnc ++ rmT).getD l d := by
  have h1 : (rmEnc ++ rmT).length = 137 := by simp [length_rmEnc, length_rmT]
  have h2 : (rmEnc ++ rmT ++ rmDec).length = 179 := by
    simp [length_rmEnc, length_rmT, length_rmDec]
  rw [facL, List.getD_append _ _ _ _ (by omega), List.getD_append _ _ _ _ (by omega)]

/-- The location `62 + 5 j + r` of the factory is the location `r` of the injection `j`. -/
theorem facL_getD_rmT (j : Fin 15) {r : ℕ} (hr : r < 5) (d : WLoc FW) :
    facL.getD (62 + (5 * j.val + r)) d = (tInjL (FW.q j) (FW.m j) (FW.c j)).getD r d := by
  have hj := j.isLt
  rw [facL_getD_of_lt (by omega), List.getD_append_right _ _ _ _ (by rw [length_rmEnc]; omega),
    length_rmEnc, Nat.add_sub_cancel_left, rmT_getD j hr]

/-- The preparation of the magic state `i` is at the position `62 + 5 i` of the factory. -/
theorem facL_getD_tSlot (i : Fin 15) :
    facL.getD (62 + 5 * i.val) (WLoc.idle ∅) = prepT (FW.m i) :=
  facL_getD_rmT i (r := 0) (by norm_num) _

/-- The locations of the factory other than the preparations of magic states have
measurement-free gadgets. -/
theorem facL_getD_mem_mfDom {l : ℕ} (hl : ∀ i : Fin 15, l ≠ 62 + 5 * i.val) :
    facL.getD l (WLoc.idle ∅) ∈ mfDom FW.isBit := by
  rcases lt_or_ge l 62 with h1 | h1
  · rw [facL_getD_of_lt (by omega), List.getD_append _ _ _ _ (by rw [length_rmEnc]; omega)]
    exact getD_mem_mfDom (fun k hk => mem_mfDom_of_mem_rmEnc hk) l
  rcases lt_or_ge l 137 with h2 | h2
  · obtain ⟨j, r, hj, hr, rfl⟩ : ∃ j r, j < 15 ∧ r < 5 ∧ l = 62 + (5 * j + r) :=
      ⟨(l - 62) / 5, (l - 62) % 5, by omega, Nat.mod_lt _ (by norm_num), by omega⟩
    rw [show j = (⟨j, hj⟩ : Fin 15).val from rfl, facL_getD_rmT _ hr]
    rcases r with _ | r
    · exact (hl ⟨j, hj⟩ rfl).elim
    · rw [tInjL, List.getD_cons_succ]
      exact getD_mem_mfDom (fun k hk => mem_mfDom_of_mem_injL (q := FW.q ⟨j, hj⟩)
        (a := FW.m ⟨j, hj⟩) (c := FW.c ⟨j, hj⟩) rfl rfl rfl (fun e => nomatch e) hk) r
  · have h : (rmEnc ++ rmT).length = 137 := by simp [length_rmEnc, length_rmT]
    rw [facL, List.append_assoc, List.getD_append_right _ _ _ _ (by omega)]
    refine getD_mem_mfDom (fun k hk => ?_) _
    rcases List.mem_append.1 hk with hk | hk
    · exact (isQCnot_of_mem_rmDec hk).mem_mfDom
    · exact mem_mfDom_of_mem_rmSyn hk

/-- The other locations of the factory are not preparations of magic states. -/
theorem facL_getD_notMem_tFr {l : ℕ} (hl : ∀ i : Fin 15, l ≠ 62 + 5 * i.val) :
    facL.getD l (WLoc.idle ∅) ∉ (tFr : Set (WLoc FW)) :=
  notMem_tFr_of_mem_mfDom (facL_getD_mem_mfDom hl)

/-- **The locations of the factory have gadgets in the table with magic states.** -/
theorem facL_mem_mfDomT {k : WLoc FW} (hk : k ∈ facL) : k ∈ mfDomT FW.isBit := by
  simp only [facL, List.mem_append] at hk
  rcases hk with ((hk | hk) | hk) | hk
  · exact mem_mfDomT_of_mem_mfDom (mem_mfDom_of_mem_rmEnc hk)
  · obtain ⟨i, -, hk⟩ := List.mem_flatMap.1 hk
    exact mem_mfDomT_of_mem_injT (q := FW.q i) (a := FW.m i) (c := FW.c i) rfl rfl rfl
      (fun e => nomatch e) hk
  · exact mem_mfDomT_of_mem_mfDom (isQCnot_of_mem_rmDec hk).mem_mfDom
  · exact mem_mfDomT_of_mem_mfDom (mem_mfDom_of_mem_rmSyn hk)

/-- **Every copy of the factory writes onto a bit reset before it** and not touched since. -/
theorem copyFresh_facL : CopyFresh facL := by
  refine ((CopyFresh.append ?_ ?_).append ?_).append copyFresh_rmSyn
  · refine copyFresh_of_forall fun k hk q c => ?_
    rcases mem_rmEnc hk with ⟨i, rfl⟩ | ⟨i, rfl⟩ | h
    · exact fun e => nomatch e
    · exact fun e => nomatch e
    · exact h.ne_copy q c
  · exact copyFresh_flatMap _ _ fun i _ =>
      copyFresh_tInjL (fun e => nomatch e) (fun e => nomatch e)
  · exact copyFresh_of_forall fun k hk => (isQCnot_of_mem_rmDec hk).ne_copy

/-- The locations of the factory act on at most five wires. -/
theorem card_supp_facL_le {k : WLoc FW} (hk : k ∈ facL) : k.supp.card ≤ 5 := by
  simp only [facL, List.mem_append] at hk
  rcases hk with ((hk | hk) | hk) | hk
  · rcases mem_rmEnc hk with ⟨i, rfl⟩ | ⟨i, rfl⟩ | h
    · simp [prep0, WLoc.supp]
    · simp [WLoc.supp]
    · exact h.card_supp_le.trans (by norm_num)
  · obtain ⟨i, -, hk⟩ := List.mem_flatMap.1 hk
    exact (card_supp_le_of_mem_tInjL hk).trans (by norm_num)
  · exact (isQCnot_of_mem_rmDec hk).card_supp_le.trans (by norm_num)
  · simp only [rmSyn, List.mem_append, List.mem_map, List.mem_finRange, true_and,
      List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩) | rfl | rfl
    · simp [WLoc.supp]
    · simp [WLoc.supp]
    · exact Finset.card_le_two.trans (by norm_num)
    · refine (Finset.card_insert_le _ _).trans ?_
      have : synS.card ≤ 4 := Finset.card_image_le.trans (by simp)
      omega
    · simp [phaseL, WLoc.supp]

end MFGad

end HilbertMB
