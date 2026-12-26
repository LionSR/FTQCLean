/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Universal.CrModel

/-!
# The compiled word of an adaptive circuit in time steps

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Definition 10.1 and
Theorem 10.4 (L8775) with Section 15.1.1.

The compiled word of an ideal adaptive circuit in time steps (`CRec.cword`, `CRec.csched`) is an
adaptive word in time steps: within the window of a step of the circuit, the measurements come
first, then the loads, the words of the controlled unitaries and the unloads, every instruction
on its own qubits and the control qubits of its anchor, which lie in its qubits. Every record
slot is still written once, and the size of the word is linear in the number of locations of
the circuit, records free.

## Main statements

* `CRec.slotsInj_cword`, `CRec.awSched_csched`: the compiled word is an adaptive word in time
  steps writing every slot once.
* `CRec.awsize_csched_le`: its size.
-/

open Finset

namespace CRec

open HilbertMB.MemTower.FProg MagicRealize

/-! ### Adaptive words from lists of letters with their steps -/

section Pairwise

variable {J R : Type}

/-- **Two letters with their steps in the order of an adaptive word in time steps**: unless the
second is at a later step, they act on disjoint qubits and the first is not a measurement
followed by a controlled phase gate. -/
def AOrd (p q : ALetter J R × ℕ) : Prop :=
  q.2 ≤ p.2 → (gateQs p.1.shape).Disjoint (gateQs q.1.shape) ∧
    (p.1.isMeas = true → q.1.isSc = false)

/-- Two letters at increasing steps are in order. -/
theorem aOrd_of_lt {p q : ALetter J R × ℕ} (h : p.2 < q.2) : AOrd p q :=
  fun h' => absurd h' (not_le.mpr h)

/-- **A list of letters with a list of steps is an adaptive word in time steps** when every two
letters, paired with their steps, are in order. -/
theorem awSched_of_pairwise {gl : List (ALetter J R)} {S : List ℕ} (hS : S.length = gl.length)
    (h : (gl.zip S).Pairwise AOrd) : AWSched gl.get fun i => S.getD i.val 0 := by
  have key : ∀ i j : Fin gl.length, i < j → S.getD j.val 0 ≤ S.getD i.val 0 →
      (gateQs (gl.get i).shape).Disjoint (gateQs (gl.get j).shape) ∧
        ((gl.get i).isMeas = true → (gl.get j).isSc = false) := by
    intro i j hij hji
    have hi : i.val < (gl.zip S).length := by simp [hS]
    have hj : j.val < (gl.zip S).length := by simp [hS]
    have key := List.pairwise_iff_getElem.mp h i j hi hj hij
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at hji
    simp only [AOrd, List.getElem_zip] at key
    exact key hji
  exact ⟨fun i j hij hji => (key i j hij hji).1, fun i j hij hji => (key i j hij hji).2⟩

/-- **Letters at strictly increasing steps are in order.** -/
theorem pairwise_aOrd_zip_range {l : List (ALetter J R)} {n : ℕ} (hl : n ≤ l.length) (t : ℕ) :
    (l.zip ((List.range n).map (t + ·))).Pairwise AOrd := by
  have hP : ((l.zip ((List.range n).map (t + ·))).map Prod.snd).Pairwise (· < ·) := by
    rw [List.map_snd_zip (by simpa using hl)]
    exact List.pairwise_map.mpr (List.pairwise_lt_range.imp fun h => by omega)
  exact (List.pairwise_map.mp hP).imp aOrd_of_lt

/-- Two positions of a list at which a partial function takes the same value are equal when the
values of the function along the list, where defined, are distinct. -/
theorem eq_of_nodup_filterMap {α β : Type*} {f : α → Option β} {l : List α}
    (h : (l.filterMap f).Nodup) {i j : ℕ} (hi : i < l.length) (hj : j < l.length) {b : β}
    (hbi : f l[i] = some b) (hbj : f l[j] = some b) : i = j := by
  induction l generalizing i j with
  | nil => simp at hi
  | cons a l ih =>
    have hl : (l.filterMap f).Nodup := h.sublist ((List.sublist_cons_self a l).filterMap f)
    have hnot : ∀ m (hm : m < l.length), f a = some b → f l[m] = some b → False := by
      intro m hm ha hm'
      rw [List.filterMap_cons_some ha, List.nodup_cons] at h
      exact h.1 (List.mem_filterMap.mpr ⟨l[m], List.getElem_mem hm, hm'⟩)
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j => exact (hnot j (by simpa using hj) hbi hbj).elim
    | succ i =>
      cases j with
      | zero => exact (hnot i (by simpa using hi) hbj hbi).elim
      | succ j => exact congrArg (· + 1) (ih hl (by simpa using hi) (by simpa using hj) hbi hbj)

end Pairwise

variable {K : Type} {κ A : K → Type} [∀ k, Fintype (κ k)] [∀ k, Nonempty (κ k)]
  [∀ k, Fintype (A k)] [∀ k, DecidableEq (A k)] {ι R : Type} [DecidableEq ι]

/-! ### The record slots -/

omit [∀ k, Fintype (κ k)] [DecidableEq ι] in
/-- The letters of an instruction write its record slot. -/
theorem filterMap_slot_iword (w : ∀ k, List (RGate (κ k ⊕ A k))) (a : AInstr κ A ι R) :
    (iword w a).filterMap ALetter.slot = (AInstr.slot a).toList := by
  cases a with
  | meas q s => rfl
  | gate k e f => simp [iword, loads, loadL, ALetter.slot, AInstr.slot, List.filterMap_flatMap]

/-- **The compiled word writes the record slots of the circuit**, in order. -/
theorem filterMap_slot_cword (c : ACircuit κ A ι R) (w : ∀ k, List (RGate (κ k ⊕ A k))) :
    (cword c w).filterMap ALetter.slot = c.layers.flatten.filterMap AInstr.slot := by
  rw [cword, List.filterMap_flatMap, List.filterMap_eq_flatMap_toList]
  exact congrArg (fun F => c.layers.flatten.flatMap F) (funext (filterMap_slot_iword w))

/-- **Every record slot is written once by the compiled word.** -/
theorem slotsInj_cword (c : ACircuit κ A ι R) (w : ∀ k, List (RGate (κ k ⊕ A k))) :
    SlotsInj (cword c w).get := by
  have h : ((cword c w).filterMap ALetter.slot).Nodup := by
    rw [filterMap_slot_cword]
    exact c.nodup
  intro i j s hi hj
  exact Fin.ext (eq_of_nodup_filterMap h i.isLt j.isLt hi hj)

/-! ### The time steps -/

/-- **The qubit of the circuit carrying a qubit of the register**: a qubit carries itself and its
control qubits. -/
def cqBase : CQ A ι → ι :=
  Sum.elim id Prod.fst

omit [∀ k, Fintype (A k)] [∀ k, DecidableEq (A k)] [DecidableEq ι] in
/-- The letters of a load act on its control qubit, and none is a measurement. -/
theorem shape_of_mem_loadL {q : CQ A ι} {f : (R → F2) → Bool} {x : ALetter (CQ A ι) R}
    (h : x ∈ loadL q f) : gateQs x.shape = [q] ∧ x.isMeas = false := by
  simp only [loadL, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩

omit [∀ k, Fintype (A k)] [∀ k, DecidableEq (A k)] [DecidableEq ι] in
/-- The qubits of the controlled gate of an instruction are carried by its qubits. -/
theorem cqBase_ce (k : K) (e : κ k ↪ ι) (z : κ k ⊕ A k) :
    cqBase (ce k e z) ∈ univ.map e := by
  cases z with
  | inl z => simp [ce, cqBase]
  | inr a => simp [ce, cqBase, anchor]

omit [DecidableEq ι] in
/-- **The letters of a gate**: none is a measurement, and their qubits are carried by the qubits
of the gate. -/
theorem of_mem_iword_gate (w : ∀ k, List (RGate (κ k ⊕ A k))) {k : K} {e : κ k ↪ ι}
    {f : (R → F2) → A k} {x : ALetter (CQ A ι) R} (h : x ∈ iword w (.gate k e f)) :
    x.isMeas = false ∧ ∀ y ∈ gateQs x.shape, cqBase y ∈ univ.map e := by
  have hl : ∀ x ∈ loads k e f,
      x.isMeas = false ∧ ∀ y ∈ gateQs x.shape, cqBase y ∈ univ.map e := by
    intro x hx
    obtain ⟨a, -, hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨h1, h2⟩ := shape_of_mem_loadL hx
    refine ⟨h2, fun y hy => ?_⟩
    rw [h1, List.mem_singleton] at hy
    subst hy
    exact Finset.mem_map_of_mem _ (Finset.mem_univ _)
  simp only [iword, List.mem_append] at h
  rcases h with (h | h) | h
  · exact hl x h
  · obtain ⟨g, -, rfl⟩ := List.mem_map.mp h
    refine ⟨rfl, fun y hy => ?_⟩
    rw [ALetter.shape, gateQs_rmap, List.mem_map] at hy
    obtain ⟨z, -, rfl⟩ := hy
    exact cqBase_ce k e z
  · exact hl x h

/-- **The qubits of the letters of an instruction** are carried by its qubits. -/
theorem cqBase_mem_foot (w : ∀ k, List (RGate (κ k ⊕ A k))) {a : AInstr κ A ι R}
    {x : ALetter (CQ A ι) R} (h : x ∈ iword w a) {y : CQ A ι} (hy : y ∈ gateQs x.shape) :
    cqBase y ∈ a.foot := by
  cases a with
  | meas q s =>
    simp only [iword, List.mem_singleton] at h
    subst h
    simp only [ALetter.shape, gateQs, List.mem_singleton] at hy
    subst hy
    simp [cqBase, AInstr.foot]
  | gate k e f => exact (of_mem_iword_gate w h).2 y hy

omit [∀ k, Fintype (κ k)] [DecidableEq ι] in
/-- The steps of an instruction are as many as its letters. -/
theorem length_isteps (w : ∀ k, List (RGate (κ k ⊕ A k))) (L t : ℕ) (a : AInstr κ A ι R) :
    (isteps w L t a).length = (iword w a).length := by
  cases a with
  | meas q s => rfl
  | gate k e f => simp [isteps, iword, loads, loadL, List.length_flatMap]

omit [∀ k, Fintype (κ k)] [∀ k, Nonempty (κ k)] [∀ k, DecidableEq (A k)] [DecidableEq ι] in
/-- **The window of a gate**: its letters are at the steps after `t` and before `t + L + 9`. -/
theorem mem_isteps_gate {w : ∀ k, List (RGate (κ k ⊕ A k))} {L : ℕ}
    (hw : ∀ k, (w k).length ≤ L) {t s : ℕ} {k : K} {e : κ k ↪ ι} {f : (R → F2) → A k}
    (h : s ∈ isteps w L t (.gate k e f)) : t < s ∧ s < t + (L + 9) := by
  have := hw k
  simp only [isteps, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range] at h
  rcases h with (⟨-, -, j, hj, rfl⟩ | ⟨j, hj, rfl⟩) | ⟨-, -, j, hj, rfl⟩ <;> omega

/-- **A letter of an instruction with its step in the window from `t`**: the step lies in the
window, a measurement is at its start, a controlled phase gate after it, and the qubits of the
letter are carried by those of the instruction. -/
theorem window_iword {w : ∀ k, List (RGate (κ k ⊕ A k))} {L : ℕ} (hw : ∀ k, (w k).length ≤ L)
    {t : ℕ} {a : AInstr κ A ι R} {p : ALetter (CQ A ι) R × ℕ}
    (hp : p ∈ (iword w a).zip (isteps w L t a)) :
    (∀ y ∈ gateQs p.1.shape, cqBase y ∈ a.foot) ∧ t ≤ p.2 ∧ p.2 < t + (L + 9) ∧
      (p.1.isMeas = true → p.2 = t) ∧ (p.1.isSc = true → t < p.2) := by
  obtain ⟨h1, h2⟩ := List.of_mem_zip hp
  refine ⟨fun y hy => cqBase_mem_foot w h1 hy, ?_⟩
  cases a with
  | meas q s =>
    simp only [iword, isteps, List.mem_singleton] at h1 h2
    exact ⟨by omega, by omega, fun _ => h2, fun h => by simp [h1, ALetter.isSc] at h⟩
  | gate k e f =>
    have h3 := mem_isteps_gate hw h2
    have hm := (of_mem_iword_gate w h1).1
    exact ⟨by omega, by omega, fun h => by simp [hm] at h, fun _ => h3.1⟩

omit [∀ k, Fintype (κ k)] [DecidableEq ι] in
/-- **The loads of an instruction are in order** from any step: the loads of one parameter at
increasing steps, those of distinct parameters on distinct control qubits. -/
theorem pairwise_zip_loads (k : K) (e : κ k ↪ ι) (f : (R → F2) → A k) (t : ℕ) :
    ((loads k e f).zip ((univ : Finset (A k)).toList.flatMap fun _ =>
      (List.range 4).map fun j => t + j)).Pairwise AOrd := by
  rw [loads, zip_flatMap_flatMap _ fun a _ => by simp [loadL], List.pairwise_flatMap]
  refine ⟨fun a _ => pairwise_aOrd_zip_range (by simp [loadL]) t,
    (Finset.nodup_toList _).imp ?_⟩
  intro a b hab p hp q hq _
  obtain ⟨hp1, hp2⟩ := shape_of_mem_loadL (List.of_mem_zip hp).1
  obtain ⟨hq1, -⟩ := shape_of_mem_loadL (List.of_mem_zip hq).1
  refine ⟨?_, fun h => absurd (hp2 ▸ h) (by decide)⟩
  rw [hp1, hq1]
  intro y hy hy'
  rw [List.mem_singleton] at hy hy'
  rw [hy] at hy'
  exact hab (sigma_mk_injective (Prod.mk.inj (Sum.inr.inj hy')).2)

omit [∀ k, Fintype (κ k)] [DecidableEq ι] in
/-- **The letters of an instruction are in order** in its window. -/
theorem pairwise_zip_iword {w : ∀ k, List (RGate (κ k ⊕ A k))} {L : ℕ}
    (hw : ∀ k, (w k).length ≤ L) (t : ℕ) (a : AInstr κ A ι R) :
    ((iword w a).zip (isteps w L t a)).Pairwise AOrd := by
  cases a with
  | meas q s => simp [iword, isteps]
  | gate k e f =>
    have := hw k
    simp only [iword, isteps]
    rw [List.zip_append, List.zip_append, List.pairwise_append, List.pairwise_append]
    · refine ⟨⟨pairwise_zip_loads k e f _, pairwise_aOrd_zip_range (by simp) _,
        fun p hp q hq => aOrd_of_lt ?_⟩, pairwise_zip_loads k e f _,
        fun p hp q hq => aOrd_of_lt ?_⟩
      · have hp' := (List.of_mem_zip hp).2
        have hq' := (List.of_mem_zip hq).2
        simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hp' hq'
        obtain ⟨-, -, j, hj, hpj⟩ := hp'
        obtain ⟨j', hj', hqj⟩ := hq'
        omega
      · have hq' := (List.of_mem_zip hq).2
        simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hq'
        obtain ⟨-, -, j', hj', hqj⟩ := hq'
        rcases List.mem_append.mp hp with hp | hp
        · have hp' := (List.of_mem_zip hp).2
          simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hp'
          obtain ⟨-, -, j, hj, hpj⟩ := hp'
          omega
        · have hp' := (List.of_mem_zip hp).2
          simp only [List.mem_map, List.mem_range] at hp'
          obtain ⟨j, hj, hpj⟩ := hp'
          omega
    · simp [loads, loadL, List.length_flatMap]
    · simp [loads, loadL, List.length_flatMap]

/-- The compiled word, step by step. -/
theorem cword_eq (c : ACircuit κ A ι R) (w : ∀ k, List (RGate (κ k ⊕ A k))) :
    cword c w = c.layers.zipIdx.flatMap fun Lt => Lt.1.flatMap (iword w) := by
  rw [cword]
  conv_lhs => rw [← List.zipIdx_map_fst 0 c.layers]
  rw [List.flatten_eq_flatMap, List.flatMap_assoc, List.flatMap_map]
  rfl

/-- The steps of the compiled word are as many as its letters. -/
theorem length_csteps [Fintype K] (c : ACircuit κ A ι R)
    (w : ∀ k, List (RGate (κ k ⊕ A k))) :
    (csteps c w).length = (cword c w).length := by
  rw [cword_eq, csteps]
  simp only [List.length_flatMap, length_isteps]

/-- **The letters of the compiled word with their steps**: the letters of every instruction of a
step `t` of the circuit with their steps in the window from `t (L + 9)`. -/
theorem zip_cword_csteps [Fintype K] (c : ACircuit κ A ι R)
    (w : ∀ k, List (RGate (κ k ⊕ A k))) :
    (cword c w).zip (csteps c w) = c.layers.zipIdx.flatMap fun Lt => Lt.1.flatMap fun a =>
      (iword w a).zip (isteps w (Lw w) (Lt.2 * (Lw w + 9)) a) := by
  rw [cword_eq, csteps, zip_flatMap_flatMap]
  · exact congrArg (fun F => c.layers.zipIdx.flatMap F)
      (funext fun Lt => zip_flatMap_flatMap Lt.1 fun a _ => (length_isteps w _ _ a).symm)
  · intro Lt _
    simp only [List.length_flatMap, length_isteps]

omit [∀ k, Fintype (κ k)] [∀ k, Nonempty (κ k)] [∀ k, Fintype (A k)]
  [∀ k, DecidableEq (A k)] in
/-- Every word of a controlled unitary has length at most `Lw w`. -/
theorem length_le_Lw [Fintype K] (w : ∀ k, List (RGate (κ k ⊕ A k))) (k : K) :
    (w k).length ≤ Lw w :=
  Finset.le_sup (f := fun k => (w k).length) (mem_univ k)

/-- **The compiled word is an adaptive word in time steps.** -/
theorem awSched_csched [Fintype K] (c : ACircuit κ A ι R) (w : ∀ k, List (RGate (κ k ⊕ A k))) :
    AWSched (cword c w).get (csched c w) := by
  have hw := length_le_Lw w
  refine awSched_of_pairwise (length_csteps c w) ?_
  rw [zip_cword_csteps, List.pairwise_flatMap]
  refine ⟨fun Lt hLt => ?_, ?_⟩
  · have hLc : Lt.1 ∈ c.layers := by
      rw [← List.zipIdx_map_fst 0 c.layers]
      exact List.mem_map_of_mem hLt
    rw [List.pairwise_flatMap]
    refine ⟨fun a _ => pairwise_zip_iword hw _ a, (c.disj _ hLc).imp ?_⟩
    intro a b hab p hp q hq _
    obtain ⟨hpf, -, -, hpm, -⟩ := window_iword hw hp
    obtain ⟨hqf, -, -, -, hqs⟩ := window_iword hw hq
    refine ⟨fun y hyp hyq => Finset.disjoint_left.mp hab (hpf y hyp) (hqf y hyq), fun hm => ?_⟩
    cases hs : q.1.isSc
    · rfl
    · have := hpm hm
      have := hqs hs
      omega
  · have hP : (c.layers.zipIdx.map Prod.snd).Pairwise (· < ·) := by
      rw [List.zipIdx_map_snd]
      exact List.pairwise_lt_range'
    refine (List.pairwise_map.mp hP).imp ?_
    intro Lt Lt' hlt p hp q hq
    refine aOrd_of_lt ?_
    obtain ⟨a, -, ha⟩ := List.mem_flatMap.mp hp
    obtain ⟨b, -, hb⟩ := List.mem_flatMap.mp hq
    have h1 := (window_iword hw ha).2.2.1
    have h2 := (window_iword hw hb).2.1
    have h3 : (Lt.2 + 1) * (Lw w + 9) ≤ Lt'.2 * (Lw w + 9) := Nat.mul_le_mul_right _ hlt
    rw [add_one_mul] at h3
    omega

/-! ### The size -/

/-- **A letter of the compiled word** comes from an instruction `a` of a step `t` of the circuit:
with its step, it is a letter of `a` with a step of the window from `t (L + 9)`. -/
theorem exists_of_cword [Fintype K] (c : ACircuit κ A ι R)
    (w : ∀ k, List (RGate (κ k ⊕ A k))) (i : Fin (cword c w).length) :
    ∃ t < c.layers.length, ∃ a ∈ c.layers.getD t [], ((cword c w).get i, csched c w i) ∈
      (iword w a).zip (isteps w (Lw w) (t * (Lw w + 9)) a) := by
  have hi : i.val < ((cword c w).zip (csteps c w)).length := by simp [length_csteps]
  have hmem : ((cword c w).get i, csched c w i) ∈ (cword c w).zip (csteps c w) := by
    refine List.mem_iff_getElem.mpr ⟨i, hi, ?_⟩
    rw [List.getElem_zip, List.get_eq_getElem]
    simp only [csched]
    rw [List.getD_eq_getElem _ _ (by rw [length_csteps]; exact i.isLt)]
  rw [zip_cword_csteps] at hmem
  obtain ⟨⟨l, t⟩, hLt, hx⟩ := List.mem_flatMap.mp hmem
  obtain ⟨a, hal, hp⟩ := List.mem_flatMap.mp hx
  obtain ⟨ht, hl⟩ := List.mem_zipIdx' hLt
  refine ⟨t, ht, a, ?_, hp⟩
  rw [List.getD_eq_getElem _ _ ht]
  exact hl ▸ hal

/-- **The span of a qubit of the register in the compiled word** is at most `L + 9` times the
number of uses and wait locations in the circuit of the qubit carrying it. -/
theorem wspan_csched_le [Fintype K] [DecidableEq K] (c : ACircuit κ A ι R)
    (w : ∀ k, List (RGate (κ k ⊕ A k))) (q : CQ A ι) :
    wspan (sh (cword c w).get) (csched c w) q ≤ (Lw w + 9) *
      ((stepsOn AInstr.foot c.layers (cqBase q)).card +
        waitsOn AInstr.foot c.layers (cqBase q)) := by
  have key : ∀ i, q ∈ gateQs (sh (cword c w).get i) →
      ∃ t ∈ stepsOn AInstr.foot c.layers (cqBase q),
        t * (Lw w + 9) ≤ csched c w i ∧ csched c w i < t * (Lw w + 9) + (Lw w + 9) := by
    intro i hq
    obtain ⟨t, ht, a, ha, hp⟩ := exists_of_cword c w i
    obtain ⟨h1, h2, h3, -, -⟩ := window_iword (length_le_Lw w) hp
    exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht, a, ha, h1 q hq⟩, h2, h3⟩
  refine Finset.sup_le fun p hp => ?_
  obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
  obtain ⟨t₁, ht₁, h₁, -⟩ := key p.1 (mem_gatesOn.mp hp1)
  obtain ⟨t₂, ht₂, -, h₂⟩ := key p.2 (mem_gatesOn.mp hp2)
  calc csched c w p.2 - csched c w p.1 ≤ (t₂ + 1) * (Lw w + 9) - t₁ * (Lw w + 9) := by
        rw [add_one_mul]
        omega
    _ = (t₂ + 1 - t₁) * (Lw w + 9) := (Nat.sub_mul _ _ _).symm
    _ ≤ _ := by
        rw [mul_comm]
        exact Nat.mul_le_mul_left _ (le_card_stepsOn_add_waitsOn ht₁ ht₂)

omit [∀ k, Fintype (κ k)] [DecidableEq ι] in
/-- The letters of an instruction are at most `8 M + L + 1`, `M` the number of parameters of all
kinds and `L` the length of the longest word of a controlled unitary. -/
theorem length_iword_le [Fintype K] (w : ∀ k, List (RGate (κ k ⊕ A k)))
    (a : AInstr κ A ι R) :
    (iword w a).length ≤ 8 * Fintype.card (Σ k, A k) + Lw w + 1 := by
  cases a with
  | meas q s => simp [iword]
  | gate k e f =>
    have h1 : Fintype.card (A k) ≤ Fintype.card (Σ k, A k) :=
      Fintype.card_le_of_injective (Sigma.mk k) sigma_mk_injective
    have h2 := length_le_Lw w k
    have h3 : (loads k e f).length = 4 * Fintype.card (A k) := by
      simp [loads, loadL, List.length_flatMap, mul_comm]
    simp only [iword, List.length_append, List.length_map, h3]
    omega

/-- **The length of the compiled word**: at most `8 M + L + 1` letters per instruction. -/
theorem length_cword_le [Fintype K] (c : ACircuit κ A ι R)
    (w : ∀ k, List (RGate (κ k ⊕ A k))) :
    (cword c w).length ≤
      (8 * Fintype.card (Σ k, A k) + Lw w + 1) * c.layers.flatten.length := by
  have h := List.sum_le_length_nsmul (c.layers.flatten.map fun a => (iword w a).length)
    (8 * Fintype.card (Σ k, A k) + Lw w + 1) fun n hn => by
      obtain ⟨a, -, rfl⟩ := List.mem_map.mp hn
      exact length_iword_le w a
  rw [List.length_map, smul_eq_mul] at h
  rw [cword, List.length_flatMap]
  exact h.trans_eq (mul_comm _ _)

omit [∀ k, DecidableEq (A k)] [DecidableEq ι] in
/-- **A sum over the register of a function of the carrying qubit** is `M + 1` times the sum over
the qubits. -/
theorem sum_cqBase [Fintype K] [Fintype ι] (g : ι → ℕ) :
    ∑ q : CQ A ι, g (cqBase q) = (Fintype.card (Σ k, A k) + 1) * ∑ x, g x := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [cqBase, Sum.elim_inl, Sum.elim_inr, id, Finset.sum_const, Finset.card_univ,
    smul_eq_mul]
  rw [← Finset.mul_sum]
  ring

/-- **The size of the compiled word in time steps**: at most `(L + 9) (M + 1) (A + 9) T`, `L` the
length of the longest word of a controlled unitary, `M` the number of parameters of all kinds,
`A` a bound on the number of qubits of a gate and `T = c.size` the number of locations of the
circuit, records free. -/
theorem awsize_csched_le [Fintype K] [DecidableEq K] [Fintype ι] (c : ACircuit κ A ι R)
    (w : ∀ k, List (RGate (κ k ⊕ A k))) {Aκ : ℕ}
    (hA : ∀ k, Fintype.card (κ k) ≤ Aκ) :
    awsize (cword c w).get (csched c w) ≤
      (Lw w + 9) * (Fintype.card (Σ k, A k) + 1) * (Aκ + 9) * c.size := by
  have hfoot : ∀ a : AInstr κ A ι R, a.foot.card ≤ Aκ + 1 := fun a => by
    cases a with
    | gate k e f => simpa [AInstr.foot] using (hA k).trans (Nat.le_succ Aκ)
    | meas q s => simp [AInstr.foot]
  have h1 := length_cword_le c w
  have h2 : ∑ q, wspan (sh (cword c w).get) (csched c w) q ≤
      (Fintype.card (Σ k, A k) + 1) * ((Lw w + 9) *
        ((Aκ + 1) * c.layers.flatten.length + ∑ x, waitsOn AInstr.foot c.layers x)) := by
    calc _ ≤ ∑ q : CQ A ι, (Lw w + 9) * ((stepsOn AInstr.foot c.layers (cqBase q)).card +
          waitsOn AInstr.foot c.layers (cqBase q)) :=
          Finset.sum_le_sum fun q _ => wspan_csched_le c w q
      _ = (Fintype.card (Σ k, A k) + 1) * ∑ x, (Lw w + 9) *
          ((stepsOn AInstr.foot c.layers x).card + waitsOn AInstr.foot c.layers x) :=
          sum_cqBase fun x => (Lw w + 9) *
            ((stepsOn AInstr.foot c.layers x).card + waitsOn AInstr.foot c.layers x)
      _ ≤ _ := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
          exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.add_le_add_right
            (sum_card_stepsOn_le AInstr.foot c.layers hfoot) _))
  have h3 : Fintype.card (CQ A ι) = Fintype.card ι * (Fintype.card (Σ k, A k) + 1) := by
    simp only [CQ, Fintype.card_sum, Fintype.card_prod]
    ring
  unfold awsize ACircuit.size sizeT
  rw [h3]
  set L := Lw w
  set M := Fintype.card (Σ k, A k)
  set F := c.layers.flatten.length
  set m := Fintype.card ι
  set W := ∑ x, waitsOn AInstr.foot c.layers x
  have h4 : (L + 9) * (M + 1) * (Aκ + 9) * (F + 2 * m + W) =
      (8 * M + L + 1) * F + m * (M + 1) + (M + 1) * ((L + 9) * ((Aκ + 1) * F + W)) +
        (F * (8 * L * M + 7 * L + 64 * M + 71) +
          m * (M + 1) * (2 * L * Aκ + 18 * L + 18 * Aκ + 161) +
          (L + 9) * (M + 1) * (Aκ + 8) * W) := by
    ring
  rw [h4]
  exact le_add_right (by omega)

end CRec
