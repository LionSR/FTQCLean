/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.CoherentNoise.Blocks
import FTQCLean.FT.NearestNeighbor.Routed.Route

/-!
# A circuit with idle locations after the last location on each qubit

Gottesman, Definition 10.6 and Section 15.8.3. The compilation of the circuits of the qubit family
has an EC gadget on every block after every location, also after the last location on a block. In
the circuit with one more idle location after the last location on each qubit, those are EC gadgets
between two locations. The idle locations change nothing: this is a step of Lemma 15.7 with blocks
of at most three locations.

## Main definitions

* `MemTower.QSpec.tfill`: the circuit with the idle locations.

## Main statements

* `SteaneKit.cohClose_tfill`: the step of Lemma 15.7.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Definition 10.6; Section 15.8.3, Lemma 15.7.
-/

open Finset Matrix

namespace HilbertMB

open HilbertStrip Kit QHam

namespace MemTower

namespace QSpec

variable {Q : Type} [Fintype Q] [DecidableEq Q] {n : ℕ} {Out : Type}

/-- **The qubits whose last location is `j`**, in the order of `j`. -/
def tcells (A : QSpec Q n Out) (j : Fin (n + 2)) : List Q :=
  (A.kind j).qs.filter fun q => ¬ Layout.HasNext A.blk j.val q

/-- The number of locations of the group of `j`. -/
def tlen (A : QSpec Q n Out) (j : Fin (n + 2)) : ℕ := (A.tcells j).length + 1

theorem tlen_le (A : QSpec Q n Out) (j : Fin (n + 2)) : A.tlen j ≤ 3 :=
  Nat.succ_le_succ ((List.length_filter_le _ _).trans (A.kind j).length_qs_le)

/-- The number of locations of the circuit with idle locations, less two. -/
def tn (A : QSpec Q n Out) : ℕ := ∑ j, A.tlen j - 2

theorem tn_add_two (A : QSpec Q n Out) : A.tn + 2 = ∑ j, A.tlen j := by
  have h : ∑ _j : Fin (n + 2), 1 ≤ ∑ j, A.tlen j :=
    Finset.sum_le_sum fun j _ => Nat.succ_le_succ (Nat.zero_le _)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h
  unfold tn
  omega

/-- The locations of the circuit with idle locations: `j`, then the idle locations after it, for
`j = 0, …, n + 1` in order. -/
def tEq (A : QSpec Q n Out) : (Σ j : Fin (n + 2), Fin (A.tlen j)) ≃ Fin (A.tn + 2) :=
  finSigmaFinEquiv.trans (finCongr A.tn_add_two.symm)

/-- The location `t` of the group of `j`: `j` itself, or an idle location. -/
def tkind (A : QSpec Q n Out) (j : Fin (n + 2)) : ℕ → QK Q
  | 0 => A.kind j
  | t + 1 => ((A.tcells j)[t]?).elim (A.kind j) QK.idle

theorem valid_tkind (A : QSpec Q n Out) (j : Fin (n + 2)) : ∀ t, (A.tkind j t).Valid
  | 0 => A.valid j
  | t + 1 => by
    change (((A.tcells j)[t]?).elim (A.kind j) QK.idle).Valid
    cases (A.tcells j)[t]? with
    | none => exact A.valid j
    | some q => exact QK.valid_phase q _

/-- **The circuit with one more idle location after the last location on each qubit.** -/
def tfill (A : QSpec Q n Out) : QSpec Q A.tn Out where
  kind y := A.tkind (A.tEq.symm y).1 (A.tEq.symm y).2.val
  valid _ := A.valid_tkind _ _
  input := A.input
  input_norm := A.input_norm
  read := A.read

variable (A : QSpec Q n Out)

theorem tfill_kind (j : Fin (n + 2)) (t : Fin (A.tlen j)) :
    A.tfill.kind (A.tEq ⟨j, t⟩) = A.tkind j t.val := by
  change A.tkind (A.tEq.symm (A.tEq ⟨j, t⟩)).1 (A.tEq.symm (A.tEq ⟨j, t⟩)).2.val = _
  rw [Equiv.symm_apply_apply]

/-- The first location of a group is the location of the circuit. -/
theorem tfill_kind_zero (j : Fin (n + 2)) :
    A.tfill.kind (A.tEq ⟨j, 0, Nat.succ_pos _⟩) = A.kind j :=
  A.tfill_kind j _

/-- The other locations of a group are idle. -/
theorem tfill_kind_succ (j : Fin (n + 2)) (t : Fin (A.tcells j).length) :
    A.tfill.kind (A.tEq ⟨j, t.succ⟩) = QK.idle (A.tcells j)[t.val] := by
  refine (A.tfill_kind j t.succ).trans ?_
  change ((A.tcells j)[t.val]?).elim (A.kind j) QK.idle = _
  rw [List.getElem?_eq_getElem t.isLt]
  rfl

/-- The other locations of a group are idle, by position. -/
theorem tfill_kind_add_one (j : Fin (n + 2)) (t : ℕ) (ht : t + 1 < A.tlen j) :
    A.tfill.kind (A.tEq ⟨j, t + 1, ht⟩) =
      QK.idle ((A.tcells j)[t]'(Nat.lt_of_succ_lt_succ ht)) :=
  A.tfill_kind_succ j ⟨t, Nat.lt_of_succ_lt_succ ht⟩

/-- The order of the locations is the lexicographic one. -/
theorem tEq_lt_iff (p p' : Σ j : Fin (n + 2), Fin (A.tlen j)) :
    A.tEq p < A.tEq p' ↔ p.1 < p'.1 ∨ p.1 = p'.1 ∧ p.2.val < p'.2.val :=
  finSigmaFinEquiv_lt_iff

/-- A qubit of an idle location is one without later location in the circuit. -/
theorem tcells_mem {j : Fin (n + 2)} {q : Q} (h : q ∈ A.tcells j) :
    q ∈ A.blk j ∧ ¬ Layout.HasNext A.blk j.val q := by
  obtain ⟨h1, h2⟩ := List.mem_filter.1 h
  exact ⟨QK.mem_qs.1 h1, of_decide_eq_true h2⟩

/-- The locations of a group act on the qubits of the location. -/
theorem blk_tfill_subset (j : Fin (n + 2)) (t : Fin (A.tlen j)) :
    A.tfill.blk (A.tEq ⟨j, t⟩) ⊆ A.blk j := by
  obtain ⟨t, ht⟩ := t
  intro q hq
  cases t with
  | zero =>
    change q ∈ (A.tfill.kind _).supp at hq
    rwa [A.tfill_kind_zero j] at hq
  | succ t =>
    change q ∈ (A.tfill.kind _).supp at hq
    rw [A.tfill_kind_add_one j t ht] at hq
    rw [mem_singleton.1 (show q ∈ {(A.tcells j)[t]'(Nat.lt_of_succ_lt_succ ht)} from hq)]
    exact (A.tcells_mem (List.getElem_mem _)).1

/-- **After every location of the circuit there is a later location on each of its qubits**, the
next location of the circuit or an idle one. -/
theorem hasNext_tfill (j : Fin (n + 2)) {q : Q} (hq : q ∈ A.blk j) :
    Layout.HasNext A.tfill.blk (A.tEq ⟨j, 0, Nat.succ_pos _⟩).val q := by
  by_cases h : Layout.HasNext A.blk j.val q
  · obtain ⟨j', hj, hq'⟩ := h
    refine ⟨A.tEq ⟨j', 0, Nat.succ_pos _⟩, (A.tEq_lt_iff _ _).2 (Or.inl hj), ?_⟩
    change q ∈ (A.tfill.kind _).supp
    rw [A.tfill_kind_zero j']
    exact hq'
  · have hm : q ∈ A.tcells j := List.mem_filter.2 ⟨QK.mem_qs.2 hq, decide_eq_true h⟩
    obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hm
    refine ⟨A.tEq ⟨j, Fin.succ ⟨t, ht⟩⟩, (A.tEq_lt_iff _ _).2 (Or.inr ⟨rfl, Nat.succ_pos t⟩), ?_⟩
    change _ ∈ (A.tfill.kind _).supp
    rw [A.tfill_kind_succ j ⟨t, ht⟩]
    exact mem_singleton_self _

/-- **No location follows an idle location on its qubit.** -/
theorem not_hasNext_tfill (j : Fin (n + 2)) (t : Fin (A.tcells j).length) {q : Q}
    (hq : q ∈ A.tfill.blk (A.tEq ⟨j, t.succ⟩)) :
    ¬ Layout.HasNext A.tfill.blk (A.tEq ⟨j, t.succ⟩).val q := by
  have hq' : q = (A.tcells j)[t.val] := by
    change q ∈ (A.tfill.kind _).supp at hq
    rw [A.tfill_kind_succ j t] at hq
    exact mem_singleton.1 hq
  rintro ⟨y, hy, hqy⟩
  obtain ⟨⟨j', t'⟩, rfl⟩ := A.tEq.surjective y
  rcases (A.tEq_lt_iff _ _).1 hy with hj | ⟨hj, ht⟩
  · refine (A.tcells_mem (List.getElem_mem t.isLt)).2 ⟨j', hj, ?_⟩
    rw [← hq']
    exact A.blk_tfill_subset j' t' hqy
  · obtain rfl : j = j' := hj
    obtain ⟨t', ht'⟩ := t'
    cases t' with
    | zero => exact absurd ht (Nat.not_lt_zero _)
    | succ t' =>
      have hl := Nat.lt_of_succ_lt_succ ht'
      change q ∈ (A.tfill.kind _).supp at hqy
      rw [A.tfill_kind_add_one j t' ht'] at hqy
      have h1 : (A.tcells j)[t.val] = (A.tcells j)[t'] := hq'.symm.trans (mem_singleton.1 hqy)
      have h2 := (List.Nodup.getElem_inj_iff ((QK.nodup_qs (A.valid j)).filter _)).1 h1
      exact absurd ht (by simp [h2])

end QSpec

end MemTower

namespace SteaneKit

open MemEC MemTower Kit.ACircuit

universe w

variable {u : Prop} {Q : Type} [Fintype Q] [DecidableEq Q] {n : ℕ} {Out : Type}

/-- The idle locations keep the alphabet. -/
theorem injOK_tfill {S : QSpec Q n Out} (h : ∀ j, InjOK u (S.kind j).op) (y : Fin (S.tn + 2)) :
    InjOK u (S.tfill.kind y).op := by
  obtain ⟨⟨j, t, ht⟩, rfl⟩ := S.tEq.surjective y
  cases t with
  | zero =>
    rw [S.tfill_kind_zero j]
    exact h j
  | succ t =>
    rw [S.tfill_kind_add_one j t ht]
    trivial

/-- **The step of Lemma 15.7 for the idle locations at the end of the qubits.** -/
theorem cohClose_tfill [Fintype Out] [DecidableEq Out] {S : QSpec Q n Out}
    (h : ∀ j, InjOK u (S.kind j).op) {p ε : ℝ} {τ : Out → ℝ} (hp : 0 ≤ p)
    (hC : CohClose.{w} (circOf S h) ((1 + p) ^ 3 - 1) τ ε) :
    CohClose.{w} (circOf S.tfill (injOK_tfill h)) p τ ε := by
  refine cohClose_of_isBlock (injOK_tfill h) h (Function.Embedding.refl Q) (l₀ := [])
    (blk := fun j => (List.finRange (S.tlen j)).map fun t => S.tEq ⟨j, t⟩)
    ((finRange_eq_flatMap S.tEq S.tEq_lt_iff).trans (List.nil_append _).symm)
    (fun _ hy => absurd hy List.not_mem_nil) (fun j => ?_)
    ⟨fun _ => 1, fun x z => ?_⟩ (fun _ _ => rfl) (by norm_num) (fun j => ?_) hp hC
  · have hk : ((List.finRange (S.tlen j)).map fun t => S.tEq ⟨j, t⟩).map
        (fun y => (S.tfill.kind y).op) =
        [] ++ ([(S.kind j).op] ++ (List.finRange (S.tcells j).length).map fun t =>
          (S.tfill.kind (S.tEq ⟨j, t.succ⟩)).op) := by
      rw [List.map_map]
      refine (congrArg (List.map _) (List.finRange_succ (n := (S.tcells j).length))).trans ?_
      refine (List.map_cons ..).trans ?_
      exact congrArg₂ List.cons (congrArg QK.op (S.tfill_kind_zero j)) List.map_map
    rw [hk]
    have hw : ∀ b ∈ (List.finRange (S.tcells j).length).map (fun t =>
        (S.tfill.kind (S.tEq ⟨j, t.succ⟩)).op),
        IsIdle (Function.Embedding.refl Q) b ∧
          ∀ v, Function.Embedding.refl Q v ∈ b.supp → v ∈ (S.kind j).op.supp := by
      intro b hb
      obtain ⟨t, -, rfl⟩ := List.mem_map.1 hb
      refine ⟨?_, fun v hv => S.blk_tfill_subset j t.succ hv⟩
      rw [S.tfill_kind_succ j t]
      exact isIdle_idle _ _
    exact (isPlaced_refl (S.kind j).op).isBlock.append (fun _ hb => absurd hb List.not_mem_nil)
      (fun b hb => (hw b hb).1) (fun _ hb => absurd hb List.not_mem_nil) fun b hb => (hw b hb).2
  · rw [one_mul]
    exact congrArg S.input (splitEmb_symm_comp (Function.Embedding.refl Q) (x, z))
  · rw [List.length_map, List.length_finRange]
    exact S.tlen_le j

end SteaneKit

end HilbertMB
