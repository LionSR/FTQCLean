/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.SteaneWaitLayout

/-!
# Tracking the resident data between gates

A shared input to a good gate can carry residual support only on its own EC wait
columns. A shared output delegated to a flagged consumer carries the entire
signed frame there. Terminal data must be physically readable after Hamming
correction, even when the final producer is bad.
-/

open Finset ExRecWiring Steane713.Ancilla Steane713.Syndrome.Wiring
open Steane713.Syndrome.PauliHistory

namespace Steane713.Syndrome.WaitHistory

variable {E : Type*} [DecidableEq E] {n : ℕ}
variable (s : Schedule E n) (l : Resident s) (h : History E n) (Φ : Finset (Wiring.Site E n))

def atCut (e : E) (k : ℕ) : Prop :=
  (∀ p ∈ (s.wire e).source, p.val < k) ∧ (∀ j ∈ (s.wire e).target, k ≤ j.val)

theorem live_cut (i : Fin n) (e : E) : atCut s e i.val ↔ live i (s.wire e) := by
  cases w : s.wire e <;> simp [atCut, w, live, Link.source, Link.target]

theorem input_cut {i : Fin n} {e : E} (endAt : (s.wire e).target = some i) : atCut s e i.val := by
  cases w : s.wire e with
  | initial j => simp [w, Link.target] at endAt; simp [atCut, w, Link.source, Link.target, endAt]
  | terminal j => simp [w, Link.target] at endAt
  | shared p j later =>
    simp [w, Link.target] at endAt
    subst j
    simpa [atCut, w, Link.source, Link.target] using later

theorem output_cut {i : Fin n} {e : E} (startAt : (s.wire e).source = some i) :
    atCut s e (i.val + 1) := by
  cases w : s.wire e with
  | initial j => simp [w, Link.source] at startAt
  | terminal j =>
    simp [w, Link.source] at startAt
    simp [atCut, w, Link.source, Link.target, startAt]
  | shared p j later =>
    simp [w, Link.source] at startAt
    subst p
    simpa [atCut, w, Link.source, Link.target] using later

structure SafeOn (edge : E → Finset Wire) (k : ℕ) (P : Frames) : Prop where
  pristine : ∀ e, atCut s e k → (s.wire e).source = none → P (l.bank e) = 1
  fed : ∀ e, atCut s e k → (s.wire e).source ≠ none → ∀ j ∈ (s.wire e).target,
    j ∉ bad s.wire Φ → (P (l.bank e)).support ⊆ edge e
  read : ∀ b, Readable (P b) ∨ ∃ e, atCut s e k ∧ l.bank e = b ∧ future s Φ e

theorem safe_zero_on (edge : E → Finset Wire) : SafeOn s l Φ edge 0 1 where
  pristine _ _ _ := rfl
  fed e cut src := by
    cases w : (s.wire e).source with
    | none => exact False.elim (src w)
    | some p => exact False.elim (Nat.not_lt_zero _ (cut.1 p (by simp [w])))
  read _ := Or.inl readable_one

theorem safe_final_on {edge : E → Finset Wire} {P : Frames}
    (ok : SafeOn s l Φ edge n P) (b : Bool) : Readable (P b) := by
  rcases ok.read b with done | ⟨e,cut,_,j,t,_⟩
  · exact done
  · exact False.elim (Nat.not_le_of_gt j.isLt (cut.2 j t))

abbrev Safe := SafeOn s l Φ (fun e => (h.ec e).columns)

theorem safe_zero : Safe s l h Φ 0 1 := safe_zero_on ..

theorem safe_final {P : Frames} (ok : Safe s l h Φ n P) (b : Bool) : Readable (P b) :=
  safe_final_on s l Φ ok b

private theorem active_edge {i : Fin n} {b : Bool} (output : Bool)
    (act : (whichGate s l i).active b) : ∃ e, edgeAt s l output i b = some e := by
  have some := (edge_active s l output i b).trans act
  cases w : edgeAt s l output i b <;> simp_all

private theorem spectator {i : Fin n} {b : Bool} (idle : edgeAt s l true i b = none)
    (P : Frames) : (assembly s l h i).rest (ownsOutput s l Φ i) P b = P b := by
  cases hg : s.ports i with
  | cnot a t c d ac cd => simp [edgeAt, hg] at idle
  | hadamard a c =>
    have off : l.bank a ≠ b := by simpa [edgeAt, hg] using idle
    simp [assembly, whichGate, Gate.errors, Gate.active, Gate.propagate, edgeAt, hg, off,
      Ne.symm off,
      Vertex.rest, Vertex.out, Vertex.take, Vertex.gated, boundary, Banks.out, Slot.out]

private theorem previous {i : Fin n} {e : E} (cut : atCut s e (i.val + 1))
    (old : (s.wire e).source ≠ some i) : atCut s e i.val := by
  refine ⟨fun p hp => ?_, fun j hj => (Nat.le_succ _).trans (cut.2 j hj)⟩
  have bound := cut.1 p hp
  have ne : p ≠ i := fun eq => old (eq ▸ Option.mem_def.mp hp)
  have diff : p.val ≠ i.val := fun eq => ne (Fin.ext eq)
  omega

private theorem misses {i : Fin n} {e : E} (cut : atCut s e (i.val + 1))
    (old : (s.wire e).source ≠ some i) : edgeAt s l true i (l.bank e) = none := by
  by_contra hit
  have act : (whichGate s l i).active (l.bank e) := by
    rw [← edge_active s l true]
    cases w : edgeAt s l true i (l.bank e) <;> simp_all
  obtain ⟨a,ha⟩ := active_edge s l false act
  obtain ⟨bank,endpoint⟩ := edge_bank s l ha
  have eq := l.exclusive i a e ((live_cut s i a).mp (input_cut s endpoint))
    ((live_cut s i e).mp (previous s cut old)) bank
  subst a
  have bound := cut.2 i (Option.mem_def.mpr endpoint)
  omega

variable [Fintype E]

omit [Fintype E] in
private theorem good_entered {i : Fin n} {P : Frames} (c : ColumnCover s Φ h)
    (ok : SafeOn s l Φ c.edge i.val P) (good : i ∉ bad s.wire Φ) {b : Bool}
    (act : (whichGate s l i).active b) :
    (((assembly s l h i).start.out P) b).support ⊆ c.localCols i := by
  obtain ⟨e,he⟩ := active_edge s l false act
  obtain ⟨bank,endpoint⟩ := edge_bank s l he
  have cut := input_cut s endpoint
  have inc := c.retained i good e ((s.wire e).retained_iff _ i |>.mpr (Or.inl endpoint))
  have small := c.small _ good
  by_cases initial : (s.wire e).source = none
  · have empty : P b = 1 := bank ▸ ok.pristine e cut initial
    have unit : (1 : Pauli Wire).support = ∅ := by decide
    have bound : ((P b).support ∪ c.edge e).card ≤ 1 := by
      rw [empty, unit, empty_union]
      exact (card_le_card inc).trans small
    simpa only [Banks.out, assembly, he, Option.bind_some, initial, Option.isNone_none, ite_true,
      Slot.out] using (c.exit e (P b) bound).trans inc
  · have smallIn := (ok.fed e cut initial i (Option.mem_def.mpr endpoint) good).trans inc
    cases src : (s.wire e).source with
    | none => exact False.elim (initial src)
    | some k => simpa [assembly, Banks.out, he, src, Slot.out, bank] using smallIn

omit [Fintype E] in
private theorem good_gated {i : Fin n} {P : Frames} (c : ColumnCover s Φ h)
    (ok : SafeOn s l Φ c.edge i.val P) (good : i ∉ bad s.wire Φ) {b : Bool}
    (act : (whichGate s l i).active b) :
    ((assembly s l h i).gated P b).support ⊆ c.localCols i := by
  let v := assembly s l h i
  have prop := v.gate.prop_support (v.start.out P) b (fun _ hc =>
    good_entered s l h Φ c ok good hc) act
  have gate := c.gate i good b
  change ((v.gate.errors v.labels b) * _).support ⊆ _
  have mul (A B : Pauli Wire) : (A * B).support ⊆ A.support ∪ B.support := by
    rw [GenPauli.support_def, GenPauli.toSymp_mul]
    exact Symp.support_add_subset _ _
  apply (mul _ _).trans (union_subset _ prop)
  change (if v.gate.active b then pauli (h.gates i b) else 1).support ⊆ _
  simpa only [show v.gate.active b = true from act, ite_true] using gate

omit [Fintype E] in
private theorem good_exit [Finite E] {i : Fin n} {P : Frames} (c : ColumnCover s Φ h)
    (ok : SafeOn s l Φ c.edge i.val P) (good : i ∉ bad s.wire Φ) {e : E} {b : Bool}
    (he : edgeAt s l true i b = some e) (ret : ¬ future s Φ e) :
    (((assembly s l h i).rest (ownsOutput s l Φ i) P) b).support ⊆ c.edge e ∧
      (c.edge e).card ≤ 1 := by
  let _ := Fintype.ofFinite E
  have act : (whichGate s l i).active b := by rw [← edge_active s l true, he]; rfl
  have src := (edge_bank s l he).2
  have keep := (s.wire e).retained_iff _ i |>.mpr (Or.inr ⟨src, fun j hj hb => ret ⟨j,hj,hb⟩⟩)
  have inc := c.retained i good e keep
  have cnt := c.small _ good
  have one := (card_le_card (union_subset (good_gated s l h Φ c ok good act) inc)).trans cnt
  refine ⟨?_,(card_le_card inc).trans cnt⟩
  simpa only [Vertex.rest, Vertex.take, good_owns s l Φ good, Bool.and_false, boundary,
    Bool.false_eq_true, ite_false, Vertex.out, Banks.out, assembly, he, Option.map_some,
    Slot.out] using c.exit e ((assembly s l h i).gated P b) one

omit [Fintype E] in
private theorem bad_exit {i : Fin n} {b : Bool} {e : E} (P : Frames) (flag : i ∈ bad s.wire Φ)
    (he : edgeAt s l true i b = some e) (ret : ¬ future s Φ e) :
    (assembly s l h i).rest (ownsOutput s l Φ i) P b =
      canon ((h.ec e).out ((assembly s l h i).gated P b)) := by
  have act := (edge_active s l true i b).symm
  rw [he] at act
  have take := (owns_at s l Φ he).mpr ⟨flag,ret⟩
  have taking : (assembly s l h i).take (ownsOutput s l Φ i) b = true := by
    change ((whichGate s l i).active b && _) = true
    rw [act, take]; rfl
  rw [Vertex.rest, taking]
  change canon ((assembly s l h i).trail.out _ b) = _
  simp only [Banks.out, assembly, he, Option.map_some, Slot.out]

omit [Fintype E] in
theorem safe_step_cover [Finite E] {i : Fin n} {P : Frames} (c : ColumnCover s Φ h)
    (ok : SafeOn s l Φ c.edge i.val P) :
    SafeOn s l Φ c.edge (i.val + 1) ((assembly s l h i).rest (ownsOutput s l Φ i) P) where
  pristine e cut init := by
    have old : (s.wire e).source ≠ some i := by simp [init]
    rw [spectator s l h Φ (misses s l cut old)]
    exact ok.pristine e (previous s cut old) init
  fed e cut made j term good := by
    let _ := Fintype.ofFinite E
    by_cases src : (s.wire e).source = some i
    · have he := edge_of_endpoint s l true src
      have ret : ¬ future s Φ e := by
        obtain ht := Option.mem_def.mp term
        simpa [future,ht] using good
      by_cases badHere : i ∈ bad s.wire Φ
      · rw [bad_exit s l h Φ P badHere he ret]
        have inc := c.retained j good e ((s.wire e).retained_iff _ j |>.mpr
          (Or.inl (Option.mem_def.mp term)))
        exact c.canon e _ ((card_le_card inc).trans (c.small _ good))
      · exact (good_exit s l h Φ c ok badHere he ret).1
    · rw [spectator s l h Φ (misses s l cut src)]
      exact ok.fed e (previous s cut src) made j term good
  read b := by
    cases he : edgeAt s l true i b with
    | some e =>
      obtain ⟨bank,src⟩ := edge_bank s l he
      by_cases delegated : future s Φ e
      · exact Or.inr ⟨e,output_cut s src,bank,delegated⟩
      · left
        by_cases flag : i ∈ bad s.wire Φ
        · rw [bad_exit s l h Φ P flag he delegated]
          exact readable_repr _
        · obtain ⟨inc,small⟩ := good_exit s l h Φ c ok flag he delegated
          exact readable_small _ ((card_le_card inc).trans small)
    | none =>
      rw [spectator s l h Φ he]
      rcases ok.read b with yes | ⟨e,cut,bank,del⟩
      · exact Or.inl yes
      · right
        refine ⟨e,⟨fun p hp => (cut.1 p hp).trans (Nat.lt_succ_self _),?_⟩,bank,del⟩
        intro j hj
        have le := cut.2 j hj
        by_contra fail
        have eq : j = i := Fin.ext (by omega)
        subst j
        have seen := edge_of_endpoint s l false (Option.mem_def.mp hj)
        rw [bank] at seen
        have act : (whichGate s l i).active b := by rw [← edge_active s l false, seen]; rfl
        obtain ⟨a,mem⟩ := active_edge s l true act
        simp [he] at mem

omit [Fintype E] in
theorem safe_step_data [Finite E] {i : Fin n} {P : Frames} (ok : Safe s l h Φ i.val P)
    (conf : h.DataConfined Φ) :
    Safe s l h Φ (i.val + 1) ((assembly s l h i).rest (ownsOutput s l Φ i) P) := by
  let _ := Fintype.ofFinite E
  exact safe_step_cover s l h Φ (conf.cover s Φ) ok

omit [Fintype E] in
theorem safe_step [Finite E] {i : Fin n} {P : Frames} (ok : Safe s l h Φ i.val P)
    (conf : h.Confined Φ) :
    Safe s l h Φ (i.val + 1) ((assembly s l h i).rest (ownsOutput s l Φ i) P) :=
  safe_step_data s l h Φ ok conf.data

end Steane713.Syndrome.WaitHistory
