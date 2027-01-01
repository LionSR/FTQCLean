/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.Steane.PauliHistory.Layout

/-!
# Moving the raw EC instrument along a resident wire

A shared edge may stay live across an interval of operations on the other bank.
The physical EC and every intervening physical branch commute as operators.
The statement includes faulty gate columns, faulty factories and rejected records.
-/

open Matrix Finset ExRecWiring Steane713.Ancilla
open Steane713.Syndrome.Wiring Steane713.Syndrome.CNOT

namespace Steane713.Syndrome.PauliHistory

variable {E : Type*} [DecidableEq E] {n : ℕ} {s : Schedule E n}

private def OnBank (b : Bool) : Stage → Prop
  | .initial c _ | .hadamard c .. => c = b
  | .cnot .. => False

private theorem incoming_only {w : Link n} {b : Bool} {f : ECLabel} {u : Stage} :
    u ∈ incoming w b f → OnBank b u := by
  cases w with
  | initial i => rintro hu; obtain rfl := List.mem_singleton.mp hu; rfl
  | terminal | shared => simp [incoming]

private theorem crossing_input (l : Resident s) {e d : E} {p i j : Fin n} {lt : p < j}
    (he : s.wire e = .shared p j lt) (pi : p < i) (ij : i < j)
    (hd : d ∈ (s.ports i).inputs) : l.bank d = !l.bank e := by
  have liveE : live i (s.wire e) := by simpa [he, live] using And.intro pi ij.le
  have tgt := (s.input_iff i d).mp hd
  have liveD : live i (s.wire d) := by
    cases hw : s.wire d with
    | initial k => simp [hw, Link.target] at tgt; simp [tgt, live]
    | terminal k => simp [hw, Link.target] at tgt
    | shared q k hq => simp [hw, Link.target] at tgt; subst k; simpa [live] using hq
  have diff : l.bank e ≠ l.bank d := by
    intro same
    obtain rfl := l.exclusive i e d liveE liveD same
    have eq : j = i := by simpa [he, Link.target] using tgt
    exact ij.ne eq.symm
  revert diff
  cases l.bank e <;> cases l.bank d <;> decide

private theorem crossing_vertex (l : Resident s) (h : Labels E n) {e : E}
    {p i j : Fin n} {lt : p < j} (he : s.wire e = .shared p j lt) (pi : p < i) (ij : i < j)
    {u : Stage} (hu : u ∈ vertex s l h i) : OnBank (!l.bank e) u := by
  cases hg : s.ports i with
  | hadamard a c =>
    have ba := crossing_input l he pi ij (d := a) (by simp [hg, Ports.inputs])
    rw [← ba]
    simp only [vertex, hg, List.mem_append, List.mem_singleton] at hu
    rcases hu with hin | rfl
    · exact incoming_only hin
    · rfl
  | cnot a b c d hab hcd =>
    have ba := crossing_input l he pi ij (d := a) (by simp [hg, Ports.inputs])
    have bb := crossing_input l he pi ij (d := b) (by simp [hg, Ports.inputs])
    have place := l.placement i
    rw [hg] at place
    obtain ⟨ha,hb,_,_⟩ := place
    simp_all

private theorem commute_tape (b : Bool) (f : ECLabel) (r : ECRaw) (us : List Stage)
    (h : ∀ u ∈ us, OnBank (!b) u) (t : Tape us) :
    Commute (bankMap b (ec f r)) (runTape us t) := by
  induction us with
  | nil => exact Commute.one_right _
  | cons u us ih =>
    obtain ⟨k,ks⟩ := t
    have side := h u List.mem_cons_self
    have step : Commute (bankMap b (ec f r)) (u.branch k) := by
      cases u with
      | initial c v | hadamard c w v => subst c; exact ec_crossing b _ _ _
      | cnot v w g k => exact False.elim side
    exact (ih (fun v hv => h v (List.mem_cons_of_mem _ hv)) ks).mul_right step

/-- All physical operations strictly between the two uses of a shared block.
This includes the input and output EC branches of those intervening vertices. -/
def intervening (l : Resident s) (h : Labels E n) (p j : Fin n) : List Stage :=
  ((List.finRange n).filter fun i => p < i ∧ i < j).flatMap (vertex s l h)

/-- The producer-side and consumer-side placements give the same fixed-record map
even on data entangled with a reference (apply the operator in each reference slice). -/
theorem transport (l : Resident s) (h : Labels E n) {e : E} {p j : Fin n} {lt : p < j}
    (he : s.wire e = .shared p j lt) (r : ECRaw) (t : Tape (intervening l h p j)) :
    Commute (bankMap (l.bank e) (ec (h.detectors e) r)) (runTape (intervening l h p j) t) := by
  apply commute_tape
  intro u hu
  obtain ⟨i, hi, mem⟩ := List.mem_flatMap.mp hu
  have bounds := of_decide_eq_true (List.mem_filter.mp hi).2
  exact crossing_vertex l h he bounds.1 bounds.2 mem

end Steane713.Syndrome.PauliHistory
