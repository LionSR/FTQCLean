/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.Steane.Wiring.ScheduleOwnership

/-!
# Circuit-order transport on two resident Steane banks

A wire remains in its assigned bank from producer to consumer. At every cut
distinct live wires occupy different banks. These static conditions imply the
operator exchange laws on the full two-block ket, including entangled inputs.
A CNOT occupies both banks and therefore cannot be crossed by a pending edge.
-/

open Matrix Finset ExRecWiring Steane713.Ancilla
open Steane713.Syndrome.CNOT (EndBlock EndPair bankMap)

namespace Steane713.Syndrome.Wiring

variable {E : Type*} [DecidableEq E] {n : ℕ} {s : Schedule E n}

/-- The edge carries live data just before vertex `i` executes. -/
def live (i : Fin n) : Link n → Bool
  | .initial j => decide (i ≤ j)
  | .terminal p => decide (p < i)
  | .shared p j _ => decide (p < i ∧ i ≤ j)

structure Resident (s : Schedule E n) where
  bank : E → Bool
  exclusive : ∀ i e f, live i (s.wire e) → live i (s.wire f) → bank e = bank f → e = f
  placement : ∀ i, match s.ports i with
    | .hadamard a c => bank c = bank a
    | .cnot a b c d _ _ => bank a = false ∧ bank b = true ∧ bank c = false ∧ bank d = true

namespace Resident

variable (l : Resident s) {Φ : Finset (Site E n)} {edges : Finset E}

private theorem live_pending {i : Fin n} {e : E} (he : e ∈ (s.boundaries Φ edges).pending i.val) :
    live i (s.wire e) := by
  obtain ⟨mem, src, tgt⟩ := mem_filter.mp he
  obtain ⟨p,j,lt,eq,_,_,hp,hj,_⟩ := s.boundary_endpoints mem
  rw [eq]
  apply decide_eq_true
  change p.val < i.val ∧ i.val ≤ j.val
  exact ⟨hp ▸ src, hj ▸ tgt⟩

private theorem live_input {i : Fin n} {e : E} (he : e ∈ (s.ports i).inputs) :
    live i (s.wire e) := by
  have h := (s.input_iff i e).mp he
  cases eq : s.wire e with
  | initial j => simp [eq, Link.target] at h; simp [h, live]
  | terminal j => simp [eq, Link.target] at h
  | shared p j lt => simp [eq, Link.target] at h; subst j; simpa [live] using lt

private theorem bank_misses {i : Fin n} {e f : E}
    (he : e ∈ (s.boundaries Φ edges).through i.val) (hf : f ∈ (s.ports i).inputs) :
    l.bank e ≠ l.bank f := by
  obtain ⟨mem, src, tgt⟩ := mem_filter.mp he
  obtain ⟨p,j,lt,eq,_,_,hp,hj,_⟩ := s.boundary_endpoints mem
  have hle : live i (s.wire e) := by
    simp only [eq, live, decide_eq_true_eq]
    change p.val < i.val ∧ i.val ≤ j.val
    exact ⟨hp ▸ src, (hj ▸ tgt : i.val < j.val).le⟩
  intro same
  obtain rfl := l.exclusive i e f hle (live_input hf) same
  have endAt := (s.input_iff i e).mp hf
  have ji : j = i := by simpa [eq, Link.target] using endAt
  exact (hj ▸ tgt : i.val < j.val).ne (congrArg Fin.val ji.symm)

private theorem bank_comm {b c : Bool} (different : b ≠ c) (L R : EndBlock) :
    Commute (bankMap b L) (bankMap c R) := by
  have eq : b = !c := by revert different; cases b <;> cases c <;> decide
  rw [eq]
  exact CNOT.separate_banks c R L

/-- Bare logical operators at good sites and arbitrary supported operators at flagged ones. -/
noncomputable def gate (Φ : Finset (Site E n)) (single : Fin n → EndBlock)
    (pair : Fin n → EndPair) (i : Fin n) : EndPair :=
  match s.ports i with
  | .hadamard a _ => bankMap (l.bank a) (if i ∈ bad s.wire Φ then single i else H.mulVecLin)
  | .cnot .. => if i ∈ bad s.wire Φ then pair i else CNOT.U.mulVecLin

/-- Physical separation of the resident banks derives every exchange needed at every cut.
Each edge row can be an actual `CNOT.logicalRow` or the ideal spectator's EC branch. -/
theorem compatible (Φ : Finset (Site E n)) (edges : Finset E) (row : E → EndBlock)
    (single : Fin n → EndBlock) (pair : Fin n → EndPair) :
    (s.boundaries Φ edges).Compatible (fun e => bankMap (l.bank e) (row e))
      (l.gate Φ single pair) where
  together k := by
    intro e he f hf nef
    obtain ⟨mem, _, bound⟩ := mem_filter.mp he
    have hk : k < n := bound.trans_lt ((s.boundaries Φ edges).bounded e mem)
    let i : Fin n := ⟨k,hk⟩
    exact bank_comm (fun same => nef (l.exclusive i e f
      (live_pending he) (live_pending hf) same)) _ _
  passes i e he := by
    cases hg : s.ports i with
    | hadamard a c =>
      have miss := l.bank_misses he (f := a) (by simp [hg, Ports.inputs])
      simpa only [gate, hg] using bank_comm miss.symm _ (row e)
    | cnot a b c d hab hcd =>
      have place := l.placement i
      rw [hg] at place
      obtain ⟨ha,hb,_,_⟩ := place
      have a' := l.bank_misses he (f := a) (by simp [hg, Ports.inputs])
      have b' := l.bank_misses he (f := b) (by simp [hg, Ports.inputs])
      cases be : l.bank e <;> simp_all

/-- The relocated program executes the ideal H or CNOT at each unflagged vertex. -/
theorem good_gate (Φ : Finset (Site E n)) (edges : Finset E) (row : E → EndBlock)
    (single : Fin n → EndBlock) (pair : Fin n → EndPair) {i : Fin n} (hi : i ∉ bad s.wire Φ) :
    let h := l.compatible Φ edges row single pair
    h.give i.val * l.gate Φ single pair i = match s.ports i with
      | .hadamard a _ => bankMap (l.bank a) H.mulVecLin
      | .cnot .. => CNOT.U.mulVecLin := by
  dsimp only
  rw [s.unflagged_gate _ hi]
  cases hg : s.ports i <;> simp [gate, hg, hi]

end Resident

end Steane713.Syndrome.Wiring
