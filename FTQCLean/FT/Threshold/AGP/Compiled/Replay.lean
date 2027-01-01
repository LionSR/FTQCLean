/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.ExRec.Join
import FTQCLean.FT.Tower.CSS.Circuits.PauliLocality

/-!
# Replaying parts of a program that ran at different times

In the simulation `FT(C)` the leading EC gadgets of an exRec run at different times, each in the
part replacing the producer of its link, on the state of that time. They act on pairwise disjoint
sets of qubits. This file shows that they can be replayed one after the other from a single state
(`CSSTower.exists_replay`): there is a state from which the run of all the parts in turn ends, on
the qubits and records of each part, where that part ended at its own time, and leaves every other
qubit and record of a given state as it was.

## Main statements

* `CSSTower.exists_replay`: parts on disjoint qubits run at different times can be replayed in
  turn from one state.

Source: P. Aliferis, D. Gottesman and J. Preskill, arXiv:quant-ph/0504218, §5, §8.1;
D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 31 March 2026),
Definition 10.6, Theorem 14.1.
-/

namespace CSSTower

variable {Q L ι : Type} [DecidableEq Q] [DecidableEq L]

/-- **Parts run at different times, replayed in turn**: if the parts `A i` (`i ∈ is`, without
repetition, with distinct labels) act inside pairwise disjoint sets `S i` of qubits, and `st i` is
the state at the time of the part `i`, then there is a state, equal to `st i` on the qubits and
records of each part `i` and to `s` elsewhere, from which the run of all the parts in turn ends, on
the qubits and records of each part, as the run of that part from its own state, and ends on the
other qubits and records as the state `s`. -/
theorem exists_replay (S : ι → Q → Bool) (A : ι → List (L × Op Q)) {is : List ι}
    (his : is.Nodup) (hnd : ((is.flatMap A).map Prod.fst).Nodup)
    (hin : ∀ i ∈ is, ∀ x ∈ A i, ∀ q ∈ x.2.supp, S i q = true)
    (hdis : ∀ i ∈ is, ∀ i' ∈ is, i ≠ i' → ∀ q, S i q = true → S i' q = false)
    (β : L → Bool) (G : L → PF) (ω : L → Bool) (st : ι → PSt Q L) (s : PSt Q L) :
    ∃ s' : PSt Q L,
      (∀ i ∈ is, ∀ q, S i q = true → s'.v q = (st i).v q) ∧
      (∀ q, (∀ i ∈ is, S i q = false) → s'.v q = s.v q) ∧
      (∀ i ∈ is, ∀ x ∈ A i, s'.r x.1 = (st i).r x.1) ∧
      (∀ l, (∀ i ∈ is, l ∉ (A i).map Prod.fst) → s'.r l = s.r l) ∧
      (∀ q, (∀ i ∈ is, S i q = false) → (run β (is.flatMap A) G ω s').v q = s.v q) ∧
      (∀ l, (∀ i ∈ is, l ∉ (A i).map Prod.fst) → (run β (is.flatMap A) G ω s').r l = s.r l) ∧
      ∀ i ∈ is, (∀ q, S i q = true →
          (run β (is.flatMap A) G ω s').v q = (run β (A i) G ω (st i)).v q) ∧
        ∀ x ∈ A i, (run β (is.flatMap A) G ω s').r x.1 = (run β (A i) G ω (st i)).r x.1 := by
  classical
  have hlab : ∀ i ∈ is, ∀ i' ∈ is, i ≠ i' → ∀ l, l ∈ (A i).map Prod.fst →
      l ∉ (A i').map Prod.fst := by
    have h2 : is.Pairwise fun a b => ((A a).map Prod.fst).Disjoint ((A b).map Prod.fst) := by
      rw [List.map_flatMap] at hnd
      exact (List.nodup_flatMap.mp hnd).2
    have : Std.Symm fun a b => ((A a).map Prod.fst).Disjoint ((A b).map Prod.fst) :=
      ⟨fun _ _ h => h.symm⟩
    intro i hi i' hi' hne l hl hl'
    exact h2.forall hi hi' hne hl hl'
  let s' : PSt Q L :=
    ⟨fun q => if h : ∃ i ∈ is, S i q = true then (st h.choose).v q else s.v q,
      fun l => if h : ∃ i ∈ is, l ∈ (A i).map Prod.fst then (st h.choose).r l else s.r l⟩
  have hv : ∀ i ∈ is, ∀ q, S i q = true → s'.v q = (st i).v q := fun i hi q hq => by
    have h : ∃ i ∈ is, S i q = true := ⟨i, hi, hq⟩
    have hc : h.choose = i := by
      by_contra hne
      have := hdis _ h.choose_spec.1 i hi hne q h.choose_spec.2
      rw [hq] at this
      simp at this
    simp only [s', h, ↓reduceDIte, hc]
  have hr : ∀ i ∈ is, ∀ x ∈ A i, s'.r x.1 = (st i).r x.1 := fun i hi x hx => by
    have hl : x.1 ∈ (A i).map Prod.fst := List.mem_map_of_mem hx
    have h : ∃ i ∈ is, x.1 ∈ (A i).map Prod.fst := ⟨i, hi, hl⟩
    have hc : h.choose = i := by
      by_contra hne
      exact hlab _ h.choose_spec.1 i hi hne _ h.choose_spec.2 hl
    simp only [s', h, ↓reduceDIte, hc]
  have hv' : ∀ q, (∀ i ∈ is, S i q = false) → s'.v q = s.v q := fun q hq => by
    have h : ¬ ∃ i ∈ is, S i q = true := fun ⟨i, hi, h⟩ => by
      rw [hq i hi] at h
      exact Bool.false_ne_true h
    simp only [s', h, ↓reduceDIte]
  have hr' : ∀ l, (∀ i ∈ is, l ∉ (A i).map Prod.fst) → s'.r l = s.r l := fun l hl => by
    have h : ¬ ∃ i ∈ is, l ∈ (A i).map Prod.fst := fun ⟨i, hi, h⟩ => hl i hi h
    simp only [s', h, ↓reduceDIte]
  refine ⟨s', hv, hv', hr, hr', fun q hq => ?_, fun l hl => ?_, fun i hi =>
    run_flatMap_apart S A his hnd hin hdis β G ω hi (hv i hi) (hr i hi)⟩
  · rw [run_v_of_notMem fun x hx hqx => by
      obtain ⟨i, hi, hx⟩ := List.mem_flatMap.mp hx
      have h1 := hin i hi x hx q hqx
      rw [hq i hi] at h1
      exact Bool.false_ne_true h1]
    exact hv' q hq
  · rw [run_r_of_notMem fun hl' => by
      rw [List.map_flatMap] at hl'
      obtain ⟨i, hi, hl'⟩ := List.mem_flatMap.mp hl'
      exact hl i hi hl']
    exact hr' l hl

end CSSTower
