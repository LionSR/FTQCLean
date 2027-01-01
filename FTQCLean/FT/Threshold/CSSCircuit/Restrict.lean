/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.CSSCircuit.Dag

/-!
# Restricting a run of a CSS circuit to a set of qubits, and commuting its locations

Two facts about the runs of the shared CSS circuits (`CSSTower.run`) on which the embedding of an
exRec into the run of a whole simulated circuit rests (Gottesman, Theorem 14.1; AGP §5):

* **Restriction** (`CSSTower.run_filter_inside`): if every location of a program acts inside a set
  `S` of qubits or outside it, the qubits of `S` and the records of the locations inside `S`
  evolve as in the run of the locations inside `S` alone, from any state that agrees on them.
* **Commutation** (`CSSTower.run_swap`, `CSSTower.run_cons_comm`, `CSSTower.run_append_comm`):
  two locations on disjoint qubits with distinct labels commute, a location commutes with a part
  of the program that does not touch its qubits or its label, and so do two such parts.

## Main definitions

* `CSSTower.Op.inside`: the location acts inside a set of qubits.
* `CSSTower.Apart`: two parts of a program with distinct labels on disjoint qubits.

## Main statements

* `CSSTower.run_filter_inside`, `CSSTower.run_swap`, `CSSTower.run_cons_comm`,
  `CSSTower.run_append_comm`, `CSSTower.run_swap_then`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 31 March
2026), Definition 14.2, Theorem 14.1; P. Aliferis, D. Gottesman and J. Preskill,
arXiv:quant-ph/0504218, §5.
-/

namespace CSSTower

variable {Q L : Type} [DecidableEq Q] [DecidableEq L]

/-- The location acts inside the set `S` of qubits: its support does. -/
def Op.inside (S : Q → Bool) (op : Op Q) : Bool :=
  op.supp.all S

/-- **The run restricted to a set of qubits**: if every location of `P` acts inside `S` or outside
it, the qubits of `S` and the records of the locations inside `S` evolve as in the run of the
locations inside `S` alone, from states that agree on them. -/
theorem run_filter_inside (S : Q → Bool) (β : L → Bool) (G : L → PF) (ω : L → Bool) :
    ∀ (P : List (L × Op Q)), (P.map Prod.fst).Nodup →
      (∀ x ∈ P, x.2.inside S = false → ∀ q ∈ x.2.supp, S q = false) →
      ∀ {s s' : PSt Q L}, (∀ q, S q = true → s.v q = s'.v q) →
        (∀ x ∈ P, x.2.inside S = true → s.r x.1 = s'.r x.1) →
        (∀ q, S q = true →
          (run β P G ω s).v q = (run β (P.filter (·.2.inside S)) G ω s').v q) ∧
        ∀ x ∈ P, x.2.inside S = true →
          (run β P G ω s).r x.1 = (run β (P.filter (·.2.inside S)) G ω s').r x.1 := by
  intro P
  induction P with
  | nil => exact fun _ _ _ _ hv hr => ⟨hv, fun x hx => absurd hx List.not_mem_nil⟩
  | cons x P ih =>
    intro hnd hout s s' hv hr
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hout' : ∀ y ∈ P, y.2.inside S = false → ∀ q ∈ y.2.supp, S q = false :=
      fun y hy => hout y (List.mem_cons_of_mem _ hy)
    have hne : ∀ y ∈ P, y.1 ≠ x.1 := fun y hy he => hnd.1 (he ▸ List.mem_map_of_mem hy)
    cases hx : x.2.inside S with
    | true =>
      have hsupp : ∀ q ∈ x.2.supp, S q = true := by
        simpa [Op.inside, List.all_eq_true] using hx
      simp only [List.filter_cons, hx, ↓reduceIte, run_cons]
      have hc := step_congr (b := β x.1) (l := x.1) (op := x.2)
        (fun q hq => hv q (hsupp q hq)) (hr x List.mem_cons_self hx) (G x.1) (ω x.1)
      have hnot : x.1 ∉ (P.filter (·.2.inside S)).map Prod.fst := fun h => by
        obtain ⟨y, hy, he⟩ := List.mem_map.mp h
        exact hne y (List.mem_of_mem_filter hy) he
      refine ih hnd.2 hout' (fun q hq => ?_) (fun y hy hyS => ?_) |>.imp id fun h y hy hyS => ?_
      · by_cases hqs : q ∈ x.2.supp
        · exact hc.1 q hqs
        · rw [step_v_of_notMem hqs, step_v_of_notMem hqs]
          exact hv q hq
      · rw [step_r_of_ne (hne y hy), step_r_of_ne (hne y hy)]
        exact hr y (List.mem_cons_of_mem _ hy) hyS
      · rcases List.mem_cons.mp hy with rfl | hy
        · rw [run_r_of_notMem hnd.1, run_r_of_notMem hnot]
          exact hc.2
        · exact h y hy hyS
    | false =>
      have hsupp := hout x List.mem_cons_self hx
      simp only [List.filter_cons, hx, Bool.false_eq_true, ↓reduceIte, run_cons]
      refine ih hnd.2 hout' (fun q hq => ?_) (fun y hy hyS => ?_) |>.imp id fun h y hy hyS => ?_
      · have hqs : q ∉ x.2.supp := fun hm => by simp [hsupp q hm] at hq
        rw [step_v_of_notMem hqs]
        exact hv q hq
      · rw [step_r_of_ne (hne y hy)]
        exact hr y (List.mem_cons_of_mem _ hy) hyS
      · rcases List.mem_cons.mp hy with rfl | hy
        · simp [hx] at hyS
        · exact h y hy hyS

/-- **Two locations on disjoint qubits with distinct labels commute.** -/
theorem step_comm {b b' : Bool} {l l' : L} {op op' : Op Q} (hl : l ≠ l')
    (hd : ∀ q ∈ op.supp, q ∉ op'.supp) (f f' : PF) (w w' : Bool) (s : PSt Q L) :
    step b' l' op' f' w' (step b l op f w s) = step b l op f w (step b' l' op' f' w' s) := by
  have hd' : ∀ q ∈ op'.supp, q ∉ op.supp := fun q hq hq' => hd q hq' hq
  cases op <;> cases op' <;> cases b <;> cases b' <;>
    simp_all [step, Op.supp, PSt.mk.injEq, Function.update_comm]
  grind

/-- **Two adjacent locations on disjoint qubits with distinct labels commute in a run.** -/
theorem run_swap (β : L → Bool) (G : L → PF) (ω : L → Bool) {x y : L × Op Q} (hl : x.1 ≠ y.1)
    (hd : ∀ q ∈ x.2.supp, q ∉ y.2.supp) (P : List (L × Op Q)) (s : PSt Q L) :
    run β (x :: y :: P) G ω s = run β (y :: x :: P) G ω s := by
  simp only [run_cons]
  rw [step_comm hl hd]

/-- **A location commutes with a part of the program** that touches neither its qubits nor its
label. -/
theorem run_cons_comm (β : L → Bool) (G : L → PF) (ω : L → Bool) {x : L × Op Q}
    {B : List (L × Op Q)} (hB : ∀ y ∈ B, x.1 ≠ y.1 ∧ ∀ q ∈ x.2.supp, q ∉ y.2.supp)
    (P : List (L × Op Q)) (s : PSt Q L) :
    run β (x :: (B ++ P)) G ω s = run β (B ++ x :: P) G ω s := by
  induction B generalizing s with
  | nil => rfl
  | cons y B ih =>
    obtain ⟨h1, h2⟩ := hB y List.mem_cons_self
    rw [List.cons_append, run_swap β G ω h1 h2, List.cons_append, run_cons, run_cons]
    exact ih (fun z hz => hB z (List.mem_cons_of_mem _ hz)) _

/-- Two parts of a program are **apart**: distinct labels and disjoint qubits. -/
def Apart (A B : List (L × Op Q)) : Prop :=
  ∀ x ∈ A, ∀ y ∈ B, x.1 ≠ y.1 ∧ ∀ q ∈ x.2.supp, q ∉ y.2.supp

/-- **Two adjacent parts of a program that are apart commute in a run.** -/
theorem run_append_comm (β : L → Bool) (G : L → PF) (ω : L → Bool) {A B : List (L × Op Q)}
    (h : Apart A B) (P : List (L × Op Q)) (s : PSt Q L) :
    run β (A ++ (B ++ P)) G ω s = run β (B ++ (A ++ P)) G ω s := by
  induction A generalizing s with
  | nil => rfl
  | cons x A ih =>
    calc run β ((x :: A) ++ (B ++ P)) G ω s
        = run β (A ++ (B ++ P)) G ω (step (β x.1) x.1 x.2 (G x.1) (ω x.1) s) := rfl
      _ = run β (B ++ (A ++ P)) G ω (step (β x.1) x.1 x.2 (G x.1) (ω x.1) s) :=
          ih (fun y hy z hz => h y (List.mem_cons_of_mem _ hy) z hz) _
      _ = run β (x :: (B ++ (A ++ P))) G ω s := rfl
      _ = run β (B ++ ((x :: A) ++ P)) G ω s :=
          run_cons_comm β G ω (fun y hy => h x List.mem_cons_self y hy) _ s

/-- Exchanging two adjacent parts that are apart, followed by parts with the same runs. -/
theorem run_swap_then (β : L → Bool) (G : L → PF) (ω : L → Bool) {A B R R' : List (L × Op Q)}
    (h : Apart A B) (hR : ∀ t, run β R G ω t = run β R' G ω t) (s : PSt Q L) :
    run β (B ++ (A ++ R)) G ω s = run β (A ++ (B ++ R')) G ω s := by
  rw [← run_append_comm β G ω h, ← List.append_assoc, ← List.append_assoc, run_append, hR,
    ← run_append]

/-- A common first part, followed by parts with the same runs. -/
theorem run_append_congr (β : L → Bool) (G : L → PF) (ω : L → Bool) (M : List (L × Op Q))
    {R R' : List (L × Op Q)} (hR : ∀ t, run β R G ω t = run β R' G ω t) (s : PSt Q L) :
    run β (M ++ R) G ω s = run β (M ++ R') G ω s := by
  rw [run_append, run_append, hR]

end CSSTower
