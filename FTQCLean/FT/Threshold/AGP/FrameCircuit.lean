/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.List.GetD

/-!
# Pauli-frame circuits over `𝔽₂`, their linearity, and the backward sweep of fault effects

In a circuit of `CNOT`s, preparations and measurements in the `Z` and `X` bases, a Pauli fault
propagates to a Pauli operator, and the `X` parts and the `Z` parts propagate independently.
In one of the two pictures the state is a bit vector (the error component of every qubit), and
every gate is an `𝔽₂`-linear map of the form *if bit `i` is set, flip bit `t`*: a `CNOT` from `c`
to `t` (`X` picture), a preparation that discards the error of a qubit (`i = t`), or the copy of
an error into a classical record. A fault flips the bits of the qubits of its location chosen by
the adversary. This is the model in which Aliferis, Gottesman and Preskill count malignant pairs
(arXiv:quant-ph/0504218, §8.2: "input Pauli errors and Pauli errors caused by faults can be
propagated through the circuit without ever leaving the Pauli group").

Bit vectors are natural numbers (`Nat.xor`, `Nat.testBit`), so that the kernel evaluates them
with its native arithmetic.

## Main definitions

* `FrameCircuit.Step`: a linear step `lin i t` or the fault point `fault l qs` of location `l`.
* `FrameCircuit.run φ ss s`: the state after the steps `ss` from `s`, the adversary having
  chosen the component `φ l` at every location `l` (bit `j` of `φ l` flips the qubit `qs[j]`).
* `FrameCircuit.sweep`: one backward pass computing the effect of every fault component on the
  final state; `FrameCircuit.sweepWith` starts it from other images of the unit vectors.

## Main statements

* `FrameCircuit.run_xor`: `run` is linear in the faults and the initial state together.
* `FrameCircuit.run_eq_tabEval`: the final state of a fault configuration is the sum of the
  effects of its components given by the backward sweep (the superposition principle).
* `FrameCircuit.run_zero_eq_combine`: the effect of an initial error on the qubits `0, …, m - 1`
  is the sum of the effects of its bits.
* `FrameCircuit.sweepWith_map`: the sweep commutes with linear maps, so that it can be run on
  the images of the effects under a linear map.
* `FrameCircuit.tabEval_pair`: the final state of faults at two locations.
* `FrameCircuit.sweepWith_append`, `FrameCircuit.sweepWith_drop_chain`: the sweep in segments
  `(L.drop a).take m`, put back together from the end of the list, so that a long sweep is
  checked in the kernel one segment at a time.

Source: P. Aliferis, D. Gottesman and J. Preskill, *Quantum accuracy threshold for concatenated
distance-3 codes*, arXiv:quant-ph/0504218, §§6.2 and 8.2; D. Gottesman, *Surviving as a Quantum
Computer in a Classical World* (draft of 31 March 2026), §14.3.3 (Pauli errors suffice to decide
malignancy).
-/

namespace FrameCircuit

/-- Normalizes an identity between `XOR`s of natural numbers: sorts the summands and cancels
equal pairs. -/
macro "xor_ac" : tactic => `(tactic| simp only [Nat.xor_assoc, Nat.xor_comm, Nat.xor_left_comm,
  Nat.xor_self, Nat.xor_zero, Nat.zero_xor, Nat.xor_xor_cancel_left])

/-! ### Bit-vector helpers -/

/-- `if b then m else 0` is additive in the Boolean `b`. -/
theorem ite_xor_xor (a b : Bool) (m : ℕ) :
    (if (a ^^ b) = true then m else 0) =
      (if a = true then m else 0) ^^^ (if b = true then m else 0) := by
  cases a <;> cases b <;> simp

/-- The sum over the bits `j` of `f` of the vectors `v[j]`. -/
def combine : List ℕ → ℕ → ℕ
  | [], _ => 0
  | v :: vs, f => (if f.testBit 0 then v else 0) ^^^ combine vs (f >>> 1)

@[simp]
theorem combine_nil (f : ℕ) : combine [] f = 0 := rfl

theorem combine_cons (v : ℕ) (vs : List ℕ) (f : ℕ) :
    combine (v :: vs) f = (if f.testBit 0 then v else 0) ^^^ combine vs (f >>> 1) := rfl

@[simp]
theorem combine_zero (vs : List ℕ) : combine vs 0 = 0 := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp [combine_cons, ih]

theorem combine_xor (vs : List ℕ) (f g : ℕ) :
    combine vs (f ^^^ g) = combine vs f ^^^ combine vs g := by
  induction vs generalizing f g with
  | nil => simp
  | cons v vs ih =>
    rw [combine_cons, combine_cons, combine_cons, Nat.shiftRight_xor_distrib, ih,
      Nat.testBit_xor, ite_xor_xor]
    ac_rfl

/-- `combine` depends only on the bits of `f` below the length of the list. -/
theorem combine_mod (vs : List ℕ) (f : ℕ) : combine vs (f % 2 ^ vs.length) = combine vs f := by
  induction vs generalizing f with
  | nil => simp
  | cons v vs ih =>
    rw [combine_cons, combine_cons, ← ih (f >>> 1)]
    congr 2
    · simp
    · apply Nat.eq_of_testBit_eq
      intro i
      simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, List.length_cons]
      by_cases h : i < vs.length
      · simp [h, show 1 + i < vs.length + 1 by omega]
      · simp [h, show ¬ 1 + i < vs.length + 1 by omega]

theorem combine_map {g : ℕ → ℕ} (hg : ∀ a b, g (a ^^^ b) = g a ^^^ g b) (vs : List ℕ) (f : ℕ) :
    g (combine vs f) = combine (vs.map g) f := by
  have h0 : g 0 = 0 := by simpa using hg 0 0
  induction vs generalizing f with
  | nil => simpa using h0
  | cons v vs ih =>
    rw [combine_cons, hg, ih, List.map_cons, combine_cons]
    split_ifs <;> simp [h0]

/-! ### Frame circuits -/

/-- A step of a frame circuit in one picture. -/
inductive Step where
  /-- If bit `i` is set, flip bit `t` (a `CNOT` from `i` to `t`, a reset when `i = t`, or the copy
  of bit `i` into a record bit `t`). -/
  | lin (i t : ℕ)
  /-- The fault point of location `l`: bit `j` of the adversary's component flips bit `qs[j]`. -/
  | fault (l : ℕ) (qs : List ℕ)

/-- One step, the adversary having chosen the component `φ l` at location `l`. -/
def Step.apply (φ : ℕ → ℕ) : Step → ℕ → ℕ
  | lin i t, s => s ^^^ (if s.testBit i then 2 ^ t else 0)
  | fault l qs, s => s ^^^ combine (qs.map (2 ^ ·)) (φ l)

/-- The final state of the steps `ss` from the state `s` with the fault components `φ`. -/
def run (φ : ℕ → ℕ) : List Step → ℕ → ℕ
  | [], s => s
  | st :: ss, s => run φ ss (st.apply φ s)

@[simp]
theorem run_nil (φ : ℕ → ℕ) (s : ℕ) : run φ [] s = s := rfl

@[simp]
theorem run_cons (φ : ℕ → ℕ) (st : Step) (ss : List Step) (s : ℕ) :
    run φ (st :: ss) s = run φ ss (st.apply φ s) := rfl

theorem Step.apply_xor (φ ψ : ℕ → ℕ) (st : Step) (s t : ℕ) :
    st.apply (fun l => φ l ^^^ ψ l) (s ^^^ t) = st.apply φ s ^^^ st.apply ψ t := by
  cases st with
  | lin i u =>
    simp only [Step.apply, Nat.testBit_xor]
    rw [ite_xor_xor]
    ac_rfl
  | fault l qs =>
    simp only [Step.apply, combine_xor]
    ac_rfl

/-- **Linearity**: the final state is additive in the fault components and the initial state. -/
theorem run_xor (φ ψ : ℕ → ℕ) (ss : List Step) (s t : ℕ) :
    run (fun l => φ l ^^^ ψ l) ss (s ^^^ t) = run φ ss s ^^^ run ψ ss t := by
  induction ss generalizing s t with
  | nil => rfl
  | cons st ss ih => rw [run_cons, run_cons, run_cons, Step.apply_xor, ih]

theorem run_zero_zero (ss : List Step) : run (fun _ => 0) ss 0 = 0 := by
  have h := run_xor (fun _ => 0) (fun _ => 0) ss 0 0
  simp only [Nat.xor_self] at h
  exact h

/-- Without faults the steps are linear in the initial state. -/
theorem run_zero_xor (ss : List Step) (s t : ℕ) :
    run (fun _ => 0) ss (s ^^^ t) = run (fun _ => 0) ss s ^^^ run (fun _ => 0) ss t := by
  have h := run_xor (fun _ => 0) (fun _ => 0) ss s t
  simpa using h

/-- **Superposition**: the faults and the initial state contribute independently. -/
theorem run_eq_xor (φ : ℕ → ℕ) (ss : List Step) (s : ℕ) :
    run φ ss s = run (fun _ => 0) ss s ^^^ run φ ss 0 := by
  have h := run_xor (fun _ => 0) φ ss s 0
  simpa using h

/-! ### The backward sweep -/

/-- The entry of bit `b` of a list of effects; bits beyond the list are their own effect. -/
def getE (E : List ℕ) (b : ℕ) : ℕ :=
  E.getD b (2 ^ b)

/-- All indices of the steps are below `n`. -/
def WF (n : ℕ) : List Step → Prop
  | [] => True
  | Step.lin i t :: ss => i < n ∧ t < n ∧ WF n ss
  | Step.fault _ qs :: ss => (∀ q ∈ qs, q < n) ∧ WF n ss

instance (n : ℕ) : ∀ ss, Decidable (WF n ss)
  | [] => inferInstanceAs (Decidable True)
  | Step.lin _ _ :: ss => have := instDecidableWF n ss; inferInstanceAs (Decidable (_ ∧ _ ∧ _))
  | Step.fault _ _ :: ss => have := instDecidableWF n ss; inferInstanceAs (Decidable (_ ∧ _))

/-- **The backward sweep** over the steps: the effect on the final state of flipping each bit
`b < n` before the steps (`getE`), and, for every fault point, its location and the effects of
flipping each of its qubits there. -/
def sweep (n : ℕ) : List Step → List ℕ × List (ℕ × List ℕ)
  | [] => ((List.range n).map (2 ^ ·), [])
  | Step.lin i t :: ss =>
    match sweep n ss with
    | (E, tab) => (E.set i (getE E i ^^^ getE E t), tab)
  | Step.fault l qs :: ss =>
    match sweep n ss with
    | (E, tab) => (E, (l, qs.map (getE E)) :: tab)

theorem length_sweep_fst (n : ℕ) (ss : List Step) : (sweep n ss).1.length = n := by
  induction ss with
  | nil => simp [sweep]
  | cons st ss ih =>
    cases st with
    | lin i t => simp only [sweep]; rw [List.length_set]; exact ih
    | fault l qs => exact ih

/-- The sweep computes the effect of every bit below `n`. -/
theorem getE_sweep {n : ℕ} {ss : List Step} (hwf : WF n ss) {b : ℕ} (hb : b < n) :
    getE (sweep n ss).1 b = run (fun _ => 0) ss (2 ^ b) := by
  induction ss generalizing b with
  | nil => simp [sweep, getE, hb]
  | cons st ss ih =>
    cases st with
    | lin i t =>
      obtain ⟨hi, ht, hwf⟩ := hwf
      have hE := length_sweep_fst n ss
      simp only [sweep, run_cons, Step.apply, Nat.testBit_two_pow]
      rw [run_zero_xor]
      unfold getE
      rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hE]; exact hb), List.getElem_set]
      by_cases hbi : i = b
      · subst hbi
        simp only [ite_true, decide_true]
        rw [← getE, ← getE, ih hwf hb, ih hwf ht]
      · have hbi' : ¬ b = i := fun h => hbi h.symm
        simp only [hbi, hbi', ite_false, decide_false, Bool.false_eq_true]
        rw [← List.getD_eq_getElem _ (2 ^ b), ← getE, ih hwf hb, run_zero_zero, Nat.xor_zero]
    | fault l qs =>
      obtain ⟨-, hwf⟩ := hwf
      simp only [sweep, run_cons, Step.apply, combine_zero, Nat.xor_zero]
      exact ih hwf hb

/-- The sum of the effects of the fault table, the adversary choosing `φ l` at location `l`. -/
def tabEval (φ : ℕ → ℕ) : List (ℕ × List ℕ) → ℕ
  | [] => 0
  | (l, vs) :: tab => combine vs (φ l) ^^^ tabEval φ tab

theorem run_zero_combine_pow (ss : List Step) (qs : List ℕ) (f : ℕ) :
    run (fun _ => 0) ss (combine (qs.map (2 ^ ·)) f) =
      combine (qs.map fun q => run (fun _ => 0) ss (2 ^ q)) f := by
  rw [combine_map (run_zero_xor ss), List.map_map]
  rfl

/-- **The superposition principle**: the final state of the fault configuration `φ` from the
zero state is the sum of the effects of its components given by the sweep. -/
theorem run_eq_tabEval {n : ℕ} {ss : List Step} (hwf : WF n ss) (φ : ℕ → ℕ) :
    run φ ss 0 = tabEval φ (sweep n ss).2 := by
  induction ss with
  | nil => rfl
  | cons st ss ih =>
    cases st with
    | lin i t =>
      obtain ⟨-, -, hwf⟩ := hwf
      simp only [run_cons, Step.apply, Nat.zero_testBit, Bool.false_eq_true, ite_false,
        Nat.xor_zero]
      exact ih hwf
    | fault l qs =>
      obtain ⟨hq, hwf⟩ := hwf
      simp only [run_cons, Step.apply, Nat.zero_xor, sweep, tabEval]
      rw [run_eq_xor, run_zero_combine_pow, ih hwf]
      congr 2
      refine List.map_congr_left fun q hqs => ?_
      rw [getE_sweep hwf (hq q hqs)]

/-- The effect of an initial error on the bits `0, …, m - 1`: the sum of the effects of its
bits. -/
theorem run_zero_eq_combine (ss : List Step) {m u : ℕ} (hu : u < 2 ^ m) :
    run (fun _ => 0) ss u =
      combine ((List.range m).map fun b => run (fun _ => 0) ss (2 ^ b)) u := by
  have hu' : combine ((List.range m).map (2 ^ ·)) u = u := by
    suffices h : ∀ k u, u < 2 ^ k → ∀ a,
        combine ((List.range' a k).map (2 ^ ·)) u = u <<< a by
      simpa [List.range_eq_range'] using h m u hu 0
    intro k
    induction k with
    | zero => intro u hu a; simp at hu; simp [hu]
    | succ k ih =>
      intro u hu a
      rw [List.range'_succ, List.map_cons, combine_cons,
        ih (u >>> 1) (by rw [Nat.shiftRight_eq_div_pow]; omega) (a + 1)]
      apply Nat.eq_of_testBit_eq
      intro i
      simp only [Nat.testBit_xor, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
      split_ifs with h0
      · simp only [Nat.testBit_two_pow]
        rcases Nat.lt_or_ge i a with hia | hia
        · simp [show ¬ a = i by omega, show ¬ a + 1 ≤ i by omega, show ¬ a ≤ i by omega]
        · rcases Nat.eq_or_lt_of_le hia with rfl | hia
          · simp [h0]
          · simp only [show ¬ a = i by omega, decide_false, show a + 1 ≤ i by omega,
              decide_true, Bool.true_and, Bool.false_xor, show a ≤ i by omega]
            congr 1
            omega
      · simp only [Nat.zero_testBit, Bool.false_xor]
        rcases Nat.lt_or_ge i a with hia | hia
        · simp [show ¬ a + 1 ≤ i by omega, show ¬ a ≤ i by omega]
        · rcases Nat.eq_or_lt_of_le hia with rfl | hia
          · simp [h0, show ¬ a + 1 ≤ a by omega]
          · simp only [show a + 1 ≤ i by omega, decide_true, Bool.true_and, show a ≤ i by omega]
            congr 1
            omega
  conv_lhs => rw [← hu']
  rw [run_zero_combine_pow]

/-! ### Sweeping images under a linear map -/

/-- The backward sweep started from the list of effects `E₀` instead of the unit vectors. -/
def sweepWith (E₀ : List ℕ) : List Step → List ℕ × List (ℕ × List ℕ)
  | [] => (E₀, [])
  | Step.lin i t :: ss =>
    match sweepWith E₀ ss with
    | (E, tab) => (E.set i (getE E i ^^^ getE E t), tab)
  | Step.fault l qs :: ss =>
    match sweepWith E₀ ss with
    | (E, tab) => (E, (l, qs.map (getE E)) :: tab)

theorem sweep_eq_sweepWith (n : ℕ) (ss : List Step) :
    sweep n ss = sweepWith ((List.range n).map (2 ^ ·)) ss := by
  induction ss with
  | nil => rfl
  | cons st ss ih => cases st <;> simp only [sweep, sweepWith, ih]

theorem length_sweepWith_fst (E₀ : List ℕ) (ss : List Step) :
    (sweepWith E₀ ss).1.length = E₀.length := by
  induction ss with
  | nil => rfl
  | cons st ss ih =>
    cases st with
    | lin i t => simp only [sweepWith]; rw [List.length_set]; exact ih
    | fault l qs => exact ih

theorem getE_map {g : ℕ → ℕ} {E : List ℕ} {i : ℕ} (hi : i < E.length) :
    getE (E.map g) i = g (getE E i) := by
  unfold getE
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getD_eq_getElem _ _ hi,
    List.getElem_map]

/-- **The sweep commutes with linear maps**: sweeping the images of the unit effects under a
linear map `g` gives the images of the effects. -/
theorem sweepWith_map {g : ℕ → ℕ} (hg : ∀ a b, g (a ^^^ b) = g a ^^^ g b) {n : ℕ}
    {E₀ : List ℕ} (hE : E₀.length = n) {ss : List Step} (hwf : WF n ss) :
    sweepWith (E₀.map g) ss =
      ((sweepWith E₀ ss).1.map g, (sweepWith E₀ ss).2.map fun e => (e.1, e.2.map g)) := by
  induction ss with
  | nil => rfl
  | cons st ss ih =>
    have hlen := length_sweepWith_fst E₀ ss
    cases st with
    | lin i t =>
      obtain ⟨hi, ht, hwf⟩ := hwf
      simp only [sweepWith, ih hwf]
      rw [getE_map (by omega), getE_map (by omega), ← hg, List.map_set]
    | fault l qs =>
      obtain ⟨hq, hwf⟩ := hwf
      simp only [sweepWith, ih hwf, List.map_cons, List.map_map]
      congr 3
      refine List.map_congr_left fun q hqs => ?_
      exact getE_map (by have := hq q hqs; omega)

/-- The locations of the fault points, in order. -/
def labels : List Step → List ℕ
  | [] => []
  | Step.lin _ _ :: ss => labels ss
  | Step.fault l _ :: ss => l :: labels ss

theorem labels_append (ss ts : List Step) : labels (ss ++ ts) = labels ss ++ labels ts := by
  induction ss with
  | nil => rfl
  | cons st ss ih => cases st <;> simp [labels, ih]

theorem map_fst_sweepWith (E₀ : List ℕ) (ss : List Step) :
    (sweepWith E₀ ss).2.map Prod.fst = labels ss := by
  induction ss with
  | nil => rfl
  | cons st ss ih => cases st <;> simp [sweepWith, labels, ih]

/-! ### Evaluating the fault table -/

theorem tabEval_xor (φ ψ : ℕ → ℕ) (tab : List (ℕ × List ℕ)) :
    tabEval (fun l => φ l ^^^ ψ l) tab = tabEval φ tab ^^^ tabEval ψ tab := by
  induction tab with
  | nil => simp [tabEval]
  | cons e tab ih =>
    obtain ⟨l, vs⟩ := e
    simp only [tabEval, combine_xor, ih]
    xor_ac

/-- The sum of the effects is mapped by a linear map entrywise. -/
theorem tabEval_map {g : ℕ → ℕ} (hg : ∀ a b, g (a ^^^ b) = g a ^^^ g b) (φ : ℕ → ℕ)
    (tab : List (ℕ × List ℕ)) :
    g (tabEval φ tab) = tabEval φ (tab.map fun e => (e.1, e.2.map g)) := by
  have h0 : g 0 = 0 := by simpa using hg 0 0
  induction tab with
  | nil => exact h0
  | cons e tab ih =>
    obtain ⟨l, vs⟩ := e
    simp only [tabEval, List.map_cons, hg, ih, combine_map hg]

/-- The vectors of the location `a` in a table. -/
def vsAt (tab : List (ℕ × List ℕ)) (a : ℕ) : List ℕ :=
  (tab.getD a (0, [])).2

/-- A table whose locations are `k, k + 1, …` evaluated on a single location. -/
theorem tabEval_single_of_labels {tab : List (ℕ × List ℕ)} {k : ℕ}
    (h : tab.map Prod.fst = List.range' k tab.length) (a x : ℕ) :
    tabEval (fun l => if l = a then x else 0) tab =
      if k ≤ a then combine (vsAt tab (a - k)) x else 0 := by
  induction tab generalizing k with
  | nil => simp [tabEval, vsAt]
  | cons e tab ih =>
    obtain ⟨l, vs⟩ := e
    simp only [List.map_cons, List.length_cons, List.range'_succ, List.cons.injEq] at h
    obtain ⟨rfl, h⟩ := h
    rw [tabEval, ih h]
    rcases lt_trichotomy a l with hal | rfl | hal
    · simp [show ¬ l = a by omega, show ¬ l ≤ a by omega, show ¬ l + 1 ≤ a by omega]
    · simp [vsAt, show ¬ a + 1 ≤ a by omega]
    · obtain ⟨d, rfl⟩ : ∃ d, a = l + 1 + d := ⟨a - (l + 1), by omega⟩
      simp [show ¬ l = l + 1 + d by omega, vsAt, show l + 1 + d - l = d + 1 by omega,
        show l ≤ l + 1 + d by omega, show l + 1 + d - (l + 1) = d by omega]

/-- **A fault configuration on two locations** of a table whose locations are `0, 1, …`. -/
theorem tabEval_pair {tab : List (ℕ × List ℕ)}
    (h : tab.map Prod.fst = List.range tab.length) {a b : ℕ} (hab : a ≠ b) {φ : ℕ → ℕ}
    (hφ : ∀ l, l ≠ a → l ≠ b → φ l = 0) :
    tabEval φ tab = combine (vsAt tab a) (φ a) ^^^ combine (vsAt tab b) (φ b) := by
  have hφ' : φ = fun l => (if l = a then φ a else 0) ^^^ (if l = b then φ b else 0) := by
    funext l
    by_cases hla : l = a
    · subst hla; simp [hab]
    · by_cases hlb : l = b
      · subst hlb; simp [hla]
      · simp [hla, hlb, hφ l hla hlb]
  rw [List.range_eq_range'] at h
  rw [hφ', tabEval_xor, tabEval_single_of_labels h, tabEval_single_of_labels h]
  simp [hab, Ne.symm hab]

/-- A fault configuration on one location. -/
theorem tabEval_one {tab : List (ℕ × List ℕ)}
    (h : tab.map Prod.fst = List.range tab.length) {a : ℕ} {φ : ℕ → ℕ}
    (hφ : ∀ l, l ≠ a → φ l = 0) :
    tabEval φ tab = combine (vsAt tab a) (φ a) := by
  have hφ' : φ = fun l => if l = a then φ a else 0 := by
    funext l
    by_cases hla : l = a
    · subst hla; simp
    · simp [hla, hφ l hla]
  rw [List.range_eq_range'] at h
  rw [hφ', tabEval_single_of_labels h]
  simp

/-! ### The sweep in segments -/

/-- **The sweep of a concatenation**: the second part is swept first, and its effects start the
sweep of the first part. -/
theorem sweepWith_append (E₀ : List ℕ) (ss ts : List Step) :
    sweepWith E₀ (ss ++ ts) =
      ((sweepWith (sweepWith E₀ ts).1 ss).1,
        (sweepWith (sweepWith E₀ ts).1 ss).2 ++ (sweepWith E₀ ts).2) := by
  induction ss with
  | nil => rfl
  | cons st ss ih =>
    cases st with
    | lin i t => simp only [List.cons_append, sweepWith, ih]
    | fault l qs => simp only [List.cons_append, sweepWith, ih]

/-- **One more segment of a sweep**: the sweep of the steps from `a` on, from the sweep of the
steps from `a + m` on and the sweep of the `m` steps from `a`; the table of the sweep is the part
of a list `T` from `b` on. -/
theorem sweepWith_drop_chain {L : List Step} {T : List (ℕ × List ℕ)} {E₀ E E' : List ℕ}
    {a m b k : ℕ} (h : sweepWith E₀ (L.drop (a + m)) = (E', T.drop (b + k)))
    (hc : sweepWith E' ((L.drop a).take m) = (E, (T.drop b).take k)) :
    sweepWith E₀ (L.drop a) = (E, T.drop b) := by
  rw [← List.take_append_drop m (L.drop a), sweepWith_append, List.drop_drop, h, hc,
    ← List.drop_drop, List.take_append_drop]

end FrameCircuit
