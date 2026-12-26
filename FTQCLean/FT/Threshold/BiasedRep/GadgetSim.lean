/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.BiasedRep.Compile

/-!
# A gadget simulates its location

The run of a gadget from encoded inputs with any faults, compared with one location of the simulated
circuit. The faults of the gadget give four kinds of errors, which are functions of the faults
alone:

* `BiasedRep.parErr`: the majority of the flips of the measurements of a parity;
* `BiasedRep.inErr`: the flips of the `X` measurements of an input block;
* `BiasedRep.blkErr`: the parity of the `X` flips of an output block (a logical `X`);
* `BiasedRep.outErr`: the `Z` flips of the qubits of an output block.

Here the first three are errors of the location and the last one is an error of the wire that leaves
it. With the tests of the gadget and the errors of the location as its fault, the location acts on
the logical bits as the gadget does on the blocks (`BiasedRep.gadget_sim`): the parity of a block in
the X picture is the logical bit, and in the Z picture every qubit of the block has the logical bit
up to the error of the wire.

Source: P. Aliferis and J. Preskill, *Fault-tolerant quantum computation against biased noise*,
arXiv:0710.1301, Section III; D. Gottesman, *Surviving as a Quantum Computer in a Classical World*
(draft of 31 March 2026), Definition 14.2, Section 15.5.
-/

open Finset

namespace BiasedRep

open CSSTower (Op PF Fault PSt step run run_add)

/-- **The majority is equivariant** under the flip of all bits. -/
theorem maj_const_add {t : ℕ} (c : Bool) (v : Fin (2 * t + 1) → Bool) :
    BitTower.maj t (fun i => c + v i) = c + BitTower.maj t v := by
  cases c with
  | false =>
    exact (congrArg (BitTower.maj t) (funext fun i => zero_add (v i))).trans (zero_add _).symm
  | true =>
    have h1 : ∀ i, (true + v i = true) ↔ ¬v i = true := fun i => by cases v i <;> decide
    have h2 := card_filter_add_card_filter_not (s := (univ : Finset (Fin (2 * t + 1))))
      (fun i => v i = true)
    rw [card_univ, Fintype.card_fin] at h2
    unfold BitTower.maj
    simp only [h1]
    by_cases h : t + 1 ≤ #{i | v i = true}
    · have : ¬t + 1 ≤ #{i | ¬v i = true} := by omega
      simp only [h, this, decide_true, decide_false]
      rfl
    · have : t + 1 ≤ #{i | ¬v i = true} := by omega
      simp only [h, this, decide_true, decide_false]
      rfl

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] {t u : ℕ}

/-! ### The errors of a gadget -/

section Errors

variable (l : L) (b : Bool) (op : Op Q) (F : L × Lab t u → Fault)

/-- The run of the faults of a gadget alone, in the X picture. -/
noncomputable def errX : PSt (Qb Q t) (L × Lab t u) :=
  runX l b op (gadList t u) (fun y => (F y).1) 0 0

/-- The run of the faults of a gadget alone, in the Z picture. -/
noncomputable def errZ : PSt (Qb Q t) (L × Lab t u) :=
  runZ l b op (gadList t u) (fun y => (F y).2) 0 0

/-- **The error of the measurement of a parity.** -/
noncomputable def parErr (z : Bool) : Bool :=
  BitTower.maj u fun k => (errX l b op F).r (l, .read z k)

/-- **The logical `X` error of an output block.** -/
noncomputable def blkErr (p : Bool) : Bool :=
  ∑ i, (errX l b op F).v (.fresh p i)

/-- **The `Z` errors of the qubits of an output block.** -/
noncomputable def outErr (p : Bool) (i : Fin (2 * t + 1)) : Bool :=
  (errZ l b op F).v (.fresh p i)

/-- **The errors of the `X` measurements of the qubits of an input block.** -/
noncomputable def inErr (j : Bool) (i : Fin (2 * t + 1)) : Bool :=
  (errZ l b op F).r (l, .mx j i)

/-- **The fault of the simulated location**: with the errors `e j` of the input blocks, the tests
of the errors, with the logical `X` errors of the outputs and `Z` operators `ch` on the outputs. -/
noncomputable def gadFault (e : Bool → Fin (2 * t + 1) → Bool) (ch : Bool → Bool) : Fault :=
  testFault b op (parErr l b op F)
      (fun j => BitTower.maj t fun i => e j i + inErr l b op F j i) +
    (((blkErr l b op F false, blkErr l b op F true), 0), ((ch false, ch true), 0))

end Errors

/-- **The tape of the simulated location**: from the tape of the gadget and, for a measurement, the
logical bits `x`, `z` of its input. -/
noncomputable def gadTape (l : L) (b : Bool) (op : Op Q) (ω : L × Lab t u → Bool)
    (x z : Bool) : Bool :=
  match op with
  | .prep _ => if b then ∑ i, ω (l, .fresh false i) else ∑ k, ω (l, .anc false k)
  | .meas _ => if b then ∑ i, ω (l, .fresh false i) + x else ∑ k, ω (l, .anc true k) + z
  | _ => ∑ i, ω (l, .fresh false i)

/-! ### The run of a gadget on encoded inputs -/

variable {l : L} {b : Bool} {op : Op Q} {F : L × Lab t u → Fault} {ω : L × Lab t u → Bool}

theorem pst_add_zero {Q' L' : Type} (s : PSt Q' L') : s + 0 = s :=
  PSt.ext (add_zero s.v) (add_zero s.r)

theorem runX_split (P : List (Lab t u)) (f : L × Lab t u → PF)
    (s : PSt (Qb Q t) (L × Lab t u)) :
    runX l b op P f ω s = runX l b op P 0 ω s + runX l b op P f 0 0 := by
  unfold runX
  rw [← run_add, zero_add, add_zero, pst_add_zero]

theorem runZ_split (P : List (Lab t u)) (f : L × Lab t u → PF)
    (s : PSt (Qb Q t) (L × Lab t u)) :
    runZ l b op P f ω s = runZ l b op P 0 ω s + runZ l b op P f 0 0 := by
  unfold runZ
  rw [← run_add, zero_add, add_zero, pst_add_zero]

theorem sum_ite_block (p : Bool × Bool → Bool) (v : Bool × Bool → Fin (2 * t + 1) → Bool) :
    (∑ y : (Bool × Bool) × Fin (2 * t + 1), if p y.1 then v y.1 y.2 else 0) =
      ∑ s, if p s then ∑ i, v s i else 0 := by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun s _ => ?_
  split_ifs with h
  · rfl
  · exact sum_const_zero

theorem sum_ite_round (p : Bool → Bool) (v : Bool × Fin (2 * u + 1) → Bool) :
    (∑ w : Bool × Fin (2 * u + 1), if p w.1 then v w else 0) =
      ∑ z, if p z then ∑ k, v (z, k) else 0 := by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun s _ => ?_
  split_ifs with h
  · rfl
  · exact sum_const_zero

section Run

variable (st : PSt (Qb Q t) (L × Lab t u) × PSt (Qb Q t) (L × Lab t u))

/-- The run of a gadget in both pictures. -/
noncomputable def gadRun (l : L) (b : Bool) (op : Op Q) (F : L × Lab t u → Fault)
    (ω : L × Lab t u → Bool) :
    PSt (Qb Q t) (L × Lab t u) × PSt (Qb Q t) (L × Lab t u) :=
  (runX l b op (gadList t u) (fun y => (F y).1) ω st.1,
    runZ l b op (gadList t u) (fun y => (F y).2) ω st.2)

theorem gadRun_fresh_x (p : Bool) (i : Fin (2 * t + 1)) :
    (gadRun st l b op F ω).1.v (.fresh p i) =
      ω (l, .fresh p i) + (errX l b op F).v (.fresh p i) := by
  have h := (runX_gadget (l := l) (b := b) (op := op) (f := 0) (ω := ω) (u := u)
    (fun _ _ _ _ _ => rfl) st.1).1 p i
  change (runX _ _ _ _ _ _ _).v _ = _
  rw [runX_split, CSSTower.PSt.add_v, Pi.add_apply, h]
  exact congrArg (· + _) (add_zero _)

theorem gadRun_fresh_z (p : Bool) (i : Fin (2 * t + 1)) :
    (gadRun st l b op F ω).2.v (.fresh p i) =
      (∑ z, if inc b op z (true, p) then ∑ k, ω (l, .anc z k) else 0) +
        outErr l b op F p i := by
  have h := (runZ_gadget (l := l) (b := b) (op := op) (f := 0) (ω := ω) (u := u)
    (fun _ _ _ _ _ => rfl) st.2).1 p i
  change (runZ _ _ _ _ _ _ _).v _ = _
  rw [runZ_split, CSSTower.PSt.add_v, Pi.add_apply, h]
  refine congrArg (· + _) ?_
  rw [← sum_ite_round (fun z => inc b op z (true, p)) fun w => ω (l, .anc w.1 w.2)]
  refine (zero_add _).trans (sum_congr rfl fun w _ => ?_)
  refine if_congr Iff.rfl ?_ rfl
  exact (add_zero _).trans (add_zero _)

variable (S : PSt Q L × PSt Q L) {e : Bool → Fin (2 * t + 1) → Bool}

theorem gadRun_par (hx : ∀ j, ∑ i, st.1.v (.data (op.qubit j) i) = S.1.v (op.qubit j)) (z : Bool) :
    (BitTower.maj u fun k => (gadRun st l b op F ω).1.r (l, .read z k)) =
      (∑ s : Bool × Bool, if inc b op z s then
        (if s.1 then ∑ i, ω (l, .fresh s.2 i) else S.1.v (op.qubit s.2)) else 0) +
        parErr l b op F z := by
  rw [parErr, ← maj_const_add]
  refine congrArg (BitTower.maj u) (funext fun k => ?_)
  have h := (runX_gadget (l := l) (b := b) (op := op) (f := 0) (ω := ω) (u := u)
    (fun _ _ _ _ _ => rfl) st.1).2 z k
  change (runX _ _ _ _ _ _ _).r _ = _
  rw [runX_split, CSSTower.PSt.add_r, Pi.add_apply, h]
  refine congrArg (· + _) ?_
  have h2 : ∀ s : Bool × Bool, (if s.1 then ∑ i, ω (l, .fresh s.2 i)
      else S.1.v (op.qubit s.2)) =
      ∑ i, if s.1 then ω (l, .fresh s.2 i) else st.1.v (.data (op.qubit s.2) i) := by
    intro s
    split_ifs
    · rfl
    · exact (hx _).symm
  simp only [h2]
  rw [← sum_ite_block (fun s => inc b op z s) fun s i =>
    if s.1 then ω (l, .fresh s.2 i) else st.1.v (.data (op.qubit s.2) i)]
  refine (add_zero _).trans ((zero_add _).trans (sum_congr rfl fun y _ => ?_))
  refine if_congr Iff.rfl ((add_zero _).trans (if_congr Iff.rfl (add_zero _) rfl)) rfl

theorem gadRun_mx (hz : ∀ j i, st.2.v (.data (op.qubit j) i) = S.2.v (op.qubit j) + e j i)
    {j : Bool} (hj : mxOn b op j = true) :
    (BitTower.maj t fun i => (gadRun st l b op F ω).2.r (l, .mx j i)) =
      S.2.v (op.qubit j) + (∑ z, if inc b op z (false, j) then ∑ k, ω (l, .anc z k) else 0) +
        BitTower.maj t fun i => e j i + inErr l b op F j i := by
  rw [← maj_const_add]
  refine congrArg (BitTower.maj t) (funext fun i => ?_)
  have h := (runZ_gadget (l := l) (b := b) (op := op) (f := 0) (ω := ω) (u := u)
    (fun _ _ _ _ _ => rfl) st.2).2 j i hj
  change (runZ _ _ _ _ _ _ _).r _ = _
  rw [runZ_split, CSSTower.PSt.add_r, Pi.add_apply, h, hz,
    ← sum_ite_round (fun z => inc b op z (false, j)) fun w => ω (l, .anc w.1 w.2)]
  have h2 : (∑ w : Bool × Fin (2 * u + 1), if inc b op w.1 (false, j) then
      ω (l, .anc w.1 w.2) + ((0 : L × Lab t u → PF) (l, .anc w.1 w.2)).1.1 +
        ((0 : L × Lab t u → PF) (l, .cpl w.1 w.2 (false, j) i)).1.1 else 0) =
      ∑ w : Bool × Fin (2 * u + 1), if inc b op w.1 (false, j) then ω (l, .anc w.1 w.2) else 0 :=
    sum_congr rfl fun w _ => if_congr Iff.rfl ((add_zero _).trans (add_zero _)) rfl
  rw [h2]
  change _ + _ + _ + (0 : Bool) + inErr l b op F j i = _
  rw [add_zero]
  abel

end Run

/-- **The logical action of the tests.** Let `X p` be the parity of the fresh block `p` and `A z`
the sum of the random bits of the ancillas of the parity `z`, and let the tests be the parities of
the blocks and the bits of the inputs up to errors. Then the location with the tests and their
errors as its fault puts out `X` in the X picture and the sums of the `A z` in the Z picture, and it
records zero. -/
theorem step_tests (S : PSt Q L × PSt Q L) (X A s m pE lE bE ch : Bool → Bool)
    (hr : S.1.r l = 0 ∧ S.2.r l = 0)
    (hP : ∀ z, s z = (∑ y : Bool × Bool, if inc b op z y then
      (if y.1 then X y.2 else S.1.v (op.qubit y.2)) else 0) + pE z)
    (hM : ∀ j, mxOn b op j = true → m j = S.2.v (op.qubit j) +
      (∑ z, if inc b op z (false, j) then A z else 0) + lE j)
    (G : Fault) (hG : G = testFault b op s m +
      (testFault b op pE lE + (((bE false, bE true), 0), ((ch false, ch true), 0)))) (τ : Bool)
    (hτ : τ = match op with
      | .prep _ => if b then X false else A false
      | .meas _ => if b then X false + S.1.v (op.qubit false)
        else A true + S.2.v (op.qubit false)
      | _ => X false) :
    (∀ q j, op.port q = some j → X j + bE j = (step b l op G.1 τ S.1).v q ∧
      (∑ z, if inc b op z (true, j) then A z else 0) = (step (!b) l op G.2 τ S.2).v q + ch j) ∧
    (step b l op G.1 τ S.1).r l = 0 ∧ (step (!b) l op G.2 τ S.2).r l = 0 := by
  subst hG hτ
  have hP0 := hP false
  have hP1 := hP true
  have hM0 := hM false
  have hM1 := hM true
  clear hP hM
  obtain ⟨hr1, hr2⟩ := hr
  simp only [Fintype.sum_prod_type, Fintype.sum_bool] at hP0 hP1 hM0 hM1 ⊢
  cases op with
  | cnot a c hac =>
    cases b <;> simp only [inc, mxOn, Op.qubit] at hP0 hP1 hM0 hM1 <;>
      refine ⟨fun q j hq => ?_, by simp [step, hr1], by simp [step, hr2]⟩ <;>
      simp only [Op.port] at hq <;>
      (by_cases h1 : q = a
       · rw [ite_eq_left h1] at hq
         cases hq
         subst h1
         simp [step, inc, testFault, hac] at *
         grind
       · by_cases h2 : q = c
         · rw [ite_eq_right h1, ite_eq_left h2] at hq
           cases hq
           subst h2
           simp [step, inc, testFault] at *
           grind
         · rw [ite_eq_right h1, ite_eq_right h2] at hq
           cases hq)
  | _ a =>
    cases b <;> simp only [inc, mxOn, Op.qubit] at hP0 hP1 hM0 hM1 <;>
      refine ⟨fun q j hq => ?_, ?_, ?_⟩
    all_goals first
      | simp only [Op.port] at hq
        by_cases h1 : q = a
        · rw [ite_eq_left h1] at hq
          cases hq
          subst h1
          simp [step, inc, testFault, Op.qubit] at *
          grind
        · rw [ite_eq_right h1] at hq
          cases hq
      | simp [step, testFault, hr1, hr2] at *
        done
      | simp [step, testFault] at *
        grind

/-- **A gadget simulates its location.** The location acts on the logical bits `S` of the inputs
with the tests of the gadget and `BiasedRep.gadFault` as its fault and `BiasedRep.gadTape` as its
fresh bit. Then the parities of the output blocks in the X picture are the logical bits of the
outputs, every qubit of an output block has in the Z picture the logical bit up to the error of its
wire, and the location records zero. -/
theorem gadget_sim (st : PSt (Qb Q t) (L × Lab t u) × PSt (Qb Q t) (L × Lab t u))
    (S : PSt Q L × PSt Q L) (e : Bool → Fin (2 * t + 1) → Bool) (ch : Bool → Bool)
    (hx : ∀ j, ∑ i, st.1.v (.data (op.qubit j) i) = S.1.v (op.qubit j))
    (hz : ∀ j i, st.2.v (.data (op.qubit j) i) = S.2.v (op.qubit j) + e j i)
    (hr : S.1.r l = 0 ∧ S.2.r l = 0) (G : Fault)
    (hG : G = testFault b op
      (fun z => BitTower.maj u fun k => (gadRun st l b op F ω).1.r (l, .read z k))
      (fun j => BitTower.maj t fun i => (gadRun st l b op F ω).2.r (l, .mx j i)) +
        gadFault l b op F e ch) (τ : Bool)
    (hτ : τ = gadTape l b op ω (S.1.v (op.qubit false)) (S.2.v (op.qubit false))) :
    (∀ q j, op.port q = some j →
      ∑ i, (gadRun st l b op F ω).1.v (.fresh j i) = (step b l op G.1 τ S.1).v q ∧
      ∀ i, (gadRun st l b op F ω).2.v (.fresh j i) =
        (step (!b) l op G.2 τ S.2).v q + (ch j + outErr l b op F j i)) ∧
    (step b l op G.1 τ S.1).r l = 0 ∧ (step (!b) l op G.2 τ S.2).r l = 0 := by
  have hX : ∀ p, ∑ i, (gadRun st l b op F ω).1.v (.fresh p i) =
      ∑ i, ω (l, .fresh p i) + blkErr l b op F p := fun p => by
    rw [blkErr, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => gadRun_fresh_x st p i
  have hP := fun z => gadRun_par (l := l) (b := b) (op := op) (F := F) (ω := ω) st S hx z
  have hM := fun j => gadRun_mx (l := l) (b := b) (op := op) (F := F) (ω := ω) st S hz (j := j)
  obtain ⟨h1, h2, h3⟩ := step_tests (l := l) (b := b) (op := op) S
    (fun p => ∑ i, ω (l, .fresh p i)) (fun z => ∑ k, ω (l, .anc z k)) _ _ (parErr l b op F)
    (fun j => BitTower.maj t fun i => e j i + inErr l b op F j i) (blkErr l b op F) ch hr hP hM
    G hG τ (by rw [hτ]; cases op <;> rfl)
  refine ⟨fun q j hq => ⟨(hX j).trans (h1 q j hq).1, fun i => ?_⟩, h2, h3⟩
  rw [gadRun_fresh_z, (h1 q j hq).2, add_assoc]

end BiasedRep
