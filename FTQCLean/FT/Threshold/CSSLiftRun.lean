/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.SteaneGadgets

/-!
# Runs of a program moved to other qubits and labels, from states that differ on dead qubits

A program of the shared CSS circuits (`CSSTower.run`) moved along an injective map of qubits
(`CSSTower.Op.map`) and a map of labels runs as the program itself, seen through the two maps
(`CSSTower.run_map`, `CSSTower.run_relab`). This file compares the two runs from states that need
not agree everywhere: they agree on the qubits that are not *dead*, and a dead qubit is never read
before a preparation overwrites it (`CSSTower.DeadOK`). Then the two runs agree on every qubit that
is not dead or that the program touches, and on the records of its labels
(`CSSTower.liftRel_run`), also when the moved program runs among other locations that touch no
qubit and no label in the image of the maps.

This is how an attempt at preparing a verified ancilla, made on qubits of its own in a simulation
with several attempts per ancilla (Aliferis, Gottesman and Preskill, §8.3), is compared with the
same preparation made in place: the ancilla is prepared from scratch, so what its qubits held
before does not matter. The other attempts, on qubits of their own, are locations apart from the
map (`CSSTower.IsApart`).

## Main definitions

* `CSSTower.Op.reads`: the qubits that a location reads (all but those of a preparation).
* `CSSTower.DeadOK`: no dead qubit is read before it is prepared.
* `CSSTower.IsApart`, `CSSTower.LiftRel`: a location apart from the maps; the agreement of two
  states through the maps.

## Main statements

* `CSSTower.supp_map`: the qubits of a moved location.
* `CSSTower.step_map_agree`: one location.
* `CSSTower.liftRel_run`: **a moved program among other locations, from states that agree off
  the dead qubits**.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 10.1; P. Aliferis, D. Gottesman and J. Preskill,
arXiv:quant-ph/0504218, §8.3.
-/

namespace CSSTower

variable {Q₁ Q₂ L₁ L₂ : Type} [DecidableEq Q₁] [DecidableEq Q₂] [DecidableEq L₁]
  [DecidableEq L₂]

/-- **The qubits that a location reads**: its qubits, except for a preparation, which overwrites
its qubit. -/
def Op.reads {Q : Type} : Op Q → List Q
  | .prep _ => []
  | .cnot a b _ => [a, b]
  | .meas q => [q]
  | .wait q => [q]

/-- A location reads only its own qubits. -/
theorem Op.reads_subset_supp {Q : Type} (op : Op Q) {q : Q} (h : q ∈ op.reads) : q ∈ op.supp := by
  cases op <;> simp_all [Op.reads, Op.supp]

omit [DecidableEq Q₁] [DecidableEq Q₂] [DecidableEq L₁] [DecidableEq L₂] in
/-- The qubits of a location moved along an injective map. -/
theorem supp_map (ι : Q₁ → Q₂) (hι : Function.Injective ι) (op : Op Q₁) :
    (op.map ι hι).supp = op.supp.map ι := by
  cases op <;> rfl

omit [DecidableEq Q₁] [DecidableEq Q₂] [DecidableEq L₁] [DecidableEq L₂] in
/-- A qubit outside the image of a location's qubits is not a qubit of the moved location. -/
theorem notMem_supp_map (ι : Q₁ → Q₂) (hι : Function.Injective ι) (op : Op Q₁) {q : Q₁}
    (hq : q ∉ op.supp) : ι q ∉ (op.map ι hι).supp := by
  rw [supp_map, List.mem_map]
  rintro ⟨q', hq', he⟩
  exact hq (hι he ▸ hq')

/-- **No dead qubit is read before it is prepared**: going through the program, every qubit that a
location reads is not dead, and a qubit stops being dead once a location acts on it. -/
def DeadOK : List (L₁ × Op Q₁) → (Q₁ → Bool) → Prop
  | [], _ => True
  | x :: P, d => (∀ q ∈ x.2.reads, d q = false) ∧
      DeadOK P fun q => d q && !decide (q ∈ x.2.supp)

/-- **One location moved along injective maps**: from states that agree on the qubits the location
reads and on its record, the location and its moved copy give the same bits on its qubits and the
same record. -/
theorem step_map_agree (ι : Q₁ → Q₂) (hι : Function.Injective ι) (lab : L₁ → L₂) (b : Bool)
    (l : L₁) (op : Op Q₁) (f : PF) (w : Bool) {s₁ : PSt Q₁ L₁} {s₂ : PSt Q₂ L₂}
    (hv : ∀ q ∈ op.reads, s₁.v q = s₂.v (ι q)) (hr : s₁.r l = s₂.r (lab l)) :
    (∀ q ∈ op.supp, (step b l op f w s₁).v q = (step b (lab l) (op.map ι hι) f w s₂).v (ι q)) ∧
      (step b l op f w s₁).r l = (step b (lab l) (op.map ι hι) f w s₂).r (lab l) := by
  cases op with
  | prep q =>
    refine ⟨fun x hx => ?_, by cases b <;> exact hr⟩
    simp only [Op.supp, List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    cases b <;> simp [step, Op.map]
  | cnot a c h =>
    have ha := hv a (by simp [Op.reads])
    have hc := hv c (by simp [Op.reads])
    have hac : ι a ≠ ι c := fun e => h (hι e)
    refine ⟨fun x hx => ?_, by cases b <;> exact hr⟩
    simp only [Op.supp, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · cases b <;> simp [step, Op.map, h, hac, ha, hc]
    · cases b <;> simp [step, Op.map, ha, hc]
  | meas q =>
    have hq := hv q (by simp [Op.reads])
    refine ⟨fun x hx => ?_, ?_⟩
    · simp only [Op.supp, List.mem_cons, List.not_mem_nil, or_false] at hx
      subst hx
      cases b <;> simp [step, Op.map, hq]
    · cases b <;> simp [step, Op.map, hq, hr]
  | wait q =>
    have hq := hv q (by simp [Op.reads])
    refine ⟨fun x hx => ?_, by cases b <;> exact hr⟩
    simp only [Op.supp, List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    cases b <;> simp [step, Op.map, hq]

/-- **A location apart from a map**: it touches no qubit in the image of `ι` and its label is not
the image under `lab` of a label of `R`. -/
def IsApart (ι : Q₁ → Q₂) (lab : L₁ → L₂) (R : L₁ → Prop) (z : L₂ × Op Q₂) : Prop :=
  (∀ q, ι q ∉ z.2.supp) ∧ ∀ l, R l → lab l ≠ z.1

/-- The two states agree off the dead qubits, through `ι`, and on the records of `R`, through
`lab`. -/
def LiftRel (ι : Q₁ → Q₂) (lab : L₁ → L₂) (R : L₁ → Prop) (d : Q₁ → Bool) (s₁ : PSt Q₁ L₁)
    (s₂ : PSt Q₂ L₂) : Prop :=
  (∀ q, d q = false → s₁.v q = s₂.v (ι q)) ∧ ∀ l, R l → s₁.r l = s₂.r (lab l)

omit [DecidableEq Q₁] [DecidableEq L₁] in
/-- Locations apart from the maps keep the relation. -/
theorem liftRel_run_apart {ι : Q₁ → Q₂} {lab : L₁ → L₂} {R : L₁ → Prop} {d : Q₁ → Bool}
    (zs : List (L₂ × Op Q₂)) (hz : ∀ z ∈ zs, IsApart ι lab R z) (β : L₂ → Bool) (F : L₂ → PF)
    (ω : L₂ → Bool) {s₁ : PSt Q₁ L₁} {s₂ : PSt Q₂ L₂} (h : LiftRel ι lab R d s₁ s₂) :
    LiftRel ι lab R d s₁ (run β zs F ω s₂) := by
  induction zs generalizing s₂ with
  | nil => exact h
  | cons z zs ih =>
    rw [run_cons]
    refine ih (fun y hy => hz y (List.mem_cons_of_mem _ hy)) ⟨fun q hq => ?_, fun l hl => ?_⟩
    · rw [step_v_of_notMem ((hz z List.mem_cons_self).1 q)]
      exact h.1 q hq
    · rw [step_r_of_ne ((hz z List.mem_cons_self).2 l hl)]
      exact h.2 l hl

/-- The dead qubits after a program: dead before it and not touched by it. -/
def deadAfter (P : List (L₁ × Op Q₁)) (d : Q₁ → Bool) (q : Q₁) : Bool :=
  d q && !(P.any fun x => decide (q ∈ x.2.supp))

omit [DecidableEq L₁] in
/-- Fewer dead qubits keep the condition. -/
theorem DeadOK.mono {P : List (L₁ × Op Q₁)} {d d' : Q₁ → Bool} (h : DeadOK P d)
    (hd : ∀ q, d' q = true → d q = true) : DeadOK P d' := by
  induction P generalizing d d' with
  | nil => trivial
  | cons x P ih =>
    refine ⟨fun q hq => ?_, ih h.2 fun q hq => ?_⟩
    · cases hdq : d' q
      · rfl
      · exact absurd (hd q hdq) (by rw [h.1 q hq]; decide)
    · simp only [Bool.and_eq_true] at hq ⊢
      exact ⟨hd q hq.1, hq.2⟩

/-- **A program moved along injective maps, among locations apart from them**: the second program
replaces every location `y` of `Q` by a list `g y`; if `p y` holds this list holds the moved copy
of `y` among locations apart from the maps, otherwise it holds only such locations. If no dead
qubit is read before it is prepared, the locations of `Q` with `p` and the second program, with the
same bases, faults and tape at corresponding labels, keep the agreement off the dead qubits through
`ι` and on the records of a set of labels `R` holding the labels of those locations, on which
`lab` is injective. -/
theorem liftRel_run (ι : Q₁ → Q₂) (hι : Function.Injective ι) (lab : L₁ → L₂) (R : L₁ → Prop)
    (hlab : ∀ l l', R l → R l' → lab l = lab l' → l = l') (Q : List (L₁ × Op Q₁))
    (p : L₁ × Op Q₁ → Bool) (g : L₁ × Op Q₁ → List (L₂ × Op Q₂))
    (hon : ∀ y ∈ Q, p y = true → ∃ pre post, g y = pre ++ (lab y.1, y.2.map ι hι) :: post ∧
      (∀ z ∈ pre, IsApart ι lab R z) ∧ ∀ z ∈ post, IsApart ι lab R z)
    (hoff : ∀ y ∈ Q, p y = false → ∀ z ∈ g y, IsApart ι lab R z)
    (d : Q₁ → Bool) (hP : DeadOK (Q.filter p) d) (hR : ∀ y ∈ Q, p y = true → R y.1)
    {β₁ : L₁ → Bool} {F₁ : L₁ → PF} {ω₁ : L₁ → Bool} {β₂ : L₂ → Bool} {F₂ : L₂ → PF}
    {ω₂ : L₂ → Bool} (hβ : ∀ y ∈ Q, p y = true → β₂ (lab y.1) = β₁ y.1)
    (hF : ∀ y ∈ Q, p y = true → F₂ (lab y.1) = F₁ y.1)
    (hω : ∀ y ∈ Q, p y = true → ω₂ (lab y.1) = ω₁ y.1) {s₁ : PSt Q₁ L₁} {s₂ : PSt Q₂ L₂}
    (h : LiftRel ι lab R d s₁ s₂) :
    LiftRel ι lab R (deadAfter (Q.filter p) d) (run β₁ (Q.filter p) F₁ ω₁ s₁)
      (run β₂ (Q.flatMap g) F₂ ω₂ s₂) := by
  induction Q generalizing d s₁ s₂ with
  | nil => exact ⟨fun q hq => h.1 q (by simpa [deadAfter] using hq), h.2⟩
  | cons y Q ih =>
    have hy : y ∈ y :: Q := List.mem_cons_self
    have hQ : ∀ y' ∈ Q, y' ∈ y :: Q := fun y' hy' => List.mem_cons_of_mem _ hy'
    rw [List.flatMap_cons, run_append]
    cases hpy : p y with
    | false =>
      rw [List.filter_cons_of_neg (by simp [hpy])] at hP ⊢
      exact ih (fun y' hy' => hon y' (hQ y' hy')) (fun y' hy' => hoff y' (hQ y' hy')) d hP
        (fun y' hy' => hR y' (hQ y' hy')) (fun y' hy' => hβ y' (hQ y' hy'))
        (fun y' hy' => hF y' (hQ y' hy')) (fun y' hy' => hω y' (hQ y' hy'))
        (liftRel_run_apart _ (hoff y hy hpy) β₂ F₂ ω₂ h)
    | true =>
      rw [List.filter_cons_of_pos (by simp [hpy])] at hP ⊢
      obtain ⟨hrd, hP'⟩ := hP
      obtain ⟨pre, post, hg, hpre, hpost⟩ := hon y hy hpy
      have hRy := hR y hy hpy
      have h1 := liftRel_run_apart pre hpre β₂ F₂ ω₂ h
      obtain ⟨hstv, hstr⟩ := step_map_agree ι hι lab (β₁ y.1) y.1 y.2 (F₁ y.1) (ω₁ y.1)
        (s₁ := s₁) (s₂ := run β₂ pre F₂ ω₂ s₂) (fun q hq => h1.1 q (hrd q hq)) (h1.2 y.1 hRy)
      have h2 : LiftRel ι lab R (fun q => d q && !decide (q ∈ y.2.supp))
          (step (β₁ y.1) y.1 y.2 (F₁ y.1) (ω₁ y.1) s₁)
          (run β₂ (pre ++ (lab y.1, y.2.map ι hι) :: post) F₂ ω₂ s₂) := by
        rw [run_append, run_cons, hβ y hy hpy, hF y hy hpy, hω y hy hpy]
        refine liftRel_run_apart post hpost β₂ F₂ ω₂ ⟨fun q hq => ?_, fun l hl => ?_⟩
        · by_cases hqx : q ∈ y.2.supp
          · exact hstv q hqx
          · have hd : d q = false := by simpa [hqx] using hq
            rw [step_v_of_notMem hqx, step_v_of_notMem (notMem_supp_map ι hι y.2 hqx)]
            exact h1.1 q hd
        · by_cases hly : l = y.1
          · subst hly
            exact hstr
          · have hne : lab l ≠ lab y.1 := fun e => hly (hlab l y.1 hl hRy e)
            rw [step_r_of_ne hly, step_r_of_ne hne]
            exact h1.2 l hl
      rw [hg]
      have h3 := ih (fun y' hy' => hon y' (hQ y' hy')) (fun y' hy' => hoff y' (hQ y' hy')) _ hP'
        (fun y' hy' => hR y' (hQ y' hy')) (fun y' hy' => hβ y' (hQ y' hy'))
        (fun y' hy' => hF y' (hQ y' hy')) (fun y' hy' => hω y' (hQ y' hy')) h2
      refine ⟨fun q hq => h3.1 q ?_, h3.2⟩
      simp only [deadAfter, List.any_cons, Bool.and_eq_false_iff, Bool.not_eq_false',
        Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at hq ⊢
      tauto

end CSSTower
