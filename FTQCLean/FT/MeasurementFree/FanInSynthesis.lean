/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MeasurementFree.DeferredLaw

/-!
# Gates of bounded fan-in for the classical processing at the level `0`

Gottesman, Section 15.3.1 (p. 286-289, Figure 15.4). In the measurement-free form `MFU.mfOf` of
a level, the gate of a wait location is selected by one gate whose controls are all the cells.
Here that gate is replaced by classical gates with at most two controls, which compute two
selector bits into fresh qubits, followed by one gate with these two controls.

The replacement is correct for the circuits whose selections read only *dead* qubits, qubits
that no later gate targets (`Circuit.CtrlDead`): the computed bits are never erased, and a
phase on them is a phase on dead qubits, which the final measurement does not see. A measured
cell is dead; the cells written later are not, but the selection does not depend on them
(`MFU.selOf_dec_congr`).

## Main statements

* `MFU.Gate.tgt`, `Gate.MuxIn`, `Gate.Const`, `Gate.XType`, `Gate.Sel4`, `Circuit.CtrlDead`,
  `Circuit.Sel4`: the vocabulary.
* `MFU.exists_selector_program`: two selector bits computed by classical gates of fan-in two.
* `MFU.exists_fanIn_two_refinement`: the circuit with at most two controls per gate; a Pauli
  fault on all qubits of the gate that replaces a gate is a Pauli fault on its target.
* `MFU.mfOf_ctrlDead`, `MFU.mfOf_sel4`, `MFU.exists_fanIn_two_mfOf`: the measurement-free form of
  a level satisfies the conditions, and its refinement has the physical law of the level.
-/

open Matrix Finset

namespace MFU

open CSSTower HTower STower ATower MTower

section Vocabulary

variable {Q : Type}

/-- The target of a gate. -/
def Gate.tgt : Gate Q → Q
  | .cx _ t _ => t
  | .mux _ _ t _ _ => t

/-- The selection of the gate reads only the qubits of `D` (no condition on a `CNOT`). -/
def Gate.MuxIn (D : Finset Q) : Gate Q → Prop
  | .cx _ _ _ => True
  | .mux _ sel _ _ _ => ∀ u v : Q → F2, (∀ q ∈ D, u q = v q) → sel u = sel v

/-- The gate is a selected gate whose selection is constant: a one-qubit gate. -/
def Gate.Const : Gate Q → Prop
  | .cx _ _ _ => False
  | .mux _ sel _ _ _ => ∀ u v : Q → F2, sel u = sel v

/-- The gate is classical: a `CNOT`, or a selection between the identity and `X`. -/
def Gate.XType : Gate Q → Prop
  | .cx _ _ _ => True
  | .mux _ sel _ _ _ => ∀ u : Q → F2, sel u = .id ∨ sel u = .x

/-- The selection of the gate takes at most four values. -/
def Gate.Sel4 : Gate Q → Prop
  | .cx _ _ _ => True
  | .mux _ sel _ _ _ => ∃ R : Finset G1, R.card ≤ 4 ∧ ∀ u : Q → F2, sel u ∈ R

variable {Out : Type}

/-- **The selections read dead qubits only**: the selection of every gate reads only qubits that
neither this gate nor a later gate targets. -/
def Circuit.CtrlDead (C : Circuit Out) : Prop :=
  ∀ (P₁ P₂ : List (C.L × Gate C.Q)) (x : C.L × Gate C.Q), C.prog = P₁ ++ x :: P₂ →
    ∃ D : Finset C.Q, x.2.MuxIn D ∧ ∀ q ∈ D, ∀ y ∈ x :: P₂, y.2.tgt ≠ q

/-- Every selection of the circuit takes at most four values. -/
def Circuit.Sel4 (C : Circuit Out) : Prop := ∀ x ∈ C.prog, x.2.Sel4

end Vocabulary

section Bits
variable {X : Type}

/-- **The action of a gate on bit strings**: a `CNOT` adds its control to its target; a selected
gate adds `1` to its target when it selects `X`. -/
def Gate.bact [DecidableEq X] : Gate X → (X → F2) → X → F2
  | .cx c t _, s => s + Pi.single t (s c)
  | .mux _ sel t _ _, s => s + Pi.single t (if sel s = .x then 1 else 0)

variable [DecidableEq X]

/-- A gate does not change the bits other than its target. -/
theorem Gate.bact_apply_of_ne (g : Gate X) (s : X → F2) {y : X} (hy : y ≠ g.tgt) :
    g.bact s y = s y := by
  cases g <;> simp only [Gate.tgt] at hy <;> simp [Gate.bact, hy]

/-- **Locality of the action**: two bit strings that agree on a set containing the controls and
the target of a gate still agree on it after the gate. -/
theorem Gate.bact_congr (g : Gate X) (Z : X → Prop) (hc : ∀ q ∈ g.ctrl, Z q) (ht : Z g.tgt)
    {s s' : X → F2} (h : ∀ q, Z q → s q = s' q) : ∀ q, Z q → g.bact s q = g.bact s' q := by
  intro q hq
  cases g with
  | cx c t _ =>
    simp only [Gate.bact, Pi.add_apply, h q hq, h c (hc c (by simp [Gate.ctrl]))]
  | mux S sel t hsel _ =>
    simp only [Gate.bact, Pi.add_apply, h q hq, hsel s s' fun q hq' => h q (hc q hq')]

/-- The action of a program on bit strings. -/
def progAct (P : List (Gate X)) (s : X → F2) : X → F2 := P.foldl (fun s g => g.bact s) s

/-- A program does not change the bits that none of its gates targets. -/
theorem progAct_apply_of_forall_ne (P : List (Gate X)) (s : X → F2) {y : X}
    (hy : ∀ g ∈ P, y ≠ g.tgt) : progAct P s y = s y := by
  induction P generalizing s with
  | nil => rfl
  | cons g P ih =>
    simp only [progAct, List.foldl_cons] at ih ⊢
    rw [ih _ fun g' hg' => hy g' (by simp [hg']), g.bact_apply_of_ne s (hy g (by simp))]

/-- **Locality of a program**: bit strings that agree on a set containing the controls and the
targets of all gates still agree on it after the program. -/
theorem progAct_congr (P : List (Gate X)) (Z : X → Prop)
    (hP : ∀ g ∈ P, (∀ q ∈ g.ctrl, Z q) ∧ Z g.tgt) {s s' : X → F2}
    (h : ∀ q, Z q → s q = s' q) : ∀ q, Z q → progAct P s q = progAct P s' q := by
  induction P generalizing s s' with
  | nil => exact h
  | cons g P ih =>
    simp only [progAct, List.foldl_cons] at ih ⊢
    exact ih (fun g' hg' => hP g' (by simp [hg']))
      (g.bact_congr Z (hP g (by simp)).1 (hP g (by simp)).2 h)

variable [Fintype X]

/-- **A classical gate permutes the basis**: the matrix of a gate of type `X` maps the basis
vector of `v` to the basis vector of its action on `v`. -/
theorem Gate.mat_mulVec_single {g : Gate X} (hg : g.XType) (v : X → F2) :
    g.mat *ᵥ Pi.single v (1 : ℂ) = Pi.single (g.bact v) 1 := by
  rw [mulVec_single_one]
  funext y
  simp only [col_apply]
  cases g with
  | cx c t h =>
    simp only [Gate.mat, Clifford.cnot, of_apply, Gate.bact]
    rw [show Function.update v t (v t + v c) = v + Pi.single t (v c) from cmap_eq c t v]
    simp [Pi.single_apply]
  | mux S sel t hsel ht =>
    simp only [Gate.mat, of_apply, Gate.bact]
    have hS : ∀ w, (∀ q ≠ t, w q = v q) → sel w = sel v :=
      fun w hw => hsel w v fun q hq => hw q fun h => ht (h ▸ hq)
    by_cases hy : ∀ q ≠ t, y q = v q
    · rw [hS y hy]
      rcases hg v with hv | hv
      · rw [hv, ite_eq_right (by simp), Pi.single_zero, add_zero]
        simp [G1.mat, Matrix.one_apply, Pi.single_apply]
      · rw [hv, ite_eq_left rfl]
        simp [G1.mat, pmat_apply, Pi.single_apply]
    · rw [G1.mat_apply_eq_zero _ _ hy, Pi.single_apply, ite_eq_right]
      rintro rfl
      exact hy fun q hq => by simp [hq]

/-- **A classical program permutes the basis**. -/
theorem foldl_mat_mulVec_single {P : List (Gate X)} (hP : ∀ g ∈ P, g.XType) (v : X → F2) :
    (P.foldl (fun N x => x.mat * N) (1 : Matrix (X → F2) (X → F2) ℂ)) *ᵥ Pi.single v 1 =
      Pi.single (progAct P v) 1 := by
  suffices ∀ (N : Matrix (X → F2) (X → F2) ℂ) s, N *ᵥ Pi.single v 1 = Pi.single s 1 →
      (P.foldl (fun N x => x.mat * N) N) *ᵥ Pi.single v 1 = Pi.single (progAct P s) 1 from
    this 1 v (one_mulVec _)
  induction P with
  | nil => exact fun N s h => h
  | cons g P ih =>
    intro N s h
    simp only [List.foldl_cons, progAct] at ih ⊢
    refine ih (fun g' hg' => hP g' (by simp [hg'])) _ _ ?_
    rw [← mulVec_mulVec, h, Gate.mat_mulVec_single (hP g (by simp))]


end Bits

/-- The action of a program followed by one more gate. -/
theorem progAct_append {X : Type} [DecidableEq X] (P P' : List (Gate X)) (s : X → F2) :
    progAct (P ++ P') s = progAct P' (progAct P s) := by
  simp [progAct, List.foldl_append]

section Selector

/-- The registers of the selector program of a set of `k` qubits: two output bits, and for every
value `p` of the `k` qubits a chain of `k + 1` bits. -/
abbrev SelReg (k : ℕ) : Type := Fin 2 ⊕ ((Fin k → F2) × Fin (k + 1))

/-- A selection between the identity and `X` by a Boolean function of the controls. -/
def togGate {X : Type} (S : Finset X) (p : (X → F2) → Bool) (t : X)
    (hp : ∀ u v : X → F2, (∀ q ∈ S, u q = v q) → p u = p v) (ht : t ∉ S) : Gate X :=
  .mux S (fun u => if p u then .x else .id) t (fun u v h => by rw [hp u v h]) ht

/-- The action of a selection between the identity and `X`: it adds `1` to the target when the
Boolean function is true. -/
theorem togGate_bact {X : Type} [DecidableEq X] (S : Finset X) (p : (X → F2) → Bool) (t : X)
    (hp : ∀ u v : X → F2, (∀ q ∈ S, u q = v q) → p u = p v) (ht : t ∉ S) (s : X → F2) :
    (togGate S p t hp ht).bact s = s + Pi.single t (if p s then 1 else 0) := by
  simp only [togGate, Gate.bact]
  rcases Bool.eq_false_or_eq_true (p s) with h | h <;> simp [h]

/-- A selection between the identity and `X` is classical. -/
theorem togGate_xType {X : Type} (S : Finset X) (p : (X → F2) → Bool) (t : X)
    (hp : ∀ u v : X → F2, (∀ q ∈ S, u q = v q) → p u = p v) (ht : t ∉ S) :
    (togGate S p t hp ht).XType := fun u => by
  rcases Bool.eq_false_or_eq_true (p u) with h | h <;> simp [h]

variable {Q R : Type} [DecidableEq Q] [DecidableEq R]

/-- The `j`-th qubit of `D`. -/
noncomputable def dq (D : Finset Q) (j : Fin D.card) : Q := (D.equivFin.symm j : Q)

variable (D : Finset Q) (ι : SelReg D.card ↪ R)

/-- The `j`-th bit of the chain of the value `p`. -/
def ancQ (p : Fin D.card → F2) (j : Fin (D.card + 1)) : Q ⊕ R := .inr (ι (.inr (p, j)))

/-- The `r`-th output bit. -/
def outQ (r : Fin 2) : Q ⊕ R := .inr (ι (.inl r))

/-- The first bit of the chain of `p` is set. -/
def initG (p : Fin D.card → F2) : Gate (Q ⊕ R) :=
  togGate ∅ (fun _ => true) (ancQ D ι p 0) (fun _ _ _ => rfl) (Finset.notMem_empty _)

/-- The step `j` of the chain of `p`: the bit `j + 1` is the bit `j` and the agreement of the
`j`-th qubit of `D` with `p j`. -/
noncomputable def stepG (p : Fin D.card → F2) (j : Fin D.card) : Gate (Q ⊕ R) :=
  togGate {ancQ D ι p j.castSucc, .inl (dq D j)}
    (fun w => decide (w (ancQ D ι p j.castSucc) = 1 ∧ w (.inl (dq D j)) = p j))
    (ancQ D ι p j.succ) (fun u v h => by rw [h _ (by simp), h _ (by simp)])
    (by simp [ancQ, (Fin.castSucc_lt_succ (i := j)).ne'])

variable (f : Fin 2 → (Fin D.card → F2) → F2)

/-- The output `r` is flipped when the chain of `p` is complete and `f r p = 1`. -/
def outG (p : Fin D.card → F2) (r : Fin 2) : Gate (Q ⊕ R) :=
  togGate {ancQ D ι p (Fin.last _)}
    (fun w => decide (w (ancQ D ι p (Fin.last _)) = 1 ∧ f r p = 1)) (outQ D ι r)
    (fun u v h => by rw [h _ (by simp)]) (by simp [ancQ, outQ])

/-- The gates of the value `p`: the chain, then the two outputs. -/
noncomputable def blockG (p : Fin D.card → F2) : List (Gate (Q ⊕ R)) :=
  initG D ι p :: (List.ofFn (stepG D ι p) ++ [outG D ι f p 0, outG D ι f p 1])

/-- **The selector program** of the functions `f 0`, `f 1` of the values of the qubits of `D`:
the gates of every value, in turn. -/
noncomputable def selProg : List (Gate (Q ⊕ R)) :=
  (Finset.univ : Finset (Fin D.card → F2)).toList.flatMap (blockG D ι f)

/-- The gates of the selector program are classical, with at most two controls, a target in the
registers, and controls in `D` or in the registers. -/
theorem selProg_gate {g : Gate (Q ⊕ R)} (hg : g ∈ selProg D ι f) :
    g.ctrl.card ≤ 2 ∧ g.XType ∧ (∃ w, g.tgt = .inr (ι w)) ∧
      ∀ x ∈ g.ctrl, (∃ q ∈ D, x = .inl q) ∨ ∃ w, x = .inr (ι w) := by
  obtain ⟨p, -, hg⟩ := List.mem_flatMap.mp hg
  simp only [blockG, List.mem_cons, List.mem_append, List.mem_ofFn,
    List.not_mem_nil, or_false] at hg
  rcases hg with rfl | ⟨j, rfl⟩ | rfl | rfl
  · exact ⟨by simp [initG, togGate, Gate.ctrl], togGate_xType _ _ _ _ _, ⟨_, rfl⟩, by
      simp [initG, togGate, Gate.ctrl]⟩
  · refine ⟨Finset.card_le_two, togGate_xType _ _ _ _ _, ⟨_, rfl⟩, ?_⟩
    simp only [stepG, togGate, Gate.ctrl, Finset.mem_insert, Finset.mem_singleton]
    rintro x (rfl | rfl)
    · exact .inr ⟨_, rfl⟩
    · exact .inl ⟨_, by simp [dq], rfl⟩
  all_goals
    refine ⟨by simp [outG, togGate, Gate.ctrl], togGate_xType _ _ _ _ _, ⟨_, rfl⟩, ?_⟩
    simp only [outG, togGate, Gate.ctrl, Finset.mem_singleton]
    rintro x rfl
    exact .inr ⟨_, rfl⟩

omit [DecidableEq Q] [DecidableEq R] in
/-- Two bits of chains are equal when their values and positions are. -/
@[simp] theorem ancQ_inj {p p' : Fin D.card → F2} {j j' : Fin (D.card + 1)} :
    ancQ D ι p j = ancQ D ι p' j' ↔ p = p' ∧ j = j' := by
  simp [ancQ]

omit [DecidableEq Q] [DecidableEq R] in
/-- A bit of a chain is not an output. -/
@[simp] theorem ancQ_ne_outQ (p : Fin D.card → F2) (j : Fin (D.card + 1)) (r : Fin 2) :
    ancQ D ι p j ≠ outQ D ι r := by
  simp [ancQ, outQ]

/-- Whether the values `a` of the qubits of `D` agree with `p` at the positions before `j`. -/
noncomputable def chainVal (a : Q → F2) (p : Fin D.card → F2) (j : Fin (D.card + 1)) : F2 :=
  if ∀ i : Fin D.card, i.val < j.val → a (dq D i) = p i then 1 else 0

/-- The steps of a chain target bits of the chain. -/
theorem stepG_tgt (p : Fin D.card → F2) (j : Fin D.card) :
    (stepG D ι p j).tgt = ancQ D ι p j.succ := rfl

/-- The action of a step of a chain. -/
theorem stepG_bact (p : Fin D.card → F2) (j : Fin D.card) (s : Q ⊕ R → F2) :
    (stepG D ι p j).bact s = s + Pi.single (ancQ D ι p j.succ)
      (if s (ancQ D ι p j.castSucc) = 1 ∧ s (.inl (dq D j)) = p j then 1 else 0) := by
  rw [stepG, togGate_bact]
  simp only [decide_eq_true_eq]

/-- **The chain of the value `p`**: started with its first bit set and the others clear, the
first `n` steps set the bit `j ≤ n` to the agreement of the qubits of `D` with `p` before `j`. -/
theorem progAct_chain (p : Fin D.card → F2) (s : Q ⊕ R → F2)
    (hs : ∀ j, s (ancQ D ι p j) = if j = 0 then 1 else 0) (n : ℕ) (hn : n ≤ D.card)
    (j : Fin (D.card + 1)) :
    progAct (List.ofFn fun i : Fin n => stepG D ι p ⟨i, i.isLt.trans_le hn⟩) s (ancQ D ι p j) =
      if j.val ≤ n then chainVal D (fun q => s (.inl q)) p j else 0 := by
  induction n generalizing j with
  | zero =>
    simp only [List.ofFn_zero, progAct, List.foldl_nil, hs, Nat.le_zero, chainVal]
    by_cases hj : j = 0
    · subst hj; simp
    · have : (j : ℕ) ≠ 0 := fun h => hj (Fin.ext h)
      simp [hj, this]
  | succ n ih =>
    rw [List.ofFn_succ', List.concat_eq_append, progAct_append]
    have hinl : ∀ q, progAct (List.ofFn fun i : Fin n => stepG D ι p ⟨i, by omega⟩) s (.inl q) =
        s (.inl q) := fun q => progAct_apply_of_forall_ne _ _ fun g hg => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hg
      simp [stepG_tgt, ancQ]
    have h1 : progAct [stepG D ι p ⟨n, by omega⟩] = (stepG D ι p ⟨n, by omega⟩).bact := rfl
    simp only [Fin.val_last, Fin.val_castSucc]
    rw [h1, stepG_bact]
    simp only [Pi.add_apply, Pi.single_apply, ancQ_inj, true_and]
    erw [hinl, ih (by omega), ih (by omega)]
    by_cases hj : (j : ℕ) = n + 1
    · have hj' : j = (⟨n, by omega⟩ : Fin D.card).succ := Fin.ext hj
      simp only [hj', Fin.val_succ, ite_true, le_refl, Fin.val_castSucc, add_le_iff_nonpos_right]
      have key : (∀ i : Fin D.card, i.val < n + 1 → s (.inl (dq D i)) = p i) ↔
          (∀ i : Fin D.card, i.val < n → s (.inl (dq D i)) = p i) ∧
            s (.inl (dq D ⟨n, by omega⟩)) = p ⟨n, by omega⟩ :=
        ⟨fun h => ⟨fun i hi => h i (by omega), h _ (by simp)⟩, fun h i hi => by
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
          · exact h.1 i hi
          · rw [show i = ⟨n, by omega⟩ from Fin.ext hi]
            exact h.2⟩
      unfold chainVal
      simp only [Fin.val_succ, Fin.val_castSucc, key]
      split_ifs <;> simp_all
    · have hj' : j ≠ (⟨n, by omega⟩ : Fin D.card).succ := fun h => hj (by rw [h]; rfl)
      simp only [hj', ite_false, add_zero]
      have : (j : ℕ) ≤ n ↔ (j : ℕ) ≤ n + 1 := by omega
      simp only [this]

omit [DecidableEq Q] in
/-- The chain is complete when the values of the qubits of `D` are `p`. -/
theorem chainVal_last (a : Q → F2) (p : Fin D.card → F2) :
    chainVal D a p (Fin.last _) = if ∀ i, a (dq D i) = p i then 1 else 0 := by
  simp [chainVal]

/-- The gates of the block of `p` target the chain of `p` or an output. -/
theorem blockG_tgt {p : Fin D.card → F2} {g : Gate (Q ⊕ R)} (hg : g ∈ blockG D ι f p) :
    (∃ j, g.tgt = ancQ D ι p j) ∨ ∃ r, g.tgt = outQ D ι r := by
  simp only [blockG, List.mem_cons, List.mem_append, List.mem_ofFn, List.not_mem_nil,
    or_false] at hg
  rcases hg with rfl | ⟨j, rfl⟩ | rfl | rfl
  · exact .inl ⟨_, rfl⟩
  · exact .inl ⟨_, rfl⟩
  · exact .inr ⟨_, rfl⟩
  · exact .inr ⟨_, rfl⟩

/-- **The block of the value `p`**: from clear bits of the chain of `p`, it adds to the output
`r` the bit `f r p` if the qubits of `D` hold `p`. -/
theorem progAct_blockG_outQ (p : Fin D.card → F2) (s : Q ⊕ R → F2)
    (hs : ∀ j, s (ancQ D ι p j) = 0) (r : Fin 2) :
    progAct (blockG D ι f p) s (outQ D ι r) = s (outQ D ι r) +
      if (∀ i, s (.inl (dq D i)) = p i) ∧ f r p = 1 then 1 else 0 := by
  set s₁ := (initG D ι p).bact s with hs₁
  have h₁ : ∀ y, s₁ y = s y + if y = ancQ D ι p 0 then 1 else 0 := fun y => by
    simp [hs₁, initG, togGate_bact, Pi.single_apply]
  set t := progAct (List.ofFn (stepG D ι p)) s₁ with ht
  have hchain := progAct_chain D ι p s₁ (fun j => by simp [h₁, hs]) D.card le_rfl (Fin.last _)
  have hlast : t (ancQ D ι p (Fin.last _)) = if ∀ i, s (.inl (dq D i)) = p i then 1 else 0 := by
    rw [ht]
    refine hchain.trans ?_
    simp only [Fin.val_last, le_refl, ite_true, chainVal_last]
    simp [h₁, ancQ]
  have hout : ∀ r, t (outQ D ι r) = s (outQ D ι r) := fun r => by
    rw [ht, progAct_apply_of_forall_ne _ _ fun g hg => ?_, h₁]
    · simp [Ne.symm (ancQ_ne_outQ D ι p 0 r)]
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hg
      exact (ancQ_ne_outQ D ι _ _ _).symm
  have hb : progAct (blockG D ι f p) s =
      (outG D ι f p 1).bact ((outG D ι f p 0).bact t) := by
    simp only [blockG, progAct, List.foldl_cons, List.foldl_append, List.foldl_nil, ht, hs₁]
  rw [hb]
  simp only [outG, togGate_bact, Pi.add_apply, Pi.single_apply, ancQ_ne_outQ, ite_false,
    add_zero, hlast, hout, decide_eq_true_eq]
  fin_cases r <;> simp [outQ]

/-- The selector program does not change the qubits of `Q`. -/
theorem progAct_flatMap_inl (Ps : List (Fin D.card → F2)) (s : Q ⊕ R → F2) (q : Q) :
    progAct (Ps.flatMap (blockG D ι f)) s (.inl q) = s (.inl q) := by
  refine progAct_apply_of_forall_ne _ _ fun g hg => ?_
  obtain ⟨p, -, hg⟩ := List.mem_flatMap.mp hg
  rcases blockG_tgt D ι f hg with ⟨j, h⟩ | ⟨r, h⟩ <;> rw [h] <;> simp [ancQ, outQ]

/-- **The blocks of a list of distinct values**: from clear chains, they leave the chains of the
other values clear and add to the output `r` the bits `f r p` of the values `p` of the list that
the qubits of `D` hold. -/
theorem progAct_flatMap_blockG (Ps : List (Fin D.card → F2)) (hPs : Ps.Nodup)
    (s : Q ⊕ R → F2) (hs : ∀ p j, s (ancQ D ι p j) = 0) :
    (∀ p ∉ Ps, ∀ j, progAct (Ps.flatMap (blockG D ι f)) s (ancQ D ι p j) = 0) ∧
      ∀ r, progAct (Ps.flatMap (blockG D ι f)) s (outQ D ι r) = s (outQ D ι r) +
        (Ps.map fun p => if (∀ i, s (.inl (dq D i)) = p i) ∧ f r p = 1 then (1 : F2) else 0).sum
    := by
  induction Ps using List.reverseRecOn with
  | nil => exact ⟨fun p _ j => hs p j, fun r => by simp [progAct]⟩
  | append_singleton Ps p ih =>
    have hp : p ∉ Ps := fun h => by
      have := (List.nodup_append.mp hPs).2.2 _ h _ (List.mem_singleton_self p)
      exact this rfl
    obtain ⟨ih₁, ih₂⟩ := ih (List.nodup_append.mp hPs).1
    rw [List.flatMap_append, List.flatMap_singleton, progAct_append]
    refine ⟨fun p' hp' j => ?_, fun r => ?_⟩
    · rw [progAct_apply_of_forall_ne _ _ fun g hg => ?_]
      · exact ih₁ p' (fun h => hp' (List.mem_append_left _ h)) j
      · have hne : p' ≠ p := fun h => hp' (by simp [h])
        rcases blockG_tgt D ι f hg with ⟨j', h⟩ | ⟨r, h⟩ <;> rw [h]
        · simp [hne]
        · exact ancQ_ne_outQ D ι _ _ _
    · rw [progAct_blockG_outQ D ι f p _ (ih₁ p hp), ih₂]
      simp [add_assoc, progAct_flatMap_inl]

/-- **The outputs of the selector program**: from clear chains, the program adds `f r` of the
values of the qubits of `D` to the output `r`. -/
theorem progAct_selProg_outQ (s : Q ⊕ R → F2) (hs : ∀ p j, s (ancQ D ι p j) = 0) (r : Fin 2) :
    progAct (selProg D ι f) s (outQ D ι r) = s (outQ D ι r) + f r fun i => s (.inl (dq D i)) := by
  rw [selProg, (progAct_flatMap_blockG D ι f _ (Finset.nodup_toList _) s hs).2 r,
    Finset.sum_map_toList, Finset.sum_eq_single (fun i => s (.inl (dq D i)))]
  · simp only [implies_true, true_and]
    rcases F2.eq_zero_or_eq_one (f r fun i => s (.inl (dq D i))) with h | h <;> simp [h]
  · intro p _ hp
    rw [ite_eq_right]
    exact fun h => hp (funext h.1).symm
  · simp

/-- The extension by `0` of values `p` of the qubits of `D` to all qubits. -/
noncomputable def extD (p : Fin D.card → F2) (q : Q) : F2 :=
  if h : q ∈ D then p (D.equivFin ⟨q, h⟩) else 0

/-- The extension of the values of `u` on the qubits of `D` agrees with `u` on `D`. -/
theorem extD_apply_of_mem (u : Q → F2) {q : Q} (hq : q ∈ D) :
    extD D (fun i => u (dq D i)) q = u q := by
  simp [extD, hq, dq]

end Selector

section Code

/-- An injection of a set of at most four gates into the pairs of bits. -/
noncomputable def selEmb (R : Finset G1) (hR : R.card ≤ 4) : R ↪ F2 × F2 :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by simpa using hR))

/-- **A code of a set of at most four gates by two bits**: an injection of `R` into the pairs
of bits. -/
noncomputable def selCode (R : Finset G1) (g : G1) : F2 × F2 :=
  if h : R.card ≤ 4 ∧ g ∈ R then selEmb R h.1 ⟨g, h.2⟩ else 0

/-- The code of a gate of `R`. -/
theorem selCode_of_mem {R : Finset G1} (hR : R.card ≤ 4) {g : G1} (hg : g ∈ R) :
    selCode R g = selEmb R hR ⟨g, hg⟩ := by
  simp [selCode, hR, hg]

/-- The gate of `R` with a given code (the identity if there is none). -/
noncomputable def selDecode (R : Finset G1) (a b : F2) : G1 :=
  if h : ∃ g ∈ R, selCode R g = (a, b) then h.choose else .id

/-- Decoding inverts the code on `R`. -/
theorem selDecode_selCode {R : Finset G1} (hR : R.card ≤ 4) {g : G1} (hg : g ∈ R) :
    selDecode R (selCode R g).1 (selCode R g).2 = g := by
  have h : ∃ g' ∈ R, selCode R g' = ((selCode R g).1, (selCode R g).2) := ⟨g, hg, rfl⟩
  rw [selDecode, dite_eq_left_of_eq_true (eq_true h)]
  obtain ⟨hm, he⟩ := h.choose_spec
  generalize h.choose = g' at hm he ⊢
  rw [Prod.mk.eta, selCode_of_mem hR hm, selCode_of_mem hR hg] at he
  exact congrArg Subtype.val ((selEmb R hR).injective he)

end Code

/-- The two Boolean functions computed by the selector program of `sel`: the bits of the code of
the gate selected at the extension of the values. -/
noncomputable def selBits {Q : Type} [DecidableEq Q] (D : Finset Q) (sel : (Q → F2) → G1)
    (R : Finset G1) (r : Fin 2) (p : Fin D.card → F2) : F2 :=
  if r = 0 then (selCode R (sel (extD D p))).1 else (selCode R (sel (extD D p))).2

section Sector
variable {Q L : Type} [Fintype Q] [DecidableEq Q] [Fintype L] [DecidableEq L]

/-- **A gate acting on the qubits of `Q` controlled by the register**: if every `M c` leaves
the qubits of `E` unchanged and the register content `ρ a` and the sign `σ a` of the state
depend only on the qubits of `E`, the state stays a register-recorded copy of `N φ`. -/
theorem liftF_mulVec_sector {Φ : (Q ⊕ L → F2) → ℂ} {φ : (Q → F2) → ℂ} {ρ : (Q → F2) → L → F2}
    {σ : (Q → F2) → ℂ} (hΦ : ∀ a c, Φ (Sum.elim a c) = if c = ρ a then σ a * φ a else 0)
    (E : Q → Prop) (hρ : ∀ a a', (∀ q, E q → a q = a' q) → ρ a = ρ a')
    (hσ : ∀ a a', (∀ q, E q → a q = a' q) → σ a = σ a')
    (M : (L → F2) → Matrix (Q → F2) (Q → F2) ℂ) (hM : ∀ c q, E q → Keeps (M c) q)
    (N : Matrix (Q → F2) (Q → F2) ℂ) (hMN : ∀ a a', M (ρ a) a a' = N a a') (a : Q → F2)
    (c : L → F2) :
    (liftF M *ᵥ Φ) (Sum.elim a c) = if c = ρ a then σ a * (N *ᵥ φ) a else 0 := by
  have hag : ∀ c a', M c a a' ≠ 0 → ∀ q, E q → a q = a' q := fun c a' h q hq => by
    by_contra h'
    exact h (hM c q hq a a' h')
  rw [liftF_mulVec]
  simp only [mulVec, dotProduct, hΦ]
  split_ifs with hc
  · subst hc
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a' _ => ?_
    by_cases h0 : M (ρ a) a a' = 0
    · rw [h0, ← hMN, h0]; simp
    · have e := hag _ a' h0
      rw [← hρ a a' e, ← hσ a a' e, ite_eq_left rfl, hMN]
      ring
  · refine Finset.sum_eq_zero fun a' _ => ?_
    by_cases h0 : M c a a' = 0
    · rw [h0, zero_mul]
    · rw [ite_eq_right fun h => hc (h.trans (hρ a a' (hag c a' h0)).symm), mul_zero]

/-- **A Pauli fault on the qubits and the register**: it shifts the register content by its `X`
part, and multiplies the sign by the sign of its `Z` part on the register. -/
theorem pmat_elim_mulVec_sector {Φ : (Q ⊕ L → F2) → ℂ} {φ : (Q → F2) → ℂ}
    {ρ : (Q → F2) → L → F2} {σ : (Q → F2) → ℂ}
    (hΦ : ∀ a c, Φ (Sum.elim a c) = if c = ρ a then σ a * φ a else 0) (x z : Q → F2)
    (xr zr : L → F2) (a : Q → F2) (c : L → F2) :
    (pmat (Sum.elim x xr) (Sum.elim z zr) *ᵥ Φ) (Sum.elim a c) =
      if c = ρ (a + x) + xr then (F2.sign ℂ (zr ⬝ᵥ ρ (a + x)) * σ (a + x)) * (pmat x z *ᵥ φ) a
      else 0 := by
  rw [pmat_mulVec_apply, pmat_mulVec_apply, ← Sum.elim_add_add, hΦ, dot_elim]
  have hiff : c + xr = ρ (a + x) ↔ c = ρ (a + x) + xr := by
    constructor <;> intro h
    · rw [← h, add_assoc, F2.vec_add_self, add_zero]
    · rw [h, add_assoc, F2.vec_add_self, add_zero]
  by_cases hc : c = ρ (a + x) + xr
  · rw [ite_eq_left (hiff.mpr hc), ite_eq_left hc, hiff.mpr hc]
    simp only [F2.sign_add, Sum.elim_inl, Sum.elim_inr]
    ring
  · rw [ite_eq_right fun h => hc (hiff.mp h), ite_eq_right hc, mul_zero]

/-- **A classical program on the qubits and the register**: if it permutes the basis and leaves
the qubits of `Q` unchanged, it replaces the register content `ρ a` by its image. -/
theorem perm_mulVec_sector {Φ : (Q ⊕ L → F2) → ℂ} {φ : (Q → F2) → ℂ}
    {ρ : (Q → F2) → L → F2} {σ : (Q → F2) → ℂ}
    (hΦ : ∀ a c, Φ (Sum.elim a c) = if c = ρ a then σ a * φ a else 0)
    (M : Matrix (Q ⊕ L → F2) (Q ⊕ L → F2) ℂ) (act : (Q ⊕ L → F2) → Q ⊕ L → F2)
    (hM : ∀ v, M *ᵥ Pi.single v 1 = Pi.single (act v) 1)
    (hinl : ∀ v q, act v (.inl q) = v (.inl q)) (a : Q → F2) (c : L → F2) :
    (M *ᵥ Φ) (Sum.elim a c) =
      if c = (fun r => act (Sum.elim a (ρ a)) (.inr r)) then σ a * φ a else 0 := by
  have hMe : ∀ y v, M y v = if y = act v then 1 else 0 := fun y v => by
    have := congrFun (hM v) y
    rw [mulVec_single_one] at this
    simpa [Pi.single_apply] using this
  have hact : ∀ a', act (Sum.elim a' (ρ a')) =
      Sum.elim a' (fun r => act (Sum.elim a' (ρ a')) (.inr r)) := fun a' => by
    funext y
    rcases y with q | r
    · exact hinl _ q
    · rfl
  simp only [mulVec, dotProduct, hMe, ite_mul, one_mul, zero_mul]
  rw [sum_sumElim]
  rw [Finset.sum_congr rfl fun a' _ => Finset.sum_eq_single (ρ a')
    (fun c' _ hc' => by simp [hΦ, hc']) (by simp)]
  simp only [hΦ, ite_true]
  rw [Finset.sum_eq_single a]
  · rw [hact]
    simp only [elim_eq_elim, true_and, Sum.elim_inr]
    by_cases hc : c = fun r => act (Sum.elim a (ρ a)) (.inr r) <;> simp [hc]
  · intro a' _ ha'
    rw [hact]
    simp [elim_eq_elim, Ne.symm ha']
  · simp

omit [Fintype Q] [Fintype L] in
/-- The restriction of a bit string on `Q ⊕ L` to a set whose qubits of `Q` form `T`. -/
theorem maskTo_elim {T' : Finset (Q ⊕ L)} {T : Finset Q} (hT : ∀ q, Sum.inl q ∈ T' ↔ q ∈ T)
    (v : Q ⊕ L → F2) :
    F2.restrict T' v = Sum.elim (F2.restrict T fun q => v (.inl q)) fun r
        => F2.restrict T' v (.inr r) := by
  funext y
  rcases y with q | r
  · simp [F2.restrict, hT]
  · rfl

/-- A sign has norm one. -/
theorem normSq_sg (b : F2) : Complex.normSq (F2.sign ℂ b) = 1 := by
  rcases F2.eq_zero_or_eq_one b with rfl | rfl <;> simp

/-- **The last gate of a block, with its fault**: a gate `g'` on `Q ⊕ L` whose matrix acts on
`Q` by `M c` on the register content `c`, faulty on its whole support, acts on a
register-recorded state as the gate `g` faulty on its target, with the register content and the
sign changed by the fault. -/
theorem kraus_mulVec_sector {Φ : (Q ⊕ L → F2) → ℂ} {φ : (Q → F2) → ℂ}
    {ρ : (Q → F2) → L → F2} {σ : (Q → F2) → ℂ}
    (hΦ : ∀ a c, Φ (Sum.elim a c) = if c = ρ a then σ a * φ a else 0)
    (E : Q → Prop) (hρ : ∀ a a', (∀ q, E q → a q = a' q) → ρ a = ρ a')
    (hσ : ∀ a a', (∀ q, E q → a q = a' q) → σ a = σ a')
    (g' : Gate (Q ⊕ L)) (g : Gate Q) (M : (L → F2) → Matrix (Q → F2) (Q → F2) ℂ)
    (hg' : g'.mat = liftF M) (hM : ∀ c q, E q → Keeps (M c) q)
    (hMN : ∀ a a', M (ρ a) a a' = g.mat a a')
    (hT : ∀ q, Sum.inl q ∈ g'.fsupp true ↔ q ∈ g.fsupp false) (f' : Flt (Q ⊕ L))
    (a : Q → F2) (c : L → F2) :
    (g'.kraus true f' *ᵥ Φ) (Sum.elim a c) =
      if c = ρ (a + F2.restrict (g.fsupp false) (fun q => f'.1 (.inl q))) +
          fun r => F2.restrict (g'.fsupp true) f'.1 (.inr r) then
        (F2.sign ℂ ((fun r => F2.restrict (g'.fsupp true) f'.2 (.inr r)) ⬝ᵥ
          ρ (a + F2.restrict (g.fsupp false) (fun q => f'.1 (.inl q)))) *
          σ (a + F2.restrict (g.fsupp false) (fun q => f'.1 (.inl q)))) *
          (g.kraus false ((fun q => f'.1 (.inl q)), fun q => f'.2 (.inl q)) *ᵥ φ) a
      else 0 := by
  have hA := liftF_mulVec_sector hΦ E hρ hσ M hM g.mat hMN
  have hB := pmat_elim_mulVec_sector hA (F2.restrict (g.fsupp false) (fun q => f'.1 (.inl q)))
    (F2.restrict (g.fsupp false) (fun q => f'.2 (.inl q)))
    (fun r => F2.restrict (g'.fsupp true) f'.1 (.inr r))
    (fun r => F2.restrict (g'.fsupp true) f'.2 (.inr r)) a c
  rw [← maskTo_elim hT, ← maskTo_elim hT, ← hg', mulVec_mulVec, mulVec_mulVec] at hB
  exact hB

/-- With faults only at labels where they vanish, the evolution is the product of the gate
matrices. -/
theorem evol_eq_foldl {Λ : Type} (full : Bool) (F : Λ → Flt Q) (P : List (Λ × Gate Q))
    (hP : ∀ y ∈ P, F y.1 = 0) :
    evol full F P = (P.map Prod.snd).foldl (fun N g => g.mat * N) 1 := by
  induction P using List.reverseRecOn with
  | nil => rfl
  | append_singleton P y ih =>
    rw [evol_snoc, ih fun z hz => hP z (by simp [hz]), List.map_append, List.foldl_append]
    have hm : ∀ T : Finset Q, F2.restrict T (0 : Q → F2) = 0 := fun T => funext fun q => by
      simp [F2.restrict]
    simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
    rw [Gate.kraus, hP y (by simp), Prod.fst_zero, Prod.snd_zero, hm, pmat_zero_zero,
      one_mul]

end Sector
section Refine

variable {Out : Type}

namespace Circuit

variable (C : Circuit Out)

/-- The gates of the circuit from the location `l` on, the gate of `l` first. -/
def suffixAt (l : C.L) : List (C.L × Gate C.Q) := C.prog.dropWhile fun y => decide (y.1 ≠ l)

/-- The qubits that no gate from the location `l` on targets. -/
def deadAt (l : C.L) : Finset C.Q := univ.filter fun q => ∀ y ∈ C.suffixAt l, y.2.tgt ≠ q

/-- The gate at the location `l`. -/
def gateAt (l : C.L) : Option (Gate C.Q) := (C.suffixAt l).head?.map Prod.snd

/-- **The fresh registers of the refinement**: for every location `l`, the registers of the
selector program of the qubits dead at `l`. -/
abbrev FReg : Type := Σ l : C.L, SelReg (C.deadAt l).card

/-- The fresh registers are finite. -/
instance : Fintype C.FReg := inferInstanceAs (Fintype (Σ l : C.L, SelReg (C.deadAt l).card))

/-- The fresh registers have decidable equality. -/
instance : DecidableEq C.FReg :=
  inferInstanceAs (DecidableEq (Σ l : C.L, SelReg (C.deadAt l).card))

/-- The registers of the location `l` among the fresh registers. -/
def regEmb (l : C.L) : SelReg (C.deadAt l).card ↪ C.FReg :=
  ⟨Sigma.mk (β := fun l => SelReg (C.deadAt l).card) l, sigma_mk_injective⟩

/-- **The selector program of the location `l`**: for a selection that is not constant, the
selector program of its code on the qubits dead at `l`; otherwise nothing. -/
noncomputable def selAt (l : C.L) : List (Gate (C.Q ⊕ C.FReg)) :=
  match C.gateAt l with
  | some (.mux _ sel _ _ _) =>
    if ∀ u v, sel u = sel v then [] else
      selProg (C.deadAt l) (C.regEmb l) (selBits (C.deadAt l) sel (univ.image sel))
  | _ => []

/-- **The gate replacing the gate of the location `l`**: a `CNOT` stays; a constant selection
becomes a gate without controls; any other selection becomes the gate controlled by the two
outputs of the selector program of `l`, decoded. -/
noncomputable def finGateAt (l : C.L) : Option (Gate (C.Q ⊕ C.FReg)) :=
  match C.gateAt l with
  | none => none
  | some (.cx c t h) => some (.cx (.inl c) (.inl t) (by simpa using h))
  | some (.mux _ sel t _ _) => some <|
    if ∀ u v, sel u = sel v then Gate.u1 (sel 0) (.inl t) else
      .mux {outQ _ (C.regEmb l) 0, outQ _ (C.regEmb l) 1}
        (fun w => selDecode (univ.image sel) (w (outQ _ (C.regEmb l) 0))
          (w (outQ _ (C.regEmb l) 1))) (.inl t)
        (fun u v h => by rw [h _ (by simp), h _ (by simp)]) (by simp [outQ])

/-- The labels of the refinement: the locations of the circuit, and the gates of the selector
programs. -/
abbrev FLab : Type := C.L ⊕ Σ l : C.L, Fin (C.selAt l).length

/-- **The gates replacing the location `l`**: its selector program, then its gate. -/
noncomputable def blockAt (l : C.L) : List (C.FLab × Gate (C.Q ⊕ C.FReg)) :=
  List.ofFn (fun j : Fin (C.selAt l).length => (.inr ⟨l, j⟩, (C.selAt l).get j)) ++
    (C.finGateAt l).toList.map fun g => (.inl l, g)

/-- **The refinement with gates of at most two controls** (Gottesman, Section 15.3.1): the
qubits of the circuit and the fresh registers, the blocks of the locations in order, the same
magic qubits and the readout of the qubits of the circuit. -/
noncomputable def fanInTwo : Circuit Out where
  Q := C.Q ⊕ C.FReg
  L := C.FLab
  prog := C.prog.flatMap fun x => C.blockAt x.1
  magic := C.magic.map ⟨Sum.inl, Sum.inl_injective⟩
  readout w := C.readout fun q => w (.inl q)

variable {C}

/-- With distinct labels, the gates from the location of `x` on are `x` and the gates after
it. -/
theorem suffixAt_eq (hn : C.Nodup) {P₁ P₂ : List (C.L × Gate C.Q)} {x : C.L × Gate C.Q}
    (hP : C.prog = P₁ ++ x :: P₂) : C.suffixAt x.1 = x :: P₂ := by
  have hn' : ∀ y ∈ P₁, y.1 ≠ x.1 := by
    have := hn
    rw [Nodup, hP, List.map_append, List.nodup_append] at this
    exact fun y hy => this.2.2 _ (List.mem_map_of_mem hy) _ (by simp)
  rw [suffixAt, hP, List.dropWhile_append_of_pos fun y hy => by simpa using hn' y hy,
    List.dropWhile_cons_of_neg (by simp)]

/-- With distinct labels, the gate at the location of `x` is the gate of `x`. -/
theorem gateAt_eq (hn : C.Nodup) {P₁ P₂ : List (C.L × Gate C.Q)} {x : C.L × Gate C.Q}
    (hP : C.prog = P₁ ++ x :: P₂) : C.gateAt x.1 = some x.2 := by
  rw [gateAt, suffixAt_eq hn hP]
  rfl

/-- With distinct labels, the qubits dead at the location of `x` are those that neither `x`
nor a later gate targets. -/
theorem mem_deadAt (hn : C.Nodup) {P₁ P₂ : List (C.L × Gate C.Q)} {x : C.L × Gate C.Q}
    (hP : C.prog = P₁ ++ x :: P₂) (q : C.Q) :
    q ∈ C.deadAt x.1 ↔ ∀ y ∈ x :: P₂, y.2.tgt ≠ q := by
  rw [deadAt, suffixAt_eq hn hP]
  simp

/-- The initial state of the refinement: the initial state of the circuit with clear
registers. -/
theorem init_fanInTwo (a : C.Q → F2) (c : C.FReg → F2) :
    C.fanInTwo.init (Sum.elim a c) = if c = 0 then C.init a else 0 := by
  change ∏ q : C.Q ⊕ C.FReg, (if q ∈ C.magic.map ⟨Sum.inl, Sum.inl_injective⟩ then
    GateTeleportation.magicStateT (Sum.elim a c q) else if Sum.elim a c q = 0 then 1 else 0) = _
  rw [Fintype.prod_sum_type]
  have h1 : (∏ q : C.Q, (if (Sum.inl q : C.Q ⊕ C.FReg) ∈ C.magic.map ⟨Sum.inl, Sum.inl_injective⟩
      then GateTeleportation.magicStateT (Sum.elim a c (.inl q))
      else if Sum.elim a c (.inl q) = 0 then 1 else 0)) = C.init a :=
    Finset.prod_congr rfl fun q _ => by
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Sum.inl.injEq, exists_eq_right]
      rfl
  have h2 : (∏ r : C.FReg, (if (Sum.inr r : C.Q ⊕ C.FReg) ∈ C.magic.map ⟨Sum.inl, Sum.inl_injective⟩
      then GateTeleportation.magicStateT (Sum.elim a c (.inr r))
      else if Sum.elim a c (.inr r) = 0 then 1 else 0)) = if c = 0 then 1 else 0 := by
    by_cases hc : c = 0
    · subst hc
      rw [ite_eq_left rfl]
      exact Finset.prod_eq_one fun r _ => by simp
    · obtain ⟨r, hr⟩ := Function.ne_iff.mp hc
      rw [ite_eq_right hc]
      refine Finset.prod_eq_zero (Finset.mem_univ r) ?_
      simp only [Pi.zero_apply] at hr
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk, reduceCtorEq, and_false,
        exists_false, ite_false]
      exact ite_eq_right hr
  rw [h1, h2]
  split_ifs <;> simp


/-- The fault of a location of the circuit read off the fault of its gate in the refinement:
its part on the qubits of the circuit. -/
def fltOf (F' : C.FLab → Flt (C.Q ⊕ C.FReg)) (l : C.L) : Flt C.Q :=
  (fun q => (F' (.inl l)).1 (.inl q), fun q => (F' (.inl l)).2 (.inl q))

/-- With faults only at the gates of the locations, the evolution of the block of `l` is the
selector program of `l` followed by the gate of `l` with its fault. -/
theorem evol_blockAt (F' : C.FLab → Flt (C.Q ⊕ C.FReg)) (hF' : ∀ l, F' (.inr l) = 0)
    (l : C.L) :
    evol true F' (C.blockAt l) = evol true F' ((C.finGateAt l).toList.map fun g => (.inl l, g)) *
      (C.selAt l).foldl (fun N g => g.mat * N)
        (1 : Matrix (C.Q ⊕ C.FReg → F2) (C.Q ⊕ C.FReg → F2) ℂ) := by
  rw [blockAt, evol_append, evol_eq_foldl true F'
    (List.ofFn fun j : Fin (C.selAt l).length => (.inr ⟨l, j⟩, (C.selAt l).get j)) fun y hy => ?_]
  · rw [List.map_ofFn]
    congr 2
    exact List.ofFn_get _
  · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hy
    exact hF' _

/-- The gates of the selector program of `l` are classical, with at most two controls, a target
in the registers of `l`, and controls dead at `l` or in the registers. -/
theorem selAt_gate {l : C.L} {g : Gate (C.Q ⊕ C.FReg)} (hg : g ∈ C.selAt l) :
    g.ctrl.card ≤ 2 ∧ g.XType ∧ (∃ w, g.tgt = .inr ⟨l, w⟩) ∧
      ∀ x ∈ g.ctrl, (∃ q ∈ C.deadAt l, x = .inl q) ∨ ∃ r, x = .inr r := by
  unfold selAt at hg
  split at hg
  · split_ifs at hg
    · simp at hg
    · obtain ⟨h₁, h₂, ⟨w, h₃⟩, h₄⟩ := selProg_gate _ _ _ hg
      refine ⟨h₁, h₂, ⟨w, h₃⟩, fun x hx => ?_⟩
      rcases h₄ x hx with h | ⟨w, h⟩
      · exact .inl h
      · exact .inr ⟨_, h⟩
  · simp at hg

/-- The selector program of `l` does not change the qubits of the circuit. -/
theorem progAct_selAt_inl (l : C.L) (s : C.Q ⊕ C.FReg → F2) (q : C.Q) :
    progAct (C.selAt l) s (.inl q) = s (.inl q) :=
  progAct_apply_of_forall_ne _ _ fun g hg => by
    obtain ⟨w, h⟩ := (selAt_gate hg).2.2.1
    rw [h]
    exact Sum.inl_ne_inr

/-- With distinct labels, the gates after `x` have other labels. -/
theorem fst_ne_of_mem_suffix (hn : C.Nodup) {P₁ P₂ : List (C.L × Gate C.Q)}
    {x : C.L × Gate C.Q} (hP : C.prog = P₁ ++ x :: P₂) {y : C.L × Gate C.Q} (hy : y ∈ P₂) :
    y.1 ≠ x.1 := by
  have := hn
  rw [Nodup, hP, List.map_append, List.nodup_append, List.map_cons, List.nodup_cons] at this
  exact fun h => this.2.1.1 (h ▸ List.mem_map_of_mem hy)

/-- **The invariant of the refinement**: after the blocks of a prefix `Pre` of the program, the
state of the refinement is the state of the circuit after `Pre`, recorded in the registers by a
content `ρ a` and multiplied by a sign `σ a` that depend only on the qubits that no later gate
targets; the registers of the later locations are clear. -/
theorem fanInTwo_sector (hn : C.Nodup) (hd : C.CtrlDead) (h4 : C.Sel4)
    (F' : C.FLab → Flt (C.Q ⊕ C.FReg)) (hF' : ∀ l, F' (.inr l) = 0)
    (v₀ : (C.Q ⊕ C.FReg → F2) → ℂ) (hv₀ : ∀ a c, v₀ (Sum.elim a c) = if c = 0 then C.init a else 0)
    (Pre Rest : List (C.L × Gate C.Q)) (hP : C.prog = Pre ++ Rest) :
    ∃ (ρ : (C.Q → F2) → C.FReg → F2) (σ : (C.Q → F2) → ℂ),
      (∀ a c, (evol true F' (Pre.flatMap fun x => C.blockAt x.1) *ᵥ v₀)
          (Sum.elim a c) = if c = ρ a then σ a * (evol false (C.fltOf F') Pre *ᵥ C.init) a
          else 0) ∧
      (∀ a a', (∀ q, (∀ y ∈ Rest, y.2.tgt ≠ q) → a q = a' q) → ρ a = ρ a' ∧ σ a = σ a') ∧
      (∀ a, ∀ y ∈ Rest, ∀ w, ρ a ⟨y.1, w⟩ = 0) ∧ ∀ a, Complex.normSq (σ a) = 1 := by
  induction Pre using List.reverseRecOn generalizing Rest with
  | nil =>
    refine ⟨fun _ => 0, fun _ => 1, fun a c => ?_, fun _ _ _ => ⟨rfl, rfl⟩,
      fun _ _ _ _ => rfl, fun _ => by simp⟩
    simp only [List.flatMap_nil, evol_nil, one_mulVec, one_mul]
    exact hv₀ a c
  | append_singleton Pre x ih =>
    have hP' : C.prog = Pre ++ x :: Rest := by simp [hP]
    obtain ⟨ρ, σ, hΦ, hdep, hz, hnorm⟩ := ih (x :: Rest) hP'
    obtain ⟨l, g⟩ := x
    set E : C.Q → Prop := fun q => ∀ y ∈ (l, g) :: Rest, y.2.tgt ≠ q with hE
    have hgate : C.gateAt l = some g := gateAt_eq hn hP'
    have hdead : ∀ q, q ∈ C.deadAt l ↔ E q := mem_deadAt hn hP'
    have hne : ∀ y ∈ Rest, y.1 ≠ l := fun y hy => fst_ne_of_mem_suffix hn hP' hy
    have hρ : ∀ a a', (∀ q, E q → a q = a' q) → ρ a = ρ a' := fun a a' h => (hdep a a' h).1
    have hσ : ∀ a a', (∀ q, E q → a q = a' q) → σ a = σ a' := fun a a' h => (hdep a a' h).2
    have hz' : ∀ a, ∀ y ∈ Rest, ∀ w, ρ a ⟨y.1, w⟩ = 0 :=
      fun a y hy => hz a y (List.mem_cons_of_mem _ hy)
    have hEt : ∀ q, E q → q ≠ g.tgt := fun q hq h => hq (l, g) List.mem_cons_self h.symm
    set φ := evol false (C.fltOf F') Pre *ᵥ C.init
    have final : ∀ (Ψ : (C.Q ⊕ C.FReg → F2) → ℂ) (ρ' : (C.Q → F2) → C.FReg → F2),
        (∀ a c, Ψ (Sum.elim a c) = if c = ρ' a then σ a * φ a else 0) →
        (∀ a a', (∀ q, E q → a q = a' q) → ρ' a = ρ' a') →
        (∀ a, ∀ y ∈ Rest, ∀ w, ρ' a ⟨y.1, w⟩ = 0) →
        ∀ (g' : Gate (C.Q ⊕ C.FReg)) (M : (C.FReg → F2) → Matrix (C.Q → F2) (C.Q → F2) ℂ),
        g'.mat = liftF M → (∀ c q, E q → Keeps (M c) q) →
        (∀ a a', M (ρ' a) a a' = g.mat a a') →
        (∀ q, Sum.inl q ∈ g'.fsupp true ↔ q ∈ g.fsupp false) →
        (∀ r, Sum.inr r ∈ g'.fsupp true → r.1 = l) →
        ∃ (ρ₁ : (C.Q → F2) → C.FReg → F2) (σ₁ : (C.Q → F2) → ℂ),
          (∀ a c, (g'.kraus true (F' (.inl l)) *ᵥ Ψ) (Sum.elim a c) =
            if c = ρ₁ a then σ₁ a * (g.kraus false (C.fltOf F' l) *ᵥ φ) a else 0) ∧
          (∀ a a', (∀ q, (∀ y ∈ Rest, y.2.tgt ≠ q) → a q = a' q) →
            ρ₁ a = ρ₁ a' ∧ σ₁ a = σ₁ a') ∧
          (∀ a, ∀ y ∈ Rest, ∀ w, ρ₁ a ⟨y.1, w⟩ = 0) ∧ ∀ a, Complex.normSq (σ₁ a) = 1 := by
      intro Ψ ρ' hΨ hρ' hz₁ g' M hg' hM hMN hT hT'
      set f' := F' (.inl l)
      set x₀ := F2.restrict (g.fsupp false) fun q => f'.1 (.inl q)
      refine ⟨fun a => ρ' (a + x₀) + fun r => F2.restrict (g'.fsupp true) f'.1 (.inr r),
        fun a => F2.sign ℂ ((fun r => F2.restrict (g'.fsupp true) f'.2 (.inr r)) ⬝ᵥ ρ' (a + x₀)) *
          σ (a + x₀),
        kraus_mulVec_sector hΨ E hρ' hσ g' g M hg' hM hMN hT f', fun a a' h => ?_,
        fun a y hy w => ?_, fun a => ?_⟩
      · have h' : ∀ q, E q → (a + x₀) q = (a' + x₀) q := fun q hq => by
          rw [Pi.add_apply, Pi.add_apply, h q fun y hy => hq y (List.mem_cons_of_mem _ hy)]
        simp only [hρ' _ _ h', hσ _ _ h']
        exact ⟨trivial, trivial⟩
      · have hm : Sum.inr ⟨y.1, w⟩ ∉ g'.fsupp true := fun h => hne y hy (hT' _ h)
        simp [hz₁ _ y hy w, F2.restrict, hm]
      · rw [map_mul, normSq_sg, hnorm, one_mul]
    have hev1 : ∀ g' : Gate (C.Q ⊕ C.FReg), C.finGateAt l = some g' →
        evol true F' ((Pre ++ [(l, g)]).flatMap fun x => C.blockAt x.1) =
          g'.kraus true (F' (.inl l)) * (C.selAt l).foldl (fun N g => g.mat * N) 1 *
            evol true F' (Pre.flatMap fun x => C.blockAt x.1) := fun g' hg' => by
      rw [List.flatMap_append, evol_append, List.flatMap_singleton, evol_blockAt F' hF', hg']
      simp [evol]
    have hev2 : evol false (C.fltOf F') (Pre ++ [(l, g)]) *ᵥ C.init =
        g.kraus false (C.fltOf F' l) *ᵥ φ := by
      rw [evol_snoc, ← mulVec_mulVec]
    simp only [hev2]
    cases g with
    | cx c t h =>
      have hsel : C.selAt l = [] := by simp [selAt, hgate]
      have hfin : C.finGateAt l = some (.cx (.inl c) (.inl t) (by simpa using h)) := by
        simp [finGateAt, hgate]
      simp only [hev1 _ hfin, hsel, List.foldl_nil, Matrix.mul_one]
      rw [← mulVec_mulVec]
      exact final _ ρ hΦ hρ hz' _ (fun _ => Clifford.cnot c t) (cnot_inl c t)
        (fun _ q hq => keeps_cnot (hEt q hq)) (fun _ _ => rfl) (by simp [Gate.fsupp])
        (by simp [Gate.fsupp])
    | mux S sel t hsel ht =>
      by_cases hc : ∀ u v, sel u = sel v
      · have hsl : C.selAt l = [] := by
          simp only [selAt, hgate]
          rw [ite_eq_left hc]
        have hfin : C.finGateAt l = some (Gate.u1 (sel 0) (.inl t)) := by
          simp only [finGateAt, hgate]
          rw [ite_eq_left hc]
        simp only [hev1 _ hfin, hsl, List.foldl_nil, Matrix.mul_one]
        rw [← mulVec_mulVec]
        exact final _ ρ hΦ hρ hz' _ (fun _ => (sel 0).mat t) (G1_mat_inl (sel 0) t)
          (fun _ q hq => keeps_g1 _ (hEt q hq)) (fun a a' => by rw [hc 0 a]; rfl)
          (by simp [Gate.fsupp, Gate.u1]) (by simp [Gate.fsupp, Gate.u1])
      · set R := univ.image sel
        set P := selProg (C.deadAt l) (C.regEmb l) (selBits (C.deadAt l) sel R)
        have hsl : C.selAt l = P := by
          simp only [selAt, hgate]
          rw [ite_eq_right hc]
        set g' : Gate (C.Q ⊕ C.FReg) := .mux {outQ _ (C.regEmb l) 0, outQ _ (C.regEmb l) 1}
          (fun w => selDecode R (w (outQ _ (C.regEmb l) 0)) (w (outQ _ (C.regEmb l) 1)))
          (.inl t) (fun u v h => by rw [h _ (by simp), h _ (by simp)]) (by simp [outQ])
        have hfin : C.finGateAt l = some g' := by
          simp only [finGateAt, hgate]
          rw [ite_eq_right hc]
        have hR : R.card ≤ 4 := by
          obtain ⟨R₀, hR₀, hR₀'⟩ := h4 (l, .mux S sel t hsel ht) (by rw [hP']; simp)
          exact (Finset.card_le_card fun g hg => by
            obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hg
            exact hR₀' u).trans hR₀
        have hseld : ∀ u v : C.Q → F2, (∀ q ∈ C.deadAt l, u q = v q) → sel u = sel v := by
          obtain ⟨D, hD, hD'⟩ := hd Pre Rest (l, .mux S sel t hsel ht) hP'
          exact fun u v h => hD u v fun q hq => h q ((hdead q).mpr (hD' q hq))
        simp only [hev1 _ hfin, hsl]
        rw [← mulVec_mulVec, ← mulVec_mulVec]
        have hPg : ∀ x ∈ P, x.XType := fun x hx => (selProg_gate _ _ _ hx).2.1
        set ρ' : (C.Q → F2) → C.FReg → F2 := fun a r => progAct P (Sum.elim a (ρ a)) (.inr r)
        have hΨ := perm_mulVec_sector hΦ _ (progAct P) (foldl_mat_mulVec_single hPg)
          (fun v q => progAct_flatMap_inl _ _ _ _ v q)
        have hout : ∀ a r, ρ' a ⟨l, .inl r⟩ = selBits (C.deadAt l) sel R r
            fun i => a (dq _ i) := fun a r => by
          have := progAct_selProg_outQ (C.deadAt l) (C.regEmb l) (selBits (C.deadAt l) sel R)
            (Sum.elim a (ρ a)) (fun p j => hz a _ List.mem_cons_self (.inr (p, j))) r
          have h0 : ρ a ⟨l, .inl r⟩ = 0 := hz a _ List.mem_cons_self (.inl r)
          simp only [outQ, Sum.elim_inr, Sum.elim_inl] at this
          rw [show ρ' a ⟨l, .inl r⟩ = progAct P (Sum.elim a (ρ a)) (.inr ((C.regEmb l) (.inl r)))
            from rfl, this]
          change ρ a ⟨l, .inl r⟩ + _ = _
          rw [h0, zero_add]
        refine final _ ρ' hΨ (fun a a' h => funext fun r => ?_) (fun a y hy w => ?_) g'
          (fun c => (selDecode R (c ⟨l, .inl 0⟩) (c ⟨l, .inl 1⟩)).mat t) ?_
          (fun _ q hq => keeps_g1 _ (hEt q hq)) (fun a a' => ?_) ?_ ?_
        · have hρa := hρ a a' h
          refine progAct_congr P (fun y => (∃ q ∈ C.deadAt l, y = .inl q) ∨ ∃ r, y = .inr r)
            (fun g hg => ?_) (fun y hy => ?_) _ (.inr ⟨r, rfl⟩)
          · obtain ⟨-, -, ⟨w, h₃⟩, h₄⟩ := selProg_gate _ _ _ hg
            exact ⟨fun x hx => (h₄ x hx).imp id fun ⟨w, h⟩ => ⟨_, h⟩, .inr ⟨_, h₃⟩⟩
          · rcases hy with ⟨q, hq, rfl⟩ | ⟨r, rfl⟩
            · exact h q ((hdead q).mp hq)
            · exact congrFun hρa r
        · change progAct P _ _ = 0
          rw [progAct_apply_of_forall_ne _ _ fun g hg => ?_]
          · exact hz' a y hy w
          · obtain ⟨-, -, ⟨w', h₃⟩, -⟩ := selProg_gate _ _ _ hg
            rw [h₃]
            simp [regEmb, hne y hy]
        · refine matrix_ext_elim fun a c a' c' => ?_
          change (selDecode R (c ⟨l, .inl 0⟩) (c ⟨l, .inl 1⟩)).mat (Sum.inl t) (Sum.elim a c)
            (Sum.elim a' c') = _
          rw [G1_mat_inl, liftF_apply, liftF_apply]
        · change (selDecode R (ρ' a ⟨l, .inl 0⟩) (ρ' a ⟨l, .inl 1⟩)).mat t a a' =
            (sel a).mat t a a'
          rw [hout, hout]
          simp only [selBits, ↓reduceIte, Fin.isValue, one_ne_zero]
          rw [selDecode_selCode hR (Finset.mem_image_of_mem _ (Finset.mem_univ _)),
            hseld _ _ fun q hq => extD_apply_of_mem _ a hq]
        · intro q
          simp [g', Gate.fsupp, outQ]
        · intro r hr
          simp only [g', Gate.fsupp, outQ, regEmb, Function.Embedding.coeFn_mk, ite_true,
            Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, false_or, Sum.inr.injEq] at hr
          rcases hr with rfl | rfl <;> rfl

/-- The gates of the block of `l`: those of the selector program of `l`, and the gate replacing
the gate of `l`. -/
theorem mem_blockAt {l : C.L} {y : C.FLab × Gate (C.Q ⊕ C.FReg)} (hy : y ∈ C.blockAt l) :
    (∃ j, y.1 = .inr ⟨l, j⟩ ∧ y.2 ∈ C.selAt l) ∨ (y.1 = .inl l ∧ C.finGateAt l = some y.2) := by
  rcases List.mem_append.mp hy with hy | hy
  · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hy
    exact .inl ⟨j, rfl, List.get_mem _ _⟩
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hy
    exact .inr ⟨rfl, Option.mem_toList.mp hg⟩

/-- The gate replacing a gate has at most two controls. -/
theorem card_ctrl_finGateAt {l : C.L} {g : Gate (C.Q ⊕ C.FReg)} (hg : C.finGateAt l = some g) :
    g.ctrl.card ≤ 2 := by
  unfold finGateAt at hg
  split at hg
  · simp at hg
  · obtain rfl := Option.some.inj hg
    simp [Gate.ctrl]
  · obtain rfl := Option.some.inj hg
    split_ifs <;> simp [Gate.ctrl, Gate.u1, Finset.card_le_two]

/-- The labels of the block of `l` belong to `l`. -/
theorem loc_of_mem_blockAt {l : C.L} {y : C.FLab × Gate (C.Q ⊕ C.FReg)}
    (hy : y ∈ C.blockAt l) : Sum.elim id Sigma.fst y.1 = l := by
  rcases mem_blockAt hy with ⟨j, h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> rfl

/-- The gates of one block have distinct labels. -/
theorem nodup_blockAt (l : C.L) : ((C.blockAt l).map Prod.fst).Nodup := by
  rw [blockAt, List.map_append, List.nodup_append, List.map_ofFn, List.map_map]
  refine ⟨List.nodup_ofFn.mpr fun i j h => ?_, ?_, fun a ha b hb => ?_⟩
  · simpa using h
  · cases C.finGateAt l <;> simp
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    obtain ⟨g, -, rfl⟩ := List.mem_map.mp hb
    simp

/-- The refinement has distinct labels. -/
theorem fanInTwo_nodup (hn : C.Nodup) : C.fanInTwo.Nodup := by
  change ((C.prog.flatMap fun x => C.blockAt x.1).map Prod.fst).Nodup
  rw [List.map_flatMap, List.nodup_flatMap]
  refine ⟨fun x _ => nodup_blockAt x.1, (List.pairwise_map.mp hn).imp fun {a b} hab => ?_⟩
  intro z hza hzb
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hza
  obtain ⟨y', hy', hyy⟩ := List.mem_map.mp hzb
  exact hab ((loc_of_mem_blockAt hy).symm.trans (hyy ▸ loc_of_mem_blockAt hy'))

/-- The refinement has at most two controls per gate. -/
theorem fanInTwo_fanIn : C.fanInTwo.FanIn 2 := by
  intro y hy
  obtain ⟨x, -, hy⟩ := List.mem_flatMap.mp hy
  rcases mem_blockAt hy with ⟨j, -, h⟩ | ⟨-, h⟩
  · exact (selAt_gate h).1
  · exact card_ctrl_finGateAt h

end Circuit

end Refine

section Synthesis

/-- **Two selector bits by classical gates of fan-in two**: a selection `sel` with at most four
values that reads the qubits of `D` is `sel₂` of two bits `b₁`, `b₂` of a register of `m` fresh
qubits, computed from the basis state `u` by a list `P` of classical gates with at most two
controls and targets in the register: `P` maps `|u⟩ |0⟩` to `|u⟩ |g u⟩`. -/
theorem exists_selector_program {Q : Type} [Fintype Q] [DecidableEq Q] (D : Finset Q)
    (sel : (Q → F2) → G1) (hsel : ∀ u v : Q → F2, (∀ q ∈ D, u q = v q) → sel u = sel v)
    (R : Finset G1) (hR : R.card ≤ 4) (hsel4 : ∀ u, sel u ∈ R) :
    ∃ (m : ℕ) (P : List (Gate (Q ⊕ Fin m))) (b₁ b₂ : Fin m) (sel₂ : F2 → F2 → G1)
      (g : (Q → F2) → Fin m → F2),
      (∀ x ∈ P, x.ctrl.card ≤ 2 ∧ x.XType ∧ ∃ j, x.tgt = Sum.inr j) ∧
      (∀ u v : Q → F2, (∀ q ∈ D, u q = v q) → g u = g v) ∧
      (∀ u, sel₂ (g u b₁) (g u b₂) = sel u) ∧
      ∀ u : Q → F2,
        (P.foldl (fun N x => x.mat * N) (1 : Matrix (Q ⊕ Fin m → F2) (Q ⊕ Fin m → F2) ℂ)) *ᵥ
          Pi.single (Sum.elim u 0) (1 : ℂ) = Pi.single (Sum.elim u (g u)) 1 := by
  set ι : SelReg D.card ↪ Fin (Fintype.card (SelReg D.card)) :=
    (Fintype.equivFin _).toEmbedding
  set P := selProg D ι (selBits D sel R)
  refine ⟨_, P, ι (.inl 0), ι (.inl 1), selDecode R,
    fun u j => progAct P (Sum.elim u 0) (.inr j), fun x hx => ?_, fun u v huv => ?_,
    fun u => ?_, fun u => ?_⟩
  · obtain ⟨h₁, h₂, ⟨w, h₃⟩, -⟩ := selProg_gate D ι _ hx
    exact ⟨h₁, h₂, _, h₃⟩
  · funext j
    refine progAct_congr P (fun y => (∃ q ∈ D, y = .inl q) ∨ ∃ j, y = .inr j)
      (fun g hg => ?_) (fun y hy => ?_) _ (.inr ⟨j, rfl⟩)
    · obtain ⟨-, -, ⟨w, h₃⟩, h₄⟩ := selProg_gate D ι _ hg
      refine ⟨fun x hx => ?_, .inr ⟨_, h₃⟩⟩
      rcases h₄ x hx with h | ⟨w, h⟩
      · exact .inl h
      · exact .inr ⟨_, h⟩
    · rcases hy with ⟨q, hq, rfl⟩ | ⟨j, rfl⟩
      · simp [huv q hq]
      · rfl
  · have hout : ∀ r, progAct P (Sum.elim u 0) (.inr (ι (.inl r))) =
        selBits D sel R r fun i => u (dq D i) := fun r => by
      have := progAct_selProg_outQ D ι (selBits D sel R) (Sum.elim u 0) (fun _ _ => rfl) r
      simpa [outQ] using this
    have hs : sel (extD D fun i => u (dq D i)) = sel u :=
      hsel _ _ fun q hq => extD_apply_of_mem D u hq
    simp only [hout, selBits, hs]
    exact selDecode_selCode hR (hsel4 u)
  · rw [foldl_mat_mulVec_single fun g hg => (selProg_gate D ι _ hg).2.1]
    congr 1
    funext y
    rcases y with q | j
    · exact progAct_flatMap_inl D ι _ _ _ q
    · rfl

variable {Out : Type}

/-- **Refinement to gates with at most two controls** (Gottesman, Section 15.3.1): a circuit
with distinct labels whose selections read dead qubits only and take at most four values has a
refinement `C'` with distinct labels and at most two controls per gate, with a gate `fin l` for
every location `l`, such that a one-qubit gate stays a gate without controls, and every
assignment of Pauli faults on all qubits of the gates `fin l` of `C'` has the outcome
distribution of `C` with Pauli faults on the targets, at no other locations. -/
theorem exists_fanIn_two_refinement [DecidableEq Out] (C : Circuit Out) (hn : C.Nodup)
    (hd : C.CtrlDead) (h4 : C.Sel4) :
    ∃ (C' : Circuit Out) (fin : C.L → C'.L), Function.Injective fin ∧ C'.Nodup ∧ C'.FanIn 2 ∧
      (∀ x ∈ C.prog, x.2.Const → ∃ y ∈ C'.prog, y.1 = fin x.1 ∧ y.2.ctrl = ∅) ∧
      ∀ F' : C'.L → Flt C'.Q, (∀ l', l' ∉ Set.range fin → F' l' = 0) →
        ∃ F : C.L → Flt C.Q, (∀ l, F l ≠ 0 → F' (fin l) ≠ 0) ∧
          C'.law true F' = C.law false F := by
  refine ⟨C.fanInTwo, Sum.inl, Sum.inl_injective, Circuit.fanInTwo_nodup hn,
    Circuit.fanInTwo_fanIn, fun x hx hc => ?_, fun F' hF' => ?_⟩
  · obtain ⟨P₁, P₂, hP⟩ := List.append_of_mem hx
    have hgate := Circuit.gateAt_eq hn hP
    obtain ⟨l, g⟩ := x
    cases g with
    | cx c t h => exact hc.elim
    | mux S sel t hsel ht =>
      refine ⟨(.inl l, Gate.u1 (sel 0) (.inl t)), List.mem_flatMap.mpr ⟨_, hx, ?_⟩, rfl, rfl⟩
      refine List.mem_append_right _ (List.mem_map.mpr ⟨_, Option.mem_toList.mpr ?_, rfl⟩)
      simp only [Circuit.finGateAt, hgate]
      rw [ite_eq_left (show ∀ u v, sel u = sel v from hc)]
      rfl
  · have hF'' : ∀ l, F' (.inr l) = 0 := fun l => hF' _ fun ⟨l', h⟩ => Sum.inl_ne_inr h
    refine ⟨C.fltOf F', fun l hl h => hl ?_, funext fun o => ?_⟩
    · simp [Circuit.fltOf, h]
      rfl
    obtain ⟨ρ, σ, hΦ, -, -, hnorm⟩ := Circuit.fanInTwo_sector hn hd h4 F' hF'' C.fanInTwo.init
      Circuit.init_fanInTwo C.prog [] (List.append_nil _).symm
    change ∑ y : C.Q ⊕ C.FReg → F2, (if C.readout (fun q => y (.inl q)) = o then
      Complex.normSq ((evol true F' (C.prog.flatMap fun x => C.blockAt x.1) *ᵥ
        C.fanInTwo.init) y) else 0) = _
    rw [← (Equiv.sumArrowEquivProdArrow _ _ _).symm.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Equiv.sumArrowEquivProdArrow, Equiv.coe_fn_symm_mk]
    rw [Finset.sum_eq_single (ρ a)]
    · simp only [Sum.elim_inl]
      have h1 := hΦ a (ρ a)
      rw [ite_eq_left rfl] at h1
      erw [h1]
      rw [map_mul, hnorm, one_mul]
      rfl
    · intro c _ hc
      have h1 := hΦ a c
      rw [ite_eq_right hc] at h1
      erw [h1]
      simp
    · simp

variable {A : FCircuit Out} (lv : ILevel A)

/-- A gate of the block of a location `l` is a `CNOT` whose target is the cell of `l` or a qubit
of the level, a gate without controls on a qubit of the level, or the controlled wait. -/
theorem block_cases {l : lv.B.L} {op : Op lv.B.Q}
    {y : (lv.B.L × Fin 3) × Gate (lv.B.Q ⊕ lv.B.L)} (hy : y ∈ block lv l op) :
    (∃ c t h, y.2 = .cx c t h ∧ (t = Sum.inr l ∨ ∃ q, t = Sum.inl q)) ∨
      (∃ g q, y.2 = .u1 g (Sum.inl q)) ∨ ∃ q, op = .wait q ∧ y = ((l, 0), waitGate lv l q) := by
  cases op <;> simp only [block] at hy <;> (try split_ifs at hy) <;> simp at hy <;> grind

/-- A gate of the block of the location `l` that targets a cell targets the cell of `l`. -/
theorem tgt_eq_inr_of_mem_block {l t : lv.B.L} {op : Op lv.B.Q}
    {y : (lv.B.L × Fin 3) × Gate (lv.B.Q ⊕ lv.B.L)} (hy : y ∈ block lv l op)
    (ht : y.2.tgt = Sum.inr t) : t = l := by
  rcases block_cases lv hy with ⟨c, t', h, he, h' | ⟨q, rfl⟩⟩ | ⟨g, q, he⟩ | ⟨q, -, rfl⟩
  · rw [he, Gate.tgt, h'] at ht; exact (Sum.inr_injective ht).symm
  · rw [he, Gate.tgt] at ht; exact absurd ht Sum.inl_ne_inr
  · rw [he, Gate.u1, Gate.tgt] at ht; exact absurd ht Sum.inl_ne_inr
  · exact absurd ht Sum.inl_ne_inr

/-- The selections of the measurement-free form of a level take at most four values. -/
theorem mfOf_sel4 (mg : Finset lv.B.Q) : (mfOf lv mg).Sel4 := by
  intro x hx
  obtain ⟨⟨l, op⟩, -, hx⟩ := List.mem_flatMap.mp hx
  rcases block_cases lv hx with ⟨c, t, h, he, -⟩ | ⟨g, q, he⟩ | ⟨q, -, rfl⟩
  · rw [he]; trivial
  · rw [he]; exact ⟨{g}, by simp, fun u => by simp⟩
  · refine ⟨{.id, .h, .s, .sdg}, by decide, fun u => ?_⟩
    simp only [selOf]
    split_ifs <;> simp

variable {lv}

/-- **The selections of the measurement-free form of a level read dead cells only**: the gate
of a wait location reads the cells of the measurements of smaller rank, which are written
before it and never again. -/
theorem mfOf_ctrlDead (hg : IGood A lv) (mg : Finset lv.B.Q) : (mfOf lv mg).CtrlDead := by
  intro P₁ P₂ x hP
  have hx : x ∈ (mfOf lv mg).prog := by rw [hP]; simp
  have hsort : (mfOf lv mg).prog.Pairwise fun a b =>
      A.rk (lv.own a.1.1) ≤ A.rk (lv.own b.1.1) := by
    refine List.pairwise_flatMap.mpr ⟨fun a _ => ?_, hg.sorted.imp fun {a b} h y hy z hz => ?_⟩
    · refine (List.pairwise_of_forall (R := fun _ _ => True) fun _ _ => trivial).imp_of_mem
        fun hy hz _ => ?_
      rw [fst_fst_of_mem_block lv hy, fst_fst_of_mem_block lv hz]
    · rw [fst_fst_of_mem_block lv hy, fst_fst_of_mem_block lv hz]; exact h
  obtain ⟨⟨l, op⟩, -, hxb⟩ := List.mem_flatMap.mp hx
  rcases block_cases lv hxb with ⟨c, t, h, he, -⟩ | ⟨g, q, he⟩ | ⟨q, -, rfl⟩
  · exact ⟨∅, by rw [he]; trivial, by simp⟩
  · exact ⟨∅, by rw [he]; exact fun _ _ _ => rfl, by simp⟩
  · refine ⟨(univ.filter fun t => isMeasAt lv t = true ∧ A.rk (lv.own t) < A.rk (lv.own l)).map
      ⟨Sum.inr, Sum.inr_injective⟩, fun u v huv => ?_, ?_⟩
    · refine selOf_dec_congr hg l fun t ht => ?_
      simp only [recOf]
      cases hm : isMeasAt lv t
      · rfl
      · rw [huv (Sum.inr t) (Finset.mem_map_of_mem _ (by simp [hm, ht]))]
    · intro q hq y hy hyq
      obtain ⟨t, ht, rfl⟩ := Finset.mem_map.mp hq
      change y.2.tgt = Sum.inr t at hyq
      simp only [mem_filter, mem_univ, true_and] at ht
      rcases List.mem_cons.mp hy with rfl | hy
      · exact Sum.inl_ne_inr hyq
      have hyp : y ∈ (mfOf lv mg).prog := by
        rw [hP]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hy)
      obtain ⟨⟨l', op'⟩, -, hyb⟩ := List.mem_flatMap.mp hyp
      have h1 := tgt_eq_inr_of_mem_block lv hyb hyq
      have h2 := fst_fst_of_mem_block lv hyb
      rw [hP] at hsort
      have h3 := (List.pairwise_cons.mp (List.pairwise_append.mp hsort).2.1).1 y hy
      simp only at h3 h1 h2
      rw [h2, ← h1] at h3
      exact absurd ht.2 (not_lt.mpr h3)

/-- **The level `0` with gates of at most two controls**: the measurement-free form of a level
on a pure input has a refinement with distinct labels and at most two controls per gate in
which every assignment of Pauli faults on all qubits of the gates `fin (l, i)` has the physical
law of the level with a Pauli fault at the locations `l` hit. -/
theorem exists_fanIn_two_mfOf [DecidableEq Out] (hg : IGood A lv) (mg : Finset lv.B.Q)
    (ψ : (lv.B.Q → F2) → ℂ) (hψ : lv.inp = vecMulVec ψ (star ψ))
    (hinit : (mfOf lv mg).init = liftVec lv ψ) :
    ∃ (C' : Circuit Out) (fin : lv.B.L × Fin 3 → C'.L), Function.Injective fin ∧ C'.Nodup ∧
      C'.FanIn 2 ∧
      (∀ x ∈ (mfOf lv mg).prog, x.2.Const → ∃ y ∈ C'.prog, y.1 = fin x.1 ∧ y.2.ctrl = ∅) ∧
      ∀ F' : C'.L → Flt C'.Q, (∀ l', l' ∉ Set.range fin → F' l' = 0) →
        ∃ F : lv.B.L → Fault, (∀ l, F l ≠ 0 → ∃ i, F' (fin (l, i)) ≠ 0) ∧
          C'.law true F' = lv.physLaw F := by
  obtain ⟨C', fin, hfin, hn, hfan, hc, hlaw⟩ := exists_fanIn_two_refinement (mfOf lv mg)
    (mfOf_nodup lv mg) (mfOf_ctrlDead hg mg) (mfOf_sel4 lv mg)
  refine ⟨C', fin, hfin, hn, hfan, hc, fun F' hF' => ?_⟩
  obtain ⟨F, hF, hFl⟩ := hlaw F' hF'
  obtain ⟨G, hG, hGl⟩ := lawFrom_mfOf hg mg ψ hψ F
  refine ⟨G, fun l hl => ?_, ?_⟩
  · obtain ⟨i, hi⟩ := hG l hl
    exact ⟨i, hF _ hi⟩
  · rw [hFl, ← hGl, ← hinit]; rfl

end Synthesis

end MFU
