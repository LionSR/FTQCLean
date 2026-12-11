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
        simp [G1.mat, one_apply, Pi.single_apply]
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
    progAct (List.ofFn fun i : Fin n => stepG D ι p ⟨i, i.2.trans_le hn⟩) s (ancQ D ι p j) =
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
  -- SKEL unit=g15.mfu_fanin_synth size=L route=fresh register per gate; sectors of dead qubits
  sorry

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
