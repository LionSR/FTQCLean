/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.BornBridge
import FTQCLean.FT.Tower.QuantumThreshold

/-!
# The concatenated threshold theorem for quantum CSS circuits

`FTQCLean.FT.Tower.QuantumThreshold` proves the threshold theorem `CSSTower.tower_statDist_le`
for the CSS circuits of `FTQCLean.FT.Tower.PauliCircuit` in their two-bit sampling semantics, and
`FTQCLean.FT.Tower.BornBridge` proves that this semantics is the Born rule on `|0…0⟩` for every
circuit whose `CNOT`s and measurements act on prepared qubits (`CSSTower.PrepFirst`). This file
puts the two together: **the threshold theorem for quantum circuits**, with Kraus operators made
of the library's Pauli matrices, `CNOT` matrices and measurement projections, Pauli faults, and
outcome distributions given by the Born rule.

## The quantum tower

`FT(C)` (`CSSTower.ft`) acts on prepared qubits only when every location of `C`, waits
included, does (`CSSTower.prepFirst_ftProg`): its gadgets prepare their ancillas by encoders, and
an EC gadget couples its ancilla to a data block. Waits on unprepared qubits do occur in `FT(C)`
(the idle qubit of a gadget), and in `FT(FT(C))` their EC gadgets would measure an unprepared
block. So the quantum tower (`CSSTower.towerQ`) is `C_0 = C`, `C_{k+1} = FT(C_k')`, where `C_k'`
(`CSSTower.fixC`) is `C_k` with every wait on a not yet prepared qubit replaced by a preparation:
the same labels and readout, and the same outcomes for every fault pattern and tape
(`CSSTower.outcome_fixC`). Then every level acts on prepared qubits
(`CSSTower.prepFirst_towerQ`), `FT(C_k')` and `C_k` form a level reduction with the exRecs of
`CSSTower.levelReduction` (`CSSTower.levelReductionQ`), and the overhead is still at most `450 ^ l`
(`CSSTower.card_towerQ_le`).

## Main statements

* `CSSTower.prepFirst_ftProg`, `CSSTower.prepFirst_towerQ`: the levels act on prepared qubits.
* `CSSTower.qnoisy`: the quantum noisy circuit — a realization is a Pauli fault pattern, its
  outcome distribution is the Born rule of the quantum circuit with these faults.
* `CSSTower.towerQ_born_statDist_le` (**Theorem 14.7 for quantum CSS circuits, no hypothesis on
  the levels**): for `0 ≤ p ≤ p_th = 1 / 327645`, under every adversarial local stochastic noise of
  rate at most `p` on the level `l` of the quantum tower of `C`, the Born-rule outcome distribution
  is within `T * p_th * (p / p_th) ^ (2 ^ l)` of the Born-rule outcome distribution of the ideal
  quantum circuit `C`.
* `CSSTower.towerQ_born_toleratesRate` (Theorem 10.4 in the same setting).
* `CSSTower.bell_towerQ_born`: the quantum Bell circuit under the tower.

## Restrictions

* CSS circuits (`|0⟩`/`|+⟩` preparations, `CNOT`, waits, `Z`/`X` measurements) with the Steane code
  (`t = 1`); the two-bit model does not extend to the Hadamard gate
  (`FTQCLean.FT.Tower.HadamardNoGo`), so transversal `H` and `S` need a different semantics.
* The circuit `C` acts on prepared qubits (`CSSTower.PrepFirst ∅ C.prog`): every `CNOT` and every
  measurement acts on qubits prepared before; all qubits start in `|0⟩`.
* Pauli faults fixed by the hidden variable of the adversary (Definition 14.1), not depending on
  the measurement outcomes; noiseless classical processing (the decoder is in the readout).
* The tower is `CSSTower.towerQ` (idle waits on unprepared qubits turned into preparations before
  each concatenation step), not `CSSTower.tower` itself.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Theorem 10.4, Definitions 10.6, 14.1, 14.9, Lemma 14.5, Theorems 14.6 and 14.7.
-/

open Finset

namespace CSSTower

/-! ### `PrepFirst`: structural lemmas -/

section PF

variable {Q L : Type}

/-- The condition of `PrepFirst` on one location. -/
def OkOp (S : Set Q) : Op Q → Prop
  | .cnot a b _ => a ∈ S ∧ b ∈ S
  | .meas q => q ∈ S
  | _ => True

/-- The qubits prepared by a program. -/
def prepSet (A : List (L × Op Q)) : Set Q :=
  {q | ∃ l, (l, Op.prep q) ∈ A}

theorem PrepFirst.mono {S S' : Set Q} (h : S ⊆ S') {P : List (L × Op Q)} (hP : PrepFirst S P) :
    PrepFirst S' P := by
  induction P generalizing S S' with
  | nil => trivial
  | cons x P ih =>
    obtain ⟨l, op⟩ := x
    cases op with
    | prep q => exact ih (Set.insert_subset_insert h) hP
    | cnot a b _ => exact ⟨h hP.1, h hP.2.1, ih h hP.2.2⟩
    | meas q => exact ⟨h hP.1, ih h hP.2⟩
    | wait q => exact ih h hP

theorem PrepFirst.of_forall {S : Set Q} {A : List (L × Op Q)} (h : ∀ x ∈ A, OkOp S x.2) :
    PrepFirst S A := by
  induction A generalizing S with
  | nil => trivial
  | cons x A ih =>
    obtain ⟨l, op⟩ := x
    have hA : ∀ y ∈ A, OkOp S y.2 := fun y hy => h y (List.mem_cons_of_mem _ hy)
    have hx := h _ List.mem_cons_self
    cases op with
    | prep q =>
      refine ih fun y hy => ?_
      have := hA y hy
      obtain ⟨l', op'⟩ := y
      cases op' with
      | cnot a b _ => exact ⟨Set.mem_insert_of_mem _ this.1, Set.mem_insert_of_mem _ this.2⟩
      | meas q' => exact Set.mem_insert_of_mem _ this
      | _ => trivial
    | cnot a b _ => exact ⟨hx.1, hx.2, ih hA⟩
    | meas q => exact ⟨hx, ih hA⟩
    | wait q => exact ih hA

theorem mem_prepSet_cons {A : List (L × Op Q)} {x : L × Op Q} {q : Q}
    (h : q ∈ prepSet (x :: A)) : x.2 = .prep q ∨ q ∈ prepSet A := by
  obtain ⟨l', hl'⟩ := h
  rcases List.mem_cons.mp hl' with he | he
  · exact Or.inl (by rw [← he])
  · exact Or.inr ⟨l', he⟩

theorem PrepFirst.append {S : Set Q} {A B : List (L × Op Q)} (hA : PrepFirst S A)
    (hB : PrepFirst (S ∪ prepSet A) B) : PrepFirst S (A ++ B) := by
  induction A generalizing S with
  | nil => exact hB.mono (by simp [prepSet])
  | cons x A ih =>
    obtain ⟨l, op⟩ := x
    cases op with
    | prep q =>
      refine ih hA (hB.mono fun r hr => ?_)
      rcases hr with hr | hr
      · exact Or.inl (Set.mem_insert_of_mem _ hr)
      · rcases mem_prepSet_cons hr with he | he
        · cases he
          exact Or.inl (Set.mem_insert _ _)
        · exact Or.inr he
    | cnot a b h =>
      refine ⟨hA.1, hA.2.1, ih hA.2.2 (hB.mono fun r hr => ?_)⟩
      rcases hr with hr | hr
      · exact Or.inl hr
      · rcases mem_prepSet_cons hr with he | he
        · cases he
        · exact Or.inr he
    | meas q =>
      refine ⟨hA.1, ih hA.2 (hB.mono fun r hr => ?_)⟩
      rcases hr with hr | hr
      · exact Or.inl hr
      · rcases mem_prepSet_cons hr with he | he
        · cases he
        · exact Or.inr he
    | wait q =>
      refine ih hA (hB.mono fun r hr => ?_)
      rcases hr with hr | hr
      · exact Or.inl hr
      · rcases mem_prepSet_cons hr with he | he
        · cases he
        · exact Or.inr he

/-- `PrepFirst` for a concatenation, with the prepared qubits of the first part given. -/
theorem PrepFirst.append' {S U : Set Q} {A B : List (L × Op Q)} (hA : PrepFirst S A)
    (hU : U ⊆ prepSet A) (hB : PrepFirst (S ∪ U) B) : PrepFirst S (A ++ B) :=
  hA.append (hB.mono (Set.union_subset_union_right _ hU))

theorem PrepFirst.flatMap {α : Type} {S : Set Q} {xs : List α} {f : α → List (L × Op Q)}
    (h : ∀ a ∈ xs, PrepFirst S (f a)) : PrepFirst S (xs.flatMap f) := by
  induction xs with
  | nil => trivial
  | cons a xs ih =>
    rw [List.flatMap_cons]
    exact (h a List.mem_cons_self).append
      ((ih fun b hb => h b (List.mem_cons_of_mem _ hb)).mono Set.subset_union_left)

theorem prepSet_append_left {A B : List (L × Op Q)} : prepSet A ⊆ prepSet (A ++ B) :=
  fun _ ⟨l, h⟩ => ⟨l, List.mem_append_left _ h⟩

theorem prepSet_append_right {A B : List (L × Op Q)} : prepSet B ⊆ prepSet (A ++ B) :=
  fun _ ⟨l, h⟩ => ⟨l, List.mem_append_right _ h⟩

end PF

/-! ### Waits on unprepared qubits become preparations -/

section Fix

variable {Q L : Type}

/-- **Every location acts on prepared qubits** (the strong form of `PrepFirst`, waits included):
every location that is not a preparation acts on qubits of `S` or prepared earlier. -/
def PrepFirstS (S : Set Q) : List (L × Op Q) → Prop
  | [] => True
  | x :: P =>
    match x.2 with
    | .prep q => PrepFirstS (insert q S) P
    | .cnot a b _ => a ∈ S ∧ b ∈ S ∧ PrepFirstS S P
    | .meas q => q ∈ S ∧ PrepFirstS S P
    | .wait q => q ∈ S ∧ PrepFirstS S P

/-- **The first location of a program that prepares first**: it acts on prepared qubits unless it is
a preparation, and the rest of the program prepares first from a set `S'` that contains `S` and the
qubits of this location, and has at most the qubit prepared by it more than `S`. -/
theorem PrepFirstS.exists_tail_subset {S : Set Q} {l : L} {op : Op Q}
    {R : List (L × Op Q)} (h : PrepFirstS S ((l, op) :: R)) : ∃ S', PrepFirstS S' R ∧
      (∀ q ∈ op.supp, q ∈ S ∨ op = .prep q) ∧ (∀ q, q ∈ S' → q ∉ S → op = .prep q) ∧
      S ⊆ S' ∧ ∀ q ∈ op.supp, q ∈ S' := by
  cases op with
  | prep q =>
    exact ⟨insert q S, h, by simp [Op.supp], fun q' h1 h2 => by rw [h1.resolve_right h2],
      Set.subset_insert _ _, by simp [Op.supp]⟩
  | cnot a b _ =>
    exact ⟨S, h.2.2, by simp [Op.supp, h.1, h.2.1], fun q h1 h2 => absurd h1 h2, subset_rfl,
      by simp [Op.supp, h.1, h.2.1]⟩
  | meas q =>
    exact ⟨S, h.2, by simp [Op.supp, h.1], fun q h1 h2 => absurd h1 h2, subset_rfl,
      by simp [Op.supp, h.1]⟩
  | wait q =>
    exact ⟨S, h.2, by simp [Op.supp, h.1], fun q h1 h2 => absurd h1 h2, subset_rfl,
      by simp [Op.supp, h.1]⟩

/-- `PrepFirstS.exists_tail_subset` without the lower bound on `S'`. -/
theorem PrepFirstS.exists_tail {S : Set Q} {l : L} {op : Op Q} {R : List (L × Op Q)}
    (h : PrepFirstS S ((l, op) :: R)) : ∃ S', PrepFirstS S' R ∧
      (∀ q ∈ op.supp, q ∈ S ∨ op = .prep q) ∧ ∀ q, q ∈ S' → q ∉ S → op = .prep q :=
  let ⟨S', h1, h2, h3, _⟩ := h.exists_tail_subset
  ⟨S', h1, h2, h3⟩

variable [DecidableEq Q]

/-- **The waits on unprepared qubits become preparations** (`T`: the qubits already prepared).
On a qubit that is not yet prepared a wait does nothing that can be seen later
(`CSSTower.run_fixP`), and neither does a preparation. -/
def fixP (T : Finset Q) : List (L × Op Q) → List (L × Op Q)
  | [] => []
  | x :: P =>
    match x.2 with
    | .prep q => x :: fixP (insert q T) P
    | .wait q => if q ∈ T then x :: fixP T P else (x.1, .prep q) :: fixP (insert q T) P
    | _ => x :: fixP T P

theorem map_fst_fixP (T : Finset Q) (P : List (L × Op Q)) :
    (fixP T P).map Prod.fst = P.map Prod.fst := by
  induction P generalizing T with
  | nil => rfl
  | cons x P ih =>
    obtain ⟨l, op⟩ := x
    cases op with
    | prep q => simp [fixP, ih]
    | cnot a b h => simp [fixP, ih]
    | meas q => simp [fixP, ih]
    | wait q =>
      simp only [fixP]
      split_ifs <;> simp [ih]

theorem prepFirstS_fixP {S : Set Q} {T : Finset Q} (hST : S ⊆ ↑T) {P : List (L × Op Q)}
    (hP : PrepFirst S P) : PrepFirstS (↑T) (fixP T P) := by
  induction P generalizing S T with
  | nil => trivial
  | cons x P ih =>
    obtain ⟨l, op⟩ := x
    cases op with
    | prep q =>
      simp only [fixP, PrepFirstS]
      rw [← Finset.coe_insert]
      exact ih (by rw [Finset.coe_insert]; exact Set.insert_subset_insert hST) hP
    | cnot a b h => exact ⟨hST hP.1, hST hP.2.1, ih hST hP.2.2⟩
    | meas q => exact ⟨hST hP.1, ih hST hP.2⟩
    | wait q =>
      simp only [fixP]
      split_ifs with hq
      · exact ⟨hq, ih hST hP⟩
      · simp only [PrepFirstS]
        rw [← Finset.coe_insert]
        exact ih (hST.trans (by simp)) hP

variable [DecidableEq L]

/-- **The waits on unprepared qubits are invisible**: from states that agree on the record and
on the prepared qubits `S`, a `PrepFirst` program and its fixed version write the same record. -/
theorem run_fixP (β : L → Bool) (F : L → PF) (ω : L → Bool) {S : Set Q} {T : Finset Q}
    (hST : S ⊆ ↑T) {P : List (L × Op Q)} (hP : PrepFirst S P) (s s' : PSt Q L) (hr : s.r = s'.r)
    (hv : ∀ q ∈ S, s.v q = s'.v q) : (run β (fixP T P) F ω s).r = (run β P F ω s').r := by
  induction P generalizing S T s s' with
  | nil => exact hr
  | cons x P ih =>
    obtain ⟨l, op⟩ := x
    cases op with
    | prep q =>
      simp only [fixP, run_cons]
      refine ih (S := insert q S) (by rw [Finset.coe_insert]; exact Set.insert_subset_insert hST)
        hP _ _ (by simp [step, hr]) fun q' hq' => ?_
      simp only [step]
      by_cases h : q' = q
      · subst h; simp
      · rw [Function.update_of_ne h, Function.update_of_ne h]
        exact hv q' (Set.mem_of_mem_insert_of_ne hq' h)
    | cnot a c h =>
      obtain ⟨ha, hc, hP⟩ := hP
      simp only [fixP, run_cons]
      refine ih hST hP _ _ ?_ fun q' hq' => ?_
      · simp only [step]
        split_ifs <;> exact hr
      · simp only [step]
        have ha' := hv a ha
        have hc' := hv c hc
        split_ifs <;> simp only [Function.update_apply] <;> split_ifs <;> simp_all
    | meas q =>
      obtain ⟨hq, hP⟩ := hP
      simp only [fixP, run_cons]
      have hq' := hv q hq
      refine ih hST hP _ _ ?_ fun q' hq'' => ?_
      · simp only [step]
        split_ifs
        · exact hr
        · rw [hr, hq']
      · simp only [step]
        split_ifs <;> simp only [Function.update_apply] <;> split_ifs <;> simp_all
    | wait q =>
      simp only [fixP]
      split_ifs with hqT
      · simp only [run_cons]
        refine ih hST hP _ _ hr fun q' hq' => ?_
        simp only [step, Function.update_apply]
        split_ifs with h
        · subst h; rw [hv q' hq']
        · exact hv q' hq'
      · simp only [run_cons]
        have hqS : q ∉ S := fun h => hqT (hST h)
        refine ih (hST.trans (by simp)) hP _ _ (by simp [step, hr]) fun q' hq' => ?_
        have hne : q' ≠ q := fun h => hqS (h ▸ hq')
        simp only [step]
        rw [Function.update_of_ne hne, Function.update_of_ne hne]
        exact hv q' hq'

end Fix

/-! ### `FT(C)` prepares its qubits before using them -/

section FTPrep

variable {B L' : Type}

/-- The seven qubits of the block `d`. -/
def blkS (d : B) : Set (B × Fin 7) :=
  {y | y.1 = d}

theorem pLabels_map {α : Type} (f : PLoc → α) :
    pLabels.map f = encLabels.map (fun e => f (Sum.inl (0, e))) ++
      (encLabels.map (fun e => f (Sum.inl (1, e))) ++
        (encLabels.map (fun e => f (Sum.inl (2, e))) ++
          ((cmpLabels 0).map f ++ (cmpLabels 1).map f))) := by
  simp [pLabels, List.map_append, List.map_map, Function.comp_def]

theorem encLabels_map {α : Type} (f : EncLoc → α) :
    encLabels.map f = (List.finRange 7).map (fun i => f (Sum.inl i)) ++
      (List.finRange 9).map (fun j => f (Sum.inr j)) := by
  simp [encLabels, List.map_append, List.map_map, Function.comp_def]

theorem cmpLabels_map {α : Type} (j : Fin 2) (f : PLoc → α) :
    (cmpLabels j).map f = (List.finRange 7).map (fun i => f (Sum.inr (j, false, i))) ++
      (List.finRange 7).map (fun i => f (Sum.inr (j, true, i))) := by
  simp [cmpLabels, List.map_append, List.map_map, Function.comp_def]

theorem hLabels_map {α : Type} (f : HLoc → α) :
    hLabels.map f = pLabels.map (fun p => f (Sum.inl p)) ++
      ((List.finRange 7).map (fun i => f (Sum.inr (false, i))) ++
        (List.finRange 7).map (fun i => f (Sum.inr (true, i)))) := by
  simp [hLabels, List.map_append, List.map_map, Function.comp_def]

/-- An encoder of `P0` prepares its copy, then acts on it. -/
theorem pf_enc (blk : Fin 3 → B) (hblk : Function.Injective blk) (lab : PLoc → L') (c : Fin 3)
    (S : Set (B × Fin 7)) :
    PrepFirst S (encLabels.map fun e => (lab (Sum.inl (c, e)), pOp blk hblk (Sum.inl (c, e)))) ∧
      blkS (blk c) ⊆
        prepSet (encLabels.map fun e => (lab (Sum.inl (c, e)), pOp blk hblk (Sum.inl (c, e)))) := by
  rw [encLabels_map]
  have hU : blkS (blk c) ⊆ prepSet ((List.finRange 7).map fun i =>
      (lab (Sum.inl (c, Sum.inl i)), pOp blk hblk (Sum.inl (c, Sum.inl i)))) := by
    rintro ⟨b, i⟩ (rfl : b = blk c)
    exact ⟨_, List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩⟩
  refine ⟨PrepFirst.append' (PrepFirst.of_forall fun x hx => ?_) hU
    (PrepFirst.of_forall fun x hx => ?_), hU.trans prepSet_append_left⟩
  · obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
    trivial
  · obtain ⟨j, -, rfl⟩ := List.mem_map.mp hx
    exact ⟨Or.inr rfl, Or.inr rfl⟩

/-- **The preparation gadget `P0` prepares its three copies before using them.** -/
theorem pf_pOp (blk : Fin 3 → B) (hblk : Function.Injective blk) (lab : PLoc → L')
    (S : Set (B × Fin 7)) :
    PrepFirst S (pLabels.map fun p => (lab p, pOp blk hblk p)) ∧
      ∀ c, blkS (blk c) ⊆ prepSet (pLabels.map fun p => (lab p, pOp blk hblk p)) := by
  rw [pLabels_map]
  obtain ⟨h0, u0⟩ := pf_enc blk hblk lab 0 S
  obtain ⟨h1, u1⟩ := pf_enc blk hblk lab 1 (S ∪ blkS (blk 0))
  obtain ⟨h2, u2⟩ := pf_enc blk hblk lab 2 (S ∪ blkS (blk 0) ∪ blkS (blk 1))
  have hC : PrepFirst (S ∪ blkS (blk 0) ∪ blkS (blk 1) ∪ blkS (blk 2))
      ((cmpLabels 0).map (fun p => (lab p, pOp blk hblk p)) ++
        (cmpLabels 1).map (fun p => (lab p, pOp blk hblk p))) := by
    refine PrepFirst.of_forall fun x hx => ?_
    rw [List.mem_append, cmpLabels_map, cmpLabels_map] at hx
    have hm : ∀ (c : Fin 3) (i : Fin 7),
        (blk c, i) ∈ S ∪ blkS (blk 0) ∪ blkS (blk 1) ∪ blkS (blk 2) := by
      intro c i
      fin_cases c
      · exact Or.inl (Or.inl (Or.inr rfl))
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr rfl
    rcases hx with hx | hx <;> rcases List.mem_append.mp hx with hx | hx <;>
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
    · exact ⟨hm 0 i, hm _ i⟩
    · exact hm _ i
    · exact ⟨hm 0 i, hm _ i⟩
    · exact hm _ i
  refine ⟨h0.append' u0 (h1.append' u1 (h2.append' u2 hC)), fun c => ?_⟩
  fin_cases c
  · exact u0.trans prepSet_append_left
  · exact u1.trans (prepSet_append_left.trans prepSet_append_right)
  · exact u2.trans (prepSet_append_left.trans (prepSet_append_right.trans prepSet_append_right))

/-- **The coupling gadget** acts on its data block `d` and on the ancilla it prepares. -/
theorem pf_hOp (d : B) (blk : Fin 3 → B) (hblk : Function.Injective blk) (hd : ∀ c, d ≠ blk c)
    (lab : HLoc → L') {S : Set (B × Fin 7)} (hS : blkS d ⊆ S) :
    PrepFirst S (gProg lab (hOp d blk hblk hd)) := by
  rw [gProg, hLabels_map]
  obtain ⟨hP, hU⟩ := pf_pOp blk hblk (fun p => lab (Sum.inl p)) S
  refine hP.append' (hU 0) (PrepFirst.of_forall fun x hx => ?_)
  rcases List.mem_append.mp hx with hx | hx <;> obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
  · exact ⟨Or.inl (hS rfl), Or.inr rfl⟩
  · exact Or.inr rfl

end FTPrep

section FTProg

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] {P : List (L × Op Q)}

/-- The data blocks of the qubits `S` in `FT(C)`. -/
def dataS (P : List (L × Op Q)) (S : Set Q) : Set (FQ P) :=
  {y | ∃ q ∈ S, y.1 = Sum.inl q}

theorem blkS_subset_dataS {S : Set Q} {q : Q} (hq : q ∈ S) :
    blkS (Sum.inl q : BN Q L (Lnk P)) ⊆ dataS P S :=
  fun _ hy => ⟨q, hq, hy⟩

/-- **The gadget of a location acts on prepared qubits**, if the data blocks it acts on (when
it is not a preparation) are prepared. -/
theorem pf_gad (l : L) (op : Op Q) {T : Set (FQ P)}
    (hT : ∀ q ∈ op.supp, (∀ q', op ≠ .prep q') → blkS (Sum.inl q : BN Q L (Lnk P)) ⊆ T) :
    PrepFirst T (gProg (gs P l) (gadOp l op)) := by
  cases op with
  | prep q =>
    rw [gProg, hLabels_map]
    refine PrepFirst.append (pf_pOp (prepBlk q l) (prepBlk_injective q l)
      (fun p => gs P l (Sum.inl p)) T).1 (PrepFirst.of_forall fun x hx => ?_)
    rcases List.mem_append.mp hx with hx | hx <;> obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx <;>
      trivial
  | cnot a c h =>
    have ha := hT a (by simp [Op.supp]) (fun _ he => by cases he)
    have hc := hT c (by simp [Op.supp]) (fun _ he => by cases he)
    rw [gProg, hLabels_map]
    refine PrepFirst.of_forall fun x hx => ?_
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨p, -, rfl⟩ := List.mem_map.mp hx
      trivial
    · rcases List.mem_append.mp hx with hx | hx <;> obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
      · exact ⟨ha rfl, hc rfl⟩
      · trivial
  | meas q =>
    exact pf_hOp _ (gb l) (gb_injective l) (fun c h => by simp [gb] at h) _
      (hT q (by simp [Op.supp]) fun _ he => by cases he)
  | wait q =>
    rw [gProg, hLabels_map]
    refine PrepFirst.of_forall fun x hx => ?_
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨p, -, rfl⟩ := List.mem_map.mp hx
      trivial
    · rcases List.mem_append.mp hx with hx | hx <;> obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx <;>
        trivial

/-- The preparation gadget of `q` prepares the data block of `q`. -/
theorem blkS_subset_prepSet_gad (l : L) (q : Q) :
    blkS (Sum.inl q : BN Q L (Lnk P)) ⊆ prepSet (gProg (gs P l) (gadOp l (.prep q))) := by
  rw [gProg, hLabels_map]
  exact ((pf_pOp (prepBlk q l) (prepBlk_injective q l) (fun p => gs P l (Sum.inl p)) ∅).2 0).trans
    prepSet_append_left

/-- **The EC gadgets act on their (prepared) data blocks and on the ancillas they prepare.** -/
theorem pf_ecs (l : L) (qs : List Q) {T : Set (FQ P)}
    (hT : ∀ q ∈ qs, blkS (Sum.inl q : BN Q L (Lnk P)) ⊆ T) : PrepFirst T (ecsOf P l qs) := by
  refine PrepFirst.flatMap fun q hq => ?_
  split_ifs with h
  · exact (pf_hOp _ _ _ _ _ (hT q hq)).append (pf_hOp _ _ _ _ _ ((hT q hq).trans
      Set.subset_union_left))
  · trivial

/-- **`FT(C)` acts on prepared qubits only**, if every location of `C` (waits included) acts on
prepared qubits. -/
theorem prepFirst_flatMap_blockProg (R : List (L × Op Q)) (S : Set Q) (hR : PrepFirstS S R) :
    PrepFirst (dataS P S) (R.flatMap (blockProg P)) := by
  induction R generalizing S with
  | nil => trivial
  | cons x R ih =>
    obtain ⟨l, op⟩ := x
    rw [List.flatMap_cons, blockProg, List.append_assoc]
    cases op with
    | prep q =>
      refine PrepFirst.append' (pf_gad l _ fun _ _ hne => absurd rfl (hne q))
        (blkS_subset_prepSet_gad l q) (PrepFirst.append
          (pf_ecs l _ fun q' hq' => ?_) (((ih _ hR).mono fun y hy => ?_).mono
            Set.subset_union_left))
      · simp only [Op.supp, List.mem_singleton] at hq'
        subst hq'
        exact Set.subset_union_right
      · obtain ⟨q', hq', hy⟩ := hy
        rcases hq' with rfl | hq'
        · exact Or.inr hy
        · exact Or.inl ⟨q', hq', hy⟩
    | cnot a c h =>
      obtain ⟨ha, hc, hR⟩ := hR
      have hsub : ∀ q' ∈ (Op.cnot a c h).supp,
          blkS (Sum.inl q' : BN Q L (Lnk P)) ⊆ dataS P S := by
        intro q' hq'
        simp only [Op.supp, List.mem_cons, List.not_mem_nil, or_false] at hq'
        rcases hq' with rfl | rfl
        · exact blkS_subset_dataS ha
        · exact blkS_subset_dataS hc
      exact (pf_gad l _ fun q' hq' _ => hsub q' hq').append
        ((pf_ecs l _ fun q' hq' => (hsub q' hq').trans Set.subset_union_left).append
          ((ih S hR).mono (Set.subset_union_left.trans Set.subset_union_left)))
    | meas q =>
      obtain ⟨hq, hR⟩ := hR
      have hsub : ∀ q' ∈ (Op.meas q).supp, blkS (Sum.inl q' : BN Q L (Lnk P)) ⊆ dataS P S := by
        intro q' hq'
        simp only [Op.supp, List.mem_singleton] at hq'
        subst hq'
        exact blkS_subset_dataS hq
      exact (pf_gad l _ fun q' hq' _ => hsub q' hq').append
        ((pf_ecs l _ fun q' hq' => (hsub q' hq').trans Set.subset_union_left).append
          ((ih S hR).mono (Set.subset_union_left.trans Set.subset_union_left)))
    | wait q =>
      obtain ⟨hq, hR⟩ := hR
      have hsub : ∀ q' ∈ (Op.wait q).supp, blkS (Sum.inl q' : BN Q L (Lnk P)) ⊆ dataS P S := by
        intro q' hq'
        simp only [Op.supp, List.mem_singleton] at hq'
        subst hq'
        exact blkS_subset_dataS hq
      exact (pf_gad l _ fun q' hq' _ => hsub q' hq').append
        ((pf_ecs l _ fun q' hq' => (hsub q' hq').trans Set.subset_union_left).append
          ((ih S hR).mono (Set.subset_union_left.trans Set.subset_union_left)))

theorem prepFirst_ftProg (hP : PrepFirstS ∅ P) : PrepFirst ∅ (ftProg P) :=
  (prepFirst_flatMap_blockProg P ∅ hP).mono fun _ hy => by
    obtain ⟨_, hq, -⟩ := hy
    exact hq.elim

end FTProg

/-! ### The quantum tower -/

section QTower

variable {Out : Type}

/-- **`C` with its waits on unprepared qubits turned into preparations**: the same labels,
bases and readout, and the same outcomes (`CSSTower.outcome_fixC`). -/
def fixC (D : Circuit Out) : Circuit Out where
  Q := D.Q
  L := D.L
  prog := fixP ∅ D.prog
  nodup := by rw [map_fst_fixP]; exact D.nodup
  complete := fun l => by rw [map_fst_fixP]; exact D.complete l
  basis := D.basis
  readout := D.readout

/-- **Turning the waits on unprepared qubits into preparations changes no outcome.** -/
theorem outcome_fixC (D : Circuit Out) (hD : PrepFirst ∅ D.prog) :
    (fixC D).outcome = D.outcome := by
  funext F ω
  have hx : ((fixC D).xRun F ω).r = (D.xRun F ω).r :=
    run_fixP D.basis _ ω (S := ∅) (T := ∅) (by simp) hD 0 0 rfl (by simp)
  have hz : ((fixC D).zRun F ω).r = (D.zRun F ω).r :=
    run_fixP (fun l => !D.basis l) _ ω (S := ∅) (T := ∅) (by simp) hD 0 0 rfl (by simp)
  change D.readout (fun l => if D.basis l then ((fixC D).zRun F ω).r l
      else ((fixC D).xRun F ω).r l) = D.readout (fun l => if D.basis l then (D.zRun F ω).r l
      else (D.xRun F ω).r l)
  rw [hx, hz]

theorem prepFirstS_fixC (D : Circuit Out) (hD : PrepFirst ∅ D.prog) :
    PrepFirstS ∅ (fixC D).prog := by
  have h := prepFirstS_fixP (L := D.L) (S := ∅) (T := ∅) (by simp) hD
  rwa [Finset.coe_empty] at h

/-- **The quantum tower** (Gottesman, Definition 14.9, with the idle qubits prepared): `C_0 = C`
and `C_{k+1} = FT(C_k')`, where `C_k'` is `C_k` with its waits on unprepared qubits turned into
preparations (`CSSTower.fixC`), which changes no outcome. Every level acts on prepared qubits only
(`CSSTower.prepFirst_towerQ`), so that its two-bit semantics is the Born rule. -/
noncomputable def towerQ (C : Circuit Out) : ℕ → Circuit Out
  | 0 => C
  | k + 1 => ft false (fixC (towerQ C k))

@[simp]
theorem towerQ_zero (C : Circuit Out) : towerQ C 0 = C := rfl

/-- **Every level of the quantum tower acts on prepared qubits only**, if `C` does. -/
theorem prepFirst_towerQ (C : Circuit Out) (hC : PrepFirst ∅ C.prog) :
    ∀ k, PrepFirst ∅ (towerQ C k).prog
  | 0 => hC
  | k + 1 => prepFirst_ftProg (prepFirstS_fixC _ (prepFirst_towerQ C hC k))

/-- **The overhead of the quantum tower**: at most `450 ^ l` times the locations of `C`. -/
theorem card_towerQ_le (C : Circuit Out) (l : ℕ) :
    Fintype.card (towerQ C l).L ≤ 450 ^ l * Fintype.card C.L :=
  card_loc_le_pow_mul (Loc := fun k => (towerQ C k).L)
    (fun k => card_ft_le false (fixC (towerQ C k))) l

variable [Fintype Out] [DecidableEq Out]

/-- **Level reduction for the quantum tower**: `FT(D')` and `D` form a `LevelReduction`, with the
bad locations and malignant sets of `CSSTower.levelReduction` for `D'` (`D'` and `D` have the same
outcomes). -/
noncomputable def levelReductionQ (D : Circuit Out) (hD : PrepFirst ∅ D.prog) :
    LevelReduction (noisy (ft false (fixC D))) (noisy D) where
  bad := (levelReduction false (fixC D)).bad
  malignant := (levelReduction false (fixC D)).malignant
  sim r := by
    obtain ⟨r', h⟩ := (levelReduction false (fixC D)).sim r
    refine ⟨r', ?_⟩
    rw [← h]
    change lawOf (D.outcome r'.val) = lawOf ((fixC D).outcome r'.val)
    rw [outcome_fixC D hD]
    rfl
  exists_disjoint_witness := (levelReduction false (fixC D)).exists_disjoint_witness

variable {I : Type} [Fintype I]

/-- The threshold theorem for the quantum tower, in the two-bit semantics. -/
theorem towerQ_statDist_le (C : Circuit Out) (hC : PrepFirst ∅ C.prog) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p ≤ towerThreshold) (l : ℕ) (ν : AdvNoise (noisy (towerQ C l)) I)
    (hν : ∀ L, ν.rate L ≤ p) :
    totalVariationDistance ν.out (noisy C).ideal ≤
      Fintype.card C.L * (towerThreshold * (p / towerThreshold) ^ (2 ^ l)) :=
  tvDist_le_thresholdRate_pow_of_exRecs (Loc := fun k => (towerQ C k).L) (A := 810)
    (fun k => noisy (towerQ C k))
    (fun k => levelReductionQ (towerQ C k) (prepFirst_towerQ C hC k)) one_ne_zero (by norm_num)
    (fun k j => (wir (fixC (towerQ C k)).nodup).exRec (Le := Bool × HLoc) (Lg := fun _ => HLoc) j
      fun _ => false)
    (fun _ _ => subset_rfl) (fun k j => card_exRec_le (fixC (towerQ C k)) j _) hp0 hp l ν hν

/-- **The quantum noisy circuit** of `C`: a realization confined to the fault path `Φ` is a
fixed Pauli fault at every location of `Φ`; its outcome distribution is the Born-rule outcome
distribution of the quantum circuit with these faults on `|0…0⟩` (`Circuit.bornLaw`), and the
ideal outcome distribution is the Born rule of the ideal quantum circuit. -/
noncomputable def qnoisy (C : Circuit Out) : NoisyCircuit C.L Out where
  Real Φ := {F : C.L → Fault // ∀ l, l ∉ Φ → F l = 0}
  out F := C.bornLaw F.val
  ideal := C.bornLaw 0
  isProbDist_out _ := C.isProbDist_bornLaw _
  isProbDist_ideal := C.isProbDist_bornLaw _
  out_empty F := by
    have : F.val = 0 := funext fun l => F.property l (Finset.notMem_empty l)
    change C.bornLaw F.val = _
    rw [this]

theorem qnoisy_out (C : Circuit Out) {Φ : Finset C.L} (F : (qnoisy C).Real Φ) :
    (qnoisy C).out F = C.bornLaw F.val := rfl

theorem qnoisy_ideal (C : Circuit Out) : (qnoisy C).ideal = C.bornLaw 0 := rfl

/-- The adversarial noise on the quantum circuit, seen on the two-bit model. -/
def advNoiseOfQ {C : Circuit Out} (ν : AdvNoise (qnoisy C) I) : AdvNoise (noisy C) I where
  w := ν.w
  w_nonneg := ν.w_nonneg
  w_sum := ν.w_sum
  path := ν.path
  real := ν.real
  rate := ν.rate
  sum_superset_le := ν.sum_superset_le

theorem advNoiseOfQ_out {C : Circuit Out} (hC : PrepFirst ∅ C.prog)
    (ν : AdvNoise (qnoisy C) I) : (advNoiseOfQ ν).out = ν.out := by
  funext x
  simp only [AdvNoise.out, advNoiseOfQ, qnoisy_out, C.bornLaw_eq_lawOf hC]
  rfl

/-- **Theorem 14.7 for quantum CSS circuits and the Steane code, unconditionally**. Let `C` be a
CSS circuit with `T` locations whose `CNOT`s and measurements act on prepared qubits, and
`0 ≤ p ≤ p_th = 1 / 327645`. Under every adversarial local stochastic noise of rate at most `p`
(Pauli faults) on the level `l` of the quantum tower of `C`, the Born-rule outcome distribution of
the noisy quantum circuit is within `T * p_th * (p / p_th) ^ (2 ^ l)` of the Born-rule outcome
distribution of the ideal quantum circuit `C` (both on `|0…0⟩`). No hypothesis on the levels. -/
theorem towerQ_born_statDist_le (C : Circuit Out) (hC : PrepFirst ∅ C.prog) {p : ℝ}
    (hp0 : 0 ≤ p) (hp : p ≤ towerThreshold) (l : ℕ) (ν : AdvNoise (qnoisy (towerQ C l)) I)
    (hν : ∀ L, ν.rate L ≤ p) :
    totalVariationDistance ν.out (qnoisy C).ideal ≤
      Fintype.card C.L * (towerThreshold * (p / towerThreshold) ^ (2 ^ l)) := by
  rw [← advNoiseOfQ_out (prepFirst_towerQ C hC l) ν, qnoisy_ideal, C.bornLaw_zero hC]
  exact towerQ_statDist_le C hC hp0 hp l (advNoiseOfQ ν) hν

/-- **Theorem 10.4 for quantum CSS circuits and the Steane code, unconditionally**: every rate
below `p_th = 1 / 327645` is tolerated by the quantum tower, in the Born-rule semantics. -/
theorem towerQ_born_toleratesRate (C : Circuit Out) (hC : PrepFirst ∅ C.prog) {p : ℝ}
    (hp0 : 0 ≤ p) (hp : p < towerThreshold) :
    ToleratesRate (Loc := fun k => (towerQ C k).L) I (fun k => qnoisy (towerQ C k)) p := by
  have h := toleratesRate_of_lt_thresholdRate (Loc := fun k => (towerQ C k).L) (A := 810) (I := I)
    (fun k => noisy (towerQ C k))
    (fun k => levelReductionQ (towerQ C k) (prepFirst_towerQ C hC k)) one_ne_zero (by norm_num)
    (fun k j => (wir (fixC (towerQ C k)).nodup).exRec (Le := Bool × HLoc) (Lg := fun _ => HLoc) j
      fun _ => false)
    (fun _ _ => subset_rfl) (fun k j => card_exRec_le (fixC (towerQ C k)) j _) hp0 hp
  intro ε hε
  obtain ⟨l₀, hl₀⟩ := h ε hε
  refine ⟨l₀, fun l hl ν hν => ?_⟩
  have := hl₀ l hl (advNoiseOfQ ν) hν
  rw [advNoiseOfQ_out (prepFirst_towerQ C hC l)] at this
  change totalVariationDistance ν.out (qnoisy C).ideal ≤ ε
  rwa [qnoisy_ideal, C.bornLaw_zero hC]

/-- The Bell circuit prepares its qubits before using them. -/
theorem prepFirst_bell : PrepFirst ∅ bell.prog := by
  simp [PrepFirst]

/-- **The quantum Bell circuit under the tower**: for `p ≤ 1 / 327645`, the Born-rule outcome
distribution of the level `l` of the quantum tower of the Bell circuit (`|+⟩`, `|0⟩`, `CNOT`, two
`Z` measurements), under every adversarial local stochastic Pauli noise of rate `p`, gives
`(0, 0)` and `(1, 1)` probability `1 / 2` each, up to `5 * (1 / 327645) * (327645 p) ^ (2 ^ l)`
in statistical distance. -/
theorem bell_towerQ_born (p : ℝ) (hp0 : 0 ≤ p) (hp : p ≤ 1 / 327645) (l : ℕ)
    (ν : AdvNoise (qnoisy (towerQ bell l)) I) (hν : ∀ L, ν.rate L ≤ p) :
    totalVariationDistance ν.out (fun x : Bool × Bool => if x.1 = x.2 then 1 / 2 else 0) ≤
      5 * (1 / 327645 * (327645 * p) ^ (2 ^ l)) := by
  have h := towerQ_born_statDist_le bell prepFirst_bell hp0 (towerThreshold_eq ▸ hp) l ν hν
  rw [qnoisy_ideal, bell.bornLaw_zero prepFirst_bell, bell_ideal, towerThreshold_eq,
    show Fintype.card bell.L = 5 from rfl, Nat.cast_ofNat] at h
  convert h using 3
  ring

end QTower

end CSSTower
