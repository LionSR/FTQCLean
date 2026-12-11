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
  -- SKEL unit=g15.mfu_fanin_synth size=M route=indicator of each value of D by AND chains, XOR
  sorry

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
