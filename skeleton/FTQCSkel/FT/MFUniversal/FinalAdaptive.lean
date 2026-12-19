/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.MFUniversal.FinalWord
import FTQCLean.FT.Universal.CrFinal
/-!
# Adaptive words as circuits without measurement (Section 15.3.1)

Gottesman, Section 15.3.1 (pp. 286–291): a measurement becomes a copy of the qubit onto a
classical bit, the classical processing a reversible circuit on bits, and a gate chosen by
the processing a gate controlled by a bit.

An adaptive word (`CRec.ALetter`: gates `H`, `T`, `T†`, `CNOT`; measurements into record
slots; phase gates applied when a function of the records is true) is written here as a
Clifford+`T` circuit without measurement (`HilbertMB.MFGad.CTSpec`) on the qubits of the
word, one bit for every record slot and one scratch bit:

* a measurement of `q` into the slot `s` is the reset of the bit `s` and the copy of `q`
  onto it;
* a phase gate on `q` controlled by the function `f` of the records is the reversible gate
  adding `f` to the scratch bit (acting on the scratch bit and the bits `f` depends on), the
  phase gate on `q` controlled by the scratch bit, and the same reversible gate again.

The outcome distribution of the circuit is the outcome law of the adaptive word.

## Main definitions

* `MFGad.DepOn`, `MFGad.readSet`: the record slots a function of the records depends on.
* `MFGad.AW`, `MFGad.xorPerm`, `MFGad.alLocs`, `MFGad.awCT`: the circuit of an adaptive word.
* `MFGad.alFan`, `MFGad.aiFan`: the number of slots read by a letter, by an instruction.

## Main statements

* `MFGad.ideal_awCT`: the circuit has the outcome law of the adaptive word.
* `MFGad.card_supp_awCT_le`: its locations act on at most `max 2 (d + 1)` wires when every
  controlled phase gate reads at most `d` record slots.
* `MFGad.alFan_cword_le`: the compiled word of an ideal adaptive circuit reads at most as
  many slots as the circuit.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 15.3.1 (pp. 286–291), Definition 10.1.
-/

open Finset Matrix

namespace HilbertMB

open HilbertStrip SteaneCh Wire MagicRealize CRec MemTower.FProg CSSTower

namespace MFGad

/-! ### The record slots read by a function -/

section Reads

variable {R α : Type}

/-- **The function `f` of the records depends on the slots of `D` only.** -/
def DepOn (f : (R → F2) → α) (D : Finset R) : Prop :=
  ∀ ρ ρ' : R → F2, (∀ s ∈ D, ρ s = ρ' s) → f ρ = f ρ'

/-- Every function of the records depends on all slots. -/
theorem depOn_univ [Fintype R] (f : (R → F2) → α) : DepOn f univ :=
  fun _ _ h => congrArg f (funext fun s => h s (mem_univ s))

variable [Finite R]

open scoped Classical in
/-- A set of slots of least cardinality on which `f` depends. -/
theorem exists_min_depOn (f : (R → F2) → α) :
    ∃ D : Finset R, DepOn f D ∧ ∀ D', DepOn f D' → D.card ≤ D'.card := by
  have := Fintype.ofFinite R
  obtain ⟨D, hD, hmin⟩ := Finset.exists_min_image (univ.filter (DepOn f)) Finset.card
    ⟨univ, mem_filter.2 ⟨mem_univ _, depOn_univ f⟩⟩
  exact ⟨D, (mem_filter.1 hD).2, fun D' h' => hmin D' (mem_filter.2 ⟨mem_univ _, h'⟩)⟩

/-- **The slots read by a function of the records**: a set of slots of least cardinality on
which the function depends. -/
noncomputable def readSet (f : (R → F2) → α) : Finset R :=
  (exists_min_depOn f).choose

/-- A function of the records depends on the slots it reads. -/
theorem depOn_readSet (f : (R → F2) → α) : DepOn f (readSet f) :=
  (exists_min_depOn f).choose_spec.1

/-- The slots read are at most as many as any set of slots the function depends on. -/
theorem card_readSet_le {f : (R → F2) → α} {D : Finset R} (h : DepOn f D) :
    (readSet f).card ≤ D.card :=
  (exists_min_depOn f).choose_spec.2 D h

/-- A function of a function of the records reads at most as many slots. -/
theorem card_readSet_comp_le {β : Type} (f : (R → F2) → α) (g : α → β) :
    (readSet fun ρ => g (f ρ)).card ≤ (readSet f).card :=
  card_readSet_le fun ρ ρ' h => congrArg g (depOn_readSet f ρ ρ' h)

end Reads

/-! ### The wires and the gate adding a function of the records to the scratch bit -/

/-- **The wires of the circuit of an adaptive word**: the qubits `Q`, one bit for every
record slot of `R` and one scratch bit. -/
abbrev AW (Q R : Type) : Type := Q ⊕ (R ⊕ Unit)

variable {Q R : Type}

/-- The bit of the record slot `s`. -/
def recBit (s : R) : AW Q R := Sum.inr (Sum.inl s)

/-- The scratch bit. -/
def scrBit : AW Q R := Sum.inr (Sum.inr ())

/-- The bits of the record slots, as an embedding. -/
def recEmb : R ↪ AW Q R :=
  ⟨recBit, fun _ _ h => Sum.inl_injective (Sum.inr_injective h)⟩

/-- The wires that are bits: the record slots and the scratch bit. -/
def awBit : AW Q R → Bool :=
  Sum.elim (fun _ => false) fun _ => true

variable [DecidableEq Q] [DecidableEq R] [Fintype R]

/-- **The bits of the gate of a function `f` of the records**: the scratch bit and the bits
of the slots read by `f`. -/
noncomputable def xorSet (f : (R → F2) → Bool) : Finset (AW Q R) :=
  insert scrBit ((readSet f).map recEmb)

/-- The gate of `f` on the values of its bits: `f` of the records is added to the scratch
bit. -/
noncomputable def xorFun (f : (R → F2) → Bool) (s : Lab (xorSet (Q := Q) f)) :
    Lab (xorSet (Q := Q) f) :=
  ⟨fun w => if w = scrBit then s.val scrBit + bf (f fun r => s.val (recBit r)) else s.val w,
    fun w hw => by
      have hne : w ≠ scrBit := fun h => hw (h ▸ mem_insert_self _ _)
      exact (ite_eq_right hne).trans (s.property w hw)⟩

/-- The value of a bit after the gate of `f`. -/
theorem xorFun_val (f : (R → F2) → Bool) (s : Lab (xorSet (Q := Q) f)) (w : AW Q R) :
    (xorFun f s).val w =
      if w = scrBit then s.val scrBit + bf (f fun r => s.val (recBit r)) else s.val w :=
  rfl

/-- Adding `f` of the records to the scratch bit twice changes nothing. -/
theorem xorFun_involutive (f : (R → F2) → Bool) :
    Function.Involutive (xorFun (Q := Q) f) := by
  intro s
  refine Subtype.ext (funext fun w => ?_)
  have hne : ∀ r : R, (recBit r : AW Q R) ≠ scrBit := fun r h => by
    simp [recBit, scrBit] at h
  have hrec : ∀ r : R, (xorFun (Q := Q) f s).val (recBit r) = s.val (recBit r) := fun r => by
    rw [xorFun_val, ite_eq_right (hne r)]
  rw [xorFun_val]
  by_cases hw : w = scrBit
  · subst hw
    rw [ite_eq_left rfl, funext hrec, xorFun_val, ite_eq_left rfl, add_assoc,
      CharTwo.add_self_eq_zero, add_zero]
  · rw [ite_eq_right hw, xorFun_val, ite_eq_right hw]

/-- **The reversible gate adding the function `f` of the records to the scratch bit.** -/
noncomputable def xorPerm (f : (R → F2) → Bool) : Equiv.Perm (Lab (xorSet (Q := Q) f)) :=
  (xorFun_involutive f).toPerm

/-! ### The circuit of an adaptive word -/

/-- **The locations of a letter of an adaptive word**: those of a gate; the reset of the bit
of the slot and the copy of the qubit onto it for a measurement; for a phase gate controlled
by the function `f` of the records, the gate adding `f` to the scratch bit, the phase gate
controlled by the scratch bit, and the gate adding `f` again. -/
noncomputable def alLocs : ALetter Q R → List (CTLoc (AW Q R))
  | .gate a => rgLocs (rmap Function.Embedding.inl a)
  | .meas q s => [CTLoc.cl (WLoc.reset (recBit s)), CTLoc.cl (WLoc.copy (Sum.inl q) (recBit s))]
  | .sc q f => [CTLoc.cl (WLoc.bgate (xorSet f) (xorPerm f)),
      CTLoc.cl (WLoc.cphase (some scrBit) (Sum.inl q) 1),
      CTLoc.cl (WLoc.bgate (xorSet f) (xorPerm f))]

/-- **The number of record slots read by a letter**: those read by the function of a
controlled phase gate. -/
noncomputable def alFan : ALetter Q R → ℕ
  | .sc _ f => (readSet f).card
  | _ => 0

variable {k : ℕ}

/-- The locations of an adaptive word: those of its letters, in order. -/
noncomputable def awLocs (g : Fin k → ALetter Q R) : List (CTLoc (AW Q R)) :=
  (List.finRange k).flatMap fun i => alLocs (g i)

variable [Fintype Q]

-- SKEL unit=g15.me_adapt size=M route=rgLocs_ok for a gate; the bits of xorSet are bits
/-- The locations of a letter are well typed. -/
theorem alLocs_ok (a : ALetter Q R) {l : CTLoc (AW Q R)} (hl : l ∈ alLocs a) :
    l.Ok awBit := by
  sorry

omit [Fintype Q] in
-- SKEL unit=g15.me_adapt size=M route=a copy is the second location of a measurement
/-- Every copy of the circuit of an adaptive word writes onto a bit reset by the location
before it. -/
theorem awLocs_fresh (g : Fin k → ALetter Q R) (j : Fin ((awLocs g).length + 2))
    (q c : AW Q R) (h : kindOf (awLocs g) j = CTLoc.cl (WLoc.copy q c)) :
    ∃ i : Fin ((awLocs g).length + 2), i.val < j.val ∧
      kindOf (awLocs g) i = CTLoc.cl (WLoc.reset c) ∧
      ∀ l : Fin ((awLocs g).length + 2), i.val < l.val → l.val < j.val →
        c ∉ (kindOf (awLocs g) l).supp := by
  sorry

/-- **The circuit without measurement of an adaptive word** (Gottesman, Section 15.3.1): the
wires are the qubits of the word, the bits of the record slots and the scratch bit, started
in `|0…0⟩`; the locations are those of the letters, followed by two waits of no qubit; at the
end every wire is read, and `rd` is applied to the values of the qubits and of the bits of
the record slots. -/
noncomputable def awCT {Out : Type} (g : Fin k → ALetter Q R)
    (rd : (Q → F2) → (R → F2) → Out) : CTSpec (AW Q R) (awLocs g).length Out where
  bit := awBit
  kind := kindOf (awLocs g)
  ok j := by
    rcases kindOf_mem_or (awLocs g) j with h | h
    · obtain ⟨i, -, hi⟩ := List.mem_flatMap.1 h
      exact alLocs_ok (g i) hi
    · rw [h]
      exact idle_empty_ok _
  fresh := awLocs_fresh g
  input σ := if σ = 0 then 1 else 0
  input_norm := by
    simp [dotProduct, Pi.star_apply]
  read σ := rd (fun q => σ (Sum.inl q)) fun s => σ (recBit s)

-- SKEL unit=g15.me_adapt size=S route=gates ≤ 2 (card_supp_rgLocs_le); xorSet has card ≤ d + 1
/-- **The locations of the circuit of an adaptive word act on at most `max 2 (d + 1)`
wires**, when every controlled phase gate of the word reads at most `d` record slots. -/
theorem card_supp_awCT_le {Out : Type} (g : Fin k → ALetter Q R)
    (rd : (Q → F2) → (R → F2) → Out) {d : ℕ} (hd : ∀ i, alFan (g i) ≤ d)
    (j : Fin ((awLocs g).length + 2)) : ((awCT g rd).supp j).card ≤ max 2 (d + 1) := by
  sorry

-- SKEL unit=g15.me_adapt size=L route=induction on the letters: state = mixture over records
/-- **The ideal state of the circuit of an adaptive word**: after all locations, the
probability of the configuration `σ` of the wires is `‖Ψ ρ x‖²` for the branch `Ψ` of the
word (`CRec.brRun`) with the records `ρ` and the qubits `x` read off `σ`, when the scratch bit
of `σ` is `0`, and zero otherwise. Every record slot is written by at most one
measurement. -/
theorem idealState_awCT {Out : Type} (g : Fin k → ALetter Q R) (hg : SlotsInj g)
    (rd : (Q → F2) → (R → F2) → Out) (σ : AW Q R → F2) :
    ((awCT g rd).circuit.idealState ((awLocs g).length + 2) σ σ).re =
      if σ scrBit = 0 then
        ‖brRun (wordB g) (fun s => σ (recBit s)) (fun q => σ (Sum.inl q))‖ ^ 2
      else 0 := by
  sorry

-- SKEL unit=g15.me_adapt size=M route=idealState_awCT; sum over σ = sum over (x, ρ, scratch)
/-- **The circuit of an adaptive word has the outcome law of the word** (Gottesman,
Section 15.3.1): if every record slot is written by at most one measurement, the ideal
outcome distribution of the circuit without measurement, with exact gates `T`, is the law of
the final measurement of every qubit and of the records of the adaptive word. -/
theorem ideal_awCT {Out : Type} [DecidableEq Out] (g : Fin k → ALetter Q R)
    (hg : SlotsInj g) (rd : (Q → F2) → (R → F2) → Out) :
    (awCT g rd).circuit.ideal = awLaw g rd := by
  sorry

/-! ### Ideal adaptive circuits -/

section Circuit

variable {K : Type} {κ A : K → Type} [∀ k, Fintype (κ k)] [∀ k, Fintype (A k)]
  [∀ k, DecidableEq (A k)] [∀ k, Nonempty (κ k)] {ι : Type} [DecidableEq ι]

/-- **The number of record slots read by an instruction of an ideal adaptive circuit**:
those read by the function choosing the parameter of a gate. -/
noncomputable def aiFan : AInstr κ A ι R → ℕ
  | .gate _ _ f => (readSet f).card
  | .meas _ _ => 0

omit [DecidableEq R] in
-- SKEL unit=g15.me_adapt size=M route=letters of iword: loads read decide (f ρ = a); comp_le
/-- **The compiled word of an ideal adaptive circuit reads at most as many record slots as
the circuit**: if the gate of every instruction is chosen by a function of at most `d`
slots, every controlled phase gate of the compiled word reads at most `d` slots. -/
theorem alFan_cword_le (c : ACircuit κ A ι R) (w : ∀ k, List (RGate (κ k ⊕ A k))) {d : ℕ}
    (hd : ∀ a ∈ c.layers.flatten, aiFan a ≤ d) (i : Fin (cword c w).length) :
    alFan ((cword c w).get i) ≤ d := by
  sorry

end Circuit

end MFGad

end HilbertMB
