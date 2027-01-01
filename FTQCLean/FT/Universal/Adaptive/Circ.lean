/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Universal.Adaptive.Word
import FTQCLean.FT.Universal.Program.PlainComp

/-!
# The circuit with feed-forward of an adaptive word

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Definition 10.1 (item 5),
Theorem 10.4 (L8775) and Section 14.7.2.

An adaptive word becomes a circuit with causal feed-forward, as a plain word does
(`MagicRealize.circ`): one ancilla and three locations per letter. A gate is its gadget
(`RGate.ops`). The measurement of `q` into a slot is the `Z` measurement location of `q`,
followed by two waits on the ancilla. The controlled phase gate `S` on `q` is a wait on `q`
whose phase flag is the function of the records, the record of a slot being read from the
measurement location of the letter writing it, if that letter comes earlier in the word. The
flags are causal for the rank `3 i + j` of `MagicRealize.rkL`. The records are classical
memory of the program: a measurement location writes its record cell, and nothing else touches
it.

The labels, the qubits of every location and the ranks are those of the circuit of the shapes
of the letters, so the preparations, the input waits, the magic register, the schedules and
the size bounds of plain words carry over.

## Main definitions

* `CRec.acircR`: the circuit of an adaptive word, with the readout `rd`.
* `CRec.apcirc`, `CRec.accirc`, `CRec.amag`: with its preparations, its input waits and its
  magic register, as `CDist.pcirc`, `CDist.ccirc`, `CDist.cmag`.
* `CRec.awCirc`: the composite with factories of depth `r`, as `FProg.wordCirc`.
-/

open Finset

namespace CRec

open CSSTower HTower STower ATower MTower MInj DistillTower MagicRealize CDist
  HilbertMB.MemTower.FProg

variable {ι R : Type} {k : ℕ}

namespace ALetter

/-- **The three locations of the gadget of a letter** with the ancilla `i`: the gadget of a gate;
the `Z` measurement of `q` and two waits on the ancilla; a wait on `q` (the controlled phase gate)
and two waits on the ancilla. -/
def ops {α : Type} (i : α) : ALetter ι R → Fin 3 → Op (ι ⊕ α)
  | gate a => a.ops i
  | meas q _ => ![.meas (.inl q), .wait (.inr i), .wait (.inr i)]
  | sc q _ => ![.wait (.inl q), .wait (.inr i), .wait (.inr i)]

/-- Whether the letter is a Hadamard gate. -/
def isHad : ALetter ι R → Bool
  | gate a => a.isHad
  | _ => false

/-- Whether the letter is `T†`. -/
def isTdg : ALetter ι R → Bool
  | gate a => a.isTdg
  | _ => false

/-- **The phase flag of the location `j` of the gadget**, with the outcome `b` of the
measurement of the gadget and the records `ρ` before the letter: the feed-forward of an
injection on its last location; `f ρ` on the location of a controlled phase gate. -/
def flag (j : Fin 3) (b : Bool) (ρ : R → F2) : ALetter ι R → Bool
  | gate a => j == 2 && a.ff b
  | meas _ _ => false
  | sc _ f => j == 0 && f ρ

end ALetter

variable (g : Fin k → ALetter ι R)

/-- The locations of the gadgets of the letters. -/
def progA : List ((Fin k × Fin 3 ⊕ ι) × Op (ι ⊕ Fin k)) :=
  (List.finRange k ×ˢ List.finRange 3).map fun p => (.inl p, (g p.1).ops p.1 p.2)

/-- The Hadamard flags: the first location of the gadget of a Hadamard gate. -/
def hadA : Fin k × Fin 3 ⊕ ι → Bool
  | .inl (i, j) => (g i).isHad && j == 0
  | .inr _ => false

/-- **The records before the letter `i`** read from the record `r` of the circuit: the outcome
of a measurement letter is the record of its first location. -/
def recA [DecidableEq R] (i : Fin k) (r : Fin k × Fin 3 ⊕ ι → Bool) : R → F2 :=
  recU g i fun j => r (.inl (j, 0))

/-- **The phase flags on the record `r`**: the feed-forward of the injections and the controlled
phase gates. -/
def phA [DecidableEq R] (r : Fin k × Fin 3 ⊕ ι → Bool) : Fin k × Fin 3 ⊕ ι → Bool
  | .inl (i, j) => (g i).flag j (r (.inl (i, 1))) (recA g i r)
  | .inr _ => false

/-- The dagger flags: the correction of a `T†` injection is `S†`. -/
def dgA : Fin k × Fin 3 ⊕ ι → Bool
  | .inl (i, j) => j == 2 && (g i).isTdg
  | .inr _ => false

/-- The labels of the gadgets of an adaptive word are those of the gadgets of its shapes. -/
theorem map_fst_progA : (progA g).map Prod.fst = (progG (sh g)).map Prod.fst := by
  rw [map_fst_progG]
  simp [progA, Function.comp_def]

/-- Distinct locations have distinct labels. -/
theorem nodup_progA [Fintype ι] : ((progA g ++ progM).map Prod.fst).Nodup := by
  rw [List.map_append, map_fst_progA, ← List.map_append]
  exact nodup_prog (sh g)

/-- Every label is the label of a location. -/
theorem complete_progA [Fintype ι] (l : Fin k × Fin 3 ⊕ ι) :
    l ∈ (progA g ++ progM).map Prod.fst := by
  rw [List.map_append, map_fst_progA, ← List.map_append]
  exact complete_prog (sh g) l

/-- The locations are sorted by rank. -/
theorem sorted_progA [Fintype ι] :
    (progA g ++ progM).Pairwise fun (x y : (Fin k × Fin 3 ⊕ ι) × Op (ι ⊕ Fin k)) =>
      rkL x.1 ≤ rkL y.1 := by
  have h : ((progG (sh g) ++ progM).map Prod.fst).Pairwise
      fun (a b : Fin k × Fin 3 ⊕ ι) => rkL a ≤ rkL b :=
    List.pairwise_map.mpr (sorted_prog (sh g))
  rw [List.map_append, ← map_fst_progA, ← List.map_append] at h
  exact (List.pairwise_map (f := Prod.fst)
    (R := fun (a b : Fin k × Fin 3 ⊕ ι) => rkL a ≤ rkL b)).mp h

/-- **The flags are causal**: the phase flag of a location reads only records of locations of
smaller rank. -/
theorem causal_flagsA [DecidableEq R] (r r' : Fin k × Fin 3 ⊕ ι → Bool) (s : Fin k × Fin 3 ⊕ ι)
    (h : ∀ j, rkL j < rkL s → r j = r' j) : hadA g s = hadA g s ∧ phA g r s = phA g r' s := by
  refine ⟨rfl, ?_⟩
  rcases s with ⟨i, j⟩ | q
  · have hrec : recA g i r = recA g i r' := by
      funext s
      simp only [recA, recU]
      congr 1
      refine decide_eq_decide.mpr (exists_congr fun j' => and_congr_right fun hj' => ?_)
      have hlt := Fin.lt_def.mp hj'
      rw [h (.inl (j', 0)) (by simp only [rkL]; omega)]
    simp only [phA, hrec]
    cases g i with
    | gate a =>
      simp only [ALetter.flag]
      by_cases hj : j = 2
      · subst hj
        rw [h (.inl (i, 1)) (by simp [rkL])]
      · have : (j == 2) = false := by simpa using hj
        simp [this]
    | meas q s => rfl
    | sc q f => rfl
  · rfl

variable [Fintype ι] [DecidableEq ι] [DecidableEq R]

/-- **The circuit with feed-forward of an adaptive word**: the register `ι` and one ancilla per
letter; the gadgets of the letters; the `Z` measurement of the register at the end. The outcome
is the readout `rd` of the final measurement and of the records written by the measurement
letters. -/
noncomputable def acircR {Out : Type} (rd : (ι → F2) → (R → F2) → Out) : FCircuit Out where
  C :=
    { Q := ι ⊕ Fin k
      L := Fin k × Fin 3 ⊕ ι
      prog := progA g ++ progM
      nodup := nodup_progA g
      complete := complete_progA g
      basis := fun _ => false
      readout := fun r => rd (fun q => F2.ofBool (r (.inr q))) (recAllU g fun j => r (.inl (j, 0)))
      had := hadA g
      ph := phA g 0
      dg := dgA g }
  had _ := hadA g
  ph := phA g
  rk := rkL
  causal :=
    { sorted := sorted_progA g
      flags := causal_flagsA g }

variable {Out : Type} (rd : (ι → F2) → (R → F2) → Out)

/-- **The circuit with its qubits prepared**: `|0⟩` on the register and on the ancillas of the
letters that are not injections, then `acircR g rd`. -/
noncomputable def apcirc : FCircuit Out := withPre (acircR g rd) (prepPre (pQ (sh g)))

/-- **The consumer of an adaptive word**: `apcirc g rd` with an input wait on every magic qubit,
the ancilla of every `T` and `T†` letter. -/
noncomputable def accirc : FCircuit Out := withWaits (apcirc g rd) (tQ (sh g))

/-- **Every gate acts on a magic qubit or on a prepared qubit.** -/
theorem apcirc_pf (κ : (apcirc g rd).C.L → Bool) :
    PrepFirstH (fun l => (apcirc g rd).had κ l || (apcirc g rd).ph κ l)
      (Set.range (tQ (sh g))) (apcirc g rd).C.prog := by
  have e : (apcirc g rd).C.prog = (prepPre (pQ (sh g))).prog.map (fun x => (Sum.inl x.1, x.2)) ++
      (acircR g rd).C.prog.map (fun x => (Sum.inr x.1, x.2)) := rfl
  have hu : Set.range (tQ (sh g)) ∪ prepSet ((prepPre (pQ (sh g))).prog.map
      (fun x => ((Sum.inl x.1 : (prepPre (pQ (sh g))).Lp ⊕ (acircR g rd).C.L), x.2))) =
        Set.univ := by
    refine Set.eq_univ_of_forall fun q => ?_
    have hp : ∀ x : ι ⊕ CIdx (sh g), pQ (sh g) x ∈ prepSet ((prepPre (pQ (sh g))).prog.map
        (fun x => ((Sum.inl x.1 : (prepPre (pQ (sh g))).Lp ⊕ (acircR g rd).C.L), x.2))) :=
      fun x => ⟨Sum.inl x, List.mem_map.mpr ⟨(x, .prep (pQ (sh g) x)),
        List.mem_map.mpr ⟨x, Finset.mem_toList.mpr (Finset.mem_univ x), rfl⟩, rfl⟩⟩
    rcases q with j | i
    · exact Or.inr (hp (.inl j))
    · by_cases hi : (sh g i).isT = true
      · exact Or.inl ⟨⟨i, hi⟩, rfl⟩
      · exact Or.inr (hp (.inr ⟨i, hi⟩))
  rw [e]
  refine PrepFirstH.append (prepFirstH_preps _ fun x hx => ?_) ?_
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp hy
    exact ⟨_, rfl⟩
  · exact (prepFirstH_univ _ _).mono fun q _ => Set.eq_univ_iff_forall.mp hu q

/-- **The magic register of an adaptive word**: the ancillas of its injections, each with an
input wait. -/
noncomputable def amag : MagicIn (accirc g rd) (TIdx (sh g)) :=
  MagicIn.ofWaits (apcirc g rd) (tQ_injective (sh g)) (apcirc_pf g rd)

/-- **The circuit of an adaptive word is covered by the translation**: `Z` basis everywhere,
Hadamard flags independent of the records, no phase flag on a Hadamard gate. -/
theorem plain_acircR : Plain (acircR g rd) where
  basis _ := rfl
  had _ _ := rfl
  excl κ l h := by
    rcases l with ⟨i, j⟩ | q
    · change ((g i).isHad && j == 0) = true at h
      change (g i).flag j (κ (.inl (i, 1))) (recA g i κ) = false
      obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
      obtain rfl : j = 0 := by simpa using h2
      cases hg : g i with
      | gate a => rfl
      | meas q s => rfl
      | sc q f => simp [hg, ALetter.isHad] at h1
    · rfl

/-- The consumer of an adaptive word is covered by the translation. -/
theorem plain_accirc : Plain (accirc g rd) :=
  plain_withWaits (A := apcirc g rd) _
    (plain_withPre (A := acircR g rd) (prepPre (pQ (sh g))) (fun _ => rfl) (plain_acircR g rd))

/-- **The circuit with feed-forward of an adaptive word** with `r` rounds of distillation: the
consumer with a factory of depth `r` on every magic qubit, as `FProg.wordCirc`. -/
noncomputable abbrev awCirc (r : ℕ) : FCircuit Out :=
  comp (accirc g rd) (amag g rd) (Fac.depth r)

/-- The circuit of an adaptive word with its factories is covered by the translation. -/
theorem plain_awCirc (r : ℕ) : Plain (awCirc g rd r) :=
  plain_comp _ _ _ (plain_accirc g rd) (fac_excl_depth r)

end CRec
