/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.Universal.CrCirc
import FTQCLean.FT.Universal.LinComp

/-!
# The schedule of the circuit of an adaptive word

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Definition 10.1 (time steps,
a wait location on every idle qubit, measurements at any time, classical control of later
gates), Theorem 10.4 (L8775) and Section 14.7.2.

The consumer of an adaptive word has the labels and the qubits of the consumer of the plain word
of its shapes (`CDist.ccirc`), so it runs at the steps `consTime` of that word (`LinCons`) and
has the same spans. Only the condition on the phase flags of a schedule is new: a controlled
phase gate reads the records of the measurement letters before it, which run at earlier steps
in an adaptive word in time steps (`CRec.AWSched`). With the factories (`LinComp`) this is the
schedule of the circuit of an adaptive word with `r` rounds of distillation.

## Main definitions

* `CRec.aconsProg`: the program of the consumer, written out.
* `CRec.awLabTime`: the steps of the circuit of an adaptive word in time steps.

## Main statements

* `CRec.opSched_aconsTime`, `CRec.sum_opSpan_aconsTime_le`: the consumer.
* `CRec.opSched_awLabTime`, `CRec.sum_opSpan_awLabTime_le`: the circuit with its factories.
-/

open Finset

namespace CRec

open CSSTower HTower STower ATower MTower MInj DistillTower MagicRealize CDist
  HilbertMB.MemTower.FProg

variable {ι R : Type} {k : ℕ}

/-- **The qubits of a location of the gadget of a letter are those of its shape.** -/
theorem supp_ops_shape {α : Type} (i : α) (G : ALetter ι R) (j : Fin 3) :
    (G.ops i j).supp = (G.shape.ops i j).supp := by
  cases G <;> fin_cases j <;> rfl

variable [Fintype ι] [DecidableEq ι] [DecidableEq R] (g : Fin k → ALetter ι R)
  {Out : Type} (rd : (ι → F2) → (R → F2) → Out)

/-- **The program of the consumer of an adaptive word**, written out: the input waits, the
preparations, the gadgets in the order of the letters and the final measurements. -/
noncomputable def aconsProg :
    List ((TIdx (sh g) ⊕ ((ι ⊕ CIdx (sh g)) ⊕ (Fin k × Fin 3 ⊕ ι))) × Op (ι ⊕ Fin k)) :=
  (univ : Finset (TIdx (sh g))).toList.map (fun r => (.inl r, .wait (tQ (sh g) r))) ++
    ((univ : Finset (ι ⊕ CIdx (sh g))).toList.map
        (fun p => (.inr (.inl p), .prep (pQ (sh g) p))) ++
      ((List.finRange k ×ˢ List.finRange 3).map
          (fun p => (.inr (.inr (.inl p)), (g p.1).ops p.1 p.2)) ++
        (univ : Finset ι).toList.map (fun q => (.inr (.inr (.inr q)), .meas (.inl q)))))

/-- **The program of the consumer of an adaptive word**, written out. -/
theorem prog_accirc : (accirc g rd).C.prog = aconsProg g := by
  simp [accirc, apcirc, withWaits, withPre, waitPre, prepPre, acircR, progA, progM, aconsProg,
    Function.comp_def]

omit [DecidableEq ι] [DecidableEq R] in
/-- **The consumer of an adaptive word has the labels and the qubits of the consumer of its
shapes**, location by location. -/
theorem map_supp_aconsProg :
    (aconsProg g).map (fun x => (x.1, x.2.supp)) =
      (consProg (sh g)).map (fun x => (x.1, x.2.supp)) := by
  simp [aconsProg, consProg, supp_ops_shape, sh]

-- SKEL unit=g10.cr_sched size=M route=as LinCons.opSched_consProg (the disjointness of qubits
--   transfers through map_supp_aconsProg); for PhIndep: the flag of the location (i, j) reads
--   r (i, 1) for a gate and the records r (j', 0) of the measurement letters j' < i for a
--   controlled phase gate (j = 0), so the only pairs of distinct letters to check are a
--   measurement letter i before a controlled phase gate j, at the steps 3 σ i + 1 < 3 σ j + 1
--   by the second clause of AWSched
/-- **The schedule of the consumer of an adaptive word in time steps is valid**: the steps of the
consumer of the plain word of its shapes, from the step `B`. -/
theorem opSched_aconsTime {σ : Fin k → ℕ} (hσ : AWSched g σ) (B : ℕ) :
    OpSched (accirc g rd).ph (consTime (sh g) σ B) (accirc g rd).C.prog := by
  sorry

-- SKEL unit=g10.cr_sched size=S route=prog_accirc; transport x along map_supp_aconsProg to a
--   location of consProg with the same label and qubits; LinCons.consTime_tQ_of_mem
/-- **The window of a magic state** of the consumer of an adaptive word: the locations on the
magic qubit of the letter `i` are at the steps `B + 3 σ i`, `+ 1`, `+ 2`. -/
theorem aconsTime_tQ {σ : Fin k → ℕ} {B : ℕ} (i : TIdx (sh g))
    {x : (accirc g rd).C.L × Op (accirc g rd).C.Q} (hx : x ∈ (accirc g rd).C.prog)
    (hq : tQ (sh g) i ∈ x.2.supp) :
    B + 3 * σ i.val ≤ consTime (sh g) σ B x.1 ∧ consTime (sh g) σ B x.1 < B + 3 * σ i.val + 3 := by
  sorry

-- SKEL unit=g10.cr_sched size=S route=the span of a qubit depends only on the labels and the
--   qubits of the locations (labelsOn through List.map (fun x => (x.1, x.2.supp))):
--   prog_accirc, map_supp_aconsProg, LinCons.sum_opSpan_consProg_le
/-- **The spans of the consumer of an adaptive word**: three times the spans of the word of its
shapes, four per qubit and three per letter. -/
theorem sum_opSpan_aconsTime_le (σ : Fin k → ℕ) (B : ℕ) :
    ∑ q, opSpan (consTime (sh g) σ B) (accirc g rd).C.prog q ≤
      3 * ∑ j, wspan (sh g) σ j + 4 * Fintype.card ι + 3 * k := by
  sorry

/-- **The steps of the circuit of an adaptive word in time steps** with `r` rounds of
distillation: the consumer from the step `245 r`, the factory of the injection `i` from the step
`3 σ i`, as `FProg.wordLabTime`. -/
noncomputable def awLabTime (σ : Fin k → ℕ) (r : ℕ) : (awCirc g rd r).C.L → ℕ :=
  compTime (accirc g rd) (Fac.depth r) (consTime (sh g) σ (245 * r)) (facTime r)
    fun i => 3 * σ i.val

/-- **The schedule of the circuit of an adaptive word in time steps is valid.** -/
theorem opSched_awLabTime {σ : Fin k → ℕ} (hσ : AWSched g σ) (r : ℕ) :
    OpSched (awCirc g rd r).ph (awLabTime g rd σ r) (awCirc g rd r).C.prog := by
  refine opSched_comp (accirc g rd) (amag g rd) (Fac.depth r) (opSched_aconsTime g rd hσ _)
    (opSched_facTime r) (facTime_lt r) fun i x hx hq => ?_
  have := (aconsTime_tQ g rd (B := 245 * r) (σ := σ) i hx hq).1
  omega

/-- **The spans of the circuit of an adaptive word**: linear in the spans of the word of its
shapes, the number of qubits and the number of letters times `15 ^ r`. -/
theorem sum_opSpan_awLabTime_le (σ : Fin k → ℕ) (r : ℕ) :
    ∑ q, opSpan (awLabTime g rd σ r) (awCirc g rd r).C.prog q ≤
      3 * ∑ j, wspan (sh g) σ j + 4 * Fintype.card ι + 3 * k +
        k * (750 * 15 ^ r + 245 * r + 3) := by
  have h1 := sum_opSpan_comp_le (accirc g rd) (amag g rd) (Fac.depth r)
    (θA := consTime (sh g) σ (245 * r)) (o := fun i => 3 * σ i.val) (E := 3) (facTime_lt r)
    (fun i x hx hq => by have := (aconsTime_tQ g rd (B := 245 * r) (σ := σ) i hx hq).1; omega)
    (fun i x hx hq => by have := (aconsTime_tQ g rd (B := 245 * r) (σ := σ) i hx hq).2; omega)
  have h2 := sum_opSpan_aconsTime_le g rd σ (245 * r)
  have h3 := sum_opSpan_facTime_le r
  have h5 : Fintype.card (TIdx (sh g)) *
      (∑ q, opSpan (facTime r) (Fac.depth r).prog q + 245 * r + 3) ≤
        k * (750 * 15 ^ r + 245 * r + 3) :=
    Nat.mul_le_mul (card_TIdx_le (sh g)) (by omega)
  exact h1.trans (Nat.add_le_add h2 h5)

end CRec
