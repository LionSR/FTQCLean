/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Universal.Adaptive.Circ
import FTQCLean.FT.Universal.Schedule.LinComp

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

omit [DecidableEq ι] [DecidableEq R] in
/-- **A location of the consumer of an adaptive word** has the label and the qubits of a location
of the consumer of its shapes. -/
theorem exists_mem_consProg
    {x : (TIdx (sh g) ⊕ ((ι ⊕ CIdx (sh g)) ⊕ (Fin k × Fin 3 ⊕ ι))) × Op (ι ⊕ Fin k)}
    (hx : x ∈ aconsProg g) : ∃ y ∈ consProg (sh g), y.1 = x.1 ∧ y.2.supp = x.2.supp := by
  have h : (x.1, x.2.supp) ∈ (consProg (sh g)).map fun x => (x.1, x.2.supp) := by
    rw [← map_supp_aconsProg]
    exact List.mem_map_of_mem hx
  obtain ⟨y, hy, e⟩ := List.mem_map.mp h
  exact ⟨y, hy, (Prod.ext_iff.mp e).1, (Prod.ext_iff.mp e).2⟩

omit [Fintype ι] [DecidableEq ι] [DecidableEq R] in
/-- A letter writing a record slot is a measurement letter. -/
theorem isMeas_of_slot {G : ALetter ι R} {s : R} (h : G.slot = some s) : G.isMeas = true := by
  cases G <;> simp_all [ALetter.slot, ALetter.isMeas]

/-- **The flags of the consumer of an adaptive word read only records of locations of gadgets**:
of the same letter, or of a measurement letter before a controlled phase letter. -/
theorem phIndep_accirc {z l : (accirc g rd).C.L}
    (h : ∀ i jj i' jj', z = .inr (.inr (.inl (i', jj'))) → l = .inr (.inr (.inl (i, jj))) →
      i' ≠ i ∧ (i' < i → (g i').isMeas = true → (g i).isSc = false)) :
    PhIndep (accirc g rd).ph z l := by
  intro κ κ' hκ
  rcases l with r | p | ⟨i, jj⟩ | q
  · rfl
  · rfl
  · change (g i).flag jj (κ (.inr (.inr (.inl (i, 1))))) (recA g i fun l => κ (.inr (.inr l))) =
      (g i).flag jj (κ' (.inr (.inr (.inl (i, 1))))) (recA g i fun l => κ' (.inr (.inr l)))
    cases hg : g i with
    | gate a =>
      exact congrArg (fun b => jj == 2 && a.ff b) (hκ _ fun e => (h i jj i 1 e.symm rfl).1 rfl)
    | meas q s => rfl
    | sc q f =>
      have hrec : (recA g i fun l => κ (.inr (.inr l))) = recA g i fun l => κ' (.inr (.inr l)) := by
        funext s
        simp only [recA, recU]
        refine congrArg F2.ofBool (decide_eq_decide.mpr (exists_congr fun j' =>
          and_congr_right fun hj' => and_congr_right fun hs => ?_))
        refine iff_of_eq (congrArg (· = true) (hκ _ fun e => ?_))
        have := (h i jj j' 0 e.symm rfl).2 hj' (isMeas_of_slot hs)
        simp [hg, ALetter.isSc] at this
      simp only [ALetter.flag, hrec]
  · rfl

/-- **Two locations of the consumer of an adaptive word listed in the order of their ranks**, at
steps not in that order, do not read each other's records. -/
theorem phIndep_of_rk {σ : Fin k → ℕ} (hσ : AWSched g σ) (B : ℕ) {a b : (accirc g rd).C.L}
    (hrk : (accirc g rd).rk a ≤ (accirc g rd).rk b) (hne : a ≠ b)
    (hle : consTime (sh g) σ B b ≤ consTime (sh g) σ B a) :
    PhIndep (accirc g rd).ph a b ∧ PhIndep (accirc g rd).ph b a := by
  refine ⟨phIndep_accirc g rd fun i jj i' jj' ha hb => ?_,
    phIndep_accirc g rd fun i jj i' jj' hb ha => ?_⟩
  · subst ha hb
    change 3 * i'.val + jj'.val + 1 + 1 ≤ 3 * i.val + jj.val + 1 + 1 at hrk
    simp only [consTime] at hle
    have := jj.isLt
    have := jj'.isLt
    refine ⟨fun e => ?_, fun hlt => hσ.2 i' i hlt (by omega)⟩
    subst e
    obtain rfl : jj' = jj := Fin.ext (by omega)
    exact hne rfl
  · subst ha hb
    change 3 * i.val + jj.val + 1 + 1 ≤ 3 * i'.val + jj'.val + 1 + 1 at hrk
    simp only [consTime] at hle
    have := jj.isLt
    have := jj'.isLt
    refine ⟨fun e => ?_, fun hlt => absurd hrk (by rw [Fin.lt_def] at hlt; omega)⟩
    subst e
    obtain rfl : jj' = jj := Fin.ext (by omega)
    exact hne rfl

/-- **The schedule of the consumer of an adaptive word in time steps is valid**: the steps of the
consumer of the plain word of its shapes, from the step `B`. -/
theorem opSched_aconsTime {σ : Fin k → ℕ} (hσ : AWSched g σ) (B : ℕ) :
    OpSched (accirc g rd).ph (consTime (sh g) σ B) (accirc g rd).C.prog := by
  have h1 := opSched_consProg hσ.1 B
  unfold OpSched at h1
  have hd : ((aconsProg g).map fun x => (x.1, x.2.supp)).Pairwise fun x y =>
      consTime (sh g) σ B y.1 ≤ consTime (sh g) σ B x.1 → x.2.Disjoint y.2 := by
    rw [map_supp_aconsProg, List.pairwise_map]
    exact h1.imp fun h hle => (h hle).1
  rw [List.pairwise_map, ← prog_accirc g rd] at hd
  have hn : (accirc g rd).C.prog.Pairwise fun x y => x.1 ≠ y.1 :=
    List.pairwise_map.mp (accirc g rd).C.nodup
  exact (((accirc g rd).causal.sorted.and hn).and hd).imp fun ⟨⟨hrk, hne⟩, hdis⟩ hle =>
    ⟨hdis hle, phIndep_of_rk g rd hσ B hrk hne hle⟩

/-- **The window of a magic state** of the consumer of an adaptive word: the locations on the
magic qubit of the letter `i` are at the steps `B + 3 σ i`, `+ 1`, `+ 2`. -/
theorem aconsTime_tQ {σ : Fin k → ℕ} {B : ℕ} (i : TIdx (sh g))
    {x : (accirc g rd).C.L × Op (accirc g rd).C.Q} (hx : x ∈ (accirc g rd).C.prog)
    (hq : tQ (sh g) i ∈ x.2.supp) :
    B + 3 * σ i.val ≤ consTime (sh g) σ B x.1 ∧ consTime (sh g) σ B x.1 < B + 3 * σ i.val + 3 := by
  rw [prog_accirc] at hx
  obtain ⟨y, hy, e1, e2⟩ := exists_mem_consProg g hx
  have hq' : tQ (sh g) i ∈ y.2.supp := by
    rw [e2]
    exact hq
  have h := consTime_tQ_of_mem (σ := σ) (B := B) i hy hq'
  rw [e1] at h
  exact h

omit [Fintype ι] [DecidableEq ι] [DecidableEq R] in
/-- **The labels of the locations on a qubit** depend only on the labels and the qubits of the
locations. -/
theorem labelsOn_eq_of_map_supp {L Q : Type} [DecidableEq L] [DecidableEq Q]
    {P P' : List (L × Op Q)}
    (h : P.map (fun x => (x.1, x.2.supp)) = P'.map (fun x => (x.1, x.2.supp))) (q : Q) :
    labelsOn P q = labelsOn P' q := by
  have key : ∀ P : List (L × Op Q), (P.filter fun x => decide (q ∈ x.2.supp)).map Prod.fst =
      ((P.map fun x => (x.1, x.2.supp)).filter fun y => decide (q ∈ y.2)).map Prod.fst := by
    intro P
    rw [List.filter_map, List.map_map]
    rfl
  simp only [labelsOn, key P, key P', h]

omit [Fintype ι] [DecidableEq ι] [DecidableEq R] in
/-- **The span of a qubit** depends only on the labels and the qubits of the locations. -/
theorem opSpan_eq_of_map_supp {L Q : Type} [DecidableEq L] [DecidableEq Q] (θ : L → ℕ)
    {P P' : List (L × Op Q)}
    (h : P.map (fun x => (x.1, x.2.supp)) = P'.map (fun x => (x.1, x.2.supp))) (q : Q) :
    opSpan θ P q = opSpan θ P' q := by
  simp only [opSpan, labelsOn_eq_of_map_supp h]

/-- **The spans of the consumer of an adaptive word**: three times the spans of the word of its
shapes, four per qubit and three per letter. -/
theorem sum_opSpan_aconsTime_le (σ : Fin k → ℕ) (B : ℕ) :
    ∑ q, opSpan (consTime (sh g) σ B) (accirc g rd).C.prog q ≤
      3 * ∑ j, wspan (sh g) σ j + 4 * Fintype.card ι + 3 * k := by
  have hP : (accirc g rd).C.prog.map (fun x => (x.1, x.2.supp)) =
      (consProg (sh g)).map (fun x => (x.1, x.2.supp)) := by
    rw [prog_accirc]
    exact map_supp_aconsProg g
  exact le_of_eq_of_le (Finset.sum_congr rfl fun q _ => opSpan_eq_of_map_supp _ hP q)
    (sum_opSpan_consProg_le (sh g) σ B)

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
