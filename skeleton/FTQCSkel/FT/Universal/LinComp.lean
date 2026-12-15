/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Universal.Program
import FTQCSkel.FT.Universal.LinCons
import FTQCSkel.FT.Universal.LinFac

/-!
# A parallel schedule of the composite of a consumer with its factories

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 14.7.2 (distilled
magic states feeding the `T` gates) and Theorem 10.4 (size `O(T polylog (T / ε))`, wait
locations included, Definition 10.1).

The composite `DistillTower.comp A M F` lists one factory per magic qubit and then the
consumer. Here the factory of the magic qubit `r` runs at the steps `o r + θF`, just in time:
it takes `D` steps and its output is the magic qubit `M.ι r`, which the consumer touches only
in the `E` steps from `o r + D`. The factories and the consumer act on their own qubits except
for the magic qubits and read only their own records, so this is a valid schedule; each magic
qubit waits at most `D + E` steps. For a word in time steps the factories have depth `r`,
`D = 245 r`, `E = 3`, and the factory of the gate `i` starts at the step `3 σ i`.

## Main definitions

* `FProg.compTime`: the steps of the composite.
* `FProg.wordLabTime`: the steps of the circuit with feed-forward of a word in time steps.

## Main statements

* `FProg.opSched_comp`, `FProg.sum_opSpan_comp_le`: the composite.
* `FProg.opSched_wordLabTime`, `FProg.sum_opSpan_wordLabTime_le`: the word.
-/

open Finset

namespace HilbertMB

namespace MemTower

namespace FProg

open CSSTower MTower MInj DistillTower MagicRealize CDist

section Comp

variable {Out Rm : Type} [Fintype Rm] [DecidableEq Rm]

/-- **The steps of the composite**: the factory of the magic qubit `r` from the step `o r`, the
consumer at its own steps. -/
def compTime (A : FCircuit Out) (F : Fac) (θA : A.C.L → ℕ) (θF : F.L → ℕ) (o : Rm → ℕ) :
    (Rm × F.L) ⊕ A.C.L → ℕ :=
  Sum.elim (fun rl => o rl.1 + θF rl.2) θA

-- SKEL unit=g10.lin_comp size=M route=compProg = flatMap over finRange (card Rm) of facBlk ++
--   consBlk; List.pairwise_append, pairwise_flatMap. One factory: hF along gr r (injective,
--   supp of Op.map = image), flags compPh on inl (r, l) = F.ph on the records of factory r.
--   Two factories r ≠ r': gr r q ∈ {inl (M.ι r), inr (r, q)} (M.inj), flags read their own
--   records. Consumer: hA along Sum.inl, compPh on inr = A.ph ∘ (· ∘ inr). Factory (r, l)
--   before consumer y: they share a qubit only if y acts on M.ι r = gr r F.out, then
--   o r + θF l < o r + D ≤ θA y (hD, hw); PhIndep across the two kinds holds always (compPh)
/-- **The schedule of the composite is valid** when the factories finish before the consumer
touches their magic qubits. -/
theorem opSched_comp (A : FCircuit Out) (M : MagicIn A Rm) (F : Fac) {θA : A.C.L → ℕ}
    {θF : F.L → ℕ} {o : Rm → ℕ} {D : ℕ} (hA : OpSched A.ph θA A.C.prog)
    (hF : OpSched F.ph θF F.prog) (hD : ∀ l, θF l < D)
    (hw : ∀ r, ∀ x ∈ A.C.prog, M.ι r ∈ x.2.supp → o r + D ≤ θA x.1) :
    OpSched (comp A M F).ph (compTime A F θA θF o) (comp A M F).C.prog := by
  sorry

-- SKEL unit=g10.lin_comp size=M route=Fintype.sum_sum_type over A.C.Q ⊕ (Rm × F.Q). inl q, q
--   not a magic qubit: only consumer locations, the span of q in A. inl (M.ι r): consumer
--   locations in [o r + D, o r + D + E) (hw, hE) and those of factory r on F.out in
--   [o r, o r + D) (hD): span ≤ D + E (Finset.sup_le). inr (r, q): q ≠ F.out gives the span of
--   q in F (steps shifted by o r), q = F.out no location (gr r F.out = inl). Sum over
--   M.ι-images ≤ card Rm (D + E) (M.inj, sum over the range)
/-- **The spans of the composite**: those of the consumer and, per magic qubit, those of the
factory plus the window `D + E` of the magic qubit. -/
theorem sum_opSpan_comp_le (A : FCircuit Out) (M : MagicIn A Rm) (F : Fac) {θA : A.C.L → ℕ}
    {θF : F.L → ℕ} {o : Rm → ℕ} {D E : ℕ} (hD : ∀ l, θF l < D)
    (hw : ∀ r, ∀ x ∈ A.C.prog, M.ι r ∈ x.2.supp → o r + D ≤ θA x.1)
    (hE : ∀ r, ∀ x ∈ A.C.prog, M.ι r ∈ x.2.supp → θA x.1 < o r + D + E) :
    ∑ q, opSpan (compTime A F θA θF o) (comp A M F).C.prog q ≤
      ∑ q, opSpan θA A.C.prog q + Fintype.card Rm * (∑ q, opSpan θF F.prog q + D + E) := by
  sorry

end Comp

section Word

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **The steps of the circuit with feed-forward of a word in time steps** with `r` rounds of
distillation: the consumer from the step `245 r`, the factory of the `T` gate `i` from the step
`3 σ i`, finishing when the consumer reads its output. -/
noncomputable def wordLabTime (gl : List (RGate ι)) (σ : Fin gl.length → ℕ) (r : ℕ) :
    (wordCirc gl r).C.L → ℕ :=
  compTime (ccirc gl.get) (Fac.depth r) (consTime gl.get σ (245 * r)) (facTime r)
    fun i => 3 * σ i.val

/-- **The schedule of the circuit of a word in time steps is valid.** -/
theorem opSched_wordLabTime {gl : List (RGate ι)} {σ : Fin gl.length → ℕ}
    (hσ : WSched gl.get σ) (r : ℕ) :
    OpSched (wordCirc gl r).ph (wordLabTime gl σ r) (wordCirc gl r).C.prog := by
  refine opSched_comp (ccirc gl.get) (cmag gl.get) (Fac.depth r) (opSched_consTime hσ _)
    (opSched_facTime r) (facTime_lt r) fun i x hx hq => ?_
  have := (consTime_tQ (B := 245 * r) (σ := σ) i hx hq).1
  omega

/-- **The spans of the circuit of a word in time steps**: linear in the spans of the word, the
number of qubits and the number of gates times `15 ^ r`. -/
theorem sum_opSpan_wordLabTime_le (gl : List (RGate ι)) (σ : Fin gl.length → ℕ) (r : ℕ) :
    ∑ q, opSpan (wordLabTime gl σ r) (wordCirc gl r).C.prog q ≤
      3 * ∑ j, wspan gl.get σ j + 4 * Fintype.card ι + 3 * gl.length +
        gl.length * (750 * 15 ^ r + 245 * r + 3) := by
  have h1 := sum_opSpan_comp_le (ccirc gl.get) (cmag gl.get) (Fac.depth r)
    (θA := consTime gl.get σ (245 * r)) (o := fun i => 3 * σ i.val) (E := 3) (facTime_lt r)
    (fun i x hx hq => by have := (consTime_tQ (B := 245 * r) (σ := σ) i hx hq).1; omega)
    (fun i x hx hq => by have := (consTime_tQ (B := 245 * r) (σ := σ) i hx hq).2; omega)
  have h2 := sum_opSpan_consTime_le gl.get σ (245 * r)
  have h3 := sum_opSpan_facTime_le r
  have h5 : Fintype.card (TIdx gl.get) *
      (∑ q, opSpan (facTime r) (Fac.depth r).prog q + 245 * r + 3) ≤
        gl.length * (750 * 15 ^ r + 245 * r + 3) :=
    Nat.mul_le_mul (card_TIdx_le gl.get) (by omega)
  exact h1.trans (Nat.add_le_add h2 h5)

end Word

end FProg

end MemTower

end HilbertMB
