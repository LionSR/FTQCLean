/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.CoherentNoise.Close

/-!
# Coherent faults on adaptive circuits whose outcome law does not depend on the record

Gottesman, Section 15.8.3, eqs. (15.97)-(15.104): the good part of the final state of computer and
bath has the ideal outcome distribution. In a circuit with classical control the outcomes recorded
during the run select the later gates, and the good part is a superposition over the records whose
coefficients are states of the bath. If the final readout has the same law `τ` after every record,
the good part has the outcome law `τ`, whatever the coefficients are.

This covers the circuits in which the recorded outcomes are used for corrections, as in gate
teleportation, and circuits with one noiseless run (`Kit.ACircuit.IsPure`). A circuit whose outcome
is itself, in part, a random outcome recorded during the run is not covered here; for a noise that
does not depend on the input see `QHam.statDist_le_of_inputs_of_dec`.

## Main definitions

* `Kit.ACircuit.HasOneLaw`: every superposition of noiseless runs has the outcome law `τ`.

## Main statements

* `Kit.ACircuit.hasOneLaw_of_idealVec`: the condition on the final states of the records.
* `Kit.ACircuit.IsPure.hasOneLaw`: circuits with one noiseless run.
* `Kit.ACircuit.HasOneLaw.cohClose`: the last step of the proof of Theorem 15.5.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3, eqs. (15.97)-(15.104).
-/

open Finset

namespace HilbertMB

open HilbertStrip Compile QHam QCoh CoherentTower NonMarkovianModel

namespace Kit

namespace ACircuit

universe w

variable {Lb : Type} [Fintype Lb] [DecidableEq Lb] {A : Alphabet Lb} {n : ℕ} {B M Out : Type}
  [Fintype B] [DecidableEq B] [DecidableEq Out]

/-- **One outcome law for all superpositions of the noiseless runs**: any two amplitude vectors
without faults have a Gram form on the readouts that is proportional to `τ`. -/
def HasOneLaw (C : ACircuit A n B M Out) (τ : Out → ℝ) : Prop :=
  ∀ ξ ∈ C.runSpan ∅, ∀ ξ' ∈ C.runSpan ∅, ∃ c : ℂ, ∀ o, gramQ C.readR ξ ξ' o = c * τ o

variable {C : ACircuit A n B M Out} {τ : Out → ℝ}

/-- **A circuit with one noiseless run** has one outcome law, the ideal one. -/
theorem IsPure.hasOneLaw [Finite Out] [Fintype M] [DecidableEq M]
    (hC : C.IsPure) : C.HasOneLaw C.cm.ideal :=
  fun _ hξ _ hξ' => hC.exists_gramQ_eq hξ hξ'

/-- **The final readout has the law `τ` after every record**: if for all records `o`, `o'` with the
same visible outcomes the final states `ψ`, `ψ'` of the noiseless runs satisfy
`⟨ψ| Π_x |ψ'⟩ = τ x ⟨ψ|ψ'⟩` for the projectors `Π_x` on the configurations with the readout `x`,
then the circuit has the outcome law `τ`. For `o = o'` this says that the readout has the law `τ`
conditional on the record; records with the same visible outcomes differ in the outcomes that the
memory does not see, as those of the preparations. -/
theorem hasOneLaw_of_idealVec
    (h : ∀ o o' : C.Rec, C.visR o = C.visR o' → ∀ out,
      ∑ x with C.readR (o, x) = out, star (C.idealVec o x) * C.idealVec o' x =
        (∑ x, star (C.idealVec o x) * C.idealVec o' x) * τ out) : C.HasOneLaw τ := by
  classical
  intro ξ hξ ξ' hξ'
  have hread : ∀ o o' : C.Rec, C.visR o = C.visR o' → ∀ x, C.readR (o, x) = C.readR (o', x) :=
    fun o o' ho x => by unfold readR; rw [ho]
  -- the slices at a record
  have key : ∀ (o : C.Rec) (v : (B → Lb) → ℂ), v ∈ C.runV ∅ (C.visR o) →
      ∀ v' ∈ C.runV ∅ (C.visR o), ∀ out, ∑ x with C.readR (o, x) = out, star (v x) * v' x =
        (∑ x, star (v x) * v' x) * τ out := by
    intro o v hv v' hv' out
    replace hv := C.runV_empty_le _ hv
    replace hv' := C.runV_empty_le _ hv'
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨o₁, h₁, rfl⟩ := hv
      induction hv' using Submodule.span_induction with
      | mem v' hv' =>
        obtain ⟨o₂, h₂, rfl⟩ := hv'
        rw [← h o₁ o₂ (h₁.trans h₂.symm) out]
        exact sum_congr (filter_congr fun x _ => by rw [hread o₁ o h₁]) fun _ _ => rfl
      | zero => simp
      | add x y _ _ hx hy => simp only [Pi.add_apply, mul_add, sum_add_distrib, hx, hy, add_mul]
      | smul c x _ hx =>
        simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, ← mul_sum, hx, mul_assoc]
    | zero => simp
    | add x y _ _ hx hy =>
      simp only [Pi.add_apply, star_add, add_mul, sum_add_distrib, hx, hy]
    | smul c x _ hx =>
      simp only [Pi.smul_apply, smul_eq_mul, star_mul', mul_assoc, ← mul_sum, hx]
  refine ⟨∑ o, ∑ x, star (ξ (o, x)) * ξ' (o, x), fun out => ?_⟩
  rw [gramQ, sum_filter, Fintype.sum_prod_type, sum_mul]
  refine sum_congr rfl fun o _ => ?_
  rw [← sum_filter]
  exact key o _ (hξ o) _ (hξ' o) out

/-- **The last step** (Gottesman, eqs. (15.97)-(15.104)): for a circuit with the outcome law `τ`,
every coherent family of the rate `p` is within `e (2 + 3 e)` of `τ`, `e = (1 + p) ^ T - 1`, `T` the
number of locations. -/
theorem HasOneLaw.cohClose [Fintype Out] (hC : C.HasOneLaw τ) (hτ : IsProbDist τ) (p : ℝ) :
    CohClose.{w} C p τ (((1 + p) ^ (n + 2) - 1) * (2 + 3 * ((1 + p) ^ (n + 2) - 1))) := by
  intro H₀ H _ _ _ _ Wt hW h₀ h1 hn
  have h := hW.statDist_le (f := C.readR) hτ hC h1 hn
  rwa [Fintype.card_fin] at h

end ACircuit

end Kit

end HilbertMB
