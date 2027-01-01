/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.ExtractionLimits.SiteForm

/-!
# Counting the change in a table of commutators

A spatial cut gives one table of binary commutators for a whole family
of Pauli trajectories. Compare two tables by factoring their difference
through qubits. The index set need have no linear structure. Choices of
representatives can be made separately at every stage.
-/

open Finset

namespace Symp

variable {I : Type}

local notation "Table" => I → I → F2

/-- At most `m` qubits account for the difference of the two tables. -/
def FormFlux (m : ℕ) (P Q : Table) : Prop :=
  ∃ (A : Type) (_ : Fintype A) (f : I → Symp A F2),
    Fintype.card A ≤ m ∧ ∀ i j, Q i j = P i j + form (f i) (f j)

namespace FormFlux

variable {P Q R S : I → I → F2} {m n : ℕ}

theorem refl (P : Table) : FormFlux 0 P P :=
  ⟨Empty, inferInstance, fun _ => 0, by simp, by simp⟩

theorem one (x z : I → F2) (h : ∀ i j, Q i j = P i j + (z i * x j - x i * z j)) :
    FormFlux 1 P Q :=
  ⟨Unit, inferInstance, fun i => mk (fun _ => x i) (fun _ => z i), by simp,
    fun i j => by simpa [form_mk, dotProduct] using h i j⟩

theorem trans (h : FormFlux m P Q) (h' : FormFlux n Q R) : FormFlux (m + n) P R := by
  obtain ⟨A, _, f, hm, hf⟩ := h
  obtain ⟨B, _, g, hn, hg⟩ := h'
  exact ⟨A ⊕ B, inferInstance, fun i => sumElim (f i) (g i),
    by rw [Fintype.card_sum]; exact Nat.add_le_add hm hn,
    fun i j => by rw [form_sumElim, hg, hf, add_assoc]⟩

theorem add (h : FormFlux m P Q) (h' : FormFlux n R S) :
    FormFlux (m + n) (P + R) (Q + S) := by
  obtain ⟨A, _, f, hm, hf⟩ := h
  obtain ⟨B, _, g, hn, hg⟩ := h'
  refine ⟨A ⊕ B, inferInstance, fun i => sumElim (f i) (g i),
    by rw [Fintype.card_sum]; exact Nat.add_le_add hm hn, fun i j => ?_⟩
  simp only [Pi.add_apply, form_sumElim, hg, hf]
  abel

theorem sum {J : Type} (T : Finset J) (m : J → ℕ) (P Q : J → Table)
    (h : ∀ i ∈ T, FormFlux (m i) (P i) (Q i)) :
    FormFlux (∑ i ∈ T, m i) (∑ i ∈ T, P i) (∑ i ∈ T, Q i) := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using (refl (0 : Table))
  | @insert i T hi ih =>
    rw [sum_insert hi, sum_insert hi, sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem pairs {A : Type} [Fintype A] (V : Submodule F2 (Symp A F2))
    (h : FormFlux m 0 (fun i j : V => form i.val j.val)) : pairCount V ≤ m := by
  obtain ⟨B, _, f, hm, hf⟩ := h
  have hs := pairCount_le_sites V f univ
    (fun i j => by simpa only [Pi.zero_apply, zero_add] using hf i j)
    (fun i hi => False.elim (hi (mem_univ i)))
  rw [card_univ] at hs
  exact hs.trans hm

end FormFlux

end Symp
