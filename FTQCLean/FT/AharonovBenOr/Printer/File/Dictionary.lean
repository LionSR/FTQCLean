/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.File.Implementation

/-!
# A finite dictionary even when the target is uncountable

Only finitely many physical symbols occur in the fixed installation.
Names need to distinguish exactly this subset. The routing code is
independent of the vocabulary.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

open FinitePrecision.BitTime
open Turing

variable {Q T S X Y A B C D U V : Ports} {G H : Alphabet Q} {K : Alphabet T}
    {I J L E F : Type} {m n w t d r : ℕ}

def OnMenu (S : Set E) (l : List (Token E)) := ∀ g, .inl g ∈ l → g ∈ S

theorem finite_menu [Finite E] (c : E → List (Token F)) :
    ∃ S : Set F, S.Finite ∧ ∀ n l, OnMenu S (replace c n l) := by
  classical
  let := Fintype.ofFinite E
  let t := univ.biUnion (fun g => (c g).toFinset)
  let S := {g : F | (.inl g : Token F) ∈ t}
  have h : S.Finite :=
    t.finite_toSet.preimage (Function.Injective.injOn Sum.inl_injective)
  refine ⟨S, h, fun n l g hg => ?_⟩
  obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hg
  rcases i with i | ⟨i, p, q⟩
  · exact mem_biUnion.mpr ⟨i, mem_univ i, List.mem_toFinset.mpr hi⟩
  simp [change] at hi

theorem dictionary {S : Set E} (h : S.Finite) :
    ∃ b : E → Bits, Set.InjOn b S := by
  classical
  let := h.fintype
  let e := Fintype.equivFin S
  refine ⟨fun x => if hx : x ∈ S then unary (e ⟨x, hx⟩).val else [], ?_⟩
  intro x hx y hy he
  simp only [hx, hy, ↓reduceDIte] at he
  exact congrArg Subtype.val (e.injective (Fin.ext (unary_inj he)))

theorem restricted_token {S : Set E} {a : E → Bits} (ha : Set.InjOn a S)
    {x y : Token E} (hx : ∀ i, .inl i = x → i ∈ S) (hy : ∀ i, .inl i = y → i ∈ S)
    (he : tokenCode a x = tokenCode a y) : x = y := by
  have hr : Function.Injective routeCode :=
    both_inj unary_inj (both_inj (lists_inj unary_inj) (lists_inj unary_inj))
  rcases x with i | i <;> rcases y with j | j
  · exact congrArg Sum.inl (ha (hx i rfl) (hy j rfl) (List.cons.inj he).2)
  · simp [tokenCode, FinitePrecision.BitTime.union] at he
  · simp [tokenCode, FinitePrecision.BitTime.union] at he
  exact congrArg Sum.inr (hr (List.cons.inj he).2)

theorem restricted_file {S : Set E} {a : E → Bits} (ha : Set.InjOn a S) :
    Set.InjOn (file a) {l | OnMenu S l} := by
  intro l hl r hr he
  induction l generalizing r with
  | nil =>
    cases r with
    | nil => rfl
    | cons => simp [file, lists] at he
  | cons x l ih =>
    cases r with
    | nil => simp [file, lists] at he
    | cons y r =>
      simp only [file, lists, List.cons.injEq, true_and] at he
      obtain ⟨hx, ht⟩ := pair_eq he
      have hxy := restricted_token ha
        (fun i hi => hl i (List.mem_cons.mpr (Or.inl hi)))
        (fun i hi => hr i (List.mem_cons.mpr (Or.inl hi))) hx
      exact congrArg₂ List.cons hxy (ih (fun i hi => hl i (List.mem_cons_of_mem _ hi))
        (fun i hi => hr i (List.mem_cons_of_mem _ hi)) ht)

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode
