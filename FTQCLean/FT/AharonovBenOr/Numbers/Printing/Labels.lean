/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Numbers.Printing.HardwareChannel
import Mathlib.Algebra.AlgebraicCard

/-!
# A countable naming space even for infinite algebraic hardware
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

open FinitePrecision FinitePrecision.BitTime
open Turing

variable {Q A B C D : Ports} {G H : Alphabet Q} {I J E F : Type}
    {m n w t d : ℕ}

open Target

theorem countable_entries {P : ℂ → Prop} (hc : Countable {x // P x})
    {N : Type} [Fintype N] [DecidableEq N]
    {S : Set (Matrix.unitaryGroup N ℂ)} (hs : ∀ U ∈ S, ∀ i j, P (U.val i j)) : Countable S := by
  let Z := {x : ℂ // P x}
  let : Countable Z := hc
  let f (g : S) (i j : N) : Z := ⟨g.val.val i j, hs g.val g.property i j⟩
  obtain ⟨a, ha⟩ := Countable.exists_injective_nat (N → N → Z)
  refine ⟨a ∘ f, ha.comp ?_⟩
  intro u v h
  apply Subtype.ext
  apply Subtype.ext
  apply Matrix.ext
  intro i j
  exact congrArg Subtype.val (congrFun (congrFun h i) j)

theorem countable_instructions {T : SetUp Q} (ha : Countable T.letters) :
    Countable (alphabet T).Symbol := by
  change Countable (Instruction T)
  let := ha
  let f : Instruction T → T.letters ⊕ Fin 3
    | .apply u => .inl u
    | .wait => .inr 0
    | .fresh => .inr 1
    | .discard => .inr 2
  obtain ⟨a, h⟩ := Countable.exists_injective_nat (T.letters ⊕ Fin 3)
  refine ⟨a ∘ f, h.comp ?_⟩
  intro u v he
  cases u <;> cases v <;> simp_all [f]

theorem countable_matrices {N : Type} [Fintype N] [DecidableEq N]
    {S : Set (Matrix.unitaryGroup N ℂ)} (hs : AlgebraicSet S) : Countable S :=
  countable_entries (P := IsAlgebraic ℤ) (_root_.Algebraic.countable ℤ ℂ) hs

theorem countable_target {T : SetUp Q} (ha : AlgebraicSet T.letters) :
    Countable (alphabet T).Symbol :=
  countable_instructions (countable_matrices ha)

theorem labels [Countable E] : ∃ a : E → Bits, Function.Injective a := by
  obtain ⟨i, hi⟩ := Countable.exists_injective_nat E
  exact ⟨binary ∘ i, binary_inj.comp hi⟩

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode
