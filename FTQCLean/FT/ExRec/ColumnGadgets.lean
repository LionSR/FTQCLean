/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.Hilbert.LevelReduction
import FTQCLean.FT.Gadget.StabilizerCode.MultiBlock

/-!
# Gadgets performed one column at a time (Section 14.1)

A transversal gadget of the next level is a sequence of locations, one for every column of
physical qubits (Gottesman, Section 14.1, Figure 14.3; Section 11.1). After the first `m`
locations the gadget is a product of column operators, the ideal ones on the good columns before
`m`, arbitrary ones on the faulty columns before `m`, and the identity on the columns from `m` on.
This file states this invariant once, for every way of placing the column operators and every
condition on the good columns, and carries it along a chain of maps sliced between configurations
of the environment.

## Main definitions

* `HilbertMB.partCols φ Good Fs m`: the gadgets after the first `m` columns, where `φ` places a
  family of column operators, `Good i` is the condition on the operator of a good column `i`, and
  `Fs` is the set of the faulty columns.
* `HilbertMB.oneCol φ Good Fs i`: the operators of the column `i` alone.

## Main statements

* `HilbertMB.one_mem_partCols`, `HilbertMB.oneCol_mul_partCols`: the invariant holds before the
  first column, and the column `m` carries it from `m` to `m + 1`.
* `HilbertMB.sum_mul_mem_span`: the same step for sums over the intermediate configurations of the
  environment.
* `HilbertStrip.KFam.chain_slices_mem`: the slices of a chain of maps lie in the span of the
  partial gadgets if the slices of its maps lie in the spans of the column operators.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 14.1, Section 11.1.
-/

open Finset Matrix
open scoped Pointwise

namespace HilbertMB

section Columns

variable {A M : Type} [MulOneClass A] {N : ℕ}

/-- **The gadgets after the first `m` columns**: the operators `φ W` of the families `W` of column
operators satisfying `Good` on the good columns before `m`, arbitrary on the faulty columns `Fs`
before `m`, and equal to the identity from `m` on. -/
def partCols (φ : (Fin N → A) → M) (Good : Fin N → A → Prop) (Fs : Finset (Fin N)) (m : ℕ) :
    Set M :=
  {x | ∃ W : Fin N → A, (∀ i : Fin N, m ≤ i.val → W i = 1) ∧
    (∀ i : Fin N, i.val < m → i ∉ Fs → Good i (W i)) ∧ x = φ W}

/-- **The operators of the column `i` alone**: anything if the column is faulty, an operator
satisfying `Good i` if it is good. -/
def oneCol (φ : (Fin N → A) → M) (Good : Fin N → A → Prop) (Fs : Finset (Fin N)) (i : Fin N) :
    Set M :=
  {x | ∃ K, (i ∈ Fs ∨ Good i K) ∧ x = φ (Function.update (fun _ => 1) i K)}

/-- The identity is the gadget after no column. -/
theorem one_mem_partCols [One M] {φ : (Fin N → A) → M} (h1 : φ (fun _ => 1) = 1)
    (Good : Fin N → A → Prop) (Fs : Finset (Fin N)) : 1 ∈ partCols φ Good Fs 0 :=
  ⟨fun _ => 1, fun _ _ => rfl, fun _ hi => absurd hi (Nat.not_lt_zero _), h1.symm⟩

/-- **The column `i` after the first `i` columns** gives the first `i + 1` columns. -/
theorem oneCol_mul_partCols [Mul M] {φ : (Fin N → A) → M}
    (hmul : ∀ V W : Fin N → A, φ V * φ W = φ fun i => V i * W i) (Good : Fin N → A → Prop)
    (Fs : Finset (Fin N)) (i : Fin N) :
    oneCol φ Good Fs i * partCols φ Good Fs i.val ⊆ partCols φ Good Fs (i.val + 1) := by
  rintro _ ⟨_, ⟨K, hK, rfl⟩, _, ⟨W, hW1, hW2, rfl⟩, rfl⟩
  refine ⟨Function.update W i K, fun l hl => ?_, fun l hl hlF => ?_, ?_⟩
  · have hli : l ≠ i := fun h => by subst h; omega
    rw [Function.update_of_ne hli]
    exact hW1 l (by omega)
  · by_cases hli : l = i
    · subst hli
      rw [Function.update_self]
      exact hK.resolve_left hlF
    · rw [Function.update_of_ne hli]
      exact hW2 l (by have : l.val ≠ i.val := fun h => hli (Fin.ext h); omega) hlF
  · change φ _ * φ _ = _
    rw [hmul]
    congr 1
    funext l
    by_cases hli : l = i
    · subst hli
      rw [Function.update_self, Function.update_self, hW1 l le_rfl, mul_one]
    · rw [Function.update_of_ne hli, Function.update_of_ne hli, one_mul]

end Columns

section Wires

variable {B Y : Type} [Fintype B] [DecidableEq B] [Fintype Y] [DecidableEq Y] {N : ℕ}

omit [Fintype Y] in
/-- The transversal operator with identity columns, on the blocks `S`, is the identity. -/
theorem placeOn_transversalOp_one (S : Finset B) :
    placeOn (X := fun _ => Fin N → Y) S (QCode.transversalOp (X := fun _ : Fin N => Y)
      fun _ : Fin N => (1 : Matrix ({c // c ∈ S} → Y) ({c // c ∈ S} → Y) ℂ)) = 1 := by
  rw [QCode.transversalOp_one, placeOn_one]

/-- Transversal operators on the blocks `S` are multiplied column by column. -/
theorem placeOn_transversalOp_mul (S : Finset B)
    (V W : Fin N → Matrix ({c // c ∈ S} → Y) ({c // c ∈ S} → Y) ℂ) :
    placeOn (X := fun _ => Fin N → Y) S (QCode.transversalOp (X := fun _ : Fin N => Y) V) *
        placeOn (X := fun _ => Fin N → Y) S (QCode.transversalOp (X := fun _ : Fin N => Y) W) =
      placeOn (X := fun _ => Fin N → Y) S
        (QCode.transversalOp (X := fun _ : Fin N => Y) fun i => V i * W i) := by
  rw [← placeOn_mul, QCode.transversalOp_mul]

end Wires

/-- **One step of a sliced chain**: a sum of products of combinations of the operators `Col` and of
the operators `Part` is a combination of the operators `Part'` if `Col * Part ⊆ Part'`. -/
theorem sum_mul_mem_span {Y U : Type} [Fintype Y] [Fintype U]
    {Col Part Part' : Set (Matrix Y Y ℂ)} (h : Col * Part ⊆ Part') {P Q : U → Matrix Y Y ℂ}
    (hP : ∀ u, P u ∈ Submodule.span ℂ Col) (hQ : ∀ u, Q u ∈ Submodule.span ℂ Part) :
    ∑ u, P u * Q u ∈ Submodule.span ℂ Part' := by
  classical
  refine Submodule.sum_mem _ fun u _ => ?_
  have h1 := Submodule.mul_mem_mul (hP u) (hQ u)
  rw [Submodule.span_mul_span] at h1
  exact Submodule.span_mono h h1

end HilbertMB

namespace HilbertStrip

/-- **The slices of a chain of maps**: if the operators are sliced by `sl` between the
configurations `U` of an environment (`hmul`, `h1`), the slices of the map `a0 + i` are
combinations of the operators `Col i`, and `Col i * Part i ⊆ Part (i + 1)`, then the slices of the
composition of the first `m ≤ N` maps are combinations of the operators `Part m`. -/
theorem KFam.chain_slices_mem {X Y U : Type} [Fintype X] [DecidableEq X] [Fintype Y]
    [Fintype U] (sl : U → U → Matrix X X ℂ → Matrix Y Y ℂ)
    (hmul : ∀ u u' M M', sl u u' (M * M') = ∑ u'', sl u u'' M * sl u'' u' M')
    (f : ℕ → KFam X) (a0 : ℕ) {N : ℕ} {Col : Fin N → Set (Matrix Y Y ℂ)}
    {Part : ℕ → Set (Matrix Y Y ℂ)} (h1 : ∀ u u', sl u u' 1 ∈ Submodule.span ℂ (Part 0))
    (hstep : ∀ i : Fin N, Col i * Part i.val ⊆ Part (i.val + 1))
    (hf : ∀ (i : Fin N) k u u', sl u u' ((f (a0 + i.val)).op k) ∈ Submodule.span ℂ (Col i)) :
    ∀ m ≤ N, ∀ p u u', sl u u' ((KFam.chain f a0 m).op p) ∈ Submodule.span ℂ (Part m)
  | 0, _, _, u, u' => h1 u u'
  | m + 1, hm, p, u, u' => by
    change sl u u' ((f (a0 + m)).op p.2 * (KFam.chain f a0 m).op p.1) ∈ _
    rw [hmul]
    exact HilbertMB.sum_mul_mem_span (hstep ⟨m, hm⟩) (fun u'' => hf ⟨m, hm⟩ p.2 u u'')
      fun u'' => KFam.chain_slices_mem sl hmul f a0 h1 hstep hf m (by omega) p.1 u'' u'

end HilbertStrip
