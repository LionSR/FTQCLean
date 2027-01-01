/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.Location.Circuit
import FTQCLean.FT.Noise.Models.LocalStochastic
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Expansion of a noisy circuit over fault paths, and reduction to a spanning set of faults

Two consequences of the multilinearity of the evaluation of a circuit in the operators at its
locations.

*Expansion.* If every location carries a sum `D l + g l` of a deviation and a fault-free
operator, the circuit is the sum over all fault paths `Φ` of the circuits with `D` on `Φ` and `g`
elsewhere; this is Mathlib's `MultilinearMap.map_add_univ`. If every location `l` carries the
mixture `(1 - p l) • g l + p l • N l`, the circuit is the mixture over fault paths with the
weights `faultWeight p` of independent noise.

*Spanning sets.* A specification of a circuit is a family of linear subspaces, so it holds for
all faults as soon as it holds for the faults taken from spanning sets of the spaces of
operators. In the applications the spanning sets are the Pauli operators.

Source: Gottesman, *Surviving as a Quantum Computer in a Classical World*, Definition 10.2 (the
sum over fault paths), Theorem 10.1 and Theorem 10.3 (Pauli faults suffice), eq. (15.39).

## Main statements

* `MultilinearMap.map_mixture_eq_sum_faultWeight`: independent noise as a mixture over fault
  paths.
* `LocCircuit.eval_add_eq_sum`: the expansion of deviations over fault paths.
* `MultilinearMap.mem_of_forall_mem_span`: membership in a subspace is checked on generators.
* `LocCircuit.Satisfies.of_span`: a specification is checked on spanning sets of faults.
-/

open Finset

section Multilinear

variable {R : Type*} [CommSemiring R] {ι : Type*} {M : ι → Type*}
  [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] {W : Type*} [AddCommMonoid W] [Module R W]

/-- A multilinear map sends a family of vectors into a subspace `P` as soon as it does so for
all families taken from generating sets: if `f N ∈ P` whenever `N i ∈ B i` for all `i`, then
`f N ∈ P` whenever `N i` lies in the span of `B i` for all `i`. -/
theorem MultilinearMap.mem_of_forall_mem_span [Finite ι] (f : MultilinearMap (RingHom.id R) M W)
    (P : Submodule R W) (B : ∀ i, Set (M i))
    (h : ∀ N : ∀ i, M i, (∀ i, N i ∈ B i) → f N ∈ P) (N : ∀ i, M i)
    (hN : ∀ i, N i ∈ Submodule.span R (B i)) : f N ∈ P := by
  classical
  cases nonempty_fintype ι
  have key : ∀ s : Finset ι, ∀ N : ∀ i, M i, (∀ i ∈ s, N i ∈ Submodule.span R (B i)) →
      (∀ i, i ∉ s → N i ∈ B i) → f N ∈ P := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact fun N _ hB => h N fun i => hB i (notMem_empty i)
    | insert a s ha ih =>
      intro N hs hB
      have hNa := hs a (mem_insert_self a s)
      rw [← Function.update_eq_self a N]
      refine Submodule.span_induction (p := fun x _ => f (Function.update N a x) ∈ P)
        ?_ ?_ ?_ ?_ hNa
      · intro x hx
        refine ih _ (fun i hi => ?_) fun i hi => ?_
        · have hia : i ≠ a := fun hia => ha (hia ▸ hi)
          rw [Function.update_of_ne hia]
          exact hs i (mem_insert_of_mem hi)
        · by_cases hia : i = a
          · subst hia
            simpa using hx
          · rw [Function.update_of_ne hia]
            exact hB i (by simp [hia, hi])
      · rw [f.map_update_zero]
        exact P.zero_mem
      · intro x y _ _ hx hy
        rw [f.map_update_add]
        exact P.add_mem hx hy
      · intro c x _ hx
        rw [f.map_update_smul]
        exact P.smul_mem c hx
  exact key univ N (fun i _ => hN i) fun i hi => absurd (mem_univ i) hi

end Multilinear

/-- Independent noise as a mixture over fault paths: if a real multilinear map is evaluated at
the mixtures `(1 - p l) • g l + p l • N l`, the result is the sum over all fault paths `Φ`, with
the weights `faultWeight p Φ` of independent noise, of its values at the families with `N` on `Φ`
and `g` elsewhere (Gottesman, Definition 10.2, p. 161). A complex multilinear map is covered
through `MultilinearMap.restrictScalars`. -/
theorem MultilinearMap.map_mixture_eq_sum_faultWeight {Loc : Type*} [Fintype Loc]
    [DecidableEq Loc] {M : Loc → Type*} [∀ l, AddCommMonoid (M l)] [∀ l, Module ℝ (M l)]
    {W : Type*} [AddCommMonoid W] [Module ℝ W] (f : MultilinearMap (RingHom.id ℝ) M W) (p : Loc → ℝ)
    (g N : ∀ l, M l) :
    f (fun l => (1 - p l) • g l + p l • N l)
      = ∑ Φ : Finset Loc, faultWeight p Φ • f (Φ.piecewise N g) := by
  have h1 : (fun l => (1 - p l) • g l + p l • N l)
      = (fun l => p l • N l) + fun l => (1 - p l) • g l := by
    funext l
    simp [add_comm]
  rw [h1, f.map_add_univ]
  refine sum_congr rfl fun Φ _ => ?_
  have h2 : Φ.piecewise (fun l => p l • N l) (fun l => (1 - p l) • g l)
      = fun l => (if l ∈ Φ then p l else 1 - p l) • (Φ.piecewise N g) l := by
    funext l
    by_cases hl : l ∈ Φ <;> simp [piecewise, hl]
  rw [h2, f.map_smul_univ]
  simp only [RingHom.id_apply]
  congr 1
  rw [faultWeight, prod_ite, filter_mem_eq_inter, univ_inter]
  congr 2
  ext x
  simp

namespace LocCircuit

variable {R : Type*} [CommSemiring R] {Loc : Type*} {Slot : Loc → Type*}
  [∀ l, AddCommMonoid (Slot l)] [∀ l, Module R (Slot l)]
  {W : Type*} [AddCommMonoid W] [Module R W]

/-- Expansion over fault paths: a circuit whose location `l` carries `D l + g l` is the sum over
all fault paths `Φ` of the circuits carrying `D` on `Φ` and `g` elsewhere. If `g` is fault-free
the term of `Φ` is faulty at most on `Φ` (`LocCircuit.supported_piecewise`)
(Gottesman, eq. (15.39), p. 309). -/
theorem eval_add_eq_sum [Fintype Loc] [DecidableEq Loc] (C : LocCircuit R Slot W)
    (D g : ∀ l, Slot l) : C.eval (D + g) = ∑ Φ : Finset Loc, C.eval (Φ.piecewise D g) :=
  C.eval.map_add_univ D g

/-- A specification holds for all faults as soon as it holds for the faults taken from spanning
sets `B l` of the spaces of operators. This is the linear-algebra content of the reduction to
Pauli faults (Gottesman, Theorem 10.1, p. 171, and Theorem 10.3, p. 171). -/
theorem Satisfies.of_span [Finite Loc] {C : LocCircuit R Slot W}
    {P : Finset Loc → Submodule R W} (B : ∀ l, Set (Slot l))
    (hB : ∀ l, Submodule.span R (B l) = ⊤)
    (h : ∀ (Φ : Finset Loc) (N : ∀ l, Slot l), (∀ l ∈ Φ, N l ∈ B l) →
      (∀ l, l ∉ Φ → N l ∈ C.good l) → C.eval N ∈ P Φ) : C.Satisfies P := by
  classical
  intro Φ N hN
  refine C.eval.mem_of_forall_mem_span (P Φ)
    (fun l => if l ∈ Φ then B l else (C.good l : Set (Slot l))) (fun N' hN' => ?_) N fun l => ?_
  · refine h Φ N' (fun l hl => ?_) fun l hl => ?_
    · simpa [hl] using hN' l
    · simpa [hl] using hN' l
  · by_cases hl : l ∈ Φ
    · simp [hl, hB l]
    · simpa [hl] using hN l hl

end LocCircuit
