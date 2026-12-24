/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.Lemma157Confined
import FTQCLean.FT.RoutedCP.Realize

/-!
# Confined final states under routing and wait locations

Gottesman, Sections 15.2.1, 15.2.2 and 15.8.3. A realization of a circuit with wait locations, and
one of a circuit with routed `CNOT`s, is a realization of the original circuit
(`HilbertMB.MemTower.wReal`, `HilbertMB.MemTower.rReal`). The final states agree, for a routed
circuit up to the ancillas of the lanes, which count as environment. Hence common subspaces for the
final states of the original circuit, with one outcome law, give such subspaces for the circuit with
wait locations and the routed one: a vector on the data qubits and the ancillas is good if its slice
at every configuration of the ancillas is good.

## Main statements

* `HilbertMB.MemTower.QSpec.SharpOn.wfill`, `HilbertMB.MemTower.QSpec.SharpOn.rconv`: the two steps.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Sections 15.2.1, 15.2.2, 15.8.3.
-/

open Finset Matrix
open scoped ComplexOrder

namespace HilbertMB

namespace MemTower

open HilbertStrip MemEC

variable {Q : Type} [Fintype Q] [DecidableEq Q] {n : ℕ} {Out : Type} [DecidableEq Out]
  {A : QSpec Q n Out} {ν : Out → ℝ} {𝒢 : Set (Finset (Fin (n + 2)))}

/-- **The outcome law passes to the circuit with wait locations**: a fault path is good if the
locations to which its locations are attributed form a good fault path. -/
theorem QSpec.SharpOn.wfill (h : A.SharpOn 𝒢 ν) (τ : Fin (n + 2) → ℕ) :
    (A.wfill τ).SharpOn {Φ | Φ.image (A.wattr τ) ∈ 𝒢} ν := by
  obtain ⟨E, hE, h⟩ := h
  refine ⟨E, hE, fun Φ hΦ r m e z => ?_⟩
  have h1 := h _ hΦ ⟨r.Eb, wReal r.real⟩ m e z
  have h2 := congrFun (state_wReal r.real) m
  exact (congrArg (fun ρ => (fun x => ρ (x, e) z) ∈ E m) h2).mp h1

section Rconv

variable {R K : ℕ}

/-- **The configurations of the qubits of the routed circuit**: one of the data qubits and one of
the ancillas of the lanes. -/
def ancEquiv (Q : Type) (R : ℕ) : (Q → Lane R → F2) × (Q → F2) ≃ (LQ Q R → F2) where
  toFun y := fun p => p.2.elim (y.2 p.1) (y.1 p.1)
  invFun x := (fun q l => x (q, some l), lres x)
  left_inv _ := rfl
  right_inv x := by
    funext ⟨q, o⟩
    cases o <;> rfl

omit [Fintype Q] [DecidableEq Q] in
theorem lres_ancEquiv (y : (Q → Lane R → F2) × (Q → F2)) : lres (ancEquiv Q R y) = y.2 := rfl

/-- **The good vectors of the routed circuit**: the slice at every configuration of the ancillas is
good. -/
def ancSub (E : (Q → F2) → Submodule ℂ ((Q → F2) → ℂ)) (m : LQ Q R → F2) :
    Submodule ℂ ((LQ Q R → F2) → ℂ) :=
  ⨅ a : Q → Lane R → F2, (E (lres m)).comap (LinearMap.funLeft ℂ ℂ fun x => ancEquiv Q R (a, x))

omit [Fintype Q] [DecidableEq Q] in
theorem mem_ancSub {E : (Q → F2) → Submodule ℂ ((Q → F2) → ℂ)} {m : LQ Q R → F2}
    {v : (LQ Q R → F2) → ℂ} :
    v ∈ ancSub E m ↔ ∀ a, (fun x => v (ancEquiv Q R (a, x))) ∈ E (lres m) := by
  simp only [ancSub, Submodule.mem_iInf, Submodule.mem_comap]
  rfl

/-- **The outcome law passes to the routed circuit**: a fault path is good if the locations whose
routed gate has a fault form a good fault path. -/
theorem QSpec.SharpOn.rconv (h : A.SharpOn 𝒢 ν) (rt : Routes Q R K) :
    (A.rconv rt).SharpOn {Φ | A.rbad rt Φ ∈ 𝒢} ν := by
  obtain ⟨E, hE, h⟩ := h
  refine ⟨ancSub E, fun m v hv v' hv' o => ?_, fun Φ hΦ r m e z => ?_⟩
  · have hsum : ∀ f : (LQ Q R → F2) → ℂ, ∑ x, f x = ∑ a, ∑ x, f (ancEquiv Q R (a, x)) :=
      fun f => by rw [← (ancEquiv Q R).sum_comp f, Fintype.sum_prod_type]
    rw [sum_filter, hsum, hsum, sum_mul]
    refine sum_congr rfl fun a _ => ?_
    rw [← hE (lres m) _ (mem_ancSub.1 hv a) _ (mem_ancSub.1 hv' a) o, sum_filter]
    rfl
  · refine mem_ancSub.2 fun a => ?_
    have h1 := h _ hΦ ⟨LEb R r.Eb, rReal r.real⟩ (lres m)
    change ∀ e z, (fun x => (rReal r.real).toViewRealization.toRealization.state (n + 2) (lres m)
      (x, e) z) ∈ E (lres m) at h1
    rw [← fibreSum_state r.real] at h1
    have h2 := col_mem_of_sum (ι := LQ Q R → F2) (A := fun m' =>
      lreg (r.real.toViewRealization.toRealization.state (A.rn rt + 2) m')) (i := m) (fun m' _ =>
      (r.real.toViewRealization.toRealization.posSemidef_state (A.rn rt + 2) m').submatrix
        (lregEquiv Q R r.Eb).symm) h1 (mem_filter.2 ⟨mem_univ m, rfl⟩)
      (fun q => (fun l => a q l, fun o => e (q, o))) (lregEquiv Q R r.Eb z)
    refine (congrArg (· ∈ E (lres m)) (funext fun x => ?_)).mp h2
    rw [lreg_apply, Equiv.symm_apply_apply]
    rfl

end Rconv

end MemTower

end HilbertMB
