/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.BiasedNoise.DiagonalCircuit.Deferred

/-!
# The deferred run as a product over the locations

In the expansion of Aliferis–Preskill the noisy circuit is the product, in time order, of the
operators of its locations. In the diagonal circuits of the phase code with the measurements
deferred (`DiagCirc.evolveD`), a location `l` acts as `T l ∘ U l`: its ideal gate `U l` (a `CZ`
for the `CZ` locations, nothing for the preparations and measurements) followed by its fault
`T l`. The `CZ` location of step `k` carries the fault placed before step `k + 1`
(`DiagCirc.ECQ.lpos`), and is the first location to act in its group.

This file shows that the deferred run equals the product of the location operators when each
group of locations acts as the step before it followed by the faults placed before the next step
(`evolveD_eq_runL`).
-/

open Finset

namespace DiagCirc

variable {Q : Type*} [DecidableEq Q] {H : Type*} [AddCommGroup H] [Module ℂ H]

/-- The faults `F` before a step, applied pointwise. -/
def fapp (F : (Q → Bool) → H →ₗ[ℂ] H) (Ψ : HVec Q H) : HVec Q H := fun x => F x (Ψ x)

/-- A step with its measurement deferred, or nothing. -/
noncomputable def stepO : Option (Step Q) → HVec Q H → HVec Q H
  | none, Ψ => Ψ
  | some s, Ψ => stepD s Ψ

/-- The operators of a list of locations, applied in the order of the list. -/
def runL {L : Type*} (V : L → HVec Q H → HVec Q H) : List L → HVec Q H → HVec Q H
  | [], Ψ => Ψ
  | l :: τ, Ψ => runL V τ (V l Ψ)

/-- The groups `0, …, n - 1` applied in order. -/
def compG (g : ℕ → HVec Q H → HVec Q H) : ℕ → HVec Q H → HVec Q H
  | 0, Ψ => Ψ
  | n + 1, Ψ => compG (fun k => g (k + 1)) n (g 0 Ψ)

omit [DecidableEq Q] [AddCommGroup H] [Module ℂ H] in
theorem runL_append {L : Type*} (V : L → HVec Q H → HVec Q H) (τ τ' : List L) (Ψ : HVec Q H) :
    runL V (τ ++ τ') Ψ = runL V τ' (runL V τ Ψ) := by
  induction τ generalizing Ψ with
  | nil => rfl
  | cons l τ ih => exact ih _

omit [DecidableEq Q] [AddCommGroup H] [Module ℂ H] in
/-- The groups of locations `γ k`, applied in order, are the run of their concatenation. -/
theorem runL_flatMap {L : Type*} (V : L → HVec Q H → HVec Q H) (γ : ℕ → List L) :
    ∀ (n : ℕ) (Ψ : HVec Q H), runL V ((List.range n).flatMap γ) Ψ =
      compG (fun k => runL V (γ k)) n Ψ
  | 0, Ψ => rfl
  | n + 1, Ψ => by
    rw [List.range_succ_eq_map, List.flatMap_cons, runL_append, List.flatMap_map]
    exact runL_flatMap V (fun k => γ (k + 1)) n _

/-- **The deferred run in groups.** Let the group `k` act as the step before it (`prev` for the
first group) followed by the faults before step `k`. Then the deferred run, after `prev`, is the
groups applied in order followed by the last step. -/
theorem evolveD_eq_compG : ∀ (ss : List (Step Q)) (prev : Option (Step Q))
    (F : ℕ → (Q → Bool) → H →ₗ[ℂ] H) (g : ℕ → HVec Q H → HVec Q H),
    (∀ k < ss.length, ∀ Ψ, g k Ψ = fapp (F k) (stepO ((prev :: ss.map some)[k]?.join) Ψ)) →
    ∀ Ψ, evolveD ss F (stepO prev Ψ) =
      stepO ((prev :: ss.map some).getLast?.join) (compG g ss.length Ψ)
  | [], prev, _, _, _, Ψ => by simp [evolveD, compG]
  | s :: ss, prev, F, g, hg, Ψ => by
    simp only [evolveD, List.length_cons, compG]
    have h0 := hg 0 (Nat.succ_pos _) Ψ
    simp only [List.getElem?_cons_zero, Option.join_some] at h0
    have := evolveD_eq_compG ss (some s) (fun k => F (k + 1)) (fun k => g (k + 1))
      (fun k hk Ψ' => by
        have := hg (k + 1) (by simp; omega) Ψ'
        simpa using this) (g 0 Ψ)
    rw [h0] at this
    rw [show stepD s (fun x => F 0 x (stepO prev Ψ x)) = stepO (some s) (fapp (F 0) (stepO prev Ψ))
      from rfl, this, h0]
    simp

/-! ### One group of locations -/

section Group

variable {L : Type*} (T : L → (Q → Bool) → H →ₗ[ℂ] H) (q₁ q₂ : L → Q) (two : L → Bool)

/-- The ideal gate of a location: the `CZ` of its qubits for a location on two qubits. -/
noncomputable def uOp (l : L) : HVec Q H → HVec Q H :=
  if two l then stepD (.cz (q₁ l) (q₂ l)) else id

/-- The operator of a location: its ideal gate followed by its fault. -/
noncomputable def locOp (l : L) (Ψ : HVec Q H) : HVec Q H := fapp (T l) (uOp q₁ q₂ two l Ψ)

omit [DecidableEq Q] in
theorem prodL_append (ls ls' : List L) (x : Q → Bool) :
    prodL T (ls ++ ls') x = prodL T ls x ∘ₗ prodL T ls' x := by
  induction ls with
  | nil => simp [prodL]
  | cons l ls ih =>
    change T l x ∘ₗ prodL T (ls ++ ls') x = (T l x ∘ₗ prodL T ls x) ∘ₗ prodL T ls' x
    rw [ih, LinearMap.comp_assoc]

theorem runL_reverse_of_one : ∀ (ls : List L), (∀ l ∈ ls, two l = false) → ∀ Ψ,
    runL (locOp T q₁ q₂ two) ls.reverse Ψ = fapp (fun x => prodL T ls x) Ψ
  | [], _, Ψ => rfl
  | l :: ls, h, Ψ => by
    rw [List.reverse_cons, runL_append,
      runL_reverse_of_one ls (fun l' hl' => h l' (List.mem_cons_of_mem _ hl'))]
    simp only [runL, locOp, uOp, h l (List.mem_cons_self ..), Bool.false_eq_true, ↓reduceIte]
    rfl

/-- **A group of locations**, all on one qubit except possibly the last, acts as the ideal gate
of the last followed by the product of the faults. -/
theorem runL_group (ls : List L) (c : L) (h : ∀ l ∈ ls, two l = false) (Ψ : HVec Q H) :
    runL (locOp T q₁ q₂ two) (ls ++ [c]).reverse Ψ =
      fapp (fun x => prodL T (ls ++ [c]) x) (uOp q₁ q₂ two c Ψ) := by
  rw [List.reverse_append, List.reverse_singleton, List.singleton_append]
  simp only [runL]
  rw [runL_reverse_of_one T q₁ q₂ two ls h]
  funext x
  simp only [fapp, locOp, prodL_append, LinearMap.comp_apply]
  simp [prodL]

end Group

end DiagCirc
