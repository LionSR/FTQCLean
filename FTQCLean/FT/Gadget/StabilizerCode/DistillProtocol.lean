/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Gadget.StabilizerCode.DistTree
import FTQCLean.FT.Gadget.StabilizerCode.MultiBlock

/-!
# Distillation protocols and their iteration

Gottesman, Section 13.5: a magic-state distillation protocol takes several noisy copies of a magic
state, measures the syndrome of a code on them, rejects unless the syndrome is trivial, and decodes
one magic state. The protocols of the section differ in the magic state, the number of inputs and
the number of bad inputs that are always detected. This file states what they have in common, and
derives from it what iterated rounds tolerate.

## Main definitions

* `Distillation.perfectOff m E`: the states of several registers that are the state `m` on every
  register outside `E`, with arbitrary states on `E`, also entangled ones.
* `Distillation.Protocol J L B`: a protocol with inputs `J`, a magic state on the basis `L`, and the
  Kraus operators of its accepted branches `B`. It has a number `tol` of bad inputs that never spoil
  an accepted output, and the probability `accept` that perfect inputs are accepted.
* `Distillation.Protocol.out`: the output of iterated rounds, along a distillation tree
  (`DistillSteps.DistTree`).

## Main statements

* `Distillation.exists_mulVec_eq_smul`: it is enough to check product states.
* `Distillation.mem_perfectOff_iff`: a state is perfect off `E` when it is a multiple of `m` in
  every register outside `E`, for every configuration of the other registers.
* `Distillation.Protocol.exists_out_eq_smul`: after `n` rounds with fewer than `(tol + 1) ^ n` bad
  raw states, an accepted output is the magic state.

The protocols of the book are in `FTQCLean.FT.Gadget.StabilizerCode.DistillProtocolInstances`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 13.5.
-/

open Finset Matrix QCode DistillSteps

namespace Distillation

/-! ### Registers that hold a magic state except on a set -/

section PerfectOff

variable {J L : Type*} [Fintype J]

/-- **The states that are perfect off `E`**: the combinations of products of states of the registers
`J` in which every register outside `E` is in a multiple of the state `m`. The states on `E` are
arbitrary, also entangled with each other. -/
def perfectOff (m : L → ℂ) (E : Finset J) : Submodule ℂ ((J → L) → ℂ) :=
  Submodule.span ℂ {v | ∃ χ : J → L → ℂ, (∀ j, j ∉ E → ∃ c : ℂ, χ j = c • m) ∧ v = blockVec χ}

/-- A product state with a multiple of `m` on every register outside `E` is perfect off `E`. -/
theorem blockVec_mem_perfectOff {m : L → ℂ} {E : Finset J} {χ : J → L → ℂ}
    (hχ : ∀ j, j ∉ E → ∃ c : ℂ, χ j = c • m) : blockVec χ ∈ perfectOff m E :=
  Submodule.subset_span ⟨χ, hχ, rfl⟩

/-- **It is enough to check product states**: if an operator takes every product state that is
perfect off `E` to a multiple of `m'`, it takes every state that is perfect off `E` to a multiple of
`m'`. -/
theorem exists_mulVec_eq_smul {L' : Type*} [DecidableEq J] [Fintype L]
    {K : Matrix L' (J → L) ℂ} {m : L → ℂ} {m' : L' → ℂ} {E : Finset J}
    (h : ∀ χ : J → L → ℂ, (∀ j, j ∉ E → ∃ c : ℂ, χ j = c • m) → ∃ c : ℂ, K *ᵥ blockVec χ = c • m')
    {φ : (J → L) → ℂ} (hφ : φ ∈ perfectOff m E) : ∃ c : ℂ, K *ᵥ φ = c • m' := by
  have hle : perfectOff m E ≤ (Submodule.span ℂ {m'}).comap (Matrix.mulVecLin K) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨χ, hχ, rfl⟩
    obtain ⟨c, hc⟩ := h χ hχ
    exact Submodule.mem_span_singleton.2 ⟨c, hc.symm⟩
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (hle hφ)
  exact ⟨c, hc.symm⟩

/-- A state that is a multiple of `m` in every register of `S`, for every configuration of the other
registers, is the product of the states `m` on `S` and of its values with `S` reset to `b`. -/
theorem mul_prod_eq_of_forall_update {J L : Type*} [DecidableEq J] {m : L → ℂ} {φ : (J → L) → ℂ}
    (b : L) (S : Finset J) (h : ∀ j ∈ S, ∀ (x : J → L) (a : L),
      φ (Function.update x j a) * m b = φ (Function.update x j b) * m a) (x : J → L) :
    φ x * ∏ _j ∈ S, m b = (∏ j ∈ S, m (x j)) * φ (S.piecewise (fun _ => b) x) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert j S hj ih =>
    have h1 := h j (mem_insert_self j S) (S.piecewise (fun _ => b) x) (x j)
    have h2 : Function.update (S.piecewise (fun _ => b) x) j (x j) =
        S.piecewise (fun _ => b) x := by
      rw [← Finset.piecewise_eq_of_notMem S (fun _ => b) x hj, Function.update_eq_self]
    rw [h2] at h1
    rw [prod_insert hj, prod_insert hj, Finset.piecewise_insert, mul_left_comm,
      ih fun i hi => h i (mem_insert_of_mem hi)]
    linear_combination (∏ i ∈ S, m (x i)) * h1

/-- **A state is perfect off `E` when it is a multiple of `m` in every register outside `E`**, for
every configuration of the other registers. -/
theorem mem_perfectOff_iff [DecidableEq J] [Finite L] {m : L → ℂ} (hm : m ≠ 0) {E : Finset J}
    {φ : (J → L) → ℂ} :
    φ ∈ perfectOff m E ↔ ∀ j, j ∉ E → ∀ (x : J → L) (a b : L),
      φ (Function.update x j a) * m b = φ (Function.update x j b) * m a := by
  classical
  have := Fintype.ofFinite L
  constructor
  · intro hφ j hj x a b
    induction hφ using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨χ, hχ, rfl⟩ := hv
      obtain ⟨c, hc⟩ := hχ j hj
      have h : ∀ a, blockVec χ (Function.update x j a) =
          c * m a * ∏ i ∈ univ.erase j, χ i (x i) := fun a => by
        rw [blockVec_apply, ← Finset.mul_prod_erase univ _ (mem_univ j), Function.update_self, hc,
          Pi.smul_apply, smul_eq_mul]
        exact congrArg _ (prod_congr rfl fun i hi => by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)])
      rw [h, h]
      ring
    | zero => simp
    | add v w _ _ hv hw => simp only [Pi.add_apply, add_mul, hv, hw]
    | smul c v _ hv => simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, hv]
  · intro h
    obtain ⟨b, hb⟩ := Function.ne_iff.1 hm
    have hS := mul_prod_eq_of_forall_update b Eᶜ fun j hj x a =>
      h j (Finset.mem_compl.1 hj) x a b
    have hne : (∏ _j ∈ Eᶜ, m b) ≠ 0 := Finset.prod_ne_zero_iff.2 fun _ _ => hb
    have hexp : φ = ∑ e : J → L, (if ∀ j ∈ Eᶜ, e j = b then φ e * (∏ _j ∈ Eᶜ, m b)⁻¹ else 0) •
        blockVec fun j => if j ∈ E then Pi.single (e j) 1 else m := by
      funext x
      rw [Finset.sum_apply, Finset.sum_eq_single (Eᶜ.piecewise (fun _ => b) x)]
      · have hp : blockVec (fun j => if j ∈ E then
            Pi.single (Eᶜ.piecewise (fun _ => b) x j) 1 else m) x = ∏ j ∈ Eᶜ, m (x j) := by
          rw [blockVec_apply, ← Finset.prod_mul_prod_compl E, Finset.prod_eq_one, one_mul]
          · exact prod_congr rfl fun j hj => by rw [ite_eq_right (Finset.mem_compl.1 hj)]
          · intro j hj
            rw [ite_eq_left hj, Finset.piecewise_eq_of_notMem _ _ _ (by simpa using hj),
              Pi.single_eq_same]
        rw [Pi.smul_apply, smul_eq_mul, hp,
          ite_eq_left fun j hj => Finset.piecewise_eq_of_mem _ _ _ hj, mul_right_comm,
          mul_comm (φ _), ← hS x, mul_inv_cancel_right₀ hne]
      · intro e _ he
        rw [Pi.smul_apply, smul_eq_mul]
        by_cases hall : ∀ j ∈ Eᶜ, e j = b
        · obtain ⟨j, hj⟩ := Function.ne_iff.1 he
          have hjE : j ∈ E := by
            by_contra hjE
            have hjc := Finset.mem_compl.2 hjE
            exact hj (by rw [hall j hjc, Finset.piecewise_eq_of_mem _ _ _ hjc])
          rw [Finset.piecewise_eq_of_notMem _ _ _ (by simpa using hjE)] at hj
          refine mul_eq_zero_of_right _ (prod_eq_zero (mem_univ j) ?_)
          change (if j ∈ E then Pi.single (e j) 1 else m) (x j) = 0
          rw [ite_eq_left hjE, Pi.single_eq_of_ne (Ne.symm hj)]
        · rw [ite_eq_right hall, zero_mul]
      · exact fun hn => absurd (mem_univ _) hn
    rw [hexp]
    exact Submodule.sum_mem _ fun e _ => Submodule.smul_mem _ _
      (blockVec_mem_perfectOff fun j hj => ⟨1, by rw [ite_eq_right hj, one_smul]⟩)

end PerfectOff

/-! ### Distillation protocols -/

/-- **A distillation protocol** (Gottesman, Section 13.5), as an operation on the logical qubits: it
takes the registers `J`, each with the basis `L`, and outputs one register. The inputs are noisy
copies of the state `magic`, and `B` are the branches in which the output is accepted. -/
structure Protocol (J L B : Type) [Fintype J] [DecidableEq J] [Fintype L]
    [Fintype B] where
  /-- The magic state. -/
  magic : L → ℂ
  /-- It has norm one. -/
  norm_magic : star magic ⬝ᵥ magic = 1
  /-- The Kraus operators of the accepted branches. -/
  kraus : B → Matrix L (J → L) ℂ
  /-- The number of bad inputs that the protocol tolerates. -/
  tol : ℕ
  /-- **With at most `tol` bad inputs, an accepted output is the magic state**, whatever the bad
  inputs are. -/
  sound : ∀ (b : B) {E : Finset J}, E.card ≤ tol → ∀ φ ∈ perfectOff magic E,
    ∃ c : ℂ, kraus b *ᵥ φ = c • magic
  /-- The probability that perfect inputs are accepted. -/
  accept : ℝ
  /-- Perfect inputs are accepted with positive probability. -/
  accept_pos : 0 < accept
  sum_accept : ∑ b, star (kraus b *ᵥ blockVec fun _ => magic) ⬝ᵥ
    (kraus b *ᵥ blockVec fun _ => magic) = (accept : ℂ)

namespace Protocol

variable {J L B : Type} [Fintype J] [DecidableEq J] [Fintype L] [Fintype B] (P : Protocol J L B)

/-- **The output of iterated rounds** (Protocol 13.4, step 8): every leaf is a raw state, and every
round acts on the outputs of the rounds before it, in an accepted branch. -/
noncomputable def out : DistTree J (L → ℂ) B → L → ℂ :=
  DistTree.fold id fun b ψ => P.kraus b *ᵥ blockVec ψ

/-- The bad raw states of iterated rounds, those that are not a multiple of the magic state. The
operations of the rounds have no faults. -/
def budget : DistTree.Budget J (L → ℂ) B where
  e := P.tol
  t := 0
  goodLeaf ψ := ∃ c : ℂ, ψ = c • P.magic
  leafOut _ := 0
  roundOut _ := 0
  ec _ _ := 0
  ok _ := True

theorem inBudget_budget
    (T : DistTree J (L → ℂ) B) : P.budget.InBudget T := by
  induction T with
  | leaf ψ => trivial
  | node b child ih => exact ⟨trivial, fun j => by cases child j <;> exact le_rfl, ih⟩

/-- **What `n` rounds of a distillation protocol tolerate** (Gottesman, Section 13.5.1, after
Protocol 13.4): if a round tolerates `e` bad inputs and fewer than `(e + 1) ^ n` of the raw states
are bad, an accepted output of `n` rounds is the magic state. The bad raw states are arbitrary. -/
theorem exists_out_eq_smul {n : ℕ} {T : DistTree J (L → ℂ) B} (hn : T.Uniform n)
    (hT : P.budget.badLeaves T < (P.tol + 1) ^ n) : ∃ c : ℂ, P.out T = c • P.magic :=
  (DistTree.Budget.good_of_badLeaves_lt n T hn (P.inBudget_budget T) hT).fold
    (P := fun ψ _ => ∃ c : ℂ, ψ = c • P.magic) (fun _ h => h)
    fun b _ _ _ hE hψ _ _ => P.sound b hE _ (blockVec_mem_perfectOff hψ)

end Protocol

end Distillation
