/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.BiasedNoise.DiagonalCircuit

/-!
# Rounds and transversal measurements of the phase code in diagonal circuits

The gadgets of the phase code without a bias-preserving `CNOT` (Gottesman, Section 15.7.2, Figures
15.8 and 15.9; `FTQCLean.FT.Noise.BiasedNoise.PhaseCodeThreshold`) are built from two pieces:

* a **round**: a fresh ancilla `a` in `|+⟩`, a `CZ` from every qubit of a set `S` to `a`, and the
  measurement of `X` on `a`. It measures the parity of `S` (the operator `∏_{q ∈ S} Z_q`, a
  logical `X̄` or a product of them);
* a **transversal measurement** of `X` on the qubits of a block of the phase code
  `|0̄⟩ = |+⟩^{⊗n}`, `|1̄⟩ = |-⟩^{⊗n}`.

This file proves the facts about the ideal outcomes that the combinatorial analysis takes as
parameters: a round projects on the parity of `S` equal to its outcome (`projX_czAll`), so that
two rounds of the same set have equal outcomes unless the state vanishes (`SuppPar`); and a block
in the code space (`ParDep`: the amplitudes depend on the bits of the block only through their
parity) gives equal outcomes on all its qubits (`projX_projX_eq_zero`).

## Main statements

* `DiagCirc.czAll_apply`: the `CZ`s from `S` to `a` multiply by `(-1)^{x_a · par_S(x)}`.
* `DiagCirc.projX_czAll`: a round on a fresh ancilla is the projector on `par_S = b`, the ancilla
  left in the `X` eigenstate `b`.
* `DiagCirc.SuppPar`: the state is supported on `par_S = b`; preserved by `CZ`s, `Z` faults and
  `X` measurements outside `S`, and annihilated by a round of `S` with the other outcome.
* `DiagCirc.ParDep`: the code-space property of a block; preserved by a round containing the
  block and by `X` measurements of its qubits; two `X` measurements of qubits of the block with
  different outcomes annihilate it.
-/

open Finset

namespace DiagCirc

variable {Q : Type*} [DecidableEq Q]

instance : Std.Commutative xor := ⟨Bool.xor_comm⟩

instance : Std.Associative xor := ⟨Bool.xor_assoc⟩

/-- The parity of the bits of `x` on `S`. -/
def par (S : Finset Q) (x : Q → Bool) : Bool := S.fold xor false x

omit [DecidableEq Q] in
theorem par_empty (x : Q → Bool) : par ∅ x = false := by simp [par]

theorem par_insert {S : Finset Q} {q : Q} (hq : q ∉ S) (x : Q → Bool) :
    par (insert q S) x = xor (x q) (par S x) := by
  rw [par, fold_insert hq]; rfl

omit [DecidableEq Q] in
theorem par_congr {S : Finset Q} {x y : Q → Bool} (h : ∀ q ∈ S, x q = y q) :
    par S x = par S y := by
  classical
  induction S using Finset.induction_on with
  | empty => rfl
  | insert q S hq ih =>
    rw [par_insert hq, par_insert hq, h q (mem_insert_self q S),
      ih fun q' hq' => h q' (mem_insert_of_mem hq')]

theorem par_flipAt_of_not_mem {S : Finset Q} {q : Q} (hq : q ∉ S) (x : Q → Bool) :
    par S (flipAt q x) = par S x :=
  par_congr fun q' hq' => by
    rw [flipAt, Function.update_of_ne (ne_of_mem_of_not_mem hq' hq)]

theorem par_flipAt_of_mem {S : Finset Q} {q : Q} (hq : q ∈ S) (x : Q → Bool) :
    par S (flipAt q x) = !par S x := by
  rw [← insert_erase hq, par_insert (notMem_erase q S), par_insert (notMem_erase q S),
    par_flipAt_of_not_mem (notMem_erase q S)]
  simp [flipAt]

/-- The `CZ`s from every qubit of the list `qs` to the ancilla `a`. -/
def czList (qs : List Q) (a : Q) : List (Step Q) := qs.map fun q => .cz q a

/-- The `CZ`s from the qubits of `qs` to `a` multiply by `(-1)^{x_a · par(qs)}`. -/
theorem czAll_apply [Fintype Q] (qs : List Q) (hnd : qs.Nodup) (a : Q) (m : ℕ → Bool) (ψ : Vec Q) :
    evolve (czList qs a) (fun _ _ => false) m ψ =
      fun x => F2.boolSign ℂ (x a && par qs.toFinset x) * ψ x := by
  have hz : ∀ ψ : Vec Q, zpat (fun _ => false) ψ = ψ := fun ψ => by
    funext x; simp [zpat, F2.boolSign]
  induction qs generalizing m ψ with
  | nil => funext x; simp [czList, evolve, par_empty, F2.boolSign]
  | cons q qs ih =>
    have hq : q ∉ qs.toFinset := by simpa using (List.nodup_cons.mp hnd).1
    simp only [czList, List.map_cons, evolve, hz]
    rw [show qs.map (fun q => Step.cz q a) = czList qs a from rfl, ih (List.nodup_cons.mp hnd).2]
    funext x
    simp only [stepOp, List.toFinset_cons, par_insert hq]
    rw [← mul_assoc, ← sgn_xor]
    congr 1
    cases x a <;> cases x q <;> cases par qs.toFinset x <;> rfl

/-- The ancilla `a` is fresh: the state does not depend on its bit (it is `|+⟩`). -/
def Fresh (a : Q) (ψ : Vec Q) : Prop := ∀ x, ψ (flipAt a x) = ψ x

/-- **A round measures the parity of `S`.** On a state with a fresh ancilla `a ∉ S`, the `CZ`s
from `S` to `a` followed by the measurement of `X` on `a` with outcome `b` give the state
restricted to `par_S = b`, with the ancilla in the `X` eigenstate `(-1)^b`. -/
theorem projX_czAll {S : Finset Q} {a : Q} (ha : a ∉ S) {ψ : Vec Q} (hψ : Fresh a ψ)
    (b : Bool) :
    projX a b (fun x => F2.boolSign ℂ (x a && par S x) * ψ x) =
      fun x => if par S x = b then F2.boolSign ℂ (x a && b) * ψ x else 0 := by
  funext x
  simp only [projX, par_flipAt_of_not_mem ha, hψ x]
  have hfa : flipAt a x a = !x a := by simp [flipAt]
  rw [hfa]
  cases hxa : x a <;> cases hp : par S x <;> cases b <;> simp [F2.boolSign]

/-! ### Support on a parity -/

/-- The state is supported on the configurations with `par_S = b`. -/
def SuppPar (S : Finset Q) (b : Bool) (ψ : Vec Q) : Prop := ∀ x, ψ x ≠ 0 → par S x = b

omit [DecidableEq Q] in
theorem SuppPar.zpat [Fintype Q] {S : Finset Q} {b : Bool} {ψ : Vec Q} (h : SuppPar S b ψ)
    (z : Q → Bool) :
    SuppPar S b (zpat z ψ) := fun x hx => h x fun h0 => hx (by simp [DiagCirc.zpat, h0])

theorem SuppPar.cz {S : Finset Q} {b : Bool} {ψ : Vec Q} (h : SuppPar S b ψ) (q q' : Q)
    (c : Bool) : SuppPar S b (stepOp (.cz q q') c ψ) := fun x hx =>
  h x fun h0 => hx (by simp [stepOp, h0])

theorem SuppPar.projX {S : Finset Q} {b : Bool} {ψ : Vec Q} (h : SuppPar S b ψ) {q : Q}
    (hq : q ∉ S) (c : Bool) : SuppPar S b (projX q c ψ) := by
  intro x hx
  by_contra hne
  apply hx
  have h1 : ψ x = 0 := by by_contra h1; exact hne (h x h1)
  have h2 : ψ (flipAt q x) = 0 := by
    by_contra h2; exact hne (by rw [← par_flipAt_of_not_mem hq x]; exact h _ h2)
  simp [DiagCirc.projX, h1, h2]

/-- **A round with the other outcome annihilates the state.** -/
theorem projX_czAll_eq_zero {S : Finset Q} {a : Q} (ha : a ∉ S) {ψ : Vec Q} (hψ : Fresh a ψ)
    {b : Bool} (h : SuppPar S b ψ) :
    projX a (!b) (fun x => F2.boolSign ℂ (x a && par S x) * ψ x) = 0 := by
  rw [projX_czAll ha hψ]
  funext x
  split_ifs with hp
  · have : ψ x = 0 := by
      by_contra h0
      have := h x h0
      rw [this] at hp
      cases b <;> simp at hp
    simp [this]
  · rfl

/-- After a round with outcome `b`, the state is supported on `par_S = b`. -/
theorem suppPar_round {S : Finset Q} {a : Q} (ha : a ∉ S) {ψ : Vec Q} (hψ : Fresh a ψ)
    (b : Bool) : SuppPar S b (projX a b (fun x => F2.boolSign ℂ (x a && par S x) * ψ x)) := by
  rw [projX_czAll ha hψ]
  intro x hx
  by_contra hp
  exact hx (by simp [hp])

/-! ### Blocks in the code space -/

/-- **The block `B` is in the code space of the phase code** (`|+⟩^{⊗n}`, `|-⟩^{⊗n}`): the
amplitudes depend on the bits of `B` only through their parity. -/
def ParDep (B : Finset Q) (ψ : Vec Q) : Prop :=
  ∀ x y, (∀ q ∉ B, x q = y q) → par B x = par B y → ψ x = ψ y

theorem par_union {A C : Finset Q} (h : Disjoint A C) (x : Q → Bool) :
    par (A ∪ C) x = xor (par A x) (par C x) := by
  induction A using Finset.induction_on with
  | empty => simp [par_empty]
  | insert q A hq ih =>
    have hqC : q ∉ C := disjoint_left.mp h (mem_insert_self q A)
    have hAC : Disjoint A C := disjoint_of_subset_left (subset_insert q A) h
    rw [insert_union, par_insert (by simp [hq, hqC]), ih hAC, par_insert hq, Bool.xor_assoc]

omit [DecidableEq Q] in
/-- Two configurations agreeing outside the block, with the same parity on it, have the same
parity on every set containing the block. -/
theorem par_eq_of_parDep {B S : Finset Q} (hBS : B ⊆ S) {x y : Q → Bool}
    (hxy : ∀ q ∉ B, x q = y q) (hp : par B x = par B y) : par S x = par S y := by
  classical
  rw [← union_sdiff_of_subset hBS, par_union disjoint_sdiff, par_union disjoint_sdiff, hp,
    par_congr fun q hq => hxy q (mem_sdiff.mp hq).2]

/-- **A round on a set containing the block keeps it in the code space.** -/
theorem ParDep.round {B S : Finset Q} (hBS : B ⊆ S) {a : Q} (ha : a ∉ S) {ψ : Vec Q}
    (hψ : Fresh a ψ) (h : ParDep B ψ) (b : Bool) :
    ParDep B (projX a b (fun x => F2.boolSign ℂ (x a && par S x) * ψ x)) := by
  rw [projX_czAll ha hψ]
  intro x y hxy hp
  have haB : a ∉ B := fun h' => ha (hBS h')
  simp only [par_eq_of_parDep hBS hxy hp, hxy a haB, h x y hxy hp]

theorem flipAt_of_ne {q q' : Q} (h : q' ≠ q) (x : Q → Bool) : flipAt q x q' = x q' := by
  rw [flipAt, Function.update_of_ne h]

theorem flipAt_flipAt (q : Q) (x : Q → Bool) : flipAt q (flipAt q x) = x := by
  funext q'; by_cases h' : q' = q <;> simp [flipAt, h', Function.update_apply]

/-- **An `X` measurement of a qubit of the block keeps it in the code space.** -/
theorem ParDep.projX {B : Finset Q} {ψ : Vec Q} (h : ParDep B ψ) {q : Q} (hq : q ∈ B)
    (b : Bool) : ParDep B (projX q b ψ) := by
  intro x y hxy hp
  have hflip : ∀ q' ∉ B, flipAt q x q' = flipAt q y q' := fun q' hq' => by
    rw [flipAt_of_ne (ne_of_mem_of_not_mem hq hq').symm,
      flipAt_of_ne (ne_of_mem_of_not_mem hq hq').symm, hxy q' hq']
  simp only [DiagCirc.projX, h x y hxy hp,
    h _ _ hflip (by rw [par_flipAt_of_mem hq, par_flipAt_of_mem hq, hp])]

/-- After an `X` measurement of a qubit of the block, flipping that qubit multiplies by the sign
of the outcome. -/
theorem projX_flipAt (q : Q) (b : Bool) (ψ : Vec Q) (x : Q → Bool) :
    projX q b ψ (flipAt q x) = F2.boolSign ℂ b * projX q b ψ x := by
  simp only [DiagCirc.projX, flipAt_flipAt]
  cases b <;> simp [F2.boolSign] <;> ring

/-- **Two `X` measurements of qubits of a block in the code space have equal outcomes**: with
different outcomes the state vanishes. -/
theorem projX_projX_eq_zero {B : Finset Q} {ψ : Vec Q} (h : ParDep B ψ) {q q' : Q} (hq : q ∈ B)
    (hq' : q' ∈ B) {b b' : Bool} (hbb : b ≠ b') : projX q' b' (projX q b ψ) = 0 := by
  have hφ := h.projX hq b
  funext x
  have h1 : projX q b ψ (flipAt q' x) = projX q b ψ (flipAt q x) := by
    refine hφ _ _ (fun q'' hq'' => ?_) ?_
    · rw [flipAt_of_ne (ne_of_mem_of_not_mem hq' hq'').symm,
        flipAt_of_ne (ne_of_mem_of_not_mem hq hq'').symm]
    · rw [par_flipAt_of_mem hq', par_flipAt_of_mem hq]
  simp only [DiagCirc.projX, Pi.zero_apply] at h1 ⊢
  rw [h1, show (ψ (flipAt q x) + F2.boolSign ℂ b * ψ (flipAt q (flipAt q x))) / 2 =
      F2.boolSign ℂ b * ((ψ x + F2.boolSign ℂ b * ψ (flipAt q x)) / 2) by
    rw [flipAt_flipAt]; cases b <;> simp [F2.boolSign] <;> ring]
  cases b <;> cases b' <;> simp_all [F2.boolSign]

end DiagCirc
