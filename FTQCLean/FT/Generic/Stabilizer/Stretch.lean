/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.Stabilizer.Adaptive
import FTQCLean.FT.Generic.Stabilizer.Idle
import FTQCLean.FT.Generic.Scheduling.Stretch

/-!
# The program of an adaptive word with a step of wait locations before every step

Gottesman, Definition 10.1, Sections 13.3–13.5 and 15.8.3. The program of an adaptive word with `r`
rounds of distillation (`StabKit.adaptMem`) has intermediate measurements whose outcomes choose
later operations through the classical memory. On the registers of the level `L + 1` of a
concatenated code every qubit is the place `j₀` of its own register (`StabKit.towSpec`). The program
`StabKit.adaptStretch` runs the step `t` of the program at the step `2 t + 1`, and at the step `2 t`
every register of a location of the step `t` has a Pauli location of the identity
(`StabKit.pauliWait`). So before every even step the next location on every register is a Pauli
location, whose gadget can idle: these are the cuts between the blocks of records of the causal
argument for Theorem 15.5.

## Main definitions

* `StabKit.pauliWait`: the Pauli location of the identity on a register.
* `StabKit.adaptStretch`: the program of an adaptive word on registers with the steps of wait
  locations.

## Main statements

* `StabKit.isSched_adaptStretch`, `StabKit.isFull_adaptStretch`: **the program runs in time steps
  with a location on every register in use at every step.**
* `StabKit.firstIn_adaptStretch`: **from every even step on the first location on every register is
  a Pauli location.**
* `StabKit.adaptStretch_n_le`: the number of locations is at most three times that of the program.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definition 10.1, Sections 13.3–13.5, 15.8.3.
-/

open Finset

namespace HilbertMB

open HilbertStrip KitMeas MemEC MemTower FProg Kit CRec

namespace SteaneKit

variable {Q : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q] {n : ℕ} {Out : Type}

/-- **A circuit of the qubit family without idle steps has none over the qubit alphabet.** -/
theorem isFull_ofQSpec {A : QSpec Q n Out} {τ : Fin (n + 2) → ℕ}
    (hf : ∀ i j x, x ∈ A.blk i → x ∈ A.blk j → τ i < τ j → ∃ k, x ∈ A.blk k ∧ τ k + 1 = τ j) :
    (ofQSpec A).circ.prog.IsFull τ := by
  have hb : ∀ i, (ofQSpec A).circ.prog.blk i = A.blk i := fun i => progOf_blk _ _ _ i
  intro i j x hi hj hlt
  rw [hb] at hi hj
  obtain ⟨k, hk, hkt⟩ := hf i j x hi hj hlt
  exact ⟨k, (hb k).symm ▸ hk, hkt⟩

/-- Every location acts on at most two qubits. -/
theorem card_blk_ofQSpec_le (A : QSpec Q n Out) (j : Fin (n + 2)) :
    #((ofQSpec A).circ.blk j) ≤ 2 :=
  (congrArg Finset.card (progOf_blk _ _ _ j)).trans_le (QK.card_supp_le_two (A.kind j))

end SteaneKit

namespace StabKit

open SteaneKit

variable {N L : ℕ} {u : Prop}

/-- **The wait location on the register `b`**: the Pauli location of the identity at the place
`j₀`. -/
noncomputable def pauliWait {B : Type} (j₀ : Lam N L) (b : B) :
    Σ σ : (towA N u (L + 1)).Sh, (Fin ((towA N u (L + 1)).ar σ) ↪ B) × (towA N u (L + 1)).P σ :=
  ⟨(alph u fun _ => ()).toReg j₀ SSh.pauli, ⟨fun _ => b, fun x y _ =>
    Fin.ext ((Nat.lt_one_iff.1 x.isLt).trans (Nat.lt_one_iff.1 y.isLt).symm)⟩,
      ((0 : F2), (0 : F2))⟩

theorem map_pauliWait {B : Type} (j₀ : Lam N L) (b : B) :
    univ.map (pauliWait (u := u) j₀ b).2.1 = {b} := by
  ext x
  simp only [mem_map, mem_univ, true_and, mem_singleton]
  exact ⟨fun ⟨_, h⟩ => h.symm, fun h => ⟨⟨0, Nat.zero_lt_one⟩, h.symm⟩⟩

/-- The wait location is a Pauli location. -/
theorem towPauli_pauliWait {B : Type} (j₀ : Lam N L) (b : B) :
    towPauli N u (L + 1) (pauliWait (u := u) j₀ b).1 :=
  rfl

section Programs

variable {κ R : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ] [Fintype R] [DecidableEq R] {k : ℕ}
  (g : Fin k → ALetter κ R) {Out : Type} [Fintype Out] [DecidableEq Out]
  (rd : (κ → F2) → (R → F2) → Out) (σ : Fin k → ℕ)

/-- **The program of an adaptive word on registers with a step of wait locations before every
step** (Gottesman, Definition 10.1 and Section 15.8.3): the step `t` of the program `adaptMem` at
the step `2 t + 1` of the registers of the level `L + 1`, and a Pauli location of the identity at
the step `2 t` on every register of a location of the step `t`. -/
noncomputable def adaptStretch (r L : ℕ) (j₀ : Lam N L) : KSpec (towA N True (L + 1)) Out :=
  (towSpec (adaptMem g rd σ r) L j₀).stretch (alinSched g rd σ r).time (pauliWait j₀)

/-- The time steps of the program. -/
noncomputable def adaptSched (r L : ℕ) (j₀ : Lam N L) :
    Fin ((adaptStretch g rd σ r L j₀).n + 2) → ℕ :=
  (towSpec (adaptMem g rd σ r) L j₀).stretchSched (alinSched g rd σ r).time (pauliWait j₀)

/-- **The position of the time step `c`** of the program. -/
noncomputable def adaptCut (r L : ℕ) (j₀ : Lam N L) (c : ℕ) : ℕ :=
  (towSpec (adaptMem g rd σ r) L j₀).stretchCut (alinSched g rd σ r).time c

variable {g σ}

omit [Nonempty κ] [Fintype R] [Fintype Out] [DecidableEq Out] in
theorem isSched_towSpec_adaptMem (hσ : AWSched g σ) (r L : ℕ) (j₀ : Lam N L) :
    (towSpec (adaptMem g rd σ r) L j₀).circ.prog.IsSched id (alinSched g rd σ r).time :=
  isSched_ofQSpec (isSched_alinSched g rd hσ r)

omit [Nonempty κ] [Fintype R] [Fintype Out] [DecidableEq Out] in
theorem isFull_towSpec_adaptMem (hσ : AWSched g σ) (r L : ℕ) (j₀ : Lam N L) :
    (towSpec (adaptMem g rd σ r) L j₀).circ.prog.IsFull (alinSched g rd σ r).time :=
  isFull_ofQSpec (exists_step_alinSched g rd hσ r)

omit [Nonempty κ] [Fintype R] [Fintype Out] [DecidableEq Out] in
/-- **The program runs in its time steps.** -/
theorem isSched_adaptStretch (hσ : AWSched g σ) (r L : ℕ) (j₀ : Lam N L) :
    (adaptStretch g rd σ r L j₀).circ.prog.IsSched id (adaptSched g rd σ r L j₀) :=
  KSpec.isSched_stretch (s := towSpec (adaptMem g rd σ r) L j₀) _
    (isSched_towSpec_adaptMem rd hσ r L j₀) (map_pauliWait j₀)

omit [Nonempty κ] [Fintype R] [Fintype Out] [DecidableEq Out] in
/-- **Every register in use has a location at every step.** -/
theorem isFull_adaptStretch (hσ : AWSched g σ) (r L : ℕ) (j₀ : Lam N L) :
    (adaptStretch g rd σ r L j₀).circ.prog.IsFull (adaptSched g rd σ r L j₀) :=
  KSpec.isFull_stretch (s := towSpec (adaptMem g rd σ r) L j₀) _
    (isFull_towSpec_adaptMem rd hσ r L j₀) (map_pauliWait j₀)

omit [Nonempty κ] [Fintype R] [Fintype Out] [DecidableEq Out] in
/-- **The position of a time step separates the earlier locations from the later ones.** -/
theorem lt_adaptCut_iff (r L : ℕ) (j₀ : Lam N L) (c : ℕ)
    (i : Fin ((adaptStretch g rd σ r L j₀).n + 2)) :
    i.val < adaptCut g rd σ r L j₀ c ↔ adaptSched g rd σ r L j₀ i < c :=
  KSpec.lt_stretchCut_iff (towSpec (adaptMem g rd σ r) L j₀) (alinSched g rd σ r).time
    (pauliWait j₀) c i

omit [Nonempty κ] [Fintype R] [Fintype Out] [DecidableEq Out] in
theorem adaptCut_le (r L : ℕ) (j₀ : Lam N L) (c : ℕ) :
    adaptCut g rd σ r L j₀ c ≤ (adaptStretch g rd σ r L j₀).n + 2 :=
  KSpec.stretchCut_le (towSpec (adaptMem g rd σ r) L j₀) (alinSched g rd σ r).time
    (pauliWait j₀) c

omit [Nonempty κ] [Fintype R] [Fintype Out] [DecidableEq Out] in
/-- **The program runs in time steps, every step a cut.** -/
theorem inTimeStepsCut_adaptStretch (hσ : AWSched g σ) (r L : ℕ) (j₀ : Lam N L) (c : ℕ) :
    (adaptStretch g rd σ r L j₀).InTimeStepsCut (adaptCut g rd σ r L j₀ c) :=
  ⟨_, c, isSched_adaptStretch rd hσ r L j₀, isFull_adaptStretch rd hσ r L j₀,
    lt_adaptCut_iff rd r L j₀ c⟩

omit [Nonempty κ] [Fintype R] [Fintype Out] [DecidableEq Out] in
/-- **From every even step on the first location on every register is a Pauli location.** -/
theorem firstIn_adaptStretch (r L : ℕ) (j₀ : Lam N L) (c : ℕ) :
    (adaptStretch g rd σ r L j₀).circ.FirstIn (towPauli N True (L + 1))
      (adaptCut g rd σ r L j₀ (2 * c)) :=
  KSpec.firstIn_stretch (s := towSpec (adaptMem g rd σ r) L j₀) (τ := (alinSched g rd σ r).time)
    (fun b => towPauli_pauliWait j₀ b) (map_pauliWait j₀) c

omit [Nonempty κ] [Fintype R] [Fintype Out] [DecidableEq Out] in
/-- **The first location on every register is a Pauli location.** -/
theorem firstIn_adaptStretch_zero (r L : ℕ) (j₀ : Lam N L) :
    (adaptStretch g rd σ r L j₀).circ.FirstIn (towPauli N True (L + 1)) 0 :=
  KSpec.firstIn_stretch_zero (s := towSpec (adaptMem g rd σ r) L j₀)
    (τ := (alinSched g rd σ r).time) (fun b => towPauli_pauliWait j₀ b) (map_pauliWait j₀)

omit [Fintype R] [Fintype Out] [DecidableEq Out] in
/-- **The number of locations is at most three times that of the program.** -/
theorem adaptStretch_n_le (hσ : AWSched g σ) (r L : ℕ) (j₀ : Lam N L) :
    (adaptStretch g rd σ r L j₀).n + 2 ≤ 3 * linN r (awsize g σ) :=
  (KSpec.stretch_n_le (s := towSpec (adaptMem g rd σ r) L j₀) (alinSched g rd σ r).time
    (pauliWait j₀) (a := 2)
    fun j => card_blk_ofQSpec_le (alinSched g rd σ r).spec j).trans
      (Nat.mul_le_mul_left 3 (adaptSpec_n_le g rd σ hσ r))

end Programs

end StabKit

end HilbertMB
