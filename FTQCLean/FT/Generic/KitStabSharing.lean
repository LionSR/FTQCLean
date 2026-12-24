/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.KitStabUniv
import FTQCLean.FT.Generic.RegisterSharing

/-!
# Universal computation with several qubits of the program in one register

In `StabKit.threshold_tower_regs_cliffordT` every qubit of the distillation program of a
Clifford + `T` word is one logical qubit of its own block of the highest level. Here the qubits of
the program are placed at arbitrary logical qubits of blocks of the highest level, `e`, with one
condition: a block that holds a raw magic state holds no other qubit of the program
(`Kit.KSpec.Alone`). For a code with `k ≥ 2` logical qubits all the other qubits fit into one block
from some level on (`StabKit.exists_towPlace`).

## Main definitions

* `StabKit.towPlace`: a circuit on qubits as a circuit on the systems of the highest level, the
  qubit `b` being the logical qubit `e b`.

## Main statements

* `StabKit.threshold_tower_place_cliffordT`, `StabKit.threshold_tower_place_gateSet`: **Theorem
  14.7 for the concatenation of a stabilizer code with all its logical qubits at every level**, with
  several qubits of the program in one block.
* `StabKit.exists_towPlace`: a placement in which all qubits other than the raw magic states share
  one block.

**Scope restriction (blocks of the raw magic states):** two raw magic states are never placed in the
same block, although raw magic states of different factories could be.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Theorems 10.4, 13.3, 14.7 and 15.1, eq. (14.61), Sections 13.3–13.5 and 14.3.
-/

open Finset Matrix

namespace HilbertMB

open HilbertStrip KitMeas MemEC MemTower FProg SteaneKit MagicRealize

namespace StabKit

open Kit

/-- **A circuit on qubits as a circuit on registers of `k ^ (L + 1)` qubits**, the systems of the
level `L + 1` of the concatenation, the qubit `b` being the place `e b`. -/
noncomputable def towPlace {k : ℕ} {u : Prop} {Out : Type} (s : KSpec (alph u fun _ => ()) Out)
    (L : ℕ) {V : Type} [Fintype V] [DecidableEq V] (e : s.B ↪ V × Lam k L) :
    KSpec (towA k u (L + 1)) Out :=
  s.place e

/-- **From some level on all qubits other than the raw magic states fit into one register**, if the
code has at least two logical qubits; every raw magic state has a register of its own. -/
theorem exists_towPlace {k : ℕ} (hk : 2 ≤ k) {u : Prop} {Out : Type}
    (s : KSpec (alph u fun _ => ()) Out) :
    ∃ (J : Finset s.B) (L₁ : ℕ), (∀ b, b ∈ J ↔ ∃ i, isInj (s.circ.prog.sh i) = true ∧
      b ∈ s.circ.prog.blk i) ∧
        ∀ L ≥ L₁, ∃ e : s.B ↪ (J ⊕ Fin 1) × Lam k L, s.Alone e isInj := by
  classical
  have hJ : ∀ b, b ∈ (univ.filter fun b => ∃ i, isInj (s.circ.prog.sh i) = true ∧
      b ∈ s.circ.prog.blk i) ↔ ∃ i, isInj (s.circ.prog.sh i) = true ∧ b ∈ s.circ.prog.blk i :=
    fun b => by simp
  refine ⟨_, Fintype.card s.B, hJ, fun L hL => ?_⟩
  have hc : Fintype.card s.B ≤ Fintype.card (Lam k L) := by
    rw [card_lam]
    exact hL.trans ((Nat.lt_two_pow_self.le).trans ((Nat.pow_le_pow_left hk L).trans
      (Nat.pow_le_pow_right (by omega) L.le_succ)))
  have : Nonempty (Lam k L) := Fintype.card_pos_iff.1
    (lt_of_lt_of_le (Fintype.card_pos_iff.2 s.neB) hc)
  exact s.exists_alone isInj hJ (by rw [one_mul]; exact (card_le_univ _).trans hc)

variable {κ : Type} [Fintype κ] [DecidableEq κ] {ι : Type} [Fintype ι] [DecidableEq ι]
  {S : StabCode ι} {t : ℕ}

/-- **Theorem 14.7 with all logical qubits of a stabilizer code at every level and several qubits of
the program in one block, Clifford + `T` words** (Gottesman, Theorems 10.4, 13.3 and 14.7 with
Sections 13.3–13.5 and 14.3). Let `S` have `k ≥ 1` logical qubits and distance at least `2 t + 1`,
`t ≥ 1`, and let `p` be at most `StabKit.towThreshold S t`. For every word over `H`, `T`, `T†` and
`CNOT` and every `ε > 0` there are a number `r` of rounds of distillation and a number of levels
from which on, for every placement of the qubits of the program at logical qubits of blocks of the
highest level in which the raw magic states are alone in their blocks, the simulation of the program
by the concatenation of `S` with itself has an outcome distribution within `ε` of the measurement
distribution of the word on `|0…0⟩`, for noise of rate at most `p` that acts on the blocks of the
faulty locations and an environment. -/
theorem threshold_tower_place_cliffordT (hk : 0 < S.numLogical) (hd : S.DistGE (2 * t + 1))
    (ht : 1 ≤ t) {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ towThreshold S t) (gl : List (RGate κ)) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ r L₀ : ℕ, ∀ L ≥ L₀, ∀ (V : Type) [Fintype V] [DecidableEq V]
      (e : (wordSpec gl r).B ↪ V × Lam S.numLogical L), (wordSpec gl r).Alone e isInj →
      ∀ (I : Type) [Fintype I]
        (ν : AdvNoise (levSeq (towK hk t True) (L + 1) (towPlace (wordSpec gl r) L e)).noisy I),
        (∀ l, ν.rate l ≤ p) → statDist ν.out (wordLaw gl) ≤ ε := by
  obtain ⟨r, hr⟩ := exists_sharedTol_wordSpec gl (injRate_tower_lt hk ht hp) (half_pos hε)
  obtain ⟨L₀, h⟩ := exists_level_mul_le ((wordSpec gl r).n + 2) p (half_pos hε)
  refine ⟨r, L₀, fun L hL V _ _ e he I _ ν hν => ?_⟩
  have h1 := statDist_tower_regs_le_of_fragTol hk hd ht (s := towPlace (wordSpec gl r) L e)
    (hr.place he).fragTol hp0 hp le_rfl ν hν
  exact (h1.trans (add_le_add (h L hL) le_rfl)).trans (add_halves ε).le

/-- **Theorem 14.7 with all logical qubits of a stabilizer code at every level and several qubits of
the program in one block, circuits over a finite gate set** (Gottesman, Theorems 10.4, 13.3 and 14.7
with Sections 13.3–13.5 and 14.3, Section 15.1.1 and Theorem 15.1): under the hypotheses of
`StabKit.threshold_tower_place_cliffordT`, for every finite family of unitary gates, every circuit
`c` of gates of the family and every `ε > 0` there are a word over `H`, `T`, `T†` and `CNOT`, a
number of rounds and a number of levels from which on the simulation of the program of the word has
an outcome distribution within `ε` of the measurement distribution of `c` on `|0…0⟩`. -/
theorem threshold_tower_place_gateSet (hk : 0 < S.numLogical) (hd : S.DistGE (2 * t + 1))
    (ht : 1 ≤ t) {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ towThreshold S t)
    {G : Type} [Finite G] {η : G → Type} [∀ g, Fintype (η g)] [∀ g, DecidableEq (η g)]
    [∀ g, Nonempty (η g)] (U : ∀ g, Matrix.unitaryGroup (η g → F2) ℂ)
    (c : List (Σ g, η g ↪ κ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (gl : List (RGate κ)) (r L₀ : ℕ), ∀ L ≥ L₀, ∀ (V : Type) [Fintype V] [DecidableEq V]
      (e : (wordSpec gl r).B ↪ V × Lam S.numLogical L), (wordSpec gl r).Alone e isInj →
      ∀ (I : Type) [Fintype I]
        (ν : AdvNoise (levSeq (towK hk t True) (L + 1) (towPlace (wordSpec gl r) L e)).noisy I),
        (∀ l, ν.rate l ≤ p) → statDist ν.out (gateSetLaw U c) ≤ ε := by
  obtain ⟨gl, hgl⟩ := exists_word_statDist_le U c hε
  obtain ⟨r, L₀, h⟩ := threshold_tower_place_cliffordT hk hd ht hp0 hp gl (half_pos hε)
  exact ⟨gl, r, L₀, fun L hL V _ _ e he I _ ν hν => hgl _ (h L hL V e he I ν hν)⟩

end StabKit

end HilbertMB
