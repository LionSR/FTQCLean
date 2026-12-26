/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Crypto.SecretSharing

/-!
# The bound `n > 4 t` for sharings in mixed states

Crépeau, Gottesman and Smith (arXiv:quant-ph/0206138, Section 4) prove that no verifiable quantum
secret sharing among `n` players tolerates every set of `⌈n / 4⌉` cheaters. After an honest
sharing phase the joint state of the players is a code that corrects the errors of the cheaters.
The dealer and the players may have discarded systems on the way, so the shares of a pure secret
can be in a mixed state. The paper says that there is no such code, "not even a mixed-state one".

`QCode.four_mul_add_one_le_card_of_corrects` is the bound for pure states. Here the discarded
systems are sites of the register too. They form a set `E`, which no one can use for the
reconstruction. The scheme tolerates `t` cheaters if the code corrects every operator on `E` and
`t` players.

## Main statements

* `QCode.four_mul_lt_card_players`: the number of players is at least `4 t + 1`.
* `QCode.not_corrects_ceil_players`: not every set of `⌈n / 4⌉` cheaters is tolerated (Section 4,
  the theorem after Lemma 4.1, for exact reconstruction).

## Restrictions

The statement is about the state after the sharing phase and exact reconstruction. The protocol
itself is not modelled, and the version for approximate reconstruction is not proved.
-/

open Finset Matrix

namespace QCode

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type} [∀ i, Fintype (X i)]
  [∀ i, DecidableEq (X i)] {Q : QCode (∀ i, X i)}

/-- The errors that `t` cheaters can cause when the sites `E` are out of reach: the operators
supported on `E` and at most `t` other sites. -/
def cheaterEnvErrors (X : ι → Type) [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] (E : Finset ι)
    (t : ℕ) : Set (Matrix (∀ i, X i) (∀ i, X i) ℂ) :=
  {A | ∃ T ⊆ Eᶜ, #T ≤ t ∧ A.IsSupportedOn (E ∪ T)}

/-- A code that corrects the operators on `E` and any `t` players detects the operators on `E`
and any `2 t` players. -/
theorem detects_of_corrects_cheaterEnvErrors {E : Finset ι} {t : ℕ}
    (h : Corrects Q (cheaterEnvErrors X E t)) {S : Finset ι} (hS : S ⊆ Eᶜ) (hcard : #S ≤ 2 * t) :
    Detects Q (supportedOperators X (E ∪ S)) := by
  obtain ⟨T, hTS, hT⟩ := exists_subset_card_eq (min_le_right t #S)
  have hT' : #(S \ T) ≤ t := by rw [card_sdiff_of_subset hTS]; omega
  have hsub : (supportedOperators X (E ∪ S) : Set (Matrix (∀ i, X i) (∀ i, X i) ℂ)) ⊆
      detectable Q := by
    change Subalgebra.toSubmodule (supportedOperators X (E ∪ S)).toSubalgebra ≤ detectable Q
    rw [supportedOperators_eq_span_piKron, Submodule.span_le]
    rintro _ ⟨B, rfl⟩
    have h1 := h _ ⟨T, hTS.trans hS, by omega, ((Matrix.isSupportedOn_piKron_ite (E ∪ T)
      B).conjTranspose)⟩ _ ⟨S \ T, sdiff_subset.trans hS, hT',
      (Matrix.isSupportedOn_piKron_ite (S \ T) B).mono subset_union_right⟩
    rw [conjTranspose_conjTranspose, piKron_mul] at h1
    refine (congrArg (· ∈ detectable Q) (congrArg piKron (funext fun i => ?_))).mpr h1
    have hE : i ∈ S → i ∉ E := fun hi => mem_compl.1 (hS hi)
    by_cases h1 : i ∈ E <;> by_cases h2 : i ∈ S <;> by_cases h3 : i ∈ T <;>
      first
      | exact absurd (hTS h3) h2
      | simp_all [mem_union, mem_sdiff]
  exact hsub

/-- **At least `4 t + 1` players are needed, also for mixed states** (Crépeau–Gottesman–Smith,
Section 4). A secret of dimension at least two is shared among the sites outside `E`. If the
code corrects every operator on `E` and `t` players, there are at least `4 t + 1` players. -/
theorem four_mul_lt_card_players (hK : 2 ≤ Module.finrank ℂ Q) {E : Finset ι} {t : ℕ}
    (h : Corrects Q (cheaterEnvErrors X E t)) : 4 * t + 1 ≤ #Eᶜ := by
  by_contra hlt
  obtain ⟨S, hS, hcard⟩ := exists_subset_card_eq (min_le_right (2 * t) #Eᶜ)
  have h1 := detects_of_corrects_cheaterEnvErrors h hS (by omega)
  have h2 := detects_of_corrects_cheaterEnvErrors h (S := Eᶜ \ S) sdiff_subset
    (by rw [card_sdiff_of_subset hS]; omega)
  have hc : (E ∪ (Eᶜ \ S)) = Sᶜ := by
    ext i
    have : i ∈ S → i ∉ E := fun hi => mem_compl.1 (hS hi)
    simp only [mem_union, mem_sdiff, mem_compl]
    tauto
  rw [hc] at h2
  have := finrank_le_one_of_detects_compl
    (h1.mono (SetLike.coe_subset_coe.2 (supportedOperators_mono subset_union_right))) h2
  omega

/-- **No sharing among `n` players tolerates every set of `⌈n / 4⌉` cheaters**
(Crépeau–Gottesman–Smith, Section 4), for exact reconstruction from the state after the sharing
phase. The number `⌈n / 4⌉` is written `(n + 3) / 4`, rounded down. -/
theorem not_corrects_ceil_players (hK : 2 ≤ Module.finrank ℂ Q) (E : Finset ι) :
    ¬ Corrects Q (cheaterEnvErrors X E ((#Eᶜ + 3) / 4)) := fun h => by
  have h1 := four_mul_lt_card_players hK h
  omega

end QCode
