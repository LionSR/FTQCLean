/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalDecoder.SweepingMachine.Circuit.SymbolicCircuit
import FTQCLean.FT.Hamiltonian.BosonicBath.HistoryState
import Mathlib.Algebra.MonoidAlgebra.Support

/-!
# The circuit of histories visits every noise period once, in time order

The circuit of `SymbolicCircuit.lean` with entries in the algebra of histories `Hist α`, where the
noise period `k` of the round `t` has entries in the span of the letters `a` with period
`per a = (t, k)`. Every word in the support of an entry of the circuit lists the periods of the
circuit once each, latest first (`symKraus_supp`). The kernels of the bath are evaluated only on
such words (`docs/research/baths/noncommuting_bath_proof.md`, Lemmas 1 and 5).

* `Supp ps a`: the words of `a` have the sequence of periods `ps`.
* `supp_mul`: the sequences of a product are concatenated.
* `canon`: the sequence of the periods of the circuit, latest first.
* `symKraus_supp`: **the words of the circuit have the sequence `canon`.**
-/

open Finset Matrix HistoryState

namespace LocalDecoder.Sweep.Circuit

open Torus Memory Memory.Invariant
open Toric.Extraction (Anc Bits Slot prepK readK matchK memoryOperator dataOperator recordEquiv)

variable {L T : ℕ} {α : Type*} {P : Type*} (per : α → P)

/-- The words of `a` have the sequence of periods `ps`. -/
def Supp (ps : List P) (a : Hist α) : Prop :=
  ∀ w ∈ a.coeff.support, w.toList.map per = ps

/-- The entries of a matrix have the sequence of periods `ps`. -/
def MSupp {n m : Type*} (ps : List P) (M : Matrix n m (Hist α)) : Prop := ∀ i j, Supp per ps (M i j)

variable {per}

theorem supp_zero (ps : List P) : Supp per ps (0 : Hist α) := by
  intro w hw; simp at hw

theorem supp_add {ps : List P} {a b : Hist α} (ha : Supp per ps a) (hb : Supp per ps b) :
    Supp per ps (a + b) := by
  classical
  intro w hw
  rcases Finset.mem_union.1 (Finsupp.support_add hw) with h | h
  · exact ha w h
  · exact hb w h

theorem supp_sum {ι : Type*} (s : Finset ι) {ps : List P} {a : ι → Hist α}
    (ha : ∀ i ∈ s, Supp per ps (a i)) : Supp per ps (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using supp_zero ps
  | insert i s hi ih =>
    rw [sum_insert hi]
    exact supp_add (ha i (mem_insert_self i s)) (ih fun j hj => ha j (mem_insert_of_mem hj))

theorem supp_mul {ps qs : List P} {a b : Hist α} (ha : Supp per ps a) (hb : Supp per qs b) :
    Supp per (ps ++ qs) (a * b) := by
  classical
  intro w hw
  obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_mul.1 (MonoidAlgebra.support_coeff_mul_subset a b hw)
  rw [FreeMonoid.toList_mul, List.map_append, ha u hu, hb v hv]

theorem supp_algebraMap (c : ℂ) : Supp per [] (algebraMap ℂ (Hist α) c) := by
  classical
  intro w hw
  have h1 : (algebraMap ℂ (Hist α) c).coeff = Finsupp.single 1 c := rfl
  rw [h1] at hw
  rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hw)]
  rfl

theorem msupp_mul {n m l : Type*} [Fintype m] {ps qs : List P} {M : Matrix n m (Hist α)}
    {N : Matrix m l (Hist α)} (hM : MSupp per ps M) (hN : MSupp per qs N) :
    MSupp per (ps ++ qs) (M * N) := fun i j =>
  supp_sum _ fun k _ => supp_mul (hM i k) (hN k j)

theorem msupp_ideal {n m : Type} (C : Matrix n m ℂ) : MSupp per [] (ideal (R := Hist α) C) :=
  fun _ _ => supp_algebraMap _

section Circuit

variable {P₀ : Type*} {per : α → P₀ × ℕ}

/-- The periods of a round, latest first. -/
def roundSeq (t : P₀) : List (P₀ × ℕ) := [(t, 5), (t, 4), (t, 3), (t, 2), (t, 1), (t, 0)]

/-- **The periods of the circuit**, latest first, for the rounds `φ t`. -/
def canon : ∀ {T : ℕ}, (Fin T → P₀) → List (P₀ × ℕ)
  | 0, _ => []
  | _ + 1, φ => canon (fun t => φ t.succ) ++ roundSeq (φ 0)

theorem msupp_symRound {t : P₀} {U : ℕ → Matrix (Bits L × Unit) (Bits L × Unit) (Hist α)}
    {D : Matrix ((Toric.Edge L → F2) × Unit) ((Toric.Edge L → F2) × Unit) (Hist α)}
    (hU : ∀ k, MSupp per [(t, k)] (U k)) (hD : MSupp per [] D) (r : Anc L → F2) :
    MSupp per (roundSeq t) (symRound U D r) := by
  have h := msupp_mul hD (msupp_mul (msupp_ideal (readK r)) (msupp_mul (hU 5) (msupp_mul (hU 4)
    (msupp_mul (msupp_ideal (matchK L .west)) (msupp_mul (hU 3) (msupp_mul
      (msupp_ideal (matchK L .south)) (msupp_mul (hU 2) (msupp_mul (msupp_ideal (matchK L .north))
        (msupp_mul (hU 1) (msupp_mul (msupp_ideal (matchK L .east)) (msupp_mul (hU 0)
          (msupp_ideal (prepK L)))))))))))))
  rw [symRound]
  simpa [roundSeq] using h

theorem msupp_symMemory : ∀ {T : ℕ} {φ : Fin T → P₀}
    {U : Fin T → ℕ → Matrix (Bits L × Unit) (Bits L × Unit) (Hist α)}
    {D : Fin T → Matrix ((Toric.Edge L → F2) × Unit) ((Toric.Edge L → F2) × Unit) (Hist α)},
    (∀ t k, MSupp per [(φ t, k)] (U t k)) → (∀ t, MSupp per [] (D t)) →
    ∀ rs : Fin (T + 1) → Anc L → F2, MSupp per (canon φ) (symMemory U D rs)
  | 0, _, _, _, _, _, rs => by simpa [canon, symMemory] using msupp_ideal (per := per) _
  | _ + 1, φ, U, D, hU, hD, rs => by
    rw [symMemory, canon]
    exact msupp_mul (msupp_symMemory (φ := fun t => φ t.succ) (fun t k => hU t.succ k)
      (fun t => hD t.succ) _) (msupp_symRound (hU 0) (hD 0) _)

/-- **The words of the circuit list its periods once each, latest first.** -/
theorem msupp_symKraus [NeZero L] {B : Type} (M : InvariantMachine 2 B) (ℓ : ℕ)
    {φ : Fin T → P₀} {U : Fin T → ℕ → Matrix (Bits L × Unit) (Bits L × Unit) (Hist α)}
    {D : Fin T → Matrix ((Toric.Edge L → F2) × Unit) ((Toric.Edge L → F2) × Unit) (Hist α)}
    (hU : ∀ t k, MSupp per [(φ t, k)] (U t k)) (hD : ∀ t, MSupp per [] (D t))
    (rs : Fin (T + 1) → Anc L → F2) : MSupp per (canon φ) (symKraus M ℓ U D rs) := by
  rw [symKraus]
  simpa using msupp_mul (msupp_ideal (per := per) _) (msupp_symMemory hU hD rs)

end Circuit

end LocalDecoder.Sweep.Circuit
