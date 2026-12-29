/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Interruption
import FTQCLean.Circuit.RecordPull
import FTQCLean.Codes.Quantum.MaskContraction

/-!
# Conditioning on sites with complete dephasing

A layer emits a circuit, followed by a hidden phase word. A mask
specifies the sites at which its characteristic function vanishes.
The record may be processed arbitrarily at the end of a list of
such layers. The masks are fixed throughout this file.
-/

open Matrix Finset Pauli FlatCircuit KrausFamily Module

namespace AtomArray.Transport

variable {A : Type} [Fintype A] [DecidableEq A]

local notation "Bits" => A → F2
local notation "Space" => Submodule F2 (Symp A F2)
local notation "Mat" => Matrix (A → F2) (A → F2) ℂ

/-- One conditional law and its effect on X labels. -/
structure MaskedLayer (A : Type) [Fintype A] [DecidableEq A] where
  gates : FlatCircuit A
  hermitian : gates.MeasHermitian
  weight : (A → F2) → ℝ
  nonneg (x) : 0 ≤ weight x
  total : ∑ x, weight x = 1
  mask : A → F2
  kills (v : A → F2) (i : A) : mask i ≠ 0 → v i ≠ 0 →
    ∑ x, weight x * (-1 : ℝ) ^ (x ⬝ᵥ v).val = 0

namespace MaskedLayer

variable {M : Type} [AddCommMonoid M] [Module ℝ M]

/-- Conditional expectation over hidden words. -/
noncomputable def mix : List (MaskedLayer A) → (FlatCircuit A → M) → M
  | [], F => F []
  | B :: L, F => ∑ x, B.weight x • mix L (fun m => F (B.gates ++ kick x :: m))

theorem mix_map {M' : Type} [AddCommMonoid M'] [Module ℝ M']
    (L : List (MaskedLayer A)) (G : M →ₗ[ℝ] M') (F : FlatCircuit A → M) :
    mix L (fun m => G (F m)) = G (mix L F) := by
  induction L generalizing F with
  | nil => rfl
  | cons B L ih =>
    rw [mix, mix, map_sum]
    exact sum_congr rfl fun x _ => by rw [map_smul, ih]

theorem mix_sum {I : Type} [Fintype I] (L : List (MaskedLayer A)) (F : I → FlatCircuit A → M) :
    mix L (fun m => ∑ i, F i m) = ∑ i, mix L (F i) := by
  induction L generalizing F with
  | nil => rfl
  | cons B L ih =>
    rw [mix]
    simp only [mix, ih, Finset.smul_sum]
    exact sum_comm

theorem mix_const (L : List (MaskedLayer A)) (a : M) : mix L (fun _ => a) = a := by
  induction L with
  | nil => rfl
  | cons B L ih => rw [mix]; simp only [ih, ← Finset.sum_smul, B.total, one_smul]

theorem mix_le (L : List (MaskedLayer A)) (F G : FlatCircuit A → ℝ)
    (h : ∀ m, m.MeasHermitian → F m ≤ G m) : mix L F ≤ mix L G := by
  induction L generalizing F G with
  | nil => exact h [] trivial
  | cons B L ih =>
    rw [mix, mix]
    refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (ih _ _ fun m hm => ?_) (B.nonneg x)
    exact h _ ((measHermitian_append_iff _ _).mpr ⟨B.hermitian, hm⟩)

/-- Labels propagated from the end of a program to the beginning. -/
def back (L : List (MaskedLayer A)) (V : Space) : Space :=
  L.foldr (fun B W => B.gates.labelsBack (Symp.dephase B.mask W)) V

theorem back_cons (B : MaskedLayer A) (L : List (MaskedLayer A)) (V : Space) :
    back (B :: L) V = B.gates.labelsBack (Symp.dephase B.mask (back L V)) := rfl

theorem back_append (L R : List (MaskedLayer A)) (V : Space) :
    back (L ++ R) V = back L (back R V) := by simp only [back, List.foldr_append]

theorem back_pairs (L : List (MaskedLayer A)) (V : Space) :
    Symp.pairCount (back L V) ≤ Symp.pairCount V := by
  induction L with
  | nil => exact le_rfl
  | cons B L ih =>
    rw [back_cons]
    exact (labelsBack_size _ _).2.trans ((Symp.pairCount_mono (Symp.dephase_le _ _)).trans ih)

private theorem masked (B : MaskedLayer A) {V : Space} {X : Mat} (hx : X ∈ pauliSpace V) :
    (∑ x, B.weight x • (pull [kick x] X)) ∈ pauliSpace (Symp.dephase B.mask V) := by
  let W := pauliSpace (Symp.dephase B.mask V)
  refine Submodule.span_induction (p := fun Y _ => (∑ x, B.weight x • (pull [kick x] Y)) ∈ W)
    ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨P, hp, rfl⟩
    simp only [pull_kick_pauli, smul_smul, ← Finset.sum_smul]
    by_cases he : ∀ i, B.mask i ≠ 0 → P.x i = 0
    · exact W.smul_of_tower_mem _ (mem_pauliSpace ⟨hp, he⟩)
    push Not at he
    obtain ⟨i, hi, hv⟩ := he
    rw [B.kills P.x i hi hv, zero_smul]
    exact W.zero_mem
  · simp
  · intro Y Z _ _ hy hz
    simp only [map_add, smul_add, sum_add_distrib]
    exact W.add_mem hy hz
  intro c Y _ hy
  simp only [map_smul, smul_comm (B.weight _) c, ← Finset.smul_sum]
  exact W.smul_mem _ hy

private theorem record_average {I : Type} [Fintype I] (E : FlatCircuit A) (w : I → ℝ)
    (Z : I → List F2 → Mat) :
    ∑ i, w i • recordPull E (Z i) = recordPull E (fun r => ∑ i, w i • Z i r) := by
  simp only [recordPull, Finset.smul_sum, Matrix.mul_sum, Matrix.sum_mul,
    Matrix.mul_smul, Matrix.smul_mul]
  exact sum_comm

private theorem mix_record (L : List (MaskedLayer A)) (E : FlatCircuit A)
    (Z : FlatCircuit A → List F2 → Mat) :
    mix L (fun m => recordPull E (Z m)) = recordPull E (fun r => mix L (fun m => Z m r)) := by
  induction L generalizing Z with
  | nil => rfl
  | cons B L ih =>
    simp only [mix, ih]
    exact record_average E _ _

/-- Support of the averaged observable for any record-dependent test. -/
theorem mix_labels (L : List (MaskedLayer A)) {V : Space} {Z : List F2 → Mat}
    (hz : ∀ w, Z w ∈ pauliSpace V) :
    mix L (fun m => recordPull m Z) ∈ pauliSpace (back L V) := by
  induction L generalizing Z with
  | nil =>
    rw [mix, recordPull_nil]
    exact hz _
  | cons B L ih =>
    rw [back_cons, mix]
    have he (x : Bits) (m : FlatCircuit A) :
        recordPull (B.gates ++ kick x :: m) Z =
          recordPull B.gates (fun w => pull [kick x] (recordPull m (fun v => Z (w ++ v)))) := by
      rw [recordPull_append]
      refine congrArg (recordPull B.gates) (funext fun w => ?_)
      rw [show kick x :: m = [kick x] ++ m from rfl, recordPull_append,
        recordPull_unrecorded (m := [kick x]) rfl]
      rfl
    simp only [he, mix_record, record_average]
    refine recordPull_labels B.hermitian fun w => ?_
    have ha (x : Bits) : mix L (fun m =>
        pull [kick x] (recordPull m (fun v => Z (w ++ v)))) =
        pull [kick x] (mix L (fun m => recordPull m (fun v => Z (w ++ v)))) :=
      mix_map L ((pull [kick x]).restrictScalars ℝ) _
    simp only [ha]
    exact masked B (ih fun _ => hz _)

end MaskedLayer

end AtomArray.Transport
