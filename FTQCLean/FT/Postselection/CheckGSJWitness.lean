/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Postselection.CheckGSJBound

/-!
# The GSJ bound is not vacuous: two faults give a wrong magic component

The fault terms `141` (`X` on qubit 3 after the second CNOT layer) and `535` (`Y` on qubit 7
just before the final `T` layer). Together they act on the data as `F0 = X_{4,5,6} Z_5` (labels
of `tri7`) between the `T` layers (`out_pair`), and the output has the component `8` along the
code vector `|0̄⟩ - ω⁷ |1̄⟩`, orthogonal to the magic state (`wrong_pair`). This is the
mechanism of Chan, Strikis, Sun, Cai (arXiv:2609.17706).
-/

open Matrix Finset Pauli Cultivation ColorCode2D GSJCertificate CheckCircuit CheckGSJ
  CheckGSJBound

namespace CheckGSJWitness

/-- The data frame of the two faults. -/
def F0 : Pauli (Fin 7) := ⟨![0, 0, 0, 0, 1, 1, 1], ![0, 0, 0, 0, 0, 1, 0], 0⟩

/-- `X` on qubit 3 and `Y` on qubit 7 (up to phase). -/
def X3 : Pauli (Fin 13) := GSJCertificate.single 3 1 0
def Y7 : Pauli (Fin 13) := GSJCertificate.single 7 1 1

/-- The two fault terms. -/
def S2 : Finset (Fin N) := {141, 535}

theorem ins_S2 : ins S2 = fun b n => if (b, n) = (true, 9) then toMatrix X3
    else if (b, n) = (false, 12) then toMatrix Y7 else 1 := by
  have h1 : fault 141 = ((true, 9), X3) := by decide +kernel
  have h2 : fault 535 = ((false, 12), Y7) := by decide +kernel
  funext b n
  have key : ∀ k : Fin N, (k ∈ S2 ∧ (fault k).1 = (b, n)) ↔
      ((k = 141 ∧ (b, n) = (true, 9)) ∨ (k = 535 ∧ (b, n) = (false, 12))) := fun k => by
    simp only [S2, mem_insert, mem_singleton]
    constructor
    · rintro ⟨rfl | rfl, h⟩
      · rw [h1] at h; exact Or.inl ⟨rfl, h.symm⟩
      · rw [h2] at h; exact Or.inr ⟨rfl, h.symm⟩
    · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩)
      · exact ⟨Or.inl rfl, by rw [h1, h]⟩
      · exact ⟨Or.inr rfl, by rw [h2, h]⟩
  have hl : ∀ k : Fin N, (List.finRange N).filter (· = k) = [k] := fun k => by
    rw [List.filter_eq, List.count_eq_one_of_mem (List.nodup_finRange N) (List.mem_finRange k)]
    rfl
  simp only [ins, key]
  split_ifs with ha hb
  · simp [ha, hl, h1]
  · simp [hb, hl, h2]
  · simp [ha, hb]

/-- **The two faults act as `F0` between the `T` layers.** -/
theorem out_pair : out S2 = tN *ᵥ (toMatrix F0 *ᵥ (tNᴴ *ᵥ mag)) := by
  have hP : ∃ P, prop (true, 9) (X3) = some P ∧ (Y7 * P).z ∘ pq = 0 ∧
      restr (Y7 * P) = F0 := by
    rcases h : prop (true, 9) (X3) with _ | P
    · exact absurd h (by decide +kernel)
    · have : ((Y7 * P).z ∘ pq = 0 ∧ restr (Y7 * P) = F0) := by
        have hh : (prop (true, 9) (X3)).map (fun P => decide
            ((Y7 * P).z ∘ pq = 0 ∧ restr (Y7 * P) = F0)) = some true := by
          decide +kernel
        rw [h] at hh; simpa using hh
      exact ⟨P, rfl, this⟩
  obtain ⟨P, hp, hz, hr⟩ := hP
  have hfull : full S2 = toMatrix Y7 * kOp (true, 9) (X3) := by
    simp only [full, ins_S2, Prod.mk.injEq, Bool.false_eq_true, false_and, ↓reduceIte, true_and,
      Bool.true_eq_false]
    rw [run_single gB _ 12 (by decide), run_single gA _ 9 (by decide)]
    simp [kOp, show gB.drop 12 = [] from rfl, show gB.take 12 = gB from rfl,
      CliffordCircuit.toMatrix, Matrix.mul_assoc]
  have h1 := kOp_lift (true, 9) (X3)
  rw [hp] at h1
  rw [out, hfull, ← mulVec_mulVec, h1, mulVec_mulVec, ← map_mul, toMatrix_mulVec_lift _ hz, hr,
    readout_lift, mulVec_smul, smul_smul]
  norm_num

end CheckGSJWitness
