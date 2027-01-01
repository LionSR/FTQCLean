/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Circuit.RecordEffect
import FTQCLean.Machine.Transport.Dephasing.MaskedLayer

/-!
# Exact word probabilities conditional on a mask history

The hidden phase word is averaged inside each history. Reading one more
operation and summing its measured bits preserves the prefix probability
for every choice of the new mask. This also holds for zero-probability
histories, so no division by a conditional probability is needed.
-/

open Matrix Finset FlatCircuit
open scoped ComplexOrder

namespace AtomArray.Transport.MaskedLayer

variable {A M : Type} [Fintype A] [DecidableEq A] [AddCommMonoid M] [Module ℝ M]

theorem mix_append (L R : List (MaskedLayer A)) (F : FlatCircuit A → M) :
    mix (L ++ R) F = mix L (fun m => mix R (fun n => F (m ++ n))) := by
  induction L generalizing F with
  | nil => simp [mix]
  | cons B L ih => simp only [List.cons_append, mix, ih, List.append_assoc]

/-- Probability of word `s` from basis input `x` conditional on the list of masks. -/
noncomputable def recordMass (L : List (MaskedLayer A)) (x : A → F2) (s : List F2) : ℝ :=
  mix L (fun m => (m.recordEffect s x x).re)

theorem recordMass_nonneg (L : List (MaskedLayer A)) (x : A → F2) (s : List F2) :
    0 ≤ recordMass L x s := by
  rw [← mix_const L (0 : ℝ)]
  exact mix_le L _ _ fun m _ => (m.recordEffect_pos s).diag_nonneg.1

@[simp] theorem recordMass_nil (x : A → F2) : recordMass [] x [] = 1 := by
  simp [recordMass, mix, recordEffect, recordPull_nil]

private theorem suffix {k : ℕ} (m n : FlatCircuit A) (hn : n.MeasHermitian)
    (hk : n.numMeas = k) (x : A → F2) (s : List F2) :
    ∑ a : Fin k → F2, ((m ++ n).recordEffect (s ++ List.ofFn a) x x).re =
      (m.recordEffect s x x).re := by
  subst k
  rw [← Complex.re_sum, ← Matrix.sum_apply, sum_recordEffect_append m hn]

/-- A new phase kick and a new measurement cannot change the earlier record. -/
theorem recordMass_snoc (L : List (MaskedLayer A)) (B : MaskedLayer A)
    (x : A → F2) (s : List F2) :
    ∑ a : Fin B.gates.numMeas → F2, recordMass (L ++ [B]) x (s ++ List.ofFn a) =
      recordMass L x s := by
  unfold recordMass
  rw [← mix_sum (F := fun a m => (m.recordEffect (s ++ List.ofFn a) x x).re), mix_append]
  congr 1
  funext m
  rw [mix]
  simp only [mix]
  have he (v : A → F2) : (B.gates ++ [kick v]).MeasHermitian :=
    (measHermitian_append_iff _ _).mpr ⟨B.hermitian, trivial⟩
  have hn (v : A → F2) : (B.gates ++ [kick v]).numMeas = B.gates.numMeas := by
    rw [numMeas_append, show numMeas [kick v] = 0 from rfl, add_zero]
  simp only [suffix m _ (he _) (hn _), ← sum_smul, B.total, one_smul]

end AtomArray.Transport.MaskedLayer
