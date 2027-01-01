/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.CodeTests.VisibleChecks

/-!
# Tests controlled by the missing stabilizer directions

The geometry needs only an exponential charge per missing direction.
Separating this property from the spatial estimates allows the same proofs
to handle syndrome extraction, code preparation and low-energy outputs.
-/

open Real Module AtomArray.Transport.MaskedLayer

namespace AtomArray.Transport

variable {A δ B : Type} [Fintype A] [DecidableEq A] [Fintype δ] [DecidableEq δ]
  {C : StabCode δ} {M : B → Pauli δ}

/-- Every missing independent direction costs at least `η` in log score. -/
structure CheckBound (C : StabCode δ) (f : δ ↪ A) (η : ℝ) (T : FlatCircuit A → ℝ) : Prop where
  pos : 0 < η
  le_log_two : η ≤ log 2
  charge (L : List (MaskedLayer A)) :
    exp (((C.rank - finrank F2 (checks L f C) : ℕ) : ℝ) * η) * mix L T ≤ 1

/-- The normalized extraction test pays a full bit. -/
theorem CheckBound.word (hM : C.IsGeneratedBy M) (g f : δ ↪ A) (a : A → F2)
    (s : List F2 → Outside f → B → F2) (F : List F2 → Outside f → Pauli δ) :
    CheckBound C f (log 2) (wordScore M g f a s F) := by
  refine ⟨log_pos (by norm_num), le_rfl, fun L => ?_⟩
  have hm : finrank F2 (checks L f C) ≤ C.rank :=
    Submodule.finrank_mono (show checks L f C ≤ C.hat from inf_le_left)
  rw [exp_natCast_mul, exp_log (by norm_num : (0 : ℝ) < 2)]
  apply le_of_mul_le_mul_left _ (by positivity : (0 : ℝ) < 2 ^ finrank F2 (checks L f C))
  rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hm, mul_one]
  exact surviving_checks L hM g f a s F

/-- A common deficit for every test, in units of missing independent checks.
It can be fractional. This formulation allows a single geometrical estimate
to give several operational guarantees at once. -/
def CheckDeficit (C : StabCode δ) (f : δ ↪ A) (E : (FlatCircuit A → ℝ) → ℝ) (q : ℝ) : Prop :=
  ∀ ⦃η T⦄, CheckBound C f η T → E T ≤ exp (-(q * η))

theorem CheckDeficit.word {E : (FlatCircuit A → ℝ) → ℝ} {q : ℝ} {f : δ ↪ A}
    (h : CheckDeficit C f E q) (hM : C.IsGeneratedBy M)
    (g : δ ↪ A) (a : A → F2) (s : List F2 → Outside f → B → F2)
    (F : List F2 → Outside f → Pauli δ) :
    E (wordScore M g f a s F) ≤ exp (-(q * log 2)) :=
  h (CheckBound.word hM g f a s F)

end AtomArray.Transport
