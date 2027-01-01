/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.FT.Reliability.Storage.BurstProfile
import FTQCLean.FT.Reliability.Storage.ControlledHistories
import FTQCLean.FT.Reliability.Storage.RateOptimum
import FTQCLean.Codes.Quantum.Small.CanonicalCodes
import FTQCLean.Stabilizer.Hilbert.Detection

/-!
# Four fresh qubits per round on the five-qubit register

For the uniform test on errors at one unknown site, the linear
polynomial 4−x is bounded in absolute value by one at weights 3, 4, 5.
Consequently the output gauge dimension is at least sixteen times
the input dimension for any encoding of one qubit. Equality follows
from the existence of the cyclic five-qubit code.

Thus even a controller acting on the entire register has to supply
at least four pure qubits after every round except the last. The
last round has a free decoder. The result optimizes over encoders,
intermediate channels and decoders.
-/

open Matrix Polynomial

namespace Reliability.ExactMemory.LocalFaults.Five

open Harper FiveQubit513

variable {g m k : ℕ}

theorem size : Fintype.card (Word (Fin 5)) = 32 := by
  simp [Word, ZMod.card]

private theorem lower (hp : 0 < profile F2 (test (Fin 5) 1) g) :
    16 * g ≤ profile F2 (test (Fin 5) 1) g := by
  let p : ℝ[X] := C 4 - X
  have hd : p.natDegree ≤ 1 :=
    (natDegree_sub_le _ _).trans (by rw [natDegree_C, natDegree_X]; decide)
  have he := profile_polynomial hp hd (by
    intro j hl hu
    rw [Fintype.card_fin] at hu
    have hl' : (3 : ℝ) ≤ j := by exact_mod_cast (show 3 ≤ j by omega)
    have hu' : (j : ℝ) ≤ 5 := by exact_mod_cast hu
    unfold p
    rw [eval_sub, eval_C, eval_X, abs_le]
    constructor <;> linarith)
  norm_num [p] at he
  exact_mod_cast he

theorem unique (hp : 0 < profile F2 (test (Fin 5) 1) g) :
    g = 1 ∧ profile F2 (test (Fin 5) 1) g = 16 := by
  have hf := (imageSize_of_pos hp).output_fits.2
  rw [size, show Fintype.card F2 = 2 from ZMod.card _] at hf
  have hg := (imageSize_of_pos hp).1
  have hl := lower hp
  omega

/-- All input dimensions and the exact output dimension. -/
theorem profile_eq (g : ℕ) :
    profile F2 (test (Fin 5) 1) g = if g = 1 then 16 else 0 := by
  split
  · subst g
    apply (unique _).2
    exact profile_pos (Q := cyclic.codeSpace)
      (by rw [StabCode.finrank_codeSpace, numLogical_cyclic, pow_one, ZMod.card])
      (StabCode.distGE_codeSpace_iff.mpr distGE_cyclic)
  rename_i h
  exact Nat.eq_zero_of_not_pos fun hp ↦ h (unique hp).1

theorem fits (m : ℕ) : Fits F2 (Word (Fin 5)) m ↔ 0 < m ∧ m ≤ 16 := by
  rw [Fits, size, show Fintype.card F2 = 2 from ZMod.card _]
  omega

theorem step_iff : Step F2 g (fresh (tp (Fin 5) 1) k) m ↔
    g = 1 ∧ 0 < m ∧ m ≤ 16 ∧ 16 ≤ m * 2 ^ k := by
  rw [fresh_step_iff, fits, profile_eq]
  by_cases hg : g = 1 <;> simp [hg, and_assoc]

private theorem cost (k : ℕ) : 16 ≤ 2 ^ k ↔ 4 ≤ k := by
  change (2 : ℕ) ^ 4 ≤ 2 ^ k ↔ 4 ≤ k
  exact Nat.pow_le_pow_iff_right (by decide : 1 < 2)

theorem return_iff : Returns F2 g [fresh (tp (Fin 5) 1) k] ↔ g = 1 ∧ 4 ≤ k := by
  rw [returns_singleton_iff, step_iff]
  by_cases hg : g = 1 <;> simp [hg, cost]

/-- Every intervention before the last decoding needs at least four
fresh qubits. Extra qubits supplied earlier cannot reduce that cost. -/
theorem protects {ks : List ℕ} :
    Protects F2 g ((k :: ks).map (fresh (tp (Fin 5) 1))) ↔
      g = 1 ∧ ∀ j ∈ (k :: ks).dropLast, 4 ≤ j := by
  induction ks generalizing g k with
  | nil =>
    rw [protects_iff, List.map_cons, stores_cons]
    simp only [List.map_nil, stores_nil, step_iff, size, show Fintype.card F2 = 2 from ZMod.card _,
      fits, List.dropLast_singleton, List.not_mem_nil, false_implies, implies_true, and_true]
    constructor
    · rintro ⟨_, hh, _⟩
      exact hh.1
    rintro rfl
    exact ⟨16, ⟨rfl, by decide, le_rfl, Nat.le_mul_of_pos_right _ (by positivity)⟩,
      ⟨by decide, le_rfl⟩, le_rfl⟩
  | cons j ks ih =>
    rw [protects_iff, List.map_cons, stores_cons]
    simp only [← protects_iff, ih, step_iff, List.dropLast_cons_cons, List.forall_mem_cons]
    constructor
    · rintro ⟨m, ⟨hg, _, _, hm⟩, rfl, hs⟩
      exact ⟨hg, (cost _).mp (by simpa using hm), hs⟩
    rintro ⟨hg, hk, hs⟩
    exact ⟨1, ⟨hg, by decide, by decide, by simpa using (cost k).mpr hk⟩, rfl, hs⟩

/-- The same criterion holds for arbitrary coherent combinations of
fault histories with the chosen controls. -/
theorem defends {ks : List ℕ} :
    Defends F2 g ((k :: ks).map (fresh (tp (Fin 5) 1))) ↔
      g = 1 ∧ ∀ j ∈ (k :: ks).dropLast, 4 ≤ j :=
  defends_iff.trans protects

/-- The optimal period has one round, and the zero potential proves
that even the mean cost cannot be reduced. -/
theorem optimal : OptimalPeriod F2 (tp (Fin 5) 1) 1 [4] := by
  refine ⟨by decide, ?_, return_iff.mpr ⟨rfl, le_rfl⟩, ?_, ?_⟩
  · rw [size, show Fintype.card F2 = 2 from ZMod.card _]
    decide
  · intro j
    cases j <;> simp
  refine ⟨fun _ ↦ 0, fun i j ↦ ?_⟩
  have hi := (unique i.property).1
  have hj := (unique j.property).1
  simp only [edge, charge, hi, hj, profile_eq]
  decide

end Reliability.ExactMemory.LocalFaults.Five
