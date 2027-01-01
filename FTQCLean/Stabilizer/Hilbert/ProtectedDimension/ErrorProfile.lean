/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.Preparation.NoiseConverse
import FTQCLean.Stabilizer.Hilbert.ProtectedDimension.ErrorSeed
import FTQCLean.Stabilizer.Hilbert.ProtectedDimension.LocalDimension

/-!
# Exact protected dimension of every stabilizer error ball

This removes all assumptions on the weight of a generating family.
Take the periods of the list of syndromes reachable by errors on at
most `e` sites. The stabilizers blind to all these periods give the
largest seed code. Its logical distance profile at weight `2*e+q`
is exactly the protected profile of the error ball at `q > 0`.
-/

open Matrix Pauli Symp

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S T : StabCode ι} {Q N : QCode (ι → F2)} {e q K : ℕ}

namespace QCode

/-- It is enough to test Pauli errors, also for interiors of arbitrary
subspaces. -/
theorem mem_noiseInterior_iff_pauli {v : (ι → F2) → ℂ} :
    v ∈ N.noiseInterior e ↔ ∀ P : Pauli ι, P.weight ≤ e → toMatrix P *ᵥ v ∈ N := by
  refine ⟨fun h _ hp => h _ (toMatrix_mem_siteErrors hp), fun h M hm => ?_⟩
  rw [← span_toMatrix_weight_le] at hm
  induction hm using Submodule.span_induction with
  | mem _ hp =>
    obtain ⟨P, hp, rfl⟩ := hp
    exact h P hp
  | zero => rw [zero_mulVec]; exact N.zero_mem
  | add _ _ _ _ ha hb => rw [add_mulVec]; exact N.add_mem ha hb
  | smul _ _ _ hc => rw [smul_mulVec]; exact N.smul_mem _ hc

end QCode

namespace StabCode

theorem errorSpace_eq_errorSpan (S : StabCode ι) (e : ℕ) :
    S.errorSpace e = S.codeSpace.errorSpan (toMatrix '' {P : Pauli ι | P.weight ≤ e}) := by
  simp [errorSpace, QCode.errorSpan]

/-- Gottesman's coherent error space agrees with the error span of
all operators on at most `e` sites. -/
theorem errorSpace_eq_noiseBall (S : StabCode ι) (e : ℕ) :
    S.errorSpace e = S.codeSpace.noiseBall e := by
  apply le_antisymm
  · apply Submodule.span_le.2
    rintro _ ⟨P, hp, v, hv, rfl⟩
    exact QCode.mem_noiseBall (toMatrix_mem_siteErrors hp) hv
  · rw [QCode.noiseBall_gc e _ _]
    intro v hv
    exact QCode.mem_noiseInterior_iff_pauli.2 (fun _ hp =>
      toMatrix_mulVec_mem_errorSpace hp hv)

/-- The largest seed of a radius-`e` error ball is a stabilizer code. -/
theorem noiseInterior_errorSpace (S : StabCode ι) (e : ℕ) :
    (S.errorSpace e).noiseInterior e =
      (S.errorSeed {P : Pauli ι | P.weight ≤ e}).codeSpace := by
  ext v
  rw [QCode.mem_noiseInterior_iff_pauli, mem_codeSpace_errorSeed, errorSpace_eq_errorSpan]
  rfl

/-- **Exact profile at all radii.** This includes long-check codes
and errors beyond the ordinary correction radius. -/
theorem protects_errorSpace_iff_seed (hq : 0 < q) :
    (S.errorSpace e).Protects q K ↔
      K ≤ 2 ^ (S.errorSeed {P : Pauli ι | P.weight ≤ e}).distanceQubits (2 * e + q) := by
  rw [errorSpace_eq_noiseBall, QCode.protects_noiseBall_iff_interior hq,
    ← errorSpace_eq_noiseBall, noiseInterior_errorSpace, protects_codeSpace_iff]

/-- Aperiodic syndrome sets need no adjustment to the seed. -/
theorem protects_errorSpace_iff_of_periods (hq : 0 < q)
    (hp : S.errorPeriods {P : Pauli ι | P.weight ≤ e} = dual S.hat) :
    (S.errorSpace e).Protects q K ↔ K ≤ 2 ^ S.distanceQubits (2 * e + q) := by
  rw [protects_errorSpace_iff_seed hq, errorSeed_eq_self_iff.2 hp]

omit [DecidableEq ι] in
/-- The seed can only increase the predicted protected count. -/
theorem distanceQubits_le_errorSeed (S : StabCode ι) (e : ℕ) (hq : 0 < q) :
    S.distanceQubits (2 * e + q) ≤
      (S.errorSeed {P : Pauli ι | P.weight ≤ e}).distanceQubits (2 * e + q) := by
  classical
  rw [← Nat.pow_le_pow_iff_right (by decide : 2 ≤ 2), ← protects_errorSpace_iff_seed hq,
    errorSpace_eq_noiseBall]
  exact (protects_codeSpace_iff.2 le_rfl).noiseBall

end StabCode
