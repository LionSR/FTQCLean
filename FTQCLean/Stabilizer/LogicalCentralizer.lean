/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.EAQECC
import FTQCLean.Stabilizer.Normalizer

/-!
# Logical Pauli pairs in a centralizer

Let `V` be a binary subspace between the stabilizer and its normalizer.
If `V` contains `r` independent logical classes, including `c` hyperbolic
pairs in its Darboux decomposition, then `k - r + c` qubits commute
with it. This is the usual symplectic dimension count for a subsystem
code, applied to a family of logical errors.
-/

open Module

namespace Symp

variable {ι : Type*} [Fintype ι] {U V : Submodule F2 (Symp ι F2)}

theorem ebitNum_mono (h : U ≤ V) : ebitNum U ≤ ebitNum V := by
  have hi : U ⊓ radical V ≤ radical U :=
    le_inf inf_le_left (inf_le_right.trans ((radical_le_dual V).trans (dual_le_dual h)))
  have h₁ := Submodule.finrank_mono hi
  have h₂ := Submodule.finrank_mono (sup_le h (radical_le V))
  have h₃ := Submodule.finrank_sup_add_finrank_inf_eq U (radical V)
  have h₄ := finrank_eq_radical_add_two_mul_ebitNum U
  have h₅ := finrank_eq_radical_add_two_mul_ebitNum V
  omega

theorem ebitNum_dual_add_finrank (V : Submodule F2 (Symp ι F2)) :
    ebitNum (dual V) + finrank F2 V = Fintype.card ι + ebitNum V := by
  have h₁ := finrank_add_finrank_dual V
  have h₂ := finrank_eq_radical_add_two_mul_ebitNum V
  have h₃ := finrank_eq_radical_add_two_mul_ebitNum (dual V)
  rw [radical_dual] at h₃
  omega

theorem ebitNum_pos_iff :
    0 < ebitNum V ↔ ∃ P Q : Pauli ι, P.toSymp ∈ V ∧ Q.toSymp ∈ V ∧ ¬Commute P Q := by
  rw [Nat.pos_iff_ne_zero, ne_eq, ebitNum_eq_zero_iff, isIsotropic_iff]
  constructor
  · intro h
    push Not at h
    obtain ⟨v, hv, w, hw, h⟩ := h
    obtain ⟨P, rfl⟩ := GenPauli.toSymp_surjective (φ := F2.toPhase) v
    obtain ⟨Q, rfl⟩ := GenPauli.toSymp_surjective (φ := F2.toPhase) w
    exact ⟨P, Q, hv, hw, mt Pauli.commute_iff.1 h⟩
  · rintro ⟨P, Q, hp, hq, h⟩ h'
    exact h (Pauli.commute_iff.2 (h' _ hp _ hq))

end Symp

namespace StabCode

open Symp

variable {ι : Type*} [Fintype ι]

theorem ebitNum_dual_hat (S : StabCode ι) : ebitNum (dual S.hat) = S.numLogical := by
  have h := ebitNum_dual_add_finrank S.hat
  rw [ebitNum_eq_zero_iff.2 S.isIsotropic_hat] at h
  have he := S.rank_add_numLogical
  rw [rank] at he
  omega

/-- The number of protected logical pairs drops as soon as a single
nontrivial logical Pauli becomes available. -/
theorem ebitNum_dual_eq_numLogical_iff {S : StabCode ι} {V : Submodule F2 (Symp ι F2)}
    (hs : S.hat ≤ V) (hv : V ≤ dual S.hat) :
    ebitNum (dual V) = S.numLogical ↔ V ≤ S.hat := by
  refine ⟨fun h => ?_, fun h => by rw [le_antisymm h hs, S.ebitNum_dual_hat]⟩
  have hrad : S.hat ≤ radical V := le_inf hs (by simpa only [dual_dual] using dual_le_dual hv)
  have h₁ := Submodule.finrank_mono hrad
  have h₂ := ebitNum_dual_add_finrank V
  have h₃ := finrank_eq_radical_add_two_mul_ebitNum V
  have h₄ := S.rank_add_numLogical
  rw [rank] at h₄
  exact (Submodule.eq_of_le_of_finrank_eq hs (by omega)).ge

end StabCode
