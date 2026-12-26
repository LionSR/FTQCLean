/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Pauli.Weight

/-!
# The distance condition of a stabilizer in symplectic form

The distance condition of a code asks every Pauli operator of a normalizer of small weight to lie
in the stabilizer up to a phase. The weight, the normalizer and the stabilizer up to phases depend
only on the symplectic vector, so the condition is one on symplectic vectors (Gottesman,
*Surviving as a Quantum Computer in a Classical World*, Theorem 3.4 and Theorem 8.6). This file
states it for any Pauli group `GenPauli ι φ`; the qubit, qudit and prime-power codes and the
subsystem codes are instances.
-/

namespace GenPauli

variable {ι K A : Type*} [Fintype ι] [CommRing K] [DecidableEq K] [AddCommGroup A] {φ : K →+ A}

/-- **The distance condition in symplectic form**: for a subgroup `N` whose membership is decided
by the symplectic vector, the elements of `N` of weight less than `d` have symplectic vector in `H`
exactly when the vectors of `N` of weight less than `d` lie in `H`. -/
theorem forall_weight_lt_iff_of_mem {N : Subgroup (GenPauli ι φ)} {W H : Set (Symp ι K)}
    (hN : ∀ {P : GenPauli ι φ}, P ∈ N ↔ P.toSymp ∈ W) {d : ℕ} :
    (∀ P ∈ N, P.weight < d → P.toSymp ∈ H) ↔ ∀ v ∈ W, Symp.weight v < d → v ∈ H := by
  constructor
  · intro h v hv hw
    have h1 := h (ofSymp v) (hN.2 (by rwa [toSymp_ofSymp]))
      (by rwa [weight_def, toSymp_ofSymp])
    rwa [toSymp_ofSymp] at h1
  · intro h P hP hw
    exact h _ (hN.1 hP) hw

end GenPauli
