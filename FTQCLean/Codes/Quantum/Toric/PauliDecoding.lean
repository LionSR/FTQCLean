/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.Toric.Dual

/-!
# Decoding a joint star and plaquette record

Pairing the two defect sets independently minimizes each binary component. For a general
Pauli error we prove recovery up to global phase throughout the strict distance radius.
Its physical weight counts a site with both components present only once. Gottesman,
*Surviving as a Quantum Computer in a Classical World*, §17.2, pp. 335–336.
-/

namespace Toric

variable {L : ℕ}

/-- Physical stabilizer generators, with stars on the left and plaquettes on the right. -/
def checks (hL : 2 ≤ L) : Site L ⊕ Site L → Pauli (Edge L) :=
  CSSCode.checkGenerators (hgpHX (ringRepCheck L hL) (ringRepCheck L hL))
    (hgpHZ (ringRepCheck L hL) (ringRepCheck L hL))

theorem checks_generate (hL : 2 ≤ L) :
    (toricCode L hL).toStabCode.IsGeneratedBy (checks hL) :=
  CSSCode.ofCheck_isGeneratedBy _ _ (hgpHX_mul_hgpHZ_transpose _ _)

/-- The actual Pauli commutation record has vertex and face defects in their physical labels. -/
theorem syndrome_checks (hL : 2 ≤ L) (P : Pauli (Edge L)) :
    Pauli.syndrome (checks hL) P = Sum.elim (boundary P.z) (plaquetteBoundary P.x) := by
  rw [checks, CSSCode.syndrome_checkGenerators, checks_mulVec_eq_boundary,
    zChecks_mulVec_eq_plaquetteBoundary]

private theorem same_syndrome_iff (hL : 2 ≤ L) (C E : Pauli (Edge L)) :
    Pauli.syndrome (checks hL) C = Pauli.syndrome (checks hL) E ↔
      boundary C.z = boundary E.z ∧ plaquetteBoundary C.x = plaquetteBoundary E.x := by
  rw [syndrome_checks, syndrome_checks]
  constructor
  · intro h
    exact ⟨congrArg (· ∘ Sum.inl) h, congrArg (· ∘ Sum.inr) h⟩
  · rintro ⟨hz, hx⟩
    rw [hz, hx]

/-- For arbitrary errors and corrections, the full measured syndrome and four logical
winding parities together decide stabilizer recovery up to a global Pauli phase. -/
theorem pauliCorrection_iff (hL : 2 ≤ L) (vertexCut faceCut : Site L) (C E : Pauli (Edge L)) :
    (∃ a : ZMod 4, GenPauli.scalar a * (C * E) ∈ (toricCode L hL).toStabCode) ↔
      Pauli.syndrome (checks hL) C = Pauli.syndrome (checks hL) E ∧
        winding vertexCut C.z = winding vertexCut E.z ∧
        dualWinding faceCut C.x = dualWinding faceCut E.x := by
  rw [← StabCode.toSymp_mem_hat_iff, CSSCode.mem_hat_toStabCode, same_syndrome_iff]
  change (C.x + E.x ∈ _ ∧ C.z + E.z ∈ _) ↔ _
  rw [xCorrection_iff hL faceCut, correction_iff hL vertexCut]
  tauto

/-- Decode a raw joint measurement record using independent exhaustive minimum-weight
matchings. Return a physical Pauli representative with canonical phase. -/
def decodePauli (s : Site L ⊕ Site L → F2) : Option (Pauli (Edge L)) := do
  let z ← decodeMatching (s ∘ Sum.inl)
  let x ← decodeXMatching (s ∘ Sum.inr)
  return Pauli.ofSymp (Symp.mk x z)

/-- Physical records have even parity separately on the stars and on the plaquettes. -/
theorem decodePauli_isSome_iff (hL : 2 ≤ L) (s : Site L ⊕ Site L → F2) :
    (decodePauli s).isSome ↔ (∑ v, s (.inl v)) = 0 ∧ (∑ p, s (.inr p)) = 0 := by
  have hz := decodeMatching_eq_none_iff hL (s ∘ Sum.inl)
  have hx := decodeXMatching_eq_none_iff hL (s ∘ Sum.inr)
  cases ez : decodeMatching (s ∘ Sum.inl) <;> cases ex : decodeXMatching (s ∘ Sum.inr) <;>
    simp_all [decodePauli, Function.comp_def]

/-- The returned Pauli has exactly the input syndrome. Its X and Z component weights
are each minimal among all physical Paulis with that syndrome. -/
theorem decodePauli_even (hL : 2 ≤ L) {s : Site L ⊕ Site L → F2}
    (hz : (∑ v, s (.inl v)) = 0) (hx : (∑ p, s (.inr p)) = 0) :
    ∃ C, decodePauli s = some C ∧ Pauli.syndrome (checks hL) C = s ∧
      ∀ P, Pauli.syndrome (checks hL) P = s →
        hammingNorm C.x ≤ hammingNorm P.x ∧ hammingNorm C.z ≤ hammingNorm P.z := by
  obtain ⟨z, hdz, hsz, hwz⟩ := decodeMatching_even hL (s := s ∘ Sum.inl) hz
  obtain ⟨x, hdx, hsx, hwx⟩ := decodeXMatching_even hL (s := s ∘ Sum.inr) hx
  refine ⟨Pauli.ofSymp (Symp.mk x z), by simp [decodePauli, hdz, hdx], ?_, ?_⟩
  · rw [syndrome_checks]
    change Sum.elim (boundary z) (plaquetteBoundary x) = _
    rw [hsz, hsx]
    funext i
    cases i <;> rfl
  · intro P hP
    rw [syndrome_checks] at hP
    exact ⟨hwx P.x (congrArg (· ∘ Sum.inr) hP), hwz P.z (congrArg (· ∘ Sum.inl) hP)⟩

/-- Independent strict-radius component bounds suffice, including for errors with Y factors. -/
theorem decodePauli_corrects_components (hL : 2 ≤ L) (E : Pauli (Edge L))
    (hwx : 2 * hammingNorm E.x < L) (hwz : 2 * hammingNorm E.z < L) :
    ∃ C, decodePauli (Pauli.syndrome (checks hL) E) = some C ∧
      ∃ a : ZMod 4, GenPauli.scalar a * (C * E) ∈ (toricCode L hL).toStabCode := by
  obtain ⟨x, hx, hrx⟩ := decodeXMatching_corrects hL E.x hwx
  obtain ⟨z, hz, hrz⟩ := decodeMatching_corrects hL E.z hwz
  refine ⟨Pauli.ofSymp (Symp.mk x z), ?_, StabCode.toSymp_mem_hat_iff.mp ?_⟩
  · rw [syndrome_checks]
    change (decodeMatching (boundary E.z)).bind _ = _
    rw [hz]
    change (decodeXMatching (plaquetteBoundary E.x)).bind _ = _
    rw [hx]
    rfl
  · apply CSSCode.mem_hat_toStabCode.mpr
    change x + E.x ∈ _ ∧ z + E.z ∈ _
    rw [add_comm x, add_comm z]
    exact ⟨hrx, hrz⟩

/-- Every physical Pauli strictly below half the toric distance is corrected up to a scalar
by the decoder on the library's actual generator syndrome. -/
theorem decodePauli_corrects (hL : 2 ≤ L) (E : Pauli (Edge L)) (hw : 2 * E.weight < L) :
    ∃ C, decodePauli (Pauli.syndrome (checks hL) E) = some C ∧
      ∃ a : ZMod 4, GenPauli.scalar a * (C * E) ∈ (toricCode L hL).toStabCode := by
  have hx : hammingNorm E.x ≤ E.weight :=
    Finset.card_le_card fun _ hi => GenPauli.mem_support.mpr (Or.inl (Finset.mem_filter.mp hi).2)
  have hz : hammingNorm E.z ≤ E.weight :=
    Finset.card_le_card fun _ hi => GenPauli.mem_support.mpr (Or.inr (Finset.mem_filter.mp hi).2)
  exact decodePauli_corrects_components hL E (by omega) (by omega)

end Toric
