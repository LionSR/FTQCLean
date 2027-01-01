/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Flag.Codes.Shor
import FTQCLean.FT.Flag.Correction.Protocol
import FTQCLean.Codes.Quantum.Small.CanonicalCodes

/-!
# A fault-tolerant protocol for Shor's code with flag error correction

The flagged circuits of `FTQCLean.FT.Flag.Codes.Shor` measure the check generators of Shor's code
`Shor913.code` (the rows of `Shor913.HX` and `Shor913.HZ`). This file identifies the stabilizer
space of the flag gadget with that of the code and builds the protocol of Theorem 13.3 for `t = 1`
with flag error correction with repeated syndromes and the lookup decoder as its EC gadget,
together with its locations; Theorem 14.6 then gives one level of the threshold theorem for it.

## Main statements

* `PauliFrame.span_range_eq_of_forall_exists`: families with the same values span the same space.
* `PauliFrame.FlagShor.hat_code`: the stabilizer space of `Shor913.code` is that of the flag
  gadget.
* `PauliFrame.FlagShor.shorProtocol`, `PauliFrame.FlagShor.shorLocations`,
  `PauliFrame.FlagShor.shorProtocol_levelReduces`.

Sources: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft),
Theorems 13.3, 14.6; R. Chao and B. W. Reichardt, *Quantum error correction with only two extra
qubits*, Phys. Rev. Lett. 121, 050502 (2018), arXiv:1705.02329.
-/

namespace PauliFrame

/-- Two families with the same set of values span the same subspace. -/
theorem span_range_eq_of_forall_exists {ι κ κ' : Type*} {f : κ → Symp ι F2}
    {g : κ' → Symp ι F2} (h₁ : ∀ i, ∃ j, f i = g j) (h₂ : ∀ j, ∃ i, g j = f i) :
    Submodule.span F2 (Set.range f) = Submodule.span F2 (Set.range g) := by
  congr 1
  ext v
  constructor
  · rintro ⟨i, rfl⟩
    obtain ⟨j, hj⟩ := h₁ i
    exact ⟨j, hj.symm⟩
  · rintro ⟨j, rfl⟩
    obtain ⟨i, hi⟩ := h₂ j
    exact ⟨i, hi.symm⟩

namespace FlagShor

open Shor913

theorem checks_mem : ∀ i : Fin 2 ⊕ (Fin 3 × Fin 2),
    ∃ j : Fin 8, (CSSCode.checkGenerators HX HZ i).toSymp = (circ j).pauli := by
  decide +kernel

theorem circ_mem : ∀ j : Fin 8,
    ∃ i : Fin 2 ⊕ (Fin 3 × Fin 2), (circ j).pauli = (CSSCode.checkGenerators HX HZ i).toSymp := by
  decide +kernel

/-- **The stabilizer space of Shor's code is that of the flag gadget.** -/
theorem hat_code : Shor913.code.hat = shorV :=
  (CSSCode.ofCheck_isGeneratedBy HX HZ HX_mul_transpose_HZ).hat_eq.trans
    (span_range_eq_of_forall_exists checks_mem circ_mem)

/-- **The protocol of Theorem 13.3 for Shor's code with flag error correction.** -/
noncomputable def shorProtocol : FTProtocol Shor913.code logicalFrame 1 :=
  flagProtocol logicalFrame distGE_code 0 (by norm_num) circ 8 hat_code.symm cs dist_single
    dist_flag

/-- **The locations of the protocol for Shor's code with flag error correction.** -/
noncomputable def shorLocations :
    shorProtocol.Locations (FlagLe (Fin 3 × Fin 3) 8 6)
      (VerPrepLoc (Fin 3 × Fin 3) ((1 + 1) * (1 + 1)) (zeroGenCount logicalFrame) 1)
      (VerLg (Fin 3 × Fin 3) ((1 + 1) * (1 + 1)) (cliffGenBound Shor913.code) 1)
      (VerLm (Fin 3 × Fin 3) ((1 + 1) * (1 + 1)) (zeroGenCount logicalFrame) 1) :=
  flagLocations logicalFrame distGE_code 0 (by norm_num) circ 8 hat_code.symm cs dist_single
    dist_flag

set_option synthInstance.maxSize 2000 in
/-- **Theorem 14.6 for the protocol for Shor's code with flag error correction.** -/
theorem shorProtocol_levelReduces {n : ℕ} (c : Fin n → FTProtocol.GateLabel (Fin 1))
    (hdet : (shorProtocol.toLocated distGE_code shorLocations).IsDeterministic c)
    (I : Type*) [Fintype I] {q : ℝ} (hq : 0 ≤ q) :
    LevelReduces I ((shorProtocol.toLocated distGE_code shorLocations).ftCircuit c hdet)
      ((shorProtocol.toLocated distGE_code shorLocations).logCircuit c) q
      ((flagExRecSize Shor913.code logicalFrame 8 6).choose (1 + 1) * q ^ (1 + 1)) :=
  shorProtocol.levelReduces distGE_code shorLocations c hdet I
    (exRecSizeLE_flag logicalFrame 8 6) hq

end FlagShor

end PauliFrame
