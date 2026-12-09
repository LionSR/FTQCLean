/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverheadAncillaTower
import FTQCLean.FT.Tower.SympGateState

/-!
# The chain of teleported gates on both sectors with ancillas from the Steane tower

The chain of teleported gates with ancillas from the Steane unencoding tower
(`CircuitMemory.IsSSFSector.gateChain_fails_le_of_steaneTower`) is stated for arbitrary
preparations `X k` and linear corrections `Λ k` of Pauli errors, with the circuit hypotheses of
each preparation, the hypothesis `h0` and three identifications as hypotheses. This file defines
the chain whose identifications hold by definition (`sympGateChain`): the ancilla residual of
stage `k` is the residual of the tower unencoding the preparation `X k`, read as a pair of Pauli
errors, its region is the bad region of the unencoding gadget in both sectors, and the correction
is `Λ k` (Gottesman, `arXiv:1310.2984v3`, Section 6, lines 441–449: a gate by teleportation
through `(I ⊗ U)(|00⟩ + |11⟩)`). For CSS gates the preparation `cssGate HX C_Z Lz` of
`FTQCLean/FT/Tower/CSSGateState.lean` discharges the circuit hypotheses and `h0`
(`cssGate_h0_symp`); the identity correction, whose ancilla is at frame level the encoded Bell
pair (`cssGate_id_mem_bellStab`), is one case.

## Main definitions

* `FTQCLean.Tower.sympGateChain`: the chain of stages whose gate of stage `k` is fed with the
  ancilla prepared by `X k` and unencoded by the Steane tower, and corrected by `Λ k`.

## Main statements

* `CSSCode.hgpHX_mulVec_eq_zero_iff`, `CSSCode.hgpHZ_mulVec_eq_zero_iff`: the kernels of the
  check matrices of `hgp H₁ H₂` are `C_X^⊥` and `C_Z^⊥`.
* `CSSCode.hgp_cssGate_id_mem_bellStab`: for `hgp H₁ H₂` and its `X` check matrix,
  `cssGate (hgpHX H₁ H₂) C_Z id` prepares the encoded Bell pair at frame level.

**Scope restriction (frame level):** the correction `Λ k` is the action of the gate on Pauli
errors; that the preparation prepares the logical state `(I ⊗ Ū)|Φ̄⟩` is not proved
(`docs/paper-gaps/gottesman_unencoding.tex`).
-/

open Finset Matrix

namespace FTQCLean.Tower

open CircuitMemory SmallSetFlip ConstantOverheadCircuit FTQCLean.Tower.Steane

/-- **The chain of stages on both sectors with ancillas from the Steane tower** (Gottesman
`1310.2984v3`, Sections 5 to 7, the ancillas of Section 6, lines 441–502). From the bits of the
stages on the two sectors `Q ⊕ Q` of a block, the stages `gate` followed by a teleported gate,
the ideal outcome strings, the initial residual and region, the corrections `Λ k` of Pauli
errors, the preparations `X k`, and, for each stage `k`, the level `n k` of the tower and the
fault path `Φ k`, the faults `F k` and the records `s k` of the tower unencoding the ancilla
prepared by `X k`: the ancilla residual of stage `k` is the residual of the tower read as a pair
of Pauli errors (`pairSymp`), its region is the region of the unencoding gadget on the fault path
in both sectors (`pairRegion`), and the correction is `Λ k`. -/
noncomputable def sympGateChain {Ω : Type*} {Q C : Type} [Fintype Q] [DecidableEq Q] {T : ℕ}
    {Out : Type} (Λ : ℕ → Symp Q F2 →ₗ[F2] Symp Q F2) (X : ℕ → OutCirc Out (Q ⊕ Q))
    (bits : Ω → ℕ → Finset (Bit (Q ⊕ Q) C T)) (gate : Finset ℕ) (ideal : ℕ → Ω → Symp Q F2)
    (init : Ω → Symp Q F2) (initReg : Ω → Finset (Q ⊕ Q)) (n : ℕ → ℕ)
    (Φ : (k : ℕ) → Ω → Finset (steaneUnenc.lev (X k) (n k)).circ.Loc)
    (F : (k : ℕ) → Ω → (steaneUnenc.lev (X k) (n k)).circ.Loc →
      Symp (steaneUnenc.lev (X k) (n k)).circ.Q F2)
    (s : (k : ℕ) → Ω → (steaneUnenc.lev (X k) (n k)).circ.Loc → F2) :
    GateChain Ω (Q ⊕ Q) C T where
  bits := bits
  gate := gate
  anc k ω := pairSymp ((steaneUnenc.lev (X k) (n k)).residual
    (steaneUnenc.frLev (X k) decTrX decTrZ (n k)) (F k ω) (s k ω))
  ancReg k ω := pairRegion ((steaneUnenc.unencodeGadget 1 (X k) (n k)).region (Φ k ω))
  ideal := ideal
  corr k := Λ k
  init := init
  initReg := initReg

end FTQCLean.Tower

namespace CSSCode

open CircuitMemory FTQCLean.Tower

variable {r₁ n₁ r₂ n₂ : Type} [Fintype r₁] [Fintype n₁] [Fintype r₂] [Fintype n₂]
  [DecidableEq r₁] [DecidableEq n₁] [DecidableEq r₂] [DecidableEq n₂]

/-- The kernel of the `X` check matrix of a hypergraph product code is exactly `C_X^⊥`. -/
theorem hgpHX_mulVec_eq_zero_iff (H₁ : Matrix r₁ n₁ F2) (H₂ : Matrix r₂ n₂ F2)
    (z : (n₁ × n₂) ⊕ (r₁ × r₂) → F2) :
    hgpHX H₁ H₂ *ᵥ z = 0 ↔ z ∈ (CSSCode.hgp H₁ H₂).C_X.dual :=
  ofCheck_mulVec_eq_zero_iff _ _ _ z

/-- The kernel of the `Z` check matrix of a hypergraph product code is exactly `C_Z^⊥`. -/
theorem hgpHZ_mulVec_eq_zero_iff (H₁ : Matrix r₁ n₁ F2) (H₂ : Matrix r₂ n₂ F2)
    (x : (n₁ × n₂) ⊕ (r₁ × r₂) → F2) :
    hgpHZ H₁ H₂ *ᵥ x = 0 ↔ x ∈ (CSSCode.hgp H₁ H₂).C_Z.dual := by
  rw [CSSCode.hgp, ofCheck_C_Z, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck]

/-- **The ancilla of the identity gate on a hypergraph product code is the encoded Bell pair at
frame level** (Gottesman `1310.2984v3`, Section 6, lines 441–449): every `Z`-type input error of
`cssGate (hgpHX H₁ H₂) C_Z id`, the ancilla of the identity gate in
`CSSCode.hgp_cssGateChain_outcome_tv_le_of_jointNoise`, propagates into the stabilizer group
`bellStab` of the encoded Bell pair of `hgp H₁ H₂`. -/
theorem hgp_cssGate_id_mem_bellStab (H₁ : Matrix r₁ n₁ F2) (H₂ : Matrix r₂ n₂ F2)
    (v : Symp (cssGate (hgpHX H₁ H₂) (CSSCode.hgp H₁ H₂).C_Z LinearMap.id).circ.Q F2)
    (hv : Symp.x v = 0) :
    Symp.comap (cssGate (hgpHX H₁ H₂) (CSSCode.hgp H₁ H₂).C_Z LinearMap.id).out
      ((cssGate (hgpHX H₁ H₂) (CSSCode.hgp H₁ H₂).C_Z LinearMap.id).circ.frag.outFrame v 0) ∈
        (CSSCode.hgp H₁ H₂).bellStab :=
  cssGate_id_mem_bellStab _ (hgpHX_mulVec_eq_zero_iff H₁ H₂) v hv

end CSSCode
