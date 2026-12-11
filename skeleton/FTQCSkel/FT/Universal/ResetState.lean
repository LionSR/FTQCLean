/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FTQCSkel.FT.Universal.Program

/-!
# The state after the resets of a program

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 13.5 (the raw magic
states are prepared by physical locations; a faulty preparation leaves its qubit in any state,
possibly entangled with the environment) and Definition 10.2.

A program that begins with a reset of every qubit is run by a realization with block-local
faults. After the resets the memory is still `0` and the reduced state of the register is a
mixture of vectors which, at every qubit whose reset is not faulty, are `|0⟩` (after a
preparation) or `|A⟩` (after a preparation of the magic state) times a vector of the other
qubits, whatever the faults at the other resets do.

## Main statements

* `HilbertMB.MemTower.zeroAtE_mulVec`, `facTE_mulVec`: a block-local operator on other qubits
  keeps the factor at a qubit.
* `zeroAtE_prep`, `facTE_inj`: an ideal reset produces the factor.
* `exists_resetState`: the reduced state after the resets.
-/

open Finset Matrix
open scoped Kronecker

namespace HilbertMB

namespace MemTower

open HilbertStrip MemEC BlockCode

variable {Q : Type} [Fintype Q] [DecidableEq Q] {Eb : Type} [Fintype Eb]

/-- The qubit `q` of a vector of the register and the environment is in `|0⟩`, whatever the
configuration of the environment. -/
def ZeroAtE (Φ : (Q → F2) × (Q → Eb) → ℂ) (q : Q) : Prop :=
  ∀ e, DistillTower.ZeroAt (fun τ => Φ (τ, e)) q

/-- The qubit `q` of a vector of the register and the environment is in the magic state,
whatever the configuration of the environment. -/
def FacTE (Φ : (Q → F2) × (Q → Eb) → ℂ) (q : Q) : Prop :=
  ∀ e, DistillTower.FacT (fun τ => Φ (τ, e)) q

-- SKEL unit=g10.cp_reset_state size=S route=entries of K vanish unless the qubit q is unchanged
/-- A block-local operator on other qubits keeps the qubit `q` in `|0⟩`. -/
theorem zeroAtE_mulVec {K : Matrix ((Q → F2) × (Q → Eb)) ((Q → F2) × (Q → Eb)) ℂ}
    {S : Finset Q} (hK : IsBlockLocal K S) {q : Q} (hq : q ∉ S)
    {Φ : (Q → F2) × (Q → Eb) → ℂ} (h : ZeroAtE Φ q) : ZeroAtE (K *ᵥ Φ) q := by
  sorry

-- SKEL unit=g10.cp_reset_state size=M route=second clause of IsSupportedOn: K does not see q
/-- A block-local operator on other qubits keeps the qubit `q` in the magic state. -/
theorem facTE_mulVec {K : Matrix ((Q → F2) × (Q → Eb)) ((Q → F2) × (Q → Eb)) ℂ}
    {S : Finset Q} (hK : IsBlockLocal K S) {q : Q} (hq : q ∉ S)
    {Φ : (Q → F2) × (Q → Eb) → ℂ} (h : FacTE Φ q) : FacTE (K *ᵥ Φ) q := by
  sorry

-- SKEL unit=g10.cp_reset_state size=S route=entries of place1 q (ket0bra x) vanish unless τ q = 0
/-- An ideal preparation of `|0⟩` leaves its qubit in `|0⟩`, on every vector. -/
theorem zeroAtE_prep (q : Q) (x : F2) (A : Matrix (Q → Eb) (Q → Eb) ℂ)
    (Φ : (Q → F2) × (Q → Eb) → ℂ) :
    ZeroAtE ((place1 q (ket0bra x) ⊗ₖ A) *ᵥ Φ) q := by
  sorry

-- SKEL unit=g10.cp_reset_state size=M route=entries of ketAbra are magicAmp of the row; phases
/-- An ideal preparation of the magic state leaves its qubit in the magic state, on every
vector. -/
theorem facTE_inj (q : Q) (x : F2) (A : Matrix (Q → Eb) (Q → Eb) ℂ)
    (Φ : (Q → F2) × (Q → Eb) → ℂ) :
    FacTE ((place1 q (ketAbra x) ⊗ₖ A) *ᵥ Φ) q := by
  sorry

variable {Out : Type}

-- SKEL unit=g10.cp_reset_state size=L route=induction on the resets; pure decomposition of env
/-- **The reduced state after the resets** (Gottesman, Section 13.5): for a realization with
block-local faults of a program beginning with a reset of every qubit, after the resets the
memory is `0` and the reduced state of the register is a mixture of vectors `ψ k` of total
weight `1`; at every qubit whose reset is not faulty, every `ψ k` has the factor `|0⟩` (reset
by a preparation) or the magic state (reset by an injection). -/
theorem exists_resetState (q₀ : Q) (J : Finset Q) (body : List (QK Q))
    (hv : ∀ a ∈ resetKs J ++ body, a.Valid) (read : (Q → F2) → (Q → F2) → Out)
    [DecidableEq Eb] {F : Finset (Fin ((resetKs J ++ body).length + 2))}
    (r : (QSpec.ofList q₀ (resetKs J ++ body) hv read).circuit.ViewLocalRealization
      (QSpec.ofList q₀ (resetKs J ++ body) hv read).layout.blk Eb F) :
    ∃ (n : ℕ) (ψ : Fin n → (Q → F2) → ℂ),
      (fun m : Q → F2 => partialTraceRight
        (r.toViewRealization.toRealization.state (Fintype.card Q) m)) =
        (Pi.single (0 : Q → F2) (∑ k, vecMulVec (ψ k) (star (ψ k))) :
          (Q → F2) → Matrix (Q → F2) (Q → F2) ℂ) ∧
      ∑ k, ∑ τ, ‖ψ k τ‖ ^ 2 = 1 ∧
      ∀ q, (∀ j ∈ F, (j : ℕ) ≠ resetLoc q) →
        (q ∉ J → ∀ k, DistillTower.ZeroAt (ψ k) q) ∧
        (q ∈ J → ∀ k, DistillTower.FacT (ψ k) q) := by
  sorry

end MemTower

end HilbertMB
