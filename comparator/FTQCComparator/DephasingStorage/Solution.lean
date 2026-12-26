/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Assumptions.DephasingStorage

/-!
# Solution: the storage time under dephasing without fresh qubits

Ben-Or, Gottesman and Hassidim, *Quantum refrigerator*, arXiv:1301.1995, Theorem 5.2, bound the
time for which `n` qubits without fresh qubits can store half of an EPR pair under dephasing by
`O(n ^ 3)`, and ask whether the bound can be improved. The statements below give `O(n / p)`.

The model (`DephasingStorage.storageState`, in `FTQCLean.FT.Assumptions.DephasingStorageDefs`):
a reference `Fin r` that is never touched and a register of `n` qubits `Fin (2 ^ n)`; at step `t`
an arbitrary unitary `U t` on the register, then dephasing with contraction factor `c t` on every
qubit, `c t = 1 - 2 p` for the channel `ρ ↦ (1 - p) ρ + p Z ρ Z`. After `T` steps an arbitrary
channel `Dec` (a decoder) acts on the register. `coherentInfo ρ = S(ρ_Q) - S(ρ_{RQ})` is the
coherent information from the reference to the output, in nats; it is `log 2` for a perfectly
stored qubit.

Each statement is copied from `Challenge.lean` and proved by the theorem of the library.
-/

open Matrix
open scoped ComplexOrder

namespace FTQCComparator

/-- **The entropy budget of storage under dephasing.** With dephasing contraction factors
`0 ≤ c t ≤ 1` and any unitaries, every decoding after `T` steps has
`(1 + ∑_{t < T} (1 - c t)) I_c ≤ n log 2 - S(ρ₀)`. -/
theorem bgh_storage_bound {r n : ℕ} {c : ℕ → ℝ} {U : ℕ → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    {ρ₀ : Matrix (Fin r × Fin (2 ^ n)) (Fin r × Fin (2 ^ n)) ℂ}
    (hc0 : ∀ t, 0 ≤ c t) (hc1 : ∀ t, c t ≤ 1) (hU : ∀ t, (U t)ᴴ * U t = 1)
    (hρ₀ : ρ₀.PosSemidef) (hρ₀1 : ρ₀.trace = 1) (T : ℕ) {dQ : ℕ}
    {Dec : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ →ₗ[ℂ] Matrix (Fin dQ) (Fin dQ) ℂ}
    (hDec : IsKrausCPTP Dec) :
    (1 + ∑ t ∈ Finset.range T, (1 - c t)) *
        coherentInfo (idTensorMap Dec (DephasingStorage.storageState c U ρ₀ T)) ≤
      n * Real.log 2 - stateEntropy ρ₀ :=
  DephasingStorage.storage_bound hc0 hc1 hU hρ₀ hρ₀1 T hDec

/-- **The storage time is `O(n / p)`.** Under dephasing with probability `0 ≤ p ≤ 1/2` at every
step, if some decoding after `T` steps keeps a coherent information `I_c ≥ κ > 0`, then
`2 p T ≤ n log 2 / κ - 1`. -/
theorem bgh_storage_time_bound {r n : ℕ} {U : ℕ → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    {ρ₀ : Matrix (Fin r × Fin (2 ^ n)) (Fin r × Fin (2 ^ n)) ℂ} {p κ : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) (hκ : 0 < κ) (hU : ∀ t, (U t)ᴴ * U t = 1)
    (hρ₀ : ρ₀.PosSemidef) (hρ₀1 : ρ₀.trace = 1) (T : ℕ) {dQ : ℕ}
    {Dec : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ →ₗ[ℂ] Matrix (Fin dQ) (Fin dQ) ℂ}
    (hDec : IsKrausCPTP Dec)
    (hI : κ ≤ coherentInfo (idTensorMap Dec (DephasingStorage.storageState (fun _ => 1 - 2 * p)
      U ρ₀ T))) :
    2 * p * T ≤ n * Real.log 2 / κ - 1 :=
  DephasingStorage.storage_time_bound hp0 hp1 hκ hU hρ₀ hρ₀1 T hDec hI

end FTQCComparator
