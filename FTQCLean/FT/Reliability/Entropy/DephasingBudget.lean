/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.FT.Reliability.Entropy.EntropyBudget
import FTQCLean.FT.Reliability.Entropy.EntropyTensor

/-!
# The cost of the coherent information surviving a sequence of phase flips

The control at step t can attach r(t) zero qubits, apply an arbitrary
joint unitary and discard r(t) qubits. The coefficient of the surviving
information is 1 + ∑ (v(t)⁻² - 1), where v(t) is the coherence multiplier.
All entropies are in nats.
-/

open Matrix DephasingStorage
open scoped ComplexOrder

namespace Reliability.Budget

noncomputable section

variable {d n k r e : ℕ}

/-- The basis of the register of dimension d and k work qubits. -/
abbrev Wires (d k : ℕ) := Fin d × Fin (2 ^ k)

/-- A control on the data and the supplied zeros. -/
abbrev Gate (d k : ℕ) := Matrix (Wires d k) (Wires d k) ℂ

/-- The Kraus operator labelled by z is the slice from auxiliary input
zero to auxiliary output z. -/
def fresh (U : Gate d k) : KrausFamily (Fin d) (Fin d) where
  Index := Fin (2 ^ k)
  op z i j := U (i, z) (j, 0)

theorem fresh_tp {U : Gate d k} (hu : Uᴴ * U = 1) : (fresh U).IsTP := by
  rw [KrausFamily.isTP_iff_effect_eq_one, ← KrausFamily.conjTranspose_stinespring_mul]
  ext i j
  have h := congrArg (fun M ↦ M (i, (0 : Fin (2 ^ k))) (j, 0)) hu
  simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply, Prod.mk.injEq, and_true] at h
  exact h

theorem fresh_cost {u : ℕ → ℕ} (U : ∀ t, Gate d (u t)) (t : ℕ) :
    cost (fun j ↦ fresh (U j)) t = u t * Real.log 2 := by
  change Real.log (Fintype.card (Fin (2 ^ u t))) = _
  rw [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]

/-- The price of one nat of coherent information at each noise step. -/
def price (v : ℝ) : ℝ := (v ^ 2)⁻¹ - 1

theorem price_nonneg {v : ℝ} (hv : 0 < v) (hw : v ≤ 1) : 0 ≤ price v :=
  sub_nonneg.mpr (one_le_inv₀ (by positivity : 0 < v ^ 2) |>.mpr (by nlinarith))

/-- The physical bound, allowing arbitrary control unitaries, arbitrary
numbers of auxiliary qubits and arbitrary decoding dimension. -/
theorem dephasing {v : ℕ → ℝ} (hv : ∀ t, 0 < v t) (hw : ∀ t, v t ≤ 1)
    {u : ℕ → ℕ} {U : ∀ t, Gate (2 ^ n) (u t)} (hu : ∀ t, (U t)ᴴ * U t = 1)
    {ρ : State r (2 ^ n)} (hp : ρ.PosSemidef) (ht : ρ.trace = 1)
    (T : ℕ) {D : Map (2 ^ n) e} (hd : IsKrausCPTP D) :
    (1 + ∑ t ∈ Finset.range T, price (v t)) *
        coherentInfo (idTensorMap D
          (run (fun t ↦ dephN (v t) n) (fun t ↦ fresh (U t)) ρ T)) ≤
      ((n : ℝ) + ∑ t ∈ Finset.range T, (u t : ℝ)) * Real.log 2 - stateEntropy ρ := by
  have hn := fun t ↦ isKrausCPTP_dephN (by linarith [hv t] : -1 ≤ v t) (hw t) n
  have h := support hn (fun t ↦ fresh_tp (hu t)) hp ht T hd (fun t ↦ price (v t)) (fun _ ↦ 0)
    (fun t ↦ price_nonneg (hv t) (hw t)) (by
      intro t A ha he
      rw [add_zero]
      exact Entropy.charge (hv t) (hw t) ha he)
  simp only [Finset.sum_const_zero, add_zero, fresh_cost, Nat.cast_pow, Nat.cast_ofNat,
    Real.log_pow, ← Finset.sum_mul] at h
  linarith

private theorem single_tp {U : Matrix (Fin d) (Fin d) ℂ}
    (hu : Uᴴ * U = 1) : (KrausFamily.single U).IsTP := by
  rw [KrausFamily.isTP_iff_effect_eq_one]
  change (∑ _ : Unit, Uᴴ * U) = 1
  rw [Fintype.sum_unique, hu]

private theorem single_map (U : Matrix (Fin d) (Fin d) ℂ) :
    (KrausFamily.single U).map = singleKrausMap U := by
  ext1 A
  simp [KrausFamily.map_apply, KrausFamily.single, singleKrausMap_apply]

/-- The statement in terms of FTQCLean's storage evolution without any supply. -/
theorem closed {v : ℕ → ℝ} (hv : ∀ t, 0 < v t) (hw : ∀ t, v t ≤ 1)
    {U : ℕ → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} (hu : ∀ t, (U t)ᴴ * U t = 1)
    {ρ : State r (2 ^ n)} (hp : ρ.PosSemidef) (ht : ρ.trace = 1)
    (T : ℕ) {D : Map (2 ^ n) e} (hd : IsKrausCPTP D) :
    (1 + ∑ t ∈ Finset.range T, price (v t)) *
        coherentInfo (idTensorMap D (storageState v U ρ T)) ≤
      (n : ℝ) * Real.log 2 - stateEntropy ρ := by
  have hn := fun t ↦ isKrausCPTP_dephN (by linarith [hv t] : -1 ≤ v t) (hw t) n
  have h := support hn (fun t ↦ single_tp (hu t)) hp ht T hd (fun t ↦ price (v t)) (fun _ ↦ 0)
    (fun t ↦ price_nonneg (hv t) (hw t)) (by
      intro t A ha he
      rw [add_zero]
      exact Entropy.charge (hv t) (hw t) ha he)
  have hc (t : ℕ) : cost (fun i ↦ KrausFamily.single (U i)) t = 0 := by
    change Real.log (Fintype.card Unit) = 0
    simp
  have he : run (fun t ↦ dephN (v t) n) (fun i ↦ KrausFamily.single (U i)) ρ T =
      storageState v U ρ T := by
    clear h
    induction T with
    | zero => rfl
    | succ T ih => rw [run, storageState, single_map, ih]
  simpa only [he, hc, Finset.sum_const_zero, add_zero, Nat.cast_pow, Nat.cast_ofNat,
    Real.log_pow] using h

end

end Reliability.Budget
