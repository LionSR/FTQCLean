/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Assumptions.DephasingStorageCliffordFrame
import FTQCLean.Quantum.State.TraceDistanceExamples
import FTQCLean.Binary.F2

/-!
# Why every phase-noise layer contains a logical shift

This is an operator proof of the coverage step in the frame reduction
of `docs/new-results/bgh-log-clifford.tex`, Theorem `thm:frame`(d).
Complete dephasing leaves a classical memory. If all three reference
shifts were outside the column span, the resulting state would be
perfectly distinguishable from all three translates, contradicting
the Pauli bound for classical memories. Only commutation signs are used.
-/

open Matrix DephasingStorage EntropyFresh DephasingStorageClifford
open scoped Kronecker ComplexOrder

namespace DephasingStorageGeneral

variable {r n T : ℕ}

local notation "Word" => Fin r → F2
local notation "Mem" => Fin (2 ^ n)
local notation "State" => Matrix (Fin 2 × Mem) (Fin 2 × Mem) ℂ
local notation "Axis" => Matrix (Fin 2) (Fin 2) ℂ

variable {G : Fin r → Matrix (Fin 2 × Fin (2 ^ n)) (Fin 2 × Fin (2 ^ n)) ℂ}
  {V : Matrix (Fin 2) (Fin 2) ℂ} {M : Fin n → Fin r → F2} {t tX tZ : Fin r → F2}

/-- Commutation signs for a reference operator. -/
def RefSigns (G : Fin r → State) (V : Axis) (t : Word) : Prop :=
  ∀ i, onRef V * G i = (-1 : ℂ) ^ (t i).val • (G i * onRef V)

/-- Commutation signs for individual phase flips. -/
def PhaseSigns (G : Fin r → State) (M : Fin n → Word) : Prop :=
  ∀ j i, ((1 : Axis) ⊗ₖ zOp (Pi.single j 1)) * G i =
    (-1 : ℂ) ^ (M j i).val • (G i * ((1 : Axis) ⊗ₖ zOp (Pi.single j 1)))

/-- Membership in the span of the phase-flip columns. -/
def InLayer (M : Fin n → Word) (t : Word) : Prop :=
  ∃ a : Fin n → F2, ∑ j, a j • M j = t

private theorem inLayer_of_support {p : ℝ} (hu : layerLaw p M t ≠ 0) :
    InLayer M t := by
  rw [layerLaw_eq_pushforward F2.vec_add_self] at hu
  obtain ⟨v, hv, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu
  refine ⟨v, Eq.trans ?_ (Finset.mem_filter.mp hv).2⟩
  simp only [colMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases F2.eq_zero_or_eq_one (v j) with he | he <;> simp [he]

private theorem off_layer {p : ℝ} (hG : IsCommHermInvol G)
    (hV : RefSigns G V t) (hvh : V.IsHermitian) (hvs : V * V = 1)
    (ht : ¬InLayer M t) :
    let ρ := frameMix r n G (layerLaw p M)
    ρ * (onRef V * ρ * (onRef V)ᴴ) = 0 := by
  simp only [frameMix, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun x _ => ?_
  by_cases hx : layerLaw p M x = 0
  · simp [hx]
  by_cases hy : layerLaw p M y = 0
  · simp [hy]
  have hxy : x ≠ y + t := by
    intro h
    obtain ⟨a, ha⟩ := inLayer_of_support hx
    obtain ⟨b, hb⟩ := inLayer_of_support hy
    refine ht ⟨b + a, ?_⟩
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, hb, ha, h,
      ← add_assoc, F2.vec_add_self, zero_add]
  simp only [Matrix.mul_smul, Matrix.smul_mul, onRef_conj_stabState hvh hvs G t hV]
  simp only [stabState, Matrix.smul_mul, Matrix.mul_smul, stabProj_mul_ne hG hxy, smul_zero]

private theorem classical_test (hG : IsCommHermInvol G)
    (hM : PhaseSigns G M) (hV : RefSigns G V t)
    (hvh : V.IsHermitian) (hvs : V * V = 1) (ht : ¬InLayer M t)
    (hρ : (stabState r n G 0).PosSemidef) (hρ₁ : (stabState r n G 0).trace = 1) :
    helstrom V (idTensorMap (dephN 0 n) (stabState r n G 0)) = 0 := by
  let ρ := idTensorMap (dephN 0 n) (stabState r n G 0)
  have hd := idTensorMapLM_isKrausCPTP (δ := Fin 2)
    (isKrausCPTP_dephN (c := 0) (by norm_num) (by norm_num) n)
  have hp : ρ.PosSemidef := hd.map_posSemidef hρ
  have hs : ρ.trace = 1 := (hd.trace_map _).trans hρ₁
  have hu : Vᴴ * V = 1 := by rw [hvh.eq, hvs]
  have ht' : (onRef V * ρ * (onRef V)ᴴ).trace = 1 := (trace_onRef_conj hu ρ).trans hs
  have he : ρ = frameMix r n G (layerLaw (1 / 2) M) := by
    have h := idTensorMap_dephN_frameMix G M hM (1 / 2) deltaZero
    rw [show 1 - 2 * (1 / 2 : ℝ) = 0 by norm_num, show frameMix r n G deltaZero =
      stabState r n G 0 by simp [frameMix, deltaZero, ite_smul]] at h
    exact h
  have hz : ρ * (onRef V * ρ * (onRef V)ᴴ) = 0 := by
    rw [he]
    exact off_layer hG hV hvh hvs ht
  rw [helstrom, traceDistance_eq_one_of_mul_eq_zero hp
    (hp.mul_mul_conjTranspose_same _) hs ht' hz]
  norm_num

/-- A commuting frame with phase-flip and reference commutation signs
must expose at least one reference shift to the phase layer. -/
theorem PhaseSigns.cover (hM : PhaseSigns G M) (hG : IsCommHermInvol G)
    (hX : RefSigns G FinTwo.pauliX tX) (hZ : RefSigns G FinTwo.pauliZ tZ)
    (hρ : (stabState r n G 0).PosSemidef) (hρ₁ : (stabState r n G 0).trace = 1) :
    InLayer M tX ∨ InLayer M tZ ∨ InLayer M (tX + tZ) := by
  by_contra! h
  have hY : RefSigns G FinTwo.pauliY (tX + tZ) := onRef_pY_sign G tX tZ hX hZ
  have hf := pauliSum_dephN_zero_ge hρ hρ₁
  rw [pauliSum, classical_test hG hM hX pX_herm FinTwo.pauliX_mul_self h.1 hρ hρ₁,
    classical_test hG hM hY pY_herm FinTwo.pauliY_mul_self h.2.2 hρ hρ₁,
    classical_test hG hM hZ pZ_herm FinTwo.pauliZ_mul_self h.2.1 hρ hρ₁] at hf
  nlinarith only [hf, Real.sq_sqrt (by norm_num : 0 ≤ (6 : ℝ))]

end DephasingStorageGeneral
