/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.BiasedNoise.DiagonalCircuit.MXAlign
import FTQCLean.FT.Noise.BiasedNoise.BiasedCoherentExRec

/-!
# The location operators as operators of `ℓ²(Q → Bool) ⊗ H`

For the amplitude bound of part (c1) (`BiasedCoherent.norm_sum_isBad_le`) the fault-path operators
must be elements of a normed algebra. Here the bath `H` is a finite-dimensional complex inner
product space and the algebra is `R = 𝓛(ℓ²(Q → Bool) ⊗ H)`. A location operator `T l ∘ U l`
(`DiagCirc.locOp`) is linear (`locLin`), hence an element of `R` (`toR`), and the product of the
location operators in the order of a list is the run of the reversed list (`prod_map_toR`).
-/

open Finset

namespace DiagCirc

variable {Q : Type*} [Fintype Q] [DecidableEq Q] {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- The Hilbert space `ℓ²(Q → Bool) ⊗ H`. -/
abbrev HS (Q H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] : Type _ :=
  PiLp 2 fun _ : Q → Bool => H

/-- A linear map of the states as an operator of `ℓ²(Q → Bool) ⊗ H`. -/
noncomputable def toR (f : HVec Q H →ₗ[ℂ] HVec Q H) : HS Q H →L[ℂ] HS Q H :=
  LinearMap.toContinuousLinearMap
    ((WithLp.linearEquiv 2 ℂ (HVec Q H)).symm.toLinearMap ∘ₗ f ∘ₗ
      (WithLp.linearEquiv 2 ℂ (HVec Q H)).toLinearMap)

theorem toR_apply (f : HVec Q H →ₗ[ℂ] HVec Q H) (v : HS Q H) :
    toR f v = WithLp.toLp 2 (f (WithLp.ofLp v)) := rfl

/-- A location operator is linear. -/
noncomputable def locLin {L : Type*} (T : L → (Q → Bool) → H →ₗ[ℂ] H) (q₁ q₂ : L → Q)
    (two : L → Bool) (l : L) : HVec Q H →ₗ[ℂ] HVec Q H where
  toFun := locOp T q₁ q₂ two l
  map_add' Ψ Ψ' := by
    funext x
    simp only [locOp, fapp, uOp]
    split_ifs <;> simp [stepD, stepOpH, fapp, smul_add, map_add]
  map_smul' c Ψ := by
    funext x
    simp only [locOp, fapp, uOp]
    split_ifs <;> simp [stepD, stepOpH, fapp, smul_smul, map_smul, mul_comm]

/-- **The product of operators in the order of a list is the run of the reversed list.** -/
theorem prod_map_toR {L : Type*} (A : L → HVec Q H →ₗ[ℂ] HVec Q H) :
    ∀ (ord : List L) (v : HS Q H), (ord.map fun l => toR (A l)).prod v =
      WithLp.toLp 2 (runL (fun l => A l) ord.reverse (WithLp.ofLp v))
  | [], v => rfl
  | l :: ord, v => by
    rw [List.map_cons, List.prod_cons]
    change toR (A l) ((ord.map fun l => toR (A l)).prod v) = _
    rw [prod_map_toR A ord, List.reverse_cons, runL_append]
    rfl

section Paths

open BiasedCoherent

variable {R : Type*} [NormedRing R] {L : Type*} [Fintype L] [DecidableEq L]

omit [Fintype Q] [DecidableEq Q] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [FiniteDimensional ℂ H] in
/-- **The noisy operator is the sum of the fault-path operators.** -/
theorem sum_pathOp (G D O : L → R) {ord : List L} (hnd : ord.Nodup) (hall : ∀ l, l ∈ ord) :
    ∑ Φ, pathOp G D O ord Φ = (ord.map fun l => G l + D l + O l).prod := by
  have hsites : sites ord = univ := by
    ext x; rcases x with x | x <;> simp [sites, hall]
  have h := sum_prod_facS G D O ∅ ord hnd
  rw [hsites, powerset_univ] at h
  convert h using 2 with Φ _ l
  · rw [pathOp]
    congr 1
  · simp [supFac]

end Paths

section Good

open BiasedCoherent

omit [Fintype Q] [FiniteDimensional ℂ H] in
theorem locLin_congr {L : Type*} {T T' : L → (Q → Bool) → H →ₗ[ℂ] H} (q₁ q₂ : L → Q)
    (two : L → Bool) {l : L} (h : T l = T' l) : locLin T q₁ q₂ two l = locLin T' q₁ q₂ two l := by
  ext Ψ x
  simp [locLin, locOp, fapp, h]

variable {L : Type*} [Fintype L] [DecidableEq L] (q₁ q₂ : L → Q) (two : L → Bool)

omit [Fintype L] in
/-- **A fault path without non-dephasing faults is a run of location faults**: with
`G l = T^G l ∘ U l` and `D l = T^D l ∘ U l`, the factor of `l` in the fault path `Φ` is the
operator of `l` with the fault `T^D l` if `inl l ∈ Φ` and `T^G l` otherwise. -/
theorem pathOp_eq_runL (TG TD : L → (Q → Bool) → H →ₗ[ℂ] H) (O : L → HS Q H →L[ℂ] HS Q H)
    (Φ : Finset (L ⊕ L)) (hΦ : ∀ l, Sum.inr l ∉ Φ) (ord : List L) (v : HS Q H) :
    pathOp (fun l => toR (locLin TG q₁ q₂ two l)) (fun l => toR (locLin TD q₁ q₂ two l)) O ord
      Φ v = WithLp.toLp 2 (runL (locOp (fun l => if Sum.inl l ∈ Φ then TD l else TG l)
        q₁ q₂ two) ord.reverse (WithLp.ofLp v)) := by
  have h : ∀ l, fac (fun l => toR (locLin TG q₁ q₂ two l)) (fun l => toR (locLin TD q₁ q₂ two l))
      O Φ l = toR (locLin (fun l => if Sum.inl l ∈ Φ then TD l else TG l) q₁ q₂ two l) := by
    intro l
    by_cases hl : Sum.inl l ∈ Φ
    · simp only [fac, hl, hΦ l, ↓reduceIte]
      exact congrArg toR (locLin_congr q₁ q₂ two (by simp [hl]))
    · simp only [fac, hl, hΦ l, ↓reduceIte]
      exact congrArg toR (locLin_congr q₁ q₂ two (by simp [hl]))
  rw [pathOp, List.map_congr_left fun l _ => h l, prod_map_toR]
  rfl

end Good

end DiagCirc
