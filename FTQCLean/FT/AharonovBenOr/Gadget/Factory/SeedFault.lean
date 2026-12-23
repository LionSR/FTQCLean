/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.CoherentFourth

/-!
# Located replacements in the polynomial seed Fourier layer

The replacement acts on exactly one occupied seed site. The ideal
onsite factors at all other sites and the chronological fill remain
physical. Even an arbitrary replacement leaves the resource
supported on the zero-label code.
-/

open Matrix Finset QuantumCircuit FTQCLean.AddressedFaultSupport

namespace FTQCLean.AharonovBenOr.PreparedFactory

open FactoryProbes

variable {I : Type} [Fintype I] [DecidableEq I]
variable (p : ℕ) [Fact p.Prime] {d : ℕ}

/-- The unaffected onsite factors in the blank-input seed column. -/
noncomputable def otherSeedFactors (e : Fin d ↪ I) (j : Fin d) (x : Word I p) : ℂ :=
  ∏ i ∈ univ.erase (e j),
    (if i ∈ Set.range e then weightedFourier p 1 else 1) (x i) 0

/-- One literal onsite replacement, expressed on the blank input. -/
noncomputable def seedReplacementColumn (e : Fin d ↪ I) (j : Fin d)
    (K : Matrix (ZMod p) (ZMod p) ℂ) (x : Word I p) : ℂ :=
  K (x (e j)) 0 * otherSeedFactors p e j x

theorem seedReplacementColumn_eq (e : Fin d ↪ I) (j : Fin d)
    (K : Matrix (ZMod p) (ZMod p) ℂ) (x : Word I p) :
    seedReplacementColumn p e j K x =
      (Matrix.piKronecker (fun i => if i = e j then K else
        if i ∈ Set.range e then weightedFourier p 1 else 1)) x 0 := by
  rw [Matrix.piKronecker_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (e j))]
  simp only [seedReplacementColumn, otherSeedFactors, Pi.zero_apply]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  rw [ite_eq_right (Finset.mem_erase.mp hi).1]

/-- Putting the ideal local gate back recovers the verified seed
Fourier layer's exact blank-input column. -/
theorem seedReplacementColumn_ideal (e : Fin d ↪ I) (j : Fin d) (x : Word I p) :
    seedReplacementColumn p e j (weightedFourier p 1) x =
      (FifthPreparation.seedFourier p e).op x 0 := by
  rw [seedReplacementColumn_eq, FifthPreparation.seedFourier, UnitaryCircuit.op_onsite]
  congr 1
  funext i
  by_cases hi : i = e j
  · subst i
    simp [show e j ∈ Set.range e from ⟨j, rfl⟩]
  · rw [ite_eq_right hi]

/-- The actual native fill following the replaced onsite location. -/
noncomputable def seedReplacementLinear (α : Word I p) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (j : Fin d) :
    Matrix (ZMod p) (ZMod p) ℂ →ₗ[ℂ] (Word I p → ℂ) where
  toFun K := eval ((ZeroLabelEncoder.schedule e (ZeroLabelEncoder.encode α ha h₀ e)).map
    FeedbackGate.addressed) *ᵥ seedReplacementColumn p e j K
  map_add' K L := by
    rw [show seedReplacementColumn p e j (K + L) =
      seedReplacementColumn p e j K + seedReplacementColumn p e j L from
      funext fun x => add_mul (K (x (e j)) 0) (L (x (e j)) 0) _]
    rw [Matrix.mulVec_add]
  map_smul' c K := by
    rw [RingHom.id_apply, show seedReplacementColumn p e j (c • K) =
      c • seedReplacementColumn p e j K from
      funext fun x => mul_assoc c (K (x (e j)) 0) _]
    rw [Matrix.mulVec_smul]

theorem seedReplacement_supported (α : Word I p) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (j : Fin d) (K : Matrix (ZMod p) (ZMod p) ℂ)
    (y : Word I p) (hy : seedReplacementLinear p α ha h₀ e j K y ≠ 0) :
    y ∈ zeroLabelCode α h₀ d := by
  let gs := ZeroLabelEncoder.schedule e (ZeroLabelEncoder.encode α ha h₀ e)
  let P := FeedbackGate.schedulePerm gs
  change (eval (gs.map FeedbackGate.addressed) *ᵥ seedReplacementColumn p e j K) y ≠ 0 at hy
  rw [FeedbackGate.eval_addressed] at hy
  have hperm : (Qudit.permMatrix P *ᵥ seedReplacementColumn p e j K) y =
      seedReplacementColumn p e j K (P.symm y) := by
    rw [Matrix.mulVec, dotProduct]
    simp only [Qudit.permMatrix_apply, ← P.symm_apply_eq, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [hperm] at hy
  have hnon (i : I) (hi : i ∉ Set.range e) : P.symm y i = 0 := by
    by_contra hn
    apply hy
    have hi' : i ∈ (univ : Finset I).erase (e j) :=
      Finset.mem_erase.mpr ⟨fun he => hi ⟨j, he.symm⟩, Finset.mem_univ _⟩
    have hz : otherSeedFactors p e j (P.symm y) = 0 := by
      apply Finset.prod_eq_zero hi'
      rw [ite_eq_right hi, Matrix.one_apply, ite_eq_right hn]
    simp [seedReplacementColumn, hz]
  have he := ZeroLabelEncoder.schedule_on_seeds α ha h₀ e (P.symm y) hnon
  change P (P.symm y) = _ at he
  rw [Equiv.apply_symm_apply] at he
  rw [he]
  exact ZeroLabelEncoder.encode_mem α ha h₀ e _

end FTQCLean.AharonovBenOr.PreparedFactory
