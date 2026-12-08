/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.FactoryLogicalOutput
import FTQCLean.FT.AharonovBenOr.FactorySchedule

/-!
# Selected-data delay and terminal flag instrument

An ideal idle is the identity on its addressed dit. A terminal flag
operation is on the already selected flag register. Its entries are
amplitudes with the environment output fixed, not classical bit weights.
The other hardware and all earlier gates are ideal in these fault cases.
-/

open Matrix ManyBody

namespace FTQCLean.AharonovBenOr.PreparedFactory

variable {I R : Type} [Fintype I] [DecidableEq I]
variable (p : ℕ) [Fact p.Prime]

local notation "W" => I → ZMod p

/-- An arbitrary one-dit replacement of one selected-data identity
slot, applied after the coherent switch has decided the selected block. -/
noncomputable def selectedIdleFault (j : I) (K : Matrix (ZMod p) (ZMod p) ℂ) (a : W → ℂ) :
    W → ℂ :=
  placeAt j K *ᵥ a

theorem selectedIdleFault_ideal (j : I) (a : W → ℂ) :
    selectedIdleFault p j 1 a = a := by
  simp [selectedIdleFault, placeAt_one]

/-- The selected-data idle can damage one dit. Correcting the resulting
slice preserves the logical-zero fiber with the syndrome kets live. -/
theorem selectedIdleFault_corrected (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (hm : Fintype.card I = 3 * d + 1) (hd : 2 ≤ d)
    (j : I) (K : Matrix (ZMod p) (ZMod p) ℂ) (c : ℂ) :
    let S := syndromeTarget (zeroLabelCode α h₀ d).toAddSubgroup
    ∃ η : W × W → ℂ, correctSlice p α ha h₀ d (selectedIdleFault p j K (c • S)) =
      fun out => S out.1.1 * η (out.1.2, out.2) := by
  have h : ManyBody.IsSupportedOn (placeAt j K : Matrix W W ℂ) {j} :=
    (ManyBody.mem_supportedOperators_iff (X := fun _ : I => ZMod p)).mp
      (placeAt_mem_supportedOperators (X := fun _ : I => ZMod p) j K)
  dsimp only [selectedIdleFault]
  rw [Matrix.mulVec_smul, ← Matrix.smul_mulVec]
  exact correctSlice_siteErrors p α ha h₀ hm hd _ ((h.smul c).mem_weightAtMostOperators (by simp))

/-- A fixed-environment operator on one final flag dit, followed by a
computational-basis read. The surviving record and reference are indexed
by R. All other flag digits are resolved by their ideal readouts. -/
noncomputable def flagReadoutFault (j : I) (K : Matrix (ZMod p) (ZMod p) ℂ)
    (a : W → R → W → ℂ) (report : W) (r : R) : W → ℂ :=
  fun x => ∑ b, K (report j) b * a (Function.update report j b) r x

omit [Fintype I] in
theorem flagReadoutFault_ideal (j : I) (a : W → R → W → ℂ) (report : W) (r : R) :
    flagReadoutFault p j 1 a report r = a report r := by
  funext x
  simp [flagReadoutFault, Matrix.one_apply, ite_mul]

/-- The reported flag may differ from the flag used in selection.
A local readout operator combines entire earlier branch kets, and
preserves the one-site error span on their already selected outputs.
K can depend on any fixed output of the readout environment. -/
theorem flagReadoutFault_siteErrors {S : W → ℂ} (j : I)
    (K : Matrix (ZMod p) (ZMod p) ℂ) (a : W → R → W → ℂ)
    (E : W → R → Matrix W W ℂ)
    (hE : ∀ f r, E f r ∈ ManyBody.weightAtMostOperators (fun _ : I => ZMod p) 1)
    (ha : ∀ f r, a f r = E f r *ᵥ S) (report : W) (r : R) :
    ∃ F : Matrix W W ℂ, F ∈ ManyBody.weightAtMostOperators (fun _ : I => ZMod p) 1 ∧
      flagReadoutFault p j K a report r = F *ᵥ S := by
  refine ⟨∑ b, K (report j) b • E (Function.update report j b) r, ?_, ?_⟩
  · exact Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (hE _ _)
  · simp only [Matrix.sum_mulVec, Matrix.smul_mulVec]
    funext x
    simp only [flagReadoutFault, ha, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- A preparation in this model is a map from a singleton input, with
a local output ket for each environment record. Any such faulty ket can
be absorbed into the next one-dit gate furnished with the ideal zero
input. This is an exact column law. Its use at a scheduled location
also requires that the gate be the next operation on the dit. -/
theorem initialize_then_gate (K : Matrix (ZMod p) (ZMod p) ℂ) (a : ZMod p → ℂ) :
    (K * Matrix.of (fun i j : ZMod p => if j = 0 then a i else 0)) *ᵥ
      Pi.single (0 : ZMod p) 1 = K *ᵥ a := by
  rw [← Matrix.mulVec_mulVec, Matrix.mulVec_single_one]
  congr 1
  funext i
  change (if (0 : ZMod p) = 0 then a i else 0) = a i
  exact ite_eq_left rfl


/-- The actual input block after one faulty seed initialization.
Every other initialized dit is in the computational zero state. -/
noncomputable def seedInitializationKet (i : I) (a : ZMod p → ℂ) : W → ℂ :=
  fun x => ∏ k, if k = i then a (x k) else (Pi.single (0 : ZMod p) 1 : ZMod p → ℂ) (x k)

/-- The first gate on a seed dit is its onsite Fourier. A fault in
preparing that dit therefore reduces exactly to an already modeled
replacement of that Fourier, including after the full native fill. -/
theorem seedInitialization_eq (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (j : Fin d) (a : ZMod p → ℂ) :
    FifthPreparation.preparationOp p α ha h₀ e *ᵥ seedInitializationKet p (e j) a =
      locatedPreparation p α ha h₀ e (.seed j)
        (weightedFourier p 1 * Matrix.of (fun i k : ZMod p => if k = 0 then a i else 0)) := by
  classical
  let K := weightedFourier p 1
  let B : Matrix (ZMod p) (ZMod p) ℂ := Matrix.of (fun i k => if k = 0 then a i else 0)
  have ha' : (K * B).col 0 = K *ᵥ a := by
    rw [← Matrix.mulVec_single_one]
    exact initialize_then_gate p K a
  change _ = seedReplacementLinear p α ha h₀ e j (K * B)
  rw [FifthPreparation.preparationOp, ← Matrix.mulVec_mulVec]
  congr 1
  funext x
  change ((FifthPreparation.seedFourier p e).op *ᵥ seedInitializationKet p (e j) a) x =
    seedReplacementColumn p e j (K * B) x
  let v : I → ZMod p → ℂ := fun k => if k = e j then a else Pi.single 0 1
  have hinit : seedInitializationKet p (e j) a = fun y => ∏ k, v k (y k) := by
    funext y
    apply Finset.prod_congr rfl
    intro k _
    by_cases hk : k = e j <;> simp [v, hk]
  rw [FifthPreparation.seedFourier, QuantumCircuit.UnitaryCircuit.op_onsite, hinit,
    Matrix.piKronecker_mulVec_prod, seedReplacementColumn_eq, Matrix.piKronecker_apply]
  apply Finset.prod_congr rfl
  intro k _
  by_cases hk : k = e j
  · subst k
    have hs : e j ∈ Set.range e := ⟨j, rfl⟩
    simp only [v, hs, ite_true, Pi.zero_apply]
    exact (congrFun ha' _).symm
  · simp only [v, hk, ite_false, Matrix.mulVec_single_one, Matrix.col_apply, Pi.zero_apply]

end FTQCLean.AharonovBenOr.PreparedFactory
