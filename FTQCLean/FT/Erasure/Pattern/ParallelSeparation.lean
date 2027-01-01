/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Erasure.Pattern.StrictOptimality
import FTQCLean.Quantum.Channel.Erasure.PatternTensor
import FTQCLean.Stabilizer.ErrorStructure.Erasure.LogicalCopies

/-!
# Local optimality and coherent gains across all tensor powers

A strict local maximum on one array persists on every tensor power,
with a common relative spectral radius for arbitrary joint inputs. A
stabilizer gain on the base array also persists, by exactly replicating
the input code. The tensor-power identity uses the product channel on
the original grouped registers.
-/

open Finset Capacity Matrix
open ConditionalMovement.QuantumSSA (ptrR)
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace PatternLoss

variable {ι κ Ω : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype Ω]
  {X : Ω → Finset ι} {u : Ω → ℝ} {q δ : ℝ}

theorem SupportOdds.strictLocal_parallel (h : SupportOdds X u q)
    (κ : Type) [Fintype κ] [DecidableEq κ]
    (hp : ∀ t, 0 ≤ u t) (hu : ∑ t, u t = 1) (h₀ : ∃ t, 0 < u t ∧ X t = ∅)
    (hq : q ≤ 1) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (hgap : δ < 4 * q - 2) :
    StrictLocal (PatternLoss.parallel κ X) (DiscreteEntropy.iid (M := κ) u) δ := by
  obtain ⟨t, ht, he⟩ := h₀
  refine (h.parallel κ hp (by linarith only [hδ, hgap]) hq).strictLocal
    (DiscreteEntropy.iid_nonneg hp) (DiscreteEntropy.sum_iid (M := κ) hu) ⟨fun _ => t, ?_,
        ?_⟩ hq hδ hδ' hgap
  · exact prod_pos fun _ _ => ht
  ext
  simp [he]

/-- A positive relative spectral radius on a single use is equivalent to
one radius that works simultaneously on all finite tensor powers. -/
theorem strictLocal_powers_iff (hp : ∀ a, 0 ≤ u a) (hu : ∑ a, u a = 1) :
    (∃ δ : ℝ, 0 < δ ∧ ∀ n : ℕ,
      StrictLocal (parallel (Fin n) X) (DiscreteEntropy.iid (M := Fin n) u) δ) ↔
    ∃ δ : ℝ, 0 < δ ∧ StrictLocal X u δ := by
  rw [strictLocal_iff hp hu]
  constructor
  · rintro ⟨δ, hδ, h⟩ T hT
    let A := T ×ˢ (univ : Finset (Fin 1))
    have he := (h 1).support (DiscreteEntropy.sum_iid hu) hδ A (hT.product univ_nonempty)
    simp_rw [parallel_compl] at he
    rw [parallel_mass, parallel_mass, Fintype.prod_unique, Fintype.prod_unique] at he
    have hA (k : Fin 1) : ({i | (i, k) ∈ A} : Finset ι) = T := by
      ext
      simp only [A, mem_filter, mem_product, mem_univ, true_and, and_true]
    simpa only [hA] using he
  intro h
  obtain ⟨h₀, q, hq, hq', ho⟩ := strict_odds_of_support hp hu h
  have hδ : 0 < 2 * q - 1 := by linarith
  exact ⟨_, hδ, fun n => ho.strictLocal_parallel (Fin n) hp hu h₀ hq' hδ.le
    (by linarith) (by linarith)⟩

private theorem column_sum (κ : Type) [Fintype κ] [DecidableEq κ]
    (hu : ∑ a, u a = 1) (f : Ω → ℝ) :
    ∑ a, DiscreteEntropy.iid (M := κ) u a * (∑ k, f (a k)) = Fintype.card κ * ∑ b, u b * f b := by
  simp_rw [mul_sum]
  rw [sum_comm]
  simp only [DiscreteEntropy.sum_iid_mul_one hu, sum_const, card_univ, nsmul_eq_mul, mul_sum]

omit [Fintype Ω] in
private theorem section_parallel (X : Ω → Finset ι) (a : κ → Ω) (k : κ) :
    ({i | (i, k) ∈ parallel κ X a} : Finset ι) = X (a k) := by
  ext
  simp

variable (κ) (X)

/-- Exact additivity for replicated stabilizer inputs. -/
theorem inputInfo_parallel (hu : ∑ a, u a = 1) (S : StabCode ι) :
    inputInfo (parallel κ X) (DiscreteEntropy.iid (M := κ) u) (S.copies κ).mixedState =
      Fintype.card κ * inputInfo X u S.mixedState := by
  rw [inputInfo_mixedState _ (DiscreteEntropy.sum_iid (M := κ) hu), inputInfo_mixedState X hu,
    netLogical, netLogical, StabCode.numLogical_copies, Nat.cast_mul, meanLogical, meanLogical]
  simp only [StabCode.logicalCount_copies, section_parallel, Nat.cast_sum]
  rw [column_sum κ hu (fun a => S.logicalCount (X a))]
  ring

/-- A stabilizer separation on one copy gives a linear separation in
the number of copies. No regularization argument is needed. -/
theorem coherentGain_parallel (hu : ∑ a, u a = 1) (S : StabCode ι) :
    coherentGain (parallel κ X) (DiscreteEntropy.iid (M := κ) u) (S.copies κ).mixedState =
      Fintype.card κ * coherentGain X u S.mixedState := by
  rw [coherentGain_mixedState, coherentGain_mixedState]
  simp only [parallel_compl, StabCode.stabilizerCount_copies, section_parallel, Nat.cast_sum,
    ← sum_sub_distrib]
  rw [column_sum κ hu (fun a => (S.stabilizerCount (X a) : ℝ) - S.stabilizerCount (X a)ᶜ),
    mul_assoc]

theorem inputInfo_uniform_parallel (hu : ∑ a, u a = 1) :
    inputInfo (parallel κ X) (DiscreteEntropy.iid (M :=
        κ) u) (((2 : ℂ) ^ Fintype.card (ι × κ))⁻¹ • 1) =
      Fintype.card κ * inputInfo X u (((2 : ℂ) ^ Fintype.card ι)⁻¹ • 1) := by
  let S : StabCode ι := ⊥
  have h := inputInfo_sub_uniform (parallel κ X) (DiscreteEntropy.sum_iid (M :=
      κ) hu) (S.copies κ).mixedState
  rw [inputInfo_parallel κ X hu, coherentGain_parallel κ X hu,
    ← inputInfo_sub_uniform X hu, mul_sub] at h
  exact sub_right_injective h

/-- A lower bound for every actual tensor-power channel, in nats. -/
theorem inputInfo_le_tensorPow (hp : ∀ a, 0 ≤ u a) (hu : ∑ a, u a = 1)
    (S : StabCode ι) (m : ℕ) :
    m * inputInfo X u S.mixedState ≤ chanCohInfo ((channel (α := F2) X u).tensorPow m) := by
  have he := inputInfo_parallel (Fin m) X hu S
  rw [Fintype.card_fin] at he
  rw [← he]
  apply le_csSup (bddAbove_cohInfoValues (KrausFamily.isTP_tensorPow (channel_isTP X hp hu) _))
  rw [KrausFamily.tensorPow, cohInfoValues_pi_channel _ X hp]
  exact inputInfo_mem _ (DiscreteEntropy.iid_nonneg hp)
    (S.copies (Fin m)).mixedState_posSemidef (S.copies (Fin m)).trace_mixedState

private theorem scaled_one {a b L : Type} [DecidableEq a] [DecidableEq b] [SMul L ℂ]
    (e : a ≃ b) (c : L) :
    (c • (1 : Matrix b b ℂ)).submatrix e e = c • 1 := by
  change c • (1 : Matrix b b ℂ).submatrix e e = _
  rw [submatrix_one_equiv]

private theorem band_equiv {a b : Type} [DecidableEq a] [DecidableEq b]
    [Fintype a] [Fintype b] (e : a ≃ b) {ρ : Matrix b b ℂ} {r s : ℝ}
    (h : ρ.RelativeBounds r s) : (ρ.submatrix e e).RelativeBounds r s := by
  have hm {A B : Matrix b b ℂ} (h : A ≤ B) : A.submatrix e e ≤ B.submatrix e e :=
    Matrix.le_iff.mpr ((Matrix.le_iff.mp h).submatrix e)
  have hl := hm h.1
  have hr := hm h.2
  rw [scaled_one, ← Fintype.card_congr e] at hl hr
  exact ⟨hl, hr⟩

/-- Translate strictness in flattened coordinates to the physical channel
on arbitrary purified inputs on the original array of registers. -/
theorem StrictLocal.outCohInfo_pi_lt {κ : Type} [Fintype κ] [DecidableEq κ]
    {X : Ω → Finset ι} (h : StrictLocal (parallel κ X) (DiscreteEntropy.iid (M := κ) u) δ)
    (hp : ∀ a, 0 ≤ u a) (hu : ∑ a, u a = 1) {R : Type} [Fintype R] [DecidableEq R]
    (ψ : (κ → ι → F2) × R → ℂ) (ht : (vecMulVec ψ (star ψ)).trace = 1)
    (hne : ptrR (vecMulVec ψ (star ψ)) ≠ ((2 : ℂ) ^ Fintype.card (ι × κ))⁻¹ • 1)
    (hb : (ptrR (vecMulVec ψ (star ψ))).RelativeBounds (1 - δ) (1 + δ)) :
    outCohInfo (KrausFamily.pi fun _ : κ => channel X u) (vecMulVec ψ (star ψ)) <
      Fintype.card κ * inputInfo X u (((2 : ℂ) ^ Fintype.card ι)⁻¹ • 1) := by
  let e := (flatten ι κ F2).symm
  let ρ := ptrR (vecMulVec ψ (star ψ))
  have hρ : ρ.PosSemidef :=
    ConditionalMovement.QuantumSSA.ptrR_posSemidef (posSemidef_vecMulVec_self_star ψ)
  rw [outCohInfo_pi_pure X hp ψ ht, ← inputInfo_uniform_parallel κ X hu]
  refine h _ (hρ.submatrix e) ((Matrix.trace_submatrix_equiv e ρ).trans
    ((trace_ptrR _).trans ht)) ?_ ?_
  · intro he
    have he' := congrArg (fun M => M.submatrix e.symm e.symm) he
    change (ρ.submatrix e e).submatrix e.symm e.symm = _ at he'
    rw [submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id, scaled_one] at he'
    exact hne he'
  exact band_equiv e hb

end PatternLoss
