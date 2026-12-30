/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.EntanglementDistillation
import FTQCLean.Quantum.Channel.ProtectedInput
import FTQCLean.Quantum.State.SpectralCap

/-!
# Bell weights of a noisy resource

A hypothetical measurement suffices to specify the parameter
of both robustness estimates. With a twirl it suffices to
verify the channel on each good vector of the Bell basis.
Without a twirl we require correctness on their linear span.
-/

open Finset Matrix BellPair
open scoped ComplexOrder MatrixOrder

namespace HermitianErrorBasis

variable {V A : Type} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]
    (F : HermitianErrorBasis V A) {ω : Matrix (A × A) (A × A) ℂ}

/-- Weight of an error label in the state of a Bell source. -/
noncomputable def bellProb (ω : Matrix (A × A) (A × A) ℂ) (v : V) : ℝ :=
  (star (F.bellVec v) ⬝ᵥ (ω *ᵥ F.bellVec v)).re

theorem bellProb_nonneg (hw : ω.PosSemidef) (v : V) : 0 ≤ F.bellProb ω v :=
  (Complex.nonneg_iff.mp (hw.dotProduct_mulVec_nonneg (F.bellVec v))).1

theorem ofReal_bellProb (hw : ω.PosSemidef) (v : V) :
    (F.bellProb ω v : ℂ) = star (F.bellVec v) ⬝ᵥ (ω *ᵥ F.bellVec v) :=
  Complex.ext rfl (Complex.nonneg_iff.mp (hw.dotProduct_mulVec_nonneg (F.bellVec v))).2

/-- Projector onto the allowed Bell labels. -/
noncomputable def bellTest (G : Finset V) : Matrix (A × A) (A × A) ℂ :=
  ∑ v ∈ G, vecMulVec (F.bellVec v) (star (F.bellVec v))

theorem trace_bellTest_mul (G : Finset V) (ω : Matrix (A × A) (A × A) ℂ) :
    (F.bellTest G * ω).trace.re = ∑ v ∈ G, F.bellProb ω v := by
  simp only [bellTest, Matrix.sum_mul, trace_sum, Complex.re_sum, trace_vecMulVec_mul, bellProb]

variable [Nonempty A] {B : Type} [Fintype B] [DecidableEq B]
    {K : KrausFamily (A × A) B} {ρ : Matrix B B ℂ}

theorem sum_bellProb (ht : ω.trace = 1) : ∑ v, F.bellProb ω v = 1 := by
  rw [← trace_bellTest_mul, bellTest, sum_vecMulVec_bellVec, Matrix.one_mul, ht, Complex.one_re]

theorem bellTest_idem (G : Finset V) : F.bellTest G * F.bellTest G = F.bellTest G := by
  rw [bellTest, Matrix.sum_mul]
  refine sum_congr rfl fun v hv => ?_
  rw [Matrix.mul_sum, sum_eq_single_of_mem v hv]
  · rw [vecMulVec_mul_vecMulVec, star_bellVec_dotProduct, ite_eq_left rfl, one_smul]
  · intro w _ hw
    rw [vecMulVec_mul_vecMulVec, star_bellVec_dotProduct, ite_eq_right (Ne.symm hw), zero_smul,
      vecMulVec_zero]

omit [Nonempty A] in
theorem bellOf_of_bellTest {G : Finset V} {x : A × A → ℂ} (hx : F.bellTest G *ᵥ x = x) :
    ∃ c : V → ℂ, x = bellOf (∑ v ∈ G, c v • F.op v) := by
  refine ⟨fun v => star (F.bellVec v) ⬝ᵥ x, hx.symm.trans ?_⟩
  rw [bellTest, Matrix.sum_mulVec]
  funext i
  simp only [vecMulVec_mulVec, op_smul_eq_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    bellVec, bellOf_apply, Matrix.sum_apply, Matrix.smul_apply, Finset.sum_mul, mul_assoc]

/-- **Arbitrary coherence.** Correctness throughout the allowed span
gives a squared fidelity guarantee on the actual resource. -/
theorem bellProb_le_fidelity_sq (G : Finset V) (hk : K.IsTP) (hw : ω.PosSemidef)
    (hg : ∀ c : V → ℂ, let x := bellOf (∑ v ∈ G, c v • F.op v)
      K.map (vecMulVec x (star x)) = (vecMulVec x (star x)).trace • ρ) :
    ∑ v ∈ G, F.bellProb ω v ≤ rootFidelity (K.map ω) ρ ^ 2 := by
  rw [← trace_bellTest_mul]
  refine hk.le_fidelity_sq_of_projected
    (posSemidef_sum _ fun v _ => posSemidef_vecMulVec_self_star _).isHermitian
    (F.bellTest_idem G) ?_ hw
  intro x hx
  obtain ⟨c, rfl⟩ := F.bellOf_of_bellTest hx
  exact hg c

/-- **Dephased source.** Exactness on a subset of the basis
bounds trace distance by the missing mass itself. -/
theorem traceDistance_twirl_le (G : Finset V) (hk : K.IsTP) (hw : ω.PosSemidef)
    (ht : ω.trace = 1) (hp : ρ.PosSemidef) (hr : ρ.trace = 1)
    (hg : ∀ v ∈ G, K.map (vecMulVec (F.bellVec v) (star (F.bellVec v))) = ρ) :
    traceDistance (K.map (F.bilateralTwirl ω)) ρ ≤ 1 - ∑ v ∈ G, F.bellProb ω v := by
  let p := ∑ v ∈ G, F.bellProb ω v
  have hu : p ≤ 1 := (sum_le_univ_sum_of_nonneg fun v => F.bellProb_nonneg hw v).trans_eq
    (F.sum_bellProb ht)
  have he : F.bilateralTwirl ω =
      F.bellDiag (fun v => (F.bellProb ω v : ℂ)) := by
    simp only [bilateralTwirl_eq_bellDiag, F.ofReal_bellProb hw]
  rw [he]
  have hm : (K.map (F.bellDiag (fun v => (F.bellProb ω v : ℂ)))).trace = 1 := by
    rw [KrausFamily.trace_map hk, F.trace_bellDiag, ← Complex.ofReal_sum, F.sum_bellProb ht,
      Complex.ofReal_one]
  have hn (v) : 0 ≤ F.bellProb ω v •
      K.map (vecMulVec (F.bellVec v) (star (F.bellVec v))) :=
    smul_nonneg (F.bellProb_nonneg hw v)
      (K.map_posSemidef (posSemidef_vecMulVec_self_star _)).nonneg
  have hl : p • ρ ≤ K.map (F.bellDiag (fun v => (F.bellProb ω v : ℂ))) := by
    simp only [bellDiag, map_sum, map_smul]
    simp only [Complex.coe_smul]
    refine le_trans ?_ (sum_le_univ_sum_of_nonneg (s := G) hn)
    unfold p
    rw [Finset.sum_smul]
    exact le_of_eq (sum_congr rfl fun v hv => by rw [hg v hv])
  have hd := traceDistance_le_of_substate (nonneg_iff_posSemidef.mp
    ((smul_nonneg (sum_nonneg fun v _ => F.bellProb_nonneg hw v) hp.nonneg).trans hl)).isHermitian
    hp.isHermitian (hm.trans hr.symm) hl (smul_le_of_le_one_left hp.nonneg hu)
  rwa [trace_sub, hm, trace_smul, hr, Complex.sub_re, Complex.one_re, Complex.smul_re,
    Complex.one_re, smul_eq_mul, mul_one] at hd

end HermitianErrorBasis
