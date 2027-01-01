/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Dephasing.MaskedLayer
import FTQCLean.Machine.Transport.Dephasing.NoiseFold

/-!
# Revealing complete dephasings

Independent phase flips with probabilities `p i / 2` are exactly
a mixture over masks selecting site `i` with probability `p i` and
then applying a fair phase flip there. A zero-duration layer may
retain an arbitrary correlated phase law.
-/

open Finset FlatCircuit KrausFamily Real

namespace AtomArray.Transport.PhaseNoise

variable {A : Type} [Fintype A] [DecidableEq A] {ν : PhaseNoise A}
  {τ : Op A → ℕ} {T₂ : ℝ}

local notation "Bits" => A → F2

private noncomputable def coin (j : Bits) (i : A) : ℝ := if j i = 0 then 0 else 1 / 2

private theorem mask_marginal (p : A → ℝ) (x : Bits) :
    ∑ j, phaseLaw p j * phaseLaw (coin j) x = phaseLaw (fun i => p i / 2) x := by
  let f (i : A) (b : F2) :=
    let q : ℝ := if b = 0 then 0 else 1 / 2
    (if b = 0 then 1 - p i else p i) * (if x i = 0 then 1 - q else q)
  simp only [phaseLaw, ← prod_mul_distrib]
  erw [← Fintype.prod_sum f]
  refine prod_congr rfl fun i _ => ?_
  rw [show ∑ b, f i b = f i 0 + f i 1 from Fin.sum_univ_two _]
  by_cases hi : x i = 0 <;> simp [hi, f] <;> ring

/-- Probability law of the forgotten measurements for one duration. -/
noncomputable def maskLaw (A : Type) [Fintype A] (T₂ : ℝ) (t : ℕ) : (A → F2) → ℝ :=
  phaseLaw (fun _ => 1 - exp (-(t / T₂)))

omit [DecidableEq A] in
theorem mask_nonneg (hT : 0 < T₂) (t : ℕ) (j : Bits) : 0 ≤ maskLaw A T₂ t j := by
  refine phaseLaw_nonneg (fun _ => sub_nonneg.mpr (exp_le_one_iff.mpr ?_))
    (fun _ => sub_le_self _ (exp_pos _).le) j
  exact neg_nonpos.mpr (by positivity)

theorem mask_total (A : Type) [Fintype A] [DecidableEq A] (T₂ : ℝ) (t : ℕ) :
    ∑ j, maskLaw A T₂ t j = 1 := sum_phaseLaw _

/-- Conditional layer. A mask of zero probability need only satisfy the
same label bound as all the other masks. -/
noncomputable def conditioned (ν : PhaseNoise A) (params : Params) (c : Conf A)
    (τ : Op A → ℕ) (o : Op A) (j : Bits) : MaskedLayer A where
  gates := (Machine params A).emit c o
  hermitian := Machine.emit_measHermitian c o
  weight := if τ o = 0 ∧ j = 0 then ν.weight o else phaseLaw (coin j)
  nonneg x := by
    split
    · exact ν.nonneg _ _
    exact phaseLaw_nonneg (fun i => by unfold coin; split <;> norm_num)
      (fun i => by unfold coin; split <;> norm_num) _
  total := by split <;> first | exact ν.total _ | exact sum_phaseLaw _
  mask := j
  kills v i hi hv := by
    rw [ite_eq_right (show ¬ (τ o = 0 ∧ j = 0) from fun h => hi (congrFun h.2 i)),
      character_phaseLaw]
    exact prod_eq_zero (mem_filter.mpr ⟨mem_univ _, hv⟩) (by simp [coin, hi])

theorem DephasesFor.marginal (hν : ν.DephasesFor T₂ τ) (params : Params) (c : Conf A)
    (o : Op A) (x : Bits) :
    ∑ j, maskLaw A T₂ (τ o) j * (ν.conditioned params c τ o j).weight x =
      ν.weight o x := by
  by_cases h : τ o = 0
  · have hz : maskLaw A T₂ 0 = clockLaw T₂ (0 : A → ℕ) := by
      simp [maskLaw, clockLaw, t2DephasingParam]
    simp [h, hz, clockLaw_zero, conditioned]
  simp only [conditioned, h, false_and, ↓reduceIte, maskLaw, mask_marginal, hν o h,
    clockLaw, t2DephasingParam, neg_div]

/-- A product law with individual visibilities also admits the same
complete-dephasing mask decomposition. Setting every auxiliary clock
to one selects the fair conditional law, including for the empty mask. -/
theorem conditioned_product (ν : PhaseNoise A) (params : Params) (c : Conf A)
    (o : Op A) (q : A → ℝ) (x : Bits) :
    ∑ j, phaseLaw (fun i => 1 - q i) j *
        (ν.conditioned params c (fun _ => 1) o j).weight x =
      phaseLaw (fun i => (1 - q i) / 2) x := by
  simpa only [conditioned, one_ne_zero, false_and, ↓reduceIte]
    using mask_marginal (fun i => 1 - q i) x

end AtomArray.Transport.PhaseNoise
