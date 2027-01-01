/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Expander.QuantumTanner.RatioDistance
import FTQCLean.Classical.TensorCodes.LogLinearRobust
import FTQCLean.Classical.TensorCodes.SystematicProduct

/-!
# Unconditional, arbitrarily high-rate quantum Tanner families

Choose a sparsity parameter `E`, then a fixed degree `Δ`, then a growing
sequence of groups. Systematic generators shorten the product checks.
The rate loss can be made arbitrarily small while the relative distance
and all degree bounds remain fixed throughout each family.
-/

open LinearCode LinearCode.SparseScale Module Filter

namespace QuantumTanner

/-- A family at target rate `R`. Both Cayley graphs can use the same
generators. The two tensor factors may use different local codes. -/
structure RatioFamily (R : ℝ) where
  E : ℕ
  Δ : ℕ
  k : ℕ
  regime : RateRegime E Δ k
  rate_pos : 0 < R
  budget : 4 * (k : ℝ) * (Δ - k : ℕ) ≤ (1 - R) * (Δ : ℝ) ^ 2
  H : CayleyFamily.FixedDegree Δ (expansion E / 12)

namespace RatioFamily

variable {R : ℝ}

/-- Take the smallest integer dimension allowed by the rate regime.
The factor five covers four copies of the local redundancy and rounding. -/
theorem choose_dimension {E Δ : ℕ} (hE : 6 ≤ E) (hΔ : 64 * E ≤ Δ)
    (hR : 5 ≤ (1 - R) * E) :
    ∃ k, RateRegime E Δ k ∧ 4 * (k : ℝ) * (Δ - k : ℕ) ≤ (1 - R) * (Δ : ℝ) ^ 2 := by
  let k := (Δ + E - 1) / E
  have ha := Nat.mul_div_le (Δ + E - 1) E
  have hb := Nat.lt_mul_div_succ (Δ + E - 1) (by omega : 0 < E)
  rw [Nat.mul_succ] at hb
  have hu : E * k ≤ Δ + E := ha.trans (by omega)
  have hv : Δ ≤ E * k := by unfold k; omega
  have he := Nat.mul_le_mul_right Δ hE
  refine ⟨k, ⟨by omega, hΔ, hv, by omega⟩, ?_⟩
  have he' : 0 < (E : ℝ) := by exact_mod_cast (by omega : 0 < E)
  have hu' : 4 * ((E : ℝ) * k) ≤ 5 * Δ := by
    exact_mod_cast (show 4 * (E * k) ≤ 5 * Δ by omega)
  have ht : ((Δ - k : ℕ) : ℝ) ≤ Δ := by exact_mod_cast Nat.sub_le _ _
  apply le_of_mul_le_mul_left _ he'
  calc
    _ = 4 * ((E : ℝ) * k) * (Δ - k : ℕ) := by ring
    _ ≤ 5 * Δ * (Δ : ℝ) := mul_le_mul hu' ht (Nat.cast_nonneg _) (by positivity)
    _ = 5 * (Δ : ℝ) ^ 2 := by ring
    _ ≤ (1 - R) * E * (Δ : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hR (sq_nonneg _)
    _ = _ := by ring

/-- **Existence at every target rate below one.** The construction has
no hypothesis on graph families, local codes or growth. -/
theorem exists_family (hR : 0 < R) (hR' : R < 1) : Nonempty (RatioFamily R) := by
  obtain ⟨m, hm⟩ := exists_nat_gt (5 / (1 - R))
  let E := m + 6
  have hE : 6 ≤ E := by omega
  have hm' : 5 ≤ (1 - R) * E := by
    rw [mul_comm]
    refine ((div_lt_iff₀ (by linarith : 0 < 1 - R)).mp hm).le.trans ?_
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : m ≤ E)) (by linarith)
  obtain ⟨Δ,hΔ,⟨H⟩⟩ := SLThree.exists_fixed_degree
    (show 0 < expansion E / 12 from div_pos (expansion_pos (by omega)) (by norm_num)) (64 * E)
  obtain ⟨k,hk,hb⟩ := choose_dimension hE hΔ hm'
  exact ⟨⟨E,Δ,k,hk,hR,hb,H⟩⟩

variable (F : RatioFamily R)

theorem degree_pos : 0 < F.Δ := by
  have := F.regime.large
  have := F.regime.pos
  omega

theorem exp_pos : 0 < expansion F.E := expansion_pos F.regime.pos

theorem mixing (m : ℕ) :
    RatioBound (F.H.S m) (F.H.S m) F.Δ (expansion F.E / 12) :=
  ⟨F.H.degree m, F.H.degree m, F.degree_pos, div_pos F.exp_pos (by norm_num),
    F.H.left m, F.H.right m⟩

theorem local_codes (m : ℕ) :
    ∃ (C D : LinearCode F2 (F.H.S m)), finrank F2 C = F.k ∧ finrank F2 D = F.Δ - F.k ∧
      LinearlyRobust (distance F.E) (expansion F.E) C D :=
  exists_robust F.regime F.regime.compl (by simp [F.H.degree]) (by simp [F.H.degree])

noncomputable def CA (m : ℕ) : LinearCode F2 (F.H.S m) := (F.local_codes m).choose
noncomputable def CB (m : ℕ) : LinearCode F2 (F.H.S m) := (F.local_codes m).choose_spec.choose

theorem dimA (m : ℕ) : finrank F2 (F.CA m) = F.k :=
  (F.local_codes m).choose_spec.choose_spec.1

theorem dimB (m : ℕ) : finrank F2 (F.CB m) = F.Δ - F.k :=
  (F.local_codes m).choose_spec.choose_spec.2.1

theorem robust (m : ℕ) : LinearlyRobust (distance F.E) (expansion F.E) (F.CA m) (F.CB m) :=
  (F.local_codes m).choose_spec.choose_spec.2.2

theorem dimA_dual (m : ℕ) : finrank F2 (F.CA m).dual = F.Δ - F.k := by
  have ht := finrank_dual_add_finrank (F.CA m)
  rw [F.dimA, Fintype.card_coe, F.H.degree] at ht
  omega

theorem dimB_dual (m : ℕ) : finrank F2 (F.CB m).dual = F.k := by
  have ht := finrank_dual_add_finrank (F.CB m)
  rw [F.dimB, Fintype.card_coe, F.H.degree] at ht
  have := F.regime.le_n
  omega

noncomputable abbrev qcode (m : ℕ) : CSSCode (Sq (F.H.S m) (F.H.S m)) := code (F.CA m) (F.CB m)

def n (m : ℕ) : ℕ := Fintype.card (F.H.G m) * F.Δ ^ 2
noncomputable def logical (m : ℕ) : ℕ := (F.qcode m).toStabCode.numLogical

noncomputable def relative : ℝ := 7 * expansion F.E ^ 2 / (8 * F.Δ)
noncomputable def d (m : ℕ) : ℕ := ⌈F.relative * F.n m⌉₊

theorem relative_pos : 0 < F.relative := by
  have := F.degree_pos
  have := F.exp_pos
  unfold relative
  positivity

theorem card_qubits (m : ℕ) : Fintype.card (Sq (F.H.S m) (F.H.S m)) = F.n m := by
  simp [Sq, n, Fintype.card_prod, F.H.degree, sq]

theorem n_pos (m : ℕ) : 0 < F.n m :=
  Nat.mul_pos Fintype.card_pos (pow_pos F.degree_pos _)

theorem n_tendsto : Tendsto F.n atTop atTop :=
  tendsto_atTop_mono (fun _ => Nat.le_mul_of_pos_right _ (pow_pos F.degree_pos 2))
    F.H.increasing.tendsto_atTop

theorem n_jump (m : ℕ) : F.n (m+1) ≤ 512 * F.n m := by
  rw [n, n, ← mul_assoc]
  exact Nat.mul_le_mul_right _ (F.H.jump m)

theorem logical_le (m : ℕ) : F.logical m ≤ F.n m := by
  have h := (F.qcode m).numLogical_toStabCode_add
  rw [F.card_qubits m] at h
  unfold logical
  omega

/-- **Rate and check budget**, retaining the exact dimension parameter. -/
theorem redundancy (m : ℕ) :
    F.n m ≤ F.logical m + 4 * Fintype.card (F.H.G m) * F.k * (F.Δ - F.k) := by
  have h := card_le_numLogical_add (CA := F.CA m) (CB := F.CB m)
  rw [F.H.degree, F.dimA, F.dimB, F.dimA_dual, F.dimB_dual] at h
  rw [n, sq]
  refine h.trans_eq (congrArg (F.logical m + ·) ?_)
  ring

theorem rate (m : ℕ) : R * F.n m ≤ F.logical m := by
  have hb := mul_le_mul_of_nonneg_left F.budget
    (Nat.cast_nonneg (Fintype.card (F.H.G m)) : (0 : ℝ) ≤ _)
  have hr : (F.n m : ℝ) ≤ F.logical m +
      4 * (Fintype.card (F.H.G m) : ℝ) * F.k * (F.Δ - F.k : ℕ) := by
    exact_mod_cast F.redundancy m
  rw [n, Nat.cast_mul, Nat.cast_pow] at hr ⊢
  linarith only [hb, hr]

theorem logical_pos (m : ℕ) : 0 < F.logical m := by
  exact_mod_cast (mul_pos F.rate_pos (Nat.cast_pos.mpr (F.n_pos m))).trans_le (F.rate m)

theorem logical_tendsto : Tendsto F.logical atTop atTop := by
  have h := (tendsto_natCast_atTop_atTop.comp F.n_tendsto).const_mul_atTop F.rate_pos
  exact tendsto_natCast_atTop_iff.mp (tendsto_atTop_mono F.rate h)

theorem d_pos (m : ℕ) : 0 < F.d m :=
  Nat.ceil_pos.mpr (mul_pos F.relative_pos (Nat.cast_pos.mpr (F.n_pos m)))

theorem linear (m : ℕ) : F.relative * F.n m ≤ F.d m := Nat.le_ceil _

/-- **Linear distance unconditionally** for every member of the family. -/
theorem distGE (m : ℕ) : (F.qcode m).toStabCode.DistGE (F.d m) := by
  have hΔ : (F.Δ : ℝ) ≠ 0 := by exact_mod_cast F.degree_pos.ne'
  have he : 2 * (F.relative * F.n m) =
      expansion F.E * F.Δ * ((2 * expansion F.E - 3 * (expansion F.E / 12)) *
        Fintype.card (F.H.G m)) := by
    unfold n relative
    push_cast
    field_simp
    ring
  have hw (x : Sq (F.H.S m) (F.H.S m) → F2) (hx : hammingNorm x < F.d m) :
      2 * (hammingNorm x : ℝ) < expansion F.E * F.Δ *
        ((2 * expansion F.E - 3 * (expansion F.E / 12)) * Fintype.card (F.H.G m)) :=
    (mul_lt_mul_of_pos_left (Nat.lt_ceil.mp hx) (by norm_num : (0 : ℝ) < 2)).trans_eq he
  rw [CSSCode.distGE_toStabCode_iff]
  constructor
  · intro x hx h
    exact (F.mixing m).mem_of_light hasPatches_X F.exp_pos (F.robust m).robust x
      ((mem_dual_C_Z_iff x).mp hx) (hw x h)
  · intro z hz h
    exact (F.mixing m).mem_of_light hasPatches_Z F.exp_pos (F.robust m).robust_dual z
      ((mem_dual_C_X_iff z).mp hz) (hw z h)

end RatioFamily

end QuantumTanner
