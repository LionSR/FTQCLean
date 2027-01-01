/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Expander.QuantumTanner.Weighted
import FTQCLean.Stabilizer.Expander.QuantumTanner.Decoder
import FTQCLean.Stabilizer.Expander.QuantumTanner.DistanceDual

/-!
# Linear distance from a fixed spectral ratio

For a word commuting with all checks, split it into columns and rows
on each of the two check types. Together they are a relation among
four families of lines. Minimize the line count within the logical
class. A local change of the splitting preserves that class, so weighted
mixing applies. The argument uses product expansion of the two local
codes and of their duals. It does not require puncturing or a separate
distance hypothesis for the local codes.
-/

open Finset LinearCode

namespace QuantumTanner

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {A B : Finset G}
variable {CA : LinearCode F2 A} {CB : LinearCode F2 B}
variable {K : LinearCode F2 (Sq A B)} {Δ : ℕ} {c ρ : ℝ}
variable {τ : Bool × Bool} {W : Sq A B → F2}

/-- The two types adjacent to the check type `τ` supply product stabilizers. -/
def HasPatches (CA : LinearCode F2 A) (CB : LinearCode F2 B)
    (K : LinearCode F2 (Sq A B)) (τ : Bool × Bool) : Prop :=
  ∀ h y, y ∈ productCode CA CB →
    plc (flip1 τ) h y ∈ K ∧ plc (flip2 τ) h y ∈ K

theorem hasPatches_X : HasPatches CA CB (code CA CB).C_X (true, false) :=
  fun h _ hy => ⟨place_mem_C_X_00 hy h, place_mem_C_X_11 hy h⟩

theorem hasPatches_Z : HasPatches CA.dual CB.dual (code CA CB).C_Z (false, false) :=
  fun h _ hy => ⟨place_mem_C_Z_10 hy h, place_mem_C_Z_01 hy h⟩

namespace Decomp

variable (D : Decomp CA CB W)

/-- The part at one type, before restriction to a vertex. -/
def cross (τ : Bool × Bool) : Sq A B → F2 := D.C τ.1 + D.R τ.2

omit [DecidableEq G] [Fintype G] in
theorem cross_add_diag (τ : Bool × Bool) : D.cross τ + D.cross (diag τ) = W := by
  refine Eq.trans ?_ D.sum.symm
  rcases τ with ⟨_ | _, _ | _⟩ <;>
    (simp only [cross, diag, Bool.not_true, Bool.not_false]; abel)

omit [DecidableEq G] in
theorem weight_cross_le (τ : Bool × Bool) (hA : A.card = Δ) (hB : B.card = Δ) :
    hammingNorm (D.cross τ) ≤ Δ * D.norm := by
  have h := D.sum_lnorm_le_norm τ
  rw [D.sum_lnorm] at h
  have hu := (_root_.hammingNorm_add_le (D.C τ.1) (D.R τ.2)).trans
    (Nat.add_le_add (hammingNorm_le_colCnt τ.1 _) (hammingNorm_le_rowCnt τ.2 _))
  rw [hA, hB, ← Nat.mul_add] at hu
  exact hu.trans (Nat.mul_le_mul_left _ h)

omit [DecidableEq G] in
theorem cross_zero (τ : Bool × Bool) (hD : D.norm = 0) : D.cross τ = 0 := by
  have h := D.sum_lnorm_le_norm τ
  rw [D.sum_lnorm, hD] at h
  have h1 := hammingNorm_le_colCnt τ.1 (D.C τ.1)
  have h2 := hammingNorm_le_rowCnt τ.2 (D.R τ.2)
  rw [show colCnt τ.1 (D.C τ.1) = 0 by omega, mul_zero] at h1
  rw [show rowCnt τ.2 (D.R τ.2) = 0 by omega, mul_zero] at h2
  rw [cross, hammingNorm_eq_zero.mp (Nat.eq_zero_of_le_zero h1),
    hammingNorm_eq_zero.mp (Nat.eq_zero_of_le_zero h2), add_zero]

omit [Fintype G] in
/-- Changing the splitting of the own part adds either zero or a placed
product codeword to the part at the check type. -/
theorem cross_move (hK : HasPatches CA CB K τ) (σ : Bool × Bool) (g : G)
    {x y : A × B → F2} (hx : x ∈ productCode CA ⊤) (hy : y ∈ productCode ⊤ CB)
    (he : x + y = D.own σ g) (E : Decomp CA CB W)
    (hC : E.C = Function.update D.C σ.1 (D.C σ.1 + plc σ g (x + D.cl σ g)))
    (hR : E.R = Function.update D.R σ.2 (D.R σ.2 + plc σ g (y + D.rl σ g))) :
    D.cross τ + E.cross τ ∈ K := by
  have heq : x + D.cl σ g = y + D.rl σ g := by
    apply F2.vec_add_eq_zero_iff.1
    calc
      _ = x + y + D.own σ g := by unfold own; abel
      _ = 0 := by rw [he, F2.vec_add_self]
  have hm : x + D.cl σ g ∈ productCode CA CB := by
    rw [← productCode_top_inf_productCode_top]
    exact ⟨Submodule.add_mem _ hx (D.cl_mem _ _), heq.symm ▸
      Submodule.add_mem _ hy (D.rl_mem _ _)⟩
  rw [cross, cross, hC, hR, ← heq]
  let u := plc σ g (x + D.cl σ g)
  have he' (v w : Sq A B → F2) : v + w + (v + u + (w + u)) = 0 := by
    rw [show v + u + (w + u) = v + w + (u + u) by abel, F2.vec_add_self, add_zero,
      F2.vec_add_self]
  by_cases hi : τ.1 = σ.1
  · rw [hi, Function.update_self]
    by_cases hj : τ.2 = σ.2
    · rw [hj, Function.update_self, he']
      exact Submodule.zero_mem _
    rw [Function.update_of_ne hj]
    have hu : u ∈ K := by
      have hv : σ = flip2 τ := Prod.ext hi.symm (Bool.eq_not_of_ne (Ne.symm hj))
      have hp := (hK g _ hm).2
      rw [← hv] at hp
      exact hp
    rw [show D.C σ.1 + u + D.R τ.2 = D.C σ.1 + D.R τ.2 + u by abel, ← add_assoc,
      F2.vec_add_self, zero_add]
    exact hu
  rw [Function.update_of_ne hi]
  by_cases hj : τ.2 = σ.2
  · rw [hj, Function.update_self, ← add_assoc (D.C τ.1), ← add_assoc, F2.vec_add_self, zero_add]
    have hv : σ = flip1 τ := Prod.ext (Bool.eq_not_of_ne (Ne.symm hi)) hj.symm
    have hp := (hK g _ hm).1
    rw [← hv] at hp
    exact hp
  rw [Function.update_of_ne hj, F2.vec_add_self]
  exact Submodule.zero_mem _

/-- Minimize within a fixed class modulo the product stabilizers. This
preserves the logical information even when the mismatch is nonzero. -/
theorem exists_locMin_cross (hK : HasPatches CA CB K τ) :
    ∃ E : Decomp CA CB W, E.IsLocMin ∧ E.norm ≤ D.norm ∧ D.cross τ + E.cross τ ∈ K := by
  classical
  have hex : ∃ n, ∃ E : Decomp CA CB W, D.cross τ + E.cross τ ∈ K ∧ E.norm = n :=
    ⟨_, D, by rw [F2.vec_add_self]; exact Submodule.zero_mem _, rfl⟩
  obtain ⟨E, hE, hn⟩ := Nat.find_spec hex
  have hmin (F : Decomp CA CB W) (hf : D.cross τ + F.cross τ ∈ K) : E.norm ≤ F.norm := by
    rw [hn]
    exact Nat.find_min' hex ⟨F, hf, rfl⟩
  refine ⟨E, ?_, hmin D (by rw [F2.vec_add_self]; exact Submodule.zero_mem _), hE⟩
  intro σ g x y hx hy he
  obtain ⟨F, hC, hR, ht⟩ := E.exists_move σ g hx hy he
  have hf := Submodule.add_mem K hE (E.cross_move hK σ g hx hy he F hC hR)
  rw [add_assoc, ← add_assoc (E.cross τ), F2.vec_add_self, zero_add] at hf
  have := hmin F hf
  omega

end Decomp

/-- Split every view of one type and place the columns and rows back
into their global line spaces. -/
theorem split_type (τ : Bool × Bool) (hpe : IsProductExpanding CA CB ρ)
    (hA : A.card = Δ) (hB : B.card = Δ) (u : G → A × B → F2)
    (hu : ∀ g, u g ∈ dualTensor CA CB) :
    ∃ x ∈ ColSp CA τ.1, ∃ y ∈ RowSp CB τ.2, x + y = ∑ g, plc τ g (u g) ∧
      ρ * Δ * ((colCnt τ.1 x : ℝ) + rowCnt τ.2 y) ≤ ∑ g, (hammingNorm (u g) : ℝ) := by
  choose x hx y hy he hw using fun g => hpe _ (hu g)
  refine ⟨∑ g, plc τ g (x g), Submodule.sum_mem _ (fun g _ => plc_mem_ColSp g (hx g)),
    ∑ g, plc τ g (y g), Submodule.sum_mem _ (fun g _ => plc_mem_RowSp g (hy g)), ?_, ?_⟩
  · simp only [he, map_add, sum_add_distrib]
  rw [colCnt_eq τ.1 τ.2, rowCnt_eq τ.1 τ.2, Nat.cast_sum, Nat.cast_sum,
    ← sum_add_distrib, mul_sum]
  refine sum_le_sum fun g _ => ?_
  rw [vw_sum_plc, vw_sum_plc]
  have h := hw g
  simp only [Fintype.card_coe, hA, hB] at h
  linarith only [h]

/-- A decomposition of the mismatch of two local words remembering
the word on the first type. This extra identity is used in the
decoder analysis as well as for distance. -/
theorem split_checks (τ : Bool × Bool) (hpe : IsProductExpanding CA CB ρ)
    (hA : A.card = Δ) (hB : B.card = Δ) (u : Bool × G → A × B → F2)
    (hu : ∀ v, u v ∈ dualTensor CA CB) :
    ∃ D : Decomp CA CB (∑ v : Bool × G, plc (ckT τ v.1) v.2 (u v)),
      D.cross τ = ∑ g, plc τ g (u (false, g)) ∧
      ρ * Δ * D.norm ≤ ∑ v, (hammingNorm (u v) : ℝ) := by
  obtain ⟨x, hx, y, hy, he, hw⟩ :=
    split_type τ hpe hA hB (fun g => u (false, g)) fun g => hu _
  obtain ⟨x', hx', y', hy', he', hw'⟩ :=
    split_type (diag τ) hpe hA hB (fun g => u (true, g)) fun g => hu _
  let C (i : Bool) := if i = τ.1 then x else x'
  let R (j : Bool) := if j = τ.2 then y else y'
  have hC (i : Bool) : C i ∈ ColSp CA i := by
    unfold C
    split_ifs with h
    · rwa [h]
    rw [Bool.eq_not_of_ne h]
    exact hx'
  have hR (j : Bool) : R j ∈ RowSp CB j := by
    unfold R
    split_ifs with h
    · rwa [h]
    rw [Bool.eq_not_of_ne h]
    exact hy'
  have hsum : ∑ v : Bool × G, plc (ckT τ v.1) v.2 (u v) =
      C false + C true + (R false + R true) := by
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [ckT, Bool.cond_false, Bool.cond_true, ← he, ← he']
    rcases τ with ⟨_ | _, _ | _⟩ <;> (simp [C, R]; abel)
  let D : Decomp CA CB (∑ v : Bool × G, plc (ckT τ v.1) v.2 (u v)) := ⟨C,R,hC,hR,hsum⟩
  refine ⟨D, by simpa only [Decomp.cross, D, C, R, ite_true] using he, ?_⟩
  rw [← D.mass_add_diag τ, mul_add, Decomp.mass_eq, Decomp.mass_eq]
  conv_rhs =>
    rw [Fintype.sum_prod_type, Fintype.sum_bool, add_comm (∑ g, (hammingNorm (u (true, g)) : ℝ))]
  simpa [D, C, R, diag] using add_le_add hw hw'

namespace RatioBound

variable (H : RatioBound A B Δ c)

/-- **A short relation is a sum of product stabilizers.** -/
theorem cross_mem (H : RatioBound A B Δ c) (hK : HasPatches CA CB K τ)
    (hρ : 0 ≤ ρ) (hpe : IsProductExpanding CA CB ρ) (D : Decomp CA CB 0)
    (hw : (D.norm : ℝ) < (2 * ρ - 3 * c) * Fintype.card G) : D.cross τ ∈ K := by
  obtain ⟨E, hE, hn, hm⟩ := D.exists_locMin_cross hK
  have he : E.norm = 0 := by
    by_contra h
    exact (E.relation_bound H hE hρ hpe h).not_gt
      (lt_of_le_of_lt (by exact_mod_cast hn) hw)
  rwa [E.cross_zero τ he, add_zero] at hm

include H in
/-- **Linear distance for one orientation.** -/
theorem mem_of_light (hK : HasPatches CA CB K τ) (hρ : 0 < ρ)
    (hpe : IsProductExpanding CA CB ρ) (x : Sq A B → F2)
    (hx : ∀ g, vw τ g x ∈ dualTensor CA CB ∧ vw (diag τ) g x ∈ dualTensor CA CB)
    (hw : 2 * (hammingNorm x : ℝ) < ρ * Δ * ((2 * ρ - 3 * c) * Fintype.card G)) :
    x ∈ K := by
  have hu : ∀ v, ckVw τ x v ∈ dualTensor CA CB := by
    rintro ⟨_ | _, g⟩
    exacts [(hx g).1, (hx g).2]
  obtain ⟨D, hd, hn⟩ := split_checks τ hpe H.degreeA H.degreeB (ckVw τ x) hu
  have hzero : ∑ v : Bool × G, plc (ckT τ v.1) v.2 (ckVw τ x v) = 0 := by
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [ckVw, ckT, Bool.cond_true, Bool.cond_false, sum_plc_vw, F2.vec_add_self]
  have he : (D.cast hzero).cross τ = x := hd.trans (sum_plc_vw τ x)
  rw [← Nat.cast_sum, sum_hammingNorm_ckVw, Nat.cast_mul, Nat.cast_ofNat] at hn
  have ht : 0 < ρ * (Δ : ℝ) := mul_pos hρ (by exact_mod_cast H.degree_pos)
  have hm := H.cross_mem hK hρ.le hpe (D.cast hzero)
    (lt_of_mul_lt_mul_left (hn.trans_lt hw) ht.le)
  rwa [he] at hm

include H in
/-- **Distance of the quantum Tanner code.** New sufficient condition
using the ratio to the degree, with relative distance
`ρ(2ρ - 3c)/(2Δ)`. -/
theorem distGE (hρ : 0 < ρ) (hpe : IsProductExpanding CA CB ρ)
    (hdual : IsProductExpanding CA.dual CB.dual ρ) {d : ℕ}
    (hd : 2 * (d : ℝ) ≤ ρ * Δ * ((2 * ρ - 3 * c) * Fintype.card G)) :
    (code CA CB).toStabCode.DistGE d := by
  rw [CSSCode.distGE_toStabCode_iff]
  constructor
  · intro x hx hw
    exact H.mem_of_light hasPatches_X hρ hpe x ((mem_dual_C_Z_iff x).mp hx)
      (lt_of_lt_of_le (by exact_mod_cast Nat.mul_lt_mul_of_pos_left hw (by decide : 0 < 2)) hd)
  · intro z hz hw
    exact H.mem_of_light hasPatches_Z hρ hdual z ((mem_dual_C_X_iff z).mp hz)
      (lt_of_lt_of_le (by exact_mod_cast Nat.mul_lt_mul_of_pos_left hw (by decide : 0 < 2)) hd)

end RatioBound

end QuantumTanner
