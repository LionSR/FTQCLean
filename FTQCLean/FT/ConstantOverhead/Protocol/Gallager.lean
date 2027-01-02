/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverhead.Protocol.Theorem
import FTQCLean.Stabilizer.ProductCodes.HGP.Gallager
import FTQCLean.FT.Counting.Peierls

/-!
# A good LDPC family: hypergraph products of Gallager codes

`FTQCLean.FT.ConstantOverhead.Protocol.Theorem` proves Gottesman's constant-overhead theorem for any
`GoodLDPCFamily`: constant rate, bounded check weights, superlogarithmic distance. This file
constructs such a family, so that the theorem holds without a hypothesis on the codes.

Block `m` is the hypergraph product of a Gallager code with `c = 4` layers, row weight `r = 8`,
`b = 8192 (m + 1)⁷` blocks (`n = 8 b` bits) and distance greater than `m + 1`
(`Gallager.exists_ldpc_code`), with redundant checks removed (`HGPGallager.exists_hgp_gallager`).
It has `N ≤ 80 b²` qubits, at least `16 b² ≥ N / 5` logical qubits, checks of weight at most `12`,
and `X`-distance at least `m + 2 ≥ c_d N^{1/14}`.

* `gallagerFamilyX`, `gallagerFamilyZ`: the `GoodLDPCFamily` of the `X` and of the `Z` errors.
* `gallager_constant_overhead`: Gottesman's constant-overhead theorem for these codes, with no
  hypothesis on the code family: spatial overhead at most `10 κ`.

Sources: D. Gottesman, arXiv:1310.2984v3 (the role of the family); R. G. Gallager (1963),
Chapter 2; J.-P. Tillich and G. Zémor, arXiv:0903.0566.
-/

open Matrix

namespace ConstantOverhead.GallagerHGP

/-- The number of blocks of the classical Gallager code of index `m`. -/
def bLen (m : ℕ) : ℕ := 8192 * (m + 1) ^ 7

theorem hD (m : ℕ) : 16 * (m + 1) ^ 7 * 8 ^ 4 ≤ bLen m * 8 := le_of_eq (by unfold bLen; ring)

/-- The properties of the code of index `m` supplied by `HGPGallager.exists_hgp_gallager`. -/
def Good (m M : ℕ) (H : Matrix (Fin M) (Fin (bLen m) × Fin 8) F2) : Prop :=
  M ≤ 4 * bLen m ∧
    (∀ j i, hammingNorm ((hgpHZ H H).row (j, i)) ≤ 8 + 4) ∧
    (∀ v, hammingNorm ((hgpHZ H H).col v) ≤ 8 + 4) ∧
    (∀ i j, hammingNorm ((hgpHX H H).row (i, j)) ≤ 8 + 4) ∧
    (∀ v, hammingNorm ((hgpHX H H).col v) ≤ 8 + 4) ∧
    (bLen m * 8 - 4 * bLen m) ^ 2 ≤ (CSSCode.hgp H H).toStabCode.numLogical ∧
    (CSSCode.hgp H H).XDistGE (m + 1 + 1) ∧ (CSSCode.hgp H H).ZDistGE (m + 1 + 1)

theorem spec (m : ℕ) : ∃ M H, Good m M H :=
  HGPGallager.exists_hgp_gallager (b := bLen m) (r := 8) (c := 4) (D := m + 1)
    (by norm_num) (by norm_num) (hD m)

/-- The number of independent checks of the classical code of index `m`. -/
noncomputable def M (m : ℕ) : ℕ := (spec m).choose

/-- The pruned Gallager parity-check matrix of index `m`. -/
noncomputable def H (m : ℕ) : Matrix (Fin (M m)) (Fin (bLen m) × Fin 8) F2 :=
  (spec m).choose_spec.choose

theorem H_spec (m : ℕ) : Good m (M m) (H m) := (spec m).choose_spec.choose_spec

/-- The qubits of the hypergraph product of index `m`. -/
abbrev Qubit (m : ℕ) : Type :=
  ((Fin (bLen m) × Fin 8) × (Fin (bLen m) × Fin 8)) ⊕ (Fin (M m) × Fin (M m))

/-- The hypergraph-product code of index `m`. -/
noncomputable def code (m : ℕ) : CSSCode (Qubit m) := CSSCode.hgp (H m) (H m)

/-- The number of qubits of block `m`. -/
noncomputable def N (m : ℕ) : ℕ := Fintype.card (Qubit m)

theorem N_eq (m : ℕ) : N m = (bLen m * 8) ^ 2 + (M m) ^ 2 := by
  simp [N, Qubit, sq]

theorem M_le (m : ℕ) : M m ≤ 4 * bLen m := (H_spec m).1

theorem N_le (m : ℕ) : N m ≤ 80 * bLen m ^ 2 := by
  rw [N_eq]
  have := Nat.pow_le_pow_left (M_le m) 2
  nlinarith

theorem N_ge (m : ℕ) : 64 * bLen m ^ 2 ≤ N m := by
  rw [N_eq]; nlinarith

theorem k_ge (m : ℕ) : 16 * bLen m ^ 2 ≤ (code m).toStabCode.numLogical := by
  have h := (H_spec m).2.2.2.2.2.1
  have h8 : bLen m * 8 - 4 * bLen m = 4 * bLen m := by omega
  rw [h8] at h
  calc 16 * bLen m ^ 2 = (4 * bLen m) ^ 2 := by ring
    _ ≤ _ := h

theorem bLen_pos (m : ℕ) : 0 < bLen m := by unfold bLen; positivity

theorem k_le (m : ℕ) : (code m).toStabCode.numLogical ≤ N m := by
  have h := (code m).numLogical_toStabCode_add
  unfold N
  omega

theorem bLen_succ_le (m : ℕ) : bLen (m + 1) ≤ 128 * bLen m := by
  unfold bLen
  have : (m + 1 + 1) ^ 7 ≤ (2 * (m + 1)) ^ 7 := Nat.pow_le_pow_left (by omega) 7
  calc 8192 * (m + 1 + 1) ^ 7 ≤ 8192 * (2 * (m + 1)) ^ 7 := Nat.mul_le_mul_left _ this
    _ = 128 * (8192 * (m + 1) ^ 7) := by ring

/-- The constant `K = 80 · 8192²` with `N m ≤ K (m + 1)¹⁴`. -/
theorem N_le_poly (m : ℕ) : (N m : ℝ) ≤ (80 * 8192 ^ 2 : ℝ) * ((m : ℝ) + 1) ^ 14 := by
  have h := N_le m
  have : (80 * bLen m ^ 2 : ℕ) = 80 * 8192 ^ 2 * (m + 1) ^ 14 := by unfold bLen; ring
  rw [this] at h
  exact_mod_cast h

theorem hd_poly (m : ℕ) :
    ((80 * 8192 ^ 2 : ℝ) ^ ((14 : ℕ) : ℝ)⁻¹)⁻¹ * (N m : ℝ) ^ ((14 : ℕ) : ℝ)⁻¹ ≤
      ((m + 2 : ℕ) : ℝ) := by
  set K : ℝ := 80 * 8192 ^ 2
  have hK : 0 < K := by positivity
  have hKr : 0 < K ^ ((14 : ℕ) : ℝ)⁻¹ := Real.rpow_pos_of_pos hK _
  have h1 : (N m : ℝ) ^ ((14 : ℕ) : ℝ)⁻¹ ≤ (K * ((m : ℝ) + 1) ^ 14) ^ ((14 : ℕ) : ℝ)⁻¹ :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (N_le_poly m) (by positivity)
  rw [Real.mul_rpow hK.le (by positivity), Real.pow_rpow_inv_natCast (by positivity)
    (by norm_num)] at h1
  rw [inv_mul_le_iff₀ hKr]
  calc (N m : ℝ) ^ ((14 : ℕ) : ℝ)⁻¹ ≤ K ^ ((14 : ℕ) : ℝ)⁻¹ * ((m : ℝ) + 1) := h1
    _ ≤ K ^ ((14 : ℕ) : ℝ)⁻¹ * ((m + 2 : ℕ) : ℝ) := by
        refine mul_le_mul_of_nonneg_left ?_ hKr.le
        push_cast; linarith

theorem rate_ge (m : ℕ) : 1 / 5 * (N m : ℝ) ≤ ((code m).toStabCode.numLogical : ℝ) := by
  have h1 : (N m : ℝ) ≤ 80 * (bLen m : ℝ) ^ 2 := by exact_mod_cast N_le m
  have h2 : 16 * (bLen m : ℝ) ^ 2 ≤ ((code m).toStabCode.numLogical : ℝ) := by
    exact_mod_cast k_ge m
  linarith

theorem k_pos (m : ℕ) : 0 < (code m).toStabCode.numLogical :=
  lt_of_lt_of_le (by have := bLen_pos m; positivity) (k_ge m)

theorem k_tendsto :
    Filter.Tendsto (fun m => (code m).toStabCode.numLogical) Filter.atTop Filter.atTop := by
  refine Filter.tendsto_atTop_mono (fun m => ?_) Filter.tendsto_id
  have h := k_ge m
  have hb : m ≤ bLen m := by
    unfold bLen
    have : m ≤ (m + 1) ^ 7 := (Nat.le_succ m).trans (Nat.le_self_pow (by norm_num) _)
    omega
  have : bLen m ≤ 16 * bLen m ^ 2 := by nlinarith [bLen_pos m]
  exact hb.trans (this.trans h)

theorem jump_le (m : ℕ) : (N (m + 1) : ℝ) ≤ 20480 * (N m : ℝ) := by
  have h1 : (N (m + 1) : ℝ) ≤ 80 * (bLen (m + 1) : ℝ) ^ 2 := by exact_mod_cast N_le (m + 1)
  have h2 : (bLen (m + 1) : ℝ) ≤ 128 * (bLen m : ℝ) := by exact_mod_cast bLen_succ_le m
  have h3 : 64 * (bLen m : ℝ) ^ 2 ≤ (N m : ℝ) := by exact_mod_cast N_ge m
  have h4 : (bLen (m + 1) : ℝ) ^ 2 ≤ (128 * (bLen m : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) h2 2
  nlinarith

/-- **A good LDPC family exists**: the `X`-error problems of the hypergraph products of Gallager
codes, with rate at least `1/5`, checks of weight at most `12`, and distance
`m + 2 ≥ c_d N^{1/14}`. -/
noncomputable def gallagerFamilyX : GoodLDPCFamily :=
  GoodLDPCFamily.ofPolyDist
    (fun m => (Fin (bLen m) × Fin 8) × Fin (M m))
    (fun m => Fin (Module.finrank F2 (code m).C_X.dual))
    Qubit
    (fun m => (code m).xDistProblem (hgpHZ (H m) (H m)))
    N (fun m => (code m).toStabCode.numLogical) (fun m => m + 2)
    12 12 132
    (fun m j => by obtain ⟨j₁, i₂⟩ := j; exact (H_spec m).2.1 j₁ i₂)
    (fun m v => (H_spec m).2.2.1 v)
    (by norm_num) (by norm_num)
    1 one_pos (fun m => by rw [one_mul]; rfl)
    (fun m => ((code m).distGE_xDistProblem_iff rfl (m + 2)).mpr (H_spec m).2.2.2.2.2.2.1)
    (fun m => by omega)
    (1 / 5) (by norm_num) k_pos k_le rate_ge
    _ _ (inv_pos.2 (Real.rpow_pos_of_pos (by norm_num) _)) (by norm_num) hd_poly
    k_tendsto 20480 (by norm_num) jump_le

/-- The `Z`-error problems of the same codes, with the same parameters. -/
noncomputable def gallagerFamilyZ : GoodLDPCFamily :=
  GoodLDPCFamily.ofPolyDist
    (fun m => Fin (M m) × (Fin (bLen m) × Fin 8))
    (fun m => Fin (Module.finrank F2 (code m).C_Z.dual))
    Qubit
    (fun m => (code m).zDistProblem (hgpHX (H m) (H m)))
    N (fun m => (code m).toStabCode.numLogical) (fun m => m + 2)
    12 12 132
    (fun m j => by obtain ⟨i₁, j₂⟩ := j; exact (H_spec m).2.2.2.1 i₁ j₂)
    (fun m v => (H_spec m).2.2.2.2.1 v)
    (by norm_num) (by norm_num)
    1 one_pos (fun m => by rw [one_mul]; rfl)
    (fun m => ((code m).distGE_zDistProblem_iff rfl (m + 2)).mpr (H_spec m).2.2.2.2.2.2.2)
    (fun m => by omega)
    (1 / 5) (by norm_num) k_pos k_le rate_ge
    _ _ (inv_pos.2 (Real.rpow_pos_of_pos (by norm_num) _)) (by norm_num) hd_poly
    k_tendsto 20480 (by norm_num) jump_le

/-- **Constant-overhead fault tolerance with an explicit code family** (Gottesman,
arXiv:1310.2984v3, with the hypergraph products of Gallager codes). Below the Peierls threshold
`p < (2 e · 132)⁻²` and for circuits of polynomial depth `T ≤ A W^β`, every sufficiently large
width `W` has a block index `m` for which the combined `X` and `Z` failure bound is at most `ε`
and the number of physical qubits is at most `10 κ W`. No hypothesis on the code family remains. -/
theorem gallager_constant_overhead {κ : ℕ} {p A β ε : ℝ}
    (hp0 : 0 ≤ p) (hp : p < peierlsThreshold 132)
    (hA : 0 ≤ A) (hβ : 0 ≤ β) (hε : 0 < ε) :
    ∃ W₀ : ℕ, 1 ≤ W₀ ∧
      ∀ W T : ℕ, W₀ ≤ W → (T : ℝ) ≤ A * (W : ℝ) ^ β →
        ∃ m : ℕ,
          (code m).toStabCode.numLogical ≤ W ∧
          gallagerFamilyX.totalFail m W T p + gallagerFamilyZ.totalFail m W T p ≤ ε ∧
          (gallagerFamilyX.physQubits κ m W : ℝ) ≤ 10 * (κ : ℝ) * (W : ℝ) := by
  obtain ⟨W₀, hW₀, hmain⟩ :=
    gottesman_constant_overhead_threshold gallagerFamilyX (κ := κ) hp0 hp hA hβ (half_pos hε)
  refine ⟨W₀, hW₀, fun W T hW hT => ?_⟩
  obtain ⟨m, hkm, hfail, hphys, -⟩ := hmain W T hW hT
  have hZX : gallagerFamilyZ.totalFail m W T p = gallagerFamilyX.totalFail m W T p := rfl
  have hR : 2 * (κ : ℝ) / gallagerFamilyX.R = 10 * (κ : ℝ) := by
    change 2 * (κ : ℝ) / (1 / 5) = 10 * (κ : ℝ)
    ring
  rw [hR] at hphys
  exact ⟨m, hkm, by linarith, hphys⟩

end ConstantOverhead.GallagerHGP
