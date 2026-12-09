/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LatticeSurgeryMergeIsometry

/-!
# Smooth merges and splits, and GHZ states of any number of patches

Horsman, Fowler, Devitt and Van Meter (§5.2, Experiment 1) split a patch prepared in `|+⟩_L`
along a smooth cut into two patches, producing the Bell state `(|00⟩_L + |11⟩_L)/√2`, and note
that "subsequent splittings will produce higher-dimensional GHZ states"; with rough cuts the
same states appear in the Hadamard basis. `FTQCLean.FT.LatticeSurgeryMergeIsometry` treats the
rough form for two and three patches. This file adds:

* the **Hadamard dual** of a logical block (`LatticeSurgery.LogicalBlock.dual`: the same code
  with `X̄` and `Z̄` exchanged and `|0̄⟩` replaced by `|+̄⟩`), under which the rough merge of the
  duals is the smooth merge (`Z̄₁ Z̄₂` measurement) of the blocks;
* the **smooth merged block** `LatticeSurgery.smoothGrownBlock`, with `X̄' = X̄₁ X̄₂`,
  `Z̄' = Z̄₁` and `|ā'⟩ = |ā⟩ ⊗ |a + M⟩`, the smooth merge as a map of logical qubits
  (`LatticeSurgery.zzMerge_eq_encode`) with its outcome probability
  (`LatticeSurgery.zzMerge_prob`), and the computational-basis Bell state of a smooth split
  (`LatticeSurgery.smoothGrownBlock_ketX_zero`);
* **merges and splits of any number of patches**: `LatticeSurgery.chainBlock` merges the blocks
  `B 0, …, B r` one after the other with outcomes `M 0, …, M (r-1)`;
  `LatticeSurgery.chainBlock_ketX` computes all its `X`-basis states, and
  `LatticeSurgery.chainBlock_ket_zero` shows that its `|0̄⟩` is the `(r+1)`-party GHZ state
  `(|+̄ +̄_{M 0} ⋯ +̄_{M (r-1)}⟩ + |-̄ -̄_{M 0} ⋯⟩)/√2` (rough form);
  `LatticeSurgery.smoothChain_ket_zero` is the computational-basis (smooth) form
  `(|0̄, M 0, …⟩ + |1̄, 1 + M 0, …⟩)/√2`;
* the instances on `surfaceCode m` patches: `LatticeSurgery.surfaceChain_ket_zero`,
  `LatticeSurgery.surfaceSmoothChain_ket_zero`.

Source: C. Horsman, A. G. Fowler, S. Devitt, R. Van Meter, *Surface code quantum computing by
lattice surgery*, New J. Phys. 14 (2012) 123011, arXiv:1111.4022, §3 (eqs. `mergstate`, `ems`,
`mnb`) and §5.2 (Experiment 1).

## Scope

**Scope restriction (lattice surgery at the level of logical blocks):** as in
`FTQCLean.FT.LatticeSurgeryMergeIsometry`, the merged patch is the stabilizer code after the
measurement of the joint logical operator on abstract blocks (`LatticeSurgery.grownCode`), and a
split is read as the identification of the merged code with the parts, with the frame fixed by
the merge outcomes; the deformed planar patch with its seam qubits
(`LatticeSurgery.surfaceMergeCode`, `LatticeSurgery.roughMergeCode`) and the measurement of the
seam qubits are not composed with these statements. See
`docs/paper-gaps/horsman_merge_logical_level.tex`.
-/

open Matrix

namespace LatticeSurgery

namespace LogicalBlock

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (B : LogicalBlock ι)

private theorem inv_sqrt2_sq' : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ =
    (1 / 2 : ℂ) := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- **The Hadamard dual of a logical block** (Horsman et al., arXiv:1111.4022, §5.2: smooth and
rough operations are exchanged by the logical Hadamard): the same code with `X̄` and `Z̄`
exchanged and `|0̄⟩` replaced by `|+̄⟩`. -/
noncomputable def dual : LogicalBlock ι where
  code := B.code
  logX := B.logZ
  logZ := B.logX
  isHermitian_logX := B.isHermitian_logZ
  isHermitian_logZ := B.isHermitian_logX
  logX_mem_normalizer := B.logZ_mem_normalizer
  logZ_mem_normalizer := B.logX_mem_normalizer
  anticommute := by rw [B.anticommute, neg_neg]
  ket0 := B.ketX 0
  ket0_mem_codeSpace := B.ketX_mem_codeSpace 0
  logZ_ket0 := by rw [B.logX_mulVec_ketX]; simp
  norm_ket0 := by rw [B.star_ketX_dotProduct]; simp

/-- The computational basis of the dual block is the `X` basis of the block. -/
theorem dual_ket (a : F2) : B.dual.ket a = B.ketX a := by
  rcases F2.eq_zero_or_eq_one a with rfl | rfl
  · rfl
  · change Pauli.toMatrix B.logZ *ᵥ B.ketX 0 = B.ketX 1
    rw [B.logZ_mulVec_ketX, zero_add]

/-- The computational basis written in the `X` basis:
`|ā⟩ = (|+̄⟩ + (-1)^a |-̄⟩)/√2`. -/
theorem ket_eq_ketX (a : F2) :
    B.ket a = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (B.ketX 0 + ((-1 : ℂ) ^ a.val) • B.ketX 1) := by
  have hs := inv_sqrt2_sq'
  set s := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
  ext x
  simp only [ketX, Pi.smul_apply, Pi.add_apply, smul_eq_mul, show (0 : F2).val = 0 from rfl,
    show (1 : F2).val = 1 from rfl, pow_zero, pow_one, one_mul]
  rcases F2.eq_zero_or_eq_one a with rfl | rfl
  · simp only [show (0 : F2).val = 0 from rfl, pow_zero, one_mul]
    linear_combination (-2 * B.ket 0 x) * hs
  · simp only [show (1 : F2).val = 1 from rfl, pow_one]
    linear_combination (-2 * B.ket 1 x) * hs

/-- `|0̄⟩ = (|+̄⟩ + |-̄⟩)/√2`. -/
theorem ket_zero_eq_ketX : B.ket 0 = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (B.ketX 0 + B.ketX 1) := by
  rw [B.ket_eq_ketX 0]
  simp

/-- The `X` basis of the dual block is the computational basis of the block. -/
theorem dual_ketX (a : F2) : B.dual.ketX a = B.ket a := by
  rw [ketX, B.dual_ket, B.dual_ket, B.ket_eq_ketX a]

end LogicalBlock

section Smooth

variable {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
variable (B₁ : LogicalBlock ι₁) (B₂ : LogicalBlock ι₂)

/-- The rough merge of the dual blocks measures `Z̄₁ Z̄₂`: it is the smooth merge. -/
theorem xxOp_dual : xxOp B₁.dual B₂.dual = zzOp B₁ B₂ := rfl

/-- **The `X`-basis states of the rough merged block** (Horsman et al., arXiv:1111.4022, §3,
eq. `mnb` in the Hadamard basis): `|+̄_a'⟩ = |+̄_a⟩ ⊗ |+̄_{a + M}⟩`. -/
theorem grownBlock_ketX (m a : F2) :
    (grownBlock B₁ B₂ m).ketX a = tensorSum (B₁.ketX a) (B₂.ketX (a + m)) := by
  rw [LogicalBlock.ketX, grownBlock_ket_zero, grownBlock_ket_one, grownKet0,
    LogicalBlock.ketX, LogicalBlock.ketX]
  simp only [tensorSum_add_left, tensorSum_add_right, tensorSum_smul_left,
    tensorSum_smul_right]
  set s := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
  ext x
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rcases F2.eq_zero_or_eq_one m with rfl | rfl <;> rcases F2.eq_zero_or_eq_one a with rfl | rfl
  all_goals
    simp only [show (0 : F2).val = 0 from rfl, show (1 : F2).val = 1 from rfl, add_zero,
      zero_add, F2.add_self, pow_zero, pow_one]
    ring

/-- **The smooth merged block** (Horsman et al., arXiv:1111.4022, §3, the smooth merge): after
measuring `Z̄₁ Z̄₂` with outcome `M`, the merged patch carries one logical qubit with
`X̄' = X̄₁ X̄₂`, `Z̄' = Z̄₁`, and `|ā'⟩ = |ā⟩ ⊗ |a + M⟩` (`smoothGrownBlock_ket`). It is the
Hadamard dual of the rough merge of the dual blocks. -/
noncomputable def smoothGrownBlock (m : F2) : LogicalBlock (ι₁ ⊕ ι₂) :=
  (grownBlock B₁.dual B₂.dual m).dual

/-- The smooth merged code is the two codes with `(-1)^M Z̄₁ Z̄₂` adjoined. -/
theorem smoothGrownBlock_code (m : F2) :
    (smoothGrownBlock B₁ B₂ m).code =
      mergeStab B₁.code B₂.code (zzOp B₁ B₂) (zzOp_isHermitian B₁ B₂)
        (zzOp_mem_normalizer B₁ B₂) (zzOp_toSymp_notMem_hat B₁ B₂) m := rfl

/-- The logical `X̄'` of the smooth merged block is `X̄₁ X̄₂`. -/
theorem smoothGrownBlock_logX (m : F2) :
    (smoothGrownBlock B₁ B₂ m).logX = blockPauli B₁.logX B₂.logX := rfl

/-- The logical `Z̄'` of the smooth merged block is `Z̄₁`. -/
theorem smoothGrownBlock_logZ (m : F2) :
    (smoothGrownBlock B₁ B₂ m).logZ = blockPauli B₁.logZ 1 := rfl

/-- **The encoded states of the smooth merged block** (Horsman et al., arXiv:1111.4022, §3,
smooth form of eq. `mnb`): `|ā'⟩ = |ā⟩ ⊗ |a + M⟩`. -/
theorem smoothGrownBlock_ket (m a : F2) :
    (smoothGrownBlock B₁ B₂ m).ket a = tensorSum (B₁.ket a) (B₂.ket (a + m)) := by
  rw [smoothGrownBlock, LogicalBlock.dual_ket, grownBlock_ketX, LogicalBlock.dual_ketX,
    LogicalBlock.dual_ketX]

/-- **A Bell pair by a smooth split** (Horsman et al., arXiv:1111.4022, §5.2, Experiment 1): the
`|+̄'⟩` of the smooth merged block is the computational-basis Bell state
`(|0̄, M⟩ + |1̄, 1 + M⟩)/√2` of the two parts, so splitting a patch prepared in `|+̄⟩` along the
smooth seam leaves this Bell pair, with the frame fixed by the outcome `M`. -/
theorem smoothGrownBlock_ketX_zero (m : F2) :
    (smoothGrownBlock B₁ B₂ m).ketX 0 = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ •
      (tensorSum (B₁.ket 0) (B₂.ket m) + tensorSum (B₁.ket 1) (B₂.ket (1 + m))) := by
  rw [LogicalBlock.ketX, smoothGrownBlock_ket, smoothGrownBlock_ket, zero_add]
  simp

/-- The logical coefficients of the smooth merge product: `c_a = α_a α'_{a + M}`, with
`(α_0, α_1) = (α, β)` and `(α'_0, α'_1) = (α', β')`. -/
noncomputable def smoothMergeCoeff (m : F2) (α β α' β' : ℂ) : F2 → ℂ := fun a =>
  (if a = 0 then α else β) * (if a + m = 0 then α' else β')

/-- **The smooth merge as a map of logical qubits** (Horsman et al., arXiv:1111.4022, §3, the
smooth merge): measuring `Z̄₁ Z̄₂` with outcome `M` on `(α |0̄⟩ + β |1̄⟩) ⊗ (α' |0̄⟩ + β' |1̄⟩)`
leaves the encoding into the smooth merged block of `a ↦ α_a α'_{a + M}`. -/
theorem zzMerge_eq_encode (m : F2) (α β α' β' : ℂ) :
    Pauli.measProj (zzOp B₁ B₂) m *ᵥ
        tensorSum (α • B₁.ket 0 + β • B₁.ket 1) (α' • B₂.ket 0 + β' • B₂.ket 1) =
      (smoothGrownBlock B₁ B₂ m).encode (smoothMergeCoeff m α β α' β') := by
  rw [LogicalBlock.encode, smoothGrownBlock_ket, smoothGrownBlock_ket]
  simp only [tensorSum_add_left, tensorSum_add_right, tensorSum_smul_left, tensorSum_smul_right,
    Matrix.mulVec_add, Matrix.mulVec_smul, zzMerge_action_on_basis, smoothMergeCoeff]
  rcases F2.eq_zero_or_eq_one m with rfl | rfl
  · simp only [add_zero, zero_add, F2.add_self, show (0 : F2) ≠ 1 by decide,
      show (1 : F2) ≠ 0 by decide, ↓reduceIte, smul_zero, smul_smul]
    abel
  · simp only [add_zero, zero_add, F2.add_self, show (0 : F2) ≠ 1 by decide,
      show (1 : F2) ≠ 0 by decide, ↓reduceIte, smul_zero, smul_smul]
    rw [mul_comm α β', mul_comm β α']
    abel

/-- **The probability of the smooth merge outcome**: the squared norm of the post-measurement
state is `|α α'_M|² + |β α'_{1+M}|²`. -/
theorem zzMerge_prob (m : F2) (α β α' β' : ℂ) :
    let φ := Pauli.measProj (zzOp B₁ B₂) m *ᵥ
      tensorSum (α • B₁.ket 0 + β • B₁.ket 1) (α' • B₂.ket 0 + β' • B₂.ket 1)
    star φ ⬝ᵥ φ =
      star (smoothMergeCoeff m α β α' β' 0) * smoothMergeCoeff m α β α' β' 0 +
        star (smoothMergeCoeff m α β α' β' 1) * smoothMergeCoeff m α β α' β' 1 := by
  intro φ
  simp only [φ, zzMerge_eq_encode, LogicalBlock.star_encode_dotProduct]

end Smooth

/-! ### Merges and splits of any number of patches -/

section Chain

universe u

/-- The qubits of `r + 1` patches of the same type merged one after the other:
`((ι ⊕ ι) ⊕ ι) ⊕ ⋯`. -/
def ChainQubit (ι : Type u) : ℕ → Type u
  | 0 => ι
  | r + 1 => ChainQubit ι r ⊕ ι

/-- `ChainQubit ι r` is finite. -/
instance instFintypeChainQubit (ι : Type u) [Fintype ι] : ∀ r, Fintype (ChainQubit ι r)
  | 0 => inferInstanceAs (Fintype ι)
  | r + 1 =>
    letI := instFintypeChainQubit ι r
    inferInstanceAs (Fintype (ChainQubit ι r ⊕ ι))

/-- `ChainQubit ι r` has decidable equality. -/
instance instDecidableEqChainQubit (ι : Type u) [DecidableEq ι] :
    ∀ r, DecidableEq (ChainQubit ι r)
  | 0 => inferInstanceAs (DecidableEq ι)
  | r + 1 =>
    letI := instDecidableEqChainQubit ι r
    inferInstanceAs (DecidableEq (ChainQubit ι r ⊕ ι))

variable {ι : Type u} [Fintype ι] [DecidableEq ι]

/-- **Merging `r + 1` patches one after the other** (Horsman et al., arXiv:1111.4022, §5.2,
Experiment 1, read backwards): the block `B 0` is merged with `B 1` (outcome `M 0`), the result
with `B 2` (outcome `M 1`), and so on. Splitting the patch along the same seams is the
identification of this block with its parts. -/
noncomputable def chainBlock (B : ℕ → LogicalBlock ι) (M : ℕ → F2) :
    (r : ℕ) → LogicalBlock (ChainQubit ι r)
  | 0 => B 0
  | r + 1 => grownBlock (chainBlock B M r) (B (r + 1)) (M r)

/-- The product state `|+̄_a⟩ ⊗ |+̄_{a + M 0}⟩ ⊗ ⋯ ⊗ |+̄_{a + M (r-1)}⟩` of `r + 1` patches. -/
noncomputable def chainKetX (B : ℕ → LogicalBlock ι) (M : ℕ → F2) :
    (r : ℕ) → F2 → (ChainQubit ι r → F2) → ℂ
  | 0, a => (B 0).ketX a
  | r + 1, a => tensorSum (chainKetX B M r a) ((B (r + 1)).ketX (a + M r))

/-- The product state `|a⟩ ⊗ |a + M 0⟩ ⊗ ⋯ ⊗ |a + M (r-1)⟩` of `r + 1` patches. -/
noncomputable def chainKet (B : ℕ → LogicalBlock ι) (M : ℕ → F2) :
    (r : ℕ) → F2 → (ChainQubit ι r → F2) → ℂ
  | 0, a => (B 0).ket a
  | r + 1, a => tensorSum (chainKet B M r a) ((B (r + 1)).ket (a + M r))

/-- **The `X`-basis states of `r + 1` merged patches** (Horsman et al., arXiv:1111.4022, §5.2):
`|+̄_a⟩` of the merged block is the product `|+̄_a⟩ ⊗ |+̄_{a + M 0}⟩ ⊗ ⋯`. -/
theorem chainBlock_ketX (B : ℕ → LogicalBlock ι) (M : ℕ → F2) (r : ℕ) (a : F2) :
    (chainBlock B M r).ketX a = chainKetX B M r a := by
  induction r with
  | zero => rfl
  | succ r ih =>
    change (grownBlock (chainBlock B M r) (B (r + 1)) (M r)).ketX a = _
    rw [grownBlock_ketX, ih]
    rfl

/-- **The `(r+1)`-party GHZ state by `r` rough splits** (Horsman et al., arXiv:1111.4022, §5.2,
Experiment 1: "subsequent splittings will produce higher-dimensional GHZ states", in the
Hadamard basis): the `|0̄⟩` of `r + 1` merged patches is
`(|+̄ +̄_{M 0} ⋯ +̄_{M (r-1)}⟩ + |-̄ -̄_{M 0} ⋯ -̄_{M (r-1)}⟩)/√2`. -/
theorem chainBlock_ket_zero (B : ℕ → LogicalBlock ι) (M : ℕ → F2) (r : ℕ) :
    (chainBlock B M r).ket 0 =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (chainKetX B M r 0 + chainKetX B M r 1) := by
  rw [LogicalBlock.ket_zero_eq_ketX, chainBlock_ketX, chainBlock_ketX]

/-- For the dual blocks, the product `X`-basis states are the product computational states. -/
theorem chainKetX_dual (B : ℕ → LogicalBlock ι) (M : ℕ → F2) (r : ℕ) (a : F2) :
    chainKetX (fun j => (B j).dual) M r a = chainKet B M r a := by
  induction r with
  | zero => exact (B 0).dual_ketX a
  | succ r ih =>
    change tensorSum (chainKetX (fun j => (B j).dual) M r a) ((B (r + 1)).dual.ketX (a + M r)) =
      tensorSum (chainKet B M r a) ((B (r + 1)).ket (a + M r))
    rw [ih, LogicalBlock.dual_ketX]

/-- **The `(r+1)`-party GHZ state by `r` smooth splits** (Horsman et al., arXiv:1111.4022,
§5.2, Experiment 1): merging the patches along smooth seams (the rough merges of the dual
blocks, measuring `Z̄_j Z̄_{j+1}`), the `|+̄⟩` of the merged patch (the encoded `|0̄⟩` of the
dual chain, the `+1` eigenstate of `X̄_0 ⋯ X̄_r`) is
`(|0̄, M 0, …, M (r-1)⟩ + |1̄, 1 + M 0, …, 1 + M (r-1)⟩)/√2`. -/
theorem smoothChain_ket_zero (B : ℕ → LogicalBlock ι) (M : ℕ → F2) (r : ℕ) :
    (chainBlock (fun j => (B j).dual) M r).ket 0 =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (chainKet B M r 0 + chainKet B M r 1) := by
  rw [chainBlock_ket_zero, chainKetX_dual, chainKetX_dual]

end Chain

/-! ### Instances on planar surface-code patches -/

section Surface

private local instance instFintypeSurfaceQubit' (m : ℕ) : Fintype (SurfaceQubit m) :=
  inferInstanceAs (Fintype ((Fin (m + 1) × Fin (m + 1)) ⊕ (Fin m × Fin m)))

private local instance instDecidableEqSurfaceQubit' (m : ℕ) : DecidableEq (SurfaceQubit m) :=
  inferInstanceAs (DecidableEq ((Fin (m + 1) × Fin (m + 1)) ⊕ (Fin m × Fin m)))

/-- **GHZ states of `r + 1` planar patches by rough splits** (Horsman et al., arXiv:1111.4022,
§5.2, Experiment 1): the instance of `chainBlock_ket_zero` on `surfaceCode m` patches. -/
theorem surfaceChain_ket_zero (m : ℕ) (M : ℕ → F2) (r : ℕ) :
    (chainBlock (fun _ => surfaceLogicalBlock m) M r).ket 0 =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (chainKetX (fun _ => surfaceLogicalBlock m) M r 0 +
        chainKetX (fun _ => surfaceLogicalBlock m) M r 1) :=
  chainBlock_ket_zero _ M r

/-- **GHZ states of `r + 1` planar patches by smooth splits** (Horsman et al., arXiv:1111.4022,
§5.2, Experiment 1): the instance of `smoothChain_ket_zero` on `surfaceCode m` patches. -/
theorem surfaceSmoothChain_ket_zero (m : ℕ) (M : ℕ → F2) (r : ℕ) :
    (chainBlock (fun _ => (surfaceLogicalBlock m).dual) M r).ket 0 =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (chainKet (fun _ => surfaceLogicalBlock m) M r 0 +
        chainKet (fun _ => surfaceLogicalBlock m) M r 1) :=
  smoothChain_ket_zero (fun _ => surfaceLogicalBlock m) M r

end Surface

end LatticeSurgery
