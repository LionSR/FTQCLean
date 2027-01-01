/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Concatenation
import FTQCLean.Stabilizer.Concatenation.InterleavedIteration

/-!
# Interleaved concatenation of arbitrary stabilizer codes

Yamasaki and Koashi (arXiv:2207.08826v3, Theorem `general_rate`, first statement) state
interleaved concatenation for arbitrary `[[n_l, k_l, d]]` stabilizer codes (not only CSS codes):
given an outer `[[n₁, k₁, ≥ d₁]]` stabilizer code `S₁` and an inner `[[n₂, k₂, ≥ d₂]]` stabilizer
code `S₂` equipped with a `κ`-qubit logical frame `L : S₂.LogicalFrame κ` (`|κ| = k₂`), place
`k₂` independent copies of `S₁` on `ι₁ × κ` (`S₁.copies κ`) and encode each row `i : ι₁` (a
register of `k₂` qubits) into block `i` via `L.toHom`. The result `S₁.interleave S₂ L` is an
`[[n₁ n₂, k₁ k₂, ≥ d₁ d₂]]` stabilizer code on `ι₁ × ι₂` with an induced logical frame on
`μ × κ`.

Iterating along any sequence of stabilizer codes `S l` with logical frames `L l` yields an
`[[∏ n_l, ∏ k_l, ≥ ∏ d_l]]` stabilizer code (`StabCode.iterate`), closing the CSS-only scope
restriction of `docs/paper-gaps/yk22_general_rate.tex`.

## Main definitions

* `Pauli.Interleave.colSlice`, `Pauli.Interleave.colProd`, `Pauli.Interleave.embedCol`:
  column-wise Pauli slices, products, and embeddings on `ι₁ × κ`.
* `StabCode.LogicalFrame.encodeRows`: row-wise encoding `Pauli (ι₁ × κ) →* Pauli (ι₁ × ι₂)`.
* `StabCode.concatRows A S₂ L`: encoding the rows of any stabilizer code `A` on `ι₁ × κ` into
  blocks of `S₂`.
* `StabCode.copies S₁ κ`: `|κ|` independent copies of `S₁` on `ι₁ × κ`.
* `StabCode.interleave S₁ S₂ L`: Yamasaki–Koashi interleaved concatenation of arbitrary
  stabilizer codes.
* `StabCode.iterate`: iterated interleaved concatenation of a sequence of stabilizer codes.

## Main statements

* `StabCode.rank_interleave`, `StabCode.numLogical_interleave`: `k = k₁ k₂`.
* `StabCode.DistGE.interleave`: distance multiplication `≥ d₁ d₂`.
* `StabCode.LogicalFrame.interleave`: induced logical frame on `μ × κ`.
* `StabCode.interleave_unit`: for `κ = Unit`, `interleave` coincides with `StabCode.concat`.
* `StabCode.numLogical_iterate`, `StabCode.distGE_iterate`: the `L`-level iterated stabilizer
  code has parameters `[[∏ n_l, ∏ k_l, ≥ ∏ d_l]]`.
-/

open Finset Matrix Module Pauli

/-! ### Column-wise Pauli operations on `ι₁ × κ` -/

namespace Pauli.Interleave

section ColOps

variable {ι₁ κ : Type*}

/-- The restriction of `P : Pauli (ι₁ × κ)` to column `k : κ`, with trivial phase. -/
def colSlice (P : Pauli (ι₁ × κ)) (k : κ) : Pauli ι₁ :=
  ⟨fun i => P.x (i, k), fun i => P.z (i, k), 0⟩

@[simp] theorem colSlice_x (P : Pauli (ι₁ × κ)) (k : κ) (i : ι₁) :
    (colSlice P k).x i = P.x (i, k) := rfl

@[simp] theorem colSlice_z (P : Pauli (ι₁ × κ)) (k : κ) (i : ι₁) :
    (colSlice P k).z i = P.z (i, k) := rfl

@[simp] theorem colSlice_phase (P : Pauli (ι₁ × κ)) (k : κ) : (colSlice P k).phase = 0 := rfl

@[simp] theorem colSlice_one (k : κ) : colSlice (1 : Pauli (ι₁ × κ)) k = 1 := rfl

theorem toSymp_eq_iff_colSlice {P Q : Pauli (ι₁ × κ)} :
    P.toSymp = Q.toSymp ↔ ∀ k, (colSlice P k).toSymp = (colSlice Q k).toSymp := by
  simp_rw [Symp.ext_xz_iff, GenPauli.x_toSymp, GenPauli.z_toSymp, funext_iff, Prod.forall,
    colSlice_x, colSlice_z]
  exact ⟨fun ⟨hx, hz⟩ k => ⟨fun i => hx i k, fun i => hz i k⟩,
    fun h => ⟨fun i k => (h k).1 i, fun i k => (h k).2 i⟩⟩

theorem toSymp_eq_zero_iff_colSlice {P : Pauli (ι₁ × κ)} :
    P.toSymp = 0 ↔ ∀ k, (colSlice P k).toSymp = 0 := by
  simpa using (toSymp_eq_iff_colSlice (P := P) (Q := 1))

variable [Fintype ι₁] [Fintype κ]

theorem blockSlice_mul (P Q : Pauli (ι₁ × κ)) (i : ι₁) :
    blockSlice P i * blockSlice Q i =
      scalar (F2.toPhase ((blockSlice P i).z ⬝ᵥ (blockSlice Q i).x)) *
        blockSlice (P * Q) i := by
  ext1
  · funext k; simp
  · funext k; simp
  · simp

/-- The embedding of `Pauli ι₁` into column `k` of `Pauli (ι₁ × κ)`. -/
def embedCol [DecidableEq κ] (k : κ) : Pauli ι₁ →* Pauli (ι₁ × κ) where
  toFun P :=
    ⟨fun p => if p.2 = k then P.x p.1 else 0,
     fun p => if p.2 = k then P.z p.1 else 0,
     P.phase⟩
  map_one' := by ext1 <;> [funext p; funext p; rfl] <;> simp
  map_mul' P Q := by
    ext1
    · funext p; by_cases h : p.2 = k <;> simp [h]
    · funext p; by_cases h : p.2 = k <;> simp [h]
    · have hdot : (fun p : ι₁ × κ => if p.2 = k then P.z p.1 else 0) ⬝ᵥ
          (fun p : ι₁ × κ => if p.2 = k then Q.x p.1 else 0) = P.z ⬝ᵥ Q.x := by
        simp only [dotProduct, Fintype.sum_prod_type_right]
        rw [Finset.sum_eq_single k]
        · simp
        · intro k' _ hk'; simp [hk']
        · intro hk; exact absurd (Finset.mem_univ k) hk
      simp [hdot]

@[simp] theorem embedCol_x [DecidableEq κ] (k : κ) (P : Pauli ι₁) (p : ι₁ × κ) :
    (embedCol k P).x p = if p.2 = k then P.x p.1 else 0 := rfl

@[simp] theorem embedCol_z [DecidableEq κ] (k : κ) (P : Pauli ι₁) (p : ι₁ × κ) :
    (embedCol k P).z p = if p.2 = k then P.z p.1 else 0 := rfl

@[simp] theorem embedCol_phase [DecidableEq κ] (k : κ) (P : Pauli ι₁) :
    (embedCol k P).phase = P.phase := rfl

@[simp] theorem embedCol_neg_one [DecidableEq κ] (k : κ) :
    embedCol k (-1 : Pauli ι₁) = -1 := by
  ext1 <;> [funext p; funext p; rfl] <;> simp

theorem embedCol_injective [DecidableEq κ] (k : κ) :
    Function.Injective (embedCol (ι₁ := ι₁) (κ := κ) k) :=
  Pauli.injective_of_map_neg_one _ (embedCol_neg_one k)

theorem isHermitian_embedCol_iff [DecidableEq κ] (k : κ) (P : Pauli ι₁) :
    (embedCol k P).IsHermitian ↔ P.IsHermitian := by
  rw [GenPauli.isHermitian_iff, GenPauli.isHermitian_iff, ← map_inv]
  exact (embedCol_injective k).eq_iff

theorem form_embedCol_same [DecidableEq κ] (k : κ) (P Q : Pauli ι₁) :
    Symp.form (embedCol k P).toSymp (embedCol k Q).toSymp = Symp.form P.toSymp Q.toSymp := by
  simp only [Symp.form_apply, GenPauli.x_toSymp, GenPauli.z_toSymp, dotProduct,
    Fintype.sum_prod_type_right, embedCol_x, embedCol_z]
  congr 1 <;>
  · rw [Finset.sum_eq_single k]
    · simp
    · intro k' _ hk'; simp [hk']
    · intro hk; exact absurd (Finset.mem_univ k) hk

theorem form_embedCol_of_ne [DecidableEq κ] {k k' : κ} (h : k ≠ k') (P Q : Pauli ι₁) :
    Symp.form (embedCol k P).toSymp (embedCol k' Q).toSymp = 0 := by
  simp only [Symp.form_apply, GenPauli.x_toSymp, GenPauli.z_toSymp, dotProduct,
    Fintype.sum_prod_type_right, embedCol_x, embedCol_z]
  simp [h.symm]

/-- Column-wise product `(κ → Pauli ι₁) →* Pauli (ι₁ × κ)`. -/
def colProd : (κ → Pauli ι₁) →* Pauli (ι₁ × κ) where
  toFun N := ⟨fun p => (N p.2).x p.1, fun p => (N p.2).z p.1, ∑ k, (N k).phase⟩
  map_one' := by ext1 <;> [funext p; funext p; simp] <;> rfl
  map_mul' M N := by
    ext1
    · rfl
    · rfl
    · simp only [GenPauli.mul_phase, Pi.mul_apply, Finset.sum_add_distrib, ← map_sum,
        dotProduct, Fintype.sum_prod_type_right]

@[simp] theorem colProd_x (N : κ → Pauli ι₁) (p : ι₁ × κ) :
    (colProd N).x p = (N p.2).x p.1 := rfl

@[simp] theorem colProd_z (N : κ → Pauli ι₁) (p : ι₁ × κ) :
    (colProd N).z p = (N p.2).z p.1 := rfl

@[simp] theorem colProd_phase (N : κ → Pauli ι₁) :
    (colProd N).phase = ∑ k, (N k).phase := rfl

@[simp] theorem colProd_mulSingle [DecidableEq κ] (k : κ) (P : Pauli ι₁) :
    colProd (Pi.mulSingle k P) = embedCol k P := by
  ext1
  · funext p; by_cases h : p.2 = k <;> simp [h]
  · funext p; by_cases h : p.2 = k <;> simp [h]
  · rw [colProd_phase, embedCol_phase, Finset.sum_eq_single k]
    · simp
    · intro k' _ hk'; simp [hk']
    · intro hk; exact absurd (Finset.mem_univ k) hk

@[simp] theorem toSymp_colSlice_colProd (N : κ → Pauli ι₁) (k : κ) :
    (colSlice (colProd N) k).toSymp = (N k).toSymp := by
  apply Symp.ext_xz <;> rfl

@[simp] theorem toSymp_colSlice_embedCol_same [DecidableEq κ] (k : κ) (P : Pauli ι₁) :
    (colSlice (embedCol k P) k).toSymp = P.toSymp := by
  apply Symp.ext_xz <;> funext i <;>
    simp only [GenPauli.x_toSymp, GenPauli.z_toSymp, colSlice_x, colSlice_z, embedCol_x,
      embedCol_z, ite_true]

theorem colSlice_embedCol_of_ne [DecidableEq κ] {k k' : κ} (h : k ≠ k') (P : Pauli ι₁) :
    colSlice (embedCol k P) k' = 1 := by
  ext1
  · funext i; simp [h.symm]
  · funext i; simp [h.symm]
  · rfl

theorem form_eq_sum_colSlice (P Q : Pauli (ι₁ × κ)) :
    Symp.form P.toSymp Q.toSymp =
      ∑ k : κ, Symp.form (colSlice P k).toSymp (colSlice Q k).toSymp := by
  simp only [Symp.form_apply, GenPauli.x_toSymp, GenPauli.z_toSymp, dotProduct,
    Fintype.sum_prod_type_right, Finset.sum_sub_distrib, colSlice_x, colSlice_z]

theorem form_embedCol_right [DecidableEq κ] (k : κ) (P : Pauli ι₁) (Q : Pauli (ι₁ × κ)) :
    Symp.form (embedCol k P).toSymp Q.toSymp = Symp.form P.toSymp (colSlice Q k).toSymp := by
  rw [form_eq_sum_colSlice, Finset.sum_eq_single k]
  · rw [toSymp_colSlice_embedCol_same]
  · intro k' _ hk'
    rw [colSlice_embedCol_of_ne hk'.symm, GenPauli.toSymp_one, map_zero, LinearMap.zero_apply]
  · intro hk; exact absurd (Finset.mem_univ k) hk

theorem commute_embedCol_iff [DecidableEq κ] (k : κ) (P : Pauli ι₁) (Q : Pauli (ι₁ × κ)) :
    Commute (embedCol k P) Q ↔ Commute P (colSlice Q k) := by
  rw [Pauli.commute_iff, Pauli.commute_iff, form_embedCol_right]

end ColOps

end Pauli.Interleave

open Pauli.Interleave

/-! ### Row-wise encoding for multi-qubit inner logical frames -/

namespace StabCode

section RowEncode

variable {ι₁ ι₂ κ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype κ] [DecidableEq κ]

namespace LogicalFrame

variable {S₂ : StabCode ι₂} (L : S₂.LogicalFrame κ)

/-- The homomorphism encoding Pauli operators on `ι₁ × κ` into `Pauli (ι₁ × ι₂)` by replacing
each row `i : ι₁` (a `κ`-qubit Pauli operator) with its logical image under `L` on block `i`. -/
noncomputable def encodeRows : Pauli (ι₁ × κ) →* Pauli (ι₁ × ι₂) where
  toFun P := scalar P.phase * blockProd fun i => L.toHom (blockSlice P i)
  map_one' := by simp
  map_mul' P Q := by
    have hmul : (fun i : ι₁ => L.toHom (blockSlice P i)) *
          (fun i => L.toHom (blockSlice Q i)) =
        fun i => scalar (F2.toPhase ((blockSlice P i).z ⬝ᵥ (blockSlice Q i).x)) *
          L.toHom (blockSlice (P * Q) i) := by
      funext i
      rw [Pi.mul_apply, ← map_mul, blockSlice_mul, map_mul, L.toHom_scalar]
    symm
    calc scalar P.phase * blockProd (fun i => L.toHom (blockSlice P i)) *
            (scalar Q.phase * blockProd (fun i => L.toHom (blockSlice Q i)))
        = scalar P.phase * scalar Q.phase *
            (blockProd (fun i => L.toHom (blockSlice P i)) *
              blockProd (fun i => L.toHom (blockSlice Q i))) := by
          rw [mul_assoc, ← mul_assoc (blockProd _) (scalar Q.phase),
            ← GenPauli.scalar_mul_comm Q.phase (blockProd _)]
          simp only [mul_assoc]
      _ = scalar (P.phase + Q.phase) *
            blockProd ((fun i => L.toHom (blockSlice P i)) *
              (fun i => L.toHom (blockSlice Q i))) := by
          rw [← GenPauli.scalar_add, ← map_mul]
      _ = scalar (P.phase + Q.phase) *
            (scalar (∑ i, F2.toPhase ((blockSlice P i).z ⬝ᵥ (blockSlice Q i).x)) *
              blockProd (fun i => L.toHom (blockSlice (P * Q) i))) := by
          rw [hmul, blockProd_scalar_mul]
      _ = scalar (P.phase + Q.phase + F2.toPhase (P.z ⬝ᵥ Q.x)) *
            blockProd (fun i => L.toHom (blockSlice (P * Q) i)) := by
          rw [← mul_assoc, ← GenPauli.scalar_add, ← map_sum]
          congr 2
          simp [dotProduct, Fintype.sum_prod_type, blockSlice_x, blockSlice_z]

@[simp] theorem encodeRows_scalar (a : ZMod 4) :
    L.encodeRows (scalar a : Pauli (ι₁ × κ)) = scalar a := by
  simp [encodeRows]

@[simp] theorem encodeRows_neg_one : L.encodeRows (-1 : Pauli (ι₁ × κ)) = -1 := by
  rw [GenPauli.neg_one_eq_scalar, GenPauli.neg_one_eq_scalar, encodeRows_scalar]

theorem encodeRows_injective : Function.Injective (L.encodeRows (ι₁ := ι₁)) :=
  Pauli.injective_of_map_neg_one _ L.encodeRows_neg_one

@[simp] theorem toSymp_blockSlice_encodeRows (P : Pauli (ι₁ × κ)) (i : ι₁) :
    (blockSlice (L.encodeRows P) i).toSymp = (L.toHom (blockSlice P i)).toSymp := by
  change (blockSlice (scalar P.phase * blockProd fun i' => L.toHom (blockSlice P i')) i).toSymp = _
  rw [toSymp_blockSlice_mul, blockSlice_scalar, GenPauli.toSymp_one, zero_add,
    toSymp_blockSlice_blockProd]

theorem blockSlice_encodeRows_mem_normalizer (P : Pauli (ι₁ × κ)) (i : ι₁) :
    blockSlice (L.encodeRows P) i ∈ S₂.normalizer :=
  (mem_normalizer_congr (L.toSymp_blockSlice_encodeRows P i)).2 (L.toHom_mem_normalizer _)

theorem form_encodeRows (P Q : Pauli (ι₁ × κ)) :
    Symp.form (L.encodeRows P).toSymp (L.encodeRows Q).toSymp = Symp.form P.toSymp Q.toSymp := by
  rw [form_eq_sum_blockSlice, form_eq_sum_blockSlice]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [toSymp_blockSlice_encodeRows, toSymp_blockSlice_encodeRows, L.form_toHom]

theorem isHermitian_encodeRows_iff {P : Pauli (ι₁ × κ)} :
    (L.encodeRows P).IsHermitian ↔ P.IsHermitian := by
  rw [GenPauli.isHermitian_iff, GenPauli.isHermitian_iff, ← map_inv]
  exact L.encodeRows_injective.eq_iff

theorem commute_encodeRows_blockProd (P : Pauli (ι₁ × κ)) {M : ι₁ → Pauli ι₂}
    (hM : ∀ i, M i ∈ S₂) : Commute (L.encodeRows P) (blockProd M) := by
  rw [Pauli.commute_iff, form_eq_sum_blockSlice]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [toSymp_blockSlice_blockProd, Symp.form_eq_zero_comm]
  exact Pauli.commute_iff.1 (L.blockSlice_encodeRows_mem_normalizer P i (M i) (hM i))

omit [Fintype ι₁] in
open Classical in
/-- The `ι₁ × κ`-qubit logical Pauli operator induced by an operator `E : Pauli (ι₁ × ι₂)`
acting on the blocks of `S₂`. -/
noncomputable def topLogicalRows (E : Pauli (ι₁ × ι₂)) : Pauli (ι₁ × κ) :=
  ⟨fun p => if h : blockSlice E p.1 ∈ S₂.normalizer then
      (L.logicalHom ⟨blockSlice E p.1, h⟩).x p.2 else 0,
   fun p => if h : blockSlice E p.1 ∈ S₂.normalizer then
      (L.logicalHom ⟨blockSlice E p.1, h⟩).z p.2 else 0,
   0⟩

omit [Fintype ι₁] in
theorem toSymp_blockSlice_topLogicalRows {E : Pauli (ι₁ × ι₂)} {i : ι₁}
    (hi : blockSlice E i ∈ S₂.normalizer) :
    (blockSlice (L.topLogicalRows E) i).toSymp =
      (L.logicalHom ⟨blockSlice E i, hi⟩).toSymp := by
  apply Symp.ext_xz <;> funext k <;>
    simp only [GenPauli.x_toSymp, GenPauli.z_toSymp, blockSlice_x, blockSlice_z,
      topLogicalRows, hi, dite_true]

theorem exists_blockProd_toSymp_eq_rows {E : Pauli (ι₁ × ι₂)}
    (hE : ∀ i, blockSlice E i ∈ S₂.normalizer) :
    ∃ M : ι₁ → Pauli ι₂, (∀ i, M i ∈ S₂) ∧
      E.toSymp = (L.encodeRows (L.topLogicalRows E) * blockProd M).toSymp := by
  refine ⟨fun i => (L.toHom (L.logicalHom ⟨blockSlice E i, hE i⟩))⁻¹ * blockSlice E i,
    fun i => L.toHom_logicalHom_inv_mul_mem ⟨blockSlice E i, hE i⟩, ?_⟩
  rw [toSymp_eq_iff_blockSlice]
  intro i
  rw [toSymp_blockSlice_mul, L.toSymp_blockSlice_encodeRows, toSymp_blockSlice_blockProd,
    GenPauli.toSymp_mul, GenPauli.toSymp_inv]
  have hrow : (L.toHom (blockSlice (L.topLogicalRows E) i)).toSymp =
      (L.toHom (L.logicalHom ⟨blockSlice E i, hE i⟩)).toSymp := by
    obtain ⟨a, ha⟩ := GenPauli.toSymp_eq_iff.1 (L.toSymp_blockSlice_topLogicalRows (hE i))
    rw [ha, map_mul, L.toHom_scalar, GenPauli.toSymp_mul, GenPauli.toSymp_scalar, zero_add]
  rw [hrow]
  abel

theorem form_encodeRows_eq_form_topLogicalRows {E : Pauli (ι₁ × ι₂)}
    (hE : ∀ i, blockSlice E i ∈ S₂.normalizer) (N : Pauli (ι₁ × κ)) :
    Symp.form (L.encodeRows N).toSymp E.toSymp =
      Symp.form N.toSymp (L.topLogicalRows E).toSymp := by
  obtain ⟨M, hM, hsymp⟩ := L.exists_blockProd_toSymp_eq_rows hE
  rw [hsymp, GenPauli.toSymp_mul, map_add, L.form_encodeRows,
    Pauli.commute_iff.1 (L.commute_encodeRows_blockProd N hM), add_zero]

theorem toSymp_topLogicalRows_encodeRows (P : Pauli (ι₁ × κ)) :
    (L.topLogicalRows (L.encodeRows P)).toSymp = P.toSymp := by
  rw [toSymp_eq_iff_blockSlice]
  intro i
  rw [L.toSymp_blockSlice_topLogicalRows (L.blockSlice_encodeRows_mem_normalizer P i)]
  obtain ⟨a, ha⟩ := GenPauli.toSymp_eq_iff.1 (L.toSymp_blockSlice_encodeRows P i).symm
  have hsub :
      (⟨blockSlice (L.encodeRows P) i, L.blockSlice_encodeRows_mem_normalizer P i⟩ :
        S₂.normalizer) =
      ⟨scalar a, S₂.scalar_mem_normalizer a⟩ *
        ⟨L.toHom (blockSlice P i), L.toHom_mem_normalizer (blockSlice P i)⟩ :=
    Subtype.ext ha
  rw [hsub, map_mul, L.logicalHom_scalar, L.logicalHom_toHom, GenPauli.toSymp_mul,
    GenPauli.toSymp_scalar, zero_add]

omit [Fintype ι₁] in
theorem blockSlice_topLogicalRows_ne_zero_iff {E : Pauli (ι₁ × ι₂)}
    (hE : ∀ i, blockSlice E i ∈ S₂.normalizer) (i : ι₁) :
    (blockSlice (L.topLogicalRows E) i).toSymp ≠ 0 ↔ (blockSlice E i).toSymp ∉ S₂.hat := by
  rw [L.toSymp_blockSlice_topLogicalRows (hE i)]
  constructor
  · intro hne hhat
    obtain ⟨a, ha⟩ := toSymp_mem_hat_iff.1 hhat
    have h1 : L.logicalHom (⟨scalar a, S₂.scalar_mem_normalizer a⟩ *
        ⟨blockSlice E i, hE i⟩) = 1 :=
      L.logicalHom_eq_one_iff.2 ha
    rw [map_mul, L.logicalHom_scalar] at h1
    have h0 := congrArg GenPauli.toSymp h1
    rw [GenPauli.toSymp_mul, GenPauli.toSymp_scalar, zero_add, GenPauli.toSymp_one] at h0
    exact hne h0
  · intro hnot h0
    apply hnot
    have hsc := GenPauli.toSymp_eq_zero_iff.1 h0
    set N : S₂.normalizer := ⟨blockSlice E i, hE i⟩
    have hmem : (L.toHom (L.logicalHom N))⁻¹ * blockSlice E i ∈ S₂ :=
      L.toHom_logicalHom_inv_mul_mem N
    refine toSymp_mem_hat_iff.2 ⟨-(L.logicalHom N).phase, ?_⟩
    rwa [hsc, L.toHom_scalar, GenPauli.scalar_inv] at hmem

end LogicalFrame

/-! ### Row concatenation `concatRows` -/

section ConcatRows

variable (A : StabCode (ι₁ × κ)) (S₂ : StabCode ι₂) (L : S₂.LogicalFrame κ)

private def concatRowsSubgroup : Subgroup (Pauli (ι₁ × ι₂)) where
  carrier := {Q | ∃ (N : Pauli (ι₁ × κ)) (M : ι₁ → Pauli ι₂),
    N ∈ A ∧ (∀ i, M i ∈ S₂) ∧ Q = L.encodeRows N * blockProd M}
  one_mem' := ⟨1, 1, one_mem A, fun _ => one_mem S₂, by simp⟩
  mul_mem' := by
    rintro _ _ ⟨N₁, M₁, hN₁, hM₁, rfl⟩ ⟨N₂, M₂, hN₂, hM₂, rfl⟩
    refine ⟨N₁ * N₂, M₁ * M₂, mul_mem hN₁ hN₂, fun i => mul_mem (hM₁ i) (hM₂ i), ?_⟩
    rw [map_mul, map_mul, mul_assoc, ← mul_assoc (blockProd M₁) (L.encodeRows N₂),
      (L.commute_encodeRows_blockProd N₂ hM₁).symm.eq]
    simp only [mul_assoc]
  inv_mem' := by
    rintro _ ⟨N, M, hN, hM, rfl⟩
    refine ⟨N⁻¹, M⁻¹, inv_mem hN, fun i => inv_mem (hM i), ?_⟩
    rw [_root_.mul_inv_rev, ← map_inv, ← map_inv,
      (L.commute_encodeRows_blockProd N⁻¹ (M := M⁻¹) (fun i => inv_mem (hM i))).symm.eq]

private theorem eq_one_of_toSymp_encodeRows_mul_blockProd_eq_zero {N : Pauli (ι₁ × κ)}
    {M : ι₁ → Pauli ι₂} (hN : N ∈ A) (hM : ∀ i, M i ∈ S₂)
    (h0 : (L.encodeRows N * blockProd M).toSymp = 0) : N = 1 ∧ M = 1 := by
  have hN0 : N.toSymp = 0 := toSymp_eq_zero_iff_blockSlice.2 fun i => by
    have hi : (blockSlice (L.encodeRows N * blockProd M) i).toSymp = 0 :=
      toSymp_eq_zero_iff_blockSlice.1 h0 i
    rw [toSymp_blockSlice_mul, L.toSymp_blockSlice_encodeRows, toSymp_blockSlice_blockProd] at hi
    have hhat : (L.toHom (blockSlice N i)).toSymp ∈ S₂.hat := by
      have heq : (L.toHom (blockSlice N i)).toSymp = -(M i).toSymp := eq_neg_of_add_eq_zero_left hi
      rw [heq]
      exact neg_mem (toSymp_mem_hat (hM i))
    exact L.toSymp_toHom_mem_hat_iff.1 hhat
  have hN1 : N = 1 := A.eq_one_of_toSymp_eq_zero hN hN0
  subst hN1
  refine ⟨rfl, funext fun i => ?_⟩
  rw [map_one, one_mul] at h0
  have hMi0 : (M i).toSymp = 0 := by
    have hi := toSymp_eq_zero_iff_blockSlice.1 h0 i
    rwa [toSymp_blockSlice_blockProd] at hi
  exact S₂.eq_one_of_toSymp_eq_zero (hM i) hMi0

/-- Row-concatenated stabilizer code: encodes each row `i : ι₁` of `A : StabCode (ι₁ × κ)` into
block `i` of `S₂` via the `κ`-qubit logical frame `L`. -/
def concatRows : StabCode (ι₁ × ι₂) where
  toSubgroup := concatRowsSubgroup A S₂ L
  neg_one_notMem' := by
    rintro ⟨N, M, hN, hM, hneg⟩
    have h0 : (L.encodeRows N * blockProd M).toSymp = 0 := by
      rw [← hneg, GenPauli.toSymp_neg, GenPauli.toSymp_one]
    obtain ⟨rfl, rfl⟩ := eq_one_of_toSymp_encodeRows_mul_blockProd_eq_zero A S₂ L hN hM h0
    simp only [map_one, mul_one] at hneg
    exact GenPauli.neg_one_ne_one hneg

theorem mem_concatRows_iff {Q : Pauli (ι₁ × ι₂)} :
    Q ∈ A.concatRows S₂ L ↔
      ∃ (N : Pauli (ι₁ × κ)) (M : ι₁ → Pauli ι₂),
        N ∈ A ∧ (∀ i, M i ∈ S₂) ∧ Q = L.encodeRows N * blockProd M :=
  Iff.rfl

theorem encodeRows_mem_concatRows {N : Pauli (ι₁ × κ)} (hN : N ∈ A) :
    L.encodeRows N ∈ A.concatRows S₂ L :=
  ⟨N, 1, hN, fun _ => one_mem S₂, by simp⟩

theorem blockProd_mem_concatRows {M : ι₁ → Pauli ι₂} (hM : ∀ i, M i ∈ S₂) :
    blockProd M ∈ A.concatRows S₂ L :=
  ⟨1, M, one_mem A, hM, by simp⟩

theorem embedBlock_mem_concatRows [DecidableEq ι₁] (i : ι₁) {M : Pauli ι₂} (hM : M ∈ S₂) :
    embedBlock i M ∈ A.concatRows S₂ L := by
  rw [← blockProd_mulSingle]
  exact blockProd_mem_concatRows A S₂ L fun i' => by
    by_cases h : i' = i
    · subst h; simpa using hM
    · simp [h, one_mem S₂]

noncomputable def concatRowsEquiv : A × (ι₁ → S₂) ≃ A.concatRows S₂ L where
  toFun p :=
    ⟨L.encodeRows p.1.val * blockProd (fun i => (p.2 i).val),
      ⟨p.1.val, fun i => (p.2 i).val, p.1.property, fun i => (p.2 i).property, rfl⟩⟩
  invFun Q :=
    let h := (mem_concatRows_iff A S₂ L).1 Q.property
    (⟨h.choose, h.choose_spec.choose_spec.1⟩,
      fun i => ⟨h.choose_spec.choose i, h.choose_spec.choose_spec.2.1 i⟩)
  left_inv p := by
    dsimp only
    generalize_proofs h
    let M₀ : ι₁ → Pauli ι₂ := h.choose_spec.choose
    let Mp : ι₁ → Pauli ι₂ := fun i => (p.2 i).val
    have hM₀ : ∀ i, M₀ i ∈ S₂ := h.choose_spec.choose_spec.2.1
    have heq : L.encodeRows h.choose * blockProd M₀ = L.encodeRows p.1.val * blockProd Mp :=
      h.choose_spec.choose_spec.2.2.symm
    have hmul : L.encodeRows (h.choose⁻¹ * p.1.val) * blockProd (M₀⁻¹ * Mp) = 1 := by
      have hc1 : Commute (L.encodeRows p.1.val) (blockProd M₀)⁻¹ :=
        (L.commute_encodeRows_blockProd p.1.val hM₀).inv_right
      have hc2 : Commute (L.encodeRows h.choose)⁻¹ (blockProd M₀)⁻¹ :=
        (L.commute_encodeRows_blockProd h.choose hM₀).inv_left.inv_right
      calc L.encodeRows (h.choose⁻¹ * p.1.val) * blockProd (M₀⁻¹ * Mp)
          = (L.encodeRows h.choose)⁻¹ * L.encodeRows p.1.val *
              ((blockProd M₀)⁻¹ * blockProd Mp) := by
            rw [map_mul, map_inv, map_mul, map_inv]
        _ = (L.encodeRows h.choose)⁻¹ * (L.encodeRows p.1.val * (blockProd M₀)⁻¹) *
              blockProd Mp := by simp only [mul_assoc]
        _ = (L.encodeRows h.choose)⁻¹ * ((blockProd M₀)⁻¹ * L.encodeRows p.1.val) *
              blockProd Mp := by rw [hc1.eq]
        _ = ((L.encodeRows h.choose)⁻¹ * (blockProd M₀)⁻¹) *
              (L.encodeRows p.1.val * blockProd Mp) := by simp only [mul_assoc]
        _ = (blockProd M₀)⁻¹ * (L.encodeRows h.choose)⁻¹ *
              (L.encodeRows p.1.val * blockProd Mp) := by rw [hc2.eq]
        _ = (L.encodeRows h.choose * blockProd M₀)⁻¹ *
              (L.encodeRows p.1.val * blockProd Mp) := by rw [_root_.mul_inv_rev]
        _ = 1 := by rw [heq, inv_mul_cancel]
    have h0 : (L.encodeRows (h.choose⁻¹ * p.1.val) * blockProd (M₀⁻¹ * Mp)).toSymp = 0 := by
      rw [hmul, GenPauli.toSymp_one]
    obtain ⟨hN, hM⟩ := eq_one_of_toSymp_encodeRows_mul_blockProd_eq_zero A S₂ L
      (mul_mem (inv_mem h.choose_spec.choose_spec.1) p.1.property)
      (fun i => mul_mem (inv_mem (hM₀ i)) (p.2 i).property) h0
    refine Prod.ext (Subtype.ext (inv_mul_eq_one.1 hN)) (funext fun i => Subtype.ext ?_)
    exact inv_mul_eq_one.1 (congrFun hM i)
  right_inv Q := by
    dsimp only
    generalize_proofs h
    exact Subtype.ext h.choose_spec.choose_spec.2.2.symm

theorem rank_concatRows :
    (A.concatRows S₂ L).rank = Fintype.card ι₁ * S₂.rank + A.rank := by
  have hcard : Nat.card (A.concatRows S₂ L) = Nat.card (A × (ι₁ → S₂)) :=
    Nat.card_congr (concatRowsEquiv A S₂ L).symm
  rw [card_eq, Nat.card_prod, Nat.card_fun, Nat.card_eq_fintype_card (α := ι₁), card_eq, card_eq,
    ← pow_mul, ← pow_add] at hcard
  have hpow := Nat.pow_right_injective le_rfl hcard
  rw [hpow, add_comm, mul_comm]

theorem numLogical_concatRows : (A.concatRows S₂ L).numLogical = A.numLogical := by
  have h1 := A.rank_add_numLogical
  have h2 := S₂.rank_add_numLogical
  have hL : S₂.numLogical = Fintype.card κ := L.card_eq.symm
  have hc := (A.concatRows S₂ L).rank_add_numLogical
  rw [rank_concatRows, Fintype.card_prod] at hc
  rw [Fintype.card_prod] at h1
  have h2' : Fintype.card ι₂ = S₂.rank + Fintype.card κ := by omega
  rw [h2', mul_add] at hc
  omega

theorem mem_normalizer_concatRows_iff {E : Pauli (ι₁ × ι₂)} :
    E ∈ (A.concatRows S₂ L).normalizer ↔
      (∀ i, blockSlice E i ∈ S₂.normalizer) ∧ L.topLogicalRows E ∈ A.normalizer := by
  classical
  constructor
  · intro hE
    have hblock : ∀ i, blockSlice E i ∈ S₂.normalizer := fun i M hM =>
      (commute_embedBlock_iff i M E).1 (hE _ (embedBlock_mem_concatRows A S₂ L i hM))
    refine ⟨hblock, fun N hN => ?_⟩
    change Commute N (L.topLogicalRows E)
    rw [Pauli.commute_iff, ← L.form_encodeRows_eq_form_topLogicalRows hblock N]
    exact Pauli.commute_iff.1 (hE _ (encodeRows_mem_concatRows A S₂ L hN))
  · rintro ⟨hblock, htop⟩ Q hQ
    obtain ⟨N, M, hN, hM, rfl⟩ := (mem_concatRows_iff A S₂ L).1 hQ
    have h1 : Commute (L.encodeRows N) E := by
      rw [Pauli.commute_iff, L.form_encodeRows_eq_form_topLogicalRows hblock N]
      exact Pauli.commute_iff.1 (htop N hN)
    have h2 : Commute (blockProd M) E := by
      rw [Pauli.commute_iff, form_eq_sum_blockSlice]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [toSymp_blockSlice_blockProd]
      exact Pauli.commute_iff.1 (hblock i (M i) (hM i))
    exact h1.mul_left h2

theorem toSymp_mem_hat_concatRows_iff {E : Pauli (ι₁ × ι₂)}
    (hE : ∀ i, blockSlice E i ∈ S₂.normalizer) :
    E.toSymp ∈ (A.concatRows S₂ L).hat ↔ (L.topLogicalRows E).toSymp ∈ A.hat := by
  obtain ⟨M, hM, hsymp⟩ := L.exists_blockProd_toSymp_eq_rows hE
  constructor
  · rintro ⟨Q, hQ, hQE⟩
    obtain ⟨N, M', hN, hM', rfl⟩ := (mem_concatRows_iff A S₂ L).1 hQ
    have heq : (L.topLogicalRows E).toSymp = N.toSymp := by
      rw [toSymp_eq_iff_blockSlice]
      intro i
      have hi : (blockSlice (L.encodeRows N * blockProd M') i).toSymp =
          (blockSlice (L.encodeRows (L.topLogicalRows E) * blockProd M) i).toSymp :=
        toSymp_eq_iff_blockSlice.1 (hQE.trans hsymp) i
      simp only [toSymp_blockSlice_mul, L.toSymp_blockSlice_encodeRows,
        toSymp_blockSlice_blockProd] at hi
      have hdiff : (L.toHom ((blockSlice N i)⁻¹ * blockSlice (L.topLogicalRows E) i)).toSymp ∈
          S₂.hat := by
        rw [map_mul, map_inv, GenPauli.toSymp_mul, GenPauli.toSymp_inv]
        have hsub : -(L.toHom (blockSlice N i)).toSymp +
              (L.toHom (blockSlice (L.topLogicalRows E) i)).toSymp =
            (M' i).toSymp - (M i).toSymp := by
          rw [eq_sub_iff_add_eq]
          calc -(L.toHom (blockSlice N i)).toSymp +
                  (L.toHom (blockSlice (L.topLogicalRows E) i)).toSymp + (M i).toSymp
              = -(L.toHom (blockSlice N i)).toSymp +
                  ((L.toHom (blockSlice (L.topLogicalRows E) i)).toSymp + (M i).toSymp) := by abel
            _ = -(L.toHom (blockSlice N i)).toSymp +
                  ((L.toHom (blockSlice N i)).toSymp + (M' i).toSymp) := by rw [hi]
            _ = (M' i).toSymp := by abel
        rw [hsub]
        exact sub_mem (toSymp_mem_hat (hM' i)) (toSymp_mem_hat (hM i))
      have h0 := L.toSymp_toHom_mem_hat_iff.1 hdiff
      rw [GenPauli.toSymp_mul, GenPauli.toSymp_inv] at h0
      exact (neg_add_eq_zero.1 h0).symm
    rw [heq]
    exact toSymp_mem_hat hN
  · rintro ⟨N, hN, hNE⟩
    have henc : (L.encodeRows N).toSymp = (L.encodeRows (L.topLogicalRows E)).toSymp := by
      rw [toSymp_eq_iff_blockSlice]
      intro i
      rw [L.toSymp_blockSlice_encodeRows, L.toSymp_blockSlice_encodeRows]
      have hrow : blockSlice N i = blockSlice (L.topLogicalRows E) i := by
        obtain ⟨hx, hz⟩ := Symp.mk_inj.1 hNE
        ext1
        · funext k; exact congrFun hx (i, k)
        · funext k; exact congrFun hz (i, k)
        · rfl
      rw [hrow]
    refine ⟨L.encodeRows N * blockProd M, ⟨N, M, hN, hM, rfl⟩, ?_⟩
    rw [hsymp, GenPauli.toSymp_mul, GenPauli.toSymp_mul, henc]

/-- Logical frame on `A.concatRows S₂ L` induced by a logical frame `LA` on `A`. -/
noncomputable def LogicalFrame.concatRows {lam : Type*} [Fintype lam]
    (LA : A.LogicalFrame lam) : (A.concatRows S₂ L).LogicalFrame lam where
  xbar j := L.encodeRows (LA.xbar j)
  zbar j := L.encodeRows (LA.zbar j)
  isHermitian_xbar j := L.isHermitian_encodeRows_iff.2 (LA.isHermitian_xbar j)
  isHermitian_zbar j := L.isHermitian_encodeRows_iff.2 (LA.isHermitian_zbar j)
  xbar_mem j := (mem_normalizer_concatRows_iff A S₂ L).2
    ⟨L.blockSlice_encodeRows_mem_normalizer _,
      (mem_normalizer_congr (L.toSymp_topLogicalRows_encodeRows _)).2 (LA.xbar_mem j)⟩
  zbar_mem j := (mem_normalizer_concatRows_iff A S₂ L).2
    ⟨L.blockSlice_encodeRows_mem_normalizer _,
      (mem_normalizer_congr (L.toSymp_topLogicalRows_encodeRows _)).2 (LA.zbar_mem j)⟩
  isSymplecticFamily :=
    { apply_x_x := fun i j => by
        rw [L.form_encodeRows]; exact LA.isSymplecticFamily.apply_x_x i j
      apply_z_z := fun i j => by
        rw [L.form_encodeRows]; exact LA.isSymplecticFamily.apply_z_z i j
      apply_z_x_self := fun j => by
        rw [L.form_encodeRows]; exact LA.isSymplecticFamily.apply_z_x_self j
      apply_z_x_of_ne := fun i j h => by
        rw [L.form_encodeRows]; exact LA.isSymplecticFamily.apply_z_x_of_ne i j h }
  card_eq := LA.card_eq.trans (numLogical_concatRows A S₂ L).symm

end ConcatRows

end RowEncode

/-! ### Independent copies of a stabilizer code -/

section Copies

variable {ι₁ : Type*} [Fintype ι₁] (S₁ : StabCode ι₁) (κ : Type*) [Fintype κ]

private def copiesSubgroup : Subgroup (Pauli (ι₁ × κ)) where
  carrier := {P | ∃ N : κ → Pauli ι₁, (∀ k, N k ∈ S₁) ∧ P = colProd N}
  one_mem' := ⟨1, fun _ => one_mem S₁, by simp⟩
  mul_mem' := by
    rintro _ _ ⟨N₁, hN₁, rfl⟩ ⟨N₂, hN₂, rfl⟩
    exact ⟨N₁ * N₂, fun k => mul_mem (hN₁ k) (hN₂ k), (map_mul colProd N₁ N₂).symm⟩
  inv_mem' := by
    rintro _ ⟨N, hN, rfl⟩
    exact ⟨N⁻¹, fun k => inv_mem (hN k), (map_inv colProd N).symm⟩

/-- `|κ|` independent copies of `S₁` placed side by side on `ι₁ × κ`. -/
def copies : StabCode (ι₁ × κ) where
  toSubgroup := copiesSubgroup S₁ κ
  neg_one_notMem' := by
    rintro ⟨N, hN, hneg⟩
    have h0 : (colProd N).toSymp = 0 := by
      rw [← hneg, GenPauli.toSymp_neg, GenPauli.toSymp_one]
    have hN1 : N = 1 := funext fun k => by
      have hk := toSymp_eq_zero_iff_colSlice.1 h0 k
      rw [toSymp_colSlice_colProd] at hk
      exact S₁.eq_one_of_toSymp_eq_zero (hN k) hk
    rw [hN1, map_one] at hneg
    exact GenPauli.neg_one_ne_one hneg

theorem mem_copies_iff {P : Pauli (ι₁ × κ)} :
    P ∈ S₁.copies κ ↔ ∃ N : κ → Pauli ι₁, (∀ k, N k ∈ S₁) ∧ P = colProd N :=
  Iff.rfl

theorem embedCol_mem_copies [DecidableEq κ] (k : κ) {N : Pauli ι₁} (hN : N ∈ S₁) :
    embedCol k N ∈ S₁.copies κ := by
  rw [← colProd_mulSingle]
  exact ⟨Pi.mulSingle k N, fun k' => by
    by_cases h : k' = k
    · subst h; simpa using hN
    · simp [h, one_mem S₁], rfl⟩

noncomputable def copiesEquiv : (κ → S₁) ≃ S₁.copies κ where
  toFun f := ⟨colProd fun k => (f k).val, ⟨fun k => (f k).val, fun k => (f k).property, rfl⟩⟩
  invFun P :=
    let h := (mem_copies_iff S₁ κ).1 P.property
    fun k => ⟨h.choose k, h.choose_spec.1 k⟩
  left_inv f := by
    funext k
    dsimp only
    generalize_proofs h
    have heq : colProd h.choose = colProd fun k' => (f k').val := h.choose_spec.2.symm
    have h0 : (colProd (h.choose⁻¹ * fun k' => (f k').val)).toSymp = 0 := by
      rw [map_mul, map_inv, heq, inv_mul_cancel, GenPauli.toSymp_one]
    have hk := toSymp_eq_zero_iff_colSlice.1 h0 k
    rw [toSymp_colSlice_colProd] at hk
    have h1 := S₁.eq_one_of_toSymp_eq_zero
      (mul_mem (inv_mem (h.choose_spec.1 k)) (f k).property) hk
    exact Subtype.ext (inv_mul_eq_one.1 h1)
  right_inv P := by
    dsimp only
    generalize_proofs h
    exact Subtype.ext h.choose_spec.2.symm

theorem rank_copies : (S₁.copies κ).rank = Fintype.card κ * S₁.rank := by
  have hcard : Nat.card (S₁.copies κ) = Nat.card (κ → S₁) :=
    Nat.card_congr (copiesEquiv S₁ κ).symm
  rw [card_eq, Nat.card_fun, Nat.card_eq_fintype_card (α := κ), card_eq, ← pow_mul] at hcard
  have hpow := Nat.pow_right_injective le_rfl hcard
  rw [hpow, mul_comm]

theorem numLogical_copies : (S₁.copies κ).numLogical = Fintype.card κ * S₁.numLogical := by
  have h1 := S₁.rank_add_numLogical
  have hc := (S₁.copies κ).rank_add_numLogical
  rw [rank_copies, Fintype.card_prod] at hc
  have : Fintype.card ι₁ * Fintype.card κ =
      Fintype.card κ * S₁.rank + Fintype.card κ * S₁.numLogical := by
    calc Fintype.card ι₁ * Fintype.card κ
        = Fintype.card κ * (S₁.rank + S₁.numLogical) := by rw [← h1, mul_comm]
      _ = Fintype.card κ * S₁.rank + Fintype.card κ * S₁.numLogical := mul_add _ _ _
  omega

theorem mem_normalizer_copies_iff {T : Pauli (ι₁ × κ)} :
    T ∈ (S₁.copies κ).normalizer ↔ ∀ k, colSlice T k ∈ S₁.normalizer := by
  classical
  constructor
  · intro hT k N hN
    exact (commute_embedCol_iff k N T).1 (hT _ (embedCol_mem_copies S₁ κ k hN))
  · intro hcol P hP
    obtain ⟨N, hN, rfl⟩ := (mem_copies_iff S₁ κ).1 hP
    change Commute (colProd N) T
    rw [Pauli.commute_iff, form_eq_sum_colSlice]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [toSymp_colSlice_colProd]
    exact Pauli.commute_iff.1 (hcol k (N k) (hN k))

theorem toSymp_mem_hat_copies_iff {T : Pauli (ι₁ × κ)} :
    T.toSymp ∈ (S₁.copies κ).hat ↔ ∀ k, (colSlice T k).toSymp ∈ S₁.hat := by
  constructor
  · rintro ⟨P, hP, hPT⟩ k
    obtain ⟨N, hN, rfl⟩ := (mem_copies_iff S₁ κ).1 hP
    have hk := toSymp_eq_iff_colSlice.1 hPT k
    rw [toSymp_colSlice_colProd] at hk
    exact hk ▸ toSymp_mem_hat (hN k)
  · intro hcol
    choose N hN hNT using hcol
    refine ⟨colProd N, ⟨N, hN, rfl⟩, ?_⟩
    rw [toSymp_eq_iff_colSlice]
    intro k
    rw [toSymp_colSlice_colProd]
    exact hNT k

/-- Induced logical frame on `S₁.copies κ` from a logical frame `L₁` of `S₁`. -/
noncomputable def LogicalFrame.copies {μ : Type*} [Fintype μ] [DecidableEq κ]
    (L₁ : S₁.LogicalFrame μ) : (S₁.copies κ).LogicalFrame (μ × κ) where
  xbar p := embedCol p.2 (L₁.xbar p.1)
  zbar p := embedCol p.2 (L₁.zbar p.1)
  isHermitian_xbar p := (isHermitian_embedCol_iff p.2 _).2 (L₁.isHermitian_xbar p.1)
  isHermitian_zbar p := (isHermitian_embedCol_iff p.2 _).2 (L₁.isHermitian_zbar p.1)
  xbar_mem p := (mem_normalizer_copies_iff S₁ κ).2 fun k => by
    by_cases h : k = p.2
    · rw [h]
      exact (mem_normalizer_congr (toSymp_colSlice_embedCol_same p.2 _)).2 (L₁.xbar_mem p.1)
    · rw [colSlice_embedCol_of_ne (Ne.symm h)]
      exact one_mem _
  zbar_mem p := (mem_normalizer_copies_iff S₁ κ).2 fun k => by
    by_cases h : k = p.2
    · rw [h]
      exact (mem_normalizer_congr (toSymp_colSlice_embedCol_same p.2 _)).2 (L₁.zbar_mem p.1)
    · rw [colSlice_embedCol_of_ne (Ne.symm h)]
      exact one_mem _
  isSymplecticFamily :=
    { apply_x_x := fun p q => by
        by_cases h : p.2 = q.2
        · rw [h, form_embedCol_same]; exact L₁.isSymplecticFamily.apply_x_x p.1 q.1
        · exact form_embedCol_of_ne h _ _
      apply_z_z := fun p q => by
        by_cases h : p.2 = q.2
        · rw [h, form_embedCol_same]; exact L₁.isSymplecticFamily.apply_z_z p.1 q.1
        · exact form_embedCol_of_ne h _ _
      apply_z_x_self := fun p => by
        rw [form_embedCol_same]; exact L₁.isSymplecticFamily.apply_z_x_self p.1
      apply_z_x_of_ne := fun p q hpq => by
        by_cases h : p.2 = q.2
        · have h1 : p.1 ≠ q.1 := fun h1 => hpq (Prod.ext h1 h)
          rw [h, form_embedCol_same]
          exact L₁.isSymplecticFamily.apply_z_x_of_ne p.1 q.1 h1
        · exact form_embedCol_of_ne h _ _ }
  card_eq := by
    rw [Fintype.card_prod, L₁.card_eq, numLogical_copies, mul_comm]

end Copies

/-! ### Interleaved concatenation of arbitrary stabilizer codes -/

section Interleave

variable {ι₁ ι₂ κ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype κ] [DecidableEq κ]
variable (S₁ : StabCode ι₁) (S₂ : StabCode ι₂) (L : S₂.LogicalFrame κ)

/-- **Yamasaki–Koashi interleaved concatenation of arbitrary stabilizer codes**
(arXiv:2207.08826v3, Theorem `general_rate`): takes `|κ| = k₂` independent copies of `S₁` on
`ι₁ × κ` and encodes each row `i : ι₁` into block `i` of `S₂` via the logical frame `L`. -/
def interleave : StabCode (ι₁ × ι₂) :=
  (S₁.copies κ).concatRows S₂ L

theorem rank_interleave :
    (S₁.interleave S₂ L).rank = Fintype.card ι₁ * S₂.rank + S₂.numLogical * S₁.rank := by
  rw [interleave, rank_concatRows, rank_copies, L.card_eq]

/-- **Logical qubit count of interleaved concatenation**: `k = k₁ k₂`. -/
theorem numLogical_interleave :
    (S₁.interleave S₂ L).numLogical = S₁.numLogical * S₂.numLogical := by
  rw [interleave, numLogical_concatRows, numLogical_copies, L.card_eq, mul_comm]

/-- **Distance multiplication for interleaved concatenation of arbitrary stabilizer codes**
(Yamasaki–Koashi, arXiv:2207.08826v3, Theorem `general_rate`, corrected to the lower bound
`≥ d₁ d₂`): if `S₁` has distance at least `d₁` and `S₂` has distance at least `d₂`, then
`S₁.interleave S₂ L` has distance at least `d₁ * d₂`. -/
theorem DistGE.interleave {S₁ : StabCode ι₁} {S₂ : StabCode ι₂} {L : S₂.LogicalFrame κ}
    {d₁ d₂ : ℕ} (h₁ : S₁.DistGE d₁) (h₂ : S₂.DistGE d₂) :
    (S₁.interleave S₂ L).DistGE (d₁ * d₂) := by
  intro E hE hw
  obtain ⟨hblock, htop⟩ := (mem_normalizer_concatRows_iff (S₁.copies κ) S₂ L).1 hE
  rw [StabCode.interleave, toSymp_mem_hat_concatRows_iff (S₁.copies κ) S₂ L hblock,
    toSymp_mem_hat_copies_iff]
  intro k
  have hk_norm : colSlice (L.topLogicalRows E) k ∈ S₁.normalizer :=
    (mem_normalizer_copies_iff S₁ κ).1 htop k
  refine h₁ _ hk_norm ?_
  refine Nat.lt_of_mul_lt_mul_right (a := d₂) (lt_of_le_of_lt ?_ hw)
  rw [weight_eq_sum_blockSlice E, GenPauli.weight_eq_card_support, Finset.card_eq_sum_ones,
    Finset.sum_mul]
  calc ∑ _ ∈ (colSlice (L.topLogicalRows E) k).support, 1 * d₂
      ≤ ∑ i ∈ (colSlice (L.topLogicalRows E) k).support, (blockSlice E i).weight := by
        refine Finset.sum_le_sum fun i hi => ?_
        rw [one_mul]
        have hrow_ne : (blockSlice (L.topLogicalRows E) i).toSymp ≠ 0 := by
          intro h0
          have hxz := Symp.mk_eq_zero.1 h0
          have hxi : (L.topLogicalRows E).x (i, k) = 0 := congrFun hxz.1 k
          have hzi : (L.topLogicalRows E).z (i, k) = 0 := congrFun hxz.2 k
          have hmem := GenPauli.mem_support.1 hi
          simp [colSlice_x, colSlice_z, hxi, hzi] at hmem
        have hnot := (L.blockSlice_topLogicalRows_ne_zero_iff hblock i).1 hrow_ne
        by_contra hlt
        exact hnot (h₂ _ (hblock i) (not_le.1 hlt))
    _ ≤ ∑ i : ι₁, (blockSlice E i).weight :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ _)

/-- Induced logical frame on `S₁.interleave S₂ L` from `L₁ : S₁.LogicalFrame μ` and
`L : S₂.LogicalFrame κ`. -/
noncomputable def LogicalFrame.interleave {μ : Type*} [Fintype μ]
    {S₁ : StabCode ι₁} {S₂ : StabCode ι₂}
    (L₁ : S₁.LogicalFrame μ) (L : S₂.LogicalFrame κ) :
    (S₁.interleave S₂ L).LogicalFrame (μ × κ) :=
  LogicalFrame.concatRows (S₁.copies κ) S₂ L (LogicalFrame.copies S₁ κ L₁)

/-- For a single-qubit inner code (`κ = Unit`), interleaved concatenation agrees with the usual
stabilizer concatenation `S₁.concat S₂ L`. -/
theorem interleave_unit_toSubgroup_eq_concat (S₁ : StabCode ι₁) (S₂ : StabCode ι₂)
    (L : S₂.LogicalFrame Unit) :
    (S₁.interleave S₂ L).toSubgroup = (S₁.concat S₂ L).toSubgroup := by
  have henc : ∀ N : Pauli ι₁,
      L.encodeRows (colProd fun _ : Unit => N) = L.encodeTop N := by
    intro N
    change scalar (∑ _ : Unit, N.phase) *
        blockProd (fun i => L.toHom (blockSlice (colProd fun _ : Unit => N) i)) =
      scalar N.phase * blockProd (fun i => L.toHom (site N i))
    have h1 : (∑ _ : Unit, N.phase) = N.phase := by simp
    have h2 : (fun i => L.toHom (blockSlice (colProd fun _ : Unit => N) i)) =
        (fun i => L.toHom (site N i)) := rfl
    rw [h1, h2]
  ext Q
  change Q ∈ S₁.interleave S₂ L ↔ Q ∈ S₁.concat S₂ L
  rw [interleave, mem_concatRows_iff, mem_concat_iff]
  constructor
  · rintro ⟨N, M, ⟨f, hf, rfl⟩, hM, rfl⟩
    refine ⟨f (), M, hf (), hM, ?_⟩
    have hf_eq : f = fun _ : Unit => f () := funext fun u => by cases u; rfl
    rw [hf_eq, henc]
  · rintro ⟨N, M, hN, hM, rfl⟩
    exact ⟨colProd fun _ : Unit => N, M, ⟨fun _ => N, fun _ => hN, rfl⟩, hM, by rw [henc]⟩

end Interleave

/-! ### Iterated interleaved concatenation of arbitrary stabilizer codes -/

section Iterate

/-- The trivial `[[1, 1, 1]]` stabilizer code on one qubit (`⊥`), starting the iteration. -/
def unitStabCode : StabCode Unit where
  toSubgroup := ⊥
  neg_one_notMem' h := GenPauli.neg_one_ne_one (Subgroup.mem_bot.1 h)

theorem rank_unitStabCode : unitStabCode.rank = 0 := by
  have h : Nat.card unitStabCode = 1 :=
    Nat.card_eq_one_iff_unique.2
      ⟨⟨fun x y => Subtype.ext ((Subgroup.mem_bot.1 x.property).trans
          (Subgroup.mem_bot.1 y.property).symm)⟩,
        ⟨⟨1, one_mem _⟩⟩⟩
  rw [card_eq] at h
  exact Nat.pow_right_injective le_rfl (by simpa using h)

theorem numLogical_unitStabCode : unitStabCode.numLogical = 1 := by
  have h := unitStabCode.rank_add_numLogical
  rw [rank_unitStabCode, Fintype.card_unit] at h
  omega

theorem distGE_unitStabCode : unitStabCode.DistGE 1 := by
  intro E _ hw
  have h0 : E.weight = 0 := by omega
  rw [GenPauli.weight_def, Symp.weight_eq_zero] at h0
  rw [h0]
  exact zero_mem _

/-- The canonical logical frame `X̄ = X ()`, `Z̄ = Z ()` of `unitStabCode`. -/
def unitLogicalFrame : unitStabCode.LogicalFrame Unit where
  xbar _ := Pauli.X ()
  zbar _ := Pauli.Z ()
  isHermitian_xbar _ := Pauli.isHermitian_X ()
  isHermitian_zbar _ := Pauli.isHermitian_Z ()
  xbar_mem _ := fun M hM => by
    rw [show M = 1 from Subgroup.mem_bot.1 hM]; exact Commute.one_left _
  zbar_mem _ := fun M hM => by
    rw [show M = 1 from Subgroup.mem_bot.1 hM]; exact Commute.one_left _
  isSymplecticFamily :=
    { apply_x_x := fun _ _ => by simp
      apply_z_z := fun _ _ => by simp
      apply_z_x_self := fun _ => by simp [Symp.form_apply, GenPauli.toSymp, dotProduct]
      apply_z_x_of_ne := fun u v h => absurd (Subsingleton.elim u v) h }
  card_eq := by rw [Fintype.card_unit, numLogical_unitStabCode]

variable {Q K : ℕ → Type} [∀ l, Fintype (Q l)] [∀ l, Fintype (K l)] [∀ l, DecidableEq (K l)]

/-- Iterated interleaved concatenation with its induced logical frame, for an arbitrary sequence
of stabilizer codes `S l` on `Q l` with logical frames `L l : (S l).LogicalFrame (K l)`. -/
noncomputable def iterateAux (S : ∀ l, StabCode (Q l))
    (L : ∀ l, (S l).LogicalFrame (K l)) :
    ∀ n, Σ D : StabCode (CSSCode.IterIndex Q n), D.LogicalFrame (CSSCode.IterIndex K n)
  | 0 => ⟨unitStabCode, unitLogicalFrame⟩
  | n + 1 =>
    let prev := iterateAux S L n
    ⟨(S n).interleave prev.1 prev.2, (L n).interleave prev.2⟩

/-- **Iterated interleaved concatenation `Q^{(n)}` of arbitrary stabilizer codes**
(Yamasaki–Koashi, arXiv:2207.08826v3, Theorem `general_rate`, first statement). -/
noncomputable def iterate (S : ∀ l, StabCode (Q l))
    (L : ∀ l, (S l).LogicalFrame (K l)) (n : ℕ) : StabCode (CSSCode.IterIndex Q n) :=
  (iterateAux S L n).1

/-- Logical frame of the iterated stabilizer code `StabCode.iterate S L n`. -/
noncomputable def iterateFrame (S : ∀ l, StabCode (Q l))
    (L : ∀ l, (S l).LogicalFrame (K l)) (n : ℕ) :
    (iterate S L n).LogicalFrame (CSSCode.IterIndex K n) :=
  (iterateAux S L n).2

/-- **Number of logical qubits of iterated interleaved concatenation of stabilizer codes**:
`k(Q^{(n)}) = ∏_{l < n} k_l`. -/
theorem numLogical_iterate (S : ∀ l, StabCode (Q l)) (L : ∀ l, (S l).LogicalFrame (K l)) :
    ∀ n, (iterate S L n).numLogical = ∏ l ∈ range n, (S l).numLogical
  | 0 => by
    rw [Finset.prod_range_zero]
    exact numLogical_unitStabCode
  | n + 1 => by
    change ((S n).interleave (iterate S L n) (iterateFrame S L n)).numLogical = _
    rw [numLogical_interleave, numLogical_iterate S L n, prod_range_succ, mul_comm]

/-- **Distance lower bound of iterated interleaved concatenation of stabilizer codes**:
if every `S l` has distance at least `d l`, then `iterate S L n` has distance at least
`∏_{l < n} d l` (Yamasaki–Koashi, arXiv:2207.08826v3, Theorem `general_rate`, first statement). -/
theorem distGE_iterate (S : ∀ l, StabCode (Q l)) (L : ∀ l, (S l).LogicalFrame (K l))
    {d : ℕ → ℕ} (hd : ∀ l, (S l).DistGE (d l)) :
    ∀ n, (iterate S L n).DistGE (∏ l ∈ range n, d l)
  | 0 => by
    rw [Finset.prod_range_zero]
    exact distGE_unitStabCode
  | n + 1 => by
    rw [prod_range_succ, mul_comm]
    exact (hd n).interleave (distGE_iterate S L hd n)

end Iterate

end StabCode
