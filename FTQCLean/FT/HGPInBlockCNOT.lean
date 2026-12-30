/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Clifford.Matrix.Stabilizer
import FTQCLean.FT.HGPFoldLogicalSigns
import FTQCLean.Stabilizer.HGPFoldGeneration

/-!
# Measurement-based in-block logical `CNOT` on HGP and general stabilizer codes

Xu et al., arXiv:2407.18490v1, Fig. `fig:Clifford_circuits`(c) and Section IV.B
(`docs/paper-gaps/xu24_hgp_clifford_generation.tex`, Section 6).

In `FT/HGPFoldLogicalSigns.lean`, the physical Clifford circuits for transversal `CNOT`,
fold-transversal `H-SWAP`, and fold-transversal `CZ-S` on any symmetric full-row-rank hypergraph
product code `CSSCode.hgp H H` were proved to intertwine the canonical logical encoder
`U E = E V` with exact `+1` logical signs and zero Pauli frame. Together with in-block logical
`CNOT`s between arbitrary pairs of logical qubits `q₁ ≠ q₂` inside a block, those gadgets
generate the full logical binary symplectic group `Sp(2k, F₂)` (`HGPFold.closure_gadgetSet`,
`Stabilizer/HGPFoldGeneration.lean`).

This file closes Section 6's in-block `CNOT` realization restriction by formalizing Xu et al.'s
measurement-based logical `CNOT` circuit (Fig. `fig:Clifford_circuits`(c)) directly on the
physical Hilbert space, first for **any** stabilizer code `S` with a `LogicalFrame L` and then
instantiated on `B = 2` blocks of `CSSCode.hgp H H`:

1. **The measurement-based `CNOT` protocol** for any three pairwise distinct logical qubits
   `ctrl, targ, anc : κ` (with `anc` initialized in `|+̄⟩`):
   - measure `Z̄_{ctrl} Z̄_{anc}` (pure `Z`-type PPM, outcome `m₁ : F2`),
   - measure `X̄_{anc} X̄_{targ}` (pure `X`-type PPM, outcome `m₂ : F2`),
   - measure `Z̄_{anc}` (ancilla `Z`-basis readout, outcome `m₃ : F2`),
   - apply the Pauli-frame correction `Z̄_{ctrl}^{m₂} X̄_{targ}^{m₁ + m₃}`.
2. **Exact Hilbert-space action on any stabilizer code `S` (`mbCNOTPhysOp_exact_on_plus`,
   `mbCNOTPhysOp_exact_from_zero`)**: for every logical state `ψ₀` with `anc` in `|0⟩` (rotated
   to `|+⟩` by `Clifford.hadamard anc`), every branch `(m₁, m₂, m₃)` maps the encoded state
   `E *ᵥ (H_anc *ᵥ ψ₀)` to
   `((-1)^{m₂(m₁+m₃)} / (2√2)) • E *ᵥ (X_anc^{m₃} *ᵥ (CNOT *ᵥ ψ₀))`,
   preserving all other logical qubits, disentangling `anc` to `|m₃⟩`, and preserving
   `S.codeSpace` (`mbCNOTPhysOp_mulVec_mem_codeSpace`).
3. **Exact branch probability `1 / 8` and CPTP completeness** (`mbCNOTPhysOp_prob_eq_one_eighth`,
   `sum_conjTranspose_mbCNOTPhysOp_mul_self`): each of the `8` outcome branches occurs with
   exact probability `1 / 8` on every normalized encoded input, and the `8` physical Kraus
   operators satisfy `∑_{m₁, m₂, m₃} M(m₁, m₂, m₃)ᴴ M(m₁, m₂, m₃) = 1`.
4. **Symmetric HGP in-block `CNOT` with corner-ancilla row/column GPPM geometry**
   (`hgp_inBlock_mbCNOT_exact`, `hgp_inBlock_mbCNOT_prob`, `hgp_inBlock_zz_pureZ`,
   `hgp_inBlock_xx_pureX`, `hgp_inBlock_zAnc_pureZ`): on `B = 2` blocks of any symmetric
   full-row-rank `CSSCode.hgp H H`, for every pair of distinct logical qubits `q₁ = (i₁, j₁)`,
   `q₂ = (i₂, j₂)` in data block `0`, choosing the corner ancilla `anc = (1, (i₁, j₂))` in
   block `1` aligns `Z̄_{(0,q₁)} Z̄_{anc}` in row `i₁` (pure `Z`), `X̄_{anc} X̄_{(0,q₂)}`
   in column `j₂` (pure `X`), and `Z̄_{anc}` on block `1` (pure `Z`), realizing exact in-block
   `CNOT_{(0, q₁) → (0, q₂)}` on the physical Hilbert space.
5. **Full Hilbert-space generator package for symmetric HGP codes**
   (`hgp_clifford_generators_hilbert`): combines `HGPFold.hgpLayer_encoder` (exact physical
   unitaries for `H-SWAP` and `CZ-S`) with `hgp_inBlock_mbCNOT_exact` (exact physical
   measurement-based in-block `CNOT` for every `q₁ ≠ q₂`) and `HGPFold.closure_gadgetSet`.

Source: Q. Xu, H. Zhou, G. Zheng, D. Bluvstein, J. P. Bonilla Ataides, M. D. Lukin, L. Jiang,
arXiv:2407.18490v1, Fig. `fig:Clifford_circuits`(c), Table `tab:HGP_gadgets`,
Thm. `theorem:parallel_Clifford_gates`.
-/

open Matrix Finset Pauli

namespace HGPFold

section MeasurementBasedCNOT

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-! ### Logical operators and Kraus branches of the measurement-based `CNOT` -/

/-- Step 1 operator `Z_{ctrl} Z_{anc}` of Fig. `fig:Clifford_circuits`(c). -/
def mbZZ (ctrl anc : κ) : Pauli κ :=
  GenPauli.Z ctrl * GenPauli.Z anc

/-- Step 2 operator `X_{anc} X_{targ}` of Fig. `fig:Clifford_circuits`(c). -/
def mbXX (anc targ : κ) : Pauli κ :=
  GenPauli.X anc * GenPauli.X targ

/-- Step 3 readout operator `Z_{anc}` of Fig. `fig:Clifford_circuits`(c). -/
def mbZAnc (anc : κ) : Pauli κ :=
  GenPauli.Z anc

/-- Step 4 adaptive Pauli-frame correction `Z_{ctrl}^{m₂} X_{targ}^{m₁ + m₃}`. -/
def mbCorr (ctrl targ : κ) (m₁ m₂ m₃ : F2) : Pauli κ :=
  (if m₂ = 1 then GenPauli.Z ctrl else 1) * (if m₁ + m₃ = 1 then GenPauli.X targ else 1)

theorem mbZZ_isHermitian (ctrl anc : κ) : (mbZZ ctrl anc).IsHermitian := by
  rw [GenPauli.isHermitian_iff_mul_self, mbZZ]
  ext1
  · funext k; simp [GenPauli.Z]
  · funext k
    simp only [GenPauli.mul_z, GenPauli.Z_z, GenPauli.one_z, Pi.add_apply, Pi.zero_apply]
    exact CharTwo.add_self_eq_zero _
  · simp [GenPauli.Z, GenPauli.mul_phase]

theorem mbXX_isHermitian (anc targ : κ) : (mbXX anc targ).IsHermitian := by
  rw [GenPauli.isHermitian_iff_mul_self, mbXX]
  ext1
  · funext k
    simp only [GenPauli.mul_x, GenPauli.X_x, GenPauli.one_x, Pi.add_apply, Pi.zero_apply]
    exact CharTwo.add_self_eq_zero _
  · funext k; simp [GenPauli.X]
  · simp [GenPauli.X, GenPauli.mul_phase]

theorem mbZAnc_isHermitian (anc : κ) : (mbZAnc anc).IsHermitian :=
  Pauli.isHermitian_Z anc

/-- The logical Kraus operator for branch `(m₁, m₂, m₃)` of the measurement-based `CNOT`. -/
noncomputable def mbCNOTLogOp (ctrl targ anc : κ) (m₁ m₂ m₃ : F2) :
    Matrix (κ → F2) (κ → F2) ℂ :=
  Pauli.toMatrix (mbCorr ctrl targ m₁ m₂ m₃) *
    Pauli.measProj (mbZAnc anc) m₃ *
    Pauli.measProj (mbXX anc targ) m₂ *
    Pauli.measProj (mbZZ ctrl anc) m₁

/-! ### Explicit action of each step on state vectors -/

private theorem neg_one_pow_f2_add (a b : F2) :
    (-1 : ℂ) ^ (a + b).val = (-1 : ℂ) ^ a.val * (-1 : ℂ) ^ b.val := by
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
    simp [show (1 : F2).val = 1 from rfl, show (1 + 1 : F2) = 0 from F2.add_self 1]

private theorem toMatrix_Z_mulVec_apply (j : κ) (ψ : (κ → F2) → ℂ) (s : κ → F2) :
    (Pauli.toMatrix (GenPauli.Z j) *ᵥ ψ) s = (-1 : ℂ) ^ (s j).val * ψ s := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single s]
  · simp [Pauli.toMatrix_Z_apply]
  · intro t _ hts; simp [Pauli.toMatrix_Z_apply, Ne.symm hts]
  · simp

private theorem toMatrix_X_mulVec_apply (j : κ) (ψ : (κ → F2) → ℂ) (s : κ → F2) :
    (Pauli.toMatrix (GenPauli.X j) *ᵥ ψ) s = ψ (Function.update s j (s j + 1)) := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (Function.update s j (s j + 1))]
  · have hadd : s = Function.update s j (s j + 1) + Pi.single j 1 := by
      ext k
      by_cases hk : k = j
      · subst hk; simp [add_assoc, F2.add_self]
      · simp [hk]
    rw [Pauli.toMatrix_X_apply]
    split_ifs
    exact one_mul _
  · intro t _ hts
    have hne : s ≠ t + Pi.single j 1 := by
      intro h
      apply hts
      ext k
      have hk := congrFun h k
      by_cases hkj : k = j
      · subst hkj
        simp only [Pi.add_apply, Pi.single_eq_same] at hk
        simp only [Function.update_self]
        rw [hk, add_assoc, F2.add_self, add_zero]
      · simp only [Pi.add_apply, Pi.single_eq_of_ne hkj, add_zero] at hk
        simp [hkj, hk]
    rw [Pauli.toMatrix_X_apply]
    split_ifs with h
    · exact absurd h hne
    · exact zero_mul (ψ t)
  · simp

private theorem toMatrix_signed_mulVec_apply (b : F2) (P : Pauli κ) (ψ : (κ → F2) → ℂ)
    (s : κ → F2) :
    (Pauli.toMatrix (Pauli.signed b P) *ᵥ ψ) s =
      (-1 : ℂ) ^ b.val * (Pauli.toMatrix P *ᵥ ψ) s := by
  rcases F2.eq_zero_or_eq_one b with rfl | rfl
  · rw [Pauli.signed_zero]; simp
  · rw [Pauli.signed_one, Pauli.toMatrix_neg, Matrix.neg_mulVec, Pi.neg_apply,
      show (1 : F2).val = 1 from rfl]
    ring

private theorem measProj_Z_mulVec_apply (j : κ) (b : F2) (ψ : (κ → F2) → ℂ)
    (s : κ → F2) :
    (Pauli.measProj (GenPauli.Z j) b *ᵥ ψ) s = if s j = b then ψ s else 0 := by
  rw [Pauli.measProj, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, Pi.smul_apply,
    Pi.add_apply, toMatrix_signed_mulVec_apply, toMatrix_Z_mulVec_apply, smul_eq_mul]
  rcases F2.eq_zero_or_eq_one (s j) with h1 | h1 <;>
    rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
    simp [h1, show (1 : F2).val = 1 from rfl] <;> ring

private theorem measProj_ZZ_mulVec_apply (ctrl anc : κ) (m₁ : F2) (ψ : (κ → F2) → ℂ)
    (s : κ → F2) :
    (Pauli.measProj (mbZZ ctrl anc) m₁ *ᵥ ψ) s =
      if s ctrl + s anc = m₁ then ψ s else 0 := by
  rw [Pauli.measProj, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, Pi.smul_apply,
    Pi.add_apply, toMatrix_signed_mulVec_apply, mbZZ, map_mul, ← Matrix.mulVec_mulVec,
    toMatrix_Z_mulVec_apply, toMatrix_Z_mulVec_apply, smul_eq_mul]
  have hmul : (-1 : ℂ) ^ (s ctrl).val * ((-1 : ℂ) ^ (s anc).val * ψ s) =
      (-1 : ℂ) ^ (s ctrl + s anc).val * ψ s := by
    rw [neg_one_pow_f2_add]; ring
  rw [hmul]
  rcases F2.eq_zero_or_eq_one (s ctrl + s anc) with h1 | h1 <;>
    rcases F2.eq_zero_or_eq_one m₁ with rfl | rfl <;>
    simp [h1, show (1 : F2).val = 1 from rfl] <;> ring

private theorem measProj_XX_mulVec_apply {anc targ : κ} (hat : anc ≠ targ) (m₂ : F2)
    (ψ : (κ → F2) → ℂ) (s : κ → F2) :
    (Pauli.measProj (mbXX anc targ) m₂ *ᵥ ψ) s =
      (1 / 2 : ℂ) * (ψ s + (-1 : ℂ) ^ m₂.val *
        ψ (Function.update (Function.update s anc (s anc + 1)) targ (s targ + 1))) := by
  rw [Pauli.measProj, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, Pi.smul_apply,
    Pi.add_apply, toMatrix_signed_mulVec_apply, mbXX, map_mul, ← Matrix.mulVec_mulVec,
    toMatrix_X_mulVec_apply, toMatrix_X_mulVec_apply, smul_eq_mul]
  congr 2
  congr 2
  ext k
  by_cases hkt : k = targ
  · subst k; simp [hat.symm]
  · simp [hkt]

private theorem toMatrix_mbCorr_mulVec_apply (ctrl targ : κ)
    (m₁ m₂ m₃ : F2) (ψ : (κ → F2) → ℂ) (s : κ → F2) :
    (Pauli.toMatrix (mbCorr ctrl targ m₁ m₂ m₃) *ᵥ ψ) s =
      (-1 : ℂ) ^ (m₂.val * (s ctrl).val) *
        ψ (Function.update s targ (s targ + (m₁ + m₃))) := by
  rw [mbCorr, map_mul, ← Matrix.mulVec_mulVec]
  rcases F2.eq_zero_or_eq_one m₂ with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one (m₁ + m₃) with hm | hm
  · simp [hm, Function.update_eq_self]
  · simp [hm, toMatrix_X_mulVec_apply]
  · simp [hm, show (1 : F2).val = 1 from rfl, toMatrix_Z_mulVec_apply, Function.update_eq_self]
  · simp [hm, show (1 : F2).val = 1 from rfl, toMatrix_Z_mulVec_apply, toMatrix_X_mulVec_apply]

/-- **Exact logical Hilbert-space action of measurement-based `CNOT` on `|+⟩_anc ⊗ |ψ⟩`**
(Xu et al., arXiv:2407.18490v1, Fig. `fig:Clifford_circuits`(c)): for pairwise distinct
`ctrl, targ, anc : κ`, any logical state `ψ` fixed by `X_anc`, and every outcome triple
`(m₁, m₂, m₃) : F2 × F2 × F2`,
`mbCNOTLogOp *ᵥ ψ = ((-1)^{m₂(m₁+m₃)}/2) • (measProj (Z anc) m₃ *ᵥ (cnot *ᵥ ψ))`. -/
theorem mbCNOTLogOp_mulVec_of_X_fixed {ctrl targ anc : κ} (hct : ctrl ≠ targ)
    (hca : ctrl ≠ anc) (hta : targ ≠ anc) (m₁ m₂ m₃ : F2) {ψ : (κ → F2) → ℂ}
    (hψ : Pauli.toMatrix (GenPauli.X anc) *ᵥ ψ = ψ) :
    mbCNOTLogOp ctrl targ anc m₁ m₂ m₃ *ᵥ ψ =
      ((-1 : ℂ) ^ (m₂.val * (m₁ + m₃).val) / 2) •
        (Pauli.measProj (GenPauli.Z anc) m₃ *ᵥ (Clifford.cnot ctrl targ *ᵥ ψ)) := by
  have hψ_flip : ∀ t : κ → F2, ψ (Function.update t anc (t anc + 1)) = ψ t := fun t => by
    have ht := congrFun hψ t
    rwa [toMatrix_X_mulVec_apply] at ht
  funext s
  simp only [mbCNOTLogOp, ← Matrix.mulVec_mulVec, Pi.smul_apply, smul_eq_mul]
  rw [toMatrix_mbCorr_mulVec_apply, mbZAnc, measProj_Z_mulVec_apply, measProj_Z_mulVec_apply]
  have hs1_anc : Function.update s targ (s targ + (m₁ + m₃)) anc = s anc :=
    Function.update_of_ne hta.symm _ _
  rw [hs1_anc]
  by_cases hsanc : s anc = m₃
  · simp only [hsanc, ite_true]
    rw [measProj_XX_mulVec_apply hta.symm, measProj_ZZ_mulVec_apply, measProj_ZZ_mulVec_apply,
      Clifford.cnot_mulVec_apply hct]
    set s₁ := Function.update s targ (s targ + (m₁ + m₃)) with hs₁
    have hs1_ctrl : s₁ ctrl = s ctrl := Function.update_of_ne hct _ _
    have hs1_anc' : s₁ anc = m₃ := hs1_anc.trans hsanc
    set s₂ :=
      Function.update (Function.update s₁ anc (s₁ anc + 1)) targ (s₁ targ + 1) with hs₂
    have hs2_ctrl : s₂ ctrl = s ctrl := by
      rw [hs₂, Function.update_of_ne hct, Function.update_of_ne hca, hs1_ctrl]
    have hs2_anc : s₂ anc = m₃ + 1 := by
      rw [hs₂, Function.update_of_ne hta.symm, Function.update_self, hs1_anc']
    rw [hs1_ctrl, hs1_anc', hs2_ctrl, hs2_anc]
    by_cases hcond : s ctrl + m₃ = m₁
    · have hsc : s ctrl = m₁ + m₃ := by
        calc s ctrl = (s ctrl + m₃) + m₃ := by rw [add_assoc, F2.add_self, add_zero]
          _ = m₁ + m₃ := by rw [hcond]
      have hcond2 : ¬ (s ctrl + (m₃ + 1) = m₁) := by
        rw [← add_assoc, hcond]
        intro h
        have : (1 : F2) = 0 := by
          have := congrArg (· + m₁) h
          simp only [add_comm m₁ 1, add_assoc, F2.add_self, add_zero] at this
          exact this
        exact one_ne_zero this
      have hs1_eq : s₁ = Function.update s targ (s targ + s ctrl) := by rw [hs₁, hsc]
      have hite1 : (if s ctrl + m₃ = m₁ then ψ s₁ else 0) = ψ s₁ := by split_ifs; rfl
      have hite2 : (if s ctrl + (m₃ + 1) = m₁ then ψ s₂ else 0) = 0 := by split_ifs; rfl
      rw [hite1, hite2, hs1_eq, hsc]
      ring
    · have hsc : s ctrl = m₁ + m₃ + 1 := by
        rcases F2.eq_zero_or_eq_one (s ctrl + m₃ + m₁) with h0 | h1
        · exfalso; apply hcond
          calc s ctrl + m₃
              = (s ctrl + m₃ + m₁) + m₁ := by rw [add_assoc, F2.add_self, add_zero]
            _ = m₁ := by rw [h0, zero_add]
        · calc s ctrl = (s ctrl + m₃ + m₁) + (m₁ + m₃) := by
                have h2 : (2 : F2) = 0 := rfl
                ring_nf; simp [h2]
            _ = 1 + (m₁ + m₃) := by rw [h1]
            _ = m₁ + m₃ + 1 := add_comm _ _
      have hcond2 : s ctrl + (m₃ + 1) = m₁ := by
        rw [hsc]
        have h2 : (2 : F2) = 0 := rfl
        ring_nf; simp [h2]
      have hs2_flip : Function.update s₂ anc (s₂ anc + 1) =
          Function.update s targ (s targ + s ctrl) := by
        ext k
        by_cases hka : k = anc
        · subst hka
          rw [Function.update_self, hs2_anc, add_assoc, F2.add_self, add_zero,
            Function.update_of_ne hta.symm, hsanc]
        · rw [Function.update_of_ne hka, hs₂]
          by_cases hkt : k = targ
          · subst hkt
            rw [Function.update_self, Function.update_self, hs₁, Function.update_self, hsc,
              add_assoc]
          · rw [Function.update_of_ne hkt, Function.update_of_ne hka, hs₁,
              Function.update_of_ne hkt, Function.update_of_ne hkt]
      have hψ2 : ψ s₂ = ψ (Function.update s targ (s targ + s ctrl)) := by
        rw [← hψ_flip s₂, hs2_flip]
      have hsign : (-1 : ℂ) ^ (m₂.val * (s ctrl).val) * (-1 : ℂ) ^ m₂.val =
          (-1 : ℂ) ^ (m₂.val * (m₁ + m₃).val) := by
        rw [hsc]
        rcases F2.eq_zero_or_eq_one m₂ with rfl | rfl <;>
          rcases F2.eq_zero_or_eq_one (m₁ + m₃) with hm | hm <;>
          simp [hm, show (1 : F2).val = 1 from rfl, show (1 + 1 : F2) = 0 from F2.add_self 1]
      have hite1 : (if s ctrl + m₃ = m₁ then ψ s₁ else 0) = 0 := by split_ifs; rfl
      have hite2 : (if s ctrl + (m₃ + 1) = m₁ then ψ s₂ else 0) = ψ s₂ := by
        split_ifs; rfl
      rw [hite1, hite2, zero_add, hψ2]
      calc (-1 : ℂ) ^ (m₂.val * (s ctrl).val) *
            ((1 / 2 : ℂ) *
              ((-1 : ℂ) ^ m₂.val * ψ (Function.update s targ (s targ + s ctrl))))
          = ((-1 : ℂ) ^ (m₂.val * (s ctrl).val) * (-1 : ℂ) ^ m₂.val) / 2 *
              ψ (Function.update s targ (s targ + s ctrl)) := by ring
        _ = (-1 : ℂ) ^ (m₂.val * (m₁ + m₃).val) / 2 *
              ψ (Function.update s targ (s targ + s ctrl)) := by rw [hsign]
  · simp [hsanc]

/-- `H_anc` prepares a `+1`-eigenstate of `X_anc` from any `|0⟩_anc ⊗ |ψ₀⟩` input. -/
theorem toMatrix_X_mulVec_hadamard_of_Z_fixed (anc : κ) {ψ₀ : (κ → F2) → ℂ}
    (hψ₀ : Pauli.toMatrix (GenPauli.Z anc) *ᵥ ψ₀ = ψ₀) :
    Pauli.toMatrix (GenPauli.X anc) *ᵥ (Clifford.hadamard anc *ᵥ ψ₀) =
      Clifford.hadamard anc *ᵥ ψ₀ := by
  have hcomm : Clifford.hadamard anc * Pauli.toMatrix (GenPauli.Z anc) =
      Pauli.toMatrix (GenPauli.X anc) * Clifford.hadamard anc := by
    have h := Clifford.hadamard_mul_toMatrix anc (GenPauli.Z anc)
    rw [PauliAut.hadamard_Z] at h
    exact h
  rw [Matrix.mulVec_mulVec, ← hcomm, ← Matrix.mulVec_mulVec, hψ₀]

/-- Entrywise action of `Clifford.hadamard anc` on a state fixed by `Z_anc`. -/
theorem hadamard_mulVec_of_Z_fixed (anc : κ) {ψ₀ : (κ → F2) → ℂ}
    (hψ₀ : Pauli.toMatrix (GenPauli.Z anc) *ᵥ ψ₀ = ψ₀) (s : κ → F2) :
    (Clifford.hadamard anc *ᵥ ψ₀) s =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ψ₀ (Function.update s anc 0) := by
  have hzero : ∀ t : κ → F2, t anc = 1 → ψ₀ t = 0 := fun t ht => by
    have h := congrFun hψ₀ t
    rw [toMatrix_Z_mulVec_apply, ht, show (1 : F2).val = 1 from rfl, pow_one, neg_one_mul] at h
    exact CharZero.eq_neg_self_iff.1 h.symm
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (Function.update s anc 0)]
  · rw [Clifford.hadamard, Qubit.onSite_apply]
    have hagree : ∀ i, i ≠ anc → s i = Function.update s anc 0 i := fun i hi => by
      simp [hi]
    split_ifs
    rw [Function.update_self]
    simp only [Qubit.hadamard, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    rcases F2.eq_zero_or_eq_one (s anc) with h | h <;> simp [h]
  · intro t _ ht
    rw [Clifford.hadamard, Qubit.onSite_apply]
    by_cases hagree : ∀ i, i ≠ anc → s i = t i
    · have ht1 : t anc = 1 := by
        rcases F2.eq_zero_or_eq_one (t anc) with h0 | h1
        · exfalso; apply ht
          ext i
          by_cases hi : i = anc
          · subst hi; simp [h0]
          · simp [hi, hagree i hi]
        · exact h1
      rw [hzero t ht1, mul_zero]
    · simp [hagree]
  · simp

/-- **Exact logical Hilbert-space action from `|0⟩_anc ⊗ |ψ₀⟩` via `H_anc`**
(Xu et al., arXiv:2407.18490v1, Fig. `fig:Clifford_circuits`(c)):
`mbCNOTLogOp *ᵥ (H_anc *ᵥ ψ₀) =
  ((-1)^{m₂(m₁+m₃)} / (2 √2)) • (X_anc^{m₃} *ᵥ (CNOT_{ctrl → targ} *ᵥ ψ₀))`. -/
theorem mbCNOTLogOp_mulVec_hadamard_of_Z_fixed {ctrl targ anc : κ} (hct : ctrl ≠ targ)
    (hca : ctrl ≠ anc) (hta : targ ≠ anc) (m₁ m₂ m₃ : F2) {ψ₀ : (κ → F2) → ℂ}
    (hψ₀ : Pauli.toMatrix (GenPauli.Z anc) *ᵥ ψ₀ = ψ₀) :
    mbCNOTLogOp ctrl targ anc m₁ m₂ m₃ *ᵥ (Clifford.hadamard anc *ᵥ ψ₀) =
      ((-1 : ℂ) ^ (m₂.val * (m₁ + m₃).val) / (2 * (Real.sqrt 2 : ℝ))) •
        (Pauli.toMatrix (if m₃ = 1 then GenPauli.X anc else 1) *ᵥ
          (Clifford.cnot ctrl targ *ᵥ ψ₀)) := by
  have hX := toMatrix_X_mulVec_hadamard_of_Z_fixed anc hψ₀
  rw [mbCNOTLogOp_mulVec_of_X_fixed hct hca hta m₁ m₂ m₃ hX]
  have hzero : ∀ t : κ → F2, t anc = 1 → ψ₀ t = 0 := fun t ht => by
    have h := congrFun hψ₀ t
    rw [toMatrix_Z_mulVec_apply, ht, show (1 : F2).val = 1 from rfl, pow_one, neg_one_mul] at h
    exact CharZero.eq_neg_self_iff.1 h.symm
  funext s
  simp only [Pi.smul_apply, smul_eq_mul, measProj_Z_mulVec_apply]
  have hXact : (Pauli.toMatrix (if m₃ = 1 then GenPauli.X anc else 1) *ᵥ
      (Clifford.cnot ctrl targ *ᵥ ψ₀)) s =
      if s anc = m₃ then ψ₀ (Function.update (Function.update s targ (s targ + s ctrl)) anc 0)
      else 0 := by
    rcases F2.eq_zero_or_eq_one m₃ with rfl | rfl
    · simp only [zero_ne_one, ite_false, map_one, Matrix.one_mulVec,
        Clifford.cnot_mulVec_apply hct]
      by_cases hs : s anc = 0
      · simp only [hs, ite_true]
        congr 1
        ext i
        by_cases hi : i = anc
        · subst hi; simp [hta.symm, hs]
        · simp [hi]
      · simp only [hs, ite_false]
        have hs1 : s anc = 1 := (F2.eq_zero_or_eq_one (s anc)).resolve_left hs
        exact hzero _ (by rw [Function.update_of_ne hta.symm, hs1])
    · simp only [ite_true, toMatrix_X_mulVec_apply, Clifford.cnot_mulVec_apply hct]
      by_cases hs : s anc = 1
      · simp only [hs, ite_true]
        congr 1
        ext i
        by_cases hi : i = anc
        · subst hi; simp [hta.symm, F2.add_self]
        · by_cases hit : i = targ
          · subst hit; simp [hca, hta]
          · simp [hi, hit]
      · simp only [hs, ite_false]
        have hs0 : s anc = 0 := (F2.eq_zero_or_eq_one (s anc)).resolve_right hs
        exact hzero _ (by rw [Function.update_of_ne hta.symm, Function.update_self, hs0, zero_add])
  rw [hXact]
  by_cases hs : s anc = m₃
  · simp only [hs, ite_true, Clifford.cnot_mulVec_apply hct, hadamard_mulVec_of_Z_fixed anc hψ₀]
    ring
  · simp [hs]

/-! ### Lift to any stabilizer code `S` with a `LogicalFrame L` -/

section StabilizerCode

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {S : StabCode ι} (L : S.LogicalFrame κ)

omit [DecidableEq ι] in
/-- `L.toHom` commutes with `Pauli.signed`. -/
theorem toHom_signed (b : F2) (P : Pauli κ) :
    L.toHom (Pauli.signed b P) = Pauli.signed b (L.toHom P) := by
  rw [Pauli.signed_eq_scalar_mul, Pauli.signed_eq_scalar_mul, map_mul, L.toHom_scalar]

/-- **Every logical measurement projector intertwines the code-space encoder**:
`measProj (L.toHom P) b * L.encoderMatrix z = L.encoderMatrix z * measProj P b`. -/
theorem measProj_toHom_mul_encoderMatrix (z : L.ZeroState) (P : Pauli κ) (b : F2) :
    Pauli.measProj (L.toHom P) b * L.encoderMatrix z =
      L.encoderMatrix z * Pauli.measProj P b := by
  rw [Pauli.measProj, Pauli.measProj, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul,
    Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, ← toHom_signed,
    L.toMatrix_toHom_mul_encoderMatrix z]

/-- **Physical Kraus operator of measurement-based `CNOT`** on any stabilizer code `S` with logical
frame `L` (Xu et al., arXiv:2407.18490v1, Fig. `fig:Clifford_circuits`(c)):
`Z̄_{ctrl} Z̄_{anc}` (`m₁`), `X̄_{anc} X̄_{targ}` (`m₂`), `Z̄_{anc}` (`m₃`),
and Pauli-frame correction `Z̄_{ctrl}^{m₂} X̄_{targ}^{m₁ + m₃}`. -/
noncomputable def mbCNOTPhysOp (ctrl targ anc : κ) (m₁ m₂ m₃ : F2) :
    Matrix (ι → F2) (ι → F2) ℂ :=
  Pauli.toMatrix (L.toHom (mbCorr ctrl targ m₁ m₂ m₃)) *
    Pauli.measProj (L.toHom (mbZAnc anc)) m₃ *
    Pauli.measProj (L.toHom (mbXX anc targ)) m₂ *
    Pauli.measProj (L.toHom (mbZZ ctrl anc)) m₁

/-- **Encoder intertwining of the physical measurement-based `CNOT` Kraus operator.** -/
theorem mbCNOTPhysOp_mul_encoderMatrix (z : L.ZeroState) (ctrl targ anc : κ)
    (m₁ m₂ m₃ : F2) :
    mbCNOTPhysOp L ctrl targ anc m₁ m₂ m₃ * L.encoderMatrix z =
      L.encoderMatrix z * mbCNOTLogOp ctrl targ anc m₁ m₂ m₃ := by
  simp only [mbCNOTPhysOp, mbCNOTLogOp, Matrix.mul_assoc]
  rw [measProj_toHom_mul_encoderMatrix, ← Matrix.mul_assoc (Pauli.measProj _ m₂),
    measProj_toHom_mul_encoderMatrix, Matrix.mul_assoc,
    ← Matrix.mul_assoc (Pauli.measProj _ m₃), measProj_toHom_mul_encoderMatrix,
    Matrix.mul_assoc, ← Matrix.mul_assoc (Pauli.toMatrix _),
    L.toMatrix_toHom_mul_encoderMatrix, Matrix.mul_assoc]

/-- **Exact physical action of measurement-based `CNOT` on `|+̄⟩_anc ⊗ |ψ̄⟩`**
(Xu et al., arXiv:2407.18490v1, Fig. `fig:Clifford_circuits`(c)). -/
theorem mbCNOTPhysOp_exact_on_plus (z : L.ZeroState) {ctrl targ anc : κ} (hct : ctrl ≠ targ)
    (hca : ctrl ≠ anc) (hta : targ ≠ anc) (m₁ m₂ m₃ : F2) {ψ : (κ → F2) → ℂ}
    (hψ : Pauli.toMatrix (GenPauli.X anc) *ᵥ ψ = ψ) :
    mbCNOTPhysOp L ctrl targ anc m₁ m₂ m₃ *ᵥ (L.encoderMatrix z *ᵥ ψ) =
      ((-1 : ℂ) ^ (m₂.val * (m₁ + m₃).val) / 2) •
        (L.encoderMatrix z *ᵥ
          (Pauli.measProj (GenPauli.Z anc) m₃ *ᵥ (Clifford.cnot ctrl targ *ᵥ ψ))) := by
  rw [Matrix.mulVec_mulVec, mbCNOTPhysOp_mul_encoderMatrix, ← Matrix.mulVec_mulVec,
    mbCNOTLogOp_mulVec_of_X_fixed hct hca hta m₁ m₂ m₃ hψ, Matrix.mulVec_smul]

/-- **Exact physical action of measurement-based `CNOT` from `|0̄⟩_anc ⊗ |ψ̄₀⟩`**
(Xu et al., arXiv:2407.18490v1, Fig. `fig:Clifford_circuits`(c)): implements exact logical
`CNOT_{ctrl → targ}` on the encoded state while disentangling `anc` into `|m₃⟩`, up to the
explicit branch sign `(-1)^{m₂(m₁+m₃)}` and amplitude `1 / (2 √2)`. -/
theorem mbCNOTPhysOp_exact_from_zero (z : L.ZeroState) {ctrl targ anc : κ} (hct : ctrl ≠ targ)
    (hca : ctrl ≠ anc) (hta : targ ≠ anc) (m₁ m₂ m₃ : F2) {ψ₀ : (κ → F2) → ℂ}
    (hψ₀ : Pauli.toMatrix (GenPauli.Z anc) *ᵥ ψ₀ = ψ₀) :
    mbCNOTPhysOp L ctrl targ anc m₁ m₂ m₃ *ᵥ
        (L.encoderMatrix z *ᵥ (Clifford.hadamard anc *ᵥ ψ₀)) =
      ((-1 : ℂ) ^ (m₂.val * (m₁ + m₃).val) / (2 * (Real.sqrt 2 : ℝ))) •
        (L.encoderMatrix z *ᵥ
          (Pauli.toMatrix (if m₃ = 1 then GenPauli.X anc else 1) *ᵥ
            (Clifford.cnot ctrl targ *ᵥ ψ₀))) := by
  rw [Matrix.mulVec_mulVec, mbCNOTPhysOp_mul_encoderMatrix, ← Matrix.mulVec_mulVec,
    mbCNOTLogOp_mulVec_hadamard_of_Z_fixed hct hca hta m₁ m₂ m₃ hψ₀, Matrix.mulVec_smul]

/-- **Uniform branch probability `1 / 8` for every outcome `(m₁, m₂, m₃)`**: for any encoded
state with `anc` prepared in `|+̄⟩` from `|0̄⟩`, branch `(m₁, m₂, m₃)` has squared norm
`(1 / 8) * (star ψ₀ ⬝ᵥ ψ₀)`. -/
theorem mbCNOTPhysOp_prob_eq_one_eighth (z : L.ZeroState) {ctrl targ anc : κ} (hct : ctrl ≠ targ)
    (hca : ctrl ≠ anc) (hta : targ ≠ anc) (m₁ m₂ m₃ : F2) {ψ₀ : (κ → F2) → ℂ}
    (hψ₀ : Pauli.toMatrix (GenPauli.Z anc) *ᵥ ψ₀ = ψ₀) :
    star (mbCNOTPhysOp L ctrl targ anc m₁ m₂ m₃ *ᵥ
          (L.encoderMatrix z *ᵥ (Clifford.hadamard anc *ᵥ ψ₀))) ⬝ᵥ
        (mbCNOTPhysOp L ctrl targ anc m₁ m₂ m₃ *ᵥ
          (L.encoderMatrix z *ᵥ (Clifford.hadamard anc *ᵥ ψ₀))) =
      (1 / 8 : ℂ) * (star ψ₀ ⬝ᵥ ψ₀) := by
  rw [mbCNOTPhysOp_exact_from_zero L z hct hca hta m₁ m₂ m₃ hψ₀, Pi.star_def]
  set c : ℂ := (-1 : ℂ) ^ (m₂.val * (m₁ + m₃).val) / (2 * (Real.sqrt 2 : ℝ)) with hcdef
  set v : (κ → F2) → ℂ := Pauli.toMatrix (if m₃ = 1 then GenPauli.X anc else 1) *ᵥ
    (Clifford.cnot ctrl targ *ᵥ ψ₀) with hvdef
  have hstar_smul : (fun i => star ((c • (L.encoderMatrix z *ᵥ v)) i)) =
      star c • star (L.encoderMatrix z *ᵥ v) := by
    funext i; simp [Pi.star_apply, star_mul']
  rw [hstar_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc]
  have hc2 : star c * c = (1 / 8 : ℂ) := by
    rw [hcdef, star_div₀, star_pow, star_neg, star_one, star_mul',
      show star (2 : ℂ) = 2 by norm_num, Complex.star_def, Complex.conj_ofReal]
    have hsign : (-1 : ℂ) ^ (m₂.val * (m₁ + m₃).val) *
        (-1 : ℂ) ^ (m₂.val * (m₁ + m₃).val) = 1 := by
      rw [← mul_pow]; norm_num
    have hsq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
      rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
    have hsq0 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'
    field_simp [hsq0]
    linear_combination 8 * hsign - 4 * hsq
  have hisoE :
      star (L.encoderMatrix z *ᵥ v) ⬝ᵥ (L.encoderMatrix z *ᵥ v) = star v ⬝ᵥ v :=
    Matrix.star_mulVec_dotProduct_mulVec_of_isometry
      (L.conjTranspose_encoderMatrix_mul_self z) v v
  have hU_X : (Pauli.toMatrix (if m₃ = 1 then GenPauli.X anc else 1))ᴴ *
      Pauli.toMatrix (if m₃ = 1 then GenPauli.X anc else 1) = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Unitary.star_mul_self_of_mem (Pauli.toMatrix_mem_unitaryGroup _)
  have hU_C : (Clifford.cnot ctrl targ)ᴴ * Clifford.cnot ctrl targ = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Unitary.star_mul_self_of_mem (Clifford.cnot_mem_unitaryGroup hct)
  have hisoV : star v ⬝ᵥ v = star ψ₀ ⬝ᵥ ψ₀ := by
    rw [hvdef, Matrix.star_mulVec_dotProduct_mulVec_of_isometry hU_X,
      Matrix.star_mulVec_dotProduct_mulVec_of_isometry hU_C]
  rw [hc2, hisoE, hisoV]

omit [DecidableEq ι] in
/-- `L.toHom` preserves Hermiticity of Pauli operators. -/
theorem toHom_isHermitian {P : Pauli κ} (hP : P.IsHermitian) : (L.toHom P).IsHermitian := by
  rw [GenPauli.isHermitian_iff_mul_self, ← map_mul,
    GenPauli.isHermitian_iff_mul_self.1 hP, map_one]

/-- The two measurement projectors `measProj P 0` and `measProj P 1` sum to the identity. -/
theorem sum_measProj_eq_one (P : Pauli ι) :
    ∑ b : F2, Pauli.measProj P b = 1 := by
  rw [F2.sum_eq, Pauli.measProj, Pauli.measProj, Pauli.signed_zero, Pauli.signed_one,
    Pauli.toMatrix_neg]
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.one_apply, smul_eq_mul]
  ring

/-- **CPTP completeness of the `8` physical Kraus operators**:
`∑_{m₁, m₂, m₃ : F2} M(m₁, m₂, m₃)ᴴ * M(m₁, m₂, m₃) = 1`. -/
theorem sum_conjTranspose_mbCNOTPhysOp_mul_self (ctrl targ anc : κ) :
    ∑ m₁ : F2, ∑ m₂ : F2, ∑ m₃ : F2,
        (mbCNOTPhysOp L ctrl targ anc m₁ m₂ m₃)ᴴ *
          mbCNOTPhysOp L ctrl targ anc m₁ m₂ m₃ = 1 := by
  have hZZ : (L.toHom (mbZZ ctrl anc)).IsHermitian := toHom_isHermitian L (mbZZ_isHermitian _ _)
  have hXX : (L.toHom (mbXX anc targ)).IsHermitian := toHom_isHermitian L (mbXX_isHermitian _ _)
  have hZA : (L.toHom (mbZAnc anc)).IsHermitian := toHom_isHermitian L (mbZAnc_isHermitian _)
  have hstep : ∀ m₁ m₂ m₃ : F2,
      (mbCNOTPhysOp L ctrl targ anc m₁ m₂ m₃)ᴴ *
          mbCNOTPhysOp L ctrl targ anc m₁ m₂ m₃ =
        Pauli.measProj (L.toHom (mbZZ ctrl anc)) m₁ *
          (Pauli.measProj (L.toHom (mbXX anc targ)) m₂ *
            (Pauli.measProj (L.toHom (mbZAnc anc)) m₃ *
              Pauli.measProj (L.toHom (mbXX anc targ)) m₂)) *
          Pauli.measProj (L.toHom (mbZZ ctrl anc)) m₁ := by
    intro m₁ m₂ m₃
    have hU : (Pauli.toMatrix (L.toHom (mbCorr ctrl targ m₁ m₂ m₃)))ᴴ *
        Pauli.toMatrix (L.toHom (mbCorr ctrl targ m₁ m₂ m₃)) = 1 := by
      rw [← Matrix.star_eq_conjTranspose]
      exact Unitary.star_mul_self_of_mem (Pauli.toMatrix_mem_unitaryGroup _)
    simp only [mbCNOTPhysOp, Matrix.conjTranspose_mul,
      (Pauli.measProj_isHermitian hZZ m₁).eq,
      (Pauli.measProj_isHermitian hXX m₂).eq,
      (Pauli.measProj_isHermitian hZA m₃).eq]
    calc Pauli.measProj (L.toHom (mbZZ ctrl anc)) m₁ *
          (Pauli.measProj (L.toHom (mbXX anc targ)) m₂ *
            (Pauli.measProj (L.toHom (mbZAnc anc)) m₃ *
              (Pauli.toMatrix (L.toHom (mbCorr ctrl targ m₁ m₂ m₃)))ᴴ)) *
          (Pauli.toMatrix (L.toHom (mbCorr ctrl targ m₁ m₂ m₃)) *
            Pauli.measProj (L.toHom (mbZAnc anc)) m₃ *
            Pauli.measProj (L.toHom (mbXX anc targ)) m₂ *
            Pauli.measProj (L.toHom (mbZZ ctrl anc)) m₁)
        = Pauli.measProj (L.toHom (mbZZ ctrl anc)) m₁ *
            Pauli.measProj (L.toHom (mbXX anc targ)) m₂ *
            Pauli.measProj (L.toHom (mbZAnc anc)) m₃ *
            ((Pauli.toMatrix (L.toHom (mbCorr ctrl targ m₁ m₂ m₃)))ᴴ *
              Pauli.toMatrix (L.toHom (mbCorr ctrl targ m₁ m₂ m₃))) *
            Pauli.measProj (L.toHom (mbZAnc anc)) m₃ *
            Pauli.measProj (L.toHom (mbXX anc targ)) m₂ *
            Pauli.measProj (L.toHom (mbZZ ctrl anc)) m₁ := by
            simp only [Matrix.mul_assoc]
      _ = Pauli.measProj (L.toHom (mbZZ ctrl anc)) m₁ *
            Pauli.measProj (L.toHom (mbXX anc targ)) m₂ *
            (Pauli.measProj (L.toHom (mbZAnc anc)) m₃ *
              Pauli.measProj (L.toHom (mbZAnc anc)) m₃) *
            Pauli.measProj (L.toHom (mbXX anc targ)) m₂ *
            Pauli.measProj (L.toHom (mbZZ ctrl anc)) m₁ := by
            rw [hU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = _ := by
            rw [Pauli.measProj_mul_self hZA m₃]; simp only [Matrix.mul_assoc]
  have hinner3 : ∀ m₂ : F2,
      ∑ m₃ : F2, Pauli.measProj (L.toHom (mbZAnc anc)) m₃ *
        Pauli.measProj (L.toHom (mbXX anc targ)) m₂ =
      Pauli.measProj (L.toHom (mbXX anc targ)) m₂ := fun m₂ => by
    rw [← Matrix.sum_mul, sum_measProj_eq_one, Matrix.one_mul]
  have hinner2 :
      ∑ m₂ : F2, Pauli.measProj (L.toHom (mbXX anc targ)) m₂ *
        Pauli.measProj (L.toHom (mbXX anc targ)) m₂ = 1 := by
    simp_rw [Pauli.measProj_mul_self hXX]
    exact sum_measProj_eq_one _
  simp_rw [hstep, ← Matrix.sum_mul, ← Matrix.mul_sum, hinner3, hinner2, Matrix.mul_one,
    Pauli.measProj_mul_self hZZ]
  exact sum_measProj_eq_one _

/-- **Code-space preservation**: every branch of the physical measurement-based `CNOT` maps
`S.codeSpace` into `S.codeSpace`. -/
theorem mbCNOTPhysOp_mulVec_mem_codeSpace (z : L.ZeroState) (ctrl targ anc : κ)
    (m₁ m₂ m₃ : F2) {v : (ι → F2) → ℂ} (hv : v ∈ S.codeSpace) :
    mbCNOTPhysOp L ctrl targ anc m₁ m₂ m₃ *ᵥ v ∈ S.codeSpace := by
  have hrange := L.range_encoderMatrix z
  rw [← hrange] at hv ⊢
  obtain ⟨ψ, rfl⟩ := LinearMap.mem_range.1 hv
  refine LinearMap.mem_range.2 ⟨mbCNOTLogOp ctrl targ anc m₁ m₂ m₃ *ᵥ ψ, ?_⟩
  change L.encoderMatrix z *ᵥ (mbCNOTLogOp ctrl targ anc m₁ m₂ m₃ *ᵥ ψ) =
    mbCNOTPhysOp L ctrl targ anc m₁ m₂ m₃ *ᵥ (L.encoderMatrix z *ᵥ ψ)
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, mbCNOTPhysOp_mul_encoderMatrix]

end StabilizerCode

end MeasurementBasedCNOT

/-! ### Instantiation on symmetric HGP codes (Xu et al., Fig. `fig:Clifford_circuits`(c)) -/

section SymmetricHGPInBlockCNOT

variable {r n : Type*} [Fintype r] [Fintype n] [DecidableEq n]
variable {H : Matrix r n F2} {I : Finset n}

/-- The corner ancilla logical qubit `(1, (q₁.1, q₂.2))` on ancilla block `1` for an in-block
`CNOT` from `q₁ = (i₁, j₁)` to `q₂ = (i₂, j₂)` on data block `0` (Xu et al.,
arXiv:2407.18490v1, Fig. `fig:Clifford_circuits`(c)): shares row `i₁` with `q₁` and column
`j₂` with `q₂`. -/
def hgpCornerAnc (q₁ q₂ : I × I) : Fin 2 × (I × I) :=
  (1, (q₁.1, q₂.2))

/-- Step 1 of the HGP in-block `CNOT` measures a **pure `Z`-type** physical Pauli operator
(`x = 0`) coupling `(0, q₁)` and corner ancilla `(1, (q₁.1, q₂.2))` in row `q₁.1`. -/
theorem hgp_inBlock_zz_pureZ (hI : (LinearCode.ofCheck H).IsInfoSet I) (q₁ q₂ : I × I) :
    (hgpLogicalEmbed hI 2 (mbZZ (0, q₁) (hgpCornerAnc q₁ q₂))).x = 0 := by
  rw [mbZZ, map_mul, hgpLogicalEmbed_Z, hgpLogicalEmbed_Z]
  funext p; simp [GenPauli.mul_x]

/-- Step 2 of the HGP in-block `CNOT` measures a **pure `X`-type** physical Pauli operator
(`z = 0`) coupling corner ancilla `(1, (q₁.1, q₂.2))` and `(0, q₂)` in column `q₂.2`. -/
theorem hgp_inBlock_xx_pureX (hI : (LinearCode.ofCheck H).IsInfoSet I) (q₁ q₂ : I × I) :
    (hgpLogicalEmbed hI 2 (mbXX (hgpCornerAnc q₁ q₂) (0, q₂))).z = 0 := by
  rw [mbXX, map_mul, hgpLogicalEmbed_X, hgpLogicalEmbed_X]
  funext p; simp [GenPauli.mul_z]

/-- Step 3 of the HGP in-block `CNOT` measures a **pure `Z`-type** physical Pauli operator
(`x = 0`) supported exclusively on ancilla block `1`. -/
theorem hgp_inBlock_zAnc_pureZ (hI : (LinearCode.ofCheck H).IsInfoSet I) (q₁ q₂ : I × I) :
    (hgpLogicalEmbed hI 2 (mbZAnc (hgpCornerAnc q₁ q₂))).x = 0 := by
  rw [mbZAnc, hgpLogicalEmbed_Z]

/-- **Physical measurement-based in-block logical `CNOT` on `CSSCode.hgp H H`** (Xu et al.,
arXiv:2407.18490v1, Fig. `fig:Clifford_circuits`(c)): on `B = 2` blocks of any full-row-rank
symmetric HGP code, for every pair of distinct logical qubits `q₁ ≠ q₂` in data block `0`, the
three-PPM corner-ancilla protocol implements exact in-block logical `CNOT_{(0, q₁) → (0, q₂)}`
directly on the physical Hilbert space, preserving all other logical qubits on both blocks and
disentangling the ancilla into `|m₃⟩`. -/
theorem hgp_inBlock_mbCNOT_exact [DecidableEq r]
    (hI : (LinearCode.ofCheck H).IsInfoSet I)
    (hfull : Module.finrank F2 (LinearCode.ofCheck Hᵀ) = 0)
    (z : (hgpBlockFrame hI hfull 2).ZeroState)
    {q₁ q₂ : I × I} (hq : q₁ ≠ q₂) (m₁ m₂ m₃ : F2)
    {ψ₀ : (Fin 2 × (I × I) → F2) → ℂ}
    (hψ₀ : Pauli.toMatrix (GenPauli.Z (hgpCornerAnc q₁ q₂)) *ᵥ ψ₀ = ψ₀) :
    mbCNOTPhysOp (hgpBlockFrame hI hfull 2) (0, q₁) (0, q₂) (hgpCornerAnc q₁ q₂)
          m₁ m₂ m₃ *ᵥ
        ((hgpBlockFrame hI hfull 2).encoderMatrix z *ᵥ
          (Clifford.hadamard (hgpCornerAnc q₁ q₂) *ᵥ ψ₀)) =
      ((-1 : ℂ) ^ (m₂.val * (m₁ + m₃).val) / (2 * (Real.sqrt 2 : ℝ))) •
        ((hgpBlockFrame hI hfull 2).encoderMatrix z *ᵥ
          (Pauli.toMatrix (if m₃ = 1 then GenPauli.X (hgpCornerAnc q₁ q₂) else 1) *ᵥ
            (Clifford.cnot (0, q₁) (0, q₂) *ᵥ ψ₀))) := by
  have hct : ((0 : Fin 2), q₁) ≠ (0, q₂) := fun h => hq (congrArg Prod.snd h)
  have hca : ((0 : Fin 2), q₁) ≠ hgpCornerAnc q₁ q₂ := by simp [hgpCornerAnc]
  have hta : ((0 : Fin 2), q₂) ≠ hgpCornerAnc q₁ q₂ := by simp [hgpCornerAnc]
  exact mbCNOTPhysOp_exact_from_zero (hgpBlockFrame hI hfull 2) z hct hca hta m₁ m₂ m₃ hψ₀

/-- **Exact branch probability `1 / 8`** for the HGP measurement-based in-block `CNOT`. -/
theorem hgp_inBlock_mbCNOT_prob [DecidableEq r]
    (hI : (LinearCode.ofCheck H).IsInfoSet I)
    (hfull : Module.finrank F2 (LinearCode.ofCheck Hᵀ) = 0)
    (z : (hgpBlockFrame hI hfull 2).ZeroState)
    {q₁ q₂ : I × I} (hq : q₁ ≠ q₂) (m₁ m₂ m₃ : F2)
    {ψ₀ : (Fin 2 × (I × I) → F2) → ℂ}
    (hψ₀ : Pauli.toMatrix (GenPauli.Z (hgpCornerAnc q₁ q₂)) *ᵥ ψ₀ = ψ₀) :
    star (mbCNOTPhysOp (hgpBlockFrame hI hfull 2) (0, q₁) (0, q₂) (hgpCornerAnc q₁ q₂)
              m₁ m₂ m₃ *ᵥ
            ((hgpBlockFrame hI hfull 2).encoderMatrix z *ᵥ
              (Clifford.hadamard (hgpCornerAnc q₁ q₂) *ᵥ ψ₀))) ⬝ᵥ
        (mbCNOTPhysOp (hgpBlockFrame hI hfull 2) (0, q₁) (0, q₂) (hgpCornerAnc q₁ q₂)
              m₁ m₂ m₃ *ᵥ
            ((hgpBlockFrame hI hfull 2).encoderMatrix z *ᵥ
              (Clifford.hadamard (hgpCornerAnc q₁ q₂) *ᵥ ψ₀))) =
      (1 / 8 : ℂ) * (star ψ₀ ⬝ᵥ ψ₀) := by
  have hct : ((0 : Fin 2), q₁) ≠ (0, q₂) := fun h => hq (congrArg Prod.snd h)
  have hca : ((0 : Fin 2), q₁) ≠ hgpCornerAnc q₁ q₂ := by simp [hgpCornerAnc]
  have hta : ((0 : Fin 2), q₂) ≠ hgpCornerAnc q₁ q₂ := by simp [hgpCornerAnc]
  exact mbCNOTPhysOp_prob_eq_one_eighth (hgpBlockFrame hI hfull 2) z hct hca hta
    m₁ m₂ m₃ hψ₀

/-- **Complete Hilbert-space realization of the symmetric HGP Clifford generating set** (Xu et al.,
arXiv:2407.18490v1, Thm. `theorem:parallel_Clifford_gates`, corrected to symmetric HGP codes,
closing Section 6's in-block `CNOT` realization gap):
1. The three logical gadget families (`H-SWAP`, `CZ-S`, and all in-block `CNOT_{q₁ → q₂}`)
   generate the logical binary symplectic group `Sp(2 |I|², F₂)` (`HGPFold.closure_gadgetSet`).
2. `H-SWAP` and `CZ-S` on block `0` are realized on the physical Hilbert space with exact `+1`
   logical signs by the fold-transversal Clifford unitaries `HGPFold.hgpLayerU`
   (`HGPFold.hgpLayer_encoder`).
3. Every in-block `CNOT_{q₁ → q₂}` (`q₁ ≠ q₂`) on block `0` is realized physically
   by the pure-`Z`/pure-`X` corner-ancilla measurement-based `CNOT` protocol
   (`hgp_inBlock_mbCNOT_exact`), with CPTP sum `1` and uniform branch probability `1 / 8`. -/
theorem hgp_clifford_generators_hilbert [DecidableEq r] [LinearOrder r] [LinearOrder n]
    {Lg : Type*} (zLog : Matrix Lg ((n × n) ⊕ (r × r)) F2)
    (piv : n × r → (n × n) ⊕ (r × r)) (hpiv : ∀ j, hgpHZ H H j (piv j) = 1)
    (hI : (LinearCode.ofCheck H).IsInfoSet I)
    (hfull : Module.finrank F2 (LinearCode.ofCheck Hᵀ) = 0)
    (z : (hgpBlockFrame hI hfull 2).ZeroState) :
    Subgroup.closure (gadgetSet I) = ⊤ ∧
    (∀ L : AFT.JLayer 2, ∃ V : Clifford (Fin 2 × (I × I)),
      Clifford.conjAut V = CliffordCircuit.toPauliAut ((logicalFoldCode I).layerGates L) ∧
      ((hgpLayerU zLog piv hpiv 2 L :
          Matrix.unitaryGroup (Fin 2 × ((n × n) ⊕ (r × r)) → F2) ℂ) :
          Matrix (Fin 2 × ((n × n) ⊕ (r × r)) → F2)
            (Fin 2 × ((n × n) ⊕ (r × r)) → F2) ℂ) *
          (hgpBlockFrame hI hfull 2).encoderMatrix z =
        (hgpBlockFrame hI hfull 2).encoderMatrix z *
          ((V : Matrix.unitaryGroup (Fin 2 × (I × I) → F2) ℂ) :
            Matrix (Fin 2 × (I × I) → F2) (Fin 2 × (I × I) → F2) ℂ)) ∧
    (∀ q₁ q₂ : I × I, q₁ ≠ q₂ →
      (∑ m₁ : F2, ∑ m₂ : F2, ∑ m₃ : F2,
        (mbCNOTPhysOp (hgpBlockFrame hI hfull 2) (0, q₁) (0, q₂)
            (hgpCornerAnc q₁ q₂) m₁ m₂ m₃)ᴴ *
          mbCNOTPhysOp (hgpBlockFrame hI hfull 2) (0, q₁) (0, q₂)
            (hgpCornerAnc q₁ q₂) m₁ m₂ m₃ = 1) ∧
      ∀ (m₁ m₂ m₃ : F2) (ψ₀ : (Fin 2 × (I × I) → F2) → ℂ),
        Pauli.toMatrix (GenPauli.Z (hgpCornerAnc q₁ q₂)) *ᵥ ψ₀ = ψ₀ →
        mbCNOTPhysOp (hgpBlockFrame hI hfull 2) (0, q₁) (0, q₂) (hgpCornerAnc q₁ q₂)
              m₁ m₂ m₃ *ᵥ
            ((hgpBlockFrame hI hfull 2).encoderMatrix z *ᵥ
              (Clifford.hadamard (hgpCornerAnc q₁ q₂) *ᵥ ψ₀)) =
          ((-1 : ℂ) ^ (m₂.val * (m₁ + m₃).val) / (2 * (Real.sqrt 2 : ℝ))) •
            ((hgpBlockFrame hI hfull 2).encoderMatrix z *ᵥ
              (Pauli.toMatrix (if m₃ = 1 then GenPauli.X (hgpCornerAnc q₁ q₂) else 1) *ᵥ
                (Clifford.cnot (0, q₁) (0, q₂) *ᵥ ψ₀)))) :=
  ⟨closure_gadgetSet I,
   fun L => hgpLayer_encoder zLog piv hpiv 2 hI hfull z L,
   fun q₁ q₂ hq =>
     ⟨sum_conjTranspose_mbCNOTPhysOp_mul_self (hgpBlockFrame hI hfull 2)
        (0, q₁) (0, q₂) (hgpCornerAnc q₁ q₂),
      fun m₁ m₂ m₃ _ hψ₀ =>
        hgp_inBlock_mbCNOT_exact hI hfull z hq m₁ m₂ m₃ hψ₀⟩⟩

end SymmetricHGPInBlockCNOT

end HGPFold
