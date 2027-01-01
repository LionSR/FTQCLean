/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Expander.SmallSetFlip.NoisyClusters

/-!
# The hypotheses of the small-set-flip analysis for one sector

The decoder analysis of Fawzi, Grospellier and Leverrier (FGL, arXiv:1808.03821, §4) concerns
one sector of a CSS code at a time: one check matrix, its flips, its stabilizers and a graph on
its qubits joining the qubits of each check and of each flip. This file collects these
hypotheses in one structure, `CircuitMemory.IsSSFSector`, and proves them for the two sectors of
a quantum expander code `hgp H₁ H₂` (Leverrier–Tillich–Zémor, arXiv:1504.00822, Lemma 5 and
Theorem 1).

## Main definitions

* `SmallSetFlip.IsSupportedMod`: a vector is equivalent modulo `S` to one supported in a set.
* `SmallSetFlip.syndQubits`, `SmallSetFlip.syndMap`: the qubits of the checks with a flipped
  syndrome bit, and the syndrome map as an additive map.
* `CircuitMemory.IsSSFSector`: the hypotheses of the small-set-flip analysis for one sector.
* `CSSCode.hgpDeg`: the degree bound of the adjacency graph of `hgp H₁ H₂`.

## Main statements

* `CSSCode.isSSFSector_hgpZ`, `CSSCode.isSSFSector_hgpX`: the `Z`-error (bit-flip) and `X`-error
  (phase-flip) sectors of a quantum expander code; the `X` sector under the expansion hypotheses
  for the exchanged factors.
-/

open Finset Matrix

namespace SmallSetFlip

variable {ι ρ : Type*} [Fintype ι] [Fintype ρ] [DecidableEq ι]

/-- `X` is **equivalent modulo `S` to a vector supported in `P`**. -/
def IsSupportedMod (S : Submodule F2 (ι → F2)) (X : ι → F2) (P : Finset ι) : Prop :=
  ∃ x ∈ S, ∀ q, (X + x) q ≠ 0 → q ∈ P

/-- The qubits acted on by a check whose syndrome bit is flipped by `u`. -/
noncomputable def syndQubits (H : Matrix ρ ι F2) (u : ρ → F2) : Finset ι := by
  classical
  exact univ.filter fun q ↦ ∃ i, u i ≠ 0 ∧ H i q ≠ 0

omit [DecidableEq ι] in
theorem mem_syndQubits {H : Matrix ρ ι F2} {u : ρ → F2} {q : ι} :
    q ∈ syndQubits H u ↔ ∃ i, u i ≠ 0 ∧ H i q ≠ 0 := by
  classical
  simp only [syndQubits, mem_filter, mem_univ, true_and]

/-- The syndrome map `x ↦ H x` as an additive map. -/
abbrev syndMap (H : Matrix ρ ι F2) : (ι → F2) →+ (ρ → F2) := H.mulVecLin.toAddMonoidHom

end SmallSetFlip

namespace CircuitMemory

variable {Q C : Type*} [Fintype Q] [Fintype C] [DecidableEq Q] [DecidableEq C]

/-- **The hypotheses of the small-set-flip analysis for one sector**: checks `H` (each qubit in
at most `Δ` checks; each qubit in and each check on at most `V'` qubits), flips `𝓕` of weight at
most `M`, the robustness of `H` with constant `c` up to weight `W`, the distance (every vector of
weight at most `W` and zero syndrome lies in `S`), the stabilizers `S` with zero syndrome, and a
graph `G` of degree at most `D ≥ 1` joining the qubits of each check and of each flip (FGL
`1808.03821`, §4; LTZ `1504.00822`, Lemma 5). -/
structure IsSSFSector (H : Matrix C Q F2) (𝓕 : Finset (Q → F2)) (S : Submodule F2 (Q → F2))
    (G : SimpleGraph Q) [DecidableRel G.Adj] (c W M Δ D V' : ℕ) : Prop where
  check : ∀ i q q', q ≠ q' → H i q ≠ 0 → H i q' ≠ 0 → G.Adj q q'
  flip : ∀ F ∈ 𝓕, ∀ q q', q ≠ q' → F q ≠ 0 → F q' ≠ 0 → G.Adj q q'
  flip_le : ∀ F ∈ 𝓕, hammingNorm F ≤ M
  col : ∀ q, hammingNorm (fun i ↦ H i q) ≤ Δ
  robust : ∀ ε : Q → F2, hammingNorm ε ≤ W → H *ᵥ ε ≠ 0 →
    ∃ F ∈ 𝓕, F ≠ 0 ∧ hammingNorm F + c * hammingNorm (H *ᵥ (ε + F)) ≤
      c * hammingNorm (H *ᵥ ε)
  dist : ∀ ε : Q → F2, hammingNorm ε ≤ W → H *ᵥ ε = 0 → ε ∈ S
  stab : ∀ x ∈ S, H *ᵥ x = 0
  deg : ∀ v, (G.neighborFinset v).card ≤ D
  one_le_deg : 1 ≤ D
  one_le_V' : 1 ≤ V'
  colV' : ∀ q, #{j | H j q ≠ 0} ≤ V'
  rowV' : ∀ j, #{q | H j q ≠ 0} ≤ V'

end CircuitMemory

/-! ## The two sectors of a quantum expander code -/

namespace CSSCode

open CircuitMemory SmallSetFlip

/-- The degree bound `max(Δ₁, Δ₂)(w₁ + w₂) + max(w₂, w₁)(Δ₂ + Δ₁)` of the adjacency graph of
`hgp H₁ H₂` (`SmallSetFlip.card_neighborFinset_checkGraph_le`). -/
def hgpDeg (Δ₁ Δ₂ w₁ w₂ : ℕ) : ℕ := max Δ₁ Δ₂ * (w₁ + w₂) + max w₂ w₁ * (Δ₂ + Δ₁)

theorem one_le_hgpDeg {Δ₁ Δ₂ w₁ w₂ : ℕ} (hΔ : 1 ≤ Δ₁) (hw : 1 ≤ w₁) :
    1 ≤ hgpDeg Δ₁ Δ₂ w₁ w₂ := by
  have h1 : 1 ≤ max Δ₁ Δ₂ := le_max_of_le_left hΔ
  have h2 : 1 ≤ w₁ + w₂ := by omega
  have := Nat.mul_le_mul h1 h2
  unfold hgpDeg
  omega

variable {r₁ n₁ r₂ n₂ : Type*} [Fintype r₁] [Fintype n₁] [Fintype r₂] [Fintype n₂]
  [DecidableEq r₁] [DecidableEq n₁] [DecidableEq r₂] [DecidableEq n₂]

/-- The `Z`-syndrome of an `X`-stabilizer vanishes. -/
theorem hgpHZ_mulVec_eq_zero_of_mem (H₁ : Matrix r₁ n₁ F2) (H₂ : Matrix r₂ n₂ F2)
    {v : (n₁ × n₂) ⊕ (r₁ × r₂) → F2} (hv : v ∈ LinearCode.ofGenerator (hgpHX H₁ H₂)) :
    hgpHZ H₁ H₂ *ᵥ v = 0 := by
  classical
  have h : hgpHZ H₁ H₂ * (hgpHX H₁ H₂)ᵀ = 0 := by
    rw [← Matrix.transpose_transpose (hgpHZ H₁ H₂), ← Matrix.transpose_mul,
      hgpHX_mul_hgpHZ_transpose, Matrix.transpose_zero]
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g, rfl⟩ := hx
    ext i
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using congrFun (congrFun h i) g
  | zero => exact mulVec_zero _
  | add x y _ _ hx hy => rw [mulVec_add, hx, hy, add_zero]
  | smul a x _ hx => rw [mulVec_smul, hx, smul_zero]

open Classical in
/-- **The `Z`-error (bit-flip) sector of a quantum expander code** (LTZ `1504.00822`, Lemma 5 and
Theorem 1; FGL `1808.03821`, §3.2 and §4): under `IsLTZExpanding H₁ H₂ Δ₁ Δ₂ m₁ m₂ δ₁ δ₂`, rows
of `H₁` of weight at most `w₁ ≥ 1` and columns of `H₂` of weight at most `w₂`, the `X`-checks,
the flips inside one `Z`-generator, the `Z`-stabilizers and the adjacency graph of the checks
form a small-set-flip sector with `c = 3`, `W = min(m₁, m₂)`, `M = Δ₁ + Δ₂`,
`Δ = max(Δ₁, Δ₂)`, `D = hgpDeg Δ₁ Δ₂ w₁ w₂` and `V' = max(max(Δ₁, Δ₂), w₁ + w₂)`. -/
theorem isSSFSector_hgpZ {H₁ : Matrix r₁ n₁ F2} {H₂ : Matrix r₂ n₂ F2}
    {Δ₁ Δ₂ m₁ m₂ : ℕ} {δ₁ δ₂ : ℝ} (hL : IsLTZExpanding H₁ H₂ Δ₁ Δ₂ m₁ m₂ δ₁ δ₂) {w₁ w₂ : ℕ}
    (hw₁ : H₁.RowWeightLe w₁) (hw₂ : H₂.ColWeightLe w₂) (hw₁0 : 1 ≤ w₁) :
    IsSSFSector (hgpHX H₁ H₂) (hgpFlips H₁ H₂) (CSSCode.hgp H₁ H₂).C_Z
      (checkGraph (hgpHX H₁ H₂) (hgpHZ H₁ H₂)) 3 (min m₁ m₂) (Δ₁ + Δ₂) (max Δ₁ Δ₂)
      (hgpDeg Δ₁ Δ₂ w₁ w₂) (max (max Δ₁ Δ₂) (w₁ + w₂)) := by
  have hZ := zDistGE_hgp_of_isLTZExpanding hL
  rw [CSSCode.hgp, CSSCode.zDistGE_ofCheck_iff] at hZ
  have hcX : (hgpHX H₁ H₂).ColWeightLe (max Δ₁ Δ₂) :=
    colWeightLe_hgpHX (fun j ↦ (hL.col_weight₁ j).le) (fun i ↦ (hL.row_weight₂ i).le)
  have hrX : (hgpHX H₁ H₂).RowWeightLe (w₁ + w₂) := rowWeightLe_hgpHX hw₁ hw₂
  have hcZ : (hgpHZ H₁ H₂).ColWeightLe (max w₂ w₁) := colWeightLe_hgpHZ hw₁ hw₂
  have hrZ : (hgpHZ H₁ H₂).RowWeightLe (Δ₂ + Δ₁) :=
    rowWeightLe_hgpHZ (fun j ↦ (hL.col_weight₁ j).le) (fun i ↦ (hL.row_weight₂ i).le)
  exact
    { check := fun i q q' hne h1 h2 ↦ ⟨hne, Or.inl ⟨i, h1, h2⟩⟩
      flip := fun F hF q q' hne h1 h2 ↦ by
        simp only [hgpFlips, mem_filter, mem_univ, true_and] at hF
        obtain ⟨g, hg⟩ := hF
        exact ⟨hne, Or.inr ⟨g, hg q h1, hg q' h2⟩⟩
      flip_le := fun F hF ↦ hammingNorm_le_of_mem_hgpFlips hL.col_weight₁ hL.row_weight₂ hF
      col := hcX
      robust := exists_flip_hgp hL
      dist := fun ε hε h0 ↦ hZ ε h0 (by omega)
      stab := fun x hx ↦ hgpHX_mulVec_eq_zero_of_mem H₁ H₂ hx
      deg := card_neighborFinset_checkGraph_le _ _ hcX hrX hcZ hrZ
      one_le_deg := one_le_hgpDeg hL.pos₁ hw₁0
      one_le_V' := le_max_of_le_right (by omega)
      colV' := fun q ↦ (hcX q).trans (le_max_left _ _)
      rowV' := fun j ↦ (hrX j).trans (le_max_right _ _) }

open Classical in
/-- **The `X`-error (phase-flip) sector of a quantum expander code** (LTZ `1504.00822`, Theorem 1,
"the same holds for `X`-errors by symmetry"; Breuckmann–Eberhardt `2103.06309v2`, §6.3, L776):
under the expansion hypotheses for the exchanged factors,
`IsLTZExpanding H₂ H₁ Δ₂ Δ₁ m₂ m₁ δ₂ δ₁`, columns of `H₁` of weight at most `u₁` and rows of
`H₂` of weight at most `u₂ ≥ 1`, the `Z`-checks, the flips inside one `X`-generator, the
`X`-stabilizers and the adjacency graph form a small-set-flip sector with the parameters of
`isSSFSector_hgpZ` for the exchanged factors: `W = min(m₂, m₁)`, `M = Δ₂ + Δ₁`,
`Δ = max(Δ₂, Δ₁)`, `D = hgpDeg Δ₂ Δ₁ u₂ u₁`, `V' = max(max(Δ₂, Δ₁), u₂ + u₁)`. -/
theorem isSSFSector_hgpX {H₁ : Matrix r₁ n₁ F2} {H₂ : Matrix r₂ n₂ F2}
    {Δ₁ Δ₂ m₁ m₂ : ℕ} {δ₁ δ₂ : ℝ} (hL : IsLTZExpanding H₂ H₁ Δ₂ Δ₁ m₂ m₁ δ₂ δ₁) {u₁ u₂ : ℕ}
    (hu₁ : H₁.ColWeightLe u₁) (hu₂ : H₂.RowWeightLe u₂) (hu₂0 : 1 ≤ u₂) :
    IsSSFSector (hgpHZ H₁ H₂) (hgpFlipsX H₁ H₂) (CSSCode.hgp H₁ H₂).C_X
      (checkGraph (hgpHZ H₁ H₂) (hgpHX H₁ H₂)) 3 (min m₂ m₁) (Δ₂ + Δ₁) (max Δ₂ Δ₁)
      (hgpDeg Δ₂ Δ₁ u₂ u₁) (max (max Δ₂ Δ₁) (u₂ + u₁)) := by
  have hX := xDistGE_hgp_of_isLTZExpanding hL
  rw [CSSCode.hgp, CSSCode.xDistGE_ofCheck_iff] at hX
  have hcZ : (hgpHZ H₁ H₂).ColWeightLe (max Δ₂ Δ₁) :=
    colWeightLe_hgpHZ (fun i ↦ (hL.row_weight₂ i).le) (fun j ↦ (hL.col_weight₁ j).le)
  have hrZ : (hgpHZ H₁ H₂).RowWeightLe (u₂ + u₁) := rowWeightLe_hgpHZ hu₁ hu₂
  have hcX : (hgpHX H₁ H₂).ColWeightLe (max u₁ u₂) := colWeightLe_hgpHX hu₁ hu₂
  have hrX : (hgpHX H₁ H₂).RowWeightLe (Δ₁ + Δ₂) :=
    rowWeightLe_hgpHX (fun i ↦ (hL.row_weight₂ i).le) (fun j ↦ (hL.col_weight₁ j).le)
  exact
    { check := fun i q q' hne h1 h2 ↦ ⟨hne, Or.inl ⟨i, h1, h2⟩⟩
      flip := fun F hF q q' hne h1 h2 ↦ by
        simp only [hgpFlipsX, mem_filter, mem_univ, true_and] at hF
        obtain ⟨g, hg⟩ := hF
        exact ⟨hne, Or.inr ⟨g, hg q h1, hg q' h2⟩⟩
      flip_le := fun F hF ↦ by
        simp only [hgpFlipsX, mem_filter, mem_univ, true_and] at hF
        obtain ⟨g, hg⟩ := hF
        have hle : hammingNorm F ≤ hammingNorm ((hgpHX H₁ H₂).row g) :=
          card_le_card fun q hq ↦ mem_filter.2 ⟨mem_univ _, hg q (mem_filter.1 hq).2⟩
        exact hle.trans ((hrX g).trans (by omega))
      col := hcZ
      robust := exists_flipX_hgp hL
      dist := fun ε hε h0 ↦ hX ε h0 (by omega)
      stab := fun x hx ↦ hgpHZ_mulVec_eq_zero_of_mem H₁ H₂ hx
      deg := card_neighborFinset_checkGraph_le _ _ hcZ hrZ hcX hrX
      one_le_deg := one_le_hgpDeg hL.pos₁ hu₂0
      one_le_V' := le_max_of_le_right (by omega)
      colV' := fun q ↦ (hcZ q).trans (le_max_left _ _)
      rowV' := fun j ↦ (hrZ j).trans (le_max_right _ _) }

end CSSCode
