/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverheadCircuitBothWitness
import FTQCLean.Stabilizer.RandomLiftLTZ

/-!
# A family of quantum expander codes with constant rate and one threshold

`CSSCode.hgp_family_memory_stages_both_le_of_sqrt` (`FT/ConstantOverheadCircuitBothWitness.lean`)
keeps both sectors of every member of a *given* family of quantum expander codes in memory, below
one threshold, provided the family has fixed degrees, expansion with `δ` and `4 ≤ (1 - 16 δ) c`,
and expansion up to size `γ √n_i`. This file supplies such a family, unconditionally and with
constant rate, which is the input of Gottesman's constant-overhead construction
(Gottesman, arXiv:1310.2984v3, Main Theorem 1; Fawzi–Grospellier–Leverrier,
arXiv:1808.03821v1, §2, construction of quantum expander codes from biregular expanding graphs
with `δ < 1/16` and the existence statement `thm:exist`, `main.tex` lines 242–247 and 284).

**The family.** Let `K = 8 (80 · 3^40 + 40 · 3^80)` (`RandomLift.liftK`) and `b_i = K (i + 1)`.
By the counting (first-moment) argument of `FTQCLean/Stabilizer/RandomLiftExpander.lean`, for
each `i` some `b_i`-lift `H_i` of the complete bipartite graph `K_{80,40}` (rows
`Fin 40 × Fin b_i`, columns `Fin 80 × Fin b_i`) has column weight `40`, row weight `80`, and
vertex expansion with `δ = 1/20` on both sides for sets of size up to `i + 1`
(`RandomLift.exists_isLTZExpanding` with defects `2` and `4`). The family is obtained by choice:
the proof is an existence proof and constructs no member.

* `N_i = (80 b_i)^2 + (40 b_i)^2 = 8000 b_i^2` qubits.
* At least `(80 b_i - 40 b_i)^2 = 1600 b_i^2` logical qubits: rate at least `1/5`.
* `γ √N_i ≤ i + 1` for `γ = 1 / (90 K)`, since `√(8000 b_i^2) ≤ 90 b_i`.
* `(1 - 16/20) · 20 = 4`, so `c = 20`.

The constant `K` is never evaluated: the statements are proved for every `K` with
`8 · 80 · 3^40 ≤ K` and `8 · 40 · 3^80 ≤ K`
(`CSSCode.exists_hgp_family_memory_stages_both_le_of_le`) and specialised at the end.

## Main statements

* `CSSCode.exists_hgp_family_memory_stages_both_le`: the family, its size and rate, and the
  threshold statement of `CSSCode.hgp_family_memory_stages_both_le_of_sqrt` for it.
-/

open Finset Matrix Filter

namespace RandomLift

/-- The lift-size multiplier `K = 8 (80 · 3^40 + 40 · 3^80)` of the constant-rate family: the
`i`-th member is a lift of size `K (i + 1)` of `K_{80,40}`, large enough for the first-moment
bound of `RandomLift.exists_two_sided` with expansion up to size `i + 1`. -/
def liftK : ℕ := 8 * (80 * 3 ^ 40 + 40 * 3 ^ 80)

/-- The checks `Fin 40 × Fin (K (i + 1))` of the `i`-th lift. -/
abbrev liftChecks (K i : ℕ) : Type := Fin 40 × Fin (K * (i + 1))

/-- The bits `Fin 80 × Fin (K (i + 1))` of the `i`-th lift. -/
abbrev liftBits (K i : ℕ) : Type := Fin 80 × Fin (K * (i + 1))

/-- **A family of lifts of `K_{80,40}` satisfying the expansion hypotheses** (a counting,
first-moment existence proof, `RandomLift.exists_isLTZExpanding`): for every `K` with
`8 · 80 · 3^40 ≤ K` and `8 · 40 · 3^80 ≤ K`, there are check matrices `H i` on the bits
`Fin 80 × Fin (K (i + 1))` with `IsLTZExpanding (H i) (H i) 40 80 (i + 1) (i + 1) (1/20) (1/20)`
and code dimension at least `80 K (i + 1) - 40 K (i + 1)`. -/
theorem exists_lift_family (K : ℕ) (hK₁ : 8 * (80 * 3 ^ 40) ≤ K)
    (hK₂ : 8 * (40 * 3 ^ 80) ≤ K) :
    ∃ H : ∀ i : ℕ, Matrix (liftChecks K i) (liftBits K i) F2,
      (∀ i, SmallSetFlip.IsLTZExpanding (H i) (H i) 40 80 (i + 1) (i + 1) (1 / 20) (1 / 20)) ∧
      ∀ i, Fintype.card (liftBits K i) ≤
        Module.finrank F2 (LinearCode.ofCheck (H i)) + Fintype.card (liftChecks K i) := by
  have h : ∀ i : ℕ, ∃ H : Matrix (liftChecks K i) (liftBits K i) F2,
      SmallSetFlip.IsLTZExpanding H H 40 80 (i + 1) (i + 1) (1 / 20) (1 / 20) ∧
      Fintype.card (liftBits K i) ≤
        Module.finrank F2 (LinearCode.ofCheck H) + Fintype.card (liftChecks K i) := by
    intro i
    have hb₁ : 8 * (Fintype.card (Fin 80) * 3 ^ Fintype.card (Fin 40)) * (i + 1) ≤
        Fintype.card (Fin (K * (i + 1))) := by
      rw [Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
      exact Nat.mul_le_mul_right _ hK₁
    have hb₂ : 8 * (Fintype.card (Fin 40) * 3 ^ Fintype.card (Fin 80)) * (i + 1) ≤
        Fintype.card (Fin (K * (i + 1))) := by
      rw [Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
      exact Nat.mul_le_mul_right _ hK₂
    have hδL : ((2 : ℕ) : ℝ) ≤ 1 / 20 * Fintype.card (Fin 40) := by
      rw [Fintype.card_fin]
      norm_num
    have hδR : ((4 : ℕ) : ℝ) ≤ 1 / 20 * Fintype.card (Fin 80) := by
      rw [Fintype.card_fin]
      norm_num
    obtain ⟨H, hH, hk⟩ := exists_isLTZExpanding (P := Fin 80) (Q := Fin 40)
      (B := Fin (K * (i + 1))) (le_refl 2) (by rw [Fintype.card_fin]; norm_num)
      (by norm_num : 2 ≤ 4) (by rw [Fintype.card_fin]; norm_num) hb₁ hb₂ hδL hδR
      (by norm_num)
    rw [Fintype.card_fin, Fintype.card_fin] at hH
    exact ⟨H, hH, hk⟩
  choose H hH using h
  exact ⟨H, fun i ↦ (hH i).1, fun i ↦ (hH i).2⟩

end RandomLift

namespace CSSCode

open CircuitMemory SmallSetFlip ConstantOverheadCircuit ConstantOverheadCircuitBoth RandomLift

/-- The number of qubits of the hypergraph product of the `i`-th lift with itself:
`(80 b)^2 + (40 b)^2 = 8000 b^2`, `b = K (i + 1)`. -/
theorem card_qubits_lift (K i : ℕ) :
    Fintype.card ((liftBits K i × liftBits K i) ⊕ (liftChecks K i × liftChecks K i)) =
      8000 * (K * (i + 1)) ^ 2 := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

-- The sample space of the noise on the concrete lifts needs a larger instance search.
set_option synthInstance.maxSize 256 in
open Classical in
/-- **The constant-rate family with one threshold, for every admissible `K`** (see
`CSSCode.exists_hgp_family_memory_stages_both_le`, its specialisation at `K = liftK`). -/
theorem exists_hgp_family_memory_stages_both_le_of_le (K : ℕ) (hK₁ : 8 * (80 * 3 ^ 40) ≤ K)
    (hK₂ : 8 * (40 * 3 ^ 80) ≤ K) :
    ∃ H : ∀ i : ℕ, Matrix (liftChecks K i) (liftBits K i) F2,
      (∀ i, IsLTZExpanding (H i) (H i) 40 80 (i + 1) (i + 1) (1 / 20) (1 / 20)) ∧
      (∀ i, Fintype.card ((liftBits K i × liftBits K i) ⊕ (liftChecks K i × liftChecks K i)) =
        8000 * (K * (i + 1)) ^ 2) ∧
      (∀ i, 1600 * (K * (i + 1)) ^ 2 ≤ (CSSCode.hgp (H i) (H i)).toStabCode.numLogical) ∧
      ∀ (L A : ℕ) (N T : ℕ → ℕ), (∀ i, N i * T i ≤ (8000 * (K * (i + 1)) ^ 2) ^ A) →
        ∀ {ε : ℝ}, 0 < ε → ∃ k₀, ∀ i ≥ k₀,
          ∀ (τX : liftChecks K i × liftBits K i →
              (liftBits K i × liftBits K i) ⊕ (liftChecks K i × liftChecks K i) → Fin L)
            (τZ : liftBits K i × liftChecks K i →
              (liftBits K i × liftBits K i) ⊕ (liftChecks K i × liftChecks K i) → Fin L)
            (w : Finset (Σ _ : Fin (N i),
              BothLoc ((liftBits K i × liftBits K i) ⊕ (liftChecks K i × liftChecks K i))
                (liftChecks K i × liftBits K i) (liftBits K i × liftChecks K i) L (T i)) → ℝ)
            (p : ℝ)
            (κ : Finset (Σ _ : Fin (N i),
                BothLoc ((liftBits K i × liftBits K i) ⊕ (liftChecks K i × liftChecks K i))
                  (liftChecks K i × liftBits K i) (liftBits K i × liftChecks K i) L (T i)) →
              ((Σ _ : Fin (N i),
                BothLoc ((liftBits K i × liftBits K i) ⊕ (liftChecks K i × liftChecks K i))
                  (liftChecks K i × liftBits K i) (liftBits K i × liftChecks K i) L (T i)) →
                F2 × F2) → ℝ),
          IsLocalStochastic w (fun _ => p) → (∀ ω x, 0 ≤ κ ω x) → (∀ ω, ∑ x, κ ω x = 1) →
          0 ≤ p → p ≤ hgpBothWitThreshold 40 80 80 40 20 L →
          ∑ a : BothSample ((liftBits K i × liftBits K i) ⊕ (liftChecks K i × liftChecks K i))
              (liftChecks K i × liftBits K i) (liftBits K i × liftChecks K i) L (T i) (N i)
              with HgpBothFailsWit (H i) (H i) τX τZ 20 a, w a.1 * κ a.1 a.2 ≤ ε := by
  obtain ⟨H, hH, hk⟩ := exists_lift_family K hK₁ hK₂
  have hKpos : 0 < K := lt_of_lt_of_le (by positivity) hK₁
  refine ⟨H, hH, card_qubits_lift K, fun i ↦ ?_, fun L A N T hNT ε hε ↦ ?_⟩
  · have h := sq_card_sub_le_numLogical_hgp_self (H i) (hk i)
    simp only [Fintype.card_prod, Fintype.card_fin] at h
    have h80 : 80 * (K * (i + 1)) - 40 * (K * (i + 1)) = 40 * (K * (i + 1)) := by omega
    rw [h80] at h
    calc 1600 * (K * (i + 1)) ^ 2 = (40 * (K * (i + 1))) ^ 2 := by ring
      _ ≤ _ := h
  have hγ : (0 : ℝ) < 1 / (90 * K) := by positivity
  refine hgp_family_memory_stages_both_le_of_sqrt H H (c := 20) (L := L) (fun i ↦ i + 1)
    (fun i ↦ i + 1) (fun i ↦ i + 1) (fun i ↦ i + 1) N T hH hH (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hγ (A := A) (fun i ↦ ?_) (fun i ↦ ?_) ?_ hε
  · rw [card_qubits_lift]
    simp only [min_self]
    have hKR : (0 : ℝ) < K := by exact_mod_cast hKpos
    have hs : Real.sqrt (((8000 * (K * (i + 1)) ^ 2 : ℕ) : ℝ)) ≤ 90 * (K * (i + 1)) := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      push_cast
      nlinarith [sq_nonneg ((K : ℝ) * (i + 1))]
    calc 1 / (90 * (K : ℝ)) * Real.sqrt (((8000 * (K * (i + 1)) ^ 2 : ℕ) : ℝ))
        ≤ 1 / (90 * (K : ℝ)) * (90 * (K * (i + 1))) :=
          mul_le_mul_of_nonneg_left hs hγ.le
      _ = (((i + 1 : ℕ)) : ℝ) := by
          push_cast
          field_simp
  · rw [card_qubits_lift]
    exact hNT i
  · have hmono : ∀ i, i ≤ Fintype.card
        ((liftBits K i × liftBits K i) ⊕ (liftChecks K i × liftChecks K i)) := by
      intro i
      rw [card_qubits_lift]
      have h1 : i + 1 ≤ K * (i + 1) := Nat.le_mul_of_pos_left _ hKpos
      have h2 : K * (i + 1) ≤ (K * (i + 1)) ^ 2 := Nat.le_self_pow (by norm_num) _
      have h3 : (K * (i + 1)) ^ 2 ≤ 8000 * (K * (i + 1)) ^ 2 := Nat.le_mul_of_pos_left _
        (by norm_num)
      omega
    exact tendsto_atTop_mono hmono tendsto_id

-- The sample space of the noise on the concrete lifts needs a larger instance search.
set_option synthInstance.maxSize 256 in
open Classical in
/-- **Existence of a constant-rate family of quantum expander codes with one threshold**
(Gottesman, arXiv:1310.2984v3, Main Theorem 1, the family of codes it requires;
Fawzi–Grospellier–Leverrier, arXiv:1808.03821v1, Theorem 2 (`thm:main`), with the expanding
graphs supplied by the existence statement `thm:exist`, `main.tex` lines 242–247). With
`K = liftK = 8 (80 · 3^40 + 40 · 3^80)` and `b_i = K (i + 1)`, there are check matrices `H i`
with rows `Fin 40 × Fin b_i` and columns `Fin 80 × Fin b_i` such that

* each `H i` satisfies `IsLTZExpanding (H i) (H i) 40 80 (i + 1) (i + 1) (1/20) (1/20)`
  (column weight `40`, row weight `80`, two-sided vertex expansion with `δ = 1/20` up to size
  `i + 1`);
* `CSSCode.hgp (H i) (H i)` has `8000 b_i^2` qubits and at least `1600 b_i^2` logical qubits
  (rate at least `1/5`);
* for every `L`, `A`, and stage counts with `N_i T_i ≤ (8000 b_i^2)^A`, and every `ε > 0`, there
  is `k₀` such that for every `i ≥ k₀` and every circuit-noise law below
  `hgpBothWitThreshold 40 80 80 40 20 L`, both sectors of the `i`-th code are kept over `N_i`
  stages of `T_i` rounds with failure probability at most `ε`.

The family is obtained by a counting (first-moment) existence argument for random lifts of
`K_{80,40}` (`RandomLift.exists_two_sided`) and is not constructed explicitly; the remaining
hypotheses of `CSSCode.hgp_family_memory_stages_both_le_of_sqrt` hold with `c = 20`,
`γ = 1 / (90 K)`. -/
theorem exists_hgp_family_memory_stages_both_le :
    ∃ H : ∀ i : ℕ, Matrix (liftChecks liftK i) (liftBits liftK i) F2,
      (∀ i, IsLTZExpanding (H i) (H i) 40 80 (i + 1) (i + 1) (1 / 20) (1 / 20)) ∧
      (∀ i, Fintype.card ((liftBits liftK i × liftBits liftK i) ⊕
          (liftChecks liftK i × liftChecks liftK i)) = 8000 * (liftK * (i + 1)) ^ 2) ∧
      (∀ i, 1600 * (liftK * (i + 1)) ^ 2 ≤ (CSSCode.hgp (H i) (H i)).toStabCode.numLogical) ∧
      ∀ (L A : ℕ) (N T : ℕ → ℕ), (∀ i, N i * T i ≤ (8000 * (liftK * (i + 1)) ^ 2) ^ A) →
        ∀ {ε : ℝ}, 0 < ε → ∃ k₀, ∀ i ≥ k₀,
          ∀ (τX : liftChecks liftK i × liftBits liftK i →
              (liftBits liftK i × liftBits liftK i) ⊕ (liftChecks liftK i × liftChecks liftK i) →
                Fin L)
            (τZ : liftBits liftK i × liftChecks liftK i →
              (liftBits liftK i × liftBits liftK i) ⊕ (liftChecks liftK i × liftChecks liftK i) →
                Fin L)
            (w : Finset (Σ _ : Fin (N i),
              BothLoc ((liftBits liftK i × liftBits liftK i) ⊕
                  (liftChecks liftK i × liftChecks liftK i))
                (liftChecks liftK i × liftBits liftK i) (liftBits liftK i × liftChecks liftK i)
                L (T i)) → ℝ)
            (p : ℝ)
            (κ : Finset (Σ _ : Fin (N i),
                BothLoc ((liftBits liftK i × liftBits liftK i) ⊕
                    (liftChecks liftK i × liftChecks liftK i))
                  (liftChecks liftK i × liftBits liftK i) (liftBits liftK i × liftChecks liftK i)
                  L (T i)) →
              ((Σ _ : Fin (N i),
                BothLoc ((liftBits liftK i × liftBits liftK i) ⊕
                    (liftChecks liftK i × liftChecks liftK i))
                  (liftChecks liftK i × liftBits liftK i) (liftBits liftK i × liftChecks liftK i)
                  L (T i)) → F2 × F2) → ℝ),
          IsLocalStochastic w (fun _ => p) → (∀ ω x, 0 ≤ κ ω x) → (∀ ω, ∑ x, κ ω x = 1) →
          0 ≤ p → p ≤ hgpBothWitThreshold 40 80 80 40 20 L →
          ∑ a : BothSample ((liftBits liftK i × liftBits liftK i) ⊕
                (liftChecks liftK i × liftChecks liftK i))
              (liftChecks liftK i × liftBits liftK i) (liftBits liftK i × liftChecks liftK i)
              L (T i) (N i)
              with HgpBothFailsWit (H i) (H i) τX τZ 20 a, w a.1 * κ a.1 a.2 ≤ ε :=
  exists_hgp_family_memory_stages_both_le_of_le liftK
    (Nat.mul_le_mul_left 8 (Nat.le_add_right _ _))
    (Nat.mul_le_mul_left 8 (Nat.le_add_left _ _))

end CSSCode
