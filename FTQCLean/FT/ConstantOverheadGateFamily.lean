/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverheadJointNoise
import FTQCLean.FT.ConstantOverheadCircuitBothWitness

/-!
# One threshold for the chain of memory and teleported-gate stages on a family of codes

`CSSCode.hgp_sympGateChain_outcome_tv_le_of_jointNoise` (`FT/ConstantOverheadJointNoise.lean`)
bounds, for one quantum expander code, the total variation distance between the law of the
logical outcome of a chain of memory and teleported-gate stages and the law of the ideal
logical outcome, under one local stochastic noise law of rate `p` on all locations, for every
`p` below the constant `hgpSympWitThreshold Δ₁ Δ₂ Δ₁' Δ₂' c L`, which depends on the degrees,
the witness constant `c` and the depth `L` of the extraction schedule only. This file lets the
code grow along a family (Gottesman, arXiv:1310.2984v3, Main Theorem, lines 139–154: for every
`ε > 0` there is a code of the family on which the simulation succeeds with probability at least
`1 - ε` below one threshold; Fawzi–Grospellier–Leverrier, arXiv:1808.03821v1, Theorem 2
(`thm:main`): failure probability `e^{-Ω(√n)}` for expansion up to `γ₀ √n`).

The bound of the endpoint has two parts.

* **Memory and readout.** `N T + N + 1` Peierls terms at the radius `d = μ + 1`,
  `μ = min(m₁, m₂, m₂', m₁')`, each at most `2 n (1/2)^μ` for the `n` qubits of the block
  (`mul_stageFailBound_le`). With `γ √n ≤ μ` and `N (T + 1) + 1 ≤ n^A` their sum is at most
  `2 n^{A+1} (1/2)^{γ √n}`, which tends to zero (`tendsto_pow_mul_half_rpow_sqrt`).
* **Ancilla towers.** `|X k| p · levelRatio 1 p ^ (2^{lev k} - 1)` for each gate stage `k`;
  below the threshold `p ≤ 1` and `levelRatio 1 p ≤ 1/2`, so the term is at most
  `|X k| (1/2)^{2^{ℓ} - 1}` when every level is at least `ℓ`. With `∑ |X k| ≤ n^B` the towers
  contribute at most `n^B (1/2)^{2^{ℓ_i} - 1}`; the family statement takes the convergence of this
  quantity to zero as a hypothesis on the levels `ℓ_i`.

## Main statements

* `CSSCode.hgp_family_sympGateChain_outcome_tv_le`: for every `ε > 0` there is `k₀` such that for
  every member `i ≥ k₀`, every chain on it of polynomially many stages with ancilla towers of
  level at least `ℓ_i` and polynomially many preparation locations, and every adversarial local
  stochastic noise law of rate `p ≤ hgpSympWitThreshold Δ₁ Δ₂ Δ₁' Δ₂' c L` on all locations, the
  law of the logical outcome is within total variation `ε` of the law of the ideal logical
  outcome.

**Scope restriction (family given; two sectors by a joint decoder; frame level; fresh block;
Pauli tower faults):** the family of codes is a hypothesis here (it is supplied in
`FT/ConstantOverheadExistence.lean`); the remaining restrictions are those of
`FT/ConstantOverheadJointNoise.lean` (module docstring), recorded in
`docs/paper-gaps/gottesman_unencoding.tex`.
-/

open Finset Matrix Filter

namespace CSSCode

open CircuitMemory SmallSetFlip ConstantOverheadCircuit ConstantOverheadCircuitBoth ComposableFT
  FTQCLean.Tower FTQCLean.Tower.Steane ConstantOverheadJointNoise

/-- Below the threshold of the chain on both sectors, the rate is at most one. -/
theorem le_one_of_le_hgpSympWitThreshold {Δ₁ Δ₂ Δ₁' Δ₂' c L : ℕ} {p : ℝ}
    (hp : p ≤ hgpSympWitThreshold Δ₁ Δ₂ Δ₁' Δ₂' c L) : p ≤ 1 := by
  have h := hp.trans ((min_le_right _ _).trans (min_le_left _ _))
  rw [cast_choose_exRecBound] at h
  linarith

/-- The tower term of one gate stage below the threshold: for `0 ≤ p ≤ 1`,
`levelRatio 1 p ≤ 1/2` and a level `lev ≥ ℓ`,
`|X| p · levelRatio 1 p ^ (2^lev - 1) ≤ |X| (1/2)^(2^ℓ - 1)` (Gottesman `1310.2984v3`,
Theorem 10.4 at `t = 1`: the failure probability of level `lev` is doubly exponentially small). -/
theorem towerTerm_le {a p : ℝ} (ha : 0 ≤ a) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hlr : steane.levelRatio 1 p ≤ 1 / 2) {ℓ lev : ℕ} (hlev : ℓ ≤ lev) :
    a * (p * steane.levelRatio 1 p ^ (2 ^ lev - 1)) ≤ a * (1 / 2 : ℝ) ^ (2 ^ ℓ - 1) := by
  have hlr0 := steane.levelRatio_nonneg 1 hp0
  have he : 2 ^ ℓ - 1 ≤ 2 ^ lev - 1 := Nat.sub_le_sub_right (Nat.pow_le_pow_right two_pos hlev) 1
  refine mul_le_mul_of_nonneg_left ?_ ha
  calc p * steane.levelRatio 1 p ^ (2 ^ lev - 1)
      ≤ 1 * (1 / 2 : ℝ) ^ (2 ^ lev - 1) :=
        mul_le_mul hp1 (pow_le_pow_left₀ hlr0 hlr _) (by positivity) zero_le_one
    _ ≤ (1 / 2 : ℝ) ^ (2 ^ ℓ - 1) := by
        rw [one_mul]
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) he

open Classical in
/-- **One threshold for the chain of memory and teleported-gate stages on a family of quantum
expander codes, both sectors, under one local stochastic noise law on all locations, in total
variation** (Gottesman `1310.2984v3`, Main Theorem, lines 139–154, and Sections 5 to 7, the gates
by teleportation of Section 6, lines 441–502; FGL `1808.03821v1`, Theorem 2 (`thm:main`),
Lemma 19 and the proof of Theorem 1). Let `hgp (H₁ i) (H₂ i)` be a family of quantum expander
codes with common degrees, `IsLTZExpanding (H₁ i) (H₂ i) Δ₁ Δ₂ (m₁ i) (m₂ i) δ δ` and
`IsLTZExpanding (H₂ i) (H₁ i) Δ₂' Δ₁' (m₂' i) (m₁' i) δ' δ'` with `0 ≤ δ, δ'`, a witness constant
`c` with `4 ≤ (1 - 16 δ) c` and `4 ≤ (1 - 16 δ') c`, `n_i` qubits with `n_i → ∞` and
`γ √n_i ≤ min(m₁ i, m₂ i, m₂' i, m₁' i)` for some `γ > 0`, `N i` stages of `T i` rounds with
`N_i (T_i + 1) + 1 ≤ n_i^A`, and tower levels `ℓ i` with `n_i^B (1/2)^{2^{ℓ_i} - 1} → 0`. Then for
every `ε > 0` there is `k₀` such that for every member `i ≥ k₀` and

* every interleaved extraction schedule `τX`, `τZ` of depth `L`, every set `gate` of gate stages
  with Pauli-frame corrections `Λ k` preserving the stabilizers and ancilla preparations `X k`
  that are well formed, act on every output qubit, measure none and satisfy the propagation
  condition `h0`, with `∑_{k < N i, k ∈ gate} |X k| ≤ n_i^B` locations and Steane tower levels
  `lev k ≥ ℓ i`;
* every fault-path law `w`, local stochastic of rate `p` on all locations of the stages and the
  towers, with `0 ≤ p ≤ hgpSympWitThreshold Δ₁ Δ₂ Δ₁' Δ₂' c L`, and every conditional law `κ` of
  the adversary's Pauli faults given the fault path;
* every ideal gate outcome `idealOut` and ideal final frame `final` of zero syndrome and every
  logical readout `logical` vanishing on the stabilizers,

the law of the logical outcome of the run (`GateChain.outcome` with the witnessed regions
`hgpSympWitRule`) is within total variation `ε` of the law of `logical (final ω)`.

The proof applies `hgp_sympGateChain_outcome_tv_le_of_jointNoise` at the radius
`d = μ_i + 1` and bounds the memory part by `2 n_i^{A+1} (1/2)^{γ √n_i}` and the tower part by
`n_i^B (1/2)^{2^{ℓ_i} - 1}`, each below `ε / 2` for large `i`.

**Scope restriction (family given; two sectors by a joint decoder; frame level; fresh block;
Pauli tower faults):** see the module docstring. -/
theorem hgp_family_sympGateChain_outcome_tv_le {r₁ n₁ r₂ n₂ : ℕ → Type}
    [∀ i, Fintype (r₁ i)] [∀ i, Fintype (n₁ i)] [∀ i, Fintype (r₂ i)] [∀ i, Fintype (n₂ i)]
    [∀ i, DecidableEq (r₁ i)] [∀ i, DecidableEq (n₁ i)] [∀ i, DecidableEq (r₂ i)]
    [∀ i, DecidableEq (n₂ i)]
    (H₁ : ∀ i, Matrix (r₁ i) (n₁ i) F2) (H₂ : ∀ i, Matrix (r₂ i) (n₂ i) F2)
    {Δ₁ Δ₂ Δ₁' Δ₂' c L : ℕ} {δ δ' : ℝ} (m₁ m₂ m₁' m₂' N T : ℕ → ℕ)
    (hZ : ∀ i, IsLTZExpanding (H₁ i) (H₂ i) Δ₁ Δ₂ (m₁ i) (m₂ i) δ δ)
    (hX' : ∀ i, IsLTZExpanding (H₂ i) (H₁ i) Δ₂' Δ₁' (m₂' i) (m₁' i) δ' δ')
    (hδ0 : 0 ≤ δ) (hδ0' : 0 ≤ δ') (hc : 4 ≤ (1 - 16 * δ) * c) (hc' : 4 ≤ (1 - 16 * δ') * c)
    {γ : ℝ} (hγ : 0 < γ) {A B : ℕ}
    (hm : ∀ i, γ * Real.sqrt ((Fintype.card ((n₁ i × n₂ i) ⊕ (r₁ i × r₂ i)) : ℕ) : ℝ) ≤
      ((min (min (m₁ i) (m₂ i)) (min (m₂' i) (m₁' i)) : ℕ) : ℝ))
    (hNT : ∀ i, N i * (T i + 1) + 1 ≤ Fintype.card ((n₁ i × n₂ i) ⊕ (r₁ i × r₂ i)) ^ A)
    (hn : Tendsto (fun i ↦ Fintype.card ((n₁ i × n₂ i) ⊕ (r₁ i × r₂ i))) atTop atTop)
    (ℓ : ℕ → ℕ)
    (htow : Tendsto (fun i ↦ ((Fintype.card ((n₁ i × n₂ i) ⊕ (r₁ i × r₂ i)) ^ B : ℕ) : ℝ) *
      (1 / 2 : ℝ) ^ (2 ^ ℓ i - 1)) atTop (nhds 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ k₀, ∀ i ≥ k₀,
      ∀ (τX : r₁ i × n₂ i → (n₁ i × n₂ i) ⊕ (r₁ i × r₂ i) → Fin L)
        (τZ : n₁ i × r₂ i → (n₁ i × n₂ i) ⊕ (r₁ i × r₂ i) → Fin L)
        (Λ : ℕ → Symp ((n₁ i × n₂ i) ⊕ (r₁ i × r₂ i)) F2 →ₗ[F2]
          Symp ((n₁ i × n₂ i) ⊕ (r₁ i × r₂ i)) F2)
        (X : ℕ → OutCirc Unit (((n₁ i × n₂ i) ⊕ (r₁ i × r₂ i)) ⊕
          ((n₁ i × n₂ i) ⊕ (r₁ i × r₂ i))))
        (lev : ℕ → ℕ) (gate : Finset ℕ),
      ∑ k ∈ range (N i) with k ∈ gate, Fintype.card (X k).circ.Loc ≤
        Fintype.card ((n₁ i × n₂ i) ⊕ (r₁ i × r₂ i)) ^ B →
      (∀ k ∈ gate, ℓ i ≤ lev k) →
      ∀ (w : Finset (JointLoc (towersUpTo (steaneAncTower X lev) (N i))
          (Σ _ : Fin (N i), BothLoc ((n₁ i × n₂ i) ⊕ (r₁ i × r₂ i)) (r₁ i × n₂ i) (n₁ i × r₂ i)
            L (T i))) → ℝ) (p : ℝ)
        (κ : Finset (JointLoc (towersUpTo (steaneAncTower X lev) (N i))
            (Σ _ : Fin (N i), BothLoc ((n₁ i × n₂ i) ⊕ (r₁ i × r₂ i)) (r₁ i × n₂ i)
              (n₁ i × r₂ i) L (T i))) →
          ((Σ _ : Fin (N i), BothLoc ((n₁ i × n₂ i) ⊕ (r₁ i × r₂ i)) (r₁ i × n₂ i)
              (n₁ i × r₂ i) L (T i)) → F2 × F2) ×
            TowerChoice (towersUpTo (steaneAncTower X lev) (N i)) → ℝ),
      IsLocalStochastic w (fun _ => p) → (∀ Ψ x, 0 ≤ κ Ψ x) → (∀ Ψ, ∑ x, κ Ψ x = 1) →
      0 ≤ p → p ≤ hgpSympWitThreshold Δ₁ Δ₂ Δ₁' Δ₂' c L →
      (∀ k ∈ gate, ∀ s ∈ (CSSCode.hgp (H₁ i) (H₂ i)).sympStab,
        Λ k s ∈ (CSSCode.hgp (H₁ i) (H₂ i)).sympStab) →
      (∀ k ∈ gate, (X k).circ.frag.WellFormed) →
      (∀ k ∈ gate, ∀ o, ∃ l, (X k).out o ∈ ((X k).circ.frag.op l).support) →
      (∀ k ∈ gate, ∀ o l, (X k).out o ∈ ((X k).circ.frag.op l).support →
        ¬ ((X k).circ.frag.op l).kind.IsMeas) →
      (∀ k ∈ gate, ∀ v : Symp (X k).circ.Q F2, Symp.x v = 0 →
        pairSymp (Symp.comap (X k).out ((X k).circ.frag.outFrame v 0)) ∈
          graphStab (CSSCode.sympCheck (hgpHX (H₁ i) (H₂ i)) (hgpHZ (H₁ i) (H₂ i)))
            (CSSCode.hgp (H₁ i) (H₂ i)).sympStab (Λ k)) →
      ∀ (idealOut : ℕ → JointSample (towersUpTo (steaneAncTower X lev) (N i))
          (Σ _ : Fin (N i), BothLoc ((n₁ i × n₂ i) ⊕ (r₁ i × r₂ i)) (r₁ i × n₂ i) (n₁ i × r₂ i)
            L (T i)) (F2 × F2) → Symp ((n₁ i × n₂ i) ⊕ (r₁ i × r₂ i)) F2),
      (∀ k ω, CSSCode.sympCheck (hgpHX (H₁ i) (H₂ i)) (hgpHZ (H₁ i) (H₂ i)) *ᵥ
        idealOut k ω = 0) →
      ∀ (K : Type) [Fintype K] [DecidableEq K]
        (final : JointSample (towersUpTo (steaneAncTower X lev) (N i))
          (Σ _ : Fin (N i), BothLoc ((n₁ i × n₂ i) ⊕ (r₁ i × r₂ i)) (r₁ i × n₂ i) (n₁ i × r₂ i)
            L (T i)) (F2 × F2) → Symp ((n₁ i × n₂ i) ⊕ (r₁ i × r₂ i)) F2)
        (logical : Symp ((n₁ i × n₂ i) ⊕ (r₁ i × r₂ i)) F2 →ₗ[F2] (K → F2)),
      (∀ s ∈ (CSSCode.hgp (H₁ i) (H₂ i)).sympStab, logical s = 0) →
      (∀ ω, CSSCode.sympCheck (hgpHX (H₁ i) (H₂ i)) (hgpHZ (H₁ i) (H₂ i)) *ᵥ final ω = 0) →
      tvDist (fun x ↦ ∑ ω with (sympGateChain Λ X
            (fun ω k ↦ jointBits (hgpHX (H₁ i) (H₂ i)) τX (hgpHZ (H₁ i) (H₂ i)) τZ k ω) gate
            idealOut (fun _ ↦ 0) (fun _ ↦ ∅) lev (pathAt (steaneAncTower X lev))
            (faultAt (steaneAncTower X lev)) (recAt (steaneAncTower X lev))).outcome
            (CSSCode.sympCheck (hgpHX (H₁ i) (H₂ i)) (hgpHZ (H₁ i) (H₂ i)))
            (sumFlips (hgpFlipsX (H₁ i) (H₂ i)) (hgpFlips (H₁ i) (H₂ i)))
            (hgpSympWitRule (H₁ i) (H₂ i) c (T i))
            (jointReadout (hgpHX (H₁ i) (H₂ i)) τX (hgpHZ (H₁ i) (H₂ i)) τZ final logical)
            (N i) ω = x,
            jointWeight w κ ω)
          (fun x ↦ ∑ ω with logical (final ω) = x, jointWeight w κ ω) ≤ ε := by
  have hg := ((tendsto_pow_mul_half_rpow_sqrt hγ (A + 1)).comp
    (tendsto_natCast_atTop_atTop.comp hn)).const_mul 2
  rw [mul_zero] at hg
  obtain ⟨k₁, hk₁⟩ := eventually_atTop.1 (hg.eventually (gt_mem_nhds (half_pos hε)))
  obtain ⟨k₂, hk₂⟩ := eventually_atTop.1 (htow.eventually (gt_mem_nhds (half_pos hε)))
  refine ⟨max k₁ k₂, fun i hi τX τZ Λ X lev gate hXB hlev w p κ hw hκ0 hκ1 hp0 hp hΛ hXw hXo
    hXm h0 idealOut hideal K _ _ final logical hℓ hfin ↦ ?_⟩
  set μ := min (min (m₁ i) (m₂ i)) (min (m₂' i) (m₁' i)) with hμ
  refine (hgp_sympGateChain_outcome_tv_le_of_jointNoise (hZ i) (hX' i) hδ0 hδ0' hc hc'
    (d := μ + 1) (Nat.succ_pos _) (by omega) (by omega) τX τZ Λ X lev hw hκ0 hκ1 hp0 hp gate hΛ
    hXw hXo hXm h0 idealOut hideal final logical hℓ hfin).trans ?_
  have hD1 : 1 ≤ hgpSympDeg Δ₁ Δ₂ Δ₁' Δ₂' := one_le_hgpSympDeg (hZ i).pos₁ (hX' i).pos₂
  set n : ℝ := ((Fintype.card ((n₁ i × n₂ i) ⊕ (r₁ i × r₂ i)) : ℕ) : ℝ) with hndef
  set E := memPeierls (Fintype.card (((n₁ i × n₂ i) ⊕ (r₁ i × r₂ i)) ⊕
    ((n₁ i × n₂ i) ⊕ (r₁ i × r₂ i)))) (hgpSympDeg Δ₁ Δ₂ Δ₁' Δ₂') (μ + 1) with hE
  have hE0 : 0 ≤ E := memPeierls_nonneg _ _ _
  set h := (1 / 2 : ℝ) ^ (2 ^ ℓ i - 1) with hh
  have hh0 : 0 ≤ h := by positivity
  have hp1 := le_one_of_le_hgpSympWitThreshold hp
  have hlr := levelRatio_le_of_le_hgpSympWitThreshold hp
  -- the memory and readout part
  have hEn : E ≤ 2 * n * (1 / 2) ^ (γ * Real.sqrt n) := by
    have h1 := mul_stageFailBound_le hD1 1 1 μ (n := (Fintype.card (((n₁ i × n₂ i) ⊕
      (r₁ i × r₂ i)) ⊕ ((n₁ i × n₂ i) ⊕ (r₁ i × r₂ i))) : ℝ)) (Nat.cast_nonneg _)
    have h2 : (1 / 2 : ℝ) ^ μ ≤ (1 / 2 : ℝ) ^ (γ * Real.sqrt n) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (hm i)
    have hc2 : ((Fintype.card (((n₁ i × n₂ i) ⊕ (r₁ i × r₂ i)) ⊕
        ((n₁ i × n₂ i) ⊕ (r₁ i × r₂ i))) : ℕ) : ℝ) = 2 * n := by
      rw [Fintype.card_sum, hndef]
      push_cast
      ring
    rw [hc2] at h1
    simp only [Nat.cast_one, one_mul] at h1
    calc E = memPeierls (Fintype.card (((n₁ i × n₂ i) ⊕ (r₁ i × r₂ i)) ⊕
          ((n₁ i × n₂ i) ⊕ (r₁ i × r₂ i)))) (hgpSympDeg Δ₁ Δ₂ Δ₁' Δ₂') (μ + 1) := rfl
      _ ≤ 2 * n * (1 / 2) ^ μ := by
          unfold memPeierls
          rw [hc2]
          exact h1
      _ ≤ 2 * n * (1 / 2) ^ (γ * Real.sqrt n) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
  have hNTr : ((N i : ℝ) * (T i + 1) + 1) ≤ n ^ A := by
    rw [hndef]
    exact_mod_cast hNT i
  have hmem : ((N i : ℝ) * (T i + 1) + 1) * E < ε / 2 := by
    have := hk₁ i (le_of_max_le_left hi)
    simp only [Function.comp] at this
    calc ((N i : ℝ) * (T i + 1) + 1) * E ≤ n ^ A * (2 * n * (1 / 2) ^ (γ * Real.sqrt n)) :=
          mul_le_mul hNTr hEn hE0 (by positivity)
      _ = 2 * (n ^ (A + 1) * (1 / 2) ^ (γ * Real.sqrt n)) := by ring
      _ < ε / 2 := this
  -- the tower part
  have hXB' : (∑ k ∈ range (N i) with k ∈ gate, (Fintype.card (X k).circ.Loc : ℝ)) ≤
      ((Fintype.card ((n₁ i × n₂ i) ⊕ (r₁ i × r₂ i)) ^ B : ℕ) : ℝ) := by
    exact_mod_cast hXB
  have htw : (∑ k ∈ range (N i) with k ∈ gate, (Fintype.card (X k).circ.Loc : ℝ)) * h < ε / 2 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right hXB' hh0) (hk₂ i (le_of_max_le_right hi))
  -- summing up
  have hterm : ∀ k ∈ range (N i), ((T i : ℝ) * E + if k ∈ gate then
      (Fintype.card (X k).circ.Loc : ℝ) * (p * steane.levelRatio 1 p ^ (2 ^ lev k - 1)) + E
      else 0) ≤ ((T i : ℝ) + 1) * E +
        if k ∈ gate then (Fintype.card (X k).circ.Loc : ℝ) * h else 0 := fun k _ ↦ by
    split_ifs with hk
    · have := towerTerm_le (Nat.cast_nonneg (Fintype.card (X k).circ.Loc)) hp0 hp1 hlr
        (hlev k hk)
      linarith
    · nlinarith
  have hR : ∑ k ∈ range (N i), (((T i : ℝ) + 1) * E +
      if k ∈ gate then (Fintype.card (X k).circ.Loc : ℝ) * h else 0) =
      (N i : ℝ) * (((T i : ℝ) + 1) * E) +
        (∑ k ∈ range (N i) with k ∈ gate, (Fintype.card (X k).circ.Loc : ℝ)) * h := by
    rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← sum_filter, sum_mul]
  have hsum := (sum_le_sum hterm).trans_eq hR
  linarith

end CSSCode
