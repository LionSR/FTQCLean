/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Channel.DiamondNorm
import QICLean.Analysis.TraceNorm.OptimizedPureStateTraceError
import QICLean.Analysis.TraceNorm.ColumnSelection
import QICLean.Analysis.Exponential.HermitianDilation
import QICLean.Analysis.Norm.PiKroneckerNorm

/-!
# Independent noise in the diamond norm: Theorem 1.1, Lemma 1.3 and Theorem 2.6

Gottesman's results on independent channels `E = ⨂ i, E_i` whose factors are close to the
identity in the diamond norm, `‖E_i - I‖_◇ ≤ ε`, for general (not only stochastic) noise.
`FTQCLean.Quantum.Channel.DiamondBounds` treats the stochastic case.

* **Theorem 2.6.** A code correcting `t`-site errors, with encoder `V` and decoder `D`, satisfies
  `‖D ∘ E ∘ V - I‖_◇ ≤ 2 C(n, t + 1) (e ε)^(t+1)` when `(n - t - 1) ε ≤ t + 1`. As in the book,
  `E = F + G` with `F` the products of at most `t` deviations `E_i - I` (a linear combination of
  `t`-site error maps, corrected up to a scalar `c`) and `‖G‖_◇ ≤ C(n, t + 1) (e ε)^(t+1)`.
* **Lemma 1.3.** A channel with `‖E - I‖_◇ ≤ ε` has a Kraus representation with one operator
  close to the identity and the others small. The book diagonalizes the Choi state; here the
  Choi state `C` is split along `C |Φ⁺⟩` into a rank-one part, giving `A₀`, and a positive
  remainder `Gᴴ G`, whose rows give the other operators. This gives better constants than the
  book's, from which the book's statement follows.
* **Theorem 1.1.** The independent channel is close to a `t`-site error map, built as in the
  book from the decompositions of Lemma 1.3.

## Book errata and gaps

* Eq. (2.53) (proof of Theorem 2.6) bounds `|1 - c|` through `‖c I‖_◇ = c`, which presumes
  `c ≥ 0`, and in any case `1 - δ ≤ |c| ≤ 1 + δ` does not bound `|1 - c|`. We use the trace
  instead: `D ∘ E ∘ V` preserves it and `D ∘ F ∘ V = c I`, so `1 - c = tr (D ∘ G ∘ V)(ρ)`.
* Eqs. (1.53)-(1.57) (Lemma 1.3) should read `‖A₀ - √λ₀ I‖`, not `‖A₀ - λ₀ I‖`; the norms
  `‖A_k‖₁` after eq. (1.52) and `‖A₀ - I‖₁` after (1.58) are operator norms `‖·‖_∞`.
* Eq. (1.60) applies Lemma 1.2 (b) with `2ε` and eq. (1.63) with `4ε` and `n - r` sites; the
  hypothesis of the theorem, `ε ≤ (t + 1)/(n - t - 1)`, implies neither instance of the
  lemma's hypothesis (`(n - t - 1) 2ε ≤ t + 1`, `(n - t - 1) 4ε ≤ t + 1 - r`).
* Eq. (1.65) bounds the norm of the truncated Kraus operator `A'_{k}` by that of the product of
  the error factors alone; the truncated expansion of `⨂ (I + δA_i)` can have norm up to
  `(1 + 4ε)^{n - r}`. This is the factor `1 + (1 + a)^n` in `exists_siteErrors_approx`.
* The last step (eqs. (1.72)-(1.74)) rescales `G` "to get a map that is guaranteed to be
  completely positive"; `G` has a Kraus form and is completely positive already (what may fail is
  trace non-increase, which Definition 1.9 does not require of a `t`-qubit error map).
* Eq. (1.67) has `‖·‖_∞` on the left where the trace norm `‖·‖₁` is meant.

## Main statements

* `sum_filter_card_gt_pow`: `∑_{|S| > t} ε^{|S|} = ∑_{j > t} C(n, j) ε^j`.
* `map_pi_eq_sum_piMap`: eqs. (2.45)-(2.47).
* `piMap_deviation_mem_correctedMaps`: eqs. (2.48)-(2.49).
* `diamondNorm_logical_sub_id_le`: **Theorem 2.6** for general independent noise.
* `choiState`, `map_eq_sum_of_choiState_eq`: the Choi state and the Kraus operators of its
  decompositions (eq. (1.52)); `rectangularTraceNorm_choiState_sub_le`, `one_sub_fidelity_le`:
  eqs. (1.35)-(1.36).
* `exists_eq_rankOne_add_gram`: `C = f⁻¹ |C w⟩⟨C w| + Gᴴ G` for positive `C`.
* `exists_kraus_near_id`: **Lemma 1.3**, sharp form: `‖A₀ - I‖ ≤ √D ε / √(1 - ε/2) + ε/2`,
  `∑ ‖A_k‖² ≤ D ε / 2`; `lemma_1_3`: the book's statement.
* `l2_opNorm_le_one_of_map_eq`: Kraus operators of channels are contractions.
* `sum_disjoint_pairs_eq`, `piKron_add_eq_sum`, `piMap_sandwich`: tools for Theorem 1.1.
* `truncFamily`, `isSiteErrors_truncFamily`: the approximating `t`-site error map.
* `exists_siteErrors_approx`: **Theorem 1.1** from per-site Kraus decompositions,
  `‖E - F‖_◇ ≤ (1 + (1 + a)^n) ∑_{j > t} C(n, j) (a + b)^j`.
* `theorem_1_1`, `theorem_1_1_choose`, `theorem_1_1_qubit`: **Theorem 1.1** with the constants
  of Lemma 1.3; for qubits, `‖E - F‖_◇ ≤ (1 + (1 + 3ε)^n) C(n, t + 1) (4eε)^(t+1)` when
  `ε ≤ 1/3` and `4ε(n - t - 1) ≤ t + 1`.
-/

open Matrix
open scoped Kronecker Matrix.Norms.L2Operator

namespace IndependentNoise

/-! ### Counting sets of sites -/

section Counting

/-- `∑_{|S| > t} ε^{|S|} = ∑_{j > t} C(n, j) ε^j` over the sets `S` of sites. -/
theorem sum_filter_card_gt_pow (ι : Type*) [Fintype ι] (t : ℕ) (ε : ℝ) :
    ∑ S ∈ (Finset.univ : Finset (Finset ι)).filter (fun S => t < S.card), ε ^ S.card =
      ∑ j ∈ Finset.Ico (t + 1) (Fintype.card ι + 1), ((Fintype.card ι).choose j : ℝ) * ε ^ j := by
  classical
  rw [Finset.sum_filter, ← Finset.powerset_univ, Finset.sum_powerset]
  simp only [Finset.card_univ]
  rw [Finset.sum_congr rfl fun j _ => Finset.sum_powersetCard j Finset.univ
    (fun j => if t < j then ε ^ j else 0)]
  simp only [Finset.card_univ, nsmul_eq_mul, mul_ite, mul_zero]
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext j
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
  omega

end Counting

/-! ### Theorem 2.6 for general independent noise -/

section Theorem26

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type} [∀ i, Fintype (X i)]
  [∀ i, DecidableEq (X i)]

/-- An independent channel splits as the sum over the sets `S` of sites of the products of the
deviations `E_i - I` on `S` and the identity elsewhere (Gottesman, eqs. (2.45)-(2.47)). -/
theorem map_pi_eq_sum_piMap (K : ∀ i, KrausFamily (X i) (X i)) :
    (ManyBody.prodFamily K).map = ∑ S : Finset ι,
      piMap (S.piecewise (fun i => (K i).map - LinearMap.id) fun _ => LinearMap.id) := by
  rw [map_pi_eq_piMap]
  have h : (fun i => (K i).map) = (fun i => (K i).map - LinearMap.id) + fun _ => LinearMap.id := by
    funext i
    simp
  rw [h, ← piMapMultilinear_apply, MultilinearMap.map_add_univ]
  rfl

/-- A tensor product of channels on a set `S` of at most `t` sites and the identity elsewhere is
a `t`-site error map. -/
theorem isSiteErrors_pi_piecewise (K : ∀ i, KrausFamily (X i) (X i)) {S : Finset ι} {t : ℕ}
    (hS : S.card ≤ t) :
    (ManyBody.prodFamily (S.piecewise K fun _ => KrausFamily.single 1)).IsSiteErrors t := by
  refine KrausFamily.isSiteErrors_prodFamily hS fun i hi => ?_
  have h : S.piecewise K (fun _ => KrausFamily.single 1) i = KrausFamily.single 1 :=
    Finset.piecewise_eq_of_notMem _ _ _ hi
  rw [h]
  exact fun _ => ⟨1, by simp⟩

theorem map_pi_piecewise (K : ∀ i, KrausFamily (X i) (X i)) (S : Finset ι) :
    (ManyBody.prodFamily (S.piecewise K fun _ => KrausFamily.single 1)).map =
      piMap (S.piecewise (fun i => (K i).map) fun _ => LinearMap.id) := by
  rw [map_pi_eq_piMap]
  congr 1
  funext i
  by_cases hi : i ∈ S
  · simp [Finset.piecewise_eq_of_mem _ _ _ hi]
  · rw [Finset.piecewise_eq_of_notMem _ _ _ hi, Finset.piecewise_eq_of_notMem _ _ _ hi]
    refine LinearMap.ext fun ρ => ?_
    simp [KrausFamily.map_single]

/-- The maps corrected by a code up to a scalar: `D ∘ L ∘ V = c • id`. -/
def correctedMaps {k : Type} [Fintype k] (V : Matrix (∀ i, X i) k ℂ)
    (D : KrausFamily (∀ i, X i) k) :
    Submodule ℂ (Matrix (∀ i, X i) (∀ i, X i) ℂ →ₗ[ℂ] Matrix (∀ i, X i) (∀ i, X i) ℂ) where
  carrier := {L | ∃ c : ℂ, ∀ ρ, D.map (L (V * ρ * Vᴴ)) = c • ρ}
  add_mem' := by
    rintro L L' ⟨c, hc⟩ ⟨c', hc'⟩
    exact ⟨c + c', fun ρ => by simp [hc, hc', add_smul]⟩
  zero_mem' := ⟨0, fun ρ => by simp⟩
  smul_mem' := by
    rintro a L ⟨c, hc⟩
    exact ⟨a * c, fun ρ => by simp [hc, smul_smul]⟩

/-- **The low-weight part is corrected** (Gottesman, eqs. (2.48)-(2.49)): the product of the
deviations `E_i - I` on a set of at most `t` sites (and the identity elsewhere) is a linear
combination of `t`-site error maps, so a code correcting `t`-site errors undoes it up to a
scalar. -/
theorem piMap_deviation_mem_correctedMaps {k : Type} [Fintype k] {V : Matrix (∀ i, X i) k ℂ}
    {D : KrausFamily (∀ i, X i) k} {t : ℕ} (hD : IsQECCWith V D (ManyBody.weightAtMostOperators X
        t))
    (K : ∀ i, KrausFamily (X i) (X i)) {S : Finset ι} (hS : S.card ≤ t) :
    piMap (S.piecewise (fun i => (K i).map - LinearMap.id) fun _ => LinearMap.id) ∈
      correctedMaps V D := by
  set m₁ : ∀ i, Matrix (X i) (X i) ℂ →ₗ[ℂ] Matrix (X i) (X i) ℂ :=
    S.piecewise (fun i => (K i).map) fun _ => LinearMap.id
  set m₂ : ∀ i, Matrix (X i) (X i) ℂ →ₗ[ℂ] Matrix (X i) (X i) ℂ :=
    S.piecewise (fun _ => -LinearMap.id) fun _ => 0
  have h : S.piecewise (fun i => (K i).map - LinearMap.id) (fun _ => LinearMap.id) = m₁ + m₂ := by
    funext i
    by_cases hi : i ∈ S
    · simp [m₁, m₂, Finset.piecewise_eq_of_mem _ _ _ hi, sub_eq_add_neg]
    · simp [m₁, m₂, Finset.piecewise_eq_of_notMem _ _ _ hi]
  rw [h, ← piMapMultilinear_apply, MultilinearMap.map_add_univ]
  refine Submodule.sum_mem _ fun U _ => ?_
  by_cases hU : ∃ i, i ∉ U ∧ i ∉ S
  · obtain ⟨i, hiU, hiS⟩ := hU
    rw [MultilinearMap.map_coord_zero _ i (by
      simp [Finset.piecewise_eq_of_notMem _ _ _ hiU, m₂, Finset.piecewise_eq_of_notMem _ _ _ hiS])]
    exact Submodule.zero_mem _
  push Not at hU
  have hpw : U.piecewise m₁ m₂ = fun i => (if i ∈ U then (1 : ℂ) else -1) •
      (U ∩ S).piecewise (fun i => (K i).map) (fun _ => LinearMap.id) i := by
    funext i
    by_cases hiU : i ∈ U
    · by_cases hiS : i ∈ S
      · simp [hiU, hiS, m₁]
      · simp [hiU, hiS, m₁]
    · have hiS := hU i hiU
      simp [hiU, hiS, m₂]
  rw [hpw, MultilinearMap.map_smul_univ, piMapMultilinear_apply, ← map_pi_piecewise]
  refine Submodule.smul_mem _ _ ?_
  exact (isSiteErrors_pi_piecewise K ((Finset.card_le_card Finset.inter_subset_right).trans
    hS)).exists_map_map_eq_smul hD

/-- **Gottesman, Theorem 2.6, for general independent noise** (eq. (2.44)). Let
`E = ⨂ i, E_i` be an independent channel on `n` sites with `‖E_i - I‖_◇ ≤ ε` and
`(n - t - 1) ε ≤ t + 1`, and let `V` and `D` be the encoder and decoder of a code correcting all
errors on at most `t` sites. Then `‖D ∘ E ∘ V - I‖_◇ ≤ 2 C(n, t + 1) (e ε)^(t + 1)`.

The proof follows the book: `E = F + G` with `F` the sum of the products of at most `t`
deviations `E_i - I`, corrected by the code up to a scalar `c`, and `G` the rest, of diamond
norm at most `δ = C(n, t + 1) (e ε)^(t + 1)` by Lemma 1.2 (b). The bound `|1 - c| ≤ δ` is
obtained from the trace: `D ∘ E ∘ V` preserves it and `D ∘ F ∘ V = c I`. (The book's eq. (2.53)
derives it from `‖c I‖_◇ = c`, which presumes `c ≥ 0` and only bounds `|c|`.) The book assumes
the strict inequality `‖E_i - I‖_◇ < ε` and concludes a strict bound; the non-strict version
here also covers the degenerate case `t ≥ n`, in which the bound is `0`. -/
theorem diamondNorm_logical_sub_id_le {K : ∀ i, KrausFamily (X i) (X i)} (hK : ∀ i, (K i).IsTP)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ∀ i, diamondNorm ((K i).map - LinearMap.id) ≤ ε) {t : ℕ}
    (hεt : ((Fintype.card ι : ℝ) - t - 1) * ε ≤ t + 1)
    {k : Type} [Fintype k] [DecidableEq k] {V : Matrix (∀ i, X i) k ℂ} (hV : Vᴴ * V = 1)
    {D : KrausFamily (∀ i, X i) k} (hD : IsQECCWith V D (ManyBody.weightAtMostOperators X t)) :
    diamondNorm (D.map ∘ₗ (ManyBody.prodFamily K).map ∘ₗ (KrausFamily.single V).map - LinearMap.id)
        ≤
      2 * ((Fintype.card ι).choose (t + 1) * (Real.exp 1 * ε) ^ (t + 1)) := by
  set δ := (Fintype.card ι).choose (t + 1) * (Real.exp 1 * ε) ^ (t + 1) with hδ
  have hδ0 : 0 ≤ δ := by positivity
  set T : Finset ι → (Matrix (∀ i, X i) (∀ i, X i) ℂ →ₗ[ℂ] Matrix (∀ i, X i) (∀ i, X i) ℂ) :=
    fun S => piMap (S.piecewise (fun i => (K i).map - LinearMap.id) fun _ => LinearMap.id)
    with hT
  set F := ∑ S ∈ Finset.univ.filter (fun S : Finset ι => S.card ≤ t), T S with hF
  set G := ∑ S ∈ Finset.univ.filter (fun S : Finset ι => ¬ S.card ≤ t), T S with hG
  have hEFG : (ManyBody.prodFamily K).map = F + G := by
    rw [map_pi_eq_sum_piMap, Finset.sum_filter_add_sum_filter_not]
  -- the part with more than `t` deviations is small (eqs. (2.50)-(2.52))
  have hGle : diamondNorm G ≤ δ := by
    refine (diamondNorm_sum_le _ _).trans ?_
    calc ∑ S ∈ Finset.univ.filter (fun S : Finset ι => ¬ S.card ≤ t), diamondNorm (T S)
        ≤ ∑ S ∈ Finset.univ.filter (fun S : Finset ι => t < S.card), ε ^ S.card := by
          simp only [not_le]
          refine Finset.sum_le_sum fun S _ => ?_
          refine (diamondNorm_piMap_ite_le (fun i => (K i).map - LinearMap.id) S).trans ?_
          rw [← Finset.prod_const]
          exact Finset.prod_le_prod₀ (fun i _ => diamondNorm_nonneg _) fun i _ => hε i
      _ = ∑ j ∈ Finset.Ico (t + 1) (Fintype.card ι + 1),
            ((Fintype.card ι).choose j : ℝ) * ε ^ j := sum_filter_card_gt_pow ι t ε
      _ ≤ δ := sum_choose_mul_pow_le _ _ hε0 hεt
  -- the part with at most `t` deviations is corrected up to a scalar (eq. (2.49))
  have hFmem : F ∈ correctedMaps V D :=
    Submodule.sum_mem _ fun S hS => piMap_deviation_mem_correctedMaps hD K
      (Finset.mem_filter.mp hS).2
  obtain ⟨c, hc⟩ := hFmem
  set Vm := (KrausFamily.single V).map
  have hVm : (KrausFamily.single V).IsTP := by
    change (KrausFamily.single V).effect = 1
    rw [KrausFamily.effect_single, hV]
  have hDFV : D.map ∘ₗ F ∘ₗ Vm = c • LinearMap.id :=
    LinearMap.ext fun ρ => by simp [Vm, KrausFamily.map_single, hc]
  have hsplit : D.map ∘ₗ (ManyBody.prodFamily K).map ∘ₗ Vm - LinearMap.id =
      (c - 1) • LinearMap.id + D.map ∘ₗ G ∘ₗ Vm := by
    rw [hEFG, LinearMap.add_comp, LinearMap.comp_add, hDFV, sub_smul, one_smul]
    abel
  have hDGV : diamondNorm (D.map ∘ₗ G ∘ₗ Vm) ≤ δ := by
    refine (diamondNorm_comp_le _ _).trans ?_
    refine (mul_le_mul (diamondNorm_map_le_one hD.isTP) (diamondNorm_comp_le _ _)
      (diamondNorm_nonneg _) zero_le_one).trans ?_
    rw [one_mul]
    exact (mul_le_mul hGle (diamondNorm_map_le_one hVm) (diamondNorm_nonneg _) hδ0).trans_eq
      (mul_one δ)
  rcases isEmpty_or_nonempty k with hk | hk
  · have h0 : D.map ∘ₗ (ManyBody.prodFamily K).map ∘ₗ Vm - LinearMap.id = 0 :=
      LinearMap.ext fun ρ => Subsingleton.elim _ _
    rw [h0, diamondNorm_zero]
    positivity
  -- `|1 - c| ≤ δ` from the trace (replacing eq. (2.53))
  have hc1 : ‖c - 1‖ ≤ δ := by
    obtain ⟨a⟩ := hk
    set ρ : Matrix k k ℂ := single a a 1
    have hρ1 : rectangularTraceNorm ρ = 1 := rectangularTraceNorm_single_one_eq_one a a
    have htrρ : ρ.trace = 1 := by simp [ρ]
    have htr : (D.map ((ManyBody.prodFamily K).map (Vm ρ))).trace = 1 := by
      rw [KrausFamily.trace_map hD.isTP, KrausFamily.trace_map (KrausFamily.IsTP.prodFamily hK),
        KrausFamily.trace_map hVm, htrρ]
    have hsum : D.map ((ManyBody.prodFamily K).map (Vm ρ)) = c • ρ + (D.map ∘ₗ G ∘ₗ Vm) ρ := by
      have h := congrArg (fun L => L ρ) hsplit
      simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
        LinearMap.id_apply, LinearMap.comp_apply] at h
      rw [sub_smul, one_smul] at h
      simp only [LinearMap.comp_apply]
      linear_combination (norm := skip) h
      abel_nf
    have htrG : ((D.map ∘ₗ G ∘ₗ Vm) ρ).trace = 1 - c := by
      have h := congrArg Matrix.trace hsum
      rw [htr, trace_add, trace_smul, htrρ, smul_eq_mul, mul_one] at h
      linear_combination -h
    calc ‖c - 1‖ = ‖((D.map ∘ₗ G ∘ₗ Vm) ρ).trace‖ := by rw [htrG, norm_sub_rev]
      _ ≤ rectangularTraceNorm ((D.map ∘ₗ G ∘ₗ Vm) ρ) := norm_trace_le_rectangularTraceNorm _
      _ ≤ diamondNorm (D.map ∘ₗ G ∘ₗ Vm) * rectangularTraceNorm ρ :=
          rectangularTraceNorm_map_le _ _
      _ ≤ δ := by rw [hρ1, mul_one]; exact hDGV
  rw [hsplit]
  refine (diamondNorm_add_le _ _).trans ?_
  rw [diamondNorm_smul]
  have := diamondNorm_id_le (k := k)
  nlinarith [norm_nonneg (c - 1)]

end Theorem26

/-! ### Frobenius bounds -/

section Frobenius

variable {m n : Type*} [Fintype m] [Fintype n]

/-- `∑ᵢ |(A x)ᵢ|² ≤ (∑ᵢⱼ |Aᵢⱼ|²) ∑ⱼ |xⱼ|²` (Cauchy-Schwarz in each row). -/
theorem sum_norm_sq_mulVec_le_frobenius (A : Matrix m n ℂ) (x : n → ℂ) :
    ∑ i, ‖(A *ᵥ x) i‖ ^ 2 ≤ (∑ i, ∑ j, ‖A i j‖ ^ 2) * ∑ j, ‖x j‖ ^ 2 := by
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 : ‖(A *ᵥ x) i‖ ≤ ∑ j, ‖A i j‖ * ‖x j‖ := by
    simp only [Matrix.mulVec, dotProduct]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => (norm_mul _ _).le)
  calc ‖(A *ᵥ x) i‖ ^ 2 ≤ (∑ j, ‖A i j‖ * ‖x j‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ (∑ j, ‖A i j‖ ^ 2) * ∑ j, ‖x j‖ ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq _ _ _

/-- The operator norm is at most the Frobenius norm. -/
theorem l2_opNorm_le_sqrt_sum_norm_sq [DecidableEq n] (A : Matrix m n ℂ) :
    ‖A‖ ≤ √(∑ i, ∑ j, ‖A i j‖ ^ 2) := by
  refine l2_opNorm_le_of_sum_norm_sq_le A (Real.sqrt_nonneg _) fun x => ?_
  rw [Real.sq_sqrt (by positivity)]
  exact sum_norm_sq_mulVec_le_frobenius A x

theorem sq_l2_opNorm_le_sum_norm_sq [DecidableEq n] (A : Matrix m n ℂ) :
    ‖A‖ ^ 2 ≤ ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
  have h := l2_opNorm_le_sqrt_sum_norm_sq A
  calc ‖A‖ ^ 2 ≤ (√(∑ i, ∑ j, ‖A i j‖ ^ 2)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = _ := Real.sq_sqrt (by positivity)

/-- `∑ᵢ |(X x)ᵢ|² ≤ ‖X‖₁² ∑ⱼ |xⱼ|²`. -/
theorem sum_norm_sq_mulVec_le_traceNorm [DecidableEq n] (X : Matrix n n ℂ) (x : n → ℂ) :
    ∑ i, ‖(X *ᵥ x) i‖ ^ 2 ≤ rectangularTraceNorm X ^ 2 * ∑ j, ‖x j‖ ^ 2 := by
  refine (sum_norm_sq_mulVec_le_frobenius X x).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [Finset.sum_comm]
  exact Matrix.sum_norm_sq_le_rectangularTraceNorm_sq X

/-- `∑ᵢ |vᵢ|² = Re (v† v)`. -/
theorem sum_norm_sq_eq_re_dotProduct (v : n → ℂ) :
    ∑ i, ‖v i‖ ^ 2 = (star v ⬝ᵥ v).re := by
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [Complex.mul_re]

theorem star_dotProduct_self_eq (v : n → ℂ) :
    star v ⬝ᵥ v = ((∑ i, ‖v i‖ ^ 2 : ℝ) : ℂ) := by
  apply Complex.ext
  · rw [Complex.ofReal_re, sum_norm_sq_eq_re_dotProduct]
  · simp only [dotProduct, Pi.star_apply, Complex.im_sum, Complex.ofReal_im]
    refine Finset.sum_eq_zero fun i _ => ?_
    simp [Complex.mul_im]
    ring

/-- Cauchy-Schwarz for `v† u`. -/
theorem norm_star_dotProduct_le (v u : n → ℂ) :
    ‖star v ⬝ᵥ u‖ ^ 2 ≤ (∑ i, ‖v i‖ ^ 2) * ∑ i, ‖u i‖ ^ 2 := by
  have h1 : ‖star v ⬝ᵥ u‖ ≤ ∑ i, ‖v i‖ * ‖u i‖ := by
    simp only [dotProduct, Pi.star_apply]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => by simp)
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)

end Frobenius

/-! ### The Choi state and Kraus operators from its decompositions -/

section Choi

variable {k : Type} [Fintype k] [DecidableEq k]

/-- The normalized maximally entangled vector `|Φ⁺⟩ = D^{-1/2} ∑_a |a a⟩` of the system and a
copy of it. -/
noncomputable def maxEntVec (k : Type) [Fintype k] [DecidableEq k] : k × k → ℂ :=
  fun p => if p.1 = p.2 then (((√(Fintype.card k : ℝ))⁻¹ : ℝ) : ℂ) else 0

/-- The projector `|Φ⁺⟩⟨Φ⁺|`. -/
noncomputable def maxEntProj (k : Type) [Fintype k] [DecidableEq k] :
    Matrix (k × k) (k × k) ℂ :=
  vecMulVec (maxEntVec k) (star (maxEntVec k))

/-- The Choi state `(Φ ⊗ id)(|Φ⁺⟩⟨Φ⁺|)` of a map `Φ` (Gottesman, proof of Lemma 1.3; the map
acts here on the first factor). -/
noncomputable def choiState (Φ : Matrix k k ℂ →ₗ[ℂ] Matrix k k ℂ) : Matrix (k × k) (k × k) ℂ :=
  blockExt Φ k (maxEntProj k)

/-- The Kraus operator `A_v |a⟩ = √D (I ⊗ ⟨a|) |v⟩` of a vector `v` of the Choi state
(Gottesman, eq. (1.52)). -/
noncomputable def krausOfVec (v : k × k → ℂ) : Matrix k k ℂ :=
  Matrix.of fun c r => ((√(Fintype.card k : ℝ) : ℝ) : ℂ) * v (c, r)

theorem sum_norm_sq_maxEntVec [Nonempty k] : ∑ p, ‖maxEntVec k p‖ ^ 2 = 1 := by
  have hD : (0 : ℝ) < Fintype.card k := Nat.cast_pos.mpr Fintype.card_pos
  have h : ∀ a b : k, ‖maxEntVec k (a, b)‖ ^ 2 = if a = b then (Fintype.card k : ℝ)⁻¹ else 0 := by
    intro a b
    by_cases hab : a = b
    · simp [maxEntVec, hab, inv_pow, Real.sq_sqrt hD.le]
    · simp [maxEntVec, hab]
  rw [Fintype.sum_prod_type]
  simp only [h, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  field_simp

theorem star_maxEntVec_dotProduct [Nonempty k] : star (maxEntVec k) ⬝ᵥ maxEntVec k = 1 := by
  rw [star_dotProduct_self_eq, sum_norm_sq_maxEntVec, Complex.ofReal_one]

theorem blk_maxEntProj (r r' : k) :
    blk (maxEntProj k) r r' = ((Fintype.card k : ℂ)⁻¹) • single r r' 1 := by
  ext a b
  simp only [blk, maxEntProj, maxEntVec, Matrix.of_apply, vecMulVec_apply, Pi.star_apply,
    Matrix.smul_apply, single_apply, smul_eq_mul]
  by_cases ha : a = r
  · subst ha
    by_cases hb : b = r'
    · subst hb
      simp only [and_self, ite_true, Complex.star_def, Complex.conj_ofReal, mul_one]
      rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _),
        Complex.ofReal_inv, Complex.ofReal_natCast]
    · simp [hb, Ne.symm hb]
  · simp [ha, Ne.symm ha]

/-- The matrix units are recovered from the Choi state: `Φ(E_{rr'})_{cd} = D C_{(c,r),(d,r')}`. -/
theorem map_single_apply_eq_choiState [Nonempty k] (Φ : Matrix k k ℂ →ₗ[ℂ] Matrix k k ℂ)
    (r r' c d : k) :
    Φ (single r r' 1) c d = (Fintype.card k : ℂ) * choiState Φ (c, r) (d, r') := by
  have hD : (Fintype.card k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [choiState, blockExt_apply, blk_maxEntProj, map_smul, Matrix.smul_apply, smul_eq_mul,
    ← mul_assoc, mul_inv_cancel₀ hD, one_mul]

theorem mul_single_mul_conjTranspose_apply (A B : Matrix k k ℂ) (r r' c d : k) :
    (A * (single r r' 1 : Matrix k k ℂ) * Bᴴ) c d = A c r * star (B d r') := by
  simp [Matrix.mul_apply, single_apply, Finset.sum_ite_eq, ite_and]

/-- **Kraus operators from a decomposition of the Choi state** (Gottesman, eq. (1.52)): if
`C_Φ = ∑ⱼ |vⱼ⟩⟨vⱼ|`, then `Φ(ρ) = ∑ⱼ Aⱼ ρ Aⱼᴴ` with `Aⱼ = krausOfVec vⱼ`. -/
theorem map_eq_sum_of_choiState_eq [Nonempty k] (Φ : Matrix k k ℂ →ₗ[ℂ] Matrix k k ℂ)
    {J : Type*} [Fintype J] (v : J → k × k → ℂ)
    (h : choiState Φ = ∑ j, vecMulVec (v j) (star (v j))) :
    Φ = ∑ j, sandwich (krausOfVec (v j)) (krausOfVec (v j)) := by
  refine linearMap_ext_single fun r r' => ?_
  ext c d
  rw [map_single_apply_eq_choiState, h]
  simp only [LinearMap.sum_apply, sandwich_apply, Matrix.sum_apply,
    mul_single_mul_conjTranspose_apply, krausOfVec, Matrix.of_apply, vecMulVec_apply,
    Pi.star_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hD : ((√(Fintype.card k : ℝ) : ℝ) : ℂ) * ((√(Fintype.card k : ℝ) : ℝ) : ℂ) =
      (Fintype.card k : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
  simp only [star_mul', Complex.star_def, Complex.conj_ofReal]
  rw [← hD]
  ring

omit [DecidableEq k] in
theorem krausOfVec_add (v u : k × k → ℂ) : krausOfVec (v + u) = krausOfVec v + krausOfVec u := by
  ext c r
  simp [krausOfVec, mul_add]

omit [DecidableEq k] in
theorem krausOfVec_smul (a : ℂ) (v : k × k → ℂ) : krausOfVec (a • v) = a • krausOfVec v := by
  ext c r
  simp [krausOfVec]
  ring

theorem krausOfVec_maxEntVec [Nonempty k] : krausOfVec (maxEntVec k) = 1 := by
  have hD : (0 : ℝ) < Fintype.card k := Nat.cast_pos.mpr Fintype.card_pos
  ext c r
  simp only [krausOfVec, maxEntVec, Matrix.of_apply, Matrix.one_apply, mul_ite, mul_zero]
  split_ifs
  · rw [← Complex.ofReal_mul, mul_inv_cancel₀ (Real.sqrt_pos.mpr hD).ne', Complex.ofReal_one]
  · rfl

/-- `‖A_v‖² ≤ D ∑ |v|²`. -/
theorem sq_l2_opNorm_krausOfVec_le (v : k × k → ℂ) :
    ‖krausOfVec v‖ ^ 2 ≤ Fintype.card k * ∑ p, ‖v p‖ ^ 2 := by
  refine (sq_l2_opNorm_le_sum_norm_sq _).trans_eq ?_
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [krausOfVec, Matrix.of_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]

end Choi

/-! ### A rank-one plus Gram splitting of a positive matrix -/

section Splitting

open scoped ComplexOrder MatrixOrder

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
/-- A positive semidefinite `C` with `f = ⟨w, C w⟩ > 0` splits as
`C = f⁻¹ |C w⟩⟨C w| + Gᴴ G`: the part of `C` along `C w`, and a positive remainder. -/
theorem exists_eq_rankOne_add_gram {C : Matrix n n ℂ} (hC : C.PosSemidef) (w : n → ℂ)
    (hf : 0 < (star w ⬝ᵥ (C *ᵥ w)).re) :
    ∃ G : Matrix n n ℂ, C = (((star w ⬝ᵥ (C *ᵥ w)).re)⁻¹ : ℂ) •
      vecMulVec (C *ᵥ w) (star (C *ᵥ w)) + Gᴴ * G := by
  classical
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hC.nonneg
  rw [star_eq_conjTranspose] at hB
  set f := (star w ⬝ᵥ (C *ᵥ w)).re with hfdef
  obtain ⟨b, hb⟩ : ∃ b, b = B *ᵥ w := ⟨_, rfl⟩
  have hbb : star b ⬝ᵥ b = (f : ℂ) := by
    have h1 : star w ⬝ᵥ (C *ᵥ w) = star b ⬝ᵥ b := by
      rw [hB, hb, ← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec]
    have h3 : star b ⬝ᵥ b = ((star b ⬝ᵥ b).re : ℂ) := by
      rw [star_dotProduct_self_eq, Complex.ofReal_re]
    rw [hfdef, h1]
    exact h3
  have hu : C *ᵥ w = Bᴴ *ᵥ b := by rw [hB, hb, mulVec_mulVec]
  set Q : Matrix n n ℂ := (f⁻¹ : ℂ) • vecMulVec b (star b) with hQ
  have hfC : (f : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hf.ne'
  have hQH : Qᴴ = Q := by
    rw [hQ, conjTranspose_smul, conjTranspose_vecMulVec, star_star]
    simp [← Complex.ofReal_inv]
  have hQQ : Q * Q = Q := by
    rw [hQ, Matrix.smul_mul, Matrix.mul_smul, vecMulVec_mul_vecMulVec, hbb, smul_smul]
    ext i j
    simp only [Matrix.smul_apply, vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
  refine ⟨B - Q * B, ?_⟩
  have hG : (B - Q * B)ᴴ * (B - Q * B) = Bᴴ * B - Bᴴ * Q * B := by
    rw [conjTranspose_sub, conjTranspose_mul, hQH]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Q Q B, hQQ]
    abel
  have hBQB : Bᴴ * Q * B = (f⁻¹ : ℂ) • vecMulVec (C *ᵥ w) (star (C *ᵥ w)) := by
    rw [hQ, Matrix.mul_smul, Matrix.smul_mul, mul_vecMulVec, vecMulVec_mul, hu, star_mulVec,
      conjTranspose_conjTranspose]
  rw [hG, hBQB, ← hB]
  abel

end Splitting

/-! ### Lemma 1.3: channels close to the identity -/

section Lemma13

open scoped ComplexOrder MatrixOrder

variable {k : Type} [Fintype k] [DecidableEq k]

theorem maxEntProj_mul_self [Nonempty k] : maxEntProj k * maxEntProj k = maxEntProj k := by
  rw [maxEntProj, vecMulVec_mul_vecMulVec, star_maxEntVec_dotProduct, one_smul]

theorem trace_maxEntProj [Nonempty k] : (maxEntProj k).trace = 1 := by
  rw [maxEntProj, trace_vecMulVec, dotProduct_comm, star_maxEntVec_dotProduct]

theorem posSemidef_maxEntProj : (maxEntProj k).PosSemidef :=
  posSemidef_vecMulVec_self_star _

theorem isStarProjection_maxEntProj [Nonempty k] : IsStarProjection (maxEntProj k) :=
  ⟨maxEntProj_mul_self, posSemidef_maxEntProj.isHermitian⟩

theorem maxEntProj_mulVec [Nonempty k] : maxEntProj k *ᵥ maxEntVec k = maxEntVec k := by
  rw [maxEntProj, vecMulVec_mulVec, star_maxEntVec_dotProduct]
  simp

theorem rectangularTraceNorm_maxEntProj [Nonempty k] :
    rectangularTraceNorm (maxEntProj k) = 1 := by
  rw [rectangularTraceNorm_eq_re_trace_of_posSemidef posSemidef_maxEntProj, trace_maxEntProj,
    Complex.one_re]

theorem trace_maxEntProj_mul (C : Matrix (k × k) (k × k) ℂ) :
    (maxEntProj k * C).trace = star (maxEntVec k) ⬝ᵥ (C *ᵥ maxEntVec k) := by
  rw [maxEntProj, vecMulVec_mul, trace_vecMulVec, dotProduct_comm, ← dotProduct_mulVec]

theorem posSemidef_choiState (E : KrausFamily k k) : (choiState E.map).PosSemidef :=
  posSemidef_blockExt E posSemidef_maxEntProj

theorem trace_choiState [Nonempty k] {E : KrausFamily k k} (hE : E.IsTP) :
    (choiState E.map).trace = 1 := by
  rw [choiState, trace_blockExt]
  simp only [KrausFamily.trace_map hE]
  rw [← trace_eq_sum_blk, trace_maxEntProj]

/-- Gottesman, eq. (1.35): `‖C_E - |Φ⁺⟩⟨Φ⁺|‖₁ ≤ ‖E - I‖_◇`. -/
theorem rectangularTraceNorm_choiState_sub_le [Nonempty k]
    (Φ : Matrix k k ℂ →ₗ[ℂ] Matrix k k ℂ) :
    rectangularTraceNorm (choiState Φ - maxEntProj k) ≤ diamondNorm (Φ - LinearMap.id) := by
  have h : choiState Φ - maxEntProj k = blockExt (Φ - LinearMap.id) k (maxEntProj k) := by
    rw [blockExt_sub_map, blockExt_id]
    rfl
  rw [h]
  simpa [rectangularTraceNorm_maxEntProj] using
    rectangularTraceNorm_blockExt_self_le (Φ - LinearMap.id) (maxEntProj k)

/-- Gottesman, eq. (1.36): the fidelity of the Choi state with `|Φ⁺⟩` is at least
`1 - ‖C_E - |Φ⁺⟩⟨Φ⁺|‖₁ / 2`. -/
theorem one_sub_fidelity_le [Nonempty k] {E : KrausFamily k k} (hE : E.IsTP) :
    1 - (star (maxEntVec k) ⬝ᵥ (choiState E.map *ᵥ maxEntVec k)).re ≤
      rectangularTraceNorm (choiState E.map - maxEntProj k) / 2 := by
  have hP := isStarProjection_maxEntProj (k := k)
  have h := re_trace_mul_sub_le_traceDistance (ρ := maxEntProj k) (σ := choiState E.map)
    (Q := maxEntProj k) posSemidef_maxEntProj.isHermitian (posSemidef_choiState E).isHermitian
    (by rw [trace_maxEntProj, trace_choiState hE]) hP.nonneg hP.le_one
  rw [maxEntProj_mul_self, trace_maxEntProj, trace_maxEntProj_mul, Complex.one_re,
    traceDistance_comm, traceDistance, ← rectangularTraceNorm_eq_re_trace_abs] at h
  exact h

/-- The fidelity of the Choi state of a channel with `|Φ⁺⟩` is at most one. -/
theorem fidelity_le_one [Nonempty k] {E : KrausFamily k k} (hE : E.IsTP) :
    (star (maxEntVec k) ⬝ᵥ (choiState E.map *ᵥ maxEntVec k)).re ≤ 1 := by
  have hP := isStarProjection_maxEntProj (k := k)
  have h1 : (1 - maxEntProj k).PosSemidef := nonneg_iff_posSemidef.mp hP.one_sub_nonneg
  have h2 := h1.re_trace_mul_nonneg (posSemidef_choiState E)
  rw [Matrix.sub_mul, Matrix.one_mul, trace_sub, Complex.sub_re, trace_choiState hE,
    trace_maxEntProj_mul, Complex.one_re] at h2
  linarith

/-- `0 ≤ 1/√f - 1 ≤ x` for `1 - x ≤ f ≤ 1` and `0 ≤ x ≤ 1/2`. -/
theorem inv_sqrt_sub_one_le {f x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) (hf : 1 - x ≤ f)
    (hf1 : f ≤ 1) : 0 ≤ (√f)⁻¹ - 1 ∧ (√f)⁻¹ - 1 ≤ x := by
  have hfpos : 0 < f := by linarith
  have hs : 0 < √f := Real.sqrt_pos.mpr hfpos
  have hs1 : √f ≤ 1 := Real.sqrt_le_one.mpr hf1
  constructor
  · rw [sub_nonneg, one_le_inv₀ hs]
    exact hs1
  · rw [sub_le_iff_le_add, add_comm, inv_le_iff_one_le_mul₀ hs]
    have h1 : 1 ≤ (1 + x) ^ 2 * f := by
      have h3 : (1 + x) ^ 2 * (1 - x) ≤ (1 + x) ^ 2 * f :=
        mul_le_mul_of_nonneg_left hf (sq_nonneg _)
      nlinarith [mul_nonneg hx0 (show 0 ≤ 1 - x - x ^ 2 by nlinarith)]
    have h2 : (1 + x) * √f = √((1 + x) ^ 2 * f) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by linarith)]
    rw [h2]
    exact Real.one_le_sqrt.mpr h1

/-- **Gottesman, Lemma 1.3, sharp form.** A channel `E` on a `D`-dimensional system with
`‖E - I‖_◇ ≤ ε ≤ 1` has a Kraus representation `E(ρ) = A₀ ρ A₀ᴴ + ∑ⱼ Aⱼ ρ Aⱼᴴ` with
`‖A₀ - I‖ ≤ √D ε / √(1 - ε/2) + ε/2` and `∑ⱼ ‖Aⱼ‖² ≤ D ε / 2` (operator norms).

The proof replaces the eigendecomposition of the book's proof by a splitting of the Choi state
`C` along `C |Φ⁺⟩`: `C = f⁻¹ |C Φ⁺⟩⟨C Φ⁺| + Gᴴ G` with `f = ⟨Φ⁺|C|Φ⁺⟩ ≥ 1 - ε/2`
(eq. (1.36)). The first part gives `A₀`, the rows of `G` the other Kraus operators, whose
weights add up to `tr Gᴴ G ≤ 1 - f`. -/
theorem exists_kraus_near_id [Nonempty k] {E : KrausFamily k k} (hE : E.IsTP) {ε : ℝ}
    (hε1 : ε ≤ 1) (hε : diamondNorm (E.map - LinearMap.id) ≤ ε) :
    ∃ (A₀ : Matrix k k ℂ) (A : k × k → Matrix k k ℂ),
      (∀ ρ, E.map ρ = A₀ * ρ * A₀ᴴ + ∑ j, A j * ρ * (A j)ᴴ) ∧
      ‖A₀ - 1‖ ≤ (√(1 - ε / 2))⁻¹ * (√(Fintype.card k : ℝ) * ε) + ε / 2 ∧
      ∑ j, ‖A j‖ ^ 2 ≤ Fintype.card k * (ε / 2) := by
  have hD : (0 : ℝ) < Fintype.card k := Nat.cast_pos.mpr Fintype.card_pos
  have hε0 : 0 ≤ ε := (diamondNorm_nonneg _).trans hε
  have hCP := (rectangularTraceNorm_choiState_sub_le E.map).trans hε
  have hf1 := one_sub_fidelity_le hE
  have hfle := fidelity_le_one hE
  have hCpsd := posSemidef_choiState E
  have hCtr := trace_choiState hE
  have hmapC := map_eq_sum_of_choiState_eq E.map (J := Option (k × k))
  have hw2 : ∑ p, ‖maxEntVec k p‖ ^ 2 = 1 := sum_norm_sq_maxEntVec
  have hPw := maxEntProj_mulVec (k := k)
  generalize choiState E.map = C at hCP hf1 hfle hCpsd hCtr hmapC
  obtain ⟨f, hf⟩ : ∃ f, (star (maxEntVec k) ⬝ᵥ (C *ᵥ maxEntVec k)).re = f := ⟨_, rfl⟩
  rw [hf] at hf1 hfle
  have hf1' : 1 - ε / 2 ≤ f := by linarith
  have hfpos : 0 < f := by linarith
  obtain ⟨G, hG⟩ := exists_eq_rankOne_add_gram hCpsd (maxEntVec k) (hf ▸ hfpos)
  obtain ⟨u, hu⟩ : ∃ u, C *ᵥ maxEntVec k = u := ⟨_, rfl⟩
  rw [hf, hu] at hG
  rw [hu] at hf
  set c : ℝ := (√f)⁻¹ with hc
  have hcc : (c : ℂ) * c = (f : ℂ)⁻¹ := by
    rw [hc, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hfpos.le, Complex.ofReal_inv]
  set v₀ : k × k → ℂ := (c : ℂ) • u with hv₀
  have hdecomp : C = ∑ o : Option (k × k), vecMulVec (Option.elim o v₀ fun j => star (G j))
      (star (Option.elim o v₀ fun j => star (G j))) := by
    rw [Fintype.sum_option]
    simp only [Option.elim]
    rw [hG]
    congr 1
    · ext x y
      simp only [hv₀, Matrix.smul_apply, vecMulVec_apply, Pi.smul_apply, Pi.star_apply,
        smul_eq_mul, star_mul', Complex.star_def, Complex.conj_ofReal]
      rw [← hcc]
      ring
    · ext x y
      simp [Matrix.mul_apply, Matrix.sum_apply, vecMulVec_apply]
  have hmap := hmapC _ hdecomp
  refine ⟨krausOfVec v₀, fun j => krausOfVec (star (G j)), fun ρ => ?_, ?_, ?_⟩
  · have h := congrArg (fun L => L ρ) hmap
    simpa [Fintype.sum_option, LinearMap.sum_apply] using h
  · -- the operator `A₀` is close to the identity
    set d := (C - maxEntProj k) *ᵥ maxEntVec k with hd
    have hud : u = d + maxEntVec k := by
      rw [hd, sub_mulVec, hPw, hu]
      abel
    have hA0 : krausOfVec v₀ - 1 =
        (c : ℂ) • krausOfVec d + ((c - 1 : ℝ) : ℂ) • (1 : Matrix k k ℂ) := by
      rw [hv₀, krausOfVec_smul, hud, krausOfVec_add, krausOfVec_maxEntVec, smul_add,
        Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
      abel
    have hd2 : ‖krausOfVec d‖ ≤ √(Fintype.card k : ℝ) * ε := by
      have h1 := sq_l2_opNorm_krausOfVec_le d
      have h2 := sum_norm_sq_mulVec_le_traceNorm (C - maxEntProj k) (maxEntVec k)
      rw [hw2, mul_one, ← hd] at h2
      have h3 : rectangularTraceNorm (C - maxEntProj k) ^ 2 ≤ ε ^ 2 :=
        pow_le_pow_left₀ (rectangularTraceNorm_nonneg _) hCP 2
      rw [← Real.sqrt_sq hε0, ← Real.sqrt_mul hD.le]
      refine Real.le_sqrt_of_sq_le ?_
      calc ‖krausOfVec d‖ ^ 2 ≤ Fintype.card k * ∑ p, ‖d p‖ ^ 2 := h1
        _ ≤ Fintype.card k * ε ^ 2 := mul_le_mul_of_nonneg_left (h2.trans h3) hD.le
    obtain ⟨hc0, hc1⟩ := inv_sqrt_sub_one_le (x := ε / 2) (by linarith) (by linarith) hf1' hfle
    have hcle : c ≤ (√(1 - ε / 2))⁻¹ :=
      inv_anti₀ (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_le_sqrt hf1')
    have hcpos : 0 ≤ c := by positivity
    rw [hA0]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg hcpos, abs_of_nonneg hc0]
    have h1 : ‖(1 : Matrix k k ℂ)‖ ≤ 1 := l2_opNorm_one_le
    have h2 : c * ‖krausOfVec d‖ ≤ (√(1 - ε / 2))⁻¹ * (√(Fintype.card k : ℝ) * ε) :=
      mul_le_mul hcle hd2 (norm_nonneg _) (by positivity)
    have h3 : (c - 1) * ‖(1 : Matrix k k ℂ)‖ ≤ ε / 2 :=
      (mul_le_of_le_one_right hc0 h1).trans hc1
    linarith
  · -- the other Kraus operators are small
    have hsum : ∑ j, ‖krausOfVec (star (G j))‖ ^ 2 ≤
        Fintype.card k * (Gᴴ * G).trace.re := by
      have hG2 : (Gᴴ * G).trace.re = ∑ j, ∑ x, ‖G j x‖ ^ 2 :=
        (sum_norm_sq_eq_re_trace G).symm.trans ((Fintype.sum_prod_type _).trans Finset.sum_comm)
      rw [hG2, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => (sq_l2_opNorm_krausOfVec_le _).trans_eq ?_
      simp
    have htrG : (Gᴴ * G).trace.re = 1 - f⁻¹ * ∑ p, ‖u p‖ ^ 2 := by
      have h := congrArg (fun M => (Matrix.trace M).re) hG
      simp only [hCtr, trace_add, trace_smul, trace_vecMulVec, dotProduct_comm u,
        star_dotProduct_self_eq, smul_eq_mul, Complex.add_re, Complex.one_re] at h
      rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re] at h
      linarith
    have hCS : f ^ 2 ≤ ∑ p, ‖u p‖ ^ 2 := by
      have h := norm_star_dotProduct_le (maxEntVec k) u
      rw [hw2, one_mul] at h
      have h' : f ≤ ‖star (maxEntVec k) ⬝ᵥ u‖ := hf ▸ Complex.re_le_norm _
      exact (pow_le_pow_left₀ hfpos.le h' 2).trans h
    have hfS : f ≤ f⁻¹ * ∑ p, ‖u p‖ ^ 2 := by
      rw [le_inv_mul_iff₀ hfpos]
      nlinarith
    refine hsum.trans ?_
    rw [htrG]
    exact mul_le_mul_of_nonneg_left (by linarith) hD.le

/-- **Gottesman, Lemma 1.3** (as stated in the book): a channel `E` on a `D`-dimensional system
with `‖E - I‖_◇ < ε ≤ 1/3` has a Kraus representation `E(ρ) = A₀ ρ A₀ᴴ + ∑ⱼ Aⱼ ρ Aⱼᴴ` with
`‖A₀ - I‖ < √(2D) (ε + ε²) + (ε/2 + ε²)` and `∑ⱼ ‖Aⱼ‖² < D ε (1/2 + ε)`. It follows from the
sharper `exists_kraus_near_id`. -/
theorem lemma_1_3 [Nonempty k] {E : KrausFamily k k} (hE : E.IsTP) {ε : ℝ} (hε13 : ε ≤ 1 / 3)
    (hε : diamondNorm (E.map - LinearMap.id) < ε) :
    ∃ (A₀ : Matrix k k ℂ) (A : k × k → Matrix k k ℂ),
      (∀ ρ, E.map ρ = A₀ * ρ * A₀ᴴ + ∑ j, A j * ρ * (A j)ᴴ) ∧
      ‖A₀ - 1‖ < √(2 * Fintype.card k) * (ε + ε ^ 2) + (ε / 2 + ε ^ 2) ∧
      ∑ j, ‖A j‖ ^ 2 < Fintype.card k * ε * (1 / 2 + ε) := by
  have hD : (0 : ℝ) < Fintype.card k := Nat.cast_pos.mpr Fintype.card_pos
  have hεpos : 0 < ε := (diamondNorm_nonneg _).trans_lt hε
  obtain ⟨A₀, A, hmap, h0, h1⟩ := exists_kraus_near_id hE (by linarith) hε.le
  refine ⟨A₀, A, hmap, h0.trans_lt ?_, h1.trans_lt ?_⟩
  · have hs : (√(1 - ε / 2))⁻¹ ≤ √2 := by
      rw [inv_le_comm₀ (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_pos.mpr two_pos),
        ← Real.sqrt_inv]
      exact Real.sqrt_le_sqrt (by linarith)
    have h2 : (√(1 - ε / 2))⁻¹ * (√(Fintype.card k : ℝ) * ε) ≤
        √(2 * Fintype.card k) * (ε + ε ^ 2) := by
      rw [Real.sqrt_mul zero_le_two, mul_assoc]
      exact mul_le_mul hs (mul_le_mul_of_nonneg_left (by nlinarith) (Real.sqrt_nonneg _))
        (by positivity) (Real.sqrt_nonneg _)
    nlinarith
  · have := mul_pos hD (mul_pos hεpos hεpos)
    nlinarith

/-- An operator of a Kraus representation of a channel is a contraction. -/
theorem l2_opNorm_le_one_of_map_eq {E : KrausFamily k k} (hE : E.IsTP) {A₀ : Matrix k k ℂ}
    {J : Type*} [Fintype J] {A : J → Matrix k k ℂ}
    (hmap : ∀ ρ, E.map ρ = A₀ * ρ * A₀ᴴ + ∑ j, A j * ρ * (A j)ᴴ) : ‖A₀‖ ≤ 1 := by
  have htr : ∀ (B : Matrix k k ℂ) (x : k → ℂ),
      (B * vecMulVec x (star x) * Bᴴ).trace = ((∑ i, ‖(B *ᵥ x) i‖ ^ 2 : ℝ) : ℂ) := by
    intro B x
    rw [mul_vecMulVec, vecMulVec_mul, ← star_mulVec, trace_vecMulVec, dotProduct_comm,
      star_dotProduct_self_eq]
  refine l2_opNorm_le_of_sum_norm_sq_le A₀ zero_le_one fun x => ?_
  have h := congrArg (fun M => (Matrix.trace M).re) (hmap (vecMulVec x (star x)))
  simp only [KrausFamily.trace_map hE, trace_add, trace_sum, htr, Complex.add_re,
    Complex.ofReal_re, Complex.re_sum] at h
  rw [trace_vecMulVec, dotProduct_comm, star_dotProduct_self_eq, Complex.ofReal_re] at h
  have hnn : 0 ≤ ∑ j, ∑ i, ‖(A j *ᵥ x) i‖ ^ 2 := by positivity
  rw [one_pow, one_mul]
  linarith

end Lemma13

/-! ### Theorem 1.1: independent noise is close to a `t`-site error map -/

section Theorem11

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type} [∀ i, Fintype (X i)]
  [∀ i, DecidableEq (X i)]

/-- Pairs of disjoint sets of sites with more than `t` sites in all, counted with weights
`b^{|S|} a^{|T|}`: `∑_{S ∩ T = ∅, |S| + |T| > t} b^{|S|} a^{|T|} = ∑_{|U| > t} (a + b)^{|U|}`. -/
theorem sum_disjoint_pairs_eq (t : ℕ) (a b : ℝ) :
    ∑ S : Finset ι, b ^ S.card * ∑ T ∈ Finset.univ.filter
      (fun T : Finset ι => Disjoint S T ∧ t < S.card + T.card), a ^ T.card =
    ∑ U ∈ Finset.univ.filter (fun U : Finset ι => t < U.card), (a + b) ^ U.card := by
  have hU : ∀ U : Finset ι, (a + b) ^ U.card =
      ∑ S ∈ U.powerset, b ^ S.card * a ^ (U.card - S.card) := fun U => by
    rw [Finset.sum_pow_mul_eq_add_pow, add_comm]
  simp_rw [hU]
  rw [Finset.sum_comm' (t' := Finset.univ)
    (s' := fun S => Finset.univ.filter (fun U : Finset ι => S ⊆ U ∧ t < U.card))
    (fun U S => by simp [and_comm])]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_nbij' (fun T => S ∪ T) (fun U => U \ S) ?_ ?_ ?_ ?_ ?_
  · intro T hT
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT ⊢
    exact ⟨Finset.subset_union_left, by rw [Finset.card_union_of_disjoint hT.1]; exact hT.2⟩
  · intro U hU
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hU ⊢
    refine ⟨Finset.disjoint_sdiff, ?_⟩
    rw [add_comm, Finset.card_sdiff_add_card_eq_card hU.1]
    exact hU.2
  · intro T hT
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
    exact Finset.union_sdiff_cancel_left hT.1
  · intro U hU
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hU
    exact Finset.union_sdiff_of_subset hU.1
  · intro T hT
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
    rw [Finset.card_union_of_disjoint hT.1, Nat.add_sub_cancel_left]

omit [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] in
theorem prod_ite_eq_mul (T : Finset ι) (f g : ι → ℂ) :
    ∏ i, (if i ∈ T then f i else g i) = (∏ i ∈ T, f i) * ∏ i ∈ Tᶜ, g i := by
  rw [Finset.prod_ite, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.filter_not,
    Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.compl_eq_univ_sdiff]

omit [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] in
/-- The product of sums of single-site operators expands over the sets of sites. -/
theorem piKron_add_eq_sum (P Q : ∀ i, Matrix (X i) (X i) ℂ) :
    piKronecker (fun i => P i + Q i) = ∑ T : Finset ι, piKronecker fun i => if i ∈ T then P i else
        Q i := by
  ext x y
  simp only [piKronecker_apply, Matrix.add_apply, Matrix.sum_apply]
  rw [Fintype.prod_add]
  refine Finset.sum_congr rfl fun T _ => ?_
  exact (prod_ite_eq_mul T (fun i => P i (x i) (y i)) fun i => Q i (x i) (y i)).symm.trans
    (Finset.prod_congr rfl fun i _ => by split_ifs <;> rfl)

/-- `⨂ i, (X ↦ Bᵢ X Bᵢᴴ)` is `X ↦ (⨂ Bᵢ) X (⨂ Bᵢ)ᴴ`. -/
theorem piMap_sandwich (B : ∀ i, Matrix (X i) (X i) ℂ) :
    piMap (fun i => sandwich (B i) (B i)) = sandwich (piKronecker B) (piKronecker B) := by
  refine linearMap_ext_single fun x y => ?_
  rw [piMap_single, sandwich_apply, single_eq_piKron, conjTranspose_piKronecker, piKronecker_mul,
      piKronecker_mul]
  rfl

theorem sandwich_sub_sandwich {k l : Type} [Fintype k] (M M' : Matrix l k ℂ) :
    sandwich M M - sandwich M' M' = sandwich (M - M') M + sandwich M' (M - M') := by
  refine LinearMap.ext fun ρ => ?_
  simp only [LinearMap.sub_apply, LinearMap.add_apply, sandwich_apply, conjTranspose_sub,
    Matrix.sub_mul, Matrix.mul_sub]
  abel

theorem sandwich_one_one {k : Type} [Fintype k] [DecidableEq k] :
    sandwich (1 : Matrix k k ℂ) 1 = LinearMap.id :=
  LinearMap.ext fun ρ => by simp

/-- The approximating `t`-site error map of Theorem 1.1: on every set `S` of at most `t` sites,
the error parts `B` of the channels on `S`, after the expansion of the product of the no-error
parts `A₀ = 1 + Δ` off `S` truncated to at most `t - |S|` factors `Δ`. -/
noncomputable def truncFamily (B : ∀ i, KrausFamily (X i) (X i))
    (M' : Finset ι → Matrix (∀ i, X i) (∀ i, X i) ℂ) (t : ℕ) :
    KrausFamily (∀ i, X i) (∀ i, X i) :=
  ⟨Σ S : {S : Finset ι // S.card ≤ t},
      (ManyBody.prodFamily (S.1.piecewise B fun _ => KrausFamily.single 1)).Index,
    fun p => (ManyBody.prodFamily (p.1.1.piecewise B fun _ => KrausFamily.single 1)).op p.2 *
      M' p.1.1⟩

theorem map_truncFamily (B : ∀ i, KrausFamily (X i) (X i))
    (M' : Finset ι → Matrix (∀ i, X i) (∀ i, X i) ℂ) (t : ℕ) :
    (truncFamily B M' t).map = ∑ S ∈ Finset.univ.filter (fun S : Finset ι => S.card ≤ t),
      piMap (S.piecewise (fun i => (B i).map) fun _ => LinearMap.id) ∘ₗ
        sandwich (M' S) (M' S) := by
  refine LinearMap.ext fun ρ => ?_
  rw [KrausFamily.map_apply]
  change ∑ p : (Σ S : {S : Finset ι // S.card ≤ t},
      (ManyBody.prodFamily (S.1.piecewise B fun _ => KrausFamily.single 1)).Index), _ = _
  rw [Fintype.sum_sigma, LinearMap.sum_apply,
    Finset.sum_subtype (Finset.univ.filter (fun S : Finset ι => S.card ≤ t))
      (p := fun S : Finset ι => S.card ≤ t) (fun S => by simp)]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [LinearMap.comp_apply, ← map_pi_piecewise, KrausFamily.map_apply, sandwich_apply]
  refine Finset.sum_congr rfl fun J _ => ?_
  change (_ * M' S.1) * ρ * (_ * M' S.1)ᴴ = _
  simp only [conjTranspose_mul, Matrix.mul_assoc]

theorem isSiteErrors_truncFamily (B : ∀ i, KrausFamily (X i) (X i))
    {M' : Finset ι → Matrix (∀ i, X i) (∀ i, X i) ℂ} {t : ℕ}
    (hM' : ∀ S : Finset ι, M' S ∈ ManyBody.weightAtMostOperators X (t - S.card)) :
    (truncFamily B M' t).IsSiteErrors t := by
  rintro ⟨⟨S, hS⟩, J⟩
  have h := ManyBody.mul_mem_weightAtMostOperators (isSiteErrors_pi_piecewise B (le_refl S.card) J)
      (hM' S)
  rwa [Nat.add_sub_cancel' hS] at h

/-- `∑_{T ≠ ∅} a^{|T|} = (1 + a)^n - 1`. -/
theorem sum_ne_empty_pow (a : ℝ) :
    ∑ T ∈ Finset.univ.filter (fun T : Finset ι => T ≠ ∅), a ^ T.card =
      (1 + a) ^ Fintype.card ι - 1 := by
  have h := Finset.sum_pow_mul_eq_add_pow a 1 (Finset.univ : Finset ι)
  simp only [one_pow, mul_one, Finset.powerset_univ, Finset.card_univ] at h
  rw [Finset.filter_ne', Finset.sum_erase_eq_sub (Finset.mem_univ _), h, add_comm,
    Finset.card_empty, pow_zero]

/-- **Gottesman, Theorem 1.1, from per-site Kraus decompositions.** Let `E = ⨂ i, E_i` be an
independent channel on `n` sites whose factors have Kraus representations
`E_i(ρ) = A₀ ρ A₀ᴴ + ∑ⱼ Aⱼ ρ Aⱼᴴ` with `‖A₀ - I‖ ≤ a` and `∑ⱼ ‖Aⱼ‖² ≤ b`. Then there is a
`t`-site error map `F` (a Kraus family whose operators are errors on at most `t` sites) with
`‖E - F‖_◇ ≤ (1 + (1 + a)^n) ∑_{j > t} C(n, j) (a + b)^j`.

The map `F` is the one of the book's proof (eqs. (1.59)-(1.71)): for every set `S` of at most
`t` sites, the "error" Kraus operators on `S` tensored with the product of the no-error
operators `A₀ = I + Δ` off `S`, expanded in the `Δ`s and truncated to at most `t - |S|` of them.
The book bounds the norm of the truncated product by the norm of the untruncated one in
eq. (1.65); the truncation can have norm up to `(1 + a)^{n - |S|}`, which accounts for the
factor `1 + (1 + a)^n` here (the book's constant is `2`). -/
theorem exists_siteErrors_approx {K : ∀ i, KrausFamily (X i) (X i)} (hK : ∀ i, (K i).IsTP)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hdec : ∀ i, ∃ (A₀ : Matrix (X i) (X i) ℂ) (A : X i × X i → Matrix (X i) (X i) ℂ),
      (∀ ρ, (K i).map ρ = A₀ * ρ * A₀ᴴ + ∑ j, A j * ρ * (A j)ᴴ) ∧
      ‖A₀ - 1‖ ≤ a ∧ ∑ j, ‖A j‖ ^ 2 ≤ b) (t : ℕ) :
    ∃ F : KrausFamily (∀ i, X i) (∀ i, X i), F.IsSiteErrors t ∧
      diamondNorm ((ManyBody.prodFamily K).map - F.map) ≤
        (1 + (1 + a) ^ Fintype.card ι) *
          ∑ j ∈ Finset.Ico (t + 1) (Fintype.card ι + 1),
            ((Fintype.card ι).choose j : ℝ) * (a + b) ^ j := by
  choose A₀ A hmap hA₀ hA using hdec
  have hA₀1 : ∀ i, ‖A₀ i‖ ≤ 1 := fun i => l2_opNorm_le_one_of_map_eq (hK i) (hmap i)
  set c : ℝ := 1 + (1 + a) ^ Fintype.card ι with hc
  have hc2 : 2 ≤ c := by
    have : 1 ≤ (1 + a) ^ Fintype.card ι := one_le_pow₀ (by linarith)
    linarith
  let L : ∀ i, KrausFamily (X i) (X i) := fun i => ⟨X i × X i, A i⟩
  let ℬ : ∀ i, Matrix (X i) (X i) ℂ →ₗ[ℂ] Matrix (X i) (X i) ℂ := fun i => (L i).map
  let 𝒜 : ∀ i, Matrix (X i) (X i) ℂ →ₗ[ℂ] Matrix (X i) (X i) ℂ :=
    fun i => sandwich (A₀ i) (A₀ i)
  have hKAB : (fun i => (K i).map) = ℬ + 𝒜 := by
    funext i
    refine LinearMap.ext fun ρ => ?_
    simp [hmap i, ℬ, 𝒜, L, KrausFamily.map_apply, add_comm]
  let Δ : Finset ι → ∀ i, Matrix (X i) (X i) ℂ := fun S i => if i ∈ S then 0 else A₀ i - 1
  let N : Finset ι → Finset ι → Matrix (∀ i, X i) (∀ i, X i) ℂ :=
    fun S T => piKronecker fun i => if i ∈ T then Δ S i else 1
  let M : Finset ι → Matrix (∀ i, X i) (∀ i, X i) ℂ :=
    fun S => piKronecker fun i => if i ∈ S then 1 else A₀ i
  let M' : Finset ι → Matrix (∀ i, X i) (∀ i, X i) ℂ :=
    fun S => ∑ T ∈ Finset.univ.filter (fun T : Finset ι => T.card ≤ t - S.card), N S T
  let T' : Finset ι → (Matrix (∀ i, X i) (∀ i, X i) ℂ →ₗ[ℂ] Matrix (∀ i, X i) (∀ i, X i) ℂ) :=
    fun S => piMap (S.piecewise ℬ fun _ => LinearMap.id)
  refine ⟨truncFamily L M' t, isSiteErrors_truncFamily L fun S => ?_, ?_⟩
  · refine Submodule.sum_mem _ fun T hT => ?_
    exact ManyBody.IsSupportedOn.mem_weightAtMostOperators
      (ManyBody.piKronecker_mem_supportedOperators (D := T)
        (m := fun i => if i ∈ T then Δ S i else 1) fun _ hv =>
          ite_eq_right_iff.mpr fun h => absurd h hv)
      (Finset.mem_filter.mp hT).2
  -- the expansion of the channel
  have hMN : ∀ S, M S = ∑ T, N S T := fun S => by
    rw [← piKron_add_eq_sum]
    change piKronecker (fun i => if i ∈ S then 1 else A₀ i) = _
    congr 1
    funext i
    by_cases hi : i ∈ S <;> simp [Δ, hi]
  have hE : (ManyBody.prodFamily K).map = ∑ S : Finset ι, T' S ∘ₗ sandwich (M S) (M S) := by
    rw [map_pi_eq_piMap, hKAB, ← piMapMultilinear_apply, MultilinearMap.map_add_univ]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [piMapMultilinear_apply, ← piMap_sandwich, piMap_comp]
    congr 1
    funext i
    by_cases hi : i ∈ S
    · simp [hi, sandwich_one_one]
    · simp [hi, 𝒜]
  rw [map_truncFamily, hE]
  -- norm bounds for the pieces
  have hT : ∀ S, diamondNorm (T' S) ≤ b ^ S.card := fun S => by
    refine (diamondNorm_piMap_ite_le ℬ S).trans ?_
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun i _ => diamondNorm_nonneg _) fun i _ =>
      (diamondNorm_map_le_sum (L i)).trans (hA i)
  have hM : ∀ S, ‖M S‖ ≤ 1 := fun S => l2_opNorm_piKronecker_le_one fun i => by
    by_cases hi : i ∈ S
    · simp only [hi, ite_true]
      exact l2_opNorm_one_le
    · simp only [hi, ite_false]
      exact hA₀1 i
  set w : Finset ι → Finset ι → ℝ := fun S T => if Disjoint S T then a ^ T.card else 0 with hw
  have hw0 : ∀ S T, 0 ≤ w S T := fun S T => by
    simp only [hw]
    split_ifs <;> positivity
  have hwle : ∀ S T, w S T ≤ a ^ T.card := fun S T => by
    simp only [hw]
    split_ifs <;> [exact le_rfl; positivity]
  have hN : ∀ S T, ‖N S T‖ ≤ w S T := fun S T => by
    refine (l2_opNorm_piKronecker_le _).trans ?_
    calc ∏ i, ‖if i ∈ T then Δ S i else 1‖
        ≤ ∏ i, (if i ∈ T then (if i ∈ S then (0 : ℝ) else a) else 1) := by
          refine Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => ?_
          by_cases hiT : i ∈ T
          · by_cases hiS : i ∈ S
            · simp [hiT, hiS, Δ]
            · simp only [hiT, hiS, ite_true, ite_false, Δ]
              exact hA₀ i
          · simp only [hiT, ite_false]
            exact l2_opNorm_one_le
      _ = w S T := by
          rw [Fintype.prod_ite_mem]
          simp only [hw]
          split_ifs with hST
          · rw [Finset.prod_congr rfl (g := fun _ => a)
              fun i hi => by simp [Finset.disjoint_right.mp hST hi], Finset.prod_const]
          · obtain ⟨i, hiS, hiT⟩ := Finset.not_disjoint_iff.mp hST
            exact Finset.prod_eq_zero hiT (by simp [hiS])
  set R : Finset ι → ℝ := fun S => ∑ T ∈ Finset.univ.filter
    (fun T : Finset ι => ¬ T.card ≤ t - S.card), w S T with hR
  have hR0 : ∀ S, 0 ≤ R S := fun S => Finset.sum_nonneg fun T _ => hw0 S T
  have hMM' : ∀ S, ‖M S - M' S‖ ≤ R S := fun S => by
    have h := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun T : Finset ι => T.card ≤ t - S.card) (N S)
    rw [← hMN S] at h
    rw [← h, add_sub_cancel_left]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun T _ => hN S T)
  have hRle : ∀ S, R S ≤ (1 + a) ^ Fintype.card ι - 1 := fun S => by
    rw [← sum_ne_empty_pow]
    refine (Finset.sum_le_sum fun T _ => hwle S T).trans ?_
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun T hT => ?_) fun T _ _ => by positivity
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT ⊢
    rintro rfl
    simp at hT
  have hM' : ∀ S, ‖M' S‖ ≤ 1 + R S := fun S => by
    have h : M' S = M S - (M S - M' S) := by abel
    rw [h]
    exact (norm_sub_le _ _).trans (add_le_add (hM S) (hMM' S))
  -- the two parts of the difference
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S : Finset ι => S.card ≤ t)]
  have hsplit : ∑ S ∈ Finset.univ.filter (fun S : Finset ι => S.card ≤ t),
        T' S ∘ₗ sandwich (M S) (M S) +
      ∑ S ∈ Finset.univ.filter (fun S : Finset ι => ¬ S.card ≤ t),
        T' S ∘ₗ sandwich (M S) (M S) -
      ∑ S ∈ Finset.univ.filter (fun S : Finset ι => S.card ≤ t),
        T' S ∘ₗ sandwich (M' S) (M' S) =
      ∑ S ∈ Finset.univ.filter (fun S : Finset ι => S.card ≤ t),
        T' S ∘ₗ (sandwich (M S) (M S) - sandwich (M' S) (M' S)) +
      ∑ S ∈ Finset.univ.filter (fun S : Finset ι => ¬ S.card ≤ t),
        T' S ∘ₗ sandwich (M S) (M S) := by
    simp only [LinearMap.comp_sub, Finset.sum_sub_distrib]
    abel
  change diamondNorm (∑ S ∈ Finset.univ.filter (fun S : Finset ι => S.card ≤ t),
        T' S ∘ₗ sandwich (M S) (M S) +
      ∑ S ∈ Finset.univ.filter (fun S : Finset ι => ¬ S.card ≤ t),
        T' S ∘ₗ sandwich (M S) (M S) -
      ∑ S ∈ Finset.univ.filter (fun S : Finset ι => S.card ≤ t),
        T' S ∘ₗ sandwich (M' S) (M' S)) ≤ _
  rw [hsplit]
  have hlow : ∀ S ∈ Finset.univ.filter (fun S : Finset ι => S.card ≤ t),
      diamondNorm (T' S ∘ₗ (sandwich (M S) (M S) - sandwich (M' S) (M' S))) ≤
        c * (b ^ S.card * R S) := fun S _ => by
    refine (diamondNorm_comp_le _ _).trans ?_
    rw [sandwich_sub_sandwich]
    have h1 : diamondNorm (sandwich (M S - M' S) (M S) + sandwich (M' S) (M S - M' S)) ≤
        R S * c := by
      refine (diamondNorm_add_le _ _).trans ?_
      refine (add_le_add (diamondNorm_sandwich_le _ _) (diamondNorm_sandwich_le _ _)).trans ?_
      have e1 : ‖M S - M' S‖ * ‖M S‖ ≤ R S * 1 :=
        mul_le_mul (hMM' S) (hM S) (norm_nonneg _) (hR0 S)
      have e2 : ‖M' S‖ * ‖M S - M' S‖ ≤ (1 + R S) * R S :=
        mul_le_mul (hM' S) (hMM' S) (norm_nonneg _) (by linarith [hR0 S])
      nlinarith [hRle S, hR0 S]
    calc diamondNorm (T' S) * diamondNorm (sandwich (M S - M' S) (M S) +
          sandwich (M' S) (M S - M' S)) ≤ b ^ S.card * (R S * c) :=
          mul_le_mul (hT S) h1 (diamondNorm_nonneg _) (by positivity)
      _ = c * (b ^ S.card * R S) := by ring
  have hhigh : ∀ S ∈ Finset.univ.filter (fun S : Finset ι => ¬ S.card ≤ t),
      diamondNorm (T' S ∘ₗ sandwich (M S) (M S)) ≤ b ^ S.card := fun S _ => by
    refine (diamondNorm_comp_le _ _).trans ?_
    have h1 : diamondNorm (sandwich (M S) (M S)) ≤ 1 :=
      (diamondNorm_sandwich_le _ _).trans (by nlinarith [hM S, norm_nonneg (M S)])
    exact (mul_le_mul (hT S) h1 (diamondNorm_nonneg _) (by positivity)).trans_eq (mul_one _)
  refine (diamondNorm_add_le _ _).trans ?_
  refine (add_le_add ((diamondNorm_sum_le _ _).trans (Finset.sum_le_sum hlow))
    ((diamondNorm_sum_le _ _).trans (Finset.sum_le_sum hhigh))).trans ?_
  -- the combinatorial sum
  set Q : Finset ι → ℝ := fun S => ∑ T ∈ Finset.univ.filter
    (fun T : Finset ι => Disjoint S T ∧ t < S.card + T.card), a ^ T.card with hQ
  have hRQ : ∀ S ∈ Finset.univ.filter (fun S : Finset ι => S.card ≤ t), R S = Q S := by
    intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    simp only [hR, hQ, hw]
    rw [← Finset.sum_filter, Finset.filter_filter]
    refine Finset.sum_congr (Finset.filter_congr fun T _ => ?_) fun _ _ => rfl
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h2, by omega⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by omega, h1⟩
  have hQ1 : ∀ S ∈ Finset.univ.filter (fun S : Finset ι => ¬ S.card ≤ t), 1 ≤ Q S := by
    intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    have hmem : (∅ : Finset ι) ∈ Finset.univ.filter
        (fun T : Finset ι => Disjoint S T ∧ t < S.card + T.card) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.disjoint_empty_right,
        Finset.card_empty, add_zero]
      omega
    calc (1 : ℝ) = a ^ (∅ : Finset ι).card := by simp
      _ ≤ Q S := Finset.single_le_sum (f := fun T : Finset ι => a ^ T.card)
          (fun T _ => by positivity) hmem
  have htotal : ∑ S : Finset ι, b ^ S.card * Q S =
      ∑ j ∈ Finset.Ico (t + 1) (Fintype.card ι + 1),
        ((Fintype.card ι).choose j : ℝ) * (a + b) ^ j := by
    rw [sum_disjoint_pairs_eq, sum_filter_card_gt_pow]
  rw [← htotal, Finset.mul_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun S : Finset ι => S.card ≤ t)]
  refine add_le_add (Finset.sum_le_sum fun S hS => ?_) (Finset.sum_le_sum fun S hS => ?_)
  · rw [hRQ S hS]
  · have h := hQ1 S hS
    have hb' : 0 ≤ b ^ S.card := by positivity
    have h1 : b ^ S.card ≤ b ^ S.card * Q S := le_mul_of_one_le_right hb' h
    have h2 : b ^ S.card * Q S ≤ c * (b ^ S.card * Q S) :=
      le_mul_of_one_le_left (by positivity) (by linarith)
    linarith

/-- **Gottesman, Theorem 1.1** (sites of dimension at most `D`, explicit constants). Let
`E = ⨂ i, E_i` be an independent channel on `n` sites with `‖E_i - I‖_◇ ≤ ε ≤ 1`. With
`a = √D ε / √(1 - ε/2) + ε/2` and `b = D ε / 2` (Lemma 1.3), there is a `t`-site error map `F`
with `‖E - F‖_◇ ≤ (1 + (1 + a)^n) ∑_{j > t} C(n, j) (a + b)^j`, and if moreover
`(n - t - 1)(a + b) ≤ t + 1`, then `‖E - F‖_◇ ≤ (1 + (1 + a)^n) C(n, t + 1) (e (a + b))^(t+1)`
(Lemma 1.2 (b)). -/
theorem theorem_1_1 {K : ∀ i, KrausFamily (X i) (X i)} [∀ i, Nonempty (X i)]
    (hK : ∀ i, (K i).IsTP) {D : ℕ} (hD : ∀ i, Fintype.card (X i) ≤ D) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) (hε : ∀ i, diamondNorm ((K i).map - LinearMap.id) ≤ ε) (t : ℕ) :
    ∃ F : KrausFamily (∀ i, X i) (∀ i, X i), F.IsSiteErrors t ∧
      diamondNorm ((ManyBody.prodFamily K).map - F.map) ≤
        (1 + (1 + ((√(1 - ε / 2))⁻¹ * (√(D : ℝ) * ε) + ε / 2)) ^ Fintype.card ι) *
          ∑ j ∈ Finset.Ico (t + 1) (Fintype.card ι + 1), ((Fintype.card ι).choose j : ℝ) *
            ((√(1 - ε / 2))⁻¹ * (√(D : ℝ) * ε) + ε / 2 + D * (ε / 2)) ^ j := by
  refine exists_siteErrors_approx hK (by positivity) (by positivity) (fun i => ?_) t
  obtain ⟨A₀, A, hmap, h0, h1⟩ := exists_kraus_near_id (hK i) hε1 (hε i)
  have hDi : (Fintype.card (X i) : ℝ) ≤ D := by exact_mod_cast hD i
  refine ⟨A₀, A, hmap, h0.trans ?_, h1.trans ?_⟩
  · have h := Real.sqrt_le_sqrt hDi
    have hs : 0 ≤ (√(1 - ε / 2))⁻¹ := by positivity
    nlinarith [mul_le_mul_of_nonneg_right h hε0]
  · exact mul_le_mul_of_nonneg_right hDi (by positivity)

/-- **Gottesman, Theorem 1.1** with Lemma 1.2 (b): under `(n - t - 1)(a + b) ≤ t + 1` the bound
of `theorem_1_1` is at most `(1 + (1 + a)^n) C(n, t + 1) (e (a + b))^(t+1)`. -/
theorem theorem_1_1_choose {K : ∀ i, KrausFamily (X i) (X i)} [∀ i, Nonempty (X i)]
    (hK : ∀ i, (K i).IsTP) {D : ℕ} (hD : ∀ i, Fintype.card (X i) ≤ D) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) (hε : ∀ i, diamondNorm ((K i).map - LinearMap.id) ≤ ε) (t : ℕ)
    (hnt : ((Fintype.card ι : ℝ) - t - 1) *
      ((√(1 - ε / 2))⁻¹ * (√(D : ℝ) * ε) + ε / 2 + D * (ε / 2)) ≤ t + 1) :
    ∃ F : KrausFamily (∀ i, X i) (∀ i, X i), F.IsSiteErrors t ∧
      diamondNorm ((ManyBody.prodFamily K).map - F.map) ≤
        (1 + (1 + ((√(1 - ε / 2))⁻¹ * (√(D : ℝ) * ε) + ε / 2)) ^ Fintype.card ι) *
          ((Fintype.card ι).choose (t + 1) *
            (Real.exp 1 * ((√(1 - ε / 2))⁻¹ * (√(D : ℝ) * ε) + ε / 2 + D * (ε / 2))) ^
              (t + 1)) := by
  obtain ⟨F, hF, hbound⟩ := theorem_1_1 hK hD hε0 hε1 hε t
  exact ⟨F, hF, hbound.trans (mul_le_mul_of_nonneg_left
    (sum_choose_mul_pow_le _ _ (by positivity) hnt) (by positivity))⟩

/-- **Gottesman, Theorem 1.1 for qubits**: for an independent channel of qubit channels with
`‖E_i - I‖_◇ ≤ ε ≤ 1/3` and `4 ε (n - t - 1) ≤ t + 1` there is a `t`-qubit error map `F` with
`‖E - F‖_◇ ≤ (1 + (1 + 3ε)^n) C(n, t + 1) (4 e ε)^(t+1)`. (The book states
`5 C(n, t + 1) ((4e + 2) ε)^(t+1)` under `ε ≤ (t + 1)/(n - t - 1)` alone; see the module
documentation for the gaps in its proof.) -/
theorem theorem_1_1_qubit {ι : Type} [Fintype ι] [DecidableEq ι]
    {K : ι → KrausFamily (ZMod 2) (ZMod 2)} (hK : ∀ i, (K i).IsTP) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε13 : ε ≤ 1 / 3) (hε : ∀ i, diamondNorm ((K i).map - LinearMap.id) ≤ ε) (t : ℕ)
    (hnt : ((Fintype.card ι : ℝ) - t - 1) * (4 * ε) ≤ t + 1) :
    ∃ F : KrausFamily (ι → ZMod 2) (ι → ZMod 2), F.IsSiteErrors t ∧
      diamondNorm ((ManyBody.prodFamily K).map - F.map) ≤
        (1 + (1 + 3 * ε) ^ Fintype.card ι) *
          ((Fintype.card ι).choose (t + 1) * (Real.exp 1 * (4 * ε)) ^ (t + 1)) := by
  obtain ⟨F, hF, hbound⟩ := theorem_1_1 (X := fun _ : ι => ZMod 2) hK (D := 2)
    (fun _ => by simp) hε0 (by linarith) hε t
  refine ⟨F, hF, hbound.trans ?_⟩
  set a := (√(1 - ε / 2))⁻¹ * (√((2 : ℕ) : ℝ) * ε) + ε / 2 with ha
  have hs : (√(1 - ε / 2))⁻¹ ≤ √2 := by
    rw [inv_le_comm₀ (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_pos.mpr two_pos),
      ← Real.sqrt_inv]
    exact Real.sqrt_le_sqrt (by linarith)
  have ha0 : 0 ≤ a := by positivity
  have ha3 : a ≤ 3 * ε := by
    have h2 : √(2 : ℝ) * √2 = 2 := Real.mul_self_sqrt zero_le_two
    have h3 : (√(1 - ε / 2))⁻¹ * (√((2 : ℕ) : ℝ) * ε) ≤ √2 * (√2 * ε) := by
      push_cast
      exact mul_le_mul_of_nonneg_right hs (by positivity)
    nlinarith
  have hab : a + ((2 : ℕ) : ℝ) * (ε / 2) ≤ 4 * ε := by push_cast; linarith
  have hsum := sum_choose_mul_pow_le (Fintype.card ι) t (ε := 4 * ε) (by positivity) hnt
  refine mul_le_mul (by gcongr) ((Finset.sum_le_sum fun j _ => ?_).trans hsum) (by positivity)
    (by positivity)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hab j) (by positivity)

end Theorem11

end IndependentNoise
