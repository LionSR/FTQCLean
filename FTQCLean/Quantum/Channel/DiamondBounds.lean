/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import QICLean.ManyBody.Sites.Product.ProductFamily
import FTQCLean.Quantum.Channel.ErrorModels
import QICLean.Analysis.TraceNorm.TraceDistance

/-!
# Independent noise and quantum codes: error bounds with reference systems

Gottesman's Theorem 2.6 bounds the diamond-norm distance between the logical channel
`D ∘ E ∘ V` of a code correcting `t`-site errors and the identity, for an independent channel
`E = ⨂ i, E_i` close to the identity. The library had only its algebraic half
(`KrausFamily.IsSiteErrors.exists_map_map_eq_smul`) and the stochastic warm-up of Theorem 1.1
(`KrausFamily.independent_approx_siteErrors`). QICLean provides no diamond norm; it provides the
trace distance `Matrix.traceDistance` on arbitrary finite index types. This file proves:

* **Lemma 1.2 (b)** (`sum_choose_mul_pow_le`): `∑_{j > t} C(n, j) ε^j ≤ C(n, t + 1) (e ε)^(t+1)`
  when `(n - t - 1) ε ≤ t + 1`. The book's proof goes through `(1 - ε)^(n-t-1) ≥ e^{-(t+1)}`
  (eq. (1.31)), which is false in general (it fails at `ε = (t + 1)/(n - t - 1) = 1`); the
  statement itself is true, and we prove it from `C(n, t + 1 + s) ≤ C(n, t + 1) C(n - t - 1, s)`
  and `(1 + ε)^(n-t-1) ≤ e^{(n - t - 1) ε}`.
* **Maps with a reference system** (`blockExt`): `Φ ⊗ id_R` for a linear map `Φ`, applied to the
  blocks of a matrix on the system and an arbitrary finite reference system `R`; its Kraus form
  `∑ᵢ (Kᵢ ⊗ 1) Y (Kᵢ ⊗ 1)ᴴ` (`blockExt_kraus`), hence complete positivity
  (`posSemidef_blockExt`), and its trace (`trace_blockExt`).
* **Theorem 2.6 for independent stochastic noise** (`traceDistance_logical_le`): for an
  independent channel whose factors are mixtures of isometries with no-error probability at least
  `1 - ε`, and a code correcting all `t`-site errors, every state `Y` of the logical system and any
  reference system satisfies `½ ‖((D ∘ E ∘ V) ⊗ id_R)(Y) - Y‖₁ ≤ C(n, t + 1) ε^(t + 1)`. This is
  the diamond-norm bound of eq. (2.44) restricted to input states (with the sharper constant
  available for stochastic noise: no factor `e^(t+1)`). The proof follows the book: the
  independent channel splits as `F + G` with `F` a `t`-site error map, corrected up to a scalar
  `c`, and `G` completely positive of trace `q ≤ C(n, t + 1) ε^(t + 1)`; then `c = 1 - q` and the
  error is `G`-part minus `q` times the identity, two positive matrices of trace `q`.

Not covered: Theorem 1.1 and Lemma 1.3 for general (non-stochastic) channels with
`‖E_i - I‖_◇ < ε` (the Choi-matrix spectral analysis of Lemma 1.3), and the diamond norm itself.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft),
Section 1.3.4 (Lemma 1.2, p. 19) and Section 2.4.4 (Theorem 2.6, pp. 34-35).

## Main statements

* `choose_add_le_choose_mul`, `sum_choose_mul_pow_le`: Lemma 1.2 (b).
* `blockExt_kraus`, `posSemidef_blockExt`, `trace_blockExt`, `blockExt_comp`: `Φ ⊗ id_R`.
* `traceDistance_le_re_trace`: the trace distance of positive matrices of equal trace is at most
  their trace.
* `traceDistance_logical_le`: Theorem 2.6 for independent stochastic noise.
-/

open Matrix
open scoped Kronecker

namespace IndependentNoise

/-! ### Lemma 1.2 (b) -/

section Binomial

/-- `C(n, t + 1 + s) ≤ C(n, t + 1) C(n - t - 1, s)`. -/
theorem choose_add_le_choose_mul (n t s : ℕ) :
    n.choose (t + 1 + s) ≤ n.choose (t + 1) * (n - (t + 1)).choose s := by
  have hm := Nat.choose_mul (n := n) (k := t + 1 + s) (s := t + 1) (by omega)
  rw [show t + 1 + s - (t + 1) = s by omega] at hm
  have hpos : 1 ≤ (t + 1 + s).choose (t + 1) := Nat.choose_pos (by omega)
  calc n.choose (t + 1 + s) ≤ n.choose (t + 1 + s) * (t + 1 + s).choose (t + 1) :=
        Nat.le_mul_of_pos_right _ hpos
    _ = n.choose (t + 1) * (n - (t + 1)).choose s := hm

/-- **Gottesman, Lemma 1.2 (b)**: if `0 ≤ ε` and `(n - t - 1) ε ≤ t + 1`, then
`∑_{j = t+1}^{n} C(n, j) ε^j ≤ C(n, t + 1) (e ε)^(t + 1)`.

The book derives this from `(1 - ε)^(n - t - 1) ≥ e^{-(t + 1)}` (eq. (1.31)), which fails in
general (for `ε = (t + 1)/(n - t - 1) = 1` the left side vanishes). The proof here uses instead
`C(n, t + 1 + s) ≤ C(n, t + 1) C(n - t - 1, s)` and `(1 + ε)^(n - t - 1) ≤ e^{(n - t - 1) ε}`. -/
theorem sum_choose_mul_pow_le (n t : ℕ) {ε : ℝ} (hε : 0 ≤ ε)
    (hεt : ((n : ℝ) - t - 1) * ε ≤ t + 1) :
    ∑ j ∈ Finset.Ico (t + 1) (n + 1), (n.choose j : ℝ) * ε ^ j ≤
      n.choose (t + 1) * (Real.exp 1 * ε) ^ (t + 1) := by
  by_cases htn : t + 1 ≤ n
  · set m := n - (t + 1) with hm
    rw [Finset.sum_Ico_eq_sum_range, show n + 1 - (t + 1) = m + 1 by omega]
    have hterm : ∀ s ∈ Finset.range (m + 1), (n.choose (t + 1 + s) : ℝ) * ε ^ (t + 1 + s) ≤
        (n.choose (t + 1) : ℝ) * ε ^ (t + 1) * ((m.choose s : ℝ) * ε ^ s) := fun s _ => by
      have h := choose_add_le_choose_mul n t s
      have h' : (n.choose (t + 1 + s) : ℝ) ≤ (n.choose (t + 1) : ℝ) * (m.choose s : ℝ) := by
        exact_mod_cast h
      rw [pow_add]
      have hp : 0 ≤ ε ^ (t + 1) * ε ^ s := by positivity
      nlinarith
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.mul_sum]
    have hbin : ∑ s ∈ Finset.range (m + 1), (m.choose s : ℝ) * ε ^ s = (1 + ε) ^ m := by
      rw [add_comm 1 ε, add_pow]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [one_pow, mul_one, mul_comm]
    rw [hbin]
    have hm' : (m : ℝ) * ε ≤ t + 1 := by
      have : (m : ℝ) = (n : ℝ) - t - 1 := by
        rw [hm, Nat.cast_sub htn]; push_cast; ring
      rw [this]; exact hεt
    have hexp : (1 + ε) ^ m ≤ Real.exp 1 ^ (t + 1) := by
      calc (1 + ε) ^ m ≤ Real.exp ε ^ m := by
            gcongr
            linarith [Real.add_one_le_exp ε]
        _ = Real.exp (m * ε) := by rw [← Real.exp_natCast_mul]
        _ ≤ Real.exp (t + 1) := Real.exp_le_exp.2 hm'
        _ = Real.exp 1 ^ (t + 1) := by rw [← Real.exp_natCast_mul]; push_cast; ring_nf
    rw [mul_pow]
    have hc : 0 ≤ (n.choose (t + 1) : ℝ) * ε ^ (t + 1) := by positivity
    nlinarith
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]
    positivity

end Binomial


/-! ### Maps applied with a reference system -/

section Ext

variable {k l R : Type}

/-- The block of a matrix on `k × R` in the rows `r` and the columns `r'` of the reference
system. -/
def blk (Y : Matrix (k × R) (k × R) ℂ) (r r' : R) : Matrix k k ℂ :=
  Matrix.of fun a b => Y (a, r) (b, r')

/-- `Φ ⊗ id_R`: a linear map on `k × k` matrices applied to the blocks of a matrix on the system
`k` and a reference system `R`. -/
def blockExt (Φ : Matrix k k ℂ →ₗ[ℂ] Matrix l l ℂ) (R : Type) (Y : Matrix (k × R) (k × R) ℂ) :
    Matrix (l × R) (l × R) ℂ :=
  Matrix.of fun p q => Φ (blk Y p.2 q.2) p.1 q.1

theorem blk_blockExt (Φ : Matrix k k ℂ →ₗ[ℂ] Matrix l l ℂ) (Y : Matrix (k × R) (k × R) ℂ)
    (r r' : R) : blk (blockExt Φ R Y) r r' = Φ (blk Y r r') := by
  ext a b
  rfl

theorem blockExt_comp {m : Type} (Φ : Matrix l l ℂ →ₗ[ℂ] Matrix m m ℂ)
    (Ψ : Matrix k k ℂ →ₗ[ℂ] Matrix l l ℂ) (Y : Matrix (k × R) (k × R) ℂ) :
    blockExt (Φ ∘ₗ Ψ) R Y = blockExt Φ R (blockExt Ψ R Y) := by
  ext p q
  change Φ (Ψ (blk Y p.2 q.2)) p.1 q.1 = Φ (blk (blockExt Ψ R Y) p.2 q.2) p.1 q.1
  rw [blk_blockExt]

theorem blockExt_add (Φ Ψ : Matrix k k ℂ →ₗ[ℂ] Matrix l l ℂ) (Y : Matrix (k × R) (k × R) ℂ) :
    blockExt (Φ + Ψ) R Y = blockExt Φ R Y + blockExt Ψ R Y := by
  ext p q
  simp [blockExt]

theorem blockExt_of_eq_smul {Φ : Matrix k k ℂ →ₗ[ℂ] Matrix k k ℂ} {c : ℂ}
    (h : ∀ X, Φ X = c • X) (Y : Matrix (k × R) (k × R) ℂ) : blockExt Φ R Y = c • Y := by
  ext p q
  simp [blockExt, h, blk]

theorem trace_eq_sum_blk [Fintype k] [Fintype R] (Y : Matrix (k × R) (k × R) ℂ) :
    Y.trace = ∑ r, (blk Y r r).trace := by
  simp only [Matrix.trace, Matrix.diag, blk, Matrix.of_apply, Fintype.sum_prod_type]
  exact Finset.sum_comm

theorem trace_blockExt [Fintype l] [Fintype R] (Φ : Matrix k k ℂ →ₗ[ℂ] Matrix l l ℂ)
    (Y : Matrix (k × R) (k × R) ℂ) :
    (blockExt Φ R Y).trace = ∑ r, (Φ (blk Y r r)).trace := by
  rw [trace_eq_sum_blk]
  simp only [blk_blockExt]

variable [Fintype k] [Fintype R] [DecidableEq R]

/-- `K ⊗ id_R` in Kraus form: `∑ᵢ (Kᵢ ⊗ 1) Y (Kᵢ ⊗ 1)ᴴ`. -/
theorem blockExt_kraus (K : KrausFamily k l) (Y : Matrix (k × R) (k × R) ℂ) :
    blockExt K.map R Y =
      ∑ i, (K.op i ⊗ₖ (1 : Matrix R R ℂ)) * Y * (K.op i ⊗ₖ (1 : Matrix R R ℂ))ᴴ := by
  ext ⟨a, r⟩ ⟨b, r'⟩
  simp only [blockExt, Matrix.of_apply, KrausFamily.map_apply, Matrix.sum_apply,
    Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, blk]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [mul_ite, mul_one, mul_zero]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single r' (fun s _ hs => by simp [Ne.symm hs]) (by simp)]
  simp

end Ext

section ExtPos

variable {k l R : Type} [Fintype k] [Finite l] [Finite R]

open scoped ComplexOrder in
theorem posSemidef_blockExt (K : KrausFamily k l) {Y : Matrix (k × R) (k × R) ℂ}
    (hY : Y.PosSemidef) : (blockExt K.map R Y).PosSemidef := by
  classical
  cases nonempty_fintype R
  cases nonempty_fintype l
  rw [blockExt_kraus]
  exact Matrix.posSemidef_sum _ fun i _ => hY.mul_mul_conjTranspose_same _

end ExtPos

/-! ### Trace distance of positive matrices of equal trace -/

section TraceDistance

variable {n : Type*} [Fintype n] [DecidableEq n]

open scoped ComplexOrder in
/-- The trace distance of two positive semidefinite matrices of equal trace is at most their
trace. -/
theorem traceDistance_le_re_trace {ρ σ : Matrix n n ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (ht : ρ.trace = σ.trace) : Matrix.traceDistance ρ σ ≤ ρ.trace.re := by
  have hX := hρ.isHermitian.sub hσ.isHermitian
  have hpos := (Matrix.re_trace_posPart_eq_traceDistance hρ.isHermitian hσ.isHermitian ht).1
  let P := hX.posPartSupportProj
  have hP : P * (ρ - σ) = (ρ - σ)⁺ := hX.posPartSupportProj_mul_self
  have h1 : ((P * ρ).trace).re ≤ ρ.trace.re := hρ.re_trace_mul_le_of_le_one
    hX.posPartSupportProj_le_one
  have h2 : 0 ≤ ((P * σ).trace).re :=
    hX.posPartSupportProj_posSemidef.re_trace_mul_nonneg hσ
  rw [← hpos, ← hP, Matrix.mul_sub, trace_sub, Complex.sub_re]
  linarith

end TraceDistance

/-! ### Theorem 2.6 for independent stochastic noise -/

section Theorem26

open KrausFamily

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type} [∀ i, Fintype (X i)]
  [∀ i, DecidableEq (X i)]

/-- The trace of `V ρ Vᴴ` for an isometry `V`. -/
theorem trace_conj_isometry {m k : Type} [Fintype m] [Fintype k] [DecidableEq k] {V : Matrix m k ℂ}
    (hV : Vᴴ * V = 1) (ρ : Matrix k k ℂ) : (V * ρ * Vᴴ).trace = ρ.trace := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hV, Matrix.one_mul]

open scoped ComplexOrder in
/-- **Gottesman, Theorem 2.6, for independent stochastic noise**, in the trace distance with
an arbitrary reference system. Let `E = ⨂ i, E_i` be an independent channel whose factors are
mixtures `E_i(ρ) = ∑_k w_{i k} U_{i k} ρ U_{i k}ᴴ` of isometries, with no error (`U_{i g_i} = I`)
of probability at least `1 - ε`, and let `(V, D)` be an encoder and decoder of a code correcting
all errors on at most `t` sites. Then for every reference system `R` and every state `Y` of the
logical system and `R`,

`½ ‖((D ∘ E ∘ V) ⊗ id_R)(Y) - Y‖₁ ≤ C(n, t + 1) ε^(t + 1)`,

so the logical channel `D ∘ E ∘ V` is within `2 C(n, t + 1) ε^(t + 1)` of the identity in the
stabilized trace norm on states (the diamond-norm bound of eq. (2.44), with the sharper constant
available for stochastic noise). -/
theorem traceDistance_logical_le {K : ∀ i, KrausFamily (X i) (X i)}
    (w : ∀ i, (K i).Index → ℝ) (U : ∀ i, (K i).Index → Matrix (X i) (X i) ℂ)
    (hw : ∀ i k, 0 ≤ w i k) (hsum : ∀ i, ∑ k, w i k = 1) (hU : ∀ i k, (U i k)ᴴ * U i k = 1)
    (hK : ∀ i k, (K i).op k = ((√(w i k) : ℝ) : ℂ) • U i k) (g : ∀ i, (K i).Index)
    (hg : ∀ i, U i (g i) = 1) {ε : ℝ} (hε : ∀ i, 1 - w i (g i) ≤ ε) {t : ℕ}
    {k : Type} [Fintype k] [DecidableEq k] {V : Matrix (∀ i, X i) k ℂ} (hV : Vᴴ * V = 1)
    {D : KrausFamily (∀ i, X i) k} (hD : IsQECCWith V D (ManyBody.weightAtMostOperators X t))
    (R : Type) [Fintype R] [DecidableEq R] {Y : Matrix (k × R) (k × R) ℂ}
    (hY : Y.PosSemidef) (hY1 : Y.trace = 1) :
    Matrix.traceDistance
        (blockExt (D.map ∘ₗ (ManyBody.prodFamily K).map ∘ₗ (KrausFamily.single V).map) R Y) Y ≤
      (Fintype.card ι).choose (t + 1) * ε ^ (t + 1) := by
  classical
  obtain ⟨F, G, hF, -, hsplit, q, hq0, hqle, htrG⟩ :=
    KrausFamily.independent_approx_siteErrors w U hw hsum hU hK g hg hε t
  obtain ⟨c, hc⟩ := hF.exists_map_map_eq_smul hD
  have hDtp : D.IsTP := hD.isTP
  have hTP : ∀ i, (K i).IsTP := fun i ↦ by
    change ∑ k, ((K i).op k)ᴴ * (K i).op k = 1
    simp only [hK, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hU,
      Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (hw _ _)]
    rw [← Finset.sum_smul, ← Complex.ofReal_sum, hsum, Complex.ofReal_one, one_smul]
  have hNtp : (ManyBody.prodFamily K).IsTP := KrausFamily.IsTP.prodFamily hTP
  set ΦF := D.map ∘ₗ F.map ∘ₗ (KrausFamily.single V).map with hΦF
  set ΦG := D.map ∘ₗ G.map ∘ₗ (KrausFamily.single V).map with hΦG
  have hsplitΦ : D.map ∘ₗ (ManyBody.prodFamily K).map ∘ₗ (KrausFamily.single V).map = ΦF + ΦG := by
    refine LinearMap.ext fun ρ => ?_
    simp only [hΦF, hΦG, LinearMap.comp_apply, LinearMap.add_apply, hsplit, map_add]
  have hFc : ∀ ρ, ΦF ρ = c • ρ := fun ρ => by
    simp only [hΦF, LinearMap.comp_apply, KrausFamily.map_single, hc]
  -- traces
  have htrΦ : ∀ ρ, ((D.map ∘ₗ (ManyBody.prodFamily K).map ∘ₗ (KrausFamily.single V).map) ρ).trace =
      ρ.trace := fun ρ => by
    simp only [LinearMap.comp_apply, KrausFamily.map_single, trace_map hDtp, trace_map hNtp,
      trace_conj_isometry hV]
  have htrΦG : ∀ ρ, (ΦG ρ).trace = q * ρ.trace := fun ρ => by
    simp only [hΦG, LinearMap.comp_apply, KrausFamily.map_single, trace_map hDtp, htrG,
      trace_conj_isometry hV]
  set E := blockExt (D.map ∘ₗ (ManyBody.prodFamily K).map ∘ₗ (KrausFamily.single V).map) R Y
  set P := blockExt ΦG R Y with hP
  have hE : E = c • Y + P := by
    simp only [E, hsplitΦ, blockExt_add, blockExt_of_eq_smul hFc, hP]
  have htrE : E.trace = 1 := by
    have h := trace_blockExt (D.map ∘ₗ (ManyBody.prodFamily K).map ∘ₗ (KrausFamily.single V).map) Y
    simp only [htrΦ] at h
    rw [h, ← trace_eq_sum_blk, hY1]
  have htrP : P.trace = q := by
    simp only [hP, trace_blockExt, htrΦG, ← Finset.mul_sum, ← trace_eq_sum_blk, hY1, mul_one]
  have hc1 : c = 1 - q := by
    have h := congrArg Matrix.trace hE
    rw [trace_add, trace_smul, htrE, htrP, hY1, smul_eq_mul, mul_one] at h
    linear_combination -h
  -- the difference is `P - q Y`
  have hdiff : E - Y = P - (q : ℂ) • Y := by
    rw [hE, hc1]
    simp only [sub_smul, one_smul]
    abel
  have hPpsd : P.PosSemidef := by
    rw [hP, hΦG, blockExt_comp, blockExt_comp]
    exact posSemidef_blockExt D (posSemidef_blockExt G (posSemidef_blockExt _ hY))
  have hqY : ((q : ℂ) • Y).PosSemidef := hY.smul (by exact_mod_cast hq0)
  have htd : Matrix.traceDistance E Y = Matrix.traceDistance P ((q : ℂ) • Y) := by
    simp only [Matrix.traceDistance, hdiff]
  rw [htd]
  refine (traceDistance_le_re_trace hPpsd hqY (by rw [htrP, trace_smul, hY1, smul_eq_mul,
    mul_one])).trans ?_
  rw [htrP, Complex.ofReal_re]
  exact hqle

end Theorem26

end IndependentNoise
