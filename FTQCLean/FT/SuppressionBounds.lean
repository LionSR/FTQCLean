/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.DynamicalDecoupling
import FTQCLean.FT.ErrorMitigation
import FTQCLean.Quantum.Channel.DiamondNorm
import FTQCLean.Quantum.EntanglementDistillation

/-!
# Higher-order dynamical decoupling and the sampling cost of error mitigation

Two complements to Gottesman's Sections 18.5 and 18.6 (Chapter 18 of the 2026 draft).

**Concatenated dynamical decoupling.** A decoupling cycle cycles the system through toggling
frames `u_1, …, u_K` (for one qubit the Pauli frames of XY4); one cycle turns a block evolution
`U` into `∏_k u_k⋆ U u_k`. *Concatenated* dynamical decoupling (CDD, Khodjasteh–Lidar) replaces
the free evolution of each pulse interval of a cycle by a whole cycle of the previous level:

`U_0 = e^{-iτH}`, `U_{n+1} = ∏_k u_k⋆ U_n u_k`.

Write `P(x) = K⁻¹ ∑_k u_k⋆ x u_k` for the twirl over the frames; when the frames form a decoupling
group (the range of `P` is invariant under the frames, `DynamicalDecoupling.IsDecouplingCycle`),
`P(x)` is the "bath-only" part of `x` (for the Pauli frames, `P(x) = 1 ⊗ B`), and
`‖U - P(U)‖` measures how far the evolution is from acting trivially on the system. Expanding
the product of `K` factors `P(U) + u_k⋆ (U - P(U)) u_k` to first order, the first-order term is
the twirl of `(U - P(U)) P(U)^{K-1}` up to commutators `[P(U), ·]` of size `‖P(U) - 1‖`, and the
twirl lies in the range of `P`. This gives the one-level estimate
(`DynamicalDecoupling.cdd_step`)

`‖U' - P(U')‖ ≤ c_K ‖U - 1‖ ‖U - P(U)‖`, `‖U' - 1‖ ≤ K ‖U - 1‖`, `c_K = 4K²(3^K + 1)`,

and by induction (`DynamicalDecoupling.cdd_bound`)

`‖U_n - P(U_n)‖ ≤ 2 c_K^n K^{n(n-1)/2} ‖U_0 - 1‖^{n+1} ≤ C_n (τ ‖H‖)^{n+1}`:

**each level of concatenation gains one order in `τ‖H‖`**
(`DynamicalDecoupling.norm_cdd_sub_frameAvg_le_pow`). For one qubit and an arbitrary bath, the
XY4 sequence concatenated `n` times (`DynamicalDecoupling.cddXY4`) leaves the system untouched up
to `O((τ‖H‖)^{n+1})`: it is `1 ⊗ B` for a bath operator `B`, up to that error
(`DynamicalDecoupling.cddXY4_decouples`).

**The cost of probabilistic error cancellation.** If a map `L` (typically the inverse `𝒩⁻¹` of a
noise channel) is a quasi-probability combination `∑_i c_i N_i` of channels, then
`‖L‖_◇ ≤ ∑_i |c_i| = γ` (`ErrorMitigation.diamondNorm_le_gamma`): **no decomposition beats the
diamond norm of the inverse map**. For an observable with outcomes `±1` the PEC estimator has
second moment exactly `γ²` (`ErrorMitigation.variance_pecEstimator_eq`), so its variance is at
least `‖L‖_◇² - t²`, with `t` the ideal expectation value, and the mean of `N` samples has
variance at least `(‖L‖_◇² - t²)/N`: an accuracy `ε` in mean square needs
`N ≥ (‖L‖_◇² - t²)/ε²` samples (`ErrorMitigation.pec_samples_ge`). For a circuit of `L` gates the
cost compounds: `γ ≥ ‖L_ℓ ∘ ⋯ ∘ L_1‖_◇` (`ErrorMitigation.diamondNorm_comp_le_gamma`).

For Pauli noise the bound is attained: the diamond norm of `ρ ↦ ∑_v c_v σ_v ρ σ_v` is exactly
`∑_v |c_v|` (`ErrorMitigation.diamondNorm_pauliMap`, tested on `|Φ⁺⟩` against a Bell-diagonal
unitary), so the standard decomposition of the inverse of a Pauli channel into Pauli
conjugations is optimal among all decompositions into channels
(`ErrorMitigation.sum_norm_invCoeff_le_gamma`). For the depolarizing channel,
`‖D_p⁻¹‖_◇ = (3 + 2p)/(3 - 4p)` (`ErrorMitigation.diamondNorm_depolInverseMap`): every PEC scheme
for it has `γ ≥ (3 + 2p)/(3 - 4p)` and sample-mean variance at least
`(((3 + 2p)/(3 - 4p))² - t²)/N` (`ErrorMitigation.depolarizing_pec_lower_bound`).

## Main definitions

* `DynamicalDecoupling.frameSum`, `DynamicalDecoupling.frameAvg`, `DynamicalDecoupling.frameProd`:
  the twirl and the cycle over a list of unitary frames; `DynamicalDecoupling.IsDecouplingCycle`,
  `DynamicalDecoupling.IsFrameInvariant`.
* `DynamicalDecoupling.cddEvolution l U₀ n`: concatenated decoupling in the toggling frame;
  `DynamicalDecoupling.cddXY4 H τ n`: the physical concatenated XY4 pulse sequence.
* `DynamicalDecoupling.firstOrder A ds`: the first-order term of `∏ (A + d)`.
* `ErrorMitigation.depolInverseMap p`: the inverse of the depolarizing channel as a linear map;
  `ErrorMitigation.phaseOf`: the unimodular phase of a complex number.

## Main statements

* `DynamicalDecoupling.norm_prod_add_sub_le`: the expansion of a product to first order.
* `DynamicalDecoupling.norm_firstOrder_sub_frameSum_le`: the first-order term is a twirl up to
  commutators.
* `DynamicalDecoupling.cdd_step`, `DynamicalDecoupling.cdd_bound`: the CDD recursion.
* `DynamicalDecoupling.norm_cdd_sub_frameAvg_le`,
  `DynamicalDecoupling.norm_cdd_sub_frameAvg_le_pow`:
  **`‖U_CDD_n - P(U_CDD_n)‖ ≤ C_n (τ‖H‖)^{n+1}`**.
* `DynamicalDecoupling.isDecouplingCycle_xy4Frames`, `DynamicalDecoupling.cddXY4_decouples`:
  concatenated XY4 for one qubit and any bath.
* `ErrorMitigation.diamondNorm_le_gamma`, `ErrorMitigation.diamondNorm_comp_le_gamma`: PEC
  optimality, `γ ≥ ‖L‖_◇`.
* `ErrorMitigation.diamondNorm_pauliMap`, `ErrorMitigation.sum_norm_invCoeff_le_gamma`,
  `ErrorMitigation.diamondNorm_depolInverseMap`, `ErrorMitigation.depolarizing_pec_lower_bound`:
  the diamond norm of Pauli maps; optimality of the standard decomposition for Pauli noise.
* `ErrorMitigation.variance_pecEstimator_eq`, `ErrorMitigation.variance_pecEstimator_ge`,
  `ErrorMitigation.variance_sampleMean_pec_ge`, `ErrorMitigation.pec_samples_ge`: the sample
  cost lower bounds.

## References

* K. Khodjasteh, D. A. Lidar, *Fault-tolerant quantum dynamical decoupling*, Phys. Rev. Lett. 95,
  180501 (2005); *Performance of deterministic dynamical decoupling schemes: concatenated and
  periodic pulse sequences*, Phys. Rev. A 75, 062310 (2007).
* L. Viola, E. Knill, S. Lloyd, *Dynamical decoupling of open quantum systems*, Phys. Rev. Lett.
  82, 2417 (1999).
* G. S. Uhrig, *Keeping a quantum bit alive by optimized π-pulse sequences*, Phys. Rev. Lett. 98,
  100504 (2007) (not formalized here).
* K. Temme, S. Bravyi, J. M. Gambetta, *Error mitigation for short-depth quantum circuits*, Phys.
  Rev. Lett. 119, 180509 (2017).
* R. Takagi, *Optimal resource cost for error mitigation*, Phys. Rev. Research 3, 033178 (2021);
  J. Jiang, K. Wang, X. Wang, *Physical implementability of linear maps and its application in
  error mitigation*, Quantum 5, 600 (2021); R. Takagi, S. Endo, S. Minagawa, M. Gu, *Fundamental
  limits of quantum error mitigation*, npj Quantum Inf. 8, 114 (2022).
* D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft), Sections 18.5
  and 18.6.
-/

open Matrix
open NormedSpace (exp)
open scoped Kronecker

namespace DynamicalDecoupling

/-! ### The twirl over a list of frames -/

section Frames

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [NormOneClass 𝔸] [StarRing 𝔸]
  [CStarRing 𝔸]

/-- The unnormalized twirl `∑_k u_k⋆ x u_k` over a list of unitary frames. -/
def frameSum (l : List (unitary 𝔸)) (x : 𝔸) : 𝔸 :=
  (l.map fun u : unitary 𝔸 => star (u : 𝔸) * x * u).sum

/-- The twirl `P(x) = K⁻¹ ∑_k u_k⋆ x u_k`. -/
noncomputable def frameAvg (l : List (unitary 𝔸)) (x : 𝔸) : 𝔸 :=
  ((l.length : ℂ)⁻¹) • frameSum l x

/-- One decoupling cycle in the toggling frame: `∏_k u_k⋆ x u_k` (the first frame of the list acts
last). -/
def frameProd (l : List (unitary 𝔸)) (x : 𝔸) : 𝔸 :=
  (l.map fun u : unitary 𝔸 => star (u : 𝔸) * x * u).prod

/-- An element is invariant under the frames: `u⋆ y u = y` for all frames `u`, i.e. it commutes
with them (it acts on the bath only). -/
def IsFrameInvariant (l : List (unitary 𝔸)) (y : 𝔸) : Prop :=
  ∀ u ∈ l, star (u : 𝔸) * y * u = y

/-- A decoupling cycle: a nonempty list of frames whose twirls are invariant under the frames. This
holds for the frames of a group (or of a projective representation, such as the Pauli group),
by reindexing the sum. -/
def IsDecouplingCycle (l : List (unitary 𝔸)) : Prop :=
  l ≠ [] ∧ ∀ x, IsFrameInvariant l (frameSum l x)

omit [NormedAlgebra ℂ 𝔸] [NormOneClass 𝔸] [CStarRing 𝔸] in
theorem frameSum_cons (u : unitary 𝔸) (l : List (unitary 𝔸)) (x : 𝔸) :
    frameSum (u :: l) x = star (u : 𝔸) * x * u + frameSum l x := by
  simp [frameSum]

omit [NormedAlgebra ℂ 𝔸] [NormOneClass 𝔸] [CStarRing 𝔸] in
theorem frameSum_sub (l : List (unitary 𝔸)) (x y : 𝔸) :
    frameSum l (x - y) = frameSum l x - frameSum l y := by
  induction l with
  | nil => simp [frameSum]
  | cons u l ih =>
    rw [frameSum_cons, frameSum_cons, frameSum_cons, ih]
    noncomm_ring

omit [NormedAlgebra ℂ 𝔸] [NormOneClass 𝔸] [CStarRing 𝔸] in
theorem frameSum_add (l : List (unitary 𝔸)) (x y : 𝔸) :
    frameSum l (x + y) = frameSum l x + frameSum l y := by
  have := frameSum_sub l (x + y) y
  rw [add_sub_cancel_right] at this
  rw [this]
  abel

omit [NormOneClass 𝔸] [CStarRing 𝔸] in
theorem frameAvg_sub (l : List (unitary 𝔸)) (x y : 𝔸) :
    frameAvg l (x - y) = frameAvg l x - frameAvg l y := by
  rw [frameAvg, frameSum_sub, smul_sub]
  rfl

omit [NormOneClass 𝔸] [CStarRing 𝔸] in
theorem frameAvg_add (l : List (unitary 𝔸)) (x y : 𝔸) :
    frameAvg l (x + y) = frameAvg l x + frameAvg l y := by
  rw [frameAvg, frameSum_add, smul_add]
  rfl

omit [NormedAlgebra ℂ 𝔸] [NormOneClass 𝔸] [CStarRing 𝔸] in
/-- The twirl of an invariant element is `K` times the element. -/
theorem frameSum_of_invariant {l : List (unitary 𝔸)} {y : 𝔸} (hy : IsFrameInvariant l y) :
    frameSum l y = l.length • y := by
  induction l with
  | nil => simp [frameSum]
  | cons u l ih =>
    rw [frameSum_cons, hy u (by simp), ih fun v hv => hy v (by simp [hv]), List.length_cons,
      succ_nsmul']

omit [NormOneClass 𝔸] [CStarRing 𝔸] in
/-- **The twirl fixes the invariant elements.** -/
theorem frameAvg_of_invariant {l : List (unitary 𝔸)} (hne : l ≠ []) {y : 𝔸}
    (hy : IsFrameInvariant l y) : frameAvg l y = y := by
  have hK : (l.length : ℂ) ≠ 0 := by
    simpa using List.length_pos_iff.2 hne |>.ne'
  rw [frameAvg, frameSum_of_invariant hy, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    inv_mul_cancel₀ hK, one_smul]

omit [NormedAlgebra ℂ 𝔸] [NormOneClass 𝔸] [CStarRing 𝔸] in
theorem isFrameInvariant_one (l : List (unitary 𝔸)) : IsFrameInvariant l 1 := fun u _ => by
  rw [mul_one, Unitary.star_mul_self_of_mem u.property]

omit [NormedAlgebra ℂ 𝔸] [NormOneClass 𝔸] [CStarRing 𝔸] in
theorem IsFrameInvariant.pow {l : List (unitary 𝔸)} {y : 𝔸} (hy : IsFrameInvariant l y)
    (k : ℕ) : IsFrameInvariant l (y ^ k) := fun u hu => by
  rw [← star_mul_mul_pow, hy u hu]

omit [NormedAlgebra ℂ 𝔸] [NormOneClass 𝔸] [CStarRing 𝔸] in
theorem IsFrameInvariant.add {l : List (unitary 𝔸)} {y z : 𝔸} (hy : IsFrameInvariant l y)
    (hz : IsFrameInvariant l z) : IsFrameInvariant l (y + z) := fun u hu => by
  rw [mul_add, add_mul, hy u hu, hz u hu]

omit [NormOneClass 𝔸] [CStarRing 𝔸] in
/-- The twirl over a decoupling cycle is invariant under the frames. -/
theorem IsDecouplingCycle.isFrameInvariant_frameAvg {l : List (unitary 𝔸)}
    (hl : IsDecouplingCycle l) (x : 𝔸) : IsFrameInvariant l (frameAvg l x) := fun u hu => by
  rw [frameAvg, mul_smul_comm, smul_mul_assoc, hl.2 x u hu]

omit [NormedAlgebra ℂ 𝔸] [NormOneClass 𝔸] [CStarRing 𝔸] in
/-- An element invariant under a unitary commutes with it and with its adjoint. -/
theorem commute_of_star_mul_mul_eq {u : unitary 𝔸} {y : 𝔸} (h : star (u : 𝔸) * y * u = y) :
    (u : 𝔸) * y = y * u ∧ star (u : 𝔸) * y = y * star (u : 𝔸) := by
  have h1 : (u : 𝔸) * star (u : 𝔸) = 1 := Unitary.mul_star_self_of_mem u.property
  constructor
  · calc (u : 𝔸) * y = (u : 𝔸) * (star (u : 𝔸) * y * u) := by rw [h]
      _ = ((u : 𝔸) * star (u : 𝔸)) * y * u := by noncomm_ring
      _ = y * u := by rw [h1, one_mul]
  · calc star (u : 𝔸) * y = star (u : 𝔸) * y * ((u : 𝔸) * star (u : 𝔸)) := by rw [h1, mul_one]
      _ = (star (u : 𝔸) * y * u) * star (u : 𝔸) := by noncomm_ring
      _ = y * star (u : 𝔸) := by rw [h]

omit [NormedAlgebra ℂ 𝔸] [NormOneClass 𝔸] in
theorem norm_frameSum_le (l : List (unitary 𝔸)) (x : 𝔸) :
    ‖frameSum l x‖ ≤ l.length * ‖x‖ := by
  induction l with
  | nil => simp [frameSum]
  | cons u l ih =>
    rw [frameSum_cons, List.length_cons]
    calc ‖star (u : 𝔸) * x * u + frameSum l x‖ ≤ ‖x‖ + l.length * ‖x‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_star_mul_mul u x).le ih)
      _ = ((l.length + 1 : ℕ) : ℝ) * ‖x‖ := by push_cast; ring

omit [NormOneClass 𝔸] in
/-- The twirl is a contraction. -/
theorem norm_frameAvg_le (l : List (unitary 𝔸)) (x : 𝔸) : ‖frameAvg l x‖ ≤ ‖x‖ := by
  rcases Nat.eq_zero_or_pos l.length with h0 | hpos
  · simp [frameAvg, h0, norm_nonneg]
  · rw [frameAvg, norm_smul, norm_inv, Complex.norm_natCast]
    have hK : (0 : ℝ) < l.length := by exact_mod_cast hpos
    rw [inv_mul_le_iff₀ hK]
    exact norm_frameSum_le l x

omit [NormOneClass 𝔸] in
theorem norm_sub_frameAvg_le (l : List (unitary 𝔸)) (x : 𝔸) :
    ‖x - frameAvg l x‖ ≤ 2 * ‖x‖ := by
  calc ‖x - frameAvg l x‖ ≤ ‖x‖ + ‖frameAvg l x‖ := norm_sub_le _ _
    _ ≤ ‖x‖ + ‖x‖ := add_le_add le_rfl (norm_frameAvg_le l x)
    _ = 2 * ‖x‖ := by ring

end Frames

/-! ### Expanding a product to first order -/

section Expansion

variable {𝔸 : Type*} [NormedRing 𝔸] [NormOneClass 𝔸]

/-- The first-order term of `∏_j (A + d_j)` in the `d_j`:
`∑_j A^j d_j A^{m-1-j}`, defined by recursion on the list. -/
def firstOrder (A : 𝔸) : List 𝔸 → 𝔸
  | [] => 0
  | d :: ds => d * A ^ ds.length + A * firstOrder A ds

theorem norm_pow_le_one {A : 𝔸} (hA : ‖A‖ ≤ 1) (k : ℕ) : ‖A ^ k‖ ≤ 1 :=
  (norm_pow_le A k).trans (pow_le_one₀ (norm_nonneg A) hA)

/-- **Expansion of a product to first order.** If `‖A‖ ≤ 1` and `‖d_j‖ ≤ δ` for the `m` elements
of the list, then `‖∏ (A + d_j)‖ ≤ (1 + δ)^m`, `‖∏ (A + d_j) - A^m‖ ≤ m δ (1 + δ)^m` and the
remainder after the first-order term is at most `m² δ² (1 + δ)^m`. -/
theorem norm_prod_add_sub_le {A : 𝔸} (hA : ‖A‖ ≤ 1) {δ : ℝ} (hδ : 0 ≤ δ) (ds : List 𝔸)
    (hds : ∀ d ∈ ds, ‖d‖ ≤ δ) :
    ‖(ds.map (A + ·)).prod‖ ≤ (1 + δ) ^ ds.length ∧
      ‖(ds.map (A + ·)).prod - A ^ ds.length‖ ≤ ds.length * δ * (1 + δ) ^ ds.length ∧
      ‖(ds.map (A + ·)).prod - A ^ ds.length - firstOrder A ds‖ ≤
        ds.length ^ 2 * δ ^ 2 * (1 + δ) ^ ds.length := by
  induction ds with
  | nil => simp [firstOrder]
  | cons d ds ih =>
    obtain ⟨h1, h2, h3⟩ := ih fun e he => hds e (by simp [he])
    have hd : ‖d‖ ≤ δ := hds d (by simp)
    set P := (ds.map (A + ·)).prod
    set m := ds.length
    have hPow : ‖A ^ m‖ ≤ 1 := norm_pow_le_one hA m
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have h1δ : 1 ≤ 1 + δ := by linarith
    have hpow : (1 + δ) ^ m ≤ (1 + δ) ^ (m + 1) := pow_le_pow_right₀ h1δ (Nat.le_succ m)
    have hpow0 : 0 ≤ (1 + δ) ^ m := by positivity
    simp only [List.map_cons, List.prod_cons, List.length_cons, firstOrder]
    push_cast
    refine ⟨?_, ?_, ?_⟩
    · calc ‖(A + d) * P‖ ≤ ‖A + d‖ * ‖P‖ := norm_mul_le _ _
        _ ≤ (1 + δ) * (1 + δ) ^ m :=
          mul_le_mul ((norm_add_le _ _).trans (add_le_add hA hd)) h1 (norm_nonneg _)
            (by linarith)
        _ = (1 + δ) ^ (m + 1) := by ring
    · have heq : (A + d) * P - A ^ (m + 1) = A * (P - A ^ m) + d * P := by
        rw [pow_succ']
        noncomm_ring
      rw [heq]
      calc ‖A * (P - A ^ m) + d * P‖ ≤ ‖A‖ * ‖P - A ^ m‖ + ‖d‖ * ‖P‖ :=
            (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
        _ ≤ 1 * (m * δ * (1 + δ) ^ m) + δ * (1 + δ) ^ m := by
            gcongr
        _ = (m + 1) * δ * (1 + δ) ^ m := by ring
        _ ≤ (m + 1) * δ * (1 + δ) ^ (m + 1) := by gcongr
    · have heq : (A + d) * P - A ^ (m + 1) - (d * A ^ m + A * firstOrder A ds) =
          A * (P - A ^ m - firstOrder A ds) + d * (P - A ^ m) := by
        rw [pow_succ']
        noncomm_ring
      rw [heq]
      calc ‖A * (P - A ^ m - firstOrder A ds) + d * (P - A ^ m)‖
          ≤ ‖A‖ * ‖P - A ^ m - firstOrder A ds‖ + ‖d‖ * ‖P - A ^ m‖ :=
            (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
        _ ≤ 1 * (m ^ 2 * δ ^ 2 * (1 + δ) ^ m) + δ * (m * δ * (1 + δ) ^ m) := by
            gcongr
        _ = (m ^ 2 + m) * δ ^ 2 * (1 + δ) ^ m := by ring
        _ ≤ (m + 1) ^ 2 * δ ^ 2 * (1 + δ) ^ (m + 1) := by
            gcongr
            nlinarith

/-- A product of elements of norm at most one is within `∑ ‖x - 1‖` of the identity. -/
theorem norm_list_prod_sub_one_le (xs : List 𝔸) (hxs : ∀ x ∈ xs, ‖x‖ ≤ 1) :
    ‖xs.prod‖ ≤ 1 ∧ ‖xs.prod - 1‖ ≤ (xs.map fun x => ‖x - 1‖).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨h1, h2⟩ := ih fun y hy => hxs y (by simp [hy])
    have hx := hxs x (by simp)
    simp only [List.prod_cons, List.map_cons, List.sum_cons]
    refine ⟨(norm_mul_le _ _).trans (by nlinarith [norm_nonneg x, norm_nonneg xs.prod]), ?_⟩
    have heq : x * xs.prod - 1 = (x - 1) * xs.prod + (xs.prod - 1) := by noncomm_ring
    rw [heq]
    calc ‖(x - 1) * xs.prod + (xs.prod - 1)‖ ≤ ‖x - 1‖ * ‖xs.prod‖ + ‖xs.prod - 1‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) le_rfl)
      _ ≤ ‖x - 1‖ * 1 + (xs.map fun x => ‖x - 1‖).sum := by
          gcongr
      _ = _ := by ring

end Expansion

/-! ### The first-order term is a twirl, up to commutators -/

section FirstOrderTwirl

variable {𝔸 : Type*} [NormedRing 𝔸] [NormOneClass 𝔸] [StarRing 𝔸] [CStarRing 𝔸]

omit [NormOneClass 𝔸] [StarRing 𝔸] [CStarRing 𝔸] in
theorem norm_mul_sub_mul_le (A D : 𝔸) : ‖A * D - D * A‖ ≤ 2 * ‖A - 1‖ * ‖D‖ := by
  have heq : A * D - D * A = (A - 1) * D - D * (A - 1) := by noncomm_ring
  rw [heq]
  calc ‖(A - 1) * D - D * (A - 1)‖ ≤ ‖A - 1‖ * ‖D‖ + ‖D‖ * ‖A - 1‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
    _ = 2 * ‖A - 1‖ * ‖D‖ := by ring

/-- Moving `A` through the twirl of `D A^k`: `‖A ∑_v v⋆ D A^k v - ∑_v v⋆ D A^{k+1} v‖ ≤ 2 |l|
‖A - 1‖ ‖D‖` when `A` commutes with the frames. -/
theorem norm_mul_twirl_sub_le {A : 𝔸} (hA : ‖A‖ ≤ 1) (D : 𝔸) (k : ℕ) (l : List (unitary 𝔸))
    (hinv : ∀ u ∈ l, star (u : 𝔸) * A * u = A) :
    ‖A * (l.map fun u : unitary 𝔸 => star (u : 𝔸) * (D * A ^ k) * u).sum -
        (l.map fun u : unitary 𝔸 => star (u : 𝔸) * (D * A ^ (k + 1)) * u).sum‖ ≤
      l.length * (2 * ‖A - 1‖ * ‖D‖) := by
  induction l with
  | nil => simp
  | cons u l ih =>
    have hu := commute_of_star_mul_mul_eq (hinv u (by simp))
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have heq : A * (star (u : 𝔸) * (D * A ^ k) * u +
          (l.map fun u : unitary 𝔸 => star (u : 𝔸) * (D * A ^ k) * u).sum) -
        (star (u : 𝔸) * (D * A ^ (k + 1)) * u +
          (l.map fun u : unitary 𝔸 => star (u : 𝔸) * (D * A ^ (k + 1)) * u).sum) =
        star (u : 𝔸) * ((A * D - D * A) * A ^ k) * u +
          (A * (l.map fun u : unitary 𝔸 => star (u : 𝔸) * (D * A ^ k) * u).sum -
            (l.map fun u : unitary 𝔸 => star (u : 𝔸) * (D * A ^ (k + 1)) * u).sum) := by
      have h2 : A * star (u : 𝔸) = star (u : 𝔸) * A := hu.2.symm
      rw [pow_succ']
      calc _ = (A * star (u : 𝔸)) * (D * A ^ k) * u + A *
              (l.map fun u : unitary 𝔸 => star (u : 𝔸) * (D * A ^ k) * u).sum -
            (star (u : 𝔸) * (D * (A * A ^ k)) * u +
              (l.map fun u : unitary 𝔸 => star (u : 𝔸) * (D * (A * A ^ k)) * u).sum) := by
            noncomm_ring
        _ = _ := by rw [h2]; noncomm_ring
    rw [heq]
    have hk : ‖(A * D - D * A) * A ^ k‖ ≤ 2 * ‖A - 1‖ * ‖D‖ :=
      (norm_mul_le _ _).trans (by
        have := norm_pow_le_one hA k
        have := norm_mul_sub_mul_le A D
        nlinarith [norm_nonneg (A * D - D * A)])
    calc _ ≤ ‖star (u : 𝔸) * ((A * D - D * A) * A ^ k) * u‖ +
          ‖A * (l.map fun u : unitary 𝔸 => star (u : 𝔸) * (D * A ^ k) * u).sum -
            (l.map fun u : unitary 𝔸 => star (u : 𝔸) * (D * A ^ (k + 1)) * u).sum‖ :=
          norm_add_le _ _
      _ ≤ 2 * ‖A - 1‖ * ‖D‖ + l.length * (2 * ‖A - 1‖ * ‖D‖) := by
          rw [norm_star_mul_mul]
          exact add_le_add hk (ih fun v hv => hinv v (by simp [hv]))
      _ = _ := by push_cast; ring

/-- **The first-order term of a decoupling cycle is a twirl, up to commutators.** If `A` commutes
with the frames and `‖A‖ ≤ 1`, the first-order term of `∏_k (A + u_k⋆ D u_k)` differs from the
twirl `∑_k u_k⋆ D A^{K-1} u_k` by at most `2 K² ‖A - 1‖ ‖D‖`. -/
theorem norm_firstOrder_sub_frameSum_le {A : 𝔸} (hA : ‖A‖ ≤ 1) (D : 𝔸) (l : List (unitary 𝔸))
    (hinv : ∀ u ∈ l, star (u : 𝔸) * A * u = A) :
    ‖firstOrder A (l.map fun u : unitary 𝔸 => star (u : 𝔸) * D * u) -
        frameSum l (D * A ^ (l.length - 1))‖ ≤ l.length ^ 2 * (2 * ‖A - 1‖ * ‖D‖) := by
  induction l with
  | nil => simp [firstOrder, frameSum]
  | cons u l ih =>
    have hinvl : ∀ v ∈ l, star (v : 𝔸) * A * v = A := fun v hv => hinv v (by simp [hv])
    have hpowu : star (u : 𝔸) * A ^ l.length * u = A ^ l.length := by
      rw [← star_mul_mul_pow, hinv u (by simp)]
    have hcomm := commute_of_star_mul_mul_eq hpowu
    simp only [List.map_cons, firstOrder, List.length_map, List.length_cons, Nat.add_sub_cancel,
      frameSum_cons]
    set c := 2 * ‖A - 1‖ * ‖D‖
    have hc : 0 ≤ c := by positivity
    have hfirst : star (u : 𝔸) * D * u * A ^ l.length = star (u : 𝔸) * (D * A ^ l.length) * u := by
      rw [mul_assoc (star (u : 𝔸) * D), hcomm.1]
      noncomm_ring
    have hsplit : star (u : 𝔸) * D * u * A ^ l.length +
          A * firstOrder A (l.map fun u : unitary 𝔸 => star (u : 𝔸) * D * u) -
        (star (u : 𝔸) * (D * A ^ l.length) * u + frameSum l (D * A ^ l.length)) =
        A * (firstOrder A (l.map fun u : unitary 𝔸 => star (u : 𝔸) * D * u) -
            frameSum l (D * A ^ (l.length - 1))) +
          (A * frameSum l (D * A ^ (l.length - 1)) - frameSum l (D * A ^ l.length)) := by
      rw [hfirst]
      noncomm_ring
    rw [hsplit]
    have h2 : ‖A * frameSum l (D * A ^ (l.length - 1)) - frameSum l (D * A ^ l.length)‖ ≤
        l.length * c := by
      rcases Nat.eq_zero_or_pos l.length with h0 | hpos
      · rw [List.length_eq_zero_iff.1 h0]
        simp [frameSum]
      · have := norm_mul_twirl_sub_le hA D (l.length - 1) l hinvl
        rwa [Nat.sub_add_cancel hpos] at this
    calc _ ≤ ‖A‖ * ‖firstOrder A (l.map fun u : unitary 𝔸 => star (u : 𝔸) * D * u) -
            frameSum l (D * A ^ (l.length - 1))‖ +
          ‖A * frameSum l (D * A ^ (l.length - 1)) - frameSum l (D * A ^ l.length)‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) le_rfl)
      _ ≤ 1 * (l.length ^ 2 * c) + l.length * c := by
          gcongr
          exact ih hinvl
      _ ≤ ((l.length + 1 : ℕ) : ℝ) ^ 2 * c := by
          push_cast
          nlinarith [sq_nonneg (l.length : ℝ)]

end FirstOrderTwirl

/-! ### Concatenated dynamical decoupling -/

section CDD

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [NormOneClass 𝔸] [StarRing 𝔸]
  [CStarRing 𝔸]

/-- Concatenated dynamical decoupling in the toggling frame (Khodjasteh–Lidar): level `0` is the
block evolution `U₀`, and level `n + 1` is one decoupling cycle whose free evolutions are
replaced by level `n`. -/
def cddEvolution (l : List (unitary 𝔸)) (U₀ : 𝔸) : ℕ → 𝔸
  | 0 => U₀
  | n + 1 => frameProd l (cddEvolution l U₀ n)

/-- The constant `c_K = 4 K² (3^K + 1)` of one level of concatenation. -/
def cddConst (K : ℕ) : ℝ :=
  4 * K ^ 2 * (3 ^ K + 1)

theorem cddConst_nonneg (K : ℕ) : 0 ≤ cddConst K := by
  unfold cddConst
  positivity

/-- **One level of concatenation** (Khodjasteh–Lidar 2005). For a decoupling cycle of `K` frames
and a block evolution `U` with `‖U‖ ≤ 1`, the cycle `U' = ∏_k u_k⋆ U u_k` satisfies
`‖U'‖ ≤ 1`, `‖U' - 1‖ ≤ K ‖U - 1‖` and
`‖U' - P(U')‖ ≤ c_K ‖U - 1‖ ‖U - P(U)‖`: the distance from the decoupled (frame-invariant)
operators is multiplied by `O(‖U - 1‖)`. -/
theorem cdd_step {l : List (unitary 𝔸)} (hl : IsDecouplingCycle l) {U : 𝔸} (hU : ‖U‖ ≤ 1) :
    ‖frameProd l U‖ ≤ 1 ∧ ‖frameProd l U - 1‖ ≤ l.length * ‖U - 1‖ ∧
      ‖frameProd l U - frameAvg l (frameProd l U)‖ ≤
        cddConst l.length * ‖U - 1‖ * ‖U - frameAvg l U‖ := by
  set K := l.length
  set A := frameAvg l U with hAdef
  set Δ := U - A with hΔdef
  set β := ‖U - 1‖
  set δ := ‖Δ‖
  have hA : ‖A‖ ≤ 1 := (norm_frameAvg_le l U).trans hU
  have hAinv : IsFrameInvariant l A := hl.isFrameInvariant_frameAvg U
  have hδ0 : 0 ≤ δ := norm_nonneg _
  have hβ0 : 0 ≤ β := norm_nonneg _
  -- the factors
  have hfac : ∀ u ∈ l, star (u : 𝔸) * U * u = A + star (u : 𝔸) * Δ * u := by
    intro u hu
    rw [hΔdef, mul_sub, sub_mul, hAinv u hu]
    abel
  have hprod : frameProd l U =
      ((l.map fun u : unitary 𝔸 => star (u : 𝔸) * Δ * u).map (A + ·)).prod := by
    rw [frameProd, List.map_map]
    congr 1
    exact List.map_congr_left hfac
  -- part 1 and 2: norms
  have hfacs : ∀ x ∈ l.map (fun u : unitary 𝔸 => star (u : 𝔸) * U * u), ‖x‖ ≤ 1 := by
    intro x hx
    obtain ⟨u, -, rfl⟩ := List.mem_map.1 hx
    rw [norm_star_mul_mul]
    exact hU
  obtain ⟨hP1, hP2⟩ := norm_list_prod_sub_one_le _ hfacs
  have hsum : ((l.map fun u : unitary 𝔸 => star (u : 𝔸) * U * u).map fun x => ‖x - 1‖).sum =
      K * β := by
    rw [List.map_map]
    have : ∀ u ∈ l, ((fun x : 𝔸 => ‖x - 1‖) ∘ fun u : unitary 𝔸 => star (u : 𝔸) * U * u) u =
        β := fun u _ => by
      change ‖star (u : 𝔸) * U * u - 1‖ = ‖U - 1‖
      rw [← norm_star_mul_mul u (U - 1), mul_sub, sub_mul, mul_one,
        Unitary.star_mul_self_of_mem u.property]
    rw [List.map_congr_left this, List.map_const', List.sum_replicate, nsmul_eq_mul]
  refine ⟨hP1, hsum ▸ hP2, ?_⟩
  -- part 3: the distance from the invariant operators
  have hds : ∀ d ∈ l.map (fun u : unitary 𝔸 => star (u : 𝔸) * Δ * u), ‖d‖ ≤ δ := by
    intro d hd
    obtain ⟨u, -, rfl⟩ := List.mem_map.1 hd
    rw [norm_star_mul_mul]
  obtain ⟨-, -, hR⟩ := norm_prod_add_sub_le hA hδ0 _ hds
  simp only [List.length_map] at hR
  have hE := norm_firstOrder_sub_frameSum_le hA Δ l hAinv
  rw [← hprod] at hR
  set Y := frameProd l U
  set F := firstOrder A (l.map fun u : unitary 𝔸 => star (u : 𝔸) * Δ * u)
  set Z := A ^ K + frameSum l (Δ * A ^ (K - 1))
  have hZ : IsFrameInvariant l Z := (hAinv.pow K).add (hl.2 _)
  have hne := hl.1
  have hYZ : Y - frameAvg l Y = (Y - Z) - frameAvg l (Y - Z) := by
    rw [frameAvg_sub, frameAvg_of_invariant hne hZ]
    abel
  have hYZn : ‖Y - Z‖ ≤ K ^ 2 * δ ^ 2 * (1 + δ) ^ K + K ^ 2 * (2 * ‖A - 1‖ * δ) := by
    have heq : Y - Z = (Y - A ^ K - F) + (F - frameSum l (Δ * A ^ (K - 1))) := by
      simp only [Z]
      abel
    rw [heq]
    exact (norm_add_le _ _).trans (add_le_add hR hE)
  -- auxiliary bounds
  have ha : ‖A - 1‖ ≤ β := by
    have : A - 1 = frameAvg l (U - 1) := by
      rw [frameAvg_sub, frameAvg_of_invariant hne (isFrameInvariant_one l)]
    rw [this]
    exact norm_frameAvg_le l _
  have hδ2 : δ ≤ 2 := by
    calc δ ≤ ‖U‖ + ‖A‖ := norm_sub_le _ _
      _ ≤ 2 := by linarith
  have hδβ : δ ≤ 2 * β := by
    have : Δ = (U - 1) - frameAvg l (U - 1) := by
      rw [frameAvg_sub, frameAvg_of_invariant hne (isFrameInvariant_one l), hΔdef]
      abel
    rw [show δ = ‖Δ‖ from rfl, this]
    exact norm_sub_frameAvg_le l _
  have hpow3 : (1 + δ) ^ K ≤ 3 ^ K := pow_le_pow_left₀ (by linarith) (by linarith) K
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  calc ‖Y - frameAvg l Y‖ = ‖(Y - Z) - frameAvg l (Y - Z)‖ := by rw [hYZ]
    _ ≤ 2 * ‖Y - Z‖ := norm_sub_frameAvg_le l _
    _ ≤ 2 * (K ^ 2 * δ ^ 2 * (1 + δ) ^ K + K ^ 2 * (2 * ‖A - 1‖ * δ)) := by gcongr
    _ ≤ 2 * (K ^ 2 * δ * (2 * β) * 3 ^ K + K ^ 2 * (2 * β * δ)) := by
        have h1 : δ ^ 2 * (1 + δ) ^ K ≤ δ * (2 * β) * 3 ^ K := by
          rw [sq, mul_assoc, mul_assoc δ (2 * β)]
          exact mul_le_mul_of_nonneg_left (mul_le_mul hδβ hpow3 (by positivity) (by positivity))
            hδ0
        have h2 : 2 * ‖A - 1‖ * δ ≤ 2 * β * δ := by gcongr
        nlinarith [sq_nonneg (K : ℝ)]
    _ = cddConst K * β * δ := by unfold cddConst; ring

/-- **The concatenated sequence improves order by order.** For a decoupling cycle of `K` frames
and a block evolution `U₀` with `‖U₀‖ ≤ 1`, level `n` of concatenated decoupling satisfies
`‖U_n - 1‖ ≤ K^n ‖U₀ - 1‖` and
`‖U_n - P(U_n)‖ ≤ 2 c_K^n K^{n(n-1)/2} ‖U₀ - 1‖^{n+1}`. -/
theorem cdd_bound {l : List (unitary 𝔸)} (hl : IsDecouplingCycle l) {U₀ : 𝔸} (hU : ‖U₀‖ ≤ 1)
    (n : ℕ) :
    ‖cddEvolution l U₀ n‖ ≤ 1 ∧ ‖cddEvolution l U₀ n - 1‖ ≤ l.length ^ n * ‖U₀ - 1‖ ∧
      ‖cddEvolution l U₀ n - frameAvg l (cddEvolution l U₀ n)‖ ≤
        2 * cddConst l.length ^ n * (l.length : ℝ) ^ (n * (n - 1) / 2) * ‖U₀ - 1‖ ^ (n + 1) := by
  set K := l.length
  set c := cddConst K
  have hc : 0 ≤ c := cddConst_nonneg K
  set β₀ := ‖U₀ - 1‖
  have hβ₀ : 0 ≤ β₀ := norm_nonneg _
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have main : ∀ n, ‖cddEvolution l U₀ n‖ ≤ 1 ∧ ‖cddEvolution l U₀ n - 1‖ ≤ K ^ n * β₀ ∧
      ‖cddEvolution l U₀ n - frameAvg l (cddEvolution l U₀ n)‖ ≤
        c ^ n * (K : ℝ) ^ (∑ j ∈ Finset.range n, j) * β₀ ^ n * (2 * β₀) := by
    intro n
    induction n with
    | zero =>
      refine ⟨hU, by simp [cddEvolution, β₀], ?_⟩
      simp only [cddEvolution, pow_zero, Finset.range_zero, Finset.sum_empty, one_mul]
      have := norm_sub_frameAvg_le l (U₀ - 1)
      rwa [frameAvg_sub, frameAvg_of_invariant hl.1 (isFrameInvariant_one l),
        show U₀ - 1 - (frameAvg l U₀ - 1) = U₀ - frameAvg l U₀ by abel] at this
    | succ n ih =>
      obtain ⟨h1, h2, h3⟩ := ih
      obtain ⟨g1, g2, g3⟩ := cdd_step hl h1
      refine ⟨g1, ?_, ?_⟩
      · calc _ ≤ K * ‖cddEvolution l U₀ n - 1‖ := g2
          _ ≤ K * (K ^ n * β₀) := by gcongr
          _ = K ^ (n + 1) * β₀ := by ring
      · calc _ ≤ c * ‖cddEvolution l U₀ n - 1‖ *
              ‖cddEvolution l U₀ n - frameAvg l (cddEvolution l U₀ n)‖ := g3
          _ ≤ c * (K ^ n * β₀) *
              (c ^ n * (K : ℝ) ^ (∑ j ∈ Finset.range n, j) * β₀ ^ n * (2 * β₀)) := by
              gcongr
          _ = c ^ (n + 1) * (K : ℝ) ^ (∑ j ∈ Finset.range (n + 1), j) * β₀ ^ (n + 1) *
              (2 * β₀) := by
              rw [Finset.sum_range_succ, pow_add]
              ring
  obtain ⟨h1, h2, h3⟩ := main n
  refine ⟨h1, h2, h3.trans (le_of_eq ?_)⟩
  rw [Finset.sum_range_id]
  ring

omit [NormOneClass 𝔸] in
/-- The free evolution `e^{-iτH}` of a self-adjoint Hamiltonian is unitary. -/
theorem freeEvolution_mem_unitary [CompleteSpace 𝔸] [StarModule ℂ 𝔸] {H : 𝔸}
    (hH : IsSelfAdjoint H) (τ : ℝ) : freeEvolution H τ ∈ unitary 𝔸 := by
  let : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℂ 𝔸
  refine NormedSpace.exp_mem_unitary_of_mem_skewAdjoint ?_
  rw [skewAdjoint.mem_iff, star_smul, hH.star_eq, ← neg_smul]
  congr 1
  simp [Complex.conj_ofReal]

omit [StarRing 𝔸] [CStarRing 𝔸] in
theorem norm_freeEvolution_sub_one_le [CompleteSpace 𝔸] (H : 𝔸) (τ : ℝ) :
    ‖freeEvolution H τ - 1‖ ≤ Real.exp (|τ| * ‖H‖) - 1 := by
  have h := norm_exp_sub_one_le ((-(Complex.I * τ)) • H)
  rw [norm_smul] at h
  simpa [freeEvolution] using h

/-- **Concatenated dynamical decoupling suppresses the system–bath coupling order by order**
(Khodjasteh–Lidar 2005). For a decoupling cycle of `K` frames and a self-adjoint Hamiltonian
`H`, level `n` of concatenation is within
`2 c_K^n K^{n(n-1)/2} (e^{|τ| ‖H‖} - 1)^{n+1}` of its twirl `P(U_n)`, an operator commuting with
all the frames (acting on the bath only). -/
theorem norm_cdd_sub_frameAvg_le [CompleteSpace 𝔸] [StarModule ℂ 𝔸] {l : List (unitary 𝔸)}
    (hl : IsDecouplingCycle l) {H : 𝔸} (hH : IsSelfAdjoint H) (τ : ℝ) (n : ℕ) :
    IsFrameInvariant l (frameAvg l (cddEvolution l (freeEvolution H τ) n)) ∧
      ‖cddEvolution l (freeEvolution H τ) n - frameAvg l (cddEvolution l (freeEvolution H τ) n)‖
        ≤ 2 * cddConst l.length ^ n * (l.length : ℝ) ^ (n * (n - 1) / 2) *
          (Real.exp (|τ| * ‖H‖) - 1) ^ (n + 1) := by
  have : Nontrivial 𝔸 := NormOneClass.nontrivial
  have hU : ‖freeEvolution H τ‖ ≤ 1 :=
    (CStarRing.norm_coe_unitary ⟨_, freeEvolution_mem_unitary hH τ⟩).le
  refine ⟨hl.isFrameInvariant_frameAvg _, (cdd_bound hl hU n).2.2.trans ?_⟩
  have hc := cddConst_nonneg l.length
  gcongr
  exact norm_freeEvolution_sub_one_le H τ

/-- **The CDD error bound `‖U_CDDₙ - U_ideal‖ ≤ C_n (τ‖H‖)^{n+1}`.** For `|τ| ‖H‖ ≤ 1`, level `n`
of concatenated decoupling is within `C_n (|τ| ‖H‖)^{n+1}` of a decoupled evolution, with
`C_n = 2^{n+2} c_K^n K^{n(n-1)/2}` independent of `τ` and `H`. -/
theorem norm_cdd_sub_frameAvg_le_pow [CompleteSpace 𝔸] [StarModule ℂ 𝔸] {l : List (unitary 𝔸)}
    (hl : IsDecouplingCycle l) {H : 𝔸} (hH : IsSelfAdjoint H) {τ : ℝ}
    (hτ : |τ| * ‖H‖ ≤ 1) (n : ℕ) :
    ‖cddEvolution l (freeEvolution H τ) n - frameAvg l (cddEvolution l (freeEvolution H τ) n)‖
      ≤ 2 ^ (n + 2) * cddConst l.length ^ n * (l.length : ℝ) ^ (n * (n - 1) / 2) *
        (|τ| * ‖H‖) ^ (n + 1) := by
  have h := (norm_cdd_sub_frameAvg_le hl hH τ n).2
  have hs : 0 ≤ |τ| * ‖H‖ := by positivity
  have he : Real.exp (|τ| * ‖H‖) - 1 ≤ 2 * (|τ| * ‖H‖) := by
    have := exp_sub_one_sub_le_sq hs hτ
    nlinarith
  have he0 : 0 ≤ Real.exp (|τ| * ‖H‖) - 1 := by
    linarith [Real.add_one_le_exp (|τ| * ‖H‖)]
  have hc := cddConst_nonneg l.length
  refine h.trans ?_
  calc 2 * cddConst l.length ^ n * (l.length : ℝ) ^ (n * (n - 1) / 2) *
        (Real.exp (|τ| * ‖H‖) - 1) ^ (n + 1)
      ≤ 2 * cddConst l.length ^ n * (l.length : ℝ) ^ (n * (n - 1) / 2) *
        (2 * (|τ| * ‖H‖)) ^ (n + 1) := by gcongr
    _ = _ := by rw [mul_pow, pow_succ 2 (n + 1)]; ring

end CDD

/-! ### Concatenated XY4 for one qubit -/

section QubitCDD

variable {b : Type} [Fintype b] [DecidableEq b]

open scoped Matrix.Norms.L2Operator

/-- The physical concatenated XY4 sequence: level `0` is the free evolution for `τ`, and level
`n + 1` is the XY4 sequence `Y U X U Y U X U` with the free evolutions replaced by level `n`. -/
noncomputable def cddXY4 (H : Matrix (ZMod 2 × b) (ZMod 2 × b) ℂ) (τ : ℝ) :
    ℕ → Matrix (ZMod 2 × b) (ZMod 2 × b) ℂ
  | 0 => freeEvolution H τ
  | n + 1 =>
    sysOp pauliY * cddXY4 H τ n * sysOp pauliX * cddXY4 H τ n * sysOp pauliY * cddXY4 H τ n *
      sysOp pauliX * cddXY4 H τ n

/-- The XY4 cycle in the toggling frame, for an arbitrary block `U`: up to the sign `-1` it is
`∏_{g ∈ (Y, Z, X, I)} g U g` (as for `xy4Evolution_eq`). -/
theorem xy4_cycle_eq (U : Matrix (ZMod 2 × b) (ZMod 2 × b) ℂ) :
    sysOp pauliY * U * sysOp pauliX * U * sysOp pauliY * U * sysOp pauliX * U =
      -frameProd xy4Frames U := by
  have hYZ : sysOp (b := b) pauliY * sysOp pauliZ = Complex.I • sysOp pauliX := by
    rw [sysOp_mul, pauliY_mul_pauliZ, sysOp_smul]
  have hZX : sysOp (b := b) pauliZ * sysOp pauliX = Complex.I • sysOp pauliY := by
    rw [sysOp_mul, pauliZ_mul_pauliX, sysOp_smul]
  simp only [frameProd, xy4Frames, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, star_pauliPulse_mul_mul]
  simp only [qubitPauli, Matrix.cons_val, sysOp_one, Matrix.one_mul, Matrix.mul_one]
  have : sysOp pauliY * U * sysOp pauliY * (sysOp pauliZ * U * sysOp pauliZ *
      (sysOp pauliX * U * sysOp pauliX * U)) =
      sysOp pauliY * U * (sysOp (b := b) pauliY * sysOp pauliZ) * U *
        (sysOp pauliZ * sysOp pauliX) * U * sysOp pauliX * U := by
    simp only [mul_assoc]
  rw [this, hYZ, hZX]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, Complex.I_mul_I, neg_one_smul, neg_mul,
    neg_neg]

theorem frameProd_xy4Frames_neg (U : Matrix (ZMod 2 × b) (ZMod 2 × b) ℂ) :
    frameProd xy4Frames (-U) = frameProd xy4Frames U := by
  simp only [frameProd, xy4Frames, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    mul_neg, neg_mul, neg_neg, mul_one]

/-- The physical concatenated XY4 sequence is the toggling-frame concatenation up to a sign. -/
theorem cddXY4_eq (H : Matrix (ZMod 2 × b) (ZMod 2 × b) ℂ) (τ : ℝ) (n : ℕ) :
    cddXY4 H τ n = cddEvolution xy4Frames (freeEvolution H τ) n ∨
      cddXY4 H τ n = -cddEvolution xy4Frames (freeEvolution H τ) n := by
  induction n with
  | zero => exact Or.inl rfl
  | succ n ih =>
    right
    rw [cddXY4, xy4_cycle_eq, cddEvolution]
    rcases ih with h | h <;> rw [h]
    rw [frameProd_xy4Frames_neg]

/-- The Pauli twirl of any operator is bath-only: `P(x) = 1 ⊗ B` with `B` the `I`-component of
`x`. -/
theorem frameAvg_xy4Frames (x : Matrix (ZMod 2 × b) (ZMod 2 × b) ℂ) :
    ∃ B : Matrix b b ℂ, frameAvg xy4Frames x = (1 : Matrix (ZMod 2) (ZMod 2) ℂ) ⊗ₖ B := by
  obtain ⟨B, rfl⟩ := exists_eq_pauliHamiltonian x
  refine ⟨B 0, ?_⟩
  have h := xy4_average B
  rw [frameAvg, frameSum, h, show (xy4Frames (b := b)).length = 4 from rfl, smul_smul]
  norm_num

theorem isFrameInvariant_one_kronecker (B : Matrix b b ℂ) :
    IsFrameInvariant xy4Frames ((1 : Matrix (ZMod 2) (ZMod 2) ℂ) ⊗ₖ B) := by
  intro u hu
  simp only [xy4Frames, List.mem_cons, List.not_mem_nil, or_false] at hu
  have key : ∀ v : Fin 4, star (pauliPulse (b := b) v : Matrix (ZMod 2 × b) (ZMod 2 × b) ℂ) *
      ((1 : Matrix (ZMod 2) (ZMod 2) ℂ) ⊗ₖ B) *
        (pauliPulse (b := b) v : Matrix (ZMod 2 × b) (ZMod 2 × b) ℂ) =
        (1 : Matrix (ZMod 2) (ZMod 2) ℂ) ⊗ₖ B := fun v => by
    have h2 := qubitBasis.op_mul_self v
    simp only [qubitBasis_op] at h2
    rw [star_pauliPulse_mul_mul, sysOp_mul_kronecker, kronecker_mul_sysOp, Matrix.mul_one, h2]
  rcases hu with rfl | rfl | rfl | rfl <;> exact key _

/-- **The XY4 frames form a decoupling cycle.** -/
theorem isDecouplingCycle_xy4Frames : IsDecouplingCycle (xy4Frames (b := b)) := by
  refine ⟨by simp [xy4Frames], fun x => ?_⟩
  obtain ⟨B, hB⟩ := frameAvg_xy4Frames x
  have hS : frameSum xy4Frames x = (4 : ℂ) • ((1 : Matrix (ZMod 2) (ZMod 2) ℂ) ⊗ₖ B) := by
    rw [← hB, frameAvg, show (xy4Frames (b := b)).length = 4 from rfl, smul_smul]
    norm_num
  rw [hS]
  intro u hu
  rw [mul_smul_comm, smul_mul_assoc, isFrameInvariant_one_kronecker B u hu]

/-- **Concatenated XY4 decouples a qubit from any bath order by order** (Khodjasteh–Lidar 2005).
For every system–bath Hamiltonian `H` of one qubit and every `τ` with `|τ| ‖H‖ ≤ 1`, the
physical XY4 sequence concatenated `n` times equals `1 ⊗ B` for some bath operator `B` up to an
error at most `C_n (|τ| ‖H‖)^{n+1}`, `C_n = 2^{n+2} c_4^n 4^{n(n-1)/2}` (operator norm). -/
theorem cddXY4_decouples [Nonempty b] {H : Matrix (ZMod 2 × b) (ZMod 2 × b) ℂ}
    (hH : H.IsHermitian) {τ : ℝ} (hτ : |τ| * ‖H‖ ≤ 1) (n : ℕ) :
    ∃ B : Matrix b b ℂ, ‖cddXY4 H τ n - (1 : Matrix (ZMod 2) (ZMod 2) ℂ) ⊗ₖ B‖ ≤
      2 ^ (n + 2) * cddConst 4 ^ n * (4 : ℝ) ^ (n * (n - 1) / 2) * (|τ| * ‖H‖) ^ (n + 1) := by
  have hsa : IsSelfAdjoint H := hH
  have h := norm_cdd_sub_frameAvg_le_pow (isDecouplingCycle_xy4Frames (b := b)) hsa hτ n
  have hlen : ((xy4Frames (b := b)).length : ℝ) = 4 := by norm_num [xy4Frames]
  rw [show (xy4Frames (b := b)).length = 4 from rfl] at h
  push_cast at h
  obtain ⟨B, hB⟩ := frameAvg_xy4Frames (cddEvolution xy4Frames (freeEvolution H τ) n)
  rcases cddXY4_eq H τ n with h' | h'
  · refine ⟨B, ?_⟩
    rw [h', ← hB]
    exact h
  · refine ⟨(-1 : ℂ) • B, ?_⟩
    rw [h', kronecker_smul, neg_one_smul, ← hB, ← norm_neg]
    convert h using 2
    abel

end QubitCDD

end DynamicalDecoupling

/-! ### Lower bounds on the cost of probabilistic error cancellation -/

namespace ErrorMitigation

open IndependentNoise

section Optimality

variable {n : Type} [Fintype n] [DecidableEq n] {ι : Type} [Fintype ι]

omit [DecidableEq n] in
/-- A quasi-probability representation of a linear map, as an identity of linear maps. -/
theorem eq_sum_of_isQuasiProbRep {Φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ}
    {N : ι → KrausFamily n n} {c : ι → ℝ} (h : IsQuasiProbRep Φ N c) :
    Φ = ∑ i, (c i : ℂ) • (N i).map :=
  LinearMap.ext fun ρ => by
    rw [h ρ, LinearMap.sum_apply]
    rfl

/-- **Optimality of PEC: the cost is at least the diamond norm of the map** (Temme–Bravyi–Gambetta;
Takagi 2021; Jiang–Wang–Wang 2021). If `Φ = ∑_i c_i N_i` with channels `N_i`, then
`‖Φ‖_◇ ≤ ∑_i |c_i| = γ`. Applied to the inverse `𝒩⁻¹` of a noise channel, no quasi-probability
decomposition into implementable channels costs less than `‖𝒩⁻¹‖_◇`. -/
theorem diamondNorm_le_gamma {Φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} {N : ι → KrausFamily n n}
    {c : ι → ℝ} (h : IsQuasiProbRep Φ N c) (hN : ∀ i, (N i).IsTP) : diamondNorm Φ ≤ gamma c := by
  rw [eq_sum_of_isQuasiProbRep h]
  refine (diamondNorm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [diamondNorm_smul, Complex.norm_real, Real.norm_eq_abs]
  calc |c i| * diamondNorm (N i).map ≤ |c i| * 1 :=
        mul_le_mul_of_nonneg_left (diamondNorm_map_le_one (hN i)) (abs_nonneg _)
    _ = |c i| := mul_one _

/-- **The inverse of a channel has diamond norm at least one**, so every quasi-probability
representation of it costs `γ ≥ ‖𝒩⁻¹‖_◇ ≥ 1`. -/
theorem one_le_diamondNorm_of_leftInverse [Nonempty n] {Φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ}
    {𝒩 : KrausFamily n n} (h𝒩 : 𝒩.IsTP) (hinv : ∀ σ, Φ (𝒩.map σ) = σ) : 1 ≤ diamondNorm Φ := by
  have hid : Φ ∘ₗ 𝒩.map = LinearMap.id := LinearMap.ext hinv
  have h1 := diamondNorm_comp_le Φ 𝒩.map
  rw [hid, diamondNorm_id] at h1
  calc (1 : ℝ) ≤ diamondNorm Φ * diamondNorm 𝒩.map := h1
    _ ≤ diamondNorm Φ * 1 :=
        mul_le_mul_of_nonneg_left (diamondNorm_map_le_one h𝒩) (diamondNorm_nonneg _)
    _ = diamondNorm Φ := mul_one _

/-- **Mitigating a composition costs at least its diamond norm**: if `Φ₁ = ∑ c_i N_i` and
`Φ₂ = ∑ d_j M_j`, the product decomposition of `Φ₂ ∘ Φ₁` (`IsQuasiProbRep.comp`) costs
`γ(d) γ(c) ≥ ‖Φ₂ ∘ Φ₁‖_◇`; for `L` gates the cost grows like `‖𝒩⁻¹‖_◇^L` at best. -/
theorem diamondNorm_comp_le_gamma {κ : Type} [Fintype κ] {Φ₁ Φ₂ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ}
    {N : ι → KrausFamily n n} {M : κ → KrausFamily n n} {c : ι → ℝ} {d : κ → ℝ}
    (h₁ : IsQuasiProbRep Φ₁ N c) (h₂ : IsQuasiProbRep Φ₂ M d) (hN : ∀ i, (N i).IsTP)
    (hM : ∀ j, (M j).IsTP) :
    diamondNorm (Φ₂ ∘ₗ Φ₁) ≤ gamma (fun x : κ × ι => d x.1 * c x.2) := by
  rw [gamma_mul]
  exact (diamondNorm_comp_le Φ₂ Φ₁).trans (mul_le_mul (diamondNorm_le_gamma h₂ hM)
    (diamondNorm_le_gamma h₁ hN) (diamondNorm_nonneg _) (gamma_nonneg _))

end Optimality

section Variance

variable {ι Ω : Type*} [Fintype ι] [Fintype Ω]

/-- **The second moment of the PEC estimator is `γ²`** for an observable with outcomes `±1`: every
sample has modulus exactly `γ`. -/
theorem sum_pecWeight_mul_sq_pecEstimator {c : ι → ℝ} (hγ : 0 < gamma c) {p : ι → Ω → ℝ}
    (hp1 : ∀ i, ∑ ω, p i ω = 1) {f : Ω → ℝ} (hf : ∀ ω, f ω ^ 2 = 1) :
    ∑ x, pecWeight c p x * pecEstimator c f x ^ 2 = gamma c ^ 2 := by
  have hterm : ∀ i ω, pecWeight c p (i, ω) * pecEstimator c f (i, ω) ^ 2 =
      gamma c * |c i| * p i ω := by
    intro i ω
    simp only [pecWeight, pecEstimator]
    have hs : |c i| * (SignType.sign (c i) : ℝ) ^ 2 = |c i| := by
      rcases lt_trichotomy (c i) 0 with h | h | h <;> simp [h]
    have hγ0 : gamma c ≠ 0 := hγ.ne'
    calc |c i| / gamma c * p i ω * (gamma c * (SignType.sign (c i) : ℝ) * f ω) ^ 2 =
        gamma c * (|c i| * (SignType.sign (c i) : ℝ) ^ 2) * p i ω * f ω ^ 2 := by
          field_simp
      _ = gamma c * |c i| * p i ω := by rw [hs, hf ω, mul_one]
  rw [Fintype.sum_prod_type]
  simp only [hterm, ← Finset.mul_sum, hp1, mul_one]
  rw [sq]
  rfl

/-- **The variance of the PEC estimator is `γ² - t²`** for an observable with outcomes `±1`,
where `t = ∑_i c_i E_i` is the mitigated (ideal) expectation value. -/
theorem variance_pecEstimator_eq {c : ι → ℝ} (hγ : 0 < gamma c) {p : ι → Ω → ℝ}
    (hp1 : ∀ i, ∑ ω, p i ω = 1) {f : Ω → ℝ} (hf : ∀ ω, f ω ^ 2 = 1) :
    variance (pecWeight c p) (pecEstimator c f) = gamma c ^ 2 - (∑ i, c i * mean (p i) f) ^ 2 := by
  rw [variance_eq _ (sum_pecWeight hγ hp1), sum_pecWeight_mul_sq_pecEstimator hγ hp1 hf,
    mean_pecEstimator hγ]

variable {n : Type} [Fintype n] [DecidableEq n] {κ : Type} [Fintype κ]

/-- **The PEC variance is at least `‖Φ‖_◇² - t²`**: for an observable with outcomes `±1`, the
estimator built from any quasi-probability representation `Φ = ∑_i c_i N_i` by channels has
variance at least the squared diamond norm of `Φ` minus the squared ideal value. -/
theorem variance_pecEstimator_ge {Φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ}
    {N : κ → KrausFamily n n} {c : κ → ℝ} (h : IsQuasiProbRep Φ N c) (hN : ∀ i, (N i).IsTP)
    (hγ : 0 < gamma c) {p : κ → Ω → ℝ} (hp1 : ∀ i, ∑ ω, p i ω = 1) {f : Ω → ℝ}
    (hf : ∀ ω, f ω ^ 2 = 1) :
    diamondNorm Φ ^ 2 - (∑ i, c i * mean (p i) f) ^ 2 ≤
      variance (pecWeight c p) (pecEstimator c f) := by
  rw [variance_pecEstimator_eq hγ hp1 hf]
  have := pow_le_pow_left₀ (diamondNorm_nonneg Φ) (diamondNorm_le_gamma h hN) 2
  linarith

/-- **The mean of `N` PEC samples has variance at least `(‖Φ‖_◇² - t²)/N`.** -/
theorem variance_sampleMean_pec_ge {Φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ}
    {N : κ → KrausFamily n n} {c : κ → ℝ} (h : IsQuasiProbRep Φ N c) (hN : ∀ i, (N i).IsTP)
    (hγ : 0 < gamma c) {p : κ → Ω → ℝ} (hp1 : ∀ i, ∑ ω, p i ω = 1) {f : Ω → ℝ}
    (hf : ∀ ω, f ω ^ 2 = 1) {Ns : ℕ} (hNs : 0 < Ns) :
    (diamondNorm Φ ^ 2 - (∑ i, c i * mean (p i) f) ^ 2) / Ns ≤
      variance (prodWeight (pecWeight c p) Ns) (sampleMean (pecEstimator c f) Ns) := by
  rw [variance_sampleMean (sum_pecWeight hγ hp1) hNs]
  have hN' : (0 : ℝ) < Ns := by exact_mod_cast hNs
  exact div_le_div_of_nonneg_right (variance_pecEstimator_ge h hN hγ hp1 hf) hN'.le

/-- **Sample-count lower bound for PEC** (Temme–Bravyi–Gambetta; Takagi–Endo–Minagawa–Gu): if the
mean of `N` PEC samples estimates the ideal value `t` with mean-square error at most `ε²`, then
`N ≥ (‖Φ‖_◇² - t²)/ε²`. For the inverse of a noise channel the sample cost grows at least like
the squared diamond norm of the inverse map: `N = Ω(‖𝒩⁻¹‖_◇²/ε²)` (whenever `|t|` stays below
`‖𝒩⁻¹‖_◇`), and for `L` gates like `‖𝒩⁻¹‖_◇^{2L}`. -/
theorem pec_samples_ge {Φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ}
    {N : κ → KrausFamily n n} {c : κ → ℝ} (h : IsQuasiProbRep Φ N c) (hN : ∀ i, (N i).IsTP)
    (hγ : 0 < gamma c) {p : κ → Ω → ℝ} (hp1 : ∀ i, ∑ ω, p i ω = 1) {f : Ω → ℝ}
    (hf : ∀ ω, f ω ^ 2 = 1) {Ns : ℕ} (hNs : 0 < Ns) {ε : ℝ} (hε : 0 < ε)
    (hacc : variance (prodWeight (pecWeight c p) Ns) (sampleMean (pecEstimator c f) Ns) ≤
      ε ^ 2) :
    (diamondNorm Φ ^ 2 - (∑ i, c i * mean (p i) f) ^ 2) / ε ^ 2 ≤ Ns := by
  have h1 := (variance_sampleMean_pec_ge h hN hγ hp1 hf hNs).trans hacc
  have hN' : (0 : ℝ) < Ns := by exact_mod_cast hNs
  rw [div_le_iff₀ hN'] at h1
  rw [div_le_iff₀ (by positivity)]
  linarith

end Variance

/-! ### Pauli noise: the standard decomposition is optimal -/

section PauliOptimality

open BellPair HermitianErrorBasis
open scoped Matrix.Norms.L2Operator ComplexOrder

variable {V n : Type} [Fintype V] [DecidableEq V] [Fintype n] [DecidableEq n]
  (F : HermitianErrorBasis V n)

omit [DecidableEq n] in
theorem trace_submatrix_equiv {m : Type} [Fintype m] (M : Matrix m m ℂ) (e : m ≃ m) :
    (M.submatrix e e).trace = M.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
  exact Equiv.sum_comp e fun i => M i i

/-- The block of `|Φ⁺⟩⟨Φ⁺|` at the reference indices `r, r'` is `d⁻¹ |r⟩⟨r'|`. -/
theorem blk_phiPlus (r r' : n) :
    blk (vecMulVec (phiPlus n) (star (phiPlus n))) r r' =
      (amp n * amp n) • Matrix.single r r' (1 : ℂ) := by
  ext i j
  simp only [blk, Matrix.of_apply, vecMulVec_apply, Pi.star_apply, phiPlus, Matrix.smul_apply,
    Matrix.single_apply, smul_eq_mul]
  rcases eq_or_ne i r with rfl | hi <;> rcases eq_or_ne j r' with rfl | hj <;>
    simp [*, Ne.symm, star_amp]

omit [DecidableEq n] in
theorem mul_single_mul_apply [DecidableEq n] (A B : Matrix n n ℂ) (r r' a b : n) :
    (A * Matrix.single r r' (1 : ℂ) * B) a b = A a r * B r' b := by
  rw [Matrix.mul_apply, Finset.sum_eq_single r' (fun j _ hj => by
    rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hj, zero_mul]) (by simp)]
  rw [Matrix.mul_single_apply_same, mul_one]

/-- **The Choi matrix of a Pauli map is Bell-diagonal**: applying `ρ ↦ ∑_v c_v σ_v ρ σ_v` to the
first half of `|Φ⁺⟩⟨Φ⁺|` gives the Bell-diagonal operator `∑_v c_v |Φ_v⟩⟨Φ_v|` with the two
halves exchanged. -/
theorem blockExt_pauliMap_phiPlus (c : V → ℂ) :
    blockExt (pauliMap F c) n (vecMulVec (phiPlus n) (star (phiPlus n))) =
      (F.bellDiag c).submatrix (Equiv.prodComm n n) (Equiv.prodComm n n) := by
  ext ⟨a, r⟩ ⟨b, r'⟩
  have hstar : ∀ v, star (F.op v b r') = F.op v r' b := fun v => by
    rw [← conjTranspose_apply, F.conjTranspose_op]
  rw [blockExt_apply, blk_phiPlus, pauliMap_apply, Matrix.submatrix_apply, bellDiag,
    Matrix.sum_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Matrix.smul_apply, Matrix.smul_apply, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply,
    mul_single_mul_apply]
  simp only [Equiv.prodComm_apply, Prod.swap_prod_mk, vecMulVec_apply, Pi.star_apply, bellVec,
    bellOf_apply, star_mul', star_amp, hstar, smul_eq_mul]
  ring

omit [DecidableEq V] [DecidableEq n] in
/-- The trace norm of `|Φ⁺⟩⟨Φ⁺|` is one. -/
theorem rectangularTraceNorm_phiPlus [DecidableEq n] [Nonempty n] :
    rectangularTraceNorm (vecMulVec (phiPlus n) (star (phiPlus n))) = 1 := by
  rw [rectangularTraceNorm_eq_re_trace_of_posSemidef (posSemidef_vecMulVec_self_star _),
    trace_vecMulVec, dotProduct_comm, ← bellOf_one, star_bellOf_dotProduct,
    Matrix.conjTranspose_one, Matrix.one_mul, Matrix.trace_one]
  rw [inv_mul_cancel₀ (HermitianErrorBasis.cardC_ne_zero n)]
  simp

theorem bellDiag_mul_bellDiag_mulVec [Nonempty n] (c d : V → ℂ) (w : V) :
    (F.bellDiag c * F.bellDiag d) *ᵥ F.bellVec w = (c w * d w) • F.bellVec w := by
  rw [← Matrix.mulVec_mulVec, bellDiag_mulVec_bellVec, Matrix.mulVec_smul,
    bellDiag_mulVec_bellVec, smul_smul, mul_comm]

/-- An operator is determined by its action on the Bell basis. -/
theorem eq_of_mulVec_bellVec [Nonempty n] {M N : Matrix (n × n) (n × n) ℂ}
    (h : ∀ w, M *ᵥ F.bellVec w = N *ᵥ F.bellVec w) : M = N := by
  have key : ∀ P : Matrix (n × n) (n × n) ℂ,
      P = ∑ w, vecMulVec (P *ᵥ F.bellVec w) (star (F.bellVec w)) := fun P => by
    conv_lhs => rw [← Matrix.mul_one P, ← F.sum_vecMulVec_bellVec, Matrix.mul_sum]
    simp only [mul_vecMulVec]
  rw [key M, key N]
  simp only [h]

theorem conjTranspose_bellDiag (c : V → ℂ) : (F.bellDiag c)ᴴ = F.bellDiag (star c) := by
  simp only [bellDiag, conjTranspose_sum, conjTranspose_smul, conjTranspose_vecMulVec,
    star_star, Pi.star_apply]

/-- A Bell-diagonal operator with unimodular weights is unitary. -/
theorem bellDiag_mem_unitaryGroup [Nonempty n] {s : V → ℂ} (hs : ∀ v, star (s v) * s v = 1) :
    F.bellDiag s ∈ unitaryGroup (n × n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_bellDiag]
  refine eq_of_mulVec_bellVec F fun w => ?_
  rw [bellDiag_mul_bellDiag_mulVec, Matrix.one_mulVec, Pi.star_apply, mul_comm, hs w, one_smul]

theorem trace_bellDiag_mul_bellDiag [Nonempty n] (c d : V → ℂ) :
    (F.bellDiag c * F.bellDiag d).trace = ∑ v, c v * d v := by
  rw [bellDiag, Finset.sum_mul, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Matrix.smul_mul, Matrix.trace_smul, Matrix.trace_mul_comm, mul_vecMulVec,
    trace_vecMulVec, bellDiag_mulVec_bellVec, smul_dotProduct, dotProduct_comm,
    F.star_bellVec_dotProduct]
  simp

/-- The unimodular phase of `c`: `c̄ / |c|`, and `1` for `c = 0`. -/
noncomputable def phaseOf (c : ℂ) : ℂ :=
  if c = 0 then 1 else star c / (‖c‖ : ℂ)

theorem star_phaseOf_mul (c : ℂ) : star (phaseOf c) * phaseOf c = 1 := by
  unfold phaseOf
  split_ifs with h
  · simp
  · have hn : (‖c‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 h
    rw [star_div₀, star_star, Complex.star_def, Complex.conj_ofReal, div_mul_div_comm,
      Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    field_simp

theorem mul_phaseOf (c : ℂ) : c * phaseOf c = (‖c‖ : ℂ) := by
  unfold phaseOf
  split_ifs with h
  · simp [h]
  · have hn : (‖c‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 h
    rw [mul_div_assoc', Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    field_simp

/-- **The diamond norm of a Pauli map is the `ℓ¹` norm of its weights**:
`‖ρ ↦ ∑_v c_v σ_v ρ σ_v‖_◇ = ∑_v |c_v|`. The upper bound decomposes the map into unitary
channels; the lower bound tests it on `|Φ⁺⟩⟨Φ⁺|` against the unitary `∑_v phase(c_v) |Φ_v⟩⟨Φ_v|`
(with the halves exchanged). -/
theorem diamondNorm_pauliMap [Nonempty n] (c : V → ℂ) :
    diamondNorm (pauliMap F c) = ∑ v, ‖c v‖ := by
  refine le_antisymm ?_ ?_
  · have hrep : pauliMap F c = ∑ v, c v • (KrausFamily.single (F.op v)).map :=
      LinearMap.ext fun ρ => by
        rw [pauliMap_eq_sum_single, LinearMap.sum_apply]
        rfl
    rw [hrep]
    refine (diamondNorm_sum_le _ _).trans (Finset.sum_le_sum fun v _ => ?_)
    rw [diamondNorm_smul]
    have hTP : (KrausFamily.single (F.op v)).IsTP := by
      change (KrausFamily.single (F.op v)).effect = 1
      rw [KrausFamily.effect_single, F.conjTranspose_op, F.op_mul_self]
    calc ‖c v‖ * diamondNorm (KrausFamily.single (F.op v)).map ≤ ‖c v‖ * 1 :=
          mul_le_mul_of_nonneg_left (diamondNorm_map_le_one hTP) (norm_nonneg _)
      _ = ‖c v‖ := mul_one _
  · set s : V → ℂ := fun v => phaseOf (c v)
    set Y := vecMulVec (phiPlus n) (star (phiPlus n))
    set X := blockExt (pauliMap F c) n Y
    set W := (F.bellDiag s).submatrix (Equiv.prodComm n n) (Equiv.prodComm n n)
    have hW : W ∈ unitaryGroup (n × n) ℂ := by
      have h := bellDiag_mem_unitaryGroup F (s := s) fun v => star_phaseOf_mul (c v)
      rw [Matrix.mem_unitaryGroup_iff] at h ⊢
      rw [star_eq_conjTranspose, conjTranspose_submatrix, ← star_eq_conjTranspose,
        submatrix_mul_equiv (e₂ := Equiv.prodComm n n), h]
      exact submatrix_one_equiv (Equiv.prodComm n n)
    have htr : (X * W).trace = ∑ v, (‖c v‖ : ℂ) := by
      rw [show X = _ from blockExt_pauliMap_phiPlus F c,
        submatrix_mul_equiv (e₂ := Equiv.prodComm n n),
        trace_submatrix_equiv _ (Equiv.prodComm n n), trace_bellDiag_mul_bellDiag]
      exact Finset.sum_congr rfl fun v _ => mul_phaseOf (c v)
    have h1 := Matrix.norm_trace_mul_le_l2_opNorm_mul_rectangularTraceNorm X W
    have h2 : ‖W‖ ≤ 1 := Matrix.l2_opNorm_unitary_le_one hW
    have h3 := rectangularTraceNorm_blockExt_self_le (pauliMap F c) Y
    rw [rectangularTraceNorm_phiPlus, mul_one] at h3
    have h4 : ‖(X * W).trace‖ = ∑ v, ‖c v‖ := by
      rw [htr, ← Complex.ofReal_sum, Complex.norm_real, Real.norm_of_nonneg
        (Finset.sum_nonneg fun v _ => norm_nonneg _)]
    have h5 : 0 ≤ rectangularTraceNorm X := rectangularTraceNorm_nonneg _
    calc ∑ v, ‖c v‖ = ‖(X * W).trace‖ := h4.symm
      _ ≤ ‖W‖ * rectangularTraceNorm X := h1
      _ ≤ 1 * rectangularTraceNorm X := mul_le_mul_of_nonneg_right h2 h5
      _ ≤ diamondNorm (pauliMap F c) := by rw [one_mul]; exact h3

/-- **For Pauli noise the standard PEC decomposition is optimal** (Takagi 2021). If the Pauli
channel `E_p` has nonzero eigenvalues, its inverse is `ρ ↦ ∑_v q_v σ_v ρ σ_v` with
`q = invCoeff F λ` (`ErrorMitigation.pauliMap_invCoeff_comp`), and every quasi-probability
representation of this inverse by channels costs at least `∑_v |q_v|`, the cost of the standard
decomposition into Pauli conjugations: `γ ≥ ‖E_p⁻¹‖_◇ = ∑_v |q_v|`. -/
theorem sum_norm_invCoeff_le_gamma [Nonempty n] {p : V → ℝ} {κ : Type} [Fintype κ]
    {N : κ → KrausFamily n n} {c : κ → ℝ}
    (h : IsQuasiProbRep (pauliMap F (invCoeff F (F.eigenvalue p))) N c)
    (hN : ∀ i, (N i).IsTP) : ∑ v, ‖invCoeff F (F.eigenvalue p) v‖ ≤ gamma c := by
  rw [← diamondNorm_pauliMap F]
  exact diamondNorm_le_gamma h hN

end PauliOptimality

/-! ### The depolarizing channel -/

section DepolarizingOptimality

/-- The inverse of the depolarizing channel as a linear map: the Pauli map with weights
`(a, b, b, b)`. -/
noncomputable def depolInverseMap (p : ℝ) :
    Matrix (ZMod 2) (ZMod 2) ℂ →ₗ[ℂ] Matrix (ZMod 2) (ZMod 2) ℂ :=
  pauliMap qubitBasis fun v => ((![depolA p, depolB p, depolB p, depolB p] v : ℝ) : ℂ)

theorem depolInverseMap_apply (p : ℝ) (ρ : Matrix (ZMod 2) (ZMod 2) ℂ) :
    depolInverseMap p ρ = depolInverse p ρ := by
  rw [isQuasiProbRep_depolInverse p ρ, depolInverseMap, pauliMap_eq_sum_single]
  simp only [qubitBasis_op]

/-- **The diamond norm of the inverse depolarizing channel** is `(3 + 2p)/(3 - 4p)` for
`0 ≤ p < 3/4`: the standard decomposition into Pauli conjugations
(`ErrorMitigation.gamma_depolInverse`) is optimal. -/
theorem diamondNorm_depolInverseMap {p : ℝ} (hp : 0 ≤ p) (hp34 : p < 3 / 4) :
    diamondNorm (depolInverseMap p) = (3 + 2 * p) / (3 - 4 * p) := by
  rw [depolInverseMap, diamondNorm_pauliMap, ← gamma_depolInverse hp hp34, gamma]
  simp only [Complex.norm_real, Real.norm_eq_abs]

/-- **Every PEC decomposition of the inverse depolarizing channel costs at least
`(3 + 2p)/(3 - 4p)`**, and with outcomes `±1` the mean of `N` samples has variance at least
`(((3 + 2p)/(3 - 4p))² - t²)/N`. -/
theorem depolarizing_pec_lower_bound {p : ℝ} (hp : 0 ≤ p) (hp34 : p < 3 / 4) {κ Ω : Type}
    [Fintype κ] [Fintype Ω] {N : κ → KrausFamily (ZMod 2) (ZMod 2)} {c : κ → ℝ}
    (h : IsQuasiProbRep (depolInverse p) N c) (hN : ∀ i, (N i).IsTP) (hγ : 0 < gamma c)
    {q : κ → Ω → ℝ} (hq1 : ∀ i, ∑ ω, q i ω = 1) {f : Ω → ℝ} (hf : ∀ ω, f ω ^ 2 = 1) {Ns : ℕ}
    (hNs : 0 < Ns) :
    (3 + 2 * p) / (3 - 4 * p) ≤ gamma c ∧
      (((3 + 2 * p) / (3 - 4 * p)) ^ 2 - (∑ i, c i * mean (q i) f) ^ 2) / Ns ≤
        variance (prodWeight (pecWeight c q) Ns) (sampleMean (pecEstimator c f) Ns) := by
  have h' : IsQuasiProbRep (depolInverseMap p) N c := fun ρ => by
    rw [depolInverseMap_apply]
    exact h ρ
  rw [← diamondNorm_depolInverseMap hp hp34]
  exact ⟨diamondNorm_le_gamma h' hN, variance_sampleMean_pec_ge h' hN hγ hq1 hf hNs⟩

end DepolarizingOptimality

end ErrorMitigation
