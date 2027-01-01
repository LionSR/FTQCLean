/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.NonMarkovian.CollectiveCoupling
import FTQCLean.FT.Hamiltonian.NonMarkovian.KBodyThreshold

/-!
# Continuum limit and qubit-level eq. (4) for Preskill's `k`-body correlated noise

J. Preskill, *Sufficient condition on noise correlations for scalable quantum computing*,
Quantum Inf. Comput. 13, 181–194 (2013), `arXiv:1207.6131`, derives a local boundedness bound on
fault-path operators under `k`-qubit system–bath couplings by passing to the continuum limit
`Δ = 1 / K → 0` of a fine-step Trotter expansion (eqs. (18)–(21)) from the qubit-level noise
strengths `η̃^{(k)}₁ = max_{i₁} ∑_{i₂…i_k} ‖H^{(k)}_{i₁…i_k}‖ t₀` (eq. (4)) of the Hamiltonian
`H_SB = ∑_k (1 / k!) ∑_{i₁…i_k} H^{(k)}_{i₁…i_k}`.

`FTQCLean/FT/Hamiltonian/NonMarkovian/KBodyThreshold.lean` proves Preskill's Theorem 1 and the two
sharper rates (`2 m α` for `f_k = 1`, `4 m α` for `f_k = k!`) for a finite fine-step product under a
per-location form of eq. (4). This file discharges both remaining steps:

1. **Continuum limit (`Δ = 1 / K → 0`, Preskill eqs. (18)–(21))** for stepwise-continuous
   self-adjoint Hamiltonians in any `CStarAlgebra A`:
   * `NonMarkovianLimit.isLocallyBounded_kbody_limitW` and
     `NonMarkovianLimit.isLocallyBounded_kbody_collectiveW`: weighted `k`-body local boundedness
     for the continuum limit fault-path operators (with optional unitary insertion `V`), obtained
     directly as the `K → ∞` limit of `KBodyThreshold.kbody_isLocallyBounded_gen` via
     `NonMarkovianLimit.sum_fineW_eq_coverWeight` and `NonMarkovianModel.sum_norm_fineX_sub_one_le`.
   * `NonMarkovianLimit.preskill_theorem1_collectiveW`: Preskill's Theorem 1 in continuous time.
   * `NonMarkovianLimit.kbody_rate_two_m_alpha_collectiveW`: rate `2 m α` for `f_k = 1` in
     continuous time.
   * `NonMarkovianLimit.kbody_rate_four_m_alpha_collectiveW`: rate `4 m α` for `f_k = k!`
     (Preskill's Corollary 2 at `p = 0`) in continuous time.

2. **Exact derivation from Preskill's literal qubit-level eq. (4)**:
   * `KBodyThreshold.card_emb_image_eq` and `KBodyThreshold.card_emb_zero_image_eq`: exact
     combinatorial counts `k!` and `(k - 1)!` of injective `k`-tuples with fixed image (and fixed
     first qubit `q₀`).
   * `KBodyThreshold.sum_ordered_eq_sum_subsets`:
     `((k.factorial : ℂ)⁻¹) • ∑ t : Fin k ↪ Q, H (univ.image t) = ∑ S with #S = k, H S`,
     identifying Preskill's ordered Hamiltonian `H_SB = ∑_k (1/k!) ∑_{i₁…i_k} H^{(k)}_{i₁…i_k}`
     with the sum over unordered `k`-qubit subsets.
   * `KBodyThreshold.sum_subset_norm_le_of_eq4`: Preskill's literal eq. (4)
     `∑_{t : Fin (i+1) ↪ Q, t 0 = q₀} str (univ.image t) ≤ η` implies the unordered per-qubit bound
     `∑_{S : q₀ ∈ S, #S = i+1} str S ≤ η / i!`.
   * `KBodyThreshold.sum_ordered_norm_le_of_eq4`: the same bound without symmetry of `H^{(k)}`,
     provided eq. (4) holds uniformly across all `k` argument slots.
-/

open Finset

/-! ### Part 1: Continuum limit (`Δ = 1 / K → 0`) of the weighted `k`-body covering bound -/

namespace NonMarkovianLimit

open NonMarkovianModel FaultPathExpansion KBodyThreshold

section KBodyLimit

variable {A : Type*} [CStarAlgebra A] {r : ℕ} {HS HB : ℝ → A} {h : Fin (r + 1) → ℝ → A}
  {Loc : Type*} [Fintype Loc] [DecidableEq Loc] {ev : ℕ → Fin (r + 1) → Finset Loc} {D c : ℕ}

/-- **Continuum limit of `KBodyThreshold.kbody_isLocallyBounded_gen`** (Preskill, arXiv:1207.6131,
eqs. (18)–(21)), without an operator inserted: for stepwise-continuous self-adjoint Hamiltonians,
if term `a` during step `j < D` has norm at most `str j a`, acts on `#(ev j a) ≤ κ j a` locations
with `1 ≤ κ j a ≤ Kmax`, and per-location per-size sums satisfy `≤ m * η i / i!`, then the
continuum-limit collective fault-path operators are locally bounded with any rate `ε > 0` meeting
the weighted covering inequality `∑_{i < Kmax} (m * η i / i!) * W (i + 1) ≤ 1`. -/
theorem isLocallyBounded_kbody_limitW_gen [Nontrivial A] (hD : 1 ≤ D)
    (hHS : ∀ s, IsSelfAdjoint (HS s)) (hHB : ∀ s, IsSelfAdjoint (HB s))
    (hh : ∀ a s, IsSelfAdjoint (h a s)) (hcS : IsStepwiseContinuous HS D)
    (hcB : IsStepwiseContinuous HB D) (hch : ∀ a, IsStepwiseContinuous (h a) D)
    {str : ℕ → Fin (r + 1) → ℝ}
    (hstr : ∀ j < D, ∀ a, ∀ x ∈ Set.Ico (0 : ℝ) 1, ‖h a (j + x)‖ ≤ str j a)
    {κ : ℕ → Fin (r + 1) → ℕ} {Kmax : ℕ}
    (hκ : ∀ j < D, ∀ a, 1 ≤ κ j a ∧ κ j a ≤ Kmax)
    (hsupp : ∀ j < D, ∀ a, #(ev j a) ≤ κ j a) {m : ℝ} {η : ℕ → ℝ}
    (hη : ∀ l, ∀ i < Kmax,
      ∑ p ∈ range D ×ˢ univ with l ∈ ev p.1 p.2 ∧ κ p.1 p.2 = i + 1, str p.1 p.2 ≤
        m * η i / i.factorial)
    {ε : ℝ} (hε : 0 < ε) (W : ℕ → ℝ) (hW0 : ∀ k, 0 ≤ W k)
    (hW : ∀ s k, 1 ≤ s → s ≤ k → wt ε s ≤ W k)
    (hsum : ∑ i ∈ range Kmax, m * η i / i.factorial * W (i + 1) ≤ 1) :
    IsLocallyBounded (fun Φ => ∑ F : Finset (Finset Loc) with F.biUnion id = Φ,
      limitW HS HB h ev D F) fun _ => ε := by
  classical
  intro S
  have hf : Filter.Tendsto (fun K : ℕ => ‖∑ Φ with S ⊆ Φ, ∑ F : Finset (Finset Loc)
      with F.biUnion id = Φ, fineW HS HB h ev D (K + 1) F‖) Filter.atTop
      (nhds ‖∑ Φ with S ⊆ Φ, ∑ F : Finset (Finset Loc) with F.biUnion id = Φ,
        limitW HS HB h ev D F‖) :=
    ((tendsto_finsetSum _ fun Φ _ => tendsto_finsetSum _ fun F _ =>
      tendsto_fineW_of_stepwise hD hcS hcB hch F).comp (Filter.tendsto_add_atTop_nat 1)).norm
  refine le_of_tendsto' hf fun K => ?_
  simp only [sum_fineW_eq_coverWeight]
  have hK := Nat.succ_pos K
  have hlt : ∀ k : Fin (D * (K + 1) * (r + 1)), fstep r (D * (K + 1)) k / (K + 1) < D := fun k =>
    (Nat.div_lt_iff_lt_mul hK).2 (fstep_lt k (Nat.mul_pos hD hK))
  let evκ : ℕ → Fin (r + 1) → Finset Loc × ℕ := fun j a => (ev j a, κ j a)
  exact KBodyThreshold.kbody_isLocallyBounded_gen _
    (norm_interleavedProduct_le fun k => norm_fineG_le HS HB hHS hHB k)
    (fineLoc ev D (K + 1)) (fun k => fineX h D (K + 1) k)
    (fun _ => norm_stepExp_le_one (hh _ _) _)
    (fineLoc κ D (K + 1))
    (fun k => hκ _ (hlt k) _)
    (fun k => hsupp _ (hlt k) _)
    m η
    (fun l i hi => (sum_norm_fineX_sub_one_le h evκ hD hK hh hstr
      (fun p => l ∈ p.1 ∧ p.2 = i + 1)).trans (hη l i hi))
    hε W hW0 hW hsum S

/-- **Continuum limit of the weighted `k`-body covering bound with a unitary operator `V` inserted
before time step `c`**. -/
theorem isLocallyBounded_kbody_collectiveW_gen [Nontrivial A] (hD : 1 ≤ D) (hc : c ≤ D)
    (hHS : ∀ s, IsSelfAdjoint (HS s)) (hHB : ∀ s, IsSelfAdjoint (HB s))
    (hh : ∀ a s, IsSelfAdjoint (h a s)) (hcS : IsStepwiseContinuous HS D)
    (hcB : IsStepwiseContinuous HB D) (hch : ∀ a, IsStepwiseContinuous (h a) D)
    {str : ℕ → Fin (r + 1) → ℝ}
    (hstr : ∀ j < D, ∀ a, ∀ x ∈ Set.Ico (0 : ℝ) 1, ‖h a (j + x)‖ ≤ str j a)
    {κ : ℕ → Fin (r + 1) → ℕ} {Kmax : ℕ}
    (hκ : ∀ j < D, ∀ a, 1 ≤ κ j a ∧ κ j a ≤ Kmax)
    (hsupp : ∀ j < D, ∀ a, #(ev j a) ≤ κ j a) {m : ℝ} {η : ℕ → ℝ}
    (hη : ∀ l, ∀ i < Kmax,
      ∑ p ∈ range D ×ˢ univ with l ∈ ev p.1 p.2 ∧ κ p.1 p.2 = i + 1, str p.1 p.2 ≤
        m * η i / i.factorial)
    {ε : ℝ} (hε : 0 < ε) (W : ℕ → ℝ) (hW0 : ∀ k, 0 ≤ W k)
    (hW : ∀ s k, 1 ≤ s → s ≤ k → wt ε s ≤ W k)
    (hsum : ∑ i ∈ range Kmax, m * η i / i.factorial * W (i + 1) ≤ 1)
    {V : A} (hV : V ∈ unitary A) :
    IsLocallyBounded (fun Φ => collectiveW HS HB h ev D c Φ V) fun _ => ε := by
  intro S
  have h1 := isLocallyBounded_kbody_limitW_gen (ev := ev) (HS := conjFrom c V HS)
    (HB := conjFrom c V HB) (h := fun a => conjFrom c V (h a)) hD (isSelfAdjoint_conjFrom hHS V)
    (isSelfAdjoint_conjFrom hHB V) (fun a => isSelfAdjoint_conjFrom (hh a) V) (hcS.conjFrom V)
    (hcB.conjFrom V) (fun a => (hch a).conjFrom V)
    (fun j hj a x hx => (norm_conjFrom_le hV (h a) _).trans (hstr j hj a x hx))
    hκ hsupp hη hε W hW0 hW hsum S
  simp only [collectiveW, LinearMap.sum_apply, cutW_eq_mul hc hcS hcB hch hV, ← mul_sum]
  rwa [CStarRing.norm_mem_unitary_mul _ hV]

/-- Continuum limit of `KBodyThreshold.kbody_isLocallyBounded` (any `ε > 0`, with unitary
insertion `V`). -/
theorem isLocallyBounded_kbody_collectiveW [Nontrivial A] (hD : 1 ≤ D) (hc : c ≤ D)
    (hHS : ∀ s, IsSelfAdjoint (HS s)) (hHB : ∀ s, IsSelfAdjoint (HB s))
    (hh : ∀ a s, IsSelfAdjoint (h a s)) (hcS : IsStepwiseContinuous HS D)
    (hcB : IsStepwiseContinuous HB D) (hch : ∀ a, IsStepwiseContinuous (h a) D)
    {str : ℕ → Fin (r + 1) → ℝ}
    (hstr : ∀ j < D, ∀ a, ∀ x ∈ Set.Ico (0 : ℝ) 1, ‖h a (j + x)‖ ≤ str j a)
    {κ : ℕ → Fin (r + 1) → ℕ} {Kmax : ℕ}
    (hκ : ∀ j < D, ∀ a, 1 ≤ κ j a ∧ κ j a ≤ Kmax)
    (hsupp : ∀ j < D, ∀ a, #(ev j a) ≤ κ j a) {m : ℝ} {η : ℕ → ℝ}
    (hη : ∀ l, ∀ i < Kmax,
      ∑ p ∈ range D ×ˢ univ with l ∈ ev p.1 p.2 ∧ κ p.1 p.2 = i + 1, str p.1 p.2 ≤
        m * η i / i.factorial)
    {ε : ℝ} (hε : 0 < ε)
    (hsum : ∑ i ∈ range Kmax, m * η i / i.factorial * (ε⁻¹ + ε⁻¹ ^ (i + 1)) ≤ 1)
    {V : A} (hV : V ∈ unitary A) :
    IsLocallyBounded (fun Φ => collectiveW HS HB h ev D c Φ V) fun _ => ε := by
  have hi0 : 0 ≤ ε⁻¹ := inv_nonneg.mpr hε.le
  refine isLocallyBounded_kbody_collectiveW_gen hD hc hHS hHB hh hcS hcB hch hstr hκ hsupp hη hε
    (fun k => ε⁻¹ + ε⁻¹ ^ k) (fun k => add_nonneg hi0 (pow_nonneg hi0 k)) ?_ hsum hV
  intro s k h1 hsk
  refine max_le (le_add_of_nonneg_right (pow_nonneg hi0 _)) ?_
  rcases le_total ε 1 with h | h
  · exact (pow_le_pow_right₀ ((one_le_inv₀ hε).mpr h) hsk).trans (le_add_of_nonneg_left hi0)
  · refine le_add_of_le_of_nonneg ?_ (pow_nonneg hi0 _)
    calc ε⁻¹ ^ s ≤ ε⁻¹ ^ 1 := pow_le_pow_of_le_one hi0 (inv_le_one_of_one_le₀ h) h1
      _ = ε⁻¹ := pow_one _

/-- Continuum limit of `KBodyThreshold.kbody_isLocallyBounded_of_le_one` (`0 < ε ≤ 1`, with unitary
insertion `V`). -/
theorem isLocallyBounded_kbody_collectiveW_of_le_one [Nontrivial A] (hD : 1 ≤ D) (hc : c ≤ D)
    (hHS : ∀ s, IsSelfAdjoint (HS s)) (hHB : ∀ s, IsSelfAdjoint (HB s))
    (hh : ∀ a s, IsSelfAdjoint (h a s)) (hcS : IsStepwiseContinuous HS D)
    (hcB : IsStepwiseContinuous HB D) (hch : ∀ a, IsStepwiseContinuous (h a) D)
    {str : ℕ → Fin (r + 1) → ℝ}
    (hstr : ∀ j < D, ∀ a, ∀ x ∈ Set.Ico (0 : ℝ) 1, ‖h a (j + x)‖ ≤ str j a)
    {κ : ℕ → Fin (r + 1) → ℕ} {Kmax : ℕ}
    (hκ : ∀ j < D, ∀ a, 1 ≤ κ j a ∧ κ j a ≤ Kmax)
    (hsupp : ∀ j < D, ∀ a, #(ev j a) ≤ κ j a) {m : ℝ} {η : ℕ → ℝ}
    (hη : ∀ l, ∀ i < Kmax,
      ∑ p ∈ range D ×ˢ univ with l ∈ ev p.1 p.2 ∧ κ p.1 p.2 = i + 1, str p.1 p.2 ≤
        m * η i / i.factorial)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hsum : ∑ i ∈ range Kmax, m * η i / i.factorial * ε⁻¹ ^ (i + 1) ≤ 1)
    {V : A} (hV : V ∈ unitary A) :
    IsLocallyBounded (fun Φ => collectiveW HS HB h ev D c Φ V) fun _ => ε := by
  have h1 : 1 ≤ ε⁻¹ := (one_le_inv₀ hε).mpr hε1
  refine isLocallyBounded_kbody_collectiveW_gen hD hc hHS hHB hh hcS hcB hch hstr hκ hsupp hη hε
    (fun k => ε⁻¹ ^ k) (fun k => pow_nonneg (by linarith) k) ?_ hsum hV
  intro s k hs hsk
  refine max_le ?_ (pow_le_pow_right₀ h1 hsk)
  calc ε⁻¹ = ε⁻¹ ^ 1 := (pow_one _).symm
    _ ≤ ε⁻¹ ^ k := pow_le_pow_right₀ h1 (by omega)

/-- **Preskill's Theorem 1 in the continuum limit** (arXiv:1207.6131, eqs. (4)–(7) and (18)–(21)):
for stepwise-continuous self-adjoint `k`-body Hamiltonians with `η_i ≤ f_i α^{i+1}`, the continuum
fault-path operators `collectiveW ... V` are locally bounded with Preskill's rate
`preskillEps m α f Kmax`. -/
theorem preskill_theorem1_collectiveW [Nontrivial A] (hD : 1 ≤ D) (hc : c ≤ D)
    (hHS : ∀ s, IsSelfAdjoint (HS s)) (hHB : ∀ s, IsSelfAdjoint (HB s))
    (hh : ∀ a s, IsSelfAdjoint (h a s)) (hcS : IsStepwiseContinuous HS D)
    (hcB : IsStepwiseContinuous HB D) (hch : ∀ a, IsStepwiseContinuous (h a) D)
    {str : ℕ → Fin (r + 1) → ℝ}
    (hstr : ∀ j < D, ∀ a, ∀ x ∈ Set.Ico (0 : ℝ) 1, ‖h a (j + x)‖ ≤ str j a)
    {κ : ℕ → Fin (r + 1) → ℕ} {Kmax : ℕ}
    (hκ : ∀ j < D, ∀ a, 1 ≤ κ j a ∧ κ j a ≤ Kmax)
    (hsupp : ∀ j < D, ∀ a, #(ev j a) ≤ κ j a) {m : ℝ} (hm : 1 ≤ m) {η : ℕ → ℝ}
    (hη : ∀ l, ∀ i < Kmax,
      ∑ p ∈ range D ×ˢ univ with l ∈ ev p.1 p.2 ∧ κ p.1 p.2 = i + 1, str p.1 p.2 ≤
        m * η i / i.factorial)
    {α : ℝ} (hα : 0 < α) (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) (hηf : ∀ i, η i ≤ f i * α ^ (i + 1))
    {V : A} (hV : V ∈ unitary A) :
    IsLocallyBounded (fun Φ => collectiveW HS HB h ev D c Φ V)
      fun _ => preskillEps m α f Kmax := by
  have hε : 0 < preskillEps m α f Kmax := by
    unfold preskillEps
    have := Real.exp_pos (∑ i ∈ range Kmax, preskillG α f Kmax i / (2 * (i + 1).factorial))
    positivity
  refine isLocallyBounded_kbody_collectiveW hD hc hHS hHB hh hcS hcB hch hstr hκ hsupp hη hε ?_ hV
  refine le_trans (sum_le_sum fun i _ => ?_) (preskill_sum_le hm hα hf Kmax)
  have hw : 0 ≤ (preskillEps m α f Kmax)⁻¹ + (preskillEps m α f Kmax)⁻¹ ^ (i + 1) :=
    add_nonneg (inv_nonneg.mpr hε.le) (pow_nonneg (inv_nonneg.mpr hε.le) _)
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hηf i) (by linarith)) (by positivity)) hw

/-- **Strengthening (a) of Preskill's Corollary 1 in the continuum limit**: `η_i ≤ α^{i+1}` and
`2 m α ≤ 1` give continuum fault-path rate `2 m α` uniformly in `Kmax`. -/
theorem kbody_rate_two_m_alpha_collectiveW [Nontrivial A] (hD : 1 ≤ D) (hc : c ≤ D)
    (hHS : ∀ s, IsSelfAdjoint (HS s)) (hHB : ∀ s, IsSelfAdjoint (HB s))
    (hh : ∀ a s, IsSelfAdjoint (h a s)) (hcS : IsStepwiseContinuous HS D)
    (hcB : IsStepwiseContinuous HB D) (hch : ∀ a, IsStepwiseContinuous (h a) D)
    {str : ℕ → Fin (r + 1) → ℝ}
    (hstr : ∀ j < D, ∀ a, ∀ x ∈ Set.Ico (0 : ℝ) 1, ‖h a (j + x)‖ ≤ str j a)
    {κ : ℕ → Fin (r + 1) → ℕ} {Kmax : ℕ}
    (hκ : ∀ j < D, ∀ a, 1 ≤ κ j a ∧ κ j a ≤ Kmax)
    (hsupp : ∀ j < D, ∀ a, #(ev j a) ≤ κ j a) {m : ℝ} (hm : 1 ≤ m) {η : ℕ → ℝ}
    (hη0 : ∀ i, 0 ≤ η i)
    (hη : ∀ l, ∀ i < Kmax,
      ∑ p ∈ range D ×ˢ univ with l ∈ ev p.1 p.2 ∧ κ p.1 p.2 = i + 1, str p.1 p.2 ≤
        m * η i / i.factorial)
    {α : ℝ} (hα : 0 < α) (hηα : ∀ i, η i ≤ α ^ (i + 1)) (hmα : 2 * m * α ≤ 1)
    {V : A} (hV : V ∈ unitary A) :
    IsLocallyBounded (fun Φ => collectiveW HS HB h ev D c Φ V) fun _ => 2 * m * α := by
  have hε : 0 < 2 * m * α := by positivity
  refine isLocallyBounded_kbody_collectiveW_of_le_one hD hc hHS hHB hh hcS hcB hch hstr hκ hsupp
    hη hε hmα ?_ hV
  have hterm : ∀ i ∈ range Kmax, m * η i / i.factorial * (2 * m * α)⁻¹ ^ (i + 1) ≤
      m * (1 / (2 * m)) ^ (i + 1) := by
    intro i _
    have hfac : (1 : ℝ) ≤ i.factorial := Nat.one_le_cast.mpr (Nat.factorial_pos i)
    have hx : (2 * m * α)⁻¹ ^ (i + 1) * α ^ (i + 1) = (1 / (2 * m)) ^ (i + 1) := by
      rw [← mul_pow]; congr 1; field_simp
    have hpos : 0 ≤ (2 * m * α)⁻¹ ^ (i + 1) := pow_nonneg (by positivity) _
    calc m * η i / i.factorial * (2 * m * α)⁻¹ ^ (i + 1)
        ≤ m * η i * (2 * m * α)⁻¹ ^ (i + 1) :=
          mul_le_mul_of_nonneg_right (div_le_self (mul_nonneg (by linarith) (hη0 i)) hfac) hpos
      _ ≤ m * α ^ (i + 1) * (2 * m * α)⁻¹ ^ (i + 1) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hηα i) (by linarith)) hpos
      _ = m * (1 / (2 * m)) ^ (i + 1) := by rw [← hx]; ring
  calc _ ≤ ∑ i ∈ range Kmax, m * (1 / (2 * m)) ^ (i + 1) := sum_le_sum hterm
    _ = m * ∑ i ∈ range Kmax, (1 / (2 * m)) ^ (i + 1) := by rw [mul_sum]
    _ ≤ m * (2 * (1 / (2 * m))) :=
        mul_le_mul_of_nonneg_left (sum_pow_succ_le (by positivity)
          (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith) Kmax) (by linarith)
    _ = 1 := by field_simp

/-- **Strengthening (b) of Preskill's Corollary 2 in the continuum limit**:
`η_i ≤ (i + 1)! α^{i+1}` (`p = 0`) and `4 m α ≤ 1` give continuum fault-path rate `4 m α`
uniformly in `Kmax`. -/
theorem kbody_rate_four_m_alpha_collectiveW [Nontrivial A] (hD : 1 ≤ D) (hc : c ≤ D)
    (hHS : ∀ s, IsSelfAdjoint (HS s)) (hHB : ∀ s, IsSelfAdjoint (HB s))
    (hh : ∀ a s, IsSelfAdjoint (h a s)) (hcS : IsStepwiseContinuous HS D)
    (hcB : IsStepwiseContinuous HB D) (hch : ∀ a, IsStepwiseContinuous (h a) D)
    {str : ℕ → Fin (r + 1) → ℝ}
    (hstr : ∀ j < D, ∀ a, ∀ x ∈ Set.Ico (0 : ℝ) 1, ‖h a (j + x)‖ ≤ str j a)
    {κ : ℕ → Fin (r + 1) → ℕ} {Kmax : ℕ}
    (hκ : ∀ j < D, ∀ a, 1 ≤ κ j a ∧ κ j a ≤ Kmax)
    (hsupp : ∀ j < D, ∀ a, #(ev j a) ≤ κ j a) {m : ℝ} (hm : 1 ≤ m) {η : ℕ → ℝ}
    (hη : ∀ l, ∀ i < Kmax,
      ∑ p ∈ range D ×ˢ univ with l ∈ ev p.1 p.2 ∧ κ p.1 p.2 = i + 1, str p.1 p.2 ≤
        m * η i / i.factorial)
    {α : ℝ} (hα : 0 < α) (hηα : ∀ i, η i ≤ (i + 1).factorial * α ^ (i + 1))
    (hmα : 4 * m * α ≤ 1) {V : A} (hV : V ∈ unitary A) :
    IsLocallyBounded (fun Φ => collectiveW HS HB h ev D c Φ V) fun _ => 4 * m * α := by
  have hε : 0 < 4 * m * α := by positivity
  refine isLocallyBounded_kbody_collectiveW_of_le_one hD hc hHS hHB hh hcS hcB hch hstr hκ hsupp
    hη hε hmα ?_ hV
  have hterm : ∀ i ∈ range Kmax, m * η i / i.factorial * (4 * m * α)⁻¹ ^ (i + 1) ≤
      m * (1 / (2 * m)) ^ (i + 1) := by
    intro i _
    have hfac : (0 : ℝ) < i.factorial := by positivity
    have hpos : 0 ≤ (4 * m * α)⁻¹ ^ (i + 1) := pow_nonneg (by positivity) _
    have h2 : ((i : ℝ) + 1) ≤ 2 ^ (i + 1) := by
      exact_mod_cast (Nat.lt_two_pow_self (n := i + 1)).le
    have hx : (4 * m * α)⁻¹ ^ (i + 1) * α ^ (i + 1) = (1 / (2 * m)) ^ (i + 1) / 2 ^ (i + 1) := by
      rw [← mul_pow, ← div_pow]; congr 1; field_simp; ring
    calc m * η i / i.factorial * (4 * m * α)⁻¹ ^ (i + 1)
        ≤ m * ((i + 1).factorial * α ^ (i + 1)) / i.factorial * (4 * m * α)⁻¹ ^ (i + 1) :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hηα i) (by linarith)) hfac.le) hpos
      _ = m * ((i : ℝ) + 1) * ((4 * m * α)⁻¹ ^ (i + 1) * α ^ (i + 1)) := by
          rw [Nat.factorial_succ]; push_cast; field_simp
      _ = m * (((i : ℝ) + 1) / 2 ^ (i + 1)) * (1 / (2 * m)) ^ (i + 1) := by rw [hx]; ring
      _ ≤ m * 1 * (1 / (2 * m)) ^ (i + 1) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by linarith))
            (by positivity)
          rw [div_le_one (by positivity)]; exact h2
      _ = m * (1 / (2 * m)) ^ (i + 1) := by ring
  calc _ ≤ ∑ i ∈ range Kmax, m * (1 / (2 * m)) ^ (i + 1) := sum_le_sum hterm
    _ = m * ∑ i ∈ range Kmax, (1 / (2 * m)) ^ (i + 1) := by rw [mul_sum]
    _ ≤ m * (2 * (1 / (2 * m))) :=
        mul_le_mul_of_nonneg_left (sum_pow_succ_le (by positivity)
          (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith) Kmax) (by linarith)
    _ = 1 := by field_simp

end KBodyLimit

end NonMarkovianLimit

/-! ### Part 2: Exact combinatorics from Preskill's literal qubit-level eq. (4) -/

namespace KBodyThreshold

section Eq4Combinatorics

variable {Q : Type*} [Fintype Q] [DecidableEq Q]

/-- Every `k`-element subset `S ⊆ Q` is the image of exactly `k!` embeddings `Fin k ↪ Q`. -/
theorem card_emb_image_eq {k : ℕ} {S : Finset Q} (hS : #S = k) :
    #(univ.filter fun t : Fin k ↪ Q => univ.image t = S) = k.factorial := by
  classical
  let eFin : S ≃ Fin k := (Fintype.equivFinOfCardEq (by simp [hS]))
  let bij : {t : Fin k ↪ Q // univ.image t = S} ≃ (Fin k ≃ S) :=
    { toFun := fun ⟨t, ht⟩ =>
        Equiv.ofBijective (fun j => ⟨t j, ht ▸ mem_image_of_mem t (mem_univ j)⟩)
          ((Fintype.bijective_iff_injective_and_card _).2
            ⟨fun j₁ j₂ h => t.injective (congrArg Subtype.val h), by simp [hS]⟩)
      invFun := fun e =>
        ⟨e.toEmbedding.trans (Function.Embedding.subtype _), by
          ext q
          simp only [mem_image, mem_univ, true_and, Function.Embedding.trans_apply,
            Equiv.toEmbedding_apply, Function.Embedding.coe_subtype]
          constructor
          · rintro ⟨j, rfl⟩; exact (e j).property
          · intro hq; exact ⟨e.symm ⟨q, hq⟩, by simp⟩⟩
      left_inv := fun ⟨t, ht⟩ => by ext j; rfl
      right_inv := fun e => by ext j; rfl }
  have h1 : #(univ.filter fun t : Fin k ↪ Q => univ.image t = S) =
      Fintype.card {t : Fin k ↪ Q // univ.image t = S} := by
    rw [Fintype.card_subtype]
  rw [h1, Fintype.card_congr bij,
    Fintype.card_congr (Equiv.equivCongr (Equiv.refl (Fin k)) eFin),
    Fintype.card_perm, Fintype.card_fin]

/-- For every `(i + 1)`-element subset `S ⊆ Q` containing `q₀`, there are exactly `i!` embeddings
`t : Fin (i + 1) ↪ Q` with `t 0 = q₀` and `univ.image t = S`. -/
theorem card_emb_zero_image_eq {i : ℕ} {q₀ : Q} {S : Finset Q} (hq₀ : q₀ ∈ S) (hS : #S = i + 1) :
    #(univ.filter fun t : Fin (i + 1) ↪ Q => t 0 = q₀ ∧ univ.image t = S) = i.factorial := by
  classical
  have hErase : #(S.erase q₀) = i := by rw [card_erase_of_mem hq₀, hS]; omega
  let bij : {t : Fin (i + 1) ↪ Q // t 0 = q₀ ∧ univ.image t = S} ≃
      {u : Fin i ↪ Q // univ.image u = S.erase q₀} :=
    { toFun := fun ⟨t, ht0, htim⟩ =>
        ⟨⟨fun j => t j.succ, fun j₁ j₂ h => Fin.succ_injective _ (t.injective h)⟩, by
          ext q
          simp only [mem_image, mem_univ, true_and, mem_erase]
          constructor
          · rintro ⟨j, rfl⟩
            refine ⟨fun h => Fin.succ_ne_zero j (t.injective (h.trans ht0.symm)), ?_⟩
            rw [← htim]; exact mem_image_of_mem t (mem_univ _)
          · rintro ⟨hne, hqS⟩
            rw [← htim] at hqS
            obtain ⟨m, -, rfl⟩ := mem_image.1 hqS
            cases m using Fin.cases with
            | zero => exact absurd ht0 hne
            | succ j => exact ⟨j, rfl⟩⟩
      invFun := fun ⟨u, hu⟩ =>
        ⟨⟨Fin.cases q₀ u, by
          intro j₁ j₂ h
          cases j₁ using Fin.cases with
          | zero =>
            cases j₂ using Fin.cases with
            | zero => rfl
            | succ k =>
              simp only [Fin.cases_zero, Fin.cases_succ] at h
              have hmem : q₀ ∈ S.erase q₀ := by
                rw [← hu]; exact mem_image.2 ⟨k, mem_univ _, h.symm⟩
              exact absurd hmem (notMem_erase q₀ S)
          | succ k₁ =>
            cases j₂ using Fin.cases with
            | zero =>
              simp only [Fin.cases_zero, Fin.cases_succ] at h
              have hmem : q₀ ∈ S.erase q₀ := by
                rw [← hu]; exact mem_image.2 ⟨k₁, mem_univ _, h⟩
              exact absurd hmem (notMem_erase q₀ S)
            | succ k₂ =>
              simp only [Fin.cases_succ] at h
              exact congrArg Fin.succ (u.injective h)⟩,
        by
          refine ⟨rfl, ?_⟩
          ext q
          simp only [mem_image, mem_univ, true_and]
          constructor
          · rintro ⟨m, rfl⟩
            cases m using Fin.cases with
            | zero => exact hq₀
            | succ j =>
              have hmem : u j ∈ S.erase q₀ := hu ▸ mem_image_of_mem u (mem_univ j)
              exact (mem_erase.1 hmem).2
          · intro hqS
            by_cases hq : q = q₀
            · exact ⟨0, hq.symm⟩
            · have hmem : q ∈ S.erase q₀ := mem_erase.2 ⟨hq, hqS⟩
              rw [← hu] at hmem
              obtain ⟨j, -, rfl⟩ := mem_image.1 hmem
              exact ⟨j.succ, rfl⟩⟩
      left_inv := fun ⟨t, ht0, _⟩ => by
        apply Subtype.ext
        ext m
        cases m using Fin.cases with
        | zero => exact ht0.symm
        | succ j => rfl
      right_inv := fun ⟨u, _⟩ => by
        apply Subtype.ext
        ext j
        rfl }
  have h1 : #(univ.filter fun t : Fin (i + 1) ↪ Q => t 0 = q₀ ∧ univ.image t = S) =
      Fintype.card {t : Fin (i + 1) ↪ Q // t 0 = q₀ ∧ univ.image t = S} := by
    rw [Fintype.card_subtype]
  have h2 : #(univ.filter fun u : Fin i ↪ Q => univ.image u = S.erase q₀) =
      Fintype.card {u : Fin i ↪ Q // univ.image u = S.erase q₀} := by
    rw [Fintype.card_subtype]
  rw [h1, Fintype.card_congr bij, ← h2, card_emb_image_eq hErase]

/-- **Preskill's ordered-to-unordered Hamiltonian identity**: for any symmetric `k`-qubit operator
family `H (univ.image t)` indexed by embeddings `t : Fin k ↪ Q`,
`(1 / k!) ∑_{t : Fin k ↪ Q} H (univ.image t) = ∑_{S : #S = k} H S`. -/
theorem sum_ordered_eq_sum_subsets {M : Type*} [AddCommGroup M] [Module ℂ M]
    (k : ℕ) (H : Finset Q → M) :
    ((k.factorial : ℂ)⁻¹) • ∑ t : Fin k ↪ Q, H (univ.image t) =
      ∑ S : Finset Q with #S = k, H S := by
  classical
  have hmaps : ∀ t ∈ (univ : Finset (Fin k ↪ Q)),
      univ.image t ∈ univ.filter (fun S : Finset Q => #S = k) := fun t _ => by
    rw [mem_filter]
    exact ⟨mem_univ _, by rw [card_image_of_injective _ t.injective, card_fin]⟩
  rw [← sum_fiberwise_of_maps_to hmaps, smul_sum]
  refine sum_congr rfl fun S hS => ?_
  have hcard : #S = k := (mem_filter.1 hS).2
  have hconst : ∑ t ∈ univ.filter (fun t : Fin k ↪ Q => univ.image t = S), H (univ.image t) =
      (k.factorial : ℂ) • H S := by
    calc ∑ t ∈ univ.filter (fun t : Fin k ↪ Q => univ.image t = S), H (univ.image t)
        = ∑ _t ∈ univ.filter (fun t : Fin k ↪ Q => univ.image t = S), H S :=
          sum_congr rfl fun t ht => by rw [(mem_filter.1 ht).2]
      _ = (#(univ.filter (fun t : Fin k ↪ Q => univ.image t = S))) • H S := sum_const _
      _ = k.factorial • H S := by rw [card_emb_image_eq hcard]
      _ = (k.factorial : ℂ) • H S := by rw [Nat.cast_smul_eq_nsmul]
  have hfac : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k)
  rw [hconst, smul_smul, inv_mul_cancel₀ hfac, one_smul]

/-- **Preskill's eq. (4) implies the unordered per-qubit bound `≤ η / i!`**:
if `∑_{t : Fin (i+1) ↪ Q, t 0 = q₀} str (univ.image t) ≤ η` (Preskill, arXiv:1207.6131, eq. (4)),
then the unordered `(i + 1)`-qubit subsets containing `q₀` satisfy
`∑_{S : q₀ ∈ S ∧ #S = i + 1} str S ≤ η / i!`. -/
theorem sum_subset_norm_le_of_eq4 {i : ℕ} {q₀ : Q} {str : Finset Q → ℝ} {η : ℝ}
    (heq4 : ∑ t : Fin (i + 1) ↪ Q with t 0 = q₀, str (univ.image t) ≤ η) :
    ∑ S : Finset Q with q₀ ∈ S ∧ #S = i + 1, str S ≤ η / i.factorial := by
  classical
  have hmaps : ∀ t ∈ univ.filter (fun t : Fin (i + 1) ↪ Q => t 0 = q₀),
      univ.image t ∈ univ.filter (fun S : Finset Q => q₀ ∈ S ∧ #S = i + 1) := fun t ht => by
    rw [mem_filter] at ht ⊢
    refine ⟨mem_univ _, ?_, by rw [card_image_of_injective _ t.injective, card_fin]⟩
    rw [← ht.2]
    exact mem_image_of_mem t (mem_univ 0)
  have hmul : (i.factorial : ℝ) * ∑ S : Finset Q with q₀ ∈ S ∧ #S = i + 1, str S =
      ∑ t : Fin (i + 1) ↪ Q with t 0 = q₀, str (univ.image t) := by
    rw [← sum_fiberwise_of_maps_to hmaps, mul_sum]
    refine sum_congr rfl fun S hS => ?_
    have hS' := (mem_filter.1 hS).2
    have hfilt : (univ.filter fun t : Fin (i + 1) ↪ Q => t 0 = q₀).filter
        (fun t : Fin (i + 1) ↪ Q => univ.image ⇑t = S) =
        univ.filter fun t : Fin (i + 1) ↪ Q => t 0 = q₀ ∧ univ.image ⇑t = S := by
      ext t; simp
    rw [hfilt]
    calc (i.factorial : ℝ) * str S
        = (#(univ.filter fun t : Fin (i + 1) ↪ Q => t 0 = q₀ ∧ univ.image t = S) : ℝ) * str S := by
          rw [card_emb_zero_image_eq hS'.1 hS'.2]
      _ = ∑ _t ∈ univ.filter (fun t : Fin (i + 1) ↪ Q => t 0 = q₀ ∧ univ.image t = S), str S := by
          rw [sum_const, nsmul_eq_mul]
      _ = ∑ t ∈ univ.filter (fun t : Fin (i + 1) ↪ Q => t 0 = q₀ ∧ univ.image t = S),
            str (univ.image t) :=
          sum_congr rfl fun t ht => by rw [(mem_filter.1 ht).2.2]
  have hfac : (0 : ℝ) < i.factorial := Nat.cast_pos.2 (Nat.factorial_pos i)
  rw [le_div_iff₀ hfac, mul_comm, hmul]
  exact heq4

/-- **Asymmetric version of Preskill's eq. (4)**: even without assuming symmetry of `str_ord` under
permutations of the `i + 1` qubit arguments, if every argument slot `pos : Fin (i + 1)` obeys
`∑_{t : t pos = q₀} str_ord t ≤ η`, then averaging over all `(i + 1)!` permutations of each
unordered `(i + 1)`-subset gives
`∑_{S : q₀ ∈ S ∧ #S = i + 1} ((i + 1)!⁻¹ * ∑_{t : image t = S} str_ord t) ≤ η / i!`. -/
theorem sum_ordered_avg_le_of_eq4 {i : ℕ} {q₀ : Q} {str : (Fin (i + 1) ↪ Q) → ℝ} {η : ℝ}
    (hslot : ∀ pos : Fin (i + 1), ∑ t : Fin (i + 1) ↪ Q with t pos = q₀, str t ≤ η) :
    ∑ S : Finset Q with q₀ ∈ S ∧ #S = i + 1,
      ((i + 1).factorial : ℝ)⁻¹ *
        ∑ t ∈ univ.filter (fun t : Fin (i + 1) ↪ Q => univ.image ⇑t = S), str t ≤
        η / i.factorial := by
  classical
  have hmaps : ∀ t ∈ univ.filter (fun t : Fin (i + 1) ↪ Q => q₀ ∈ univ.image ⇑t),
      univ.image ⇑t ∈ univ.filter (fun S : Finset Q => q₀ ∈ S ∧ #S = i + 1) := fun t ht => by
    rw [mem_filter] at ht ⊢
    exact ⟨mem_univ _, ht.2, by rw [card_image_of_injective _ t.injective, card_fin]⟩
  have hgroup : ∑ S : Finset Q with q₀ ∈ S ∧ #S = i + 1,
      ∑ t ∈ univ.filter (fun t : Fin (i + 1) ↪ Q => univ.image ⇑t = S), str t =
      ∑ t ∈ univ.filter (fun t : Fin (i + 1) ↪ Q => q₀ ∈ univ.image ⇑t), str t := by
    rw [← sum_fiberwise_of_maps_to hmaps]
    refine sum_congr rfl fun S hS => sum_congr ?_ fun _ _ => rfl
    ext t
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h => ⟨h ▸ (mem_filter.1 hS).2.1, h⟩, fun h => h.2⟩
  have hpart : ∑ t ∈ univ.filter (fun t : Fin (i + 1) ↪ Q => q₀ ∈ univ.image ⇑t), str t =
      ∑ pos : Fin (i + 1), ∑ t : Fin (i + 1) ↪ Q with t pos = q₀, str t := by
    have hdisj : ((univ : Finset (Fin (i + 1))) : Set (Fin (i + 1))).PairwiseDisjoint
        (fun pos => univ.filter fun t : Fin (i + 1) ↪ Q => t pos = q₀) := by
      intro p₁ _ p₂ _ hne
      rw [Function.onFun, disjoint_left]
      intro t ht₁ ht₂
      exact hne (t.injective ((mem_filter.1 ht₁).2.trans (mem_filter.1 ht₂).2.symm))
    rw [← sum_biUnion hdisj]
    refine sum_congr ?_ fun _ _ => rfl
    ext t
    simp only [mem_filter, mem_univ, true_and, mem_biUnion, mem_image]
  rw [← mul_sum, hgroup, hpart]
  have hle : ∑ pos : Fin (i + 1), ∑ t : Fin (i + 1) ↪ Q with t pos = q₀, str t ≤
      ((i + 1 : ℕ) : ℝ) * η := by
    calc ∑ pos : Fin (i + 1), ∑ t : Fin (i + 1) ↪ Q with t pos = q₀, str t
        ≤ ∑ _pos : Fin (i + 1), η := sum_le_sum fun pos _ => hslot pos
      _ = ((i + 1 : ℕ) : ℝ) * η := by simp
  have hfac1 : (0 : ℝ) < ((i + 1).factorial : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos _)
  have hfac0 : (0 : ℝ) < (i.factorial : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos _)
  calc ((i + 1).factorial : ℝ)⁻¹ *
        ∑ pos : Fin (i + 1), ∑ t : Fin (i + 1) ↪ Q with t pos = q₀, str t
      ≤ ((i + 1).factorial : ℝ)⁻¹ * (((i + 1 : ℕ) : ℝ) * η) :=
        mul_le_mul_of_nonneg_left hle (inv_nonneg.2 hfac1.le)
    _ = η / i.factorial := by
        rw [Nat.factorial_succ]; push_cast; field_simp

end Eq4Combinatorics

end KBodyThreshold
