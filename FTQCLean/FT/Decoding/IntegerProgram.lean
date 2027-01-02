/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.Peierls.Decoders
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Decoding hypergraphs: the integer program and the cluster satisfaction check

A detector model `P : DistProblem Con Obs ι` (for instance the detector error model `dem c δ Λ` of a
circuit) is read as a **decoding hypergraph**: its vertices are the checks `Con`, and each error
mechanism `j : ι` is the hyperedge `P.hyperedge j` of the checks it flips. The set `I(Cᵢ)` of
mechanisms flipping the check `i` is `P.incident i`.

This file formalizes the two decoding formulations of arXiv:2403.03272v2, §III.

* **Most-likely-error decoding as an integer program** (§III.A, "MLE decoder"). Binary error
  variables `E_j` and nonnegative integer slack variables `K_i` satisfy
  `∑_{j ∈ I(Cᵢ)} E_j - 2Kᵢ = σᵢ` for every check, where `σᵢ ∈ {0, 1}` is the observed check bit;
  the objective is `∑ⱼ log(pⱼ) Eⱼ + log(1 - pⱼ)(1 - Eⱼ)`. The constraint is equivalent to the
  `F₂` syndrome equation `H E = σ` (`exists_ipFeasible_iff`); the objective is the logarithm of
  the probability of `E` (`ipObjective_eq_log`); and for a uniform rate `p < 1/2` its maximizers
  are exactly the minimum-weight solutions (`isIPOptimal_const_iff`), so a decoder returning an
  optimum is a minimum-weight decoder (`isMinWeight_of_isIPOptimal`).
* **The cluster satisfaction check** (§III.B, Algorithm 1). A cluster `S` is a set of check
  vertices and error vertices of the decoding Tanner graph. It is satisfiable when some error
  supported on its internal error vertices reproduces the observed checks of `S`. This is the
  solvability of an `F₂` linear system (`isSatisfiable_iff_exists_mulVec`), decided by the
  Fredholm criterion `∀ y, yᵀ H_S = 0 → y · σ_S = 0`
  (`isSatisfiable_iff_forall_vecMul_eq_zero`). Local corrections of satisfiable clusters with
  disjoint check sets that cover every flipped check add up to a correction with the observed
  syndrome (`mulVec_sum_eq_of_isSatisfiable`).

**Local fix (sign of the constraint):** arXiv:2403.03272v2, §III.A, prints the right-hand side
of the constraint as `½(1 + Cᵢ)`, after stating that `Cᵢ = +1` means an even number of errors in
`I(Cᵢ)`. With that convention the right-hand side is `½(1 - Cᵢ)`, the bit `σᵢ` of §III.B
(`Cᵢ = (-1)^{σᵢ}`). This file states the constraint with `σᵢ`. Documented in
`docs/paper-gaps/cain24_mle_constraint_sign.tex`.
-/

open Finset Matrix

/-! ### The Fredholm alternative over a field -/

/-- **Solvability of a linear system over a field**: `A x = b` has a solution iff `b` is
orthogonal to every `y` with `yᵀ A = 0`. -/
theorem Matrix.exists_mulVec_eq_iff_forall_vecMul_eq_zero {K m n : Type*} [Field K] [Fintype m]
    [Fintype n] (A : Matrix m n K) (b : m → K) :
    (∃ x, A *ᵥ x = b) ↔ ∀ y : m → K, y ᵥ* A = 0 → y ⬝ᵥ b = 0 := by
  classical
  constructor
  · rintro ⟨x, rfl⟩ y hy
    rw [dotProduct_mulVec, hy, zero_dotProduct]
  · intro h
    by_contra hb
    have hnot : b ∉ LinearMap.range A.mulVecLin := by
      rintro ⟨x, hx⟩
      exact hb ⟨x, hx⟩
    obtain ⟨f, hfb, hmap⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hnot inferInstance
    have hf : ∀ v : m → K, f v = (fun i => f (Pi.single i 1)) ⬝ᵥ v := by
      intro v
      conv_lhs => rw [show v = ∑ i, v i • Pi.single i (1 : K) by
        ext j; simp [Finset.sum_apply, Pi.single_apply]]
      simp [map_sum, map_smul, dotProduct, mul_comm]
    have hzero : ∀ x, f (A *ᵥ x) = 0 := by
      intro x
      have hmem : f (A *ᵥ x) ∈ (LinearMap.range A.mulVecLin).map f :=
        Submodule.mem_map_of_mem ⟨x, rfl⟩
      rw [hmap] at hmem
      exact hmem
    apply hfb
    rw [hf]
    refine h _ ?_
    ext j
    have := hzero (Pi.single j 1)
    rw [hf, dotProduct_mulVec] at this
    simpa using this

namespace DistProblem

variable {Con Obs ι : Type*} [Fintype Con] [Fintype Obs] [Fintype ι]

/-! ### The decoding hypergraph -/

/-- The checks flipped by the error mechanism `j`: the hyperedge `j` of the decoding hypergraph
(arXiv:2403.03272v2, §II, "Each error mechanism is associated with a hyperedge connecting the
check(s) it flips"). -/
def hyperedge (P : DistProblem Con Obs ι) (j : ι) : Finset Con :=
  univ.filter fun i => P.H i j = 1

/-- The error mechanisms flipping the check `i`: the set `I(Cᵢ)` of arXiv:2403.03272v2, §II. -/
def incident (P : DistProblem Con Obs ι) (i : Con) : Finset ι :=
  univ.filter fun j => P.H i j = 1

/-- The order of a hyperedge: the number of checks it connects (arXiv:2403.03272v2, §III.B). -/
def order (P : DistProblem Con Obs ι) (j : ι) : ℕ := (P.hyperedge j).card

@[simp] theorem mem_hyperedge {P : DistProblem Con Obs ι} {j : ι} {i : Con} :
    i ∈ P.hyperedge j ↔ P.H i j = 1 := by
  simp [hyperedge]

@[simp] theorem mem_incident {P : DistProblem Con Obs ι} {i : Con} {j : ι} :
    j ∈ P.incident i ↔ P.H i j = 1 := by
  simp [incident]

/-- The syndrome bit `i` of an error `E` is the parity of `E` on `I(Cᵢ)`. -/
theorem mulVec_apply_eq_sum_incident (P : DistProblem Con Obs ι) (E : ι → F2) (i : Con) :
    (P.H *ᵥ E) i = ∑ j ∈ P.incident i, E j := by
  rw [mulVec, dotProduct, incident, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases F2.eq_zero_or_eq_one (P.H i j) with h | h <;> simp [h]

/-! ### Most-likely-error decoding as an integer program -/

/-- The constraints of the integer program of arXiv:2403.03272v2, §III.A: the error variables
`E_j ∈ {0, 1}` and the slack variables `Kᵢ ∈ ℤ_{≥0}` satisfy `∑_{j ∈ I(Cᵢ)} E_j - 2Kᵢ = σᵢ` for
every check `i`, where `σᵢ ∈ {0, 1}` is the observed check bit (`Cᵢ = (-1)^{σᵢ}`).

**Local fix (sign of the constraint):** the source prints `½(1 + Cᵢ)` for `σᵢ`; see
`docs/paper-gaps/cain24_mle_constraint_sign.tex`. -/
def IPFeasible (P : DistProblem Con Obs ι) (σ : Con → F2) (E : ι → F2) (K : Con → ℕ) : Prop :=
  ∀ i, ((∑ j ∈ P.incident i, (E j).val : ℕ) : ℤ) - 2 * K i = (σ i).val

/-- The slack variables exist exactly when `E` has syndrome `σ`. -/
theorem exists_ipFeasible_iff (P : DistProblem Con Obs ι) (σ : Con → F2) (E : ι → F2) :
    (∃ K, P.IPFeasible σ E K) ↔ P.H *ᵥ E = σ := by
  have hcast : ∀ i, (((∑ j ∈ P.incident i, (E j).val : ℕ)) : F2) = (P.H *ᵥ E) i := by
    intro i
    rw [mulVec_apply_eq_sum_incident, Nat.cast_sum]
    simp
  constructor
  · rintro ⟨K, hK⟩
    funext i
    rw [← hcast, ← ZMod.natCast_zmod_val (σ i)]
    have h := hK i
    have : (∑ j ∈ P.incident i, (E j).val : ℕ) = 2 * K i + (σ i).val := by omega
    rw [this]
    push_cast
    rw [show (2 : F2) = 0 from rfl, zero_mul, zero_add]
  · intro h
    refine ⟨fun i => (∑ j ∈ P.incident i, (E j).val) / 2, fun i => ?_⟩
    have hmod : (∑ j ∈ P.incident i, (E j).val) % 2 = (σ i).val := by
      have := congrArg ZMod.val (hcast i)
      rw [h, ZMod.val_natCast] at this
      exact this
    have := Nat.div_add_mod (∑ j ∈ P.incident i, (E j).val) 2
    dsimp only
    omega

/-- The objective of the integer program: `∑ⱼ log(pⱼ) Eⱼ + log(1 - pⱼ)(1 - Eⱼ)`
(arXiv:2403.03272v2, §III.A). -/
noncomputable def ipObjective (p : ι → ℝ) (E : ι → F2) : ℝ :=
  ∑ j, (Real.log (p j) * (E j).val + Real.log (1 - p j) * (1 - (E j).val))

omit [Fintype Con] [Fintype Obs] in
/-- The objective is the logarithm of the probability `∏ⱼ pⱼ^{Eⱼ} (1 - pⱼ)^{1 - Eⱼ}` of `E` under
independent mechanisms (arXiv:2403.03272v2, §III.A, the displayed identity). -/
theorem ipObjective_eq_log {p : ι → ℝ} (hp0 : ∀ j, 0 < p j) (hp1 : ∀ j, p j < 1) (E : ι → F2) :
    ipObjective p E =
      Real.log (∏ j, p j ^ (E j).val * (1 - p j) ^ (1 - (E j).val)) := by
  rw [Real.log_prod (fun j _ => by
    have := hp0 j; have := hp1 j
    exact (mul_pos (pow_pos (by linarith) _) (pow_pos (by linarith) _)).ne')]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h0 := hp0 j
  have h1 : 0 < 1 - p j := by linarith [hp1 j]
  rw [Real.log_mul (pow_pos h0 _).ne' (pow_pos h1 _).ne', Real.log_pow, Real.log_pow]
  rcases F2.eq_zero_or_eq_one (E j) with h | h <;> rw [h] <;>
    simp [show (1 : F2).val = 1 from rfl, show (0 : F2).val = 0 from rfl, mul_comm]

omit [Fintype Con] [Fintype Obs] in
/-- For a uniform rate `q`, the objective is `|ι| log(1 - q) + |E| log(q/(1 - q))`. -/
theorem ipObjective_const {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (E : ι → F2) :
    ipObjective (fun _ => q) E =
      Fintype.card ι * Real.log (1 - q) + hammingNorm E * Real.log (q / (1 - q)) := by
  have h1 : 0 < 1 - q := by linarith
  have hval : ∀ j, ((E j).val : ℝ) = if E j ≠ 0 then 1 else 0 := by
    intro j
    rcases F2.eq_zero_or_eq_one (E j) with h | h <;> rw [h] <;>
      simp [show (1 : F2).val = 1 from rfl, show (0 : F2).val = 0 from rfl]
  have hsum : (∑ j, ((E j).val : ℝ)) = hammingNorm E := by
    simp only [hval, hammingNorm, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  rw [Real.log_div hq0.ne' h1.ne', ← hsum, ipObjective]
  calc ∑ j, (Real.log q * ((E j).val : ℝ) + Real.log (1 - q) * (1 - ((E j).val : ℝ)))
      = ∑ j, (Real.log (1 - q) + ((E j).val : ℝ) * (Real.log q - Real.log (1 - q))) :=
        Finset.sum_congr rfl fun j _ => by ring
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul]; simp

/-- `E` is an optimal solution of the integer program with rates `p` and observed checks `σ`. -/
def IsIPOptimal (P : DistProblem Con Obs ι) (p : ι → ℝ) (σ : Con → F2) (E : ι → F2) : Prop :=
  (∃ K, P.IPFeasible σ E K) ∧
    ∀ E' : ι → F2, ∀ K', P.IPFeasible σ E' K' → ipObjective p E' ≤ ipObjective p E

/-- **Most-likely-error decoding is minimum-weight decoding at a uniform rate below `1/2`**
(arXiv:2403.03272v2, §III.A): for `0 < q < 1/2`, an optimum of the integer program is exactly an
error of least Hamming weight with the observed syndrome. -/
theorem isIPOptimal_const_iff (P : DistProblem Con Obs ι) {q : ℝ} (hq0 : 0 < q) (hq : q < 1 / 2)
    (σ : Con → F2) (E : ι → F2) :
    P.IsIPOptimal (fun _ => q) σ E ↔
      P.H *ᵥ E = σ ∧ ∀ e, P.H *ᵥ e = σ → hammingNorm E ≤ hammingNorm e := by
  have hq1 : q < 1 := by linarith
  have hlog : Real.log (q / (1 - q)) < 0 :=
    Real.log_neg (div_pos hq0 (by linarith)) ((div_lt_one (by linarith)).2 (by linarith))
  have hle : ∀ e : ι → F2, ipObjective (fun _ => q) e ≤ ipObjective (fun _ => q) E ↔
      hammingNorm E ≤ hammingNorm e := by
    intro e
    rw [ipObjective_const hq0 hq1, ipObjective_const hq0 hq1, add_le_add_iff_left,
      mul_le_mul_right_of_neg hlog, Nat.cast_le]
  unfold IsIPOptimal
  rw [exists_ipFeasible_iff]
  constructor
  · rintro ⟨hE, hopt⟩
    refine ⟨hE, fun e he => (hle e).1 ?_⟩
    obtain ⟨K, hK⟩ := (P.exists_ipFeasible_iff σ e).2 he
    exact hopt e K hK
  · rintro ⟨hE, hmin⟩
    refine ⟨hE, fun e K hK => (hle e).2 (hmin e ?_)⟩
    exact (P.exists_ipFeasible_iff σ e).1 ⟨K, hK⟩

/-- A decoder returning an optimum of the integer program at a uniform rate `0 < q < 1/2` on every
valid syndrome is a minimum-weight decoder. -/
theorem isMinWeight_of_isIPOptimal {P : DistProblem Con Obs ι} (dec : Decoder P) {q : ℝ}
    (hq0 : 0 < q) (hq : q < 1 / 2)
    (hdec : ∀ f : ι → F2, P.IsIPOptimal (fun _ => q) (P.H *ᵥ f) (dec.decode (P.H *ᵥ f))) :
    dec.IsMinWeight := by
  refine ⟨fun f => ((P.isIPOptimal_const_iff hq0 hq _ _).1 (hdec f)).1, fun f e he => ?_⟩
  exact ((P.isIPOptimal_const_iff hq0 hq _ _).1 (hdec f)).2 e he

/-! ### Clusters and the satisfaction check -/

/-- A cluster of the decoding Tanner graph: a set of check vertices and a set of error vertices
(arXiv:2403.03272v2, §III.B). -/
structure Cluster (Con ι : Type*) where
  /-- The check vertices of the cluster. -/
  checks : Finset Con
  /-- The error vertices of the cluster. -/
  errors : Finset ι

variable [DecidableEq Con]

/-- The internal error vertices of a cluster: its error vertices all of whose neighbouring checks
belong to the cluster (arXiv:2403.03272v2, §III.B, "a vertex `v` is called internal to a cluster
`S` if all of its neighboring vertices belong to `S`"). -/
def internal (P : DistProblem Con Obs ι) (S : Cluster Con ι) : Finset ι :=
  S.errors.filter fun j => P.hyperedge j ⊆ S.checks

/-- A cluster is satisfiable for the observed checks `σ` if some configuration of its internal
error vertices is consistent with the observed checks in the cluster (arXiv:2403.03272v2,
§III.B). -/
def IsSatisfiable (P : DistProblem Con Obs ι) (σ : Con → F2) (S : Cluster Con ι) : Prop :=
  ∃ E : ι → F2, (∀ j, j ∉ P.internal S → E j = 0) ∧ ∀ i ∈ S.checks, (P.H *ᵥ E) i = σ i

/-- The restricted check matrix `H_S` of Algorithm 1 of arXiv:2403.03272v2: rows the checks of
`S`, columns the internal error vertices of `S`. -/
def clusterMatrix (P : DistProblem Con Obs ι) (S : Cluster Con ι) :
    Matrix S.checks (P.internal S) F2 :=
  Matrix.of fun i j => P.H i j

/-- Extending a configuration of the internal error vertices by zero. -/
def extendInternal [DecidableEq ι] (P : DistProblem Con Obs ι) (S : Cluster Con ι)
    (x : P.internal S → F2) : ι → F2 :=
  fun j => if h : j ∈ P.internal S then x ⟨j, h⟩ else 0

theorem mulVec_extendInternal [DecidableEq ι] (P : DistProblem Con Obs ι) (S : Cluster Con ι)
    (x : P.internal S → F2) (i : Con) :
    (P.H *ᵥ P.extendInternal S x) i = ∑ j : P.internal S, P.H i j * x j := by
  rw [mulVec, dotProduct, ← Finset.sum_subset (Finset.subset_univ (P.internal S))
    (fun j _ hj => by simp [extendInternal, hj]), ← Finset.sum_attach, Finset.univ_eq_attach]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [extendInternal, j.property]

/-- **Algorithm 1 of arXiv:2403.03272v2**: a cluster is satisfiable iff the `F₂` system
`H_S E_{S̄} = σ_S` has a solution. -/
theorem isSatisfiable_iff_exists_mulVec (P : DistProblem Con Obs ι) (σ : Con → F2)
    (S : Cluster Con ι) :
    P.IsSatisfiable σ S ↔ ∃ x, P.clusterMatrix S *ᵥ x = fun i : S.checks => σ i := by
  classical
  constructor
  · rintro ⟨E, hE, hσ⟩
    refine ⟨fun j => E j, funext fun i => ?_⟩
    rw [← hσ i i.property]
    have hE' : E = P.extendInternal S (fun j => E j) := by
      funext j
      by_cases hj : j ∈ P.internal S
      · simp [extendInternal, hj]
      · simp [extendInternal, hj, hE j hj]
    rw [hE', mulVec_extendInternal]
    simp [clusterMatrix, mulVec, dotProduct, extendInternal]
  · rintro ⟨x, hx⟩
    refine ⟨P.extendInternal S x, fun j hj => by simp [extendInternal, hj], fun i hi => ?_⟩
    rw [mulVec_extendInternal]
    exact congrFun hx ⟨i, hi⟩

/-- **The satisfaction check as an `F₂` criterion**: a cluster is satisfiable iff every
combination `y` of its checks that annihilates the columns of its internal errors
(`yᵀ H_S = 0`) has even overlap with the observed checks (`y · σ_S = 0`). -/
theorem isSatisfiable_iff_forall_vecMul_eq_zero (P : DistProblem Con Obs ι) (σ : Con → F2)
    (S : Cluster Con ι) :
    P.IsSatisfiable σ S ↔
      ∀ y : S.checks → F2, y ᵥ* P.clusterMatrix S = 0 → y ⬝ᵥ (fun i : S.checks => σ i) = 0 := by
  rw [isSatisfiable_iff_exists_mulVec, Matrix.exists_mulVec_eq_iff_forall_vecMul_eq_zero]

/-- A correction supported on the internal error vertices of a cluster flips only checks of the
cluster. -/
theorem mulVec_eq_zero_of_notMem_checks (P : DistProblem Con Obs ι) {S : Cluster Con ι}
    {E : ι → F2} (hE : ∀ j, j ∉ P.internal S → E j = 0) {i : Con} (hi : i ∉ S.checks) :
    (P.H *ᵥ E) i = 0 := by
  rw [mulVec, dotProduct]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hj : j ∈ P.internal S
  · have hsub : P.hyperedge j ⊆ S.checks := (Finset.mem_filter.1 hj).2
    have : P.H i j ≠ 1 := fun h => hi (hsub (mem_hyperedge.2 h))
    rcases F2.eq_zero_or_eq_one (P.H i j) with h | h
    · simp [h]
    · exact absurd h this
  · simp [hE j hj]

/-- **Validity of cluster-wise decoding** (arXiv:2403.03272v2, §III.B): if the clusters `S k` have
pairwise disjoint check sets, every flipped check lies in some cluster, and each `E k` is a
consistent configuration of the internal errors of `S k`, then `∑ₖ E k` has syndrome `σ`. -/
theorem mulVec_sum_eq_of_isSatisfiable (P : DistProblem Con Obs ι) {κ : Type*} [Fintype κ]
    (σ : Con → F2) (S : κ → Cluster Con ι) (E : κ → ι → F2)
    (hdisj : Pairwise fun k l => Disjoint (S k).checks (S l).checks)
    (hcover : ∀ i, σ i ≠ 0 → ∃ k, i ∈ (S k).checks)
    (hsupp : ∀ k j, j ∉ P.internal (S k) → E k j = 0)
    (hcons : ∀ k, ∀ i ∈ (S k).checks, (P.H *ᵥ E k) i = σ i) :
    P.H *ᵥ ∑ k, E k = σ := by
  funext i
  rw [mulVec_sum, Finset.sum_apply]
  by_cases hi : ∃ k, i ∈ (S k).checks
  · obtain ⟨k, hk⟩ := hi
    rw [Finset.sum_eq_single k]
    · exact hcons k i hk
    · intro l _ hlk
      refine P.mulVec_eq_zero_of_notMem_checks (hsupp l) fun hl => ?_
      exact Finset.disjoint_left.1 (hdisj hlk) hl hk
    · simp
  · push Not at hi
    rw [Finset.sum_eq_zero fun k _ => P.mulVec_eq_zero_of_notMem_checks (hsupp k) (hi k)]
    by_contra h
    obtain ⟨k, hk⟩ := hcover i (Ne.symm h)
    exact hi k hk

end DistProblem
