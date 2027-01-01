/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.PercolationUpperBoundClusterTail
import FTQCLean.FT.PercolationUpperBoundCoupling
import FTQCLean.ForMathlib.Probability.StatDist

/-!
# Classical block-tensor simulation of subcritical percolating noisy circuits

This file formalizes Theorem `thm:sim` of `docs/new-results/percolation-upper-bounds.tex`:
under independent wire noise with `(2 k - 1) a < 1` (for `k`-qubit gates, `D = 2 k`), a
truncated block-tensor simulator samples the full joint distribution of all mid-circuit
measurement outcomes of a `FixedScheduleCircuit` (including fresh qubits, resets, and arbitrary
classical feedforward) within total variation distance `ε`, while every density-matrix block
maintained by the simulator has at most `k s` qubits (Hilbert-space dimension
`≤ 2 ^ k * (max 1 (C N / ε)) ^ (k log 2 / θ)` for `s = ⌈θ⁻¹ log(C N / ε)⌉₊` and any
`0 < θ < (2 k - 1) KL(1 / (2 k - 1) ‖ a)`).

## Main definitions

* `PercolationUpperBound.MultiGraph.clusters`: the set of open-cluster equivalence classes of
  a percolated multigraph.
* `PercolationUpperBound.FixedScheduleCircuit.Rec`: full space-time measurement record.
* `PercolationUpperBound.FixedScheduleCircuit.outcomeProb`, `outcomeProbGiven`: exact joint
  Born-rule distribution of all measurement outcomes (overall and conditioned on open wires `Φ`).
* `PercolationUpperBound.FixedScheduleCircuit.truncOutcomeDist`: output distribution on
  `Option C.Rec` of the truncated simulator (aborting with `none` whenever some open cluster
  exceeds size `s`).
* `PercolationUpperBound.FixedScheduleCircuit.blockQubits`, `blockState`: cluster-local qubit
  blocks of size `≤ k s` and the cluster-local density-matrix evolution for fixed coins `Φ`,
  measurement record `r`, and cut-wire branch `j`.

## Main statements

* `PercolationUpperBound.FixedScheduleCircuit.outcomeProb_eq_sum_faultWeight`,
  `isProbDist_outcomeProb`, `isProbDist_truncOutcomeDist`.
* `PercolationUpperBound.FixedScheduleCircuit.statDist_truncOutcomeDist_eq_abortProb`:
  exact total variation distance `statDist (truncOutcomeDist s ρ₀) (liftSome (outcomeProb ρ₀))`
  equals the abort probability `Pr[∃ v, s < |C_Φ(v)|]`.
* `PercolationUpperBound.FixedScheduleCircuit.truncOutcomeDist_cond_eq`: conditioned on not
  aborting, the truncated simulator matches the exact circuit distribution conditioned on all
  clusters having size `≤ s`.
* `PercolationUpperBound.FixedScheduleCircuit.card_blockQubits_le`: every cluster block at
  every time step has at most `k * s` qubits on non-aborting realizations.
* `PercolationUpperBound.FixedScheduleCircuit.stateOfBranchPrefixGiven_eq_prod_blockState`,
  `trace_stateOfBranchGiven_eq_prod_blockState`: exact multi-block tensor-product invariant
  proving that every branch state and outcome probability factorizes into cluster-local
  density matrices of at most `k * s` qubits.
* `PercolationUpperBound.FixedScheduleCircuit.classical_simulation_tvDist_le`: full end-to-end
  Theorem `thm:sim` combining the binary-KL cluster-size union bound, total variation bound
  `≤ ε`, exact block-tensor factorization, and polynomial block-dimension bound.
-/

open Matrix Finset
open scoped Kronecker ComplexOrder MatrixOrder

namespace PercolationUpperBound

open UpperBounds.TwoQubit

/-! ### Part 1: Equivalence relation and partition into open clusters -/

namespace MultiGraph

variable {V Loc : Type*} [DecidableEq V] (G : MultiGraph V Loc)

/-- Reversing an edge at an incident vertex returns to the starting vertex, even for self-loops. -/
theorem other_other_of_inc {u : V} {e : Loc} (he : G.Inc e u) :
    G.other (G.other u e) e = u := by
  unfold other Inc at *
  split_ifs at * <;> grind

theorem valid_reverse {u : V} {l : List Loc} (hl : G.Valid u l) :
    G.Valid (G.endpoint u l) l.reverse ∧ G.endpoint (G.endpoint u l) l.reverse = u := by
  induction l generalizing u with
  | nil => simp
  | cons e rest ih =>
      obtain ⟨he, hrest⟩ := hl
      obtain ⟨hval_r, hend_r⟩ := ih hrest
      simp only [endpoint_cons, List.reverse_cons]
      rw [G.valid_append, G.endpoint_append, hend_r]
      refine ⟨⟨hval_r, G.inc_other u e, trivial⟩, ?_⟩
      simp only [endpoint_cons, endpoint_nil]
      exact G.other_other_of_inc he

theorem openReachable_refl (Φ : Finset Loc) (u : V) : G.OpenReachable Φ u u :=
  ⟨[], trivial, by simp, rfl⟩

theorem openReachable_symm {Φ : Finset Loc} {u w : V} (h : G.OpenReachable Φ u w) :
    G.OpenReachable Φ w u := by
  obtain ⟨l, hl, hΦ, rfl⟩ := h
  obtain ⟨hval, hend⟩ := G.valid_reverse hl
  exact ⟨l.reverse, hval, fun e he => hΦ e (List.mem_reverse.mp he), hend⟩

theorem openReachable_trans {Φ : Finset Loc} {u v w : V}
    (h1 : G.OpenReachable Φ u v) (h2 : G.OpenReachable Φ v w) :
    G.OpenReachable Φ u w := by
  obtain ⟨l₁, hl₁, hΦ₁, rfl⟩ := h1
  obtain ⟨l₂, hl₂, hΦ₂, rfl⟩ := h2
  refine ⟨l₁ ++ l₂, (G.valid_append u l₁ l₂).mpr ⟨hl₁, hl₂⟩, ?_, G.endpoint_append u l₁ l₂⟩
  intro e he
  rcases List.mem_append.mp he with h | h
  · exact hΦ₁ e h
  · exact hΦ₂ e h

theorem openCluster_eq_of_mem [Fintype V] {Φ : Finset Loc} {u w : V}
    (hw : w ∈ G.openCluster u Φ) : G.openCluster w Φ = G.openCluster u Φ := by
  have huw : G.OpenReachable Φ u w := G.mem_openCluster.mp hw
  ext x
  simp only [mem_openCluster]
  exact ⟨fun hwx => G.openReachable_trans huw hwx,
    fun hux => G.openReachable_trans (G.openReachable_symm huw) hux⟩

/-- The finite set of all open-cluster equivalence classes of `G` under open edge set `Φ`. -/
noncomputable def clusters [Fintype V] (Φ : Finset Loc) : Finset (Finset V) :=
  univ.image fun v : V => G.openCluster v Φ

theorem openCluster_mem_clusters [Fintype V] (Φ : Finset Loc) (v : V) :
    G.openCluster v Φ ∈ G.clusters Φ :=
  mem_image.mpr ⟨v, mem_univ v, rfl⟩

theorem mem_cluster_iff_eq [Fintype V] {Φ : Finset Loc} {K : Finset V}
    (hK : K ∈ G.clusters Φ) (v : V) :
    v ∈ K ↔ K = G.openCluster v Φ := by
  obtain ⟨u, _, rfl⟩ := mem_image.mp hK
  constructor
  · intro hv; exact (G.openCluster_eq_of_mem hv).symm
  · intro hEq; rw [hEq]; exact G.self_mem_openCluster v Φ

end MultiGraph

/-! ### Part 2: Partition equivalences and local single-qubit superoperators -/

section Helpers

/-- Equivalence decomposing functions `Q → α` along any partition `B : ι → Finset Q` defined by
an ownership map `owner : Q → ι`. -/
def partitionEquiv {ι Q α : Type*} (owner : Q → ι) (B : ι → Finset Q)
    (hB : ∀ q i, q ∈ B i ↔ owner q = i) :
    (Q → α) ≃ ((i : ι) → ({q // q ∈ B i} → α)) where
  toFun x i q := x q.val
  invFun f q := f (owner q) ⟨q, (hB q (owner q)).mpr rfl⟩
  left_inv _ := rfl
  right_inv f := by
    funext i ⟨q, hq⟩
    have hi : owner q = i := (hB q i).mp hq
    subst hi; rfl

theorem sum_prod_partition {ι Q α : Type*} [Fintype ι] [Fintype Q] [Fintype α] [DecidableEq Q]
    (owner : Q → ι) (B : ι → Finset Q) (hB : ∀ q i, q ∈ B i ↔ owner q = i)
    (F : (i : ι) → ({q // q ∈ B i} → α) → ℂ) :
    (∑ x : Q → α, ∏ i : ι, F i (fun q => x q.val)) =
      ∏ i : ι, ∑ y : {q // q ∈ B i} → α, F i y := by
  classical
  let e := partitionEquiv (α := α) owner B hB
  rw [← Equiv.sum_comp e.symm]
  have hterm : ∀ f : (i : ι) → ({q // q ∈ B i} → α),
      (∏ i : ι, F i (fun q => e.symm f q.val)) = ∏ i : ι, F i (f i) := fun f => by
    refine Finset.prod_congr rfl fun i _ => ?_
    congr 1
    funext ⟨q, hq⟩
    have hi : owner q = i := (hB q i).mp hq
    change f (owner q) ⟨q, _⟩ = f i ⟨q, hq⟩
    subst hi; rfl
  rw [Finset.sum_congr rfl fun f _ => hterm f]
  exact (Fintype.prod_sum F).symm

theorem sum_sum_prod_partition {ι Q α : Type*} [Fintype ι] [Fintype Q] [Fintype α] [DecidableEq Q]
    (owner : Q → ι) (B : ι → Finset Q) (hB : ∀ q i, q ∈ B i ↔ owner q = i)
    (F : (i : ι) → ({q // q ∈ B i} → α) → ({q // q ∈ B i} → α) → ℂ) :
    (∑ a : Q → α, ∑ b : Q → α, ∏ i : ι, F i (fun q => a q.val) (fun q => b q.val)) =
      ∏ i : ι, ∑ a : {q // q ∈ B i} → α, ∑ b : {q // q ∈ B i} → α, F i a b := by
  let ep : (Q → α) × (Q → α) ≃ (Q → α × α) :=
    { toFun := fun p q => (p.1 q, p.2 q)
      invFun := fun z => (fun q => (z q).1, fun q => (z q).2)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun _ => rfl }
  let G : (i : ι) → ({q // q ∈ B i} → α × α) → ℂ :=
    fun i z => F i (fun q => (z q).1) (fun q => (z q).2)
  have hlhs : (∑ a : Q → α, ∑ b : Q → α, ∏ i : ι, F i (fun q => a q.val) (fun q => b q.val)) =
      ∑ z : Q → α × α, ∏ i : ι, G i (fun q => z q.val) := by
    rw [← Fintype.sum_prod_type', ← Equiv.sum_comp ep.symm]
    rfl
  rw [hlhs, sum_prod_partition owner B hB G]
  refine Finset.prod_congr rfl fun i _ => ?_
  let epi : ({q // q ∈ B i} → α) × ({q // q ∈ B i} → α) ≃ ({q // q ∈ B i} → α × α) :=
    { toFun := fun p q => (p.1 q, p.2 q)
      invFun := fun z => (fun q => (z q).1, fun q => (z q).2)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun _ => rfl }
  rw [← Fintype.sum_prod_type', ← Equiv.sum_comp epi]
  rfl

variable {Q : Type} [DecidableEq Q]

/-- Matrix type on the Hilbert space of a subset `B ⊆ Q` of qubits. -/
abbrev QMatSub (B : Finset Q) := Matrix ({q // q ∈ B} → Fin 2) ({q // q ∈ B} → Fin 2) ℂ

/-- A generic single-qubit superoperator on `FinTwoOp Q` defined by its 4-index kernel
`W (x q) (y q) a b`. Both `kraus1MapQ` and `mp1MapQ` have this form. -/
def local1Op (q : Q) (W : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ) : FinTwoOp Q →ₗ[ℂ] FinTwoOp Q where
  toFun ρ := Matrix.of fun x y =>
    ∑ a : Fin 2, ∑ b : Fin 2,
      W (x q) (y q) a b * ρ (Function.update x q a) (Function.update y q b)
  map_add' ρ₁ ρ₂ := by
    ext x y
    simp only [Matrix.of_apply, Matrix.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c ρ := by
    ext x y
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => by ring

/-- Compose `local1Op q (W q)` over a list `l` of qubits. -/
def applyLocal1List (W : Q → Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ) :
    List Q → (FinTwoOp Q →ₗ[ℂ] FinTwoOp Q)
  | [] => LinearMap.id
  | q :: qs => (local1Op q (W q)).comp (applyLocal1List W qs)

/-- Closed-form coordinate expansion of `applyLocal1List W l` for any duplicate-free list `l`. -/
theorem applyLocal1List_apply (W : Q → Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ) :
    ∀ (l : List Q), l.Nodup → ∀ (ρ : FinTwoOp Q) (x y : Q → Fin 2),
      (applyLocal1List W l ρ) x y =
        ∑ a : {q // q ∈ l.toFinset} → Fin 2, ∑ b : {q // q ∈ l.toFinset} → Fin 2,
          (∏ q : {q // q ∈ l.toFinset}, W q.val (x q.val) (y q.val) (a q) (b q)) *
            ρ (fun q => if h : q ∈ l.toFinset then a ⟨q, h⟩ else x q)
              (fun q => if h : q ∈ l.toFinset then b ⟨q, h⟩ else y q)
  | [], _, ρ, x, y => by
      have huniv : (univ : Finset ({q // q ∈ ([] : List Q).toFinset} → Fin 2)) =
          {fun q => absurd q.property (by simp)} := by
        ext f; simp only [mem_univ, mem_singleton, true_iff]
        funext q; exact absurd q.property (by simp)
      simp only [applyLocal1List, LinearMap.id_apply]
      rw [huniv, Finset.sum_singleton, Finset.sum_singleton]
      have hprod1 :
          (∏ q : {q // q ∈ ([] : List Q).toFinset},
            W q.val (x q.val) (y q.val) (absurd q.property (by simp))
              (absurd q.property (by simp))) = 1 :=
        Finset.prod_eq_one fun q _ => absurd q.property (by simp)
      rw [hprod1, one_mul]
      simp
  | q :: qs, hnd, ρ, x, y => by
      obtain ⟨hq_not, hnd'⟩ := List.nodup_cons.mp hnd
      have hq_not_fs : q ∉ qs.toFinset := by simpa using hq_not
      let e : Fin 2 × ({i // i ∈ qs.toFinset} → Fin 2) ≃
          ({i // i ∈ (q :: qs).toFinset} → Fin 2) :=
        { toFun := fun p i =>
            if h : i.val = q then p.1
            else p.2 ⟨i.val, by
              have hi := List.mem_toFinset.mp i.property
              rcases List.mem_cons.mp hi with hEq | hmem
              · exact absurd hEq h
              · exact List.mem_toFinset.mpr hmem⟩
          invFun := fun f =>
            (f ⟨q, List.mem_toFinset.mpr List.mem_cons_self⟩,
             fun i => f ⟨i.val, List.mem_toFinset.mpr
               (List.mem_cons_of_mem q (List.mem_toFinset.mp i.property))⟩)
          left_inv := fun ⟨a₀, f⟩ => Prod.ext (by simp) (by
            funext ⟨i, hi⟩
            have hne : i ≠ q := fun hEq => hq_not_fs (hEq ▸ hi)
            simp [hne])
          right_inv := fun f => by
            funext ⟨i, hi⟩
            by_cases h : i = q
            · subst h; simp
            · simp [h] }
      simp only [applyLocal1List, LinearMap.comp_apply, local1Op, LinearMap.coe_mk, AddHom.coe_mk,
        Matrix.of_apply]
      have hrewrite :
          (∑ a : {i // i ∈ (q :: qs).toFinset} → Fin 2,
           ∑ b : {i // i ∈ (q :: qs).toFinset} → Fin 2,
             (∏ i : {i // i ∈ (q :: qs).toFinset}, W i.val (x i.val) (y i.val) (a i) (b i)) *
               ρ (fun i => if h : i ∈ (q :: qs).toFinset then a ⟨i, h⟩ else x i)
                 (fun i => if h : i ∈ (q :: qs).toFinset then b ⟨i, h⟩ else y i)) =
          ∑ a₀ : Fin 2, ∑ b₀ : Fin 2,
          ∑ a' : {i // i ∈ qs.toFinset} → Fin 2, ∑ b' : {i // i ∈ qs.toFinset} → Fin 2,
            (∏ i : {i // i ∈ (q :: qs).toFinset},
              W i.val (x i.val) (y i.val) (e (a₀, a') i) (e (b₀, b') i)) *
              ρ (fun i => if h : i ∈ (q :: qs).toFinset then e (a₀, a') ⟨i, h⟩ else x i)
                (fun i => if h : i ∈ (q :: qs).toFinset then e (b₀, b') ⟨i, h⟩ else y i) := by
        rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a₀ _ => ?_
        have hinner : ∀ a' : {i // i ∈ qs.toFinset} → Fin 2,
            (∑ b : {i // i ∈ (q :: qs).toFinset} → Fin 2,
              (∏ i : {i // i ∈ (q :: qs).toFinset},
                W i.val (x i.val) (y i.val) (e (a₀, a') i) (b i)) *
                ρ (fun i => if h : i ∈ (q :: qs).toFinset then e (a₀, a') ⟨i, h⟩ else x i)
                  (fun i => if h : i ∈ (q :: qs).toFinset then b ⟨i, h⟩ else y i)) =
            ∑ b₀ : Fin 2, ∑ b' : {i // i ∈ qs.toFinset} → Fin 2,
              (∏ i : {i // i ∈ (q :: qs).toFinset},
                W i.val (x i.val) (y i.val) (e (a₀, a') i) (e (b₀, b') i)) *
                ρ (fun i => if h : i ∈ (q :: qs).toFinset then e (a₀, a') ⟨i, h⟩ else x i)
                  (fun i => if h : i ∈ (q :: qs).toFinset then e (b₀, b') ⟨i, h⟩ else y i) :=
          fun a' => by rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
        rw [Finset.sum_congr rfl fun a' _ => hinner a', Finset.sum_comm]
      rw [hrewrite]
      refine Finset.sum_congr rfl fun a₀ _ => Finset.sum_congr rfl fun b₀ _ => ?_
      rw [applyLocal1List_apply W qs hnd' ρ (Function.update x q a₀) (Function.update y q b₀),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun a' _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b' _ => ?_
      have hprod :
          (∏ i : {i // i ∈ (q :: qs).toFinset},
              W i.val (x i.val) (y i.val) (e (a₀, a') i) (e (b₀, b') i)) =
          W q (x q) (y q) a₀ b₀ *
            ∏ i : {i // i ∈ qs.toFinset},
              W i.val (Function.update x q a₀ i.val) (Function.update y q b₀ i.val)
                (a' i) (b' i) := by
        let g : Q → ℂ := fun i =>
          if h : i ∈ (q :: qs).toFinset then
            W i (x i) (y i) (e (a₀, a') ⟨i, h⟩) (e (b₀, b') ⟨i, h⟩)
          else 1
        have hstep1 :
            (∏ i : {i // i ∈ (q :: qs).toFinset},
                W i.val (x i.val) (y i.val) (e (a₀, a') i) (e (b₀, b') i)) =
            ∏ i ∈ (q :: qs).toFinset, g i := by
          rw [← Finset.prod_coe_sort (q :: qs).toFinset g]
          refine Finset.prod_congr rfl fun ⟨i, hi⟩ _ => by simp only [g, hi, ↓reduceDIte]
        rw [hstep1]
        have hcons : (q :: qs).toFinset = insert q qs.toFinset := List.toFinset_cons
        rw [hcons, Finset.prod_insert hq_not_fs]
        have hhead : g q = W q (x q) (y q) a₀ b₀ := by
          have hmem : q ∈ (q :: qs).toFinset := List.mem_toFinset.mpr List.mem_cons_self
          simp only [g, hmem, ↓reduceDIte, e, Equiv.coe_fn_mk]
        rw [hhead, ← Finset.prod_coe_sort qs.toFinset g]
        congr 1
        refine Finset.prod_congr rfl fun ⟨i, hi⟩ _ => ?_
        have hne : i ≠ q := fun hEq => hq_not_fs (hEq ▸ hi)
        have hmem : i ∈ (q :: qs).toFinset :=
          List.mem_toFinset.mpr (List.mem_cons_of_mem q (List.mem_toFinset.mp hi))
        simp only [g, hmem, ↓reduceDIte, e, Equiv.coe_fn_mk, hne, Function.update_of_ne hne]
      have hx_eq : (fun i => if h : i ∈ qs.toFinset then a' ⟨i, h⟩ else Function.update x q a₀ i) =
          (fun i => if h : i ∈ (q :: qs).toFinset then e (a₀, a') ⟨i, h⟩ else x i) := by
        funext i
        by_cases hiq : i = q
        · subst hiq
          simp [hq_not_fs, e]
        · by_cases hiqs : i ∈ qs.toFinset
          · have hmem : i ∈ (q :: qs).toFinset :=
              List.mem_toFinset.mpr (List.mem_cons_of_mem q (List.mem_toFinset.mp hiqs))
            simp only [hiqs, hmem, ↓reduceDIte, e, Equiv.coe_fn_mk, hiq]
          · have hmem : i ∉ (q :: qs).toFinset := by
              intro h
              rcases List.mem_cons.mp (List.mem_toFinset.mp h) with hEq | hm
              · exact hiq hEq
              · exact hiqs (List.mem_toFinset.mpr hm)
            simp only [hiqs, hmem, ↓reduceDIte, Function.update_of_ne hiq]
      have hy_eq : (fun i => if h : i ∈ qs.toFinset then b' ⟨i, h⟩ else Function.update y q b₀ i) =
          (fun i => if h : i ∈ (q :: qs).toFinset then e (b₀, b') ⟨i, h⟩ else y i) := by
        funext i
        by_cases hiq : i = q
        · subst hiq
          simp [hq_not_fs, e]
        · by_cases hiqs : i ∈ qs.toFinset
          · have hmem : i ∈ (q :: qs).toFinset :=
              List.mem_toFinset.mpr (List.mem_cons_of_mem q (List.mem_toFinset.mp hiqs))
            simp only [hiqs, hmem, ↓reduceDIte, e, Equiv.coe_fn_mk, hiq]
          · have hmem : i ∉ (q :: qs).toFinset := by
              intro h
              rcases List.mem_cons.mp (List.mem_toFinset.mp h) with hEq | hm
              · exact hiq hEq
              · exact hiqs (List.mem_toFinset.mpr hm)
            simp only [hiqs, hmem, ↓reduceDIte, Function.update_of_ne hiq]
      rw [hprod, hx_eq, hy_eq]
      ring

/-- `kraus1MapQ q K` equals `local1Op q` with the Kraus kernel `∑ k, K_k i a * star (K_k j b)`. -/
theorem kraus1MapQ_eq_local1Op [Fintype Q] (q : Q) (K : KrausFamily (Fin 2) (Fin 2)) :
    kraus1MapQ q K =
      local1Op q (fun i j a b => ∑ k : K.Index, K.op k i a * star (K.op k j b)) := by
  ext ρ x y
  simp only [kraus1MapQ, local1Op, LinearMap.coe_mk, AddHom.coe_mk, Matrix.sum_apply,
    Matrix.of_apply]
  have h1 : ∀ k : K.Index,
      (lift1Q q (K.op k) * ρ * (lift1Q q (K.op k))ᴴ) x y =
        ∑ a : Fin 2, ∑ b : Fin 2,
          K.op k (x q) a * star (K.op k (y q) b) *
            ρ (Function.update x q a) (Function.update y q b) := fun k => by
    have hmul : ∀ z : Q → Fin 2,
        (lift1Q q (K.op k) * ρ) x z =
          ∑ a : Fin 2, K.op k (x q) a * ρ (Function.update x q a) z := fun z => by
      rw [Matrix.mul_apply]
      have hfilt : ∀ w : Q → Fin 2,
          lift1Q q (K.op k) x w * ρ w z =
            if ∀ i, i ≠ q → x i = w i then K.op k (x q) (w q) * ρ w z else 0 := fun w => by
        simp [lift1Q, ite_mul]
      rw [Finset.sum_congr rfl fun w _ => hfilt w, ← Finset.sum_filter]
      refine (Finset.sum_nbij' (fun a : Fin 2 => Function.update x q a) (fun w => w q)
        ?_ ?_ ?_ ?_ ?_).symm
      · intro a _
        refine mem_filter.mpr ⟨mem_univ _, fun i hi => by simp [Function.update_of_ne hi]⟩
      · intro _ _; exact mem_univ _
      · intro a _; simp
      · intro w hw
        have hEq := (mem_filter.mp hw).2
        funext i
        by_cases hi : i = q
        · subst hi; simp
        · simp [Function.update_of_ne hi, hEq i hi]
      · intro a _; simp
    rw [Matrix.mul_apply]
    have hfilt : ∀ z : Q → Fin 2,
        (lift1Q q (K.op k) * ρ) x z * (lift1Q q (K.op k))ᴴ z y =
          if ∀ i, i ≠ q → y i = z i then
            (lift1Q q (K.op k) * ρ) x z * star (K.op k (y q) (z q))
          else 0 := fun z => by
      simp [Matrix.conjTranspose_apply, lift1Q, apply_ite star, mul_ite]
    rw [Finset.sum_congr rfl fun z _ => hfilt z, ← Finset.sum_filter]
    have hbij :
        (∑ z ∈ univ.filter fun z : Q → Fin 2 => ∀ i, i ≠ q → y i = z i,
          (lift1Q q (K.op k) * ρ) x z * star (K.op k (y q) (z q))) =
        ∑ b : Fin 2, (lift1Q q (K.op k) * ρ) x (Function.update y q b) *
          star (K.op k (y q) b) := by
      refine (Finset.sum_nbij' (fun b : Fin 2 => Function.update y q b) (fun z => z q)
        ?_ ?_ ?_ ?_ ?_).symm
      · intro b _
        refine mem_filter.mpr ⟨mem_univ _, fun i hi => by simp [Function.update_of_ne hi]⟩
      · intro _ _; exact mem_univ _
      · intro b _; simp
      · intro z hz
        have hEq := (mem_filter.mp hz).2
        funext i
        by_cases hi : i = q
        · subst hi; simp
        · simp [Function.update_of_ne hi, hEq i hi]
      · intro b _; simp
    rw [hbij]
    simp_rw [hmul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [Finset.sum_congr rfl fun k _ => h1 k, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_mul]

/-- `mp1MapQ q F σ` equals `local1Op q` with the separable kernel `F b a * σ i j`. -/
theorem mp1MapQ_eq_local1Op (q : Q) (F σ : M2) :
    mp1MapQ q F σ = local1Op q (fun i j a b => F b a * σ i j) := by
  ext ρ x y
  simp only [mp1MapQ, local1Op, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- Positivity of `gateMapQ S K` on positive semidefinite states. -/
theorem posSemidef_gateMapQ [Fintype Q] (S : Finset Q)
    (K : KrausFamily ({q // q ∈ S} → Fin 2) ({q // q ∈ S} → Fin 2))
    {ρ : FinTwoOp Q} (hρ : ρ.PosSemidef) : (gateMapQ S K ρ).PosSemidef := by
  change (∑ k : K.Index, liftQ S (K.op k) * ρ * (liftQ S (K.op k))ᴴ).PosSemidef
  exact Matrix.posSemidef_sum _ fun k _ => hρ.mul_mul_conjTranspose_same (liftQ S (K.op k))

/-- Positivity of `kraus1MapQ q K` on positive semidefinite states. -/
theorem posSemidef_kraus1MapQ [Fintype Q] (q : Q) (K : KrausFamily (Fin 2) (Fin 2))
    {ρ : FinTwoOp Q} (hρ : ρ.PosSemidef) : (kraus1MapQ q K ρ).PosSemidef := by
  change (∑ k : K.Index, lift1Q q (K.op k) * ρ * (lift1Q q (K.op k))ᴴ).PosSemidef
  exact Matrix.posSemidef_sum _ fun k _ => hρ.mul_mul_conjTranspose_same (lift1Q q (K.op k))

/-- Positivity of `mp1MapQ q F σ` when `F` and `σ` are positive semidefinite. -/
theorem posSemidef_mp1MapQ [Finite Q] (q : Q) {F σ : M2} (hF : F.PosSemidef) (hσ : σ.PosSemidef)
    {ρ : FinTwoOp Q} (hρ : ρ.PosSemidef) : (mp1MapQ q F σ ρ).PosSemidef := by
  cases nonempty_fintype Q
  let sf : M2 := CFC.sqrt F
  let ss : M2 := CFC.sqrt σ
  have hsf_psd : sf.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg F)
  have hss_psd : ss.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg σ)
  have hsf_H : sfᴴ = sf := hsf_psd.isHermitian.eq
  have hss_H : ssᴴ = ss := hss_psd.isHermitian.eq
  have hsf_sq : sf * sf = F := CFC.sqrt_mul_sqrt_self F hF.nonneg
  have hss_sq : ss * ss = σ := CFC.sqrt_mul_sqrt_self σ hσ.nonneg
  let K : KrausFamily (Fin 2) (Fin 2) :=
    { Index := Fin 2 × Fin 2
      op := fun p => Matrix.of fun i a => ss i p.1 * sf p.2 a }
  have hEq : mp1MapQ q F σ ρ = kraus1MapQ q K ρ := by
    rw [mp1MapQ_eq_local1Op, kraus1MapQ_eq_local1Op]
    congr 2
    funext i j a b
    simp only [K, Matrix.of_apply, Fintype.sum_prod_type]
    have hsum1 : ∑ r : Fin 2, ss i r * star (ss j r) = σ i j := by
      have hss' : ss * ssᴴ = σ := by rw [hss_H, hss_sq]
      have := congrArg (fun M : M2 => M i j) hss'
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using this
    have hsum2 : ∑ c : Fin 2, sf c a * star (sf c b) = F b a := by
      have hFt : sfᴴ * sf = F := by rw [hsf_H, hsf_sq]
      have := congrArg (fun M : M2 => M b a) hFt
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply] at this
      rw [← this]
      refine Finset.sum_congr rfl fun c _ => by ring
    calc F b a * σ i j
        = (∑ c : Fin 2, sf c a * star (sf c b)) * (∑ r : Fin 2, ss i r * star (ss j r)) := by
          rw [hsum1, hsum2]
      _ = ∑ r : Fin 2, ∑ c : Fin 2,
            (ss i r * sf c a) * star (ss j r * sf c b) := by
          rw [Finset.sum_mul_sum, Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => by
            rw [star_mul']; ring
  rw [hEq]
  exact posSemidef_kraus1MapQ q K hρ

/-- Positivity of an entrywise product of single-qubit PSD matrices over a finite qubit set `Q`. -/
theorem posSemidef_prodQ {Q : Type} [Fintype Q] (M : Q → M2) (hM : ∀ q, (M q).PosSemidef) :
    (Matrix.of fun x y : Q → Fin 2 => ∏ q : Q, M q (x q) (y q)).PosSemidef := by
  classical
  let sq : Q → M2 := fun q => CFC.sqrt (M q)
  have hsq : ∀ q, sq q * (sq q)ᴴ = M q := fun q => by
    have hpsd : (sq q).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (M q))
    rw [hpsd.isHermitian.eq, CFC.sqrt_mul_sqrt_self (M q) (hM q).nonneg]
  let A : FinTwoOp Q := Matrix.of fun x z => ∏ q : Q, sq q (x q) (z q)
  have hEq : (Matrix.of fun x y : Q → Fin 2 => ∏ q : Q, M q (x q) (y q)) = A * 1 * Aᴴ := by
    rw [Matrix.mul_one]
    ext x y
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, A]
    have hprod : ∀ q : Q, M q (x q) (y q) = ∑ b : Fin 2, sq q (x q) b * star (sq q (y q) b) :=
      fun q => by
        have := congrArg (fun N : M2 => N (x q) (y q)) (hsq q)
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using this.symm
    rw [Finset.prod_congr rfl fun q _ => hprod q, Fintype.prod_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [star_prod, ← Finset.prod_mul_distrib]
  rw [hEq]
  exact Matrix.PosSemidef.one.mul_mul_conjTranspose_same A

end Helpers

/-! ### Part 3: Measurement-outcome law and truncated simulator TV bound -/

namespace FixedScheduleCircuit

variable {Q : Type} [Fintype Q] [DecidableEq Q] {T : ℕ} (C : FixedScheduleCircuit Q T)

/-- A complete measurement outcome record across all time steps `t = 0, 1, ..., T`. -/
abbrev Rec := ∀ t : Fin (T + 1), Fin (C.sched.numGates t) → C.Out

/-- Classical measurement history collected from times `0, 1, ..., k - 1`. -/
def recHistPrefix (r : C.Rec) : (k : ℕ) → k ≤ T + 1 → List C.Out
  | 0, _ => []
  | k + 1, hk => recHistPrefix r k (Nat.le_of_succ_le hk) ++ List.ofFn (r ⟨k, hk⟩)

/-- Unnormalized physical circuit evolution through gate layer `k ≤ T` on record `r`. -/
noncomputable def statePrefixMap (r : C.Rec) :
    (k : ℕ) → k ≤ T → (FinTwoOp Q →ₗ[ℂ] FinTwoOp Q)
  | 0, _ => C.gateLayerMap ⟨0, Nat.zero_lt_succ T⟩ [] (r ⟨0, Nat.zero_lt_succ T⟩)
  | k + 1, hk =>
      (C.gateLayerMap ⟨k + 1, by omega⟩ (C.recHistPrefix r (k + 1) (by omega))
        (r ⟨k + 1, by omega⟩)).comp
        ((C.noiseLayer ⟨k, by omega⟩).comp (statePrefixMap r k (by omega)))

/-- Unnormalized fixed-coin circuit evolution through gate layer `k ≤ T` on record `r`. -/
noncomputable def statePrefixMapGiven (Φ : Finset (Fin T × Q)) (r : C.Rec) :
    (k : ℕ) → k ≤ T → (FinTwoOp Q →ₗ[ℂ] FinTwoOp Q)
  | 0, _ => C.gateLayerMap ⟨0, Nat.zero_lt_succ T⟩ [] (r ⟨0, Nat.zero_lt_succ T⟩)
  | k + 1, hk =>
      (C.gateLayerMap ⟨k + 1, by omega⟩ (C.recHistPrefix r (k + 1) (by omega))
        (r ⟨k + 1, by omega⟩)).comp
        ((C.noiseLayerGiven Φ ⟨k, by omega⟩).comp (statePrefixMapGiven Φ r k (by omega)))

/-- Unnormalized final quantum state of the physical circuit for measurement record `r`. -/
noncomputable def stateOfRecord (r : C.Rec) (ρ₀ : M2) : FinTwoOp Q :=
  C.statePrefixMap r T le_rfl (C.initEmbed ρ₀)

/-- Unnormalized final quantum state for fixed open wires `Φ` and measurement record `r`. -/
noncomputable def stateOfRecordGiven (Φ : Finset (Fin T × Q)) (r : C.Rec) (ρ₀ : M2) : FinTwoOp Q :=
  C.statePrefixMapGiven Φ r T le_rfl (C.initEmbed ρ₀)

/-- Exact Born-rule probability of full measurement record `r` on input state `ρ₀`. -/
noncomputable def outcomeProb (ρ₀ : M2) (r : C.Rec) : ℝ :=
  (C.stateOfRecord r ρ₀).trace.re

/-- Exact Born-rule probability of full measurement record `r` conditioned on open wires `Φ`. -/
noncomputable def outcomeProbGiven (Φ : Finset (Fin T × Q)) (ρ₀ : M2) (r : C.Rec) : ℝ :=
  (C.stateOfRecordGiven Φ r ρ₀).trace.re

private lemma statePrefixMapGiven_congr {Φ₁ Φ₂ : Finset (Fin T × Q)} (r : C.Rec) :
    ∀ (k : ℕ) (hk : k ≤ T),
      (∀ (s : Fin T) (q : Q), s.val < k → ((s, q) ∈ Φ₁ ↔ (s, q) ∈ Φ₂)) →
      C.statePrefixMapGiven Φ₁ r k hk = C.statePrefixMapGiven Φ₂ r k hk
  | 0, _, _ => rfl
  | k + 1, hk, hcongr => by
      simp only [statePrefixMapGiven]
      have hprev := statePrefixMapGiven_congr r k (by omega) fun s q hs =>
        hcongr s q (by omega)
      have hnl : C.noiseLayerGiven Φ₁ ⟨k, by omega⟩ = C.noiseLayerGiven Φ₂ ⟨k, by omega⟩ := by
        have hlist : ∀ l : List Q,
            C.applyWireListGiven Φ₁ ⟨k, by omega⟩ l = C.applyWireListGiven Φ₂ ⟨k, by omega⟩ l := by
          intro l
          induction l with
          | nil => rfl
          | cons q qs ih =>
              simp only [applyWireListGiven, wireMapGiven]
              have hq : ((⟨k, by omega⟩ : Fin T), q) ∈ Φ₁ ↔ ((⟨k, by omega⟩ : Fin T), q) ∈ Φ₂ :=
                hcongr ⟨k, by omega⟩ q (by simp)
              by_cases h1 : ((⟨k, by omega⟩ : Fin T), q) ∈ Φ₁
              · simp only [h1, hq.mp h1, ↓reduceIte, ih]
              · simp only [h1, mt hq.mpr h1, ↓reduceIte, ih]
        exact hlist (Fintype.univList Q)
      rw [hprev, hnl]

private def prefEmb (k : ℕ) : ({s : Fin T // s.val < k} × Q) ↪ (Fin T × Q) where
  toFun p := (p.1.val, p.2)
  inj' a b h := by
    rcases Prod.mk.inj h with ⟨h1, h2⟩
    exact Prod.ext (Subtype.ext h1) h2

private def prefHeadEmb (Q : Type) (T : ℕ) (k : ℕ) :
    ({s : Fin T // s.val < k} × Q) ↪ ({s : Fin T // s.val < k + 1} × Q) where
  toFun p := (⟨p.1.val, by have := p.1.property; omega⟩, p.2)
  inj' a b h := by
    rcases Prod.mk.inj h with ⟨h1, h2⟩
    have h1' : a.1.val = b.1.val := congrArg (fun x : {s : Fin T // s.val < k + 1} => x.val) h1
    exact Prod.ext (Subtype.ext h1') h2

@[simp] private lemma prefHeadEmb_apply (Q : Type) (T : ℕ) (k : ℕ)
    (p : {s : Fin T // s.val < k} × Q) :
    prefHeadEmb Q T k p = (⟨p.1.val, by have := p.1.property; omega⟩, p.2) := rfl

private def prefTailEmb (Q : Type) (T : ℕ) (k : ℕ) (hk : k < T) :
    Q ↪ ({s : Fin T // s.val < k + 1} × Q) where
  toFun q := (⟨⟨k, hk⟩, Nat.lt_succ_self k⟩, q)
  inj' _ _ h := (Prod.mk.inj h).2

@[simp] private lemma prefTailEmb_apply (Q : Type) (T : ℕ) (k : ℕ) (hk : k < T) (q : Q) :
    prefTailEmb Q T k hk q = (⟨⟨k, hk⟩, Nat.lt_succ_self k⟩, q) := rfl

private def prefSplitEquiv (Q : Type) [Fintype Q] [DecidableEq Q] (T : ℕ) (k : ℕ) (hk : k < T) :
    Finset ({s : Fin T // s.val < k} × Q) × Finset Q ≃
      Finset ({s : Fin T // s.val < k + 1} × Q) where
  toFun p := p.1.map (prefHeadEmb Q T k) ∪ p.2.map (prefTailEmb Q T k hk)
  invFun Ψ :=
    (univ.filter fun p => prefHeadEmb Q T k p ∈ Ψ,
     univ.filter fun q => prefTailEmb Q T k hk q ∈ Ψ)
  left_inv := fun ⟨Ψ', S⟩ => Prod.ext
    (by
      ext p
      simp only [mem_filter, mem_univ, true_and, mem_union, mem_map, prefHeadEmb_apply,
        prefTailEmb_apply, Prod.mk.injEq, Subtype.mk.injEq]
      constructor
      · rintro (⟨p', hp', h1, h2⟩ | ⟨_, _, h1, _⟩)
        · have : p' = p := Prod.ext (Subtype.ext h1) h2
          rwa [← this]
        · have hlt := p.1.property
          have hv : k = p.1.val.val := congrArg Fin.val h1
          omega
      · intro hp; exact Or.inl ⟨p, hp, rfl, rfl⟩)
    (by
      ext q
      simp only [mem_filter, mem_univ, true_and, mem_union, mem_map, prefHeadEmb_apply,
        prefTailEmb_apply, Prod.mk.injEq, Subtype.mk.injEq]
      constructor
      · rintro (⟨p', _, h1, _⟩ | ⟨q', hq', h2⟩)
        · have hlt := p'.1.property
          have hv : p'.1.val.val = k := congrArg Fin.val h1
          omega
        · rwa [← h2]
      · intro hq; exact Or.inr ⟨q, hq, rfl⟩)
  right_inv := fun Ψ => by
    ext ⟨⟨s, hs⟩, q⟩
    simp only [mem_union, mem_map, prefHeadEmb_apply, prefTailEmb_apply]
    constructor
    · rintro (⟨p, hp, hEq⟩ | ⟨q', hq', hEq⟩)
      · have h1 := (mem_filter.mp hp).2
        simpa [prefHeadEmb_apply, hEq] using h1
      · have h1 := (mem_filter.mp hq').2
        simpa [prefTailEmb_apply, hEq] using h1
    · intro hmem
      by_cases hsk : s.val < k
      · exact Or.inl ⟨(⟨s, hsk⟩, q), mem_filter.mpr ⟨mem_univ _, hmem⟩, rfl⟩
      · have hfin : s = ⟨k, hk⟩ := Fin.ext (show s.val = k by have hs1 : s.val < k + 1 := hs; omega)
        subst hfin
        exact Or.inr ⟨q, mem_filter.mpr ⟨mem_univ _, hmem⟩, rfl⟩

private lemma faultWeight_prefSplitEquiv (k : ℕ) (hk : k < T)
    (Ψ' : Finset ({s : Fin T // s.val < k} × Q)) (S : Finset Q) :
    faultWeight
      (fun p : {s : Fin T // s.val < k + 1} × Q => C.openProb (p.1.val, p.2))
      (prefSplitEquiv Q T k hk (Ψ', S)) =
    faultWeight
      (fun p : {s : Fin T // s.val < k} × Q => C.openProb (p.1.val, p.2)) Ψ' *
      faultWeight (fun q => C.openProb (⟨k, hk⟩, q)) S := by
  have hdisj : ∀ (A : Finset ({s : Fin T // s.val < k} × Q)) (B : Finset Q),
      Disjoint (A.map (prefHeadEmb Q T k)) (B.map (prefTailEmb Q T k hk)) := fun A B => by
    rw [Finset.disjoint_left]
    intro x h1 h2
    obtain ⟨p, _, rfl⟩ := mem_map.mp h1
    obtain ⟨q, _, hEq⟩ := mem_map.mp h2
    have hval : k = p.1.val.val := congrArg (fun z => z.1.val.val) hEq
    have := p.1.property; omega
  have hcomp : (prefSplitEquiv Q T k hk (Ψ', S))ᶜ =
      Ψ'ᶜ.map (prefHeadEmb Q T k) ∪ Sᶜ.map (prefTailEmb Q T k hk) := by
    ext ⟨⟨s, hs⟩, q⟩
    simp only [mem_compl, prefSplitEquiv, Equiv.coe_fn_mk, mem_union, mem_map, prefHeadEmb_apply,
      prefTailEmb_apply]
    by_cases hsk : s.val < k
    · constructor
      · intro hnot
        left
        refine ⟨(⟨s, hsk⟩, q), ?_, rfl⟩
        exact fun hp => hnot (Or.inl ⟨(⟨s, hsk⟩, q), hp, rfl⟩)
      · rintro (⟨p, hp, hEq⟩ | ⟨_, _, hEq⟩)
        · rintro (⟨p', hp', hEq'⟩ | ⟨_, _, hEq'⟩)
          · have hpp : p' = p := (prefHeadEmb Q T k).injective (hEq'.trans hEq.symm)
            exact hp (hpp ▸ hp')
          · have hv : k = s.val := congrArg (fun z => z.1.val.val) hEq'; omega
        · have hv : k = s.val := congrArg (fun z => z.1.val.val) hEq; omega
    · have hfin : s = ⟨k, hk⟩ := Fin.ext (show s.val = k by have hs1 : s.val < k + 1 := hs; omega)
      subst hfin
      constructor
      · intro hnot
        right
        refine ⟨q, ?_, rfl⟩
        exact fun hq => hnot (Or.inr ⟨q, hq, rfl⟩)
      · rintro (⟨p, _, hEq⟩ | ⟨q', hq', hEq⟩)
        · have := p.1.property
          have hv : p.1.val.val = k := congrArg (fun z => z.1.val.val) hEq
          omega
        · rintro (⟨p, _, hEq'⟩ | ⟨q'', hq'', hEq'⟩)
          · have := p.1.property
            have hv : p.1.val.val = k := congrArg (fun z => z.1.val.val) hEq'
            omega
          · have hqq : q'' = q' := (prefTailEmb Q T k hk).injective (hEq'.trans hEq.symm)
            exact hq' (hqq ▸ hq'')
  simp only [faultWeight]
  have h1 : ∏ p ∈ prefSplitEquiv Q T k hk (Ψ', S), C.openProb (p.1.val, p.2) =
      (∏ p ∈ Ψ', C.openProb (p.1.val, p.2)) * ∏ q ∈ S, C.openProb (⟨k, hk⟩, q) := by
    simp only [prefSplitEquiv, Equiv.coe_fn_mk]
    rw [Finset.prod_union (hdisj Ψ' S), Finset.prod_map, Finset.prod_map]
    rfl
  have h2 : ∏ p ∈ (prefSplitEquiv Q T k hk (Ψ', S))ᶜ,
      (1 - C.openProb (p.1.val, p.2)) =
      (∏ p ∈ Ψ'ᶜ, (1 - C.openProb (p.1.val, p.2))) *
        ∏ q ∈ Sᶜ, (1 - C.openProb (⟨k, hk⟩, q)) := by
    rw [hcomp, Finset.prod_union (hdisj Ψ'ᶜ Sᶜ), Finset.prod_map, Finset.prod_map]
    rfl
  rw [h1, h2]
  ring

private lemma statePrefixMap_eq_sum (r : C.Rec) :
    ∀ (k : ℕ) (hk : k ≤ T),
      C.statePrefixMap r k hk =
        ∑ Ψ : Finset ({s : Fin T // s.val < k} × Q),
          (faultWeight (fun p : {s : Fin T // s.val < k} × Q =>
            C.openProb (p.1.val, p.2)) Ψ : ℂ) •
          C.statePrefixMapGiven (Ψ.map (prefEmb (Q := Q) (T := T) k)) r k hk
  | 0, _ => by
      have : IsEmpty ({s : Fin T // s.val < 0} × Q) :=
        ⟨fun p => by have := p.1.property; omega⟩
      have huniv :
          (Finset.univ : Finset (Finset ({s : Fin T // s.val < 0} × Q))) = {∅} :=
        Finset.ext fun Ψ => by
          simp only [mem_univ, mem_singleton, true_iff]
          exact Finset.eq_empty_of_isEmpty Ψ
      have hfw0 : faultWeight (fun p : {s : Fin T // s.val < 0} × Q =>
          C.openProb (p.1.val, p.2)) ∅ = 1 := by
        have hc : (∅ : Finset ({s : Fin T // s.val < 0} × Q))ᶜ = ∅ :=
          Finset.eq_empty_of_isEmpty _
        simp [faultWeight, hc]
      rw [huniv, Finset.sum_singleton, hfw0, Complex.ofReal_one, one_smul]
      rfl
  | k + 1, hk => by
      let eSplit := prefSplitEquiv Q T k (by omega)
      rw [statePrefixMap, statePrefixMap_eq_sum r k (by omega),
        C.noiseLayer_eq_sum ⟨k, by omega⟩]
      have hstep :
          (C.gateLayerMap ⟨k + 1, by omega⟩ (C.recHistPrefix r (k + 1) (by omega))
            (r ⟨k + 1, by omega⟩)).comp
            ((∑ S : Finset Q,
              ((faultWeight (fun q => C.openProb (⟨k, by omega⟩, q)) S : ℝ) : ℂ) •
                C.applyWireListGivenS S ⟨k, by omega⟩ (Fintype.univList Q)).comp
              (∑ Ψ' : Finset ({s : Fin T // s.val < k} × Q),
                (faultWeight (fun p : {s : Fin T // s.val < k} × Q =>
                  C.openProb (p.1.val, p.2)) Ψ' : ℂ) •
                C.statePrefixMapGiven (Ψ'.map (prefEmb (Q := Q) (T := T) k)) r k (by omega))) =
          ∑ Ψ' : Finset ({s : Fin T // s.val < k} × Q), ∑ S : Finset Q,
            (faultWeight (fun p : {s : Fin T // s.val < k + 1} × Q =>
              C.openProb (p.1.val, p.2)) (eSplit (Ψ', S)) : ℂ) •
            C.statePrefixMapGiven ((eSplit (Ψ', S)).map (prefEmb (Q := Q) (T := T) (k + 1)))
              r (k + 1) hk := by
        refine LinearMap.ext fun ρ => ?_
        simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply, map_sum,
          map_smul]
        refine Finset.sum_congr rfl fun Ψ' _ => ?_
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [smul_smul]
        have hfw :
            (faultWeight (fun p : {s : Fin T // s.val < k} × Q =>
                C.openProb (p.1.val, p.2)) Ψ' : ℂ) *
              ((faultWeight (fun q => C.openProb (⟨k, by omega⟩, q)) S : ℝ) : ℂ) =
            (faultWeight (fun p : {s : Fin T // s.val < k + 1} × Q =>
              C.openProb (p.1.val, p.2)) (eSplit (Ψ', S)) : ℂ) := by
          have := C.faultWeight_prefSplitEquiv k (by omega) Ψ' S
          change _ = (faultWeight _ (prefSplitEquiv Q T k (by omega) (Ψ', S)) : ℂ)
          rw [this]; push_cast; ring
        have hnl : C.applyWireListGivenS S ⟨k, by omega⟩ (Fintype.univList Q) =
            C.noiseLayerGiven ((eSplit (Ψ', S)).map (prefEmb (Q := Q) (T := T) (k + 1)))
              ⟨k, by omega⟩ := by
          have hlist : ∀ l : List Q,
              C.applyWireListGivenS S ⟨k, by omega⟩ l =
                C.applyWireListGiven ((eSplit (Ψ', S)).map (prefEmb (Q := Q) (T := T) (k + 1)))
                  ⟨k, by omega⟩ l := by
            intro l
            induction l with
            | nil => rfl
            | cons q qs ih =>
                simp only [applyWireListGivenS, applyWireListGiven, wireMapGivenS, wireMapGiven]
                have hiff : q ∈ S ↔
                    (⟨k, by omega⟩, q) ∈
                      (eSplit (Ψ', S)).map (prefEmb (Q := Q) (T := T) (k + 1)) := by
                  simp only [eSplit, prefSplitEquiv, Equiv.coe_fn_mk, mem_map, mem_union,
                    prefHeadEmb_apply, prefTailEmb_apply]
                  constructor
                  · intro hq
                    exact ⟨(⟨⟨k, by omega⟩, Nat.lt_succ_self k⟩, q),
                      Or.inr ⟨q, hq, rfl⟩, rfl⟩
                  · rintro ⟨x, h1 | h2, hEq⟩
                    · obtain ⟨p, _, hpEq⟩ := h1
                      have hlt := p.1.property
                      have h1' : (p.1.val, p.2) = (⟨k, by omega⟩, q) := by
                        have hx : x = (⟨p.1.val, by omega⟩, p.2) := hpEq.symm
                        rw [hx] at hEq; exact hEq
                      have hv : p.1.val.val = k := congrArg (fun z : Fin T × Q => z.1.val) h1'
                      omega
                    · obtain ⟨q'', hq'', hqEq⟩ := h2
                      have h1' : ((⟨k, by omega⟩ : Fin T), q'') = (⟨k, by omega⟩, q) := by
                        rw [← hqEq] at hEq; exact hEq
                      have hqq : q'' = q := (Prod.mk.inj h1').2
                      rwa [← hqq]
                by_cases hq : q ∈ S
                · simp only [hq, hiff.mp hq, ↓reduceIte, ih]
                · simp only [hq, mt hiff.mpr hq, ↓reduceIte, ih]
          exact hlist (Fintype.univList Q)
        have hprev :
            C.statePrefixMapGiven (Ψ'.map (prefEmb (Q := Q) (T := T) k)) r k (by omega) =
            C.statePrefixMapGiven ((eSplit (Ψ', S)).map (prefEmb (Q := Q) (T := T) (k + 1)))
              r k (by omega) := by
          refine C.statePrefixMapGiven_congr r k (by omega) fun s q hs => ?_
          simp only [eSplit, prefSplitEquiv, Equiv.coe_fn_mk, mem_map, mem_union,
            prefHeadEmb_apply, prefTailEmb_apply]
          constructor
          · rintro ⟨p, hp, hEq⟩
            exact ⟨(⟨p.1.val, by have := p.1.property; omega⟩, p.2),
              Or.inl ⟨p, hp, rfl⟩, hEq⟩
          · rintro ⟨x, h1 | h2, hEq⟩
            · obtain ⟨p, hp, hpEq⟩ := h1
              refine ⟨p, hp, ?_⟩
              rw [← hpEq] at hEq; exact hEq
            · obtain ⟨q'', _, hqEq⟩ := h2
              have h1' : ((⟨k, by omega⟩ : Fin T), q'') = (s, q) := by
                rw [← hqEq] at hEq; exact hEq
              have hv : k = s.val := congrArg (fun z : Fin T × Q => z.1.val) h1'
              omega
        rw [hfw, hnl, hprev]
        rfl
      rw [hstep]
      conv_rhs => rw [← Equiv.sum_comp eSplit, Fintype.sum_prod_type]

/-- **Coin decomposition of post-measurement states**: `stateOfRecord r ρ₀` is the exact
Bernoulli average over open edge sets `Φ` of `stateOfRecordGiven Φ r ρ₀`. -/
theorem stateOfRecord_eq_sum_faultWeight (r : C.Rec) (ρ₀ : M2) :
    C.stateOfRecord r ρ₀ =
      ∑ Φ : Finset (Fin T × Q),
        (faultWeight C.openProb Φ : ℂ) • C.stateOfRecordGiven Φ r ρ₀ := by
  let eT : ({s : Fin T // s.val < T} × Q) ≃ (Fin T × Q) :=
    { toFun := fun p => (p.1.val, p.2)
      invFun := fun p => (⟨p.1, p.1.isLt⟩, p.2)
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  have hmap := C.statePrefixMap_eq_sum r T le_rfl
  change (C.statePrefixMap r T le_rfl) (C.initEmbed ρ₀) = _
  rw [hmap, LinearMap.sum_apply]
  refine (Finset.sum_nbij' (fun Ψ => Ψ.map (prefEmb (Q := Q) (T := T) T))
    (fun Φ => Φ.map eT.symm.toEmbedding) ?_ ?_ ?_ ?_ ?_)
  · intro _ _; exact mem_univ _
  · intro _ _; exact mem_univ _
  · intro Ψ _
    ext ⟨⟨s, hs⟩, q⟩
    rw [mem_map]
    constructor
    · rintro ⟨p, hp_map, h2⟩
      obtain ⟨p', hp', h1⟩ := mem_map.mp hp_map
      have hEq : p' = (⟨s, hs⟩, q) := by
        have h1' : p = (p'.1.val, p'.2) := h1.symm
        have h2' : ((⟨p.1, p.1.isLt⟩, p.2) : {s : Fin T // s.val < T} × Q) = (⟨s, hs⟩, q) := h2
        rw [h1'] at h2'
        rcases Prod.mk.inj h2' with ⟨ha, hb⟩
        exact Prod.ext (Subtype.ext (congrArg Subtype.val ha)) hb
      rwa [← hEq]
    · intro hp
      exact ⟨(s, q), mem_map.mpr ⟨(⟨s, hs⟩, q), hp, rfl⟩, rfl⟩
  · intro Φ _
    ext ⟨s, q⟩
    rw [mem_map]
    constructor
    · rintro ⟨p, hp_map, h2⟩
      obtain ⟨p', hp', h1⟩ := mem_map.mp hp_map
      have hEq : p' = (s, q) := by
        have h1' : p = (⟨p'.1, p'.1.isLt⟩, p'.2) := h1.symm
        have h2' : (p.1.val, p.2) = (s, q) := h2
        rw [h1'] at h2'
        exact h2'
      rwa [← hEq]
    · intro hp
      exact ⟨(⟨s, s.isLt⟩, q), mem_map.mpr ⟨(s, q), hp, rfl⟩, rfl⟩
  · intro Ψ _
    simp only [LinearMap.smul_apply]
    congr 2
    simp only [faultWeight]
    have h1 : ∏ p ∈ Ψ, C.openProb (p.1.val, p.2) =
        ∏ p ∈ Ψ.map (prefEmb (Q := Q) (T := T) T), C.openProb p := by
      rw [Finset.prod_map]; rfl
    have h2 : ∏ p ∈ Ψᶜ, (1 - C.openProb (p.1.val, p.2)) =
        ∏ p ∈ (Ψ.map (prefEmb (Q := Q) (T := T) T))ᶜ, (1 - C.openProb p) := by
      have hcomp : (Ψ.map (prefEmb (Q := Q) (T := T) T))ᶜ =
          Ψᶜ.map (prefEmb (Q := Q) (T := T) T) := by
        ext ⟨s, q⟩
        simp only [mem_compl, mem_map]
        constructor
        · intro hnot
          refine ⟨(⟨s, s.isLt⟩, q), ?_, rfl⟩
          intro hp
          exact hnot ⟨(⟨s, s.isLt⟩, q), hp, rfl⟩
        · rintro ⟨p, hp, hEq⟩ ⟨p', hp', hEq'⟩
          have : p' = p := (prefEmb (Q := Q) (T := T) T).injective (hEq'.trans hEq.symm)
          exact hp (this ▸ hp')
      rw [hcomp, Finset.prod_map]; rfl
    rw [h1, h2]

/-- **Coin decomposition of measurement outcome probabilities**:
`outcomeProb ρ₀ r = ∑ Φ, faultWeight openProb Φ * outcomeProbGiven Φ ρ₀ r`. -/
theorem outcomeProb_eq_sum_faultWeight (ρ₀ : M2) (r : C.Rec) :
    C.outcomeProb ρ₀ r =
      ∑ Φ : Finset (Fin T × Q), faultWeight C.openProb Φ * C.outcomeProbGiven Φ ρ₀ r := by
  simp only [outcomeProb, outcomeProbGiven, C.stateOfRecord_eq_sum_faultWeight r ρ₀,
    trace_sum, trace_smul, Complex.re_sum]
  refine Finset.sum_congr rfl fun Φ _ => ?_
  change ((faultWeight C.openProb Φ : ℂ) * (C.stateOfRecordGiven Φ r ρ₀).trace).re = _
  rw [Complex.re_ofReal_mul]

/-- Every unnormalized state `stateOfRecordGiven Φ r ρ₀` is positive semidefinite. -/
theorem posSemidef_stateOfRecordGiven (Φ : Finset (Fin T × Q)) (r : C.Rec)
    {ρ₀ : M2} (hρ₀ : IsState ρ₀) : (C.stateOfRecordGiven Φ r ρ₀).PosSemidef := by
  have hinit : (C.initEmbed ρ₀).PosSemidef := by
    let M : Q → M2 := fun q => if q = C.sched.inputQubit then ρ₀ else C.initState q
    have hM : ∀ q, (M q).PosSemidef := fun q => by
      dsimp only [M]
      split_ifs with h
      · exact hρ₀.1
      · exact (C.hinit q h).1
    have hEq : C.initEmbed ρ₀ = Matrix.of fun x y : Q → Fin 2 => ∏ q : Q, M q (x q) (y q) := by
      ext x y
      simp only [initEmbed, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
      rw [← Finset.mul_prod_erase univ (fun q => M q (x q) (y q)) (mem_univ C.sched.inputQubit)]
      simp only [M, ↓reduceIte]
      congr 1
      refine Finset.prod_congr rfl fun q hq => by simp [ne_of_mem_erase hq]
    rw [hEq]
    exact posSemidef_prodQ M hM
  have hgates : ∀ (t : Fin (T + 1)) (hist : List C.Out) (m : ℕ) (hm : m ≤ C.sched.numGates t)
      (y : Fin m → C.Out) {ρ : FinTwoOp Q},
      ρ.PosSemidef → (C.applyGatesPrefix t hist m hm y ρ).PosSemidef := by
    intro t hist m
    induction m with
    | zero => intro _ _ _ hρ; exact hρ
    | succ m ih =>
        intro hm y ρ hρ
        simp only [applyGatesPrefix, LinearMap.comp_apply]
        exact posSemidef_gateMapQ _ _ (ih (Nat.le_of_succ_le hm) (Fin.init y) hρ)
  have hnoise : ∀ (t : Fin T) (l : List Q) {ρ : FinTwoOp Q},
      ρ.PosSemidef → (C.applyWireListGiven Φ t l ρ).PosSemidef := by
    intro t l
    induction l with
    | nil => intro _ hρ; exact hρ
    | cons q qs ih =>
        intro ρ hρ
        simp only [applyWireListGiven, LinearMap.comp_apply, wireMapGiven]
        split_ifs
        · exact posSemidef_kraus1MapQ q _ (ih hρ)
        · rw [eb1MapQ, LinearMap.sum_apply]
          exact Matrix.posSemidef_sum _ fun j _ =>
            posSemidef_mp1MapQ q (C.hebF_psd t q j) (C.hebSigma_state t q j).1 (ih hρ)
  have hpref : ∀ (k : ℕ) (hk : k ≤ T) {ρ : FinTwoOp Q},
      ρ.PosSemidef → (C.statePrefixMapGiven Φ r k hk ρ).PosSemidef := by
    intro k
    induction k with
    | zero => intro _ _ hρ; exact hgates _ _ _ _ _ hρ
    | succ k ih =>
        intro hk ρ hρ
        exact hgates _ _ _ _ _ (hnoise _ _ (ih (by omega) hρ))
  exact hpref T le_rfl hinit

theorem outcomeProbGiven_nonneg (Φ : Finset (Fin T × Q)) {ρ₀ : M2} (hρ₀ : IsState ρ₀)
    (r : C.Rec) : 0 ≤ C.outcomeProbGiven Φ ρ₀ r := by
  have hpsd := C.posSemidef_stateOfRecordGiven Φ r hρ₀
  have htr : (0 : ℂ) ≤ (C.stateOfRecordGiven Φ r ρ₀).trace := hpsd.trace_nonneg
  exact (Complex.le_def.mp htr).1

/-- Prefix measurement record for time steps `0, 1, ..., k`. -/
abbrev PrefRec (k : ℕ) (hk : k ≤ T) :=
  ∀ i : Fin (k + 1), Fin (C.sched.numGates ⟨i.val, by omega⟩) → C.Out

/-- History collected from a prefix record over times `0, ..., k - 1`. -/
private def prefRecHist :
    (k : ℕ) → (hk : k ≤ T) → C.PrefRec k hk → List C.Out
  | 0, _, _ => []
  | k + 1, hk, rp =>
      prefRecHist k (by omega) (fun i => rp i.castSucc) ++ List.ofFn (rp ⟨k, by omega⟩)

private lemma prefRecHist_eq_recHistPrefix (r : C.Rec) :
    ∀ (k : ℕ) (hk : k ≤ T),
      C.prefRecHist k hk (fun i => r ⟨i.val, by omega⟩) = C.recHistPrefix r k (by omega)
  | 0, _ => rfl
  | k + 1, hk => by
      simp only [prefRecHist, recHistPrefix, Fin.val_castSucc]
      rw [prefRecHist_eq_recHistPrefix r k (by omega)]

/-- Fixed-coin evolution through layer `k ≤ T` parameterized directly by a prefix record `rp`. -/
private noncomputable def statePrefixOnlyGiven (Φ : Finset (Fin T × Q)) :
    (k : ℕ) → (hk : k ≤ T) → C.PrefRec k hk → (FinTwoOp Q →ₗ[ℂ] FinTwoOp Q)
  | 0, _, rp => C.gateLayerMap ⟨0, Nat.zero_lt_succ T⟩ [] (rp ⟨0, Nat.zero_lt_succ 0⟩)
  | k + 1, hk, rp =>
      (C.gateLayerMap ⟨k + 1, by omega⟩
        (C.prefRecHist k (by omega) (fun i => rp i.castSucc) ++
          List.ofFn (rp ⟨k, by omega⟩))
        (rp (Fin.last (k + 1)))).comp
        ((C.noiseLayerGiven Φ ⟨k, by omega⟩).comp
          (statePrefixOnlyGiven Φ k (by omega) (fun i => rp i.castSucc)))

private lemma statePrefixOnlyGiven_eq (Φ : Finset (Fin T × Q)) (r : C.Rec) :
    ∀ (k : ℕ) (hk : k ≤ T),
      C.statePrefixOnlyGiven Φ k hk (fun i => r ⟨i.val, by omega⟩) =
        C.statePrefixMapGiven Φ r k hk
  | 0, _ => rfl
  | k + 1, hk => by
      simp only [statePrefixOnlyGiven, statePrefixMapGiven, recHistPrefix, Fin.val_castSucc,
        Fin.val_last]
      rw [C.prefRecHist_eq_recHistPrefix r k (by omega),
        statePrefixOnlyGiven_eq Φ r k (by omega)]

private lemma trace_sum_statePrefixOnlyGiven (Φ : Finset (Fin T × Q)) :
    ∀ (k : ℕ) (hk : k ≤ T) (ρ : FinTwoOp Q),
      (∑ rp : C.PrefRec k hk, C.statePrefixOnlyGiven Φ k hk rp ρ).trace = ρ.trace
  | 0, hk, ρ => by
      let e0 : (Fin (C.sched.numGates ⟨0, Nat.zero_lt_succ T⟩) → C.Out) ≃ C.PrefRec 0 hk :=
        { toFun := fun y i => by
            have hi0 : i.val = 0 := by have := i.isLt; omega
            have hi : (⟨0, Nat.zero_lt_succ T⟩ : Fin (T + 1)) = ⟨i.val, by omega⟩ :=
              Fin.ext hi0.symm
            exact hi ▸ y
          invFun := fun rp => rp ⟨0, Nat.zero_lt_succ 0⟩
          left_inv := fun y => rfl
          right_inv := fun rp => by
            funext ⟨i, hi⟩
            have hi0 : i = 0 := by omega
            subst hi0; rfl }
      rw [← Equiv.sum_comp e0]
      have hterm : ∀ y : Fin (C.sched.numGates ⟨0, Nat.zero_lt_succ T⟩) → C.Out,
          C.statePrefixOnlyGiven Φ 0 hk (e0 y) ρ =
            C.gateLayerMap ⟨0, Nat.zero_lt_succ T⟩ [] y ρ := fun y => rfl
      rw [Finset.sum_congr rfl fun y _ => hterm y]
      exact C.trace_sum_gateLayerMap ⟨0, Nat.zero_lt_succ T⟩ [] ρ
  | k + 1, hk, ρ => by
      let e : C.PrefRec k (by omega) × (Fin (C.sched.numGates ⟨k + 1, by omega⟩) → C.Out) ≃
          C.PrefRec (k + 1) hk :=
        { toFun := fun p i =>
            if h : i.val < k + 1 then p.1 ⟨i.val, h⟩
            else by
              have hik : i.val = k + 1 := by have := i.isLt; omega
              have hi : (⟨k + 1, by omega⟩ : Fin (T + 1)) = ⟨i.val, by omega⟩ :=
                Fin.ext hik.symm
              exact hi ▸ p.2
          invFun := fun rp => (fun i => rp i.castSucc, rp (Fin.last (k + 1)))
          left_inv := fun ⟨rp, y⟩ => Prod.ext
            (by funext ⟨i, hi⟩; simp [hi])
            (by simp [Fin.last])
          right_inv := fun rp => by
            funext ⟨i, hi⟩
            by_cases h : i < k + 1
            · simp [h]
            · have hiEq : i = k + 1 := by omega
              subst hiEq; simp [Fin.last] }
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type, trace_sum]
      have hinner : ∀ rp : C.PrefRec k (by omega),
          (∑ y : Fin (C.sched.numGates ⟨k + 1, by omega⟩) → C.Out,
            C.statePrefixOnlyGiven Φ (k + 1) hk (e (rp, y)) ρ).trace =
          (C.statePrefixOnlyGiven Φ k (by omega) rp ρ).trace := fun rp => by
        have hstep : ∀ y : Fin (C.sched.numGates ⟨k + 1, by omega⟩) → C.Out,
            C.statePrefixOnlyGiven Φ (k + 1) hk (e (rp, y)) ρ =
              C.gateLayerMap ⟨k + 1, by omega⟩
                (C.prefRecHist k (by omega) rp ++ List.ofFn (rp ⟨k, by omega⟩)) y
                (C.noiseLayerGiven Φ ⟨k, by omega⟩
                  (C.statePrefixOnlyGiven Φ k (by omega) rp ρ)) := fun y => by
          have hinit : (fun i : Fin (k + 1) => e (rp, y) i.castSucc) = rp := by
            funext ⟨i, hi⟩
            simp only [e, Equiv.coe_fn_mk, Fin.val_castSucc, hi, ↓reduceDIte]
          have hlast : e (rp, y) (Fin.last (k + 1)) = y := by simp [e, Fin.last]
          have hk' : e (rp, y) ⟨k, by omega⟩ = rp ⟨k, by omega⟩ := by simp [e]
          simp only [statePrefixOnlyGiven, LinearMap.comp_apply, hinit, hlast, hk']
        simp_rw [hstep]
        rw [C.trace_sum_gateLayerMap, C.trace_noiseLayerGiven]
      rw [Finset.sum_congr rfl fun rp _ => hinner rp, ← trace_sum]
      exact trace_sum_statePrefixOnlyGiven Φ k (by omega) ρ

/-- For every fixed open edge set `Φ`, `outcomeProbGiven Φ ρ₀` sums to `1` over all records `r`. -/
theorem sum_outcomeProbGiven_eq_one (Φ : Finset (Fin T × Q)) {ρ₀ : M2} (hρ₀ : IsState ρ₀) :
    ∑ r : C.Rec, C.outcomeProbGiven Φ ρ₀ r = 1 := by
  have htr : (∑ r : C.Rec, C.stateOfRecordGiven Φ r ρ₀).trace = 1 := by
    have hEq : (∑ r : C.Rec, C.stateOfRecordGiven Φ r ρ₀) =
        ∑ rp : C.PrefRec T le_rfl, C.statePrefixOnlyGiven Φ T le_rfl rp (C.initEmbed ρ₀) := by
      let eT : C.Rec ≃ C.PrefRec T le_rfl :=
        { toFun := fun r i => r ⟨i.val, i.isLt⟩
          invFun := fun rp i => rp ⟨i.val, i.isLt⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [← Equiv.sum_comp eT]
      refine Finset.sum_congr rfl fun r _ => ?_
      exact (congrArg (fun f => f (C.initEmbed ρ₀)) (C.statePrefixOnlyGiven_eq Φ r T le_rfl)).symm
    rw [hEq, C.trace_sum_statePrefixOnlyGiven Φ T le_rfl, C.trace_initEmbed, hρ₀.2]
  have hre := congrArg Complex.re htr
  simp only [trace_sum, Complex.re_sum, Complex.one_re] at hre
  exact hre

theorem isProbDist_outcomeProbGiven (Φ : Finset (Fin T × Q)) {ρ₀ : M2} (hρ₀ : IsState ρ₀) :
    IsProbDist (C.outcomeProbGiven Φ ρ₀) :=
  ⟨C.outcomeProbGiven_nonneg Φ hρ₀, C.sum_outcomeProbGiven_eq_one Φ hρ₀⟩

theorem isProbDist_outcomeProb {ρ₀ : M2} (hρ₀ : IsState ρ₀) :
    IsProbDist (C.outcomeProb ρ₀) := by
  refine ⟨fun r => ?_, ?_⟩
  · rw [C.outcomeProb_eq_sum_faultWeight]
    exact Finset.sum_nonneg fun Φ _ =>
      mul_nonneg (faultWeight_nonneg C.hopen0 C.hopen1 Φ) (C.outcomeProbGiven_nonneg Φ hρ₀ r)
  · simp_rw [C.outcomeProb_eq_sum_faultWeight]
    rw [Finset.sum_comm]
    have h1 : ∀ Φ : Finset (Fin T × Q),
        ∑ r : C.Rec, faultWeight C.openProb Φ * C.outcomeProbGiven Φ ρ₀ r =
          faultWeight C.openProb Φ := fun Φ => by
      rw [← Finset.mul_sum, C.sum_outcomeProbGiven_eq_one Φ hρ₀, mul_one]
    rw [Finset.sum_congr rfl fun Φ _ => h1 Φ, sum_faultWeight]

/-! ### Part 4: Truncated simulator distribution and exact total variation distance -/

/-- Event that every open cluster of `C.sched.gateGraph` under `Φ` has at most `s` vertices. -/
def GoodCoins (s : ℕ) (Φ : Finset (Fin T × Q)) : Prop :=
  ∀ v : C.sched.Vert, (C.sched.gateGraph.openCluster v Φ).card ≤ s

/-- Abort probability of the size-`s` truncated simulator: `Pr[∃ v, s < |C_Φ(v)|]`. -/
noncomputable def abortProb (s : ℕ) : ℝ := by
  classical
  exact ∑ Φ : Finset (Fin T × Q) with ∃ v : C.sched.Vert,
    s < (C.sched.gateGraph.openCluster v Φ).card, faultWeight C.openProb Φ

/-- Output distribution on `Option C.Rec` of the size-`s` truncated simulator: outputs `none`
(abort) whenever some open cluster exceeds `s` vertices, and otherwise outputs `some r` drawn
from the exact conditional measurement-outcome law `outcomeProbGiven Φ ρ₀`. -/
noncomputable def truncOutcomeDist (s : ℕ) (ρ₀ : M2) : Option C.Rec → ℝ
  | none => C.abortProb s
  | some r => by
      classical
      exact ∑ Φ : Finset (Fin T × Q) with C.GoodCoins s Φ,
        faultWeight C.openProb Φ * C.outcomeProbGiven Φ ρ₀ r

/-- Lift a distribution on `C.Rec` to `Option C.Rec` with zero abort mass. -/
def liftSome {α : Type*} (d : α → ℝ) : Option α → ℝ
  | none => 0
  | some x => d x

/-- Probability that all open clusters have at most `s` vertices: `Pr[GoodCoins s]`. -/
noncomputable def goodProb (s : ℕ) : ℝ := by
  classical
  exact ∑ Φ : Finset (Fin T × Q) with C.GoodCoins s Φ, faultWeight C.openProb Φ

private lemma sum_goodCoins_add_abortProb (s : ℕ) :
    C.goodProb s + C.abortProb s = 1 := by
  classical
  have hcompl : (univ.filter fun Φ : Finset (Fin T × Q) =>
      ∃ v : C.sched.Vert, s < (C.sched.gateGraph.openCluster v Φ).card) =
      (univ.filter fun Φ : Finset (Fin T × Q) => C.GoodCoins s Φ)ᶜ := by
    ext Φ
    rw [mem_filter, mem_compl, mem_filter]
    simp only [mem_univ, true_and, GoodCoins, not_forall, not_le]
  unfold goodProb abortProb
  rw [hcompl, Finset.sum_add_sum_compl, sum_faultWeight]

theorem abortProb_nonneg (s : ℕ) : 0 ≤ C.abortProb s := by
  classical
  exact Finset.sum_nonneg fun Φ _ => faultWeight_nonneg C.hopen0 C.hopen1 Φ

theorem isProbDist_truncOutcomeDist (s : ℕ) {ρ₀ : M2} (hρ₀ : IsState ρ₀) :
    IsProbDist (C.truncOutcomeDist s ρ₀) := by
  classical
  refine ⟨fun o => ?_, ?_⟩
  · cases o with
    | none => exact C.abortProb_nonneg s
    | some r =>
        exact Finset.sum_nonneg fun Φ _ =>
          mul_nonneg (faultWeight_nonneg C.hopen0 C.hopen1 Φ) (C.outcomeProbGiven_nonneg Φ hρ₀ r)
  · rw [Fintype.sum_option]
    change C.abortProb s +
        ∑ r : C.Rec, ∑ Φ : Finset (Fin T × Q) with C.GoodCoins s Φ,
          faultWeight C.openProb Φ * C.outcomeProbGiven Φ ρ₀ r = 1
    rw [Finset.sum_comm]
    have h1 : ∀ Φ : Finset (Fin T × Q),
        ∑ r : C.Rec, faultWeight C.openProb Φ * C.outcomeProbGiven Φ ρ₀ r =
          faultWeight C.openProb Φ := fun Φ => by
      rw [← Finset.mul_sum, C.sum_outcomeProbGiven_eq_one Φ hρ₀, mul_one]
    rw [Finset.sum_congr rfl fun Φ _ => h1 Φ, add_comm]
    exact C.sum_goodCoins_add_abortProb s

/-- **Exact total variation distance of the truncated simulator**: the statistical distance
between `truncOutcomeDist s ρ₀` and the exact circuit measurement-outcome law
`liftSome (outcomeProb ρ₀)` equals the abort probability `abortProb s` identically. -/
theorem statDist_truncOutcomeDist_eq_abortProb (s : ℕ) {ρ₀ : M2} (hρ₀ : IsState ρ₀) :
    statDist (C.truncOutcomeDist s ρ₀) (liftSome (C.outcomeProb ρ₀)) = C.abortProb s := by
  classical
  let Gf : Finset (Finset (Fin T × Q)) := univ.filter fun Φ => C.GoodCoins s Φ
  let Bf : Finset (Finset (Fin T × Q)) :=
    univ.filter fun Φ => ∃ v : C.sched.Vert, s < (C.sched.gateGraph.openCluster v Φ).card
  have hcompl : Bf = Gfᶜ := by
    ext Φ
    simp only [Bf, Gf]
    rw [mem_filter, mem_compl, mem_filter]
    simp only [mem_univ, true_and, GoodCoins, not_forall, not_le]
  have hnone :
      |C.truncOutcomeDist s ρ₀ none - liftSome (C.outcomeProb ρ₀) none| = C.abortProb s := by
    simp only [truncOutcomeDist, liftSome, sub_zero]
    exact abs_of_nonneg (C.abortProb_nonneg s)
  have hsome : ∀ r : C.Rec,
      |C.truncOutcomeDist s ρ₀ (some r) - liftSome (C.outcomeProb ρ₀) (some r)| =
        ∑ Φ ∈ Bf, faultWeight C.openProb Φ * C.outcomeProbGiven Φ ρ₀ r := fun r => by
    have hdiff : liftSome (C.outcomeProb ρ₀) (some r) - C.truncOutcomeDist s ρ₀ (some r) =
        ∑ Φ ∈ Bf, faultWeight C.openProb Φ * C.outcomeProbGiven Φ ρ₀ r := by
      simp only [liftSome, truncOutcomeDist, C.outcomeProb_eq_sum_faultWeight]
      change (∑ Φ : Finset (Fin T × Q),
          faultWeight C.openProb Φ * C.outcomeProbGiven Φ ρ₀ r) -
        (∑ Φ ∈ Gf, faultWeight C.openProb Φ * C.outcomeProbGiven Φ ρ₀ r) = _
      have htot := Finset.sum_add_sum_compl Gf
        (fun Φ => faultWeight C.openProb Φ * C.outcomeProbGiven Φ ρ₀ r)
      rw [← hcompl] at htot
      linarith
    have hnn : 0 ≤ ∑ Φ ∈ Bf, faultWeight C.openProb Φ * C.outcomeProbGiven Φ ρ₀ r :=
      Finset.sum_nonneg fun Φ _ =>
        mul_nonneg (faultWeight_nonneg C.hopen0 C.hopen1 Φ) (C.outcomeProbGiven_nonneg Φ hρ₀ r)
    rw [abs_sub_comm, hdiff, abs_of_nonneg hnn]
  have hsum_some :
      (∑ r : C.Rec, |C.truncOutcomeDist s ρ₀ (some r) - liftSome (C.outcomeProb ρ₀) (some r)|) =
        C.abortProb s := by
    rw [Finset.sum_congr rfl fun r _ => hsome r, Finset.sum_comm]
    have h1 : ∀ Φ ∈ Bf, ∑ r : C.Rec, faultWeight C.openProb Φ * C.outcomeProbGiven Φ ρ₀ r =
        faultWeight C.openProb Φ := fun Φ _ => by
      rw [← Finset.mul_sum, C.sum_outcomeProbGiven_eq_one Φ hρ₀, mul_one]
    rw [Finset.sum_congr rfl h1]
    rfl
  unfold statDist
  rw [Fintype.sum_option, hnone, hsum_some]
  ring

/-- **Exact conditional agreement**: conditioned on not aborting, the truncated simulator's output
distribution equals the exact circuit distribution conditioned on `GoodCoins s`. -/
theorem truncOutcomeDist_cond_eq (s : ℕ) (ρ₀ : M2) (r : C.Rec) :
    C.truncOutcomeDist s ρ₀ (some r) / (1 - C.abortProb s) =
      C.truncOutcomeDist s ρ₀ (some r) / C.goodProb s := by
  have hden : C.goodProb s = 1 - C.abortProb s := by
    linarith [C.sum_goodCoins_add_abortProb s]
  rw [hden]

/-! ### Part 5: Exact cluster-block tensor-product invariant and `≤ k * s` block-size bound -/

/-- Cut-wire measure-and-prepare branch choices at time `t` on the cut wires `(t, q) ∉ Φ`. -/
abbrev CutStep (Φ : Finset (Fin T × Q)) (t : Fin T) := {q : Q // (t, q) ∉ Φ} → C.EBIdx

/-- Cut-wire measure-and-prepare branch choices across all cut wires `(t, q) ∉ Φ`. -/
abbrev CutBranch (Φ : Finset (Fin T × Q)) := ∀ t : Fin T, C.CutStep Φ t

/-- Qubits residing in open cluster `K` at time step `t`. -/
def blockQubits (t : Fin (T + 1)) (K : Finset C.sched.Vert) : Finset Q :=
  univ.filter fun q : Q => ⟨t, C.sched.gate t q⟩ ∈ K

/-- **Block-size bound (`≤ k * s` qubits per block)**
(`docs/new-results/percolation-upper-bounds.tex`, proof of Theorem `thm:sim`): if every gate
touches at most `k` qubits, then at every time step `t`, the qubit block `blockQubits t K` of
any cluster `K` has size at most `k * K.card`. In particular, whenever `GoodCoins s Φ` holds,
every cluster block has at most `k * s` qubits. -/
theorem card_blockQubits_le {k : ℕ}
    (hk : ∀ t g, (C.gateSupport t g).card ≤ k)
    (t : Fin (T + 1)) (K : Finset C.sched.Vert) :
    (C.blockQubits t K).card ≤ k * K.card := by
  have hsub : C.blockQubits t K ⊆
      K.biUnion fun v => if h : v.1 = t then C.gateSupport t (h ▸ v.2) else ∅ := by
    intro q hq
    have hmem : (⟨t, C.sched.gate t q⟩ : C.sched.Vert) ∈ K := (mem_filter.mp hq).2
    refine mem_biUnion.mpr ⟨⟨t, C.sched.gate t q⟩, hmem, ?_⟩
    simp [gateSupport]
  calc (C.blockQubits t K).card
      ≤ (K.biUnion fun v => if h : v.1 = t then C.gateSupport t (h ▸ v.2) else ∅).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ v ∈ K, (if h : v.1 = t then C.gateSupport t (h ▸ v.2) else ∅).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _v ∈ K, k := by
        refine Finset.sum_le_sum fun v _ => ?_
        split_ifs with h
        · exact hk t _
        · simp
    _ = K.card * k := by simp [Finset.sum_const]
    _ = k * K.card := Nat.mul_comm _ _

theorem card_blockQubits_le_mul_of_goodCoins {k s : ℕ}
    (hk : ∀ t g, (C.gateSupport t g).card ≤ k)
    {Φ : Finset (Fin T × Q)} (hgood : C.GoodCoins s Φ)
    (t : Fin (T + 1)) {K : Finset C.sched.Vert}
    (hK : K ∈ C.sched.gateGraph.clusters Φ) :
    (C.blockQubits t K).card ≤ k * s := by
  obtain ⟨v, _, rfl⟩ := mem_image.mp hK
  exact (C.card_blockQubits_le hk t _).trans (Nat.mul_le_mul_left k (hgood v))

/-- Open wires stay inside the same cluster block between time `t` and time `t + 1`. -/
theorem mem_blockQubits_iff_of_open {Φ : Finset (Fin T × Q)} {t : Fin T} {q : Q}
    (hopen : (t, q) ∈ Φ) {K : Finset C.sched.Vert}
    (hK : K ∈ C.sched.gateGraph.clusters Φ) :
    q ∈ C.blockQubits t.castSucc K ↔ q ∈ C.blockQubits t.succ K := by
  simp only [blockQubits, mem_filter, mem_univ, true_and]
  rw [C.sched.gateGraph.mem_cluster_iff_eq hK, C.sched.gateGraph.mem_cluster_iff_eq hK]
  have hreach : C.sched.gateGraph.OpenReachable Φ
      ⟨t.castSucc, C.sched.gate t.castSucc q⟩ ⟨t.succ, C.sched.gate t.succ q⟩ := by
    refine ⟨[(t, q)], ⟨Or.inl rfl, trivial⟩, by simp [hopen], ?_⟩
    simp [FixedSchedule.gateGraph, MultiGraph.endpoint, MultiGraph.other]
  have hcl : C.sched.gateGraph.openCluster ⟨t.succ, C.sched.gate t.succ q⟩ Φ =
      C.sched.gateGraph.openCluster ⟨t.castSucc, C.sched.gate t.castSucc q⟩ Φ :=
    C.sched.gateGraph.openCluster_eq_of_mem (C.sched.gateGraph.mem_openCluster.mpr hreach)
  rw [hcl]

/-- Fixed-coin, fixed-branch single-wire map at `(t, q)`. -/
noncomputable def wireMapBranch (Φ : Finset (Fin T × Q)) (t : Fin T)
    (j : C.CutStep Φ t) (q : Q) : FinTwoOp Q →ₗ[ℂ] FinTwoOp Q :=
  if h : (t, q) ∈ Φ then kraus1MapQ q (C.remNoise t q)
  else mp1MapQ q (C.ebF t q (j ⟨q, h⟩)) (C.ebSigma t q (j ⟨q, h⟩))

/-- Compose `wireMapBranch Φ t j q` over a list of qubits. -/
noncomputable def applyWireListBranch (Φ : Finset (Fin T × Q)) (t : Fin T)
    (j : C.CutStep Φ t) : List Q → (FinTwoOp Q →ₗ[ℂ] FinTwoOp Q)
  | [] => LinearMap.id
  | q :: qs => (C.wireMapBranch Φ t j q).comp (applyWireListBranch Φ t j qs)

/-- Fixed-coin, fixed-branch noise layer at time `t`. -/
noncomputable def noiseLayerBranch (Φ : Finset (Fin T × Q)) (t : Fin T)
    (j : C.CutStep Φ t) : FinTwoOp Q →ₗ[ℂ] FinTwoOp Q :=
  C.applyWireListBranch Φ t j (Fintype.univList Q)

/-- Fixed-coin, fixed-branch evolution through gate layer `k ≤ T`. -/
noncomputable def statePrefixBranchMap (Φ : Finset (Fin T × Q)) (r : C.Rec)
    (j : C.CutBranch Φ) : (k : ℕ) → k ≤ T → (FinTwoOp Q →ₗ[ℂ] FinTwoOp Q)
  | 0, _ => C.gateLayerMap ⟨0, Nat.zero_lt_succ T⟩ [] (r ⟨0, Nat.zero_lt_succ T⟩)
  | k + 1, hk =>
      (C.gateLayerMap ⟨k + 1, by omega⟩ (C.recHistPrefix r (k + 1) (by omega))
        (r ⟨k + 1, by omega⟩)).comp
        ((C.noiseLayerBranch Φ ⟨k, by omega⟩ (j ⟨k, by omega⟩)).comp
          (statePrefixBranchMap Φ r j k (by omega)))

/-- Unnormalized state after layer `k ≤ T` for fixed `(Φ, r, j)`. -/
noncomputable def statePrefixBranchGiven (Φ : Finset (Fin T × Q)) (r : C.Rec)
    (j : C.CutBranch Φ) (k : ℕ) (hk : k ≤ T) (ρ₀ : M2) : FinTwoOp Q :=
  C.statePrefixBranchMap Φ r j k hk (C.initEmbed ρ₀)

/-- Final unnormalized state for fixed `(Φ, r, j)`. -/
noncomputable def stateOfBranchGiven (Φ : Finset (Fin T × Q)) (r : C.Rec)
    (j : C.CutBranch Φ) (ρ₀ : M2) : FinTwoOp Q :=
  C.statePrefixBranchGiven Φ r j T le_rfl ρ₀

private noncomputable def applyWireListBranchSub (Φ : Finset (Fin T × Q)) (t : Fin T) :
    (l : List Q) → ({q : Q // q ∈ l.toFinset ∧ (t, q) ∉ Φ} → C.EBIdx)
      → (FinTwoOp Q →ₗ[ℂ] FinTwoOp Q)
  | [], _ => LinearMap.id
  | q :: qs, j =>
      let headMap : FinTwoOp Q →ₗ[ℂ] FinTwoOp Q :=
        if h : (t, q) ∈ Φ then kraus1MapQ q (C.remNoise t q)
        else mp1MapQ q (C.ebF t q (j ⟨q, List.mem_toFinset.mpr List.mem_cons_self, h⟩))
          (C.ebSigma t q (j ⟨q, List.mem_toFinset.mpr List.mem_cons_self, h⟩))
      headMap.comp (applyWireListBranchSub Φ t qs fun x =>
        j ⟨x.val, List.mem_toFinset.mpr
          (List.mem_cons_of_mem q (List.mem_toFinset.mp x.property.1)), x.property.2⟩)

private lemma applyWireListGiven_eq_sum_branchSub (Φ : Finset (Fin T × Q)) (t : Fin T) :
    ∀ (l : List Q), l.Nodup →
      C.applyWireListGiven Φ t l =
        ∑ j : {q : Q // q ∈ l.toFinset ∧ (t, q) ∉ Φ} → C.EBIdx,
          C.applyWireListBranchSub Φ t l j
  | [], _ => by
      have huniv :
          (univ : Finset ({q : Q // q ∈ ([] : List Q).toFinset ∧ (t, q) ∉ Φ} → C.EBIdx)) =
          {fun x => absurd x.property.1 (by simp)} := by
        ext f; simp only [mem_univ, mem_singleton, true_iff]
        funext x; exact absurd x.property.1 (by simp)
      rw [huniv, Finset.sum_singleton]
      rfl
  | q :: qs, hnd => by
      obtain ⟨hq_not, hnd'⟩ := List.nodup_cons.mp hnd
      have hq_not_fs : q ∉ qs.toFinset := by simpa using hq_not
      rw [applyWireListGiven, applyWireListGiven_eq_sum_branchSub Φ t qs hnd']
      by_cases hopen : (t, q) ∈ Φ
      · let e : ({i : Q // i ∈ qs.toFinset ∧ (t, i) ∉ Φ} → C.EBIdx) ≃
            ({i : Q // i ∈ (q :: qs).toFinset ∧ (t, i) ∉ Φ} → C.EBIdx) :=
          { toFun := fun f x =>
              f ⟨x.val, by
                have hmem := List.mem_toFinset.mp x.property.1
                rcases List.mem_cons.mp hmem with hEq | hrest
                · exact absurd (by rw [hEq]; exact hopen) x.property.2
                · exact ⟨List.mem_toFinset.mpr hrest, x.property.2⟩⟩
            invFun := fun g x =>
              g ⟨x.val, List.mem_toFinset.mpr
                (List.mem_cons_of_mem q (List.mem_toFinset.mp x.property.1)), x.property.2⟩
            left_inv := fun _ => rfl
            right_inv := fun g => by funext ⟨x, hx⟩; rfl }
        rw [← Equiv.sum_comp e]
        refine LinearMap.ext fun ρ => ?_
        simp only [LinearMap.comp_apply, LinearMap.sum_apply, map_sum, wireMapGiven, hopen,
          ↓reduceIte, applyWireListBranchSub, ↓reduceDIte]
        rfl
      · let e : C.EBIdx × ({i : Q // i ∈ qs.toFinset ∧ (t, i) ∉ Φ} → C.EBIdx) ≃
            ({i : Q // i ∈ (q :: qs).toFinset ∧ (t, i) ∉ Φ} → C.EBIdx) :=
          { toFun := fun p x =>
              if h : x.val = q then p.1
              else p.2 ⟨x.val, by
                have hmem := List.mem_toFinset.mp x.property.1
                rcases List.mem_cons.mp hmem with hEq | hrest
                · exact absurd hEq h
                · exact ⟨List.mem_toFinset.mpr hrest, x.property.2⟩⟩
            invFun := fun g =>
              (g ⟨q, List.mem_toFinset.mpr List.mem_cons_self, hopen⟩,
               fun x => g ⟨x.val, List.mem_toFinset.mpr
                 (List.mem_cons_of_mem q (List.mem_toFinset.mp x.property.1)), x.property.2⟩)
            left_inv := fun ⟨b, f⟩ => Prod.ext (by simp) (by
              funext ⟨x, hx⟩
              have hne : x ≠ q := fun hEq => hq_not_fs (hEq ▸ hx.1)
              simp [hne])
            right_inv := fun g => by
              funext ⟨x, hx⟩
              by_cases h : x = q
              · subst h; simp
              · simp [h] }
        rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
        refine LinearMap.ext fun ρ => ?_
        simp only [LinearMap.comp_apply, LinearMap.sum_apply, wireMapGiven, hopen, ↓reduceIte,
          eb1MapQ, map_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun f _ => ?_
        have htail :
            (fun x : {i : Q // i ∈ qs.toFinset ∧ (t, i) ∉ Φ} =>
              e (b, f) ⟨x.val, List.mem_toFinset.mpr
                (List.mem_cons_of_mem q (List.mem_toFinset.mp x.property.1)),
                x.property.2⟩) = f := by
          funext ⟨x, hx⟩
          have hne : x ≠ q := fun hEq => hq_not_fs (hEq ▸ hx.1)
          simp [e, hne]
        simp only [applyWireListBranchSub, hopen, ↓reduceDIte, LinearMap.comp_apply, htail]
        have hhead : e (b, f) ⟨q, List.mem_toFinset.mpr List.mem_cons_self, hopen⟩ = b := by
          simp [e]
        rw [hhead]

private lemma applyWireListBranchSub_eq (Φ : Finset (Fin T × Q)) (t : Fin T)
    (j : C.CutStep Φ t) :
    ∀ (l : List Q),
      C.applyWireListBranchSub Φ t l (fun x => j ⟨x.val, x.property.2⟩) =
        C.applyWireListBranch Φ t j l
  | [] => rfl
  | q :: qs => by
      simp only [applyWireListBranchSub, applyWireListBranch, wireMapBranch]
      rw [applyWireListBranchSub_eq Φ t j qs]

theorem noiseLayerGiven_eq_sum_branch (Φ : Finset (Fin T × Q)) (t : Fin T) :
    C.noiseLayerGiven Φ t = ∑ j : C.CutStep Φ t, C.noiseLayerBranch Φ t j := by
  let e : C.CutStep Φ t ≃ ({q : Q // q ∈ (Fintype.univList Q).toFinset ∧ (t, q) ∉ Φ} → C.EBIdx) :=
    { toFun := fun j x => j ⟨x.val, x.property.2⟩
      invFun := fun g x => g ⟨x.val, by simp [Fintype.univList], x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  unfold noiseLayerGiven noiseLayerBranch
  rw [C.applyWireListGiven_eq_sum_branchSub Φ t (Fintype.univList Q) (Finset.nodup_toList _),
    ← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact C.applyWireListBranchSub_eq Φ t j (Fintype.univList Q)

/-- Prefix cut-wire branch assignments for times `0, 1, ..., k - 1`. -/
private abbrev PrefCutBranch (Φ : Finset (Fin T × Q)) (k : ℕ) :=
  ∀ s : {s : Fin T // s.val < k}, C.CutStep Φ s.val

private noncomputable def statePrefixBranchOnly (Φ : Finset (Fin T × Q)) (r : C.Rec) :
    (k : ℕ) → k ≤ T → C.PrefCutBranch Φ k → (FinTwoOp Q →ₗ[ℂ] FinTwoOp Q)
  | 0, _, _ => C.gateLayerMap ⟨0, Nat.zero_lt_succ T⟩ [] (r ⟨0, Nat.zero_lt_succ T⟩)
  | k + 1, hk, jp =>
      (C.gateLayerMap ⟨k + 1, by omega⟩ (C.recHistPrefix r (k + 1) (by omega))
        (r ⟨k + 1, by omega⟩)).comp
        ((C.noiseLayerBranch Φ ⟨k, by omega⟩ (jp ⟨⟨k, by omega⟩, Nat.lt_succ_self k⟩)).comp
          (statePrefixBranchOnly Φ r k (by omega)
            (fun s => jp ⟨s.val, by have := s.property; omega⟩)))

private lemma statePrefixBranchOnly_eq (Φ : Finset (Fin T × Q)) (r : C.Rec)
    (j : C.CutBranch Φ) :
    ∀ (k : ℕ) (hk : k ≤ T),
      C.statePrefixBranchOnly Φ r k hk (fun s => j s.val) = C.statePrefixBranchMap Φ r j k hk
  | 0, _ => rfl
  | k + 1, hk => by
      simp only [statePrefixBranchOnly, statePrefixBranchMap]
      rw [statePrefixBranchOnly_eq Φ r j k (by omega)]

private lemma statePrefixMapGiven_eq_sum_branchOnly (Φ : Finset (Fin T × Q)) (r : C.Rec) :
    ∀ (k : ℕ) (hk : k ≤ T),
      C.statePrefixMapGiven Φ r k hk =
        ∑ jp : C.PrefCutBranch Φ k, C.statePrefixBranchOnly Φ r k hk jp
  | 0, _ => by
      have huniv : (univ : Finset (C.PrefCutBranch Φ 0)) =
          {fun s => absurd s.property (by omega)} := by
        ext f; simp only [mem_univ, mem_singleton, true_iff]
        funext s; exact absurd s.property (by omega)
      rw [huniv, Finset.sum_singleton]
      rfl
  | k + 1, hk => by
      let e : C.PrefCutBranch Φ k × C.CutStep Φ ⟨k, by omega⟩ ≃ C.PrefCutBranch Φ (k + 1) :=
        { toFun := fun p s =>
            if h : s.val.val < k then p.1 ⟨s.val, h⟩
            else by
              have hs1 : s.val.val < k + 1 := s.property
              have hsk : (⟨k, by omega⟩ : Fin T) = s.val := Fin.ext (show k = s.val.val by omega)
              exact hsk ▸ p.2
          invFun := fun jp =>
            (fun s => jp ⟨s.val, by have := s.property; omega⟩,
             jp ⟨⟨k, by omega⟩, Nat.lt_succ_self k⟩)
          left_inv := fun ⟨jp', jk⟩ => Prod.ext
            (by funext ⟨s, hs⟩; simp [hs])
            (by simp)
          right_inv := fun jp => by
            funext ⟨s, hs⟩
            by_cases h : s.val < k
            · simp [h]
            · have hs1 : s.val < k + 1 := hs
              have hEq : s = ⟨k, by omega⟩ := Fin.ext (show s.val = k by omega)
              have hsub : (⟨s, hs⟩ : {s : Fin T // s.val < k + 1}) =
                  ⟨⟨k, by omega⟩, Nat.lt_succ_self k⟩ := Subtype.ext hEq
              rw [hsub]
              simp }
      rw [statePrefixMapGiven, statePrefixMapGiven_eq_sum_branchOnly Φ r k (by omega),
        C.noiseLayerGiven_eq_sum_branch Φ ⟨k, by omega⟩, ← Equiv.sum_comp e, Fintype.sum_prod_type]
      refine LinearMap.ext fun ρ => ?_
      simp only [LinearMap.comp_apply, LinearMap.sum_apply, map_sum]
      refine Finset.sum_congr rfl fun jp' _ => Finset.sum_congr rfl fun jk _ => ?_
      have hprev : (fun s : {s : Fin T // s.val < k} =>
          e (jp', jk) ⟨s.val, by have := s.property; omega⟩) = jp' := by
        funext ⟨s, hs⟩; simp [e, hs]
      have hlast : e (jp', jk) ⟨⟨k, by omega⟩, Nat.lt_succ_self k⟩ = jk := by simp [e]
      simp only [statePrefixBranchOnly, LinearMap.comp_apply, hprev, hlast]

/-- **Cut-wire branch decomposition of fixed-coin states**: summing `stateOfBranchGiven Φ r j ρ₀`
over all cut-wire branches `j : C.CutBranch Φ` recovers `stateOfRecordGiven Φ r ρ₀`. -/
theorem sum_stateOfBranchGiven_eq (Φ : Finset (Fin T × Q)) (r : C.Rec) (ρ₀ : M2) :
    ∑ j : C.CutBranch Φ, C.stateOfBranchGiven Φ r j ρ₀ = C.stateOfRecordGiven Φ r ρ₀ := by
  let eT : C.CutBranch Φ ≃ C.PrefCutBranch Φ T :=
    { toFun := fun j s => j s.val
      invFun := fun jp t => jp ⟨t, t.isLt⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  unfold stateOfBranchGiven statePrefixBranchGiven stateOfRecordGiven
  rw [C.statePrefixMapGiven_eq_sum_branchOnly Φ r T le_rfl, LinearMap.sum_apply,
    ← Equiv.sum_comp eT]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact (congrArg (fun f => f (C.initEmbed ρ₀)) (C.statePrefixBranchOnly_eq Φ r j T le_rfl)).symm

/-! #### Local cluster-block operations (`QMatSub (C.blockQubits t K)`) -/

/-- Local initial product state on qubit block `B ⊆ Q`. -/
def localInit (B : Finset Q) (ρ₀ : M2) : QMatSub B :=
  Matrix.of fun x y =>
    ∏ q : {q // q ∈ B}, (if q.val = C.sched.inputQubit then ρ₀ else C.initState q.val) (x q) (y q)

/-- Local gate map acting on qubit subset `S ⊆ B` inside block `B`. -/
noncomputable def localGateMap (B S : Finset Q) (hSB : S ⊆ B)
    (K : KrausFamily ({q // q ∈ S} → Fin 2) ({q // q ∈ S} → Fin 2))
    (ρ : QMatSub B) : QMatSub B :=
  Matrix.of fun x y =>
    ∑ idx : K.Index, ∑ u : {q // q ∈ S} → Fin 2, ∑ v : {q // q ∈ S} → Fin 2,
      K.op idx (fun i => x ⟨i.val, hSB i.property⟩) u *
        ρ (fun q => if h : q.val ∈ S then u ⟨q.val, h⟩ else x q)
          (fun q => if h : q.val ∈ S then v ⟨q.val, h⟩ else y q) *
        star (K.op idx (fun i => y ⟨i.val, hSB i.property⟩) v)

/-- Local prefix of gate layer `t` restricted to cluster `K`. -/
noncomputable def localApplyGatesPrefix (t : Fin (T + 1)) (hist : List C.Out)
    (K : Finset C.sched.Vert) :
    (m : ℕ) → m ≤ C.sched.numGates t → (Fin m → C.Out) →
    QMatSub (C.blockQubits t K) → QMatSub (C.blockQubits t K)
  | 0, _, _, ρ => ρ
  | m + 1, hm, y, ρ =>
      let ρ' := localApplyGatesPrefix t hist K m (Nat.le_of_succ_le hm) (Fin.init y) ρ
      if hmem : (⟨t, ⟨m, hm⟩⟩ : C.sched.Vert) ∈ K then
        localGateMap (C.blockQubits t K) (C.gateSupport t ⟨m, hm⟩)
          (fun q hq => mem_filter.mpr ⟨mem_univ q, by
            have hg : C.sched.gate t q = ⟨m, hm⟩ := (mem_filter.mp hq).2
            rwa [hg]⟩)
          (C.gateInst t hist ⟨m, hm⟩ (y (Fin.last m))) ρ'
      else
        ρ'

/-- Local full gate layer at time `t` restricted to cluster `K`. -/
noncomputable def localGateLayer (t : Fin (T + 1)) (hist : List C.Out)
    (K : Finset C.sched.Vert) (y : Fin (C.sched.numGates t) → C.Out)
    (ρ : QMatSub (C.blockQubits t K)) : QMatSub (C.blockQubits t K) :=
  C.localApplyGatesPrefix t hist K (C.sched.numGates t) le_rfl y ρ

/-- Single-qubit Kraus superoperator kernel of `remNoise t q`. -/
def remNoiseKernel (t : Fin T) (q : Q) (i i' a b : Fin 2) : ℂ :=
  ∑ idx : (C.remNoise t q).Index,
    (C.remNoise t q).op idx i a * star ((C.remNoise t q).op idx i' b)

/-- Local cluster-block transition across wire noise layer `t` from `blockQubits t.castSucc K`
to `blockQubits t.succ K`, acting purely on the `≤ k * s` qubits of cluster `K`. -/
noncomputable def localNoiseStep (Φ : Finset (Fin T × Q)) (t : Fin T)
    (j : C.CutStep Φ t) (K : Finset C.sched.Vert)
    (ρ : QMatSub (C.blockQubits t.castSucc K)) : QMatSub (C.blockQubits t.succ K) :=
  Matrix.of fun x y =>
    (∑ a : {q // q ∈ C.blockQubits t.castSucc K} → Fin 2,
     ∑ b : {q // q ∈ C.blockQubits t.castSucc K} → Fin 2,
       (∏ q : {q // q ∈ C.blockQubits t.castSucc K},
         if hopen : (t, q.val) ∈ Φ then
           if h2 : q.val ∈ C.blockQubits t.succ K then
             C.remNoiseKernel t q.val (x ⟨q.val, h2⟩) (y ⟨q.val, h2⟩) (a q) (b q)
           else 1
         else C.ebF t q.val (j ⟨q.val, hopen⟩) (b q) (a q)) *
       ρ a b) *
    (∏ q : {q // q ∈ C.blockQubits t.succ K},
      if hopen : (t, q.val) ∈ Φ then 1
      else C.ebSigma t q.val (j ⟨q.val, hopen⟩) (x q) (y q))

/-- **Cluster-local density-matrix state** maintained by the block-tensor simulation algorithm
for open cluster `K` after gate layer `k ≤ T`. Its Hilbert-space dimension is
`2 ^ (C.blockQubits ⟨k, _⟩ K).card`, which is at most `2 ^ (k * s)` on every non-aborting coin
realization. -/
noncomputable def blockState (Φ : Finset (Fin T × Q)) (r : C.Rec) (j : C.CutBranch Φ)
    (ρ₀ : M2) (K : Finset C.sched.Vert) :
    (k : ℕ) → (hk : k ≤ T) → QMatSub (C.blockQubits ⟨k, by omega⟩ K)
  | 0, _ =>
      C.localGateLayer ⟨0, Nat.zero_lt_succ T⟩ [] K (r ⟨0, Nat.zero_lt_succ T⟩)
        (C.localInit (C.blockQubits ⟨0, Nat.zero_lt_succ T⟩ K) ρ₀)
  | k + 1, hk =>
      C.localGateLayer ⟨k + 1, by omega⟩ (C.recHistPrefix r (k + 1) (by omega)) K
        (r ⟨k + 1, by omega⟩)
        (C.localNoiseStep Φ ⟨k, by omega⟩ (j ⟨k, by omega⟩) K
          (blockState Φ r j ρ₀ K k (by omega)))

/-! #### Proof of the exact multi-block tensor-product invariant -/

private lemma blockQubits_owner (Φ : Finset (Fin T × Q)) (t : Fin (T + 1)) (q : Q)
    (K : {K // K ∈ C.sched.gateGraph.clusters Φ}) :
    q ∈ C.blockQubits t K.val ↔
      (⟨C.sched.gateGraph.openCluster ⟨t, C.sched.gate t q⟩ Φ,
        C.sched.gateGraph.openCluster_mem_clusters Φ _⟩ :
        {K // K ∈ C.sched.gateGraph.clusters Φ}) = K := by
  simp only [blockQubits, mem_filter, mem_univ, true_and, Subtype.ext_iff]
  rw [C.sched.gateGraph.mem_cluster_iff_eq K.property, eq_comm]

private lemma prod_blockQubits_eq_prod (Φ : Finset (Fin T × Q)) (t : Fin (T + 1))
    (f : Q → ℂ) :
    (∏ K ∈ C.sched.gateGraph.clusters Φ, ∏ q : {q // q ∈ C.blockQubits t K}, f q.val) =
      ∏ q : Q, f q := by
  have h1 : ∀ K ∈ C.sched.gateGraph.clusters Φ,
      (∏ q : {q // q ∈ C.blockQubits t K}, f q.val) = ∏ q ∈ C.blockQubits t K, f q := fun K _ =>
    Finset.prod_coe_sort (C.blockQubits t K) f
  rw [Finset.prod_congr rfl h1]
  have hdisj : Set.PairwiseDisjoint (C.sched.gateGraph.clusters Φ : Set (Finset C.sched.Vert))
      (fun K => C.blockQubits t K) := by
    intro K₁ hK₁ K₂ hK₂ hne
    change Disjoint (C.blockQubits t K₁) (C.blockQubits t K₂)
    rw [Finset.disjoint_left]
    intro q h1 h2
    have e1 := (C.sched.gateGraph.mem_cluster_iff_eq hK₁ ⟨t, C.sched.gate t q⟩).mp
      (mem_filter.mp h1).2
    have e2 := (C.sched.gateGraph.mem_cluster_iff_eq hK₂ ⟨t, C.sched.gate t q⟩).mp
      (mem_filter.mp h2).2
    exact hne (e1.trans e2.symm)
  have hbi : (C.sched.gateGraph.clusters Φ).biUnion (fun K => C.blockQubits t K) = univ := by
    ext q
    simp only [mem_biUnion, mem_univ, iff_true]
    refine ⟨C.sched.gateGraph.openCluster ⟨t, C.sched.gate t q⟩ Φ,
      C.sched.gateGraph.openCluster_mem_clusters Φ _,
      mem_filter.mpr ⟨mem_univ q, C.sched.gateGraph.self_mem_openCluster _ Φ⟩⟩
  rw [← Finset.prod_biUnion hdisj, hbi]

private lemma initEmbed_eq_prod_localInit (Φ : Finset (Fin T × Q)) (ρ₀ : M2) (x y : Q → Fin 2) :
    C.initEmbed ρ₀ x y =
      ∏ K ∈ C.sched.gateGraph.clusters Φ,
        C.localInit (C.blockQubits ⟨0, Nat.zero_lt_succ T⟩ K) ρ₀
          (fun q => x q.val) (fun q => y q.val) := by
  let f : Q → ℂ := fun q => (if q = C.sched.inputQubit then ρ₀ else C.initState q) (x q) (y q)
  have hL : C.initEmbed ρ₀ x y = ∏ q : Q, f q := by
    simp only [initEmbed, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
    rw [← Finset.mul_prod_erase univ f (mem_univ C.sched.inputQubit)]
    simp only [f, ↓reduceIte]
    congr 1
    refine Finset.prod_congr rfl fun q hq => by simp [ne_of_mem_erase hq]
  rw [hL, ← C.prod_blockQubits_eq_prod Φ ⟨0, Nat.zero_lt_succ T⟩ f]
  rfl

private lemma gateMapQ_prod_block (Φ : Finset (Fin T × Q)) (t : Fin (T + 1))
    (g : Fin (C.sched.numGates t))
    (inst : KrausFamily ({q // q ∈ C.gateSupport t g} → Fin 2)
      ({q // q ∈ C.gateSupport t g} → Fin 2))
    (ρ : FinTwoOp Q) (ρB : (K : Finset C.sched.Vert) → QMatSub (C.blockQubits t K))
    (hprod : ∀ x y : Q → Fin 2,
      ρ x y = ∏ K ∈ C.sched.gateGraph.clusters Φ, ρB K (fun q => x q.val) (fun q => y q.val))
    (x y : Q → Fin 2) :
    gateMapQ (C.gateSupport t g) inst ρ x y =
      ∏ K ∈ C.sched.gateGraph.clusters Φ,
        (if hmem : (⟨t, g⟩ : C.sched.Vert) ∈ K then
          localGateMap (C.blockQubits t K) (C.gateSupport t g)
            (fun q hq => mem_filter.mpr ⟨mem_univ q, by
              have hg : C.sched.gate t q = g := (mem_filter.mp hq).2
              rwa [hg]⟩)
            inst (ρB K)
        else ρB K) (fun q => x q.val) (fun q => y q.val) := by
  let Kg : Finset C.sched.Vert := C.sched.gateGraph.openCluster ⟨t, g⟩ Φ
  have hKg_mem : Kg ∈ C.sched.gateGraph.clusters Φ :=
    C.sched.gateGraph.openCluster_mem_clusters Φ ⟨t, g⟩
  have hKg_self : (⟨t, g⟩ : C.sched.Vert) ∈ Kg :=
    C.sched.gateGraph.self_mem_openCluster ⟨t, g⟩ Φ
  have hsub : C.gateSupport t g ⊆ C.blockQubits t Kg := fun q hq =>
    mem_filter.mpr ⟨mem_univ q, by
      have hg : C.sched.gate t q = g := (mem_filter.mp hq).2
      rwa [hg]⟩
  have hother : ∀ K ∈ (C.sched.gateGraph.clusters Φ).erase Kg,
      (⟨t, g⟩ : C.sched.Vert) ∉ K := fun K hK hmem => by
    have hEq := (C.sched.gateGraph.mem_cluster_iff_eq (mem_of_mem_erase hK) ⟨t, g⟩).mp hmem
    exact (ne_of_mem_erase hK) hEq
  have hdisj : ∀ K ∈ (C.sched.gateGraph.clusters Φ).erase Kg,
      ∀ q ∈ C.blockQubits t K, q ∉ C.gateSupport t g := fun K hK q hq hqg => by
    have hg : C.sched.gate t q = g := (mem_filter.mp hqg).2
    have hmem : (⟨t, g⟩ : C.sched.Vert) ∈ K := hg ▸ (mem_filter.mp hq).2
    exact hother K hK hmem
  have hRHS :
      (∏ K ∈ C.sched.gateGraph.clusters Φ,
        (if hmem : (⟨t, g⟩ : C.sched.Vert) ∈ K then
          localGateMap (C.blockQubits t K) (C.gateSupport t g)
            (fun q hq => mem_filter.mpr ⟨mem_univ q, by
              have hg : C.sched.gate t q = g := (mem_filter.mp hq).2
              rwa [hg]⟩)
            inst (ρB K)
        else ρB K) (fun q => x q.val) (fun q => y q.val)) =
      localGateMap (C.blockQubits t Kg) (C.gateSupport t g) hsub inst (ρB Kg)
        (fun q => x q.val) (fun q => y q.val) *
      ∏ K ∈ (C.sched.gateGraph.clusters Φ).erase Kg,
        ρB K (fun q => x q.val) (fun q => y q.val) := by
    rw [← Finset.mul_prod_erase _ _ hKg_mem]
    simp only [hKg_self, ↓reduceDIte]
    congr 1
    refine Finset.prod_congr rfl fun K hK => by simp [hother K hK]
  rw [hRHS]
  simp only [gateMapQ, LinearMap.coe_mk, AddHom.coe_mk, Matrix.sum_apply, localGateMap,
    Matrix.of_apply]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun idx _ => ?_
  rw [liftQ_sandwich_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [hprod, ← Finset.mul_prod_erase _ _ hKg_mem]
  have hrest :
      (∏ K ∈ (C.sched.gateGraph.clusters Φ).erase Kg,
        ρB K (fun q => if h : q.val ∈ C.gateSupport t g then u ⟨q.val, h⟩ else x q.val)
             (fun q => if h : q.val ∈ C.gateSupport t g then v ⟨q.val, h⟩ else y q.val)) =
      ∏ K ∈ (C.sched.gateGraph.clusters Φ).erase Kg,
        ρB K (fun q => x q.val) (fun q => y q.val) := by
    refine Finset.prod_congr rfl fun K hK => ?_
    congr 1
    · funext ⟨q, hq⟩; simp [hdisj K hK q hq]
    · funext ⟨q, hq⟩; simp [hdisj K hK q hq]
  rw [hrest]
  ring

private lemma applyGatesPrefix_prod_block (Φ : Finset (Fin T × Q)) (t : Fin (T + 1))
    (hist : List C.Out) :
    ∀ (m : ℕ) (hm : m ≤ C.sched.numGates t) (y : Fin m → C.Out)
      (ρ : FinTwoOp Q) (ρB : (K : Finset C.sched.Vert) → QMatSub (C.blockQubits t K)),
      (∀ x x' : Q → Fin 2,
        ρ x x' = ∏ K ∈ C.sched.gateGraph.clusters Φ, ρB K (fun q => x q.val) (fun q => x' q.val)) →
      ∀ x x' : Q → Fin 2,
        C.applyGatesPrefix t hist m hm y ρ x x' =
          ∏ K ∈ C.sched.gateGraph.clusters Φ,
            C.localApplyGatesPrefix t hist K m hm y (ρB K)
              (fun q => x q.val) (fun q => x' q.val)
  | 0, _, _, _, _, hprod, x, x' => by
      simpa [applyGatesPrefix, localApplyGatesPrefix] using hprod x x'
  | m + 1, hm, y, ρ, ρB, hprod, x, x' => by
      simp only [applyGatesPrefix, LinearMap.comp_apply, localApplyGatesPrefix]
      have ih := applyGatesPrefix_prod_block Φ t hist m (Nat.le_of_succ_le hm) (Fin.init y)
        ρ ρB hprod
      exact C.gateMapQ_prod_block Φ t ⟨m, hm⟩ (C.gateInst t hist ⟨m, hm⟩ (y (Fin.last m)))
        (C.applyGatesPrefix t hist m (Nat.le_of_succ_le hm) (Fin.init y) ρ)
        (fun K => C.localApplyGatesPrefix t hist K m (Nat.le_of_succ_le hm) (Fin.init y) (ρB K))
        ih x x'

private lemma noiseLayerBranch_prod_block (Φ : Finset (Fin T × Q)) (t : Fin T)
    (j : C.CutStep Φ t)
    (ρ : FinTwoOp Q) (ρB : (K : Finset C.sched.Vert) → QMatSub (C.blockQubits t.castSucc K))
    (hprod : ∀ a b : Q → Fin 2,
      ρ a b = ∏ K ∈ C.sched.gateGraph.clusters Φ,
        ρB K (fun q => a q.val) (fun q => b q.val))
    (x y : Q → Fin 2) :
    C.noiseLayerBranch Φ t j ρ x y =
      ∏ K ∈ C.sched.gateGraph.clusters Φ,
        C.localNoiseStep Φ t j K (ρB K) (fun q => x q.val) (fun q => y q.val) := by
  let W : Q → Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ := fun q i i' a b =>
    if h : (t, q) ∈ Φ then C.remNoiseKernel t q i i' a b
    else C.ebF t q (j ⟨q, h⟩) b a * C.ebSigma t q (j ⟨q, h⟩) i i'
  have hlist_eq : ∀ l : List Q, C.applyWireListBranch Φ t j l = applyLocal1List W l := by
    intro l
    induction l with
    | nil => rfl
    | cons q qs ih =>
        simp only [applyWireListBranch, applyLocal1List, wireMapBranch, ih]
        congr 1
        by_cases hopen : (t, q) ∈ Φ
        · simp only [hopen, ↓reduceDIte, W]
          exact kraus1MapQ_eq_local1Op q (C.remNoise t q)
        · simp only [hopen, ↓reduceDIte, W]
          exact mp1MapQ_eq_local1Op q (C.ebF t q (j ⟨q, hopen⟩)) (C.ebSigma t q (j ⟨q, hopen⟩))
  have hlhs : C.noiseLayerBranch Φ t j ρ x y =
      ∑ a : Q → Fin 2, ∑ b : Q → Fin 2,
        (∏ q : Q, W q (x q) (y q) (a q) (b q)) * ρ a b := by
    unfold noiseLayerBranch
    rw [hlist_eq (Fintype.univList Q), applyLocal1List_apply W (Fintype.univList Q)
        (Finset.nodup_toList _)]
    let eAll : (Q → Fin 2) ≃ ({q // q ∈ (Fintype.univList Q).toFinset} → Fin 2) :=
      { toFun := fun f q => f q.val
        invFun := fun g q => g ⟨q, by simp [Fintype.univList]⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← Equiv.sum_comp eAll]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Equiv.sum_comp eAll]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hp : (∏ q : {q // q ∈ (Fintype.univList Q).toFinset},
        W q.val (x q.val) (y q.val) (eAll a q) (eAll b q)) =
        ∏ q : Q, W q (x q) (y q) (a q) (b q) := by
      change (∏ q : {q // q ∈ (Fintype.univList Q).toFinset},
        W q.val (x q.val) (y q.val) (a q.val) (b q.val)) = _
      rw [Finset.prod_coe_sort (Fintype.univList Q).toFinset
        (fun q => W q (x q) (y q) (a q) (b q))]
      have hu : (Fintype.univList Q).toFinset = univ := by ext q; simp [Fintype.univList]
      rw [hu]
    have ha :
        (fun q => if h : q ∈ (Fintype.univList Q).toFinset then eAll a ⟨q, h⟩ else x q) = a := by
      funext q
      have hq : q ∈ (Fintype.univList Q).toFinset := by simp [Fintype.univList]
      simp [hq, eAll]
    have hb :
        (fun q => if h : q ∈ (Fintype.univList Q).toFinset then eAll b ⟨q, h⟩ else y q) = b := by
      funext q
      have hq : q ∈ (Fintype.univList Q).toFinset := by simp [Fintype.univList]
      simp [hq, eAll]
    rw [hp, ha, hb]
  -- Split `W` into the `(a, b)`-dependent part `W₁` and the `(x, y)`-only `ebSigma` part `W₂`.
  let W₁ : (a b : Q → Fin 2) → Q → ℂ := fun a b q =>
    if h : (t, q) ∈ Φ then C.remNoiseKernel t q (x q) (y q) (a q) (b q)
    else C.ebF t q (j ⟨q, h⟩) (b q) (a q)
  let W₂ : Q → ℂ := fun q =>
    if h : (t, q) ∈ Φ then 1
    else C.ebSigma t q (j ⟨q, h⟩) (x q) (y q)
  have hW_split : ∀ (a b : Q → Fin 2) (q : Q),
      W q (x q) (y q) (a q) (b q) = W₁ a b q * W₂ q := fun a b q => by
    dsimp only [W, W₁, W₂]
    split_ifs <;> ring
  have hSigma_prod :
      (∏ K ∈ C.sched.gateGraph.clusters Φ,
        ∏ q : {q // q ∈ C.blockQubits t.succ K},
          if hopen : (t, q.val) ∈ Φ then 1
          else C.ebSigma t q.val (j ⟨q.val, hopen⟩) (x q.val) (y q.val)) =
      ∏ q : Q, W₂ q :=
    C.prod_blockQubits_eq_prod Φ t.succ W₂
  -- Rewrite the RHS using `prod_mul_distrib` and `sum_sum_prod_partition`.
  simp only [localNoiseStep, Matrix.of_apply]
  rw [Finset.prod_mul_distrib, hSigma_prod]
  let Cl := {K // K ∈ C.sched.gateGraph.clusters Φ}
  let owner : Q → Cl := fun q =>
    ⟨C.sched.gateGraph.openCluster ⟨t.castSucc, C.sched.gate t.castSucc q⟩ Φ,
      C.sched.gateGraph.openCluster_mem_clusters Φ _⟩
  let F : (K : Cl) →
      ({q // q ∈ C.blockQubits t.castSucc K.val} → Fin 2) →
      ({q // q ∈ C.blockQubits t.castSucc K.val} → Fin 2) → ℂ :=
    fun K a b =>
      (∏ q : {q // q ∈ C.blockQubits t.castSucc K.val},
        if hopen : (t, q.val) ∈ Φ then
          if h2 : q.val ∈ C.blockQubits t.succ K.val then
            C.remNoiseKernel t q.val (x q.val) (y q.val) (a q) (b q)
          else 1
        else C.ebF t q.val (j ⟨q.val, hopen⟩) (b q) (a q)) * ρB K.val a b
  have hsum_part :
      (∏ K ∈ C.sched.gateGraph.clusters Φ,
        ∑ a : {q // q ∈ C.blockQubits t.castSucc K} → Fin 2,
        ∑ b : {q // q ∈ C.blockQubits t.castSucc K} → Fin 2,
          (∏ q : {q // q ∈ C.blockQubits t.castSucc K},
            if hopen : (t, q.val) ∈ Φ then
              if h2 : q.val ∈ C.blockQubits t.succ K then
                C.remNoiseKernel t q.val (x q.val) (y q.val) (a q) (b q)
              else 1
            else C.ebF t q.val (j ⟨q.val, hopen⟩) (b q) (a q)) * ρB K a b) =
      ∑ a : Q → Fin 2, ∑ b : Q → Fin 2,
        (∏ q : Q, W₁ a b q) * ρ a b := by
    rw [← Finset.prod_coe_sort (C.sched.gateGraph.clusters Φ),
      ← sum_sum_prod_partition owner (fun K : Cl => C.blockQubits t.castSucc K.val)
        (C.blockQubits_owner Φ t.castSucc) F]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp only [F]
    rw [Finset.prod_mul_distrib]
    have hρB : (∏ K : Cl, ρB K.val (fun q => a q.val) (fun q => b q.val)) = ρ a b := by
      rw [hprod a b]
      exact Finset.prod_coe_sort (C.sched.gateGraph.clusters Φ)
        (fun K => ρB K (fun q => a q.val) (fun q => b q.val))
    rw [hρB]
    congr 1
    rw [Finset.prod_coe_sort (C.sched.gateGraph.clusters Φ)
      (fun K => ∏ q : {q // q ∈ C.blockQubits t.castSucc K},
        if hopen : (t, q.val) ∈ Φ then
          if h2 : q.val ∈ C.blockQubits t.succ K then
            C.remNoiseKernel t q.val (x q.val) (y q.val) (a q.val) (b q.val)
          else 1
        else C.ebF t q.val (j ⟨q.val, hopen⟩) (b q.val) (a q.val)),
      ← C.prod_blockQubits_eq_prod Φ t.castSucc (W₁ a b)]
    refine Finset.prod_congr rfl fun K hK => Finset.prod_congr rfl fun ⟨q, hq⟩ _ => ?_
    dsimp only [W₁]
    by_cases hopen : (t, q) ∈ Φ
    · have h2 : q ∈ C.blockQubits t.succ K := (C.mem_blockQubits_iff_of_open hopen hK).mp hq
      simp [hopen, h2]
    · simp [hopen]
  rw [hsum_part, hlhs, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp_rw [hW_split a b, Finset.prod_mul_distrib]
  ring

/-- **Exact multi-block tensor-product invariant**
(`docs/new-results/percolation-upper-bounds.tex`, Theorem `thm:sim`): at every time step
`k ≤ T`, for every open edge set `Φ`, measurement record `r`, cut-wire branch `j`, and input
state `ρ₀`, the full `|Q|`-qubit unnormalized branch state factorizes entrywise as the exact
tensor product over open clusters `K ∈ C.sched.gateGraph.clusters Φ` of the cluster-local
density matrices `C.blockState Φ r j ρ₀ K k hk`. -/
theorem statePrefixBranchGiven_eq_prod_blockState (Φ : Finset (Fin T × Q)) (r : C.Rec)
    (j : C.CutBranch Φ) (ρ₀ : M2) :
    ∀ (k : ℕ) (hk : k ≤ T) (x y : Q → Fin 2),
      C.statePrefixBranchGiven Φ r j k hk ρ₀ x y =
        ∏ K ∈ C.sched.gateGraph.clusters Φ,
          C.blockState Φ r j ρ₀ K k hk (fun q => x q.val) (fun q => y q.val)
  | 0, _, x, y => by
      unfold statePrefixBranchGiven statePrefixBranchMap blockState
      exact C.applyGatesPrefix_prod_block Φ ⟨0, Nat.zero_lt_succ T⟩ []
        (C.sched.numGates ⟨0, Nat.zero_lt_succ T⟩) le_rfl (r ⟨0, Nat.zero_lt_succ T⟩)
        (C.initEmbed ρ₀)
        (fun K => C.localInit (C.blockQubits ⟨0, Nat.zero_lt_succ T⟩ K) ρ₀)
        (C.initEmbed_eq_prod_localInit Φ ρ₀) x y
  | k + 1, hk, x, y => by
      have ih := statePrefixBranchGiven_eq_prod_blockState Φ r j ρ₀ k (by omega)
      have hnoise := C.noiseLayerBranch_prod_block Φ ⟨k, by omega⟩ (j ⟨k, by omega⟩)
        (C.statePrefixBranchGiven Φ r j k (by omega) ρ₀)
        (fun K => C.blockState Φ r j ρ₀ K k (by omega))
        ih
      unfold statePrefixBranchGiven statePrefixBranchMap blockState
      simp only [LinearMap.comp_apply]
      exact C.applyGatesPrefix_prod_block Φ ⟨k + 1, by omega⟩
        (C.recHistPrefix r (k + 1) (by omega))
        (C.sched.numGates ⟨k + 1, by omega⟩) le_rfl (r ⟨k + 1, by omega⟩)
        (C.noiseLayerBranch Φ ⟨k, by omega⟩ (j ⟨k, by omega⟩)
          (C.statePrefixBranchGiven Φ r j k (by omega) ρ₀))
        (fun K => C.localNoiseStep Φ ⟨k, by omega⟩ (j ⟨k, by omega⟩) K
          (C.blockState Φ r j ρ₀ K k (by omega)))
        hnoise x y

/-- **Cluster-local factorization of branch traces**: the unnormalized trace of every branch
`(Φ, r, j)` equals the exact product of the traces of the cluster-local density matrices
`blockState Φ r j ρ₀ K T le_rfl`. -/
theorem trace_stateOfBranchGiven_eq_prod_blockState (Φ : Finset (Fin T × Q)) (r : C.Rec)
    (j : C.CutBranch Φ) (ρ₀ : M2) :
    (C.stateOfBranchGiven Φ r j ρ₀).trace =
      ∏ K ∈ C.sched.gateGraph.clusters Φ,
        (C.blockState Φ r j ρ₀ K T le_rfl).trace := by
  let Cl := {K // K ∈ C.sched.gateGraph.clusters Φ}
  let owner : Q → Cl := fun q =>
    ⟨C.sched.gateGraph.openCluster ⟨⟨T, Nat.lt_succ_self T⟩,
      C.sched.gate ⟨T, Nat.lt_succ_self T⟩ q⟩ Φ,
      C.sched.gateGraph.openCluster_mem_clusters Φ _⟩
  simp only [Matrix.trace, Matrix.diag_apply]
  have hdiag : ∀ x : Q → Fin 2,
      C.stateOfBranchGiven Φ r j ρ₀ x x =
        ∏ K : Cl, C.blockState Φ r j ρ₀ K.val T le_rfl (fun q => x q.val) (fun q => x q.val) :=
    fun x => by
      unfold stateOfBranchGiven
      rw [C.statePrefixBranchGiven_eq_prod_blockState Φ r j ρ₀ T le_rfl x x]
      exact (Finset.prod_coe_sort (C.sched.gateGraph.clusters Φ)
        (fun K => C.blockState Φ r j ρ₀ K T le_rfl (fun q => x q.val) (fun q => x q.val))).symm
  rw [Finset.sum_congr rfl fun x _ => hdiag x,
    sum_prod_partition owner (fun K : Cl => C.blockQubits ⟨T, Nat.lt_succ_self T⟩ K.val)
      (C.blockQubits_owner Φ ⟨T, Nat.lt_succ_self T⟩)
      (fun K y => C.blockState Φ r j ρ₀ K.val T le_rfl y y)]
  exact Finset.prod_coe_sort (C.sched.gateGraph.clusters Φ)
    (fun K => ∑ y : {q // q ∈ C.blockQubits ⟨T, Nat.lt_succ_self T⟩ K} → Fin 2,
      C.blockState Φ r j ρ₀ K T le_rfl y y)

/-- **Exact cluster-local formula for fixed-coin measurement outcome probabilities**:
`outcomeProbGiven Φ ρ₀ r` is the real part of the sum over cut-wire branches `j` of the product
of cluster-local block traces. -/
theorem outcomeProbGiven_eq_sum_prod_blockState (Φ : Finset (Fin T × Q)) (ρ₀ : M2) (r : C.Rec) :
    C.outcomeProbGiven Φ ρ₀ r =
      (∑ j : C.CutBranch Φ,
        ∏ K ∈ C.sched.gateGraph.clusters Φ,
          (C.blockState Φ r j ρ₀ K T le_rfl).trace).re := by
  unfold outcomeProbGiven
  rw [← C.sum_stateOfBranchGiven_eq Φ r ρ₀, trace_sum]
  congr 1
  exact Finset.sum_congr rfl fun j _ => C.trace_stateOfBranchGiven_eq_prod_blockState Φ r j ρ₀

/-! ### Part 6: End-to-end classical simulation theorem (Theorem `thm:sim`) -/

/-- **Classical simulation of subcritical percolating noisy circuits**
(`docs/new-results/percolation-upper-bounds.tex`, Theorem `thm:sim`):
let `C : FixedScheduleCircuit Q T` have every gate acting on at most `k ≥ 1` qubits (`D = 2 k`),
and independent wire open probabilities `openProb e ≤ a` satisfying `(2 k - 1) a < 1`.
For any decay exponent `θ > 0` strictly below `(2 k - 1) KL(1 / (2 k - 1) ‖ a)` (or any
`θ > 0` when `a = 0`), any target total variation error `ε > 0`, and any input state `ρ₀`:
setting `C₀ := clusterTailConst (2 * k) a θ > 0`, `N := Fintype.card C.sched.Vert`, and
truncation threshold `s := ⌈θ⁻¹ * log (C₀ * N / ε)⌉₊`, the size-`s` truncated block-tensor
simulator `truncOutcomeDist s ρ₀` satisfies:
1. **Valid probability distribution** on `Option C.Rec` (`IsProbDist`);
2. **Total variation accuracy `≤ ε`**:
   `statDist (C.truncOutcomeDist s ρ₀) (liftSome (C.outcomeProb ρ₀)) = C.abortProb s ≤ ε`;
3. **Polynomial block-space complexity**: on every non-aborting coin realization `Φ`
   (`GoodCoins s Φ`), every open-cluster block at every time step `t` contains at most `k * s`
   qubits, with Hilbert-space dimension bounded by
   `(2 : ℝ) ^ (C.blockQubits t K).card ≤ (2 : ℝ) ^ k * (max 1 (C₀ * N / ε)) ^ (k * log 2 / θ)`;
4. **Exact cluster-block factorization**: for every `Φ`, measurement record `r`, and cut-wire
   branch `j`, the full state and outcome probability factorize identically into the
   cluster-local density matrices `C.blockState Φ r j ρ₀ K` living on `≤ k * s` qubits. -/
theorem classical_simulation_tvDist_le {k : ℕ} (hk1 : 1 ≤ k)
    (hk : ∀ t g, (C.gateSupport t g).card ≤ k)
    {a θ ε : ℝ} (ha0 : 0 ≤ a) (hpa : ∀ e, C.openProb e ≤ a)
    (hsub : ((2 * k : ℕ) - 1 : ℝ) * a < 1)
    (hθ0 : 0 < θ)
    (hθ : a = 0 ∨ θ < (((2 * k : ℕ) : ℝ) - 1) * binKL (1 / (((2 * k : ℕ) : ℝ) - 1)) a)
    (hε : 0 < ε) {ρ₀ : M2} (hρ₀ : IsState ρ₀) :
    let C₀ := clusterTailConst (2 * k) a θ
    let N := Fintype.card C.sched.Vert
    let s := ⌈θ⁻¹ * Real.log (C₀ * (N : ℝ) / ε)⌉₊
    0 < C₀ ∧
      IsProbDist (C.truncOutcomeDist s ρ₀) ∧
      statDist (C.truncOutcomeDist s ρ₀) (liftSome (C.outcomeProb ρ₀)) ≤ ε ∧
      (∀ Φ, C.GoodCoins s Φ → ∀ (t : Fin (T + 1)) (K : Finset C.sched.Vert),
        K ∈ C.sched.gateGraph.clusters Φ →
        (C.blockQubits t K).card ≤ k * s ∧
          ((2 : ℝ) ^ (C.blockQubits t K).card) ≤
            (2 : ℝ) ^ k * (max 1 (C₀ * (N : ℝ) / ε)) ^ ((k : ℝ) * Real.log 2 / θ)) ∧
      (∀ (Φ : Finset (Fin T × Q)) (r : C.Rec),
        C.outcomeProbGiven Φ ρ₀ r =
          (∑ j : C.CutBranch Φ,
            ∏ K ∈ C.sched.gateGraph.clusters Φ,
              (C.blockState Φ r j ρ₀ K T le_rfl).trace).re) := by
  intro C₀ N s
  have hD : 2 ≤ 2 * k := by omega
  have hdeg : ∀ v, (C.sched.gateGraph.incSet v).card ≤ 2 * k :=
    C.sched.card_incSet_gateGraph_le hk
  have hsub' : (((2 * k : ℕ) : ℝ) - 1) * a < 1 := by simpa using hsub
  have hC₀_pos : 0 < C₀ := clusterTailConst_pos hD ha0 hsub' hθ
  have hs_ge : θ⁻¹ * Real.log (C₀ * (N : ℝ) / ε) ≤ (s : ℝ) := Nat.le_ceil _
  have habort : C.abortProb s ≤ ε := by
    have hbound := C.sched.gateGraph.prob_exists_openCluster_gt_le hD hdeg
      C.hopen0 hpa ha0 hsub' hθ0 hθ hε hs_ge
    refine le_trans ?_ hbound
    unfold abortProb
    exact (Finset.sum_congr (by ext Φ; simp) (fun _ _ => rfl)).le
  have hdim_bound :
      (2 : ℝ) ^ (k * s) ≤
        (2 : ℝ) ^ k * (max 1 (C₀ * (N : ℝ) / ε)) ^ ((k : ℝ) * Real.log 2 / θ) := by
    set X := C₀ * (N : ℝ) / ε
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    by_cases hX : X ≤ 1
    · have hlog_le : Real.log X ≤ 0 := Real.log_nonpos (div_nonneg (mul_nonneg hC₀_pos.le
        (Nat.cast_nonneg N)) hε.le) hX
      have harg_le : θ⁻¹ * Real.log X ≤ 0 := mul_nonpos_of_nonneg_of_nonpos
        (inv_nonneg.mpr hθ0.le) hlog_le
      have hs0 : s = 0 := Nat.ceil_eq_zero.mpr harg_le
      have hmax : max 1 X = 1 := max_eq_left hX
      rw [hs0, mul_zero, pow_zero, hmax, Real.one_rpow, mul_one]
      exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    · push Not at hX
      have hX_pos : 0 < X := zero_lt_one.trans hX
      have hlog_pos : 0 < Real.log X := Real.log_pos hX
      have harg_nn : 0 ≤ θ⁻¹ * Real.log X := mul_nonneg (inv_nonneg.mpr hθ0.le) hlog_pos.le
      have hs_lt : (s : ℝ) < θ⁻¹ * Real.log X + 1 := Nat.ceil_lt_add_one harg_nn
      have hmax : max 1 X = X := max_eq_right hX.le
      rw [hmax]
      have h2ks : (2 : ℝ) ^ (k * s) = Real.exp (((k : ℝ) * Real.log 2) * (s : ℝ)) := by
        conv_lhs =>
          rw [pow_mul, ← Real.exp_log (by norm_num : (0 : ℝ) < 2), ← Real.exp_natCast_mul,
            ← Real.exp_natCast_mul]
        congr 1; ring
      have h2k : (2 : ℝ) ^ k = Real.exp ((k : ℝ) * Real.log 2) := by
        conv_lhs =>
          rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2), ← Real.exp_natCast_mul]
      have hXrpow : X ^ ((k : ℝ) * Real.log 2 / θ) =
          Real.exp (((k : ℝ) * Real.log 2) * (θ⁻¹ * Real.log X)) := by
        rw [Real.rpow_def_of_pos hX_pos]
        congr 1; ring
      rw [h2ks, h2k, hXrpow, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hmul : ((k : ℝ) * Real.log 2) * (s : ℝ) ≤
          ((k : ℝ) * Real.log 2) * (θ⁻¹ * Real.log X + 1) :=
        mul_le_mul_of_nonneg_left hs_lt.le (mul_nonneg hk_nn hlog2_pos.le)
      linarith
  refine ⟨hC₀_pos, C.isProbDist_truncOutcomeDist s hρ₀, ?_, ?_, ?_⟩
  · rw [C.statDist_truncOutcomeDist_eq_abortProb s hρ₀]
    exact habort
  · intro Φ hgood t K hK
    have hcard := C.card_blockQubits_le_mul_of_goodCoins hk hgood t hK
    refine ⟨hcard, ?_⟩
    exact (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hcard).trans hdim_bound
  · intro Φ r
    exact C.outcomeProbGiven_eq_sum_prod_blockState Φ ρ₀ r

end FixedScheduleCircuit

end PercolationUpperBound


