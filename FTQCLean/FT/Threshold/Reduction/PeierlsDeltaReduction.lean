/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.Reduction.DeltaReduction
import FTQCLean.FT.Threshold.Reduction.LevelDependent
import FTQCLean.FT.Counting.Peierls.PeierlsResidual

/-!
# Multi-block partial reduction, Peierls residual `δ`-reduction, and level-dependent `δ`-chains

This module builds on Tamiya–Koashi–Yamasaki's partial circuit `δ`-reducibility calculus
(`FTQCLean.FT.Threshold.Reduction.DeltaReduction`), Gottesman's cluster-halving residual bounds
(`FTQCLean.FT.Counting.Peierls.PeierlsResidual`), and level-dependent concatenation recursions
(`FTQCLean.FT.Threshold.Reduction.LevelDependent`) to establish three downstream bridges:

1. **Finite `N`-block partial reduction (`IncompleteCircuit.piCompose`,
   `DeltaReduction.piReduce`, `DeltaReduces.piReduce`)**: combining `N` disjoint incomplete
   circuits on `Σ i : Fin N, Loc i` via an arbitrary global semantic combiner, applying TKY's
   extension and transitive rules (`DeltaReduction.parallel`, `DeltaReduction.trans`) reduces all
   `N` blocks simultaneously under *arbitrarily correlated* joint local stochastic noise with
   total failure bound `∑ i : Fin N, δ i`.
2. **Peierls cluster-halving decoders as unconditional `δ`-reductions (`U12 → U16`)**: every
   cluster-halving (in particular, minimum-weight) decoder `dec` on a binary distance problem
   `P = (H, L)` of max adjacency degree `≤ Δ ≥ 1` and distance `≥ d ≥ 1` yields a literal
   `DeltaReduction` (`Decoder.IsClusterHalving.toDeltaReduction`) with failure probability
   `peierlsFailRate |ι| Δ d p` and unconditional residual rate `peierlsResRate Δ p`—with **no
   `(1 - ε)⁻¹` conditioning blowup** and **no `ε < 1` hypothesis**. Whenever
   `2 e Δ √p ≤ 1 / 2`, `peierlsResRate Δ p` collapses identically to `2 e √p`
   (`Decoder.peierlsResRate_eq_two_exp_sqrt`), matching Gottesman Theorem 3's target rate `p₀ / 3`
   for `p ≤ (p₀ / (6 e))²` (`Decoder.peierlsResRate_le_div_three`). Via the TKY extension rule,
   the decoded block composes cleanly with any disjoint surrounding circuit `C₀` under arbitrarily
   correlated joint noise (`Decoder.IsClusterHalving.extend_deltaReduces`), and `(r, c)`-LDPC CSS
   codes admit both single-sector (`CSSCode.xResidual_deltaReduces`, `zResidual_deltaReduces`) and
   simultaneous correlated two-sector (`CSSCode.xzResidual_deltaReduces`) `δ`-reductions,
   directly resolving the code-capacity joint-correlation obstacle of
   `docs/paper-gaps/gottesman14_theorem3_residual.tex`.
3. **Level-dependent `δ`-reducible concatenation chains (`U1`/`U2` → `U16`)**: lifting
   `LevelDependent.lean` from `δ = 0` (`LevelReduces`) to arbitrary `δ_m ≥ 0` open and closed
   circuits for every exponent `r = t + 1 ≥ 2`, giving open-circuit chaining
   (`DeltaReduces.chain_levelRatePow`, `DeltaReduces.chain_two_rpow_mul_pow`,
   `DeltaReduces.chain_two_rpow_mul_pow_extend`), closed-circuit statistical-distance bounds
   (`DeltaReduces.statDist_out_ideal_le_levelRatePow`,
   `DeltaReduces.statDist_out_ideal_le_two_rpow_mul_pow`), and the sharp Nguyen–Pattison
   summable-log threshold (`DeltaReduces.exists_threshold_of_summable_log_pow`).

Sources:
* S. Tamiya, M. Koashi, and H. Yamasaki, arXiv:2411.03683v2, Appendix A (Lemmas 14–17).
* D. Gottesman, arXiv:1310.2984v3, Theorem 3 (residual local-stochastic clause).
* H. Yamasaki and M. Koashi, arXiv:2207.08826v3, Theorem `general_logical_error_rate`;
  Q. T. Nguyen and C. A. Pattison, arXiv:2411.03632v2, Lemma `concat-threshold`.
-/

open Finset Matrix

/-! ### Part 1: Finite `N`-block composition and simultaneous correlated `δ`-reduction -/

section PiCompose

/-- Extract the locations belonging to block `i` from a joint fault path on `Σ i, Loc i`. -/
def filterSigma {ι : Type*} [DecidableEq ι] {Loc : ι → Type*}
    (Φ : Finset (Σ i, Loc i)) (i : ι) : Finset (Loc i) :=
  Φ.filterMap (fun x => if h : x.1 = i then some (h ▸ x.2) else none)
    (by
      rintro ⟨ix, vx⟩ ⟨iy, vy⟩ a h1 h2
      dsimp only at h1 h2
      split_ifs at h1 h2 with hx hy
      · subst hx; subst hy
        simp_all
      · simp at h2
      · simp at h1
      · simp at h1)

@[simp]
theorem mem_filterSigma {ι : Type*} [DecidableEq ι] {Loc : ι → Type*}
    {Φ : Finset (Σ i, Loc i)} {i : ι} {a : Loc i} :
    a ∈ filterSigma Φ i ↔ (⟨i, a⟩ : Σ i, Loc i) ∈ Φ := by
  simp only [filterSigma, mem_filterMap]
  constructor
  · rintro ⟨⟨j, b⟩, hjb, h⟩
    dsimp only at h
    split_ifs at h with hji
    subst hji
    simp only [Option.some.injEq] at h
    rwa [← h]
  · intro h
    exact ⟨⟨i, a⟩, h, by simp⟩

@[simp]
theorem filterSigma_empty {ι : Type*} [DecidableEq ι] {Loc : ι → Type*} (i : ι) :
    filterSigma (∅ : Finset (Σ i, Loc i)) i = ∅ := by
  ext a; simp

/-- Combine a finite family of disjoint incomplete circuits `C i` (`i : ι`) into an incomplete
circuit on `Σ i, Loc i` via an arbitrary global semantic combiner `combine`. -/
def IncompleteCircuit.piCompose {ι : Type*} [DecidableEq ι] {Loc : ι → Type*} {Sem : ι → Type*}
    {SemOut : Type*} (combine : (∀ i, Sem i) → SemOut)
    (C : ∀ i, IncompleteCircuit (Loc i) (Sem i)) :
    IncompleteCircuit (Σ i, Loc i) SemOut where
  Real Φ := ∀ i, (C i).Real (filterSigma Φ i)
  sem r := combine fun i => (C i).sem (r i)
  ideal := combine fun i => (C i).ideal
  sem_empty r := by
    congr 1; funext i
    exact (C i).sem_eq_ideal (r i) (filterSigma_empty i)

/-- Equivalence splitting `Σ i : Fin (N + 1), α i` into `α 0 ⊕ (Σ j : Fin N, α j.succ)`. -/
private def sigmaFinSuccEquiv {N : ℕ} (α : Fin (N + 1) → Type*) :
    (Σ i : Fin (N + 1), α i) ≃ α 0 ⊕ (Σ j : Fin N, α j.succ) where
  toFun x := Fin.cases (motive := fun i => α i → α 0 ⊕ (Σ j : Fin N, α j.succ))
    Sum.inl (fun j a => Sum.inr ⟨j, a⟩) x.1 x.2
  invFun := Sum.elim (fun a => ⟨0, a⟩) (fun x => ⟨x.1.succ, x.2⟩)
  left_inv x := by
    rcases x with ⟨i, a⟩
    refine Fin.cases ?_ ?_ i a
    · intro a; rfl
    · intro j a; rfl
  right_inv y := by
    rcases y with a | ⟨j, a⟩
    · rfl
    · rfl

private theorem filterInl_map_sigmaFinSuccEquiv {N : ℕ} {α : Fin (N + 1) → Type*}
    (Φ : Finset (Σ i : Fin (N + 1), α i)) :
    filterInl (Φ.map (sigmaFinSuccEquiv α).toEmbedding) = filterSigma Φ 0 := by
  ext a
  simp only [mem_filterInl, mem_map, Equiv.toEmbedding_apply, mem_filterSigma]
  constructor
  · rintro ⟨x, hx, heq⟩
    have h := congrArg (sigmaFinSuccEquiv α).symm heq
    rw [(sigmaFinSuccEquiv α).symm_apply_apply] at h
    simpa [sigmaFinSuccEquiv, h] using hx
  · intro ha
    exact ⟨⟨0, a⟩, ha, rfl⟩

private theorem filterSigma_filterInr_map_sigmaFinSuccEquiv {N : ℕ} {α : Fin (N + 1) → Type*}
    (Φ : Finset (Σ i : Fin (N + 1), α i)) (j : Fin N) :
    filterSigma (filterInr (Φ.map (sigmaFinSuccEquiv α).toEmbedding)) j =
      filterSigma Φ j.succ := by
  ext a
  simp only [mem_filterSigma, mem_filterInr, mem_map, Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨x, hx, heq⟩
    have h := congrArg (sigmaFinSuccEquiv α).symm heq
    rw [(sigmaFinSuccEquiv α).symm_apply_apply] at h
    simpa [sigmaFinSuccEquiv, h] using hx
  · intro ha
    exact ⟨⟨j.succ, a⟩, ha, rfl⟩

private theorem filterSigma_map_sigmaFinSuccEquiv_symm_zero {N : ℕ} {α : Fin (N + 1) → Type*}
    (Ψ : Finset (α 0 ⊕ Σ j : Fin N, α j.succ)) :
    filterSigma (Ψ.map (sigmaFinSuccEquiv α).symm.toEmbedding) 0 = filterInl Ψ := by
  ext a
  simp only [mem_filterSigma, mem_map, Equiv.toEmbedding_apply, mem_filterInl]
  constructor
  · rintro ⟨y, hy, heq⟩
    have h := congrArg (sigmaFinSuccEquiv α) heq
    rw [(sigmaFinSuccEquiv α).apply_symm_apply] at h
    simpa [sigmaFinSuccEquiv, h] using hy
  · intro ha
    exact ⟨Sum.inl a, ha, rfl⟩

private theorem filterSigma_map_sigmaFinSuccEquiv_symm_succ {N : ℕ} {α : Fin (N + 1) → Type*}
    (Ψ : Finset (α 0 ⊕ Σ j : Fin N, α j.succ)) (j : Fin N) :
    filterSigma (Ψ.map (sigmaFinSuccEquiv α).symm.toEmbedding) j.succ =
      filterSigma (filterInr Ψ) j := by
  ext a
  simp only [mem_filterSigma, mem_map, Equiv.toEmbedding_apply, mem_filterInr]
  constructor
  · rintro ⟨y, hy, heq⟩
    have h := congrArg (sigmaFinSuccEquiv α) heq
    rw [(sigmaFinSuccEquiv α).apply_symm_apply] at h
    simpa [sigmaFinSuccEquiv, h] using hy
  · intro ha
    exact ⟨Sum.inr ⟨j, a⟩, ha, rfl⟩

private def sigmaFinSucc_piSplit {N : ℕ} {Loc : Fin (N + 1) → Type*}
    [∀ i, Fintype (Loc i)] [∀ i, DecidableEq (Loc i)]
    {Sem : Fin (N + 1) → Type*} {SemOut : Type*}
    (combine : (∀ i, Sem i) → SemOut)
    (C : ∀ i, IncompleteCircuit (Loc i) (Sem i))
    (p : ∀ i, Loc i → ℝ) :
    DeltaReduction (IncompleteCircuit.piCompose combine C)
      ((C 0).compose (fun s0 sTail => combine (Fin.cons s0 sTail))
        (IncompleteCircuit.piCompose id fun j : Fin N => C j.succ))
      (fun x => p x.1 x.2)
      (Sum.elim (p 0) fun y => p y.1.succ y.2) 0 := by
  let e := sigmaFinSuccEquiv Loc
  refine
    { flag := fun _ => false
      mapPath := fun Φ => Φ.map e.toEmbedding
      sim := fun {Φ} _ r => by
        have h0 : filterInl (Φ.map e.toEmbedding) = filterSigma Φ 0 :=
          filterInl_map_sigmaFinSuccEquiv Φ
        have hS : ∀ j : Fin N,
            filterSigma (filterInr (Φ.map e.toEmbedding)) j = filterSigma Φ j.succ :=
          filterSigma_filterInr_map_sigmaFinSuccEquiv Φ
        refine ⟨(h0.symm ▸ r 0, fun j => (hS j).symm ▸ r j.succ), ?_⟩
        change combine (Fin.cons ((C 0).sem (h0.symm ▸ r 0))
            (fun j => (C j.succ).sem ((hS j).symm ▸ r j.succ))) =
          combine (fun i => (C i).sem (r i))
        congr 1; funext i
        refine Fin.cases ?_ ?_ i
        · simp [(C 0).sem_cast]
        · intro j; simp [(C j.succ).sem_cast]
      flag_le := fun _ => by simp
      superset_le := fun {w} hw S => by
        let S' : Finset (Σ i : Fin (N + 1), Loc i) := S.map e.symm.toEmbedding
        have hsub : ∀ Φ : Finset (Σ i : Fin (N + 1), Loc i),
            S ⊆ Φ.map e.toEmbedding ↔ S' ⊆ Φ := fun Φ => by
          constructor
          · intro h x hx
            obtain ⟨y, hy, rfl⟩ := mem_map.mp hx
            obtain ⟨x', hx', heq⟩ := mem_map.mp (h hy)
            have : e.symm y = x' := by rw [← heq]; exact e.symm_apply_apply x'
            change e.symm y ∈ Φ
            rwa [this]
          · intro h y hy
            exact mem_map.mpr ⟨e.symm y, h (mem_map.mpr ⟨y, hy, rfl⟩), e.apply_symm_apply y⟩
        have hEq : ∑ Φ with false = false ∧ S ⊆ Φ.map e.toEmbedding, w Φ =
            ∑ Φ with S' ⊆ Φ, w Φ := by
          congr 1; ext Φ; simp [hsub Φ]
        rw [hEq]
        have hbound := hw.sum_superset_le S'
        have hprod : ∏ x ∈ S', p x.1 x.2 = ∏ y ∈ S, Sum.elim (p 0) (fun z => p z.1.succ z.2) y := by
          rw [prod_map]
          refine prod_congr rfl fun y _ => ?_
          rcases y with a | ⟨j, a⟩ <;> rfl
        rwa [hprod] at hbound }

private def sigmaFinSucc_piUnsplit {N : ℕ} {Loc : Fin (N + 1) → Type*}
    [∀ i, Fintype (Loc i)] [∀ i, DecidableEq (Loc i)]
    {Sem : Fin (N + 1) → Type*} {SemOut : Type*}
    (combine : (∀ i, Sem i) → SemOut)
    (C : ∀ i, IncompleteCircuit (Loc i) (Sem i))
    (q : ∀ i, Loc i → ℝ) :
    DeltaReduction
      ((C 0).compose (fun s0 sTail => combine (Fin.cons s0 sTail))
        (IncompleteCircuit.piCompose id fun j : Fin N => C j.succ))
      (IncompleteCircuit.piCompose combine C)
      (Sum.elim (q 0) fun y => q y.1.succ y.2)
      (fun x => q x.1 x.2) 0 := by
  let e := sigmaFinSuccEquiv Loc
  refine
    { flag := fun _ => false
      mapPath := fun Ψ => Ψ.map e.symm.toEmbedding
      sim := fun {Ψ} _ ⟨r0, rTail⟩ => by
        have h0 : filterSigma (Ψ.map e.symm.toEmbedding) 0 = filterInl Ψ :=
          filterSigma_map_sigmaFinSuccEquiv_symm_zero Ψ
        have hS : ∀ j : Fin N,
            filterSigma (Ψ.map e.symm.toEmbedding) j.succ = filterSigma (filterInr Ψ) j :=
          filterSigma_map_sigmaFinSuccEquiv_symm_succ Ψ
        let rOut : ∀ i : Fin (N + 1), (C i).Real (filterSigma (Ψ.map e.symm.toEmbedding) i) :=
          Fin.cases (motive := fun i => (C i).Real (filterSigma (Ψ.map e.symm.toEmbedding) i))
            (h0.symm ▸ r0) (fun j => (hS j).symm ▸ rTail j)
        refine ⟨rOut, ?_⟩
        change combine (fun i => (C i).sem (rOut i)) =
          combine (Fin.cons ((C 0).sem r0) (fun j => (C j.succ).sem (rTail j)))
        congr 1; funext i
        refine Fin.cases ?_ ?_ i
        · simp [rOut, (C 0).sem_cast]
        · intro j; simp [rOut, (C j.succ).sem_cast]
      flag_le := fun _ => by simp
      superset_le := fun {w} hw S => by
        let S' : Finset (Loc 0 ⊕ Σ j : Fin N, Loc j.succ) := S.map e.toEmbedding
        have hsub : ∀ Ψ : Finset (Loc 0 ⊕ Σ j : Fin N, Loc j.succ),
            S ⊆ Ψ.map e.symm.toEmbedding ↔ S' ⊆ Ψ := fun Ψ => by
          constructor
          · intro h y hy
            obtain ⟨x, hx, rfl⟩ := mem_map.mp hy
            obtain ⟨y', hy', heq⟩ := mem_map.mp (h hx)
            have : e x = y' := by rw [← heq]; exact e.apply_symm_apply y'
            change e x ∈ Ψ
            rwa [this]
          · intro h x hx
            exact mem_map.mpr ⟨e x, h (mem_map.mpr ⟨x, hx, rfl⟩), e.symm_apply_apply x⟩
        have hEq : ∑ Ψ with false = false ∧ S ⊆ Ψ.map e.symm.toEmbedding, w Ψ =
            ∑ Ψ with S' ⊆ Ψ, w Ψ := by
          congr 1; ext Ψ; simp [hsub Ψ]
        rw [hEq]
        have hbound := hw.sum_superset_le S'
        have hprod : ∏ y ∈ S', Sum.elim (q 0) (fun z => q z.1.succ z.2) y =
            ∏ x ∈ S, q x.1 x.2 := by
          rw [prod_map]
          refine prod_congr rfl fun x _ => ?_
          rcases x with ⟨i, a⟩
          refine Fin.cases ?_ ?_ i a
          · intro a; rfl
          · intro j a; rfl
        rwa [hprod] at hbound }

private noncomputable def piReduceId : ∀ {N : ℕ}
    {Loc : Fin N → Type*} [∀ i, Fintype (Loc i)] [∀ i, DecidableEq (Loc i)]
    {Loc' : Fin N → Type*} [∀ i, Fintype (Loc' i)] [∀ i, DecidableEq (Loc' i)]
    {Sem : Fin N → Type*}
    {C : ∀ i, IncompleteCircuit (Loc i) (Sem i)}
    {C' : ∀ i, IncompleteCircuit (Loc' i) (Sem i)}
    {p : ∀ i, Loc i → ℝ} {q : ∀ i, Loc' i → ℝ} {δ : Fin N → ℝ},
    (∀ i, DeltaReduction (C i) (C' i) (p i) (q i) (δ i)) →
    DeltaReduction (IncompleteCircuit.piCompose id C)
      (IncompleteCircuit.piCompose id C')
      (fun x => p x.1 x.2) (fun x => q x.1 x.2) (∑ i : Fin N, δ i)
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _ =>
      { flag := fun _ => false
        mapPath := fun _ => ∅
        sim := fun _ _ => ⟨fun i => i.elim0, by funext i; exact i.elim0⟩
        flag_le := fun _ => by simp
        superset_le := fun {w} hw S => by
          have hS : S = ∅ := eq_empty_of_isEmpty S
          subst hS
          rw [prod_empty, ← hw.sum_eq_one]
          exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => hw.nonneg _ }
  | N + 1, _, _, _, _, _, _, _, C, C', p, q, δ, R => by
      have hL := sigmaFinSucc_piSplit id C p
      have hTail := piReduceId (N := N) (fun j : Fin N => R j.succ)
      have hMid := (R 0).parallel (fun s0 sTail => Fin.cons s0 sTail) hTail
      have hR := sigmaFinSucc_piUnsplit id C' q
      have hTot := (hL.trans hMid).trans hR
      have hsum : (0 + (δ 0 + ∑ j : Fin N, δ j.succ)) + 0 = ∑ i : Fin (N + 1), δ i := by
        rw [zero_add, add_zero, Fin.sum_univ_succ]
      exact hsum ▸ hTot

/-- **Simultaneous `N`-block partial reduction** (iterated TKY Lemmas 14–15):
if each of `N` disjoint incomplete circuits `(C i, p i)` is `(δ i)`-reducible to `(C' i, q i)`,
then their `N`-block composition `IncompleteCircuit.piCompose combine C` on `Σ i : Fin N, Loc i`
is `(∑ i : Fin N, δ i)`-reducible to `IncompleteCircuit.piCompose combine C'` under *arbitrarily
correlated* joint local stochastic noise across all `N` blocks. -/
noncomputable def DeltaReduction.piReduce {N : ℕ}
    {Loc : Fin N → Type*} [∀ i, Fintype (Loc i)] [∀ i, DecidableEq (Loc i)]
    {Loc' : Fin N → Type*} [∀ i, Fintype (Loc' i)] [∀ i, DecidableEq (Loc' i)]
    {Sem : Fin N → Type*} {SemOut : Type*}
    (combine : (∀ i, Sem i) → SemOut)
    {C : ∀ i, IncompleteCircuit (Loc i) (Sem i)}
    {C' : ∀ i, IncompleteCircuit (Loc' i) (Sem i)}
    {p : ∀ i, Loc i → ℝ} {q : ∀ i, Loc' i → ℝ} {δ : Fin N → ℝ}
    (R : ∀ i, DeltaReduction (C i) (C' i) (p i) (q i) (δ i)) :
    DeltaReduction (IncompleteCircuit.piCompose combine C)
      (IncompleteCircuit.piCompose combine C')
      (fun x => p x.1 x.2) (fun x => q x.1 x.2) (∑ i : Fin N, δ i) :=
  let R₀ := piReduceId R
  { flag := R₀.flag
    mapPath := R₀.mapPath
    sim := fun h r =>
      let ⟨r', hr'⟩ := R₀.sim h r
      ⟨r', congrArg combine hr'⟩
    flag_le := R₀.flag_le
    superset_le := R₀.superset_le }

/-- `DeltaReduces` form of simultaneous `N`-block partial reduction under arbitrarily correlated
joint noise across all `N` blocks. -/
theorem DeltaReduces.piReduce {N : ℕ}
    {Loc : Fin N → Type*} [∀ i, Fintype (Loc i)] [∀ i, DecidableEq (Loc i)]
    {Loc' : Fin N → Type*} [∀ i, Fintype (Loc' i)] [∀ i, DecidableEq (Loc' i)]
    {Sem : Fin N → Type*} {SemOut : Type*}
    (combine : (∀ i, Sem i) → SemOut)
    {C : ∀ i, IncompleteCircuit (Loc i) (Sem i)}
    {C' : ∀ i, IncompleteCircuit (Loc' i) (Sem i)}
    {p : ∀ i, Loc i → ℝ} {q : ∀ i, Loc' i → ℝ} {δ : Fin N → ℝ}
    (h : ∀ i, DeltaReduces (C i) (C' i) (p i) (q i) (δ i)) :
    DeltaReduces (IncompleteCircuit.piCompose combine C)
      (IncompleteCircuit.piCompose combine C')
      (fun x => p x.1 x.2) (fun x => q x.1 x.2) (∑ i : Fin N, δ i) := by
  classical
  exact ⟨DeltaReduction.piReduce combine fun i => (h i).some⟩

/-- Embedding a simultaneous `N`-block partial reduction inside an arbitrary disjoint surrounding
circuit `C₀` under arbitrarily correlated joint noise across all `N` blocks and `C₀`. -/
theorem DeltaReduces.piReduce_extend {N : ℕ}
    {Loc : Fin N → Type*} [∀ i, Fintype (Loc i)] [∀ i, DecidableEq (Loc i)]
    {Loc' : Fin N → Type*} [∀ i, Fintype (Loc' i)] [∀ i, DecidableEq (Loc' i)]
    {Loc₀ : Type*} [Fintype Loc₀] [DecidableEq Loc₀]
    {Sem : Fin N → Type*} {SemMid Sem₀ SemOut : Type*}
    (combineBlocks : (∀ i, Sem i) → SemMid) (combineOuter : SemMid → Sem₀ → SemOut)
    {C : ∀ i, IncompleteCircuit (Loc i) (Sem i)}
    {C' : ∀ i, IncompleteCircuit (Loc' i) (Sem i)}
    (C₀ : IncompleteCircuit Loc₀ Sem₀)
    {p : ∀ i, Loc i → ℝ} {q : ∀ i, Loc' i → ℝ} (p₀ : Loc₀ → ℝ) {δ : Fin N → ℝ}
    (h : ∀ i, DeltaReduces (C i) (C' i) (p i) (q i) (δ i)) :
    DeltaReduces ((IncompleteCircuit.piCompose combineBlocks C).compose combineOuter C₀)
      ((IncompleteCircuit.piCompose combineBlocks C').compose combineOuter C₀)
      (Sum.elim (fun x => p x.1 x.2) p₀) (Sum.elim (fun x => q x.1 x.2) p₀)
      (∑ i : Fin N, δ i) :=
  (DeltaReduces.piReduce combineBlocks h).extend combineOuter C₀ p₀

end PiCompose

/-! ### Part 2: Peierls cluster-halving decoders as unconditional `δ`-reductions (`U12 → U16`) -/

namespace Decoder

/-- Peierls logical-failure upper bound `(n / (e Δ)) (2 e Δ √p)^d / (1 - 2 e Δ √p)` for a
cluster-halving decoder on `n` fault coordinates, max adjacency degree `≤ Δ`, and distance `≥ d`
(Gottesman `1310.2984v3`, Theorem 3). -/
noncomputable def peierlsFailRate (n Δ d : ℕ) (p : ℝ) : ℝ :=
  (n : ℝ) / (Real.exp 1 * (Δ : ℝ)) *
    (2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p) ^ d /
    (1 - 2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p)

/-- Unconditional residual per-coordinate rate `max 1 (1 / (e (1 - 2 e Δ √p))) * (2 e √p)` for a
cluster-halving decoder in the TKY `δ`-reducibility framework—carrying **no `(1 - ε)⁻¹`
conditioning blowup** and requiring **no `ε < 1` hypothesis**. -/
noncomputable def peierlsResRate (Δ : ℕ) (p : ℝ) : ℝ :=
  max 1 (1 / (Real.exp 1 * (1 - 2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p))) *
    (2 * Real.exp 1 * Real.sqrt p)

/-- Whenever `2 e Δ √p ≤ 1 / 2`, the factor `1 / (e (1 - 2 e Δ √p))` is at most `2 / e < 1`, so
`peierlsResRate Δ p` simplifies identically to `2 e √p`. -/
theorem peierlsResRate_eq_two_exp_sqrt {Δ : ℕ} {p : ℝ}
    (hr : 2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p ≤ 1 / 2) :
    peierlsResRate Δ p = 2 * Real.exp 1 * Real.sqrt p := by
  unfold peierlsResRate
  have he : (2 : ℝ) < Real.exp 1 := by
    have h := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
    linarith
  have h1r : (1 / 2 : ℝ) ≤ 1 - 2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p := by linarith
  have hden : 1 ≤ Real.exp 1 * (1 - 2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p) := by nlinarith
  have hfrac : 1 / (Real.exp 1 * (1 - 2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p)) ≤ 1 := by
    rw [div_le_one (by linarith)]
    exact hden
  rw [max_eq_left hfrac, one_mul]

/-- Explicit threshold meeting Gottesman Theorem 3's target residual rate `p₀ / 3`:
whenever `2 e Δ √p ≤ 1 / 2` and `p ≤ (p₀ / (6 e))²` (with `0 ≤ p₀`),
`peierlsResRate Δ p ≤ p₀ / 3`. -/
theorem peierlsResRate_le_div_three {Δ : ℕ} {p p₀ : ℝ} (hp₀ : 0 ≤ p₀)
    (hr : 2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p ≤ 1 / 2)
    (hp : p ≤ (p₀ / (6 * Real.exp 1)) ^ 2) :
    peierlsResRate Δ p ≤ p₀ / 3 := by
  rw [peierlsResRate_eq_two_exp_sqrt hr]
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have hbase : 0 ≤ p₀ / (6 * Real.exp 1) := by positivity
  have hsqrt : Real.sqrt p ≤ p₀ / (6 * Real.exp 1) := by
    calc Real.sqrt p ≤ Real.sqrt ((p₀ / (6 * Real.exp 1)) ^ 2) := Real.sqrt_le_sqrt hp
      _ = p₀ / (6 * Real.exp 1) := Real.sqrt_sq hbase
  calc 2 * Real.exp 1 * Real.sqrt p
      ≤ 2 * Real.exp 1 * (p₀ / (6 * Real.exp 1)) :=
        mul_le_mul_of_nonneg_left hsqrt (by positivity)
    _ = p₀ / 3 := by field_simp [he.ne']; ring

section Bridge

variable {Con Obs ι Sem : Type*} [Fintype Con] [Fintype Obs] [Fintype ι] [DecidableEq ι]
variable {P : DistProblem Con Obs ι}

/-- **Gottesman Theorem 3 + TKY `δ`-reducibility (`U12 → U16`)**:
any cluster-halving decoder `dec` on a binary distance problem `P = (H, L)` of max adjacency
degree `≤ Δ ≥ 1` and distance `≥ d ≥ 1` induces an unconditional `DeltaReduction` at physical
rate `p` (`2 e Δ √p < 1`) with failure bound `peierlsFailRate |ι| Δ d p` and output residual
rate `peierlsResRate Δ p`—requiring **no `ε < 1` hypothesis** and incurring **no `(1 - ε)⁻¹`
conditioning blowup**. -/
noncomputable def IsClusterHalving.toDeltaReduction {dec : Decoder P} (hdec : dec.IsClusterHalving)
    {Δ d : ℕ} (hΔ : ∀ v, (P.adjGraph.neighborFinset v).card ≤ Δ) (hΔ1 : 1 ≤ Δ)
    (hd : P.DistGE d) (hd1 : 1 ≤ d) {p : ℝ}
    (hr : 2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p < 1)
    {C C' : IncompleteCircuit ι Sem}
    (hsim : ∀ {Φ : Finset ι}, P.L *ᵥ dec.residualOfSet Φ = 0 → ∀ r : C.Real Φ,
      ∃ r' : C'.Real (F2.support (dec.residualOfSet Φ)), C'.sem r' = C.sem r) :
    DeltaReduction C C' (fun _ => p) (fun _ => peierlsResRate Δ p)
      (peierlsFailRate (Fintype.card ι) Δ d p) := by
  classical
  refine
    { flag := fun Φ => decide (P.L *ᵥ dec.residualOfSet Φ ≠ 0)
      mapPath := fun Φ => F2.support (dec.residualOfSet Φ)
      sim := fun {Φ} hflag r => hsim (of_not_not (of_decide_eq_false hflag)) r
      flag_le := fun {w} hw => by
        have hEq : (univ.filter fun Φ : Finset ι =>
              decide (P.L *ᵥ dec.residualOfSet Φ ≠ 0) = true) =
            univ.filter fun Φ : Finset ι => P.L *ᵥ dec.residualOfSet Φ ≠ 0 := by
          ext Φ; simp
        rw [hEq]
        exact hdec.prob_logicalFail_le hΔ hΔ1 hd hd1 hw hr
      superset_le := fun {w} hw T => ?_ }
  rw [prod_const]
  rcases T.eq_empty_or_nonempty with rfl | hT
  · rw [card_empty, pow_zero, ← hw.sum_eq_one]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => hw.nonneg _
  · have h1r : 0 < 1 - 2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p := by linarith
    have hdrop : ∑ Φ with decide (P.L *ᵥ dec.residualOfSet Φ ≠ 0) = false ∧
          T ⊆ F2.support (dec.residualOfSet Φ), w Φ ≤
        ∑ Φ with T ⊆ F2.support (dec.residualOfSet Φ), w Φ :=
      sum_le_sum_of_subset_of_nonneg
        (fun Φ hΦ => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hΦ).2.2⟩)
        (fun _ _ _ => hw.nonneg _)
    refine (hdrop.trans (hdec.prob_subset_residual_le hΔ hΔ1 hw hr T hT)).trans ?_
    set c : ℝ := max 1 (1 / (Real.exp 1 * (1 - 2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p)))
    have hc1 : 1 ≤ c := le_max_left _ _
    have hc_ge : 1 / (Real.exp 1 * (1 - 2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p)) ≤ c :=
      le_max_right _ _
    have hexp_eq : Real.exp ((T.card : ℝ) - 1) = (Real.exp 1) ^ T.card / Real.exp 1 := by
      rw [Real.exp_sub, ← Real.exp_natCast_mul, mul_one]
    have hrew : Real.exp ((T.card : ℝ) - 1) * (2 * Real.sqrt p) ^ T.card /
          (1 - 2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p) =
        (1 / (Real.exp 1 * (1 - 2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p))) *
          (2 * Real.exp 1 * Real.sqrt p) ^ T.card := by
      rw [hexp_eq]
      have hmul : (Real.exp 1) ^ T.card * (2 * Real.sqrt p) ^ T.card =
          (2 * Real.exp 1 * Real.sqrt p) ^ T.card := by
        rw [← mul_pow]; congr 1; ring
      have he : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
      rw [div_mul_eq_mul_div, hmul]
      field_simp [he, h1r.ne']
    rw [hrew, peierlsResRate, mul_pow c]
    have hc_pow : c ≤ c ^ T.card := le_self_pow₀ hc1 hT.card_pos.ne'
    have hbase : 0 ≤ (2 * Real.exp 1 * Real.sqrt p) ^ T.card := by positivity
    exact mul_le_mul_of_nonneg_right (hc_ge.trans hc_pow) hbase

/-- `DeltaReduces` form of `IsClusterHalving.toDeltaReduction`. -/
theorem IsClusterHalving.deltaReduces {dec : Decoder P} (hdec : dec.IsClusterHalving)
    {Δ d : ℕ} (hΔ : ∀ v, (P.adjGraph.neighborFinset v).card ≤ Δ) (hΔ1 : 1 ≤ Δ)
    (hd : P.DistGE d) (hd1 : 1 ≤ d) {p : ℝ}
    (hr : 2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p < 1)
    {C C' : IncompleteCircuit ι Sem}
    (hsim : ∀ {Φ : Finset ι}, P.L *ᵥ dec.residualOfSet Φ = 0 → ∀ r : C.Real Φ,
      ∃ r' : C'.Real (F2.support (dec.residualOfSet Φ)), C'.sem r' = C.sem r) :
    DeltaReduces C C' (fun _ => p) (fun _ => peierlsResRate Δ p)
      (peierlsFailRate (Fintype.card ι) Δ d p) :=
  ⟨hdec.toDeltaReduction hΔ hΔ1 hd hd1 hr hsim⟩

/-- Minimum-weight specialization of `IsClusterHalving.deltaReduces`. -/
theorem IsMinWeight.deltaReduces {dec : Decoder P} (hmin : dec.IsMinWeight)
    {Δ d : ℕ} (hΔ : ∀ v, (P.adjGraph.neighborFinset v).card ≤ Δ) (hΔ1 : 1 ≤ Δ)
    (hd : P.DistGE d) (hd1 : 1 ≤ d) {p : ℝ}
    (hr : 2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p < 1)
    {C C' : IncompleteCircuit ι Sem}
    (hsim : ∀ {Φ : Finset ι}, P.L *ᵥ dec.residualOfSet Φ = 0 → ∀ r : C.Real Φ,
      ∃ r' : C'.Real (F2.support (dec.residualOfSet Φ)), C'.sem r' = C.sem r) :
    DeltaReduces C C' (fun _ => p) (fun _ => peierlsResRate Δ p)
      (peierlsFailRate (Fintype.card ι) Δ d p) :=
  hmin.isClusterHalving.deltaReduces hΔ hΔ1 hd hd1 hr hsim

/-- Clean `2 e √p` residual rate whenever `2 e Δ √p ≤ 1 / 2`. -/
theorem IsClusterHalving.deltaReduces_two_exp_sqrt {dec : Decoder P} (hdec : dec.IsClusterHalving)
    {Δ d : ℕ} (hΔ : ∀ v, (P.adjGraph.neighborFinset v).card ≤ Δ) (hΔ1 : 1 ≤ Δ)
    (hd : P.DistGE d) (hd1 : 1 ≤ d) {p : ℝ}
    (hr : 2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p ≤ 1 / 2)
    {C C' : IncompleteCircuit ι Sem}
    (hsim : ∀ {Φ : Finset ι}, P.L *ᵥ dec.residualOfSet Φ = 0 → ∀ r : C.Real Φ,
      ∃ r' : C'.Real (F2.support (dec.residualOfSet Φ)), C'.sem r' = C.sem r) :
    DeltaReduces C C' (fun _ => p) (fun _ => 2 * Real.exp 1 * Real.sqrt p)
      (peierlsFailRate (Fintype.card ι) Δ d p) := by
  have h := hdec.deltaReduces hΔ hΔ1 hd hd1 (lt_of_le_of_lt hr (by norm_num)) hsim
  simpa only [peierlsResRate_eq_two_exp_sqrt hr] using h

/-- Gottesman Theorem 3 target rate `p₀ / 3` under `2 e Δ √p ≤ 1 / 2` and
`p ≤ (p₀ / (6 e))²`. -/
theorem IsClusterHalving.deltaReduces_div_three {dec : Decoder P} (hdec : dec.IsClusterHalving)
    {Δ d : ℕ} (hΔ : ∀ v, (P.adjGraph.neighborFinset v).card ≤ Δ) (hΔ1 : 1 ≤ Δ)
    (hd : P.DistGE d) (hd1 : 1 ≤ d) {p p₀ : ℝ} (hp₀ : 0 ≤ p₀)
    (hr : 2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p ≤ 1 / 2)
    (hp : p ≤ (p₀ / (6 * Real.exp 1)) ^ 2)
    {C C' : IncompleteCircuit ι Sem}
    (hsim : ∀ {Φ : Finset ι}, P.L *ᵥ dec.residualOfSet Φ = 0 → ∀ r : C.Real Φ,
      ∃ r' : C'.Real (F2.support (dec.residualOfSet Φ)), C'.sem r' = C.sem r) :
    DeltaReduces C C' (fun _ => p) (fun _ => p₀ / 3)
      (peierlsFailRate (Fintype.card ι) Δ d p) :=
  (hdec.deltaReduces hΔ hΔ1 hd hd1 (lt_of_le_of_lt hr (by norm_num)) hsim).mono
    (fun _ => le_rfl) (fun _ => peierlsResRate_le_div_three hp₀ hr hp) le_rfl

/-- **Correlated contextual extension of Gottesman Theorem 3** (combining `PeierlsResidual` with
TKY Lemma 15): embedding a cluster-halving decoded block inside *any* disjoint surrounding circuit
`C₀` preserves `δ`-reducibility under *arbitrarily correlated* joint local stochastic noise on
`ι ⊕ Loc₀`, with zero conditioning blowup and exact rate `peierlsResRate Δ p`. -/
theorem IsClusterHalving.extend_deltaReduces {Loc₀ Sem₀ SemOut : Type*}
    [Fintype Loc₀] [DecidableEq Loc₀]
    {dec : Decoder P} (hdec : dec.IsClusterHalving)
    {Δ d : ℕ} (hΔ : ∀ v, (P.adjGraph.neighborFinset v).card ≤ Δ) (hΔ1 : 1 ≤ Δ)
    (hd : P.DistGE d) (hd1 : 1 ≤ d) {p : ℝ}
    (hr : 2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p < 1)
    {C C' : IncompleteCircuit ι Sem}
    (hsim : ∀ {Φ : Finset ι}, P.L *ᵥ dec.residualOfSet Φ = 0 → ∀ r : C.Real Φ,
      ∃ r' : C'.Real (F2.support (dec.residualOfSet Φ)), C'.sem r' = C.sem r)
    (combine : Sem → Sem₀ → SemOut) (C₀ : IncompleteCircuit Loc₀ Sem₀) (p₀ : Loc₀ → ℝ) :
    DeltaReduces (C.compose combine C₀) (C'.compose combine C₀)
      (Sum.elim (fun _ => p) p₀) (Sum.elim (fun _ => peierlsResRate Δ p) p₀)
      (peierlsFailRate (Fintype.card ι) Δ d p) :=
  (hdec.deltaReduces hΔ hΔ1 hd hd1 hr hsim).extend combine C₀ p₀

/-- **Simultaneous `N`-block correlated Peierls `δ`-reduction**:
given `N` disjoint binary distance problems `P i` with cluster-halving decoders `dec i`
(`i : Fin N`), all `N` blocks reduce simultaneously under *arbitrarily correlated* joint local
stochastic noise across `Σ i : Fin N, ι i` with total failure bound
`∑ i : Fin N, peierlsFailRate |ι i| (Δ i) (d i) (p i)` and output residual rates
`peierlsResRate (Δ i) (p i)`. -/
theorem IsClusterHalving.piReduce_deltaReduces {N : ℕ}
    {ConB ObsB ιB SemB : Fin N → Type*} {SemOut : Type*}
    [∀ i, Fintype (ConB i)] [∀ i, Fintype (ObsB i)]
    [∀ i, Fintype (ιB i)] [∀ i, DecidableEq (ιB i)]
    {PB : ∀ i, DistProblem (ConB i) (ObsB i) (ιB i)}
    {dec : ∀ i, Decoder (PB i)} (hdec : ∀ i, (dec i).IsClusterHalving)
    {Δ d : Fin N → ℕ} (hΔ : ∀ i v, ((PB i).adjGraph.neighborFinset v).card ≤ Δ i)
    (hΔ1 : ∀ i, 1 ≤ Δ i) (hd : ∀ i, (PB i).DistGE (d i)) (hd1 : ∀ i, 1 ≤ d i)
    {p : Fin N → ℝ} (hr : ∀ i, 2 * Real.exp 1 * (Δ i : ℝ) * Real.sqrt (p i) < 1)
    {C C' : ∀ i, IncompleteCircuit (ιB i) (SemB i)}
    (combine : (∀ i, SemB i) → SemOut)
    (hsim : ∀ i {Φ : Finset (ιB i)}, (PB i).L *ᵥ (dec i).residualOfSet Φ = 0 →
      ∀ r : (C i).Real Φ,
        ∃ r' : (C' i).Real (F2.support ((dec i).residualOfSet Φ)), (C' i).sem r' = (C i).sem r) :
    DeltaReduces (IncompleteCircuit.piCompose combine C)
      (IncompleteCircuit.piCompose combine C')
      (fun x => p x.1) (fun x => peierlsResRate (Δ x.1) (p x.1))
      (∑ i : Fin N, peierlsFailRate (Fintype.card (ιB i)) (Δ i) (d i) (p i)) :=
  DeltaReduces.piReduce combine fun i =>
    (hdec i).deltaReduces (hΔ i) (hΔ1 i) (hd i) (hd1 i) (hr i) (hsim i)

end Bridge

end Decoder

namespace CSSCode

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **`(r, c)`-LDPC CSS `X`-sector residual `δ`-reduction** (Gottesman Theorem 3 + TKY):
unconditional `DeltaReduction` with failure `peierlsFailRate |ι| ((r - 1) * c) d p` and
residual rate `peierlsResRate ((r - 1) * c) p`. -/
noncomputable def xResidual_toDeltaReduction {ρZ Sem : Type*} [Fintype ρZ] (C : CSSCode ι)
    {HZ : Matrix ρZ ι F2} (hZ : LinearCode.ofGenerator HZ = C.C_Z)
    {dec : Decoder (C.xDistProblem HZ)} (hdec : dec.IsClusterHalving) {r c d : ℕ}
    (hrow : ∀ k, hammingNorm (HZ.row k) ≤ r) (hcol : ∀ i, hammingNorm (HZ.col i) ≤ c)
    (hrc : 1 ≤ (r - 1) * c) (hd : C.XDistGE d) (hd1 : 1 ≤ d) {p : ℝ}
    (hr : 2 * Real.exp 1 * (((r - 1) * c : ℕ) : ℝ) * Real.sqrt p < 1)
    {Circ Circ' : IncompleteCircuit ι Sem}
    (hsim : ∀ {Φ : Finset ι}, (C.xDistProblem HZ).L *ᵥ dec.residualOfSet Φ = 0 →
      ∀ r : Circ.Real Φ,
        ∃ r' : Circ'.Real (F2.support (dec.residualOfSet Φ)), Circ'.sem r' = Circ.sem r) :
    DeltaReduction Circ Circ' (fun _ => p) (fun _ => Decoder.peierlsResRate ((r - 1) * c) p)
      (Decoder.peierlsFailRate (Fintype.card ι) ((r - 1) * c) d p) :=
  hdec.toDeltaReduction ((C.xDistProblem HZ).degree_adjGraph_le hrow hcol) hrc
    ((C.distGE_xDistProblem_iff hZ d).2 hd) hd1 hr hsim

/-- `DeltaReduces` form of `CSSCode.xResidual_toDeltaReduction`. -/
theorem xResidual_deltaReduces {ρZ Sem : Type*} [Fintype ρZ] (C : CSSCode ι)
    {HZ : Matrix ρZ ι F2} (hZ : LinearCode.ofGenerator HZ = C.C_Z)
    {dec : Decoder (C.xDistProblem HZ)} (hdec : dec.IsClusterHalving) {r c d : ℕ}
    (hrow : ∀ k, hammingNorm (HZ.row k) ≤ r) (hcol : ∀ i, hammingNorm (HZ.col i) ≤ c)
    (hrc : 1 ≤ (r - 1) * c) (hd : C.XDistGE d) (hd1 : 1 ≤ d) {p : ℝ}
    (hr : 2 * Real.exp 1 * (((r - 1) * c : ℕ) : ℝ) * Real.sqrt p < 1)
    {Circ Circ' : IncompleteCircuit ι Sem}
    (hsim : ∀ {Φ : Finset ι}, (C.xDistProblem HZ).L *ᵥ dec.residualOfSet Φ = 0 →
      ∀ r : Circ.Real Φ,
        ∃ r' : Circ'.Real (F2.support (dec.residualOfSet Φ)), Circ'.sem r' = Circ.sem r) :
    DeltaReduces Circ Circ' (fun _ => p) (fun _ => Decoder.peierlsResRate ((r - 1) * c) p)
      (Decoder.peierlsFailRate (Fintype.card ι) ((r - 1) * c) d p) :=
  ⟨C.xResidual_toDeltaReduction hZ hdec hrow hcol hrc hd hd1 hr hsim⟩

/-- Correlated contextual extension of `(r, c)`-LDPC CSS `X`-sector residual `δ`-reduction into
any disjoint surrounding circuit `C₀`. -/
theorem xResidual_extend_deltaReduces {ρZ Loc₀ Sem Sem₀ SemOut : Type*} [Fintype ρZ]
    [Fintype Loc₀] [DecidableEq Loc₀] (C : CSSCode ι)
    {HZ : Matrix ρZ ι F2} (hZ : LinearCode.ofGenerator HZ = C.C_Z)
    {dec : Decoder (C.xDistProblem HZ)} (hdec : dec.IsClusterHalving) {r c d : ℕ}
    (hrow : ∀ k, hammingNorm (HZ.row k) ≤ r) (hcol : ∀ i, hammingNorm (HZ.col i) ≤ c)
    (hrc : 1 ≤ (r - 1) * c) (hd : C.XDistGE d) (hd1 : 1 ≤ d) {p : ℝ}
    (hr : 2 * Real.exp 1 * (((r - 1) * c : ℕ) : ℝ) * Real.sqrt p < 1)
    {Circ Circ' : IncompleteCircuit ι Sem}
    (hsim : ∀ {Φ : Finset ι}, (C.xDistProblem HZ).L *ᵥ dec.residualOfSet Φ = 0 →
      ∀ r : Circ.Real Φ,
        ∃ r' : Circ'.Real (F2.support (dec.residualOfSet Φ)), Circ'.sem r' = Circ.sem r)
    (combine : Sem → Sem₀ → SemOut) (C₀ : IncompleteCircuit Loc₀ Sem₀) (p₀ : Loc₀ → ℝ) :
    DeltaReduces (Circ.compose combine C₀) (Circ'.compose combine C₀)
      (Sum.elim (fun _ => p) p₀) (Sum.elim (fun _ => Decoder.peierlsResRate ((r - 1) * c) p) p₀)
      (Decoder.peierlsFailRate (Fintype.card ι) ((r - 1) * c) d p) :=
  (C.xResidual_deltaReduces hZ hdec hrow hcol hrc hd hd1 hr hsim).extend combine C₀ p₀

/-- **`(r, c)`-LDPC CSS `Z`-sector residual `δ`-reduction** (dual of
`xResidual_toDeltaReduction`). -/
noncomputable def zResidual_toDeltaReduction {ρX Sem : Type*} [Fintype ρX] (C : CSSCode ι)
    {HX : Matrix ρX ι F2} (hX : LinearCode.ofGenerator HX = C.C_X)
    {dec : Decoder (C.zDistProblem HX)} (hdec : dec.IsClusterHalving) {r c d : ℕ}
    (hrow : ∀ k, hammingNorm (HX.row k) ≤ r) (hcol : ∀ i, hammingNorm (HX.col i) ≤ c)
    (hrc : 1 ≤ (r - 1) * c) (hd : C.ZDistGE d) (hd1 : 1 ≤ d) {p : ℝ}
    (hr : 2 * Real.exp 1 * (((r - 1) * c : ℕ) : ℝ) * Real.sqrt p < 1)
    {Circ Circ' : IncompleteCircuit ι Sem}
    (hsim : ∀ {Φ : Finset ι}, (C.zDistProblem HX).L *ᵥ dec.residualOfSet Φ = 0 →
      ∀ r : Circ.Real Φ,
        ∃ r' : Circ'.Real (F2.support (dec.residualOfSet Φ)), Circ'.sem r' = Circ.sem r) :
    DeltaReduction Circ Circ' (fun _ => p) (fun _ => Decoder.peierlsResRate ((r - 1) * c) p)
      (Decoder.peierlsFailRate (Fintype.card ι) ((r - 1) * c) d p) :=
  C.dual.xResidual_toDeltaReduction hX hdec hrow hcol hrc hd hd1 hr hsim

/-- `DeltaReduces` form of `CSSCode.zResidual_toDeltaReduction`. -/
theorem zResidual_deltaReduces {ρX Sem : Type*} [Fintype ρX] (C : CSSCode ι)
    {HX : Matrix ρX ι F2} (hX : LinearCode.ofGenerator HX = C.C_X)
    {dec : Decoder (C.zDistProblem HX)} (hdec : dec.IsClusterHalving) {r c d : ℕ}
    (hrow : ∀ k, hammingNorm (HX.row k) ≤ r) (hcol : ∀ i, hammingNorm (HX.col i) ≤ c)
    (hrc : 1 ≤ (r - 1) * c) (hd : C.ZDistGE d) (hd1 : 1 ≤ d) {p : ℝ}
    (hr : 2 * Real.exp 1 * (((r - 1) * c : ℕ) : ℝ) * Real.sqrt p < 1)
    {Circ Circ' : IncompleteCircuit ι Sem}
    (hsim : ∀ {Φ : Finset ι}, (C.zDistProblem HX).L *ᵥ dec.residualOfSet Φ = 0 →
      ∀ r : Circ.Real Φ,
        ∃ r' : Circ'.Real (F2.support (dec.residualOfSet Φ)), Circ'.sem r' = Circ.sem r) :
    DeltaReduces Circ Circ' (fun _ => p) (fun _ => Decoder.peierlsResRate ((r - 1) * c) p)
      (Decoder.peierlsFailRate (Fintype.card ι) ((r - 1) * c) d p) :=
  ⟨C.zResidual_toDeltaReduction hX hdec hrow hcol hrc hd hd1 hr hsim⟩

/-- Correlated contextual extension of `(r, c)`-LDPC CSS `Z`-sector residual `δ`-reduction into
any disjoint surrounding circuit `C₀`. -/
theorem zResidual_extend_deltaReduces {ρX Loc₀ Sem Sem₀ SemOut : Type*} [Fintype ρX]
    [Fintype Loc₀] [DecidableEq Loc₀] (C : CSSCode ι)
    {HX : Matrix ρX ι F2} (hX : LinearCode.ofGenerator HX = C.C_X)
    {dec : Decoder (C.zDistProblem HX)} (hdec : dec.IsClusterHalving) {r c d : ℕ}
    (hrow : ∀ k, hammingNorm (HX.row k) ≤ r) (hcol : ∀ i, hammingNorm (HX.col i) ≤ c)
    (hrc : 1 ≤ (r - 1) * c) (hd : C.ZDistGE d) (hd1 : 1 ≤ d) {p : ℝ}
    (hr : 2 * Real.exp 1 * (((r - 1) * c : ℕ) : ℝ) * Real.sqrt p < 1)
    {Circ Circ' : IncompleteCircuit ι Sem}
    (hsim : ∀ {Φ : Finset ι}, (C.zDistProblem HX).L *ᵥ dec.residualOfSet Φ = 0 →
      ∀ r : Circ.Real Φ,
        ∃ r' : Circ'.Real (F2.support (dec.residualOfSet Φ)), Circ'.sem r' = Circ.sem r)
    (combine : Sem → Sem₀ → SemOut) (C₀ : IncompleteCircuit Loc₀ Sem₀) (p₀ : Loc₀ → ℝ) :
    DeltaReduces (Circ.compose combine C₀) (Circ'.compose combine C₀)
      (Sum.elim (fun _ => p) p₀) (Sum.elim (fun _ => Decoder.peierlsResRate ((r - 1) * c) p) p₀)
      (Decoder.peierlsFailRate (Fintype.card ι) ((r - 1) * c) d p) :=
  (C.zResidual_deltaReduces hX hdec hrow hcol hrc hd hd1 hr hsim).extend combine C₀ p₀

/-- **Simultaneous correlated two-sector (`X` and `Z`) `(r, c)`-LDPC CSS `δ`-reduction**:
combining `X`-sector and `Z`-sector cluster-halving decoding via TKY's parallel extension rule
preserves local stochasticity across *arbitrarily correlated* `X`–`Z` joint noise on `ι ⊕ ι`
with total failure bound `δ_X + δ_Z` and explicit `O(√p)` residual rates in both sectors. -/
theorem xzResidual_deltaReduces {ρX ρZ SemX SemZ SemOut : Type*} [Fintype ρX] [Fintype ρZ]
    (C : CSSCode ι)
    {HX : Matrix ρX ι F2} (hX : LinearCode.ofGenerator HX = C.C_X)
    {HZ : Matrix ρZ ι F2} (hZ : LinearCode.ofGenerator HZ = C.C_Z)
    {decX : Decoder (C.xDistProblem HZ)} (hdecX : decX.IsClusterHalving)
    {decZ : Decoder (C.zDistProblem HX)} (hdecZ : decZ.IsClusterHalving)
    {rX cX rZ cZ dX dZ : ℕ}
    (hrowZ : ∀ k, hammingNorm (HZ.row k) ≤ rZ) (hcolZ : ∀ i, hammingNorm (HZ.col i) ≤ cZ)
    (hrcZ : 1 ≤ (rZ - 1) * cZ) (hdX : C.XDistGE dX) (hdX1 : 1 ≤ dX)
    (hrowX : ∀ k, hammingNorm (HX.row k) ≤ rX) (hcolX : ∀ i, hammingNorm (HX.col i) ≤ cX)
    (hrcX : 1 ≤ (rX - 1) * cX) (hdZ : C.ZDistGE dZ) (hdZ1 : 1 ≤ dZ)
    {pX pZ : ℝ}
    (hrX : 2 * Real.exp 1 * (((rZ - 1) * cZ : ℕ) : ℝ) * Real.sqrt pX < 1)
    (hrZ : 2 * Real.exp 1 * (((rX - 1) * cX : ℕ) : ℝ) * Real.sqrt pZ < 1)
    {CircX CircX' : IncompleteCircuit ι SemX} {CircZ CircZ' : IncompleteCircuit ι SemZ}
    (combine : SemX → SemZ → SemOut)
    (hsimX : ∀ {Φ : Finset ι}, (C.xDistProblem HZ).L *ᵥ decX.residualOfSet Φ = 0 →
      ∀ r : CircX.Real Φ,
        ∃ r' : CircX'.Real (F2.support (decX.residualOfSet Φ)), CircX'.sem r' = CircX.sem r)
    (hsimZ : ∀ {Φ : Finset ι}, (C.zDistProblem HX).L *ᵥ decZ.residualOfSet Φ = 0 →
      ∀ r : CircZ.Real Φ,
        ∃ r' : CircZ'.Real (F2.support (decZ.residualOfSet Φ)), CircZ'.sem r' = CircZ.sem r) :
    DeltaReduces (CircX.compose combine CircZ) (CircX'.compose combine CircZ')
      (Sum.elim (fun _ => pX) (fun _ => pZ))
      (Sum.elim (fun _ => Decoder.peierlsResRate ((rZ - 1) * cZ) pX)
        (fun _ => Decoder.peierlsResRate ((rX - 1) * cX) pZ))
      (Decoder.peierlsFailRate (Fintype.card ι) ((rZ - 1) * cZ) dX pX +
        Decoder.peierlsFailRate (Fintype.card ι) ((rX - 1) * cX) dZ pZ) :=
  (C.xResidual_deltaReduces hZ hdecX hrowZ hcolZ hrcZ hdX hdX1 hrX hsimX).parallel combine
    (C.zResidual_deltaReduces hX hdecZ hrowX hcolX hrcX hdZ hdZ1 hrZ hsimZ)

end CSSCode

/-! ### Part 3: Level-dependent `δ`-reducible concatenation chains (`U1`/`U2` → `U16`) -/

namespace DeltaReduces

section LevelDependentChain

variable {LocF : ℕ → Type*} [∀ m, Fintype (LocF m)] [∀ m, DecidableEq (LocF m)]

/-- **Open-circuit level-dependent `δ`-chain**: chaining `L` consecutive `δ_m`-reductions whose
uniform noise rate satisfies the level-dependent recursion `q (m + 1) = c (m + 1) * (q m) ^ r`
yields a `(∑ m ∈ range L, δ m)`-reduction from `C 0` at rate `p₀` to `C L` at rate
`levelRatePow r c p₀ L`. -/
theorem chain_levelRatePow {Sem : Type*} (C : ∀ m, IncompleteCircuit (LocF m) Sem)
    (r : ℕ) (c : ℕ → ℝ) (p₀ : ℝ) (δ : ℕ → ℝ) (L : ℕ)
    (hred : ∀ m < L, DeltaReduces (C m) (C (m + 1))
      (fun _ => levelRatePow r c p₀ m) (fun _ => c (m + 1) * levelRatePow r c p₀ m ^ r) (δ m)) :
    DeltaReduces (C 0) (C L) (fun _ => p₀) (fun _ => levelRatePow r c p₀ L)
      (∑ m ∈ range L, δ m) :=
  DeltaReduces.chain C (fun m _ => levelRatePow r c p₀ m) δ L hred

/-- **Open-circuit exponential-growth `δ`-threshold** (`r = t + 1 ≥ 2`, `c_l ≤ 2^{α l}`):
if each level `m < L` reduces rate `q_m` to `c (m + 1) * q_m ^ r` with failure probability `δ m`
and `0 ≤ c (m + 1) ≤ 2^{α (m + 1)}`, then `(C 0, p₀)` is `(∑ m ∈ range L, δ m)`-reducible to
`(C L, (p₀ / p_th)^{r^L} p_th)` with `p_th = 2^{-α r / (r - 1)²}`. -/
theorem chain_two_rpow_mul_pow {Sem : Type*} {r : ℕ} (hr : 2 ≤ r)
    (C : ∀ m, IncompleteCircuit (LocF m) Sem) {c : ℕ → ℝ} {α p₀ : ℝ}
    (hα : 0 ≤ α) (hp₀ : 0 ≤ p₀) (δ : ℕ → ℝ) (L : ℕ)
    (hc0 : ∀ m < L, 0 ≤ c (m + 1))
    (hc : ∀ m < L, c (m + 1) ≤ (2 : ℝ) ^ (α * (m + 1 : ℕ)))
    (hred : ∀ m < L, DeltaReduces (C m) (C (m + 1))
      (fun _ => levelRatePow r c p₀ m) (fun _ => c (m + 1) * levelRatePow r c p₀ m ^ r) (δ m)) :
    let pth : ℝ := (2 : ℝ) ^ (-(α * (r : ℝ) / ((r : ℝ) - 1) ^ 2))
    DeltaReduces (C 0) (C L) (fun _ => p₀) (fun _ => (p₀ / pth) ^ r ^ L * pth)
      (∑ m ∈ range L, δ m) :=
  (DeltaReduces.chain_levelRatePow C r c p₀ δ L hred).mono
    (fun _ => le_rfl)
    (fun _ => le_threshold_of_rec_pow_le_two_rpow_mul hr hα L
      (levelRatePow_nonneg hp₀ hc0) (fun _ _ => le_rfl) hc)
    le_rfl

/-- **Correlated contextual embedding of an open-circuit `L`-level `δ`-chain**:
the entire `L`-level concatenated `δ`-reduction embeds inside any disjoint surrounding circuit
`C₀` under arbitrarily correlated joint noise on `LocF 0 ⊕ Loc₀`. -/
theorem chain_two_rpow_mul_pow_extend {Loc₀ Sem Sem₀ SemOut : Type*}
    [Fintype Loc₀] [DecidableEq Loc₀] {r : ℕ} (hr : 2 ≤ r)
    (C : ∀ m, IncompleteCircuit (LocF m) Sem) {c : ℕ → ℝ} {α p₀ : ℝ}
    (hα : 0 ≤ α) (hp₀ : 0 ≤ p₀) (δ : ℕ → ℝ) (L : ℕ)
    (hc0 : ∀ m < L, 0 ≤ c (m + 1))
    (hc : ∀ m < L, c (m + 1) ≤ (2 : ℝ) ^ (α * (m + 1 : ℕ)))
    (hred : ∀ m < L, DeltaReduces (C m) (C (m + 1))
      (fun _ => levelRatePow r c p₀ m) (fun _ => c (m + 1) * levelRatePow r c p₀ m ^ r) (δ m))
    (combine : Sem → Sem₀ → SemOut) (C₀ : IncompleteCircuit Loc₀ Sem₀) (pOut : Loc₀ → ℝ) :
    let pth : ℝ := (2 : ℝ) ^ (-(α * (r : ℝ) / ((r : ℝ) - 1) ^ 2))
    DeltaReduces ((C 0).compose combine C₀) ((C L).compose combine C₀)
      (Sum.elim (fun _ => p₀) pOut) (Sum.elim (fun _ => (p₀ / pth) ^ r ^ L * pth) pOut)
      (∑ m ∈ range L, δ m) :=
  (DeltaReduces.chain_two_rpow_mul_pow hr C hα hp₀ δ L hc0 hc hred).extend combine C₀ pOut

/-- **Closed-circuit statistical distance bound for level-dependent `δ`-chains**:
`statDist ν.out (M L).ideal ≤ (∑ m ∈ range L, δ m) + |LocF L| * levelRatePow r c p₀ L`. -/
theorem statDist_out_ideal_le_levelRatePow {Out I : Type*} [Fintype Out] [Fintype I]
    (M : ∀ m, NoisyCircuit (LocF m) Out) (r : ℕ) (c : ℕ → ℝ) (p₀ : ℝ) (δ : ℕ → ℝ) (L : ℕ)
    (hred : ∀ m < L, DeltaReduces (M m).toIncompleteCircuit (M (m + 1)).toIncompleteCircuit
      (fun _ => levelRatePow r c p₀ m) (fun _ => c (m + 1) * levelRatePow r c p₀ m ^ r) (δ m))
    (ν : AdvNoise (M 0) I) (hν : ∀ l, ν.rate l ≤ p₀) :
    statDist ν.out (M L).ideal ≤
      (∑ m ∈ range L, δ m) + Fintype.card (LocF L) * levelRatePow r c p₀ L := by
  have h := (DeltaReduces.chain_levelRatePow (fun m => (M m).toIncompleteCircuit) r c p₀ δ L hred)
    |>.statDist_out_ideal_le ν hν
  simpa only [sum_const, card_univ, nsmul_eq_mul] using h

/-- **Closed-circuit statistical distance bound with exponential exRec growth** (`r = t + 1 ≥ 2`,
`c_l ≤ 2^{α l}`): generalizes `statDist_out_ideal_le_of_le_two_rpow_mul_pow` from `δ = 0` to
arbitrary per-level failure bounds `δ m`. -/
theorem statDist_out_ideal_le_two_rpow_mul_pow {Out I : Type*} [Fintype Out] [Fintype I]
    {r : ℕ} (hr : 2 ≤ r) (M : ∀ m, NoisyCircuit (LocF m) Out) {c : ℕ → ℝ} {α p₀ : ℝ}
    (hα : 0 ≤ α) (hp₀ : 0 ≤ p₀) (δ : ℕ → ℝ) (L : ℕ)
    (hc0 : ∀ m < L, 0 ≤ c (m + 1))
    (hc : ∀ m < L, c (m + 1) ≤ (2 : ℝ) ^ (α * (m + 1 : ℕ)))
    (hred : ∀ m < L, DeltaReduces (M m).toIncompleteCircuit (M (m + 1)).toIncompleteCircuit
      (fun _ => levelRatePow r c p₀ m) (fun _ => c (m + 1) * levelRatePow r c p₀ m ^ r) (δ m))
    (ν : AdvNoise (M 0) I) (hν : ∀ l, ν.rate l ≤ p₀) :
    let pth : ℝ := (2 : ℝ) ^ (-(α * (r : ℝ) / ((r : ℝ) - 1) ^ 2))
    statDist ν.out (M L).ideal ≤
      (∑ m ∈ range L, δ m) + Fintype.card (LocF L) * ((p₀ / pth) ^ r ^ L * pth) := by
  have h := (DeltaReduces.chain_two_rpow_mul_pow hr (fun m => (M m).toIncompleteCircuit)
    hα hp₀ δ L hc0 hc hred).statDist_out_ideal_le ν hν
  simpa only [sum_const, card_univ, nsmul_eq_mul] using h

/-- **Sharp Nguyen–Pattison summable-log threshold for `δ`-reducible chains**:
if `c (l + 1) > 0` and `∑_{l ≥ 1} log c_l / r^l < ∞` (`r ≥ 2`), there exists `p_th > 0` such that
every `L`-step `δ`-reducible open-circuit chain at physical rate `p₀ ≥ 0` reduces to target rate
`(p₀ / p_th)^{r^L} p_th` with failure `∑ m ∈ range L, δ m`. -/
theorem exists_threshold_of_summable_log_pow {r : ℕ} (hr : 2 ≤ r) {c : ℕ → ℝ}
    (hc : ∀ l, 0 < c (l + 1))
    (hsum : Summable fun l : ℕ => Real.log (c (l + 1)) / (r : ℝ) ^ (l + 1)) :
    ∃ pth : ℝ, 0 < pth ∧
      ∀ {Sem : Type*} (C : ∀ m, IncompleteCircuit (LocF m) Sem) (p₀ : ℝ) (_ : 0 ≤ p₀)
        (δ : ℕ → ℝ) (L : ℕ),
        (∀ m < L, DeltaReduces (C m) (C (m + 1))
          (fun _ => levelRatePow r c p₀ m)
          (fun _ => c (m + 1) * levelRatePow r c p₀ m ^ r) (δ m)) →
        DeltaReduces (C 0) (C L) (fun _ => p₀) (fun _ => (p₀ / pth) ^ r ^ L * pth)
          (∑ m ∈ range L, δ m) := by
  obtain ⟨pth, hpth, hbound⟩ := _root_.exists_threshold_of_summable_log_pow hr hc hsum
  refine ⟨pth, hpth, fun C p₀ hp₀ δ L hred => ?_⟩
  have hrate : levelRatePow r c p₀ L ≤ (p₀ / pth) ^ r ^ L * pth :=
    hbound (levelRatePow r c p₀)
      (fun l => levelRatePow_nonneg hp₀ (fun m _ => (hc m).le) l le_rfl)
      (fun _ => le_rfl) L
  exact (DeltaReduces.chain_levelRatePow C r c p₀ δ L hred).mono
    (fun _ => le_rfl) (fun _ => hrate) le_rfl

/-- **Multi-block `L`-level open-circuit partial reduction**:
if at each level `m < L`, the circuit `C m` decomposes via `piCompose` into `N m` disjoint
subcircuits/rectangles `B m i` (`i : Fin (N m)`), each reducing with failure probability `δ m i`
from rate `levelRatePow r c p₀ m` to `c (m + 1) * levelRatePow r c p₀ m ^ r`, and the reduced
`piCompose` matches `C (m + 1)` with `0`-reduction, then `(C 0, p₀)` is
`(∑ m ∈ range L, ∑ i : Fin (N m), δ m i)`-reducible to `(C L, levelRatePow r c p₀ L)`. -/
theorem chain_piReduce {Sem : Type*}
    (N : ℕ → ℕ)
    (LocB : ∀ m, Fin (N m) → Type*) [∀ m i, Fintype (LocB m i)] [∀ m i, DecidableEq (LocB m i)]
    (LocB' : ∀ m, Fin (N m) → Type*)
    [∀ m i, Fintype (LocB' m i)] [∀ m i, DecidableEq (LocB' m i)]
    (SemB : ∀ m, Fin (N m) → Type*)
    (combine : ∀ m, (∀ i : Fin (N m), SemB m i) → Sem)
    (B : ∀ m i, IncompleteCircuit (LocB m i) (SemB m i))
    (B' : ∀ m i, IncompleteCircuit (LocB' m i) (SemB m i))
    (C : ∀ m, IncompleteCircuit (LocF m) Sem)
    (r : ℕ) (c : ℕ → ℝ) (p₀ : ℝ) (δ : ∀ m, Fin (N m) → ℝ) (L : ℕ)
    (hpack : ∀ m < L, DeltaReduces (C m) (IncompleteCircuit.piCompose (combine m) (B m))
      (fun _ => levelRatePow r c p₀ m) (fun _ => levelRatePow r c p₀ m) 0)
    (hblock : ∀ m < L, ∀ i : Fin (N m), DeltaReduces (B m i) (B' m i)
      (fun _ => levelRatePow r c p₀ m)
      (fun _ => c (m + 1) * levelRatePow r c p₀ m ^ r) (δ m i))
    (hunpack : ∀ m < L, DeltaReduces (IncompleteCircuit.piCompose (combine m) (B' m)) (C (m + 1))
      (fun _ => c (m + 1) * levelRatePow r c p₀ m ^ r)
      (fun _ => c (m + 1) * levelRatePow r c p₀ m ^ r) 0) :
    DeltaReduces (C 0) (C L) (fun _ => p₀) (fun _ => levelRatePow r c p₀ L)
      (∑ m ∈ range L, ∑ i : Fin (N m), δ m i) := by
  refine DeltaReduces.chain_levelRatePow C r c p₀ (fun m => ∑ i : Fin (N m), δ m i) L fun m hm => ?_
  have h1 := hpack m hm
  have h2 := DeltaReduces.piReduce (combine m) (hblock m hm)
  have h3 := hunpack m hm
  have htot := (h1.trans h2).trans h3
  simpa only [zero_add, add_zero] using htot

end LevelDependentChain

end DeltaReduces
