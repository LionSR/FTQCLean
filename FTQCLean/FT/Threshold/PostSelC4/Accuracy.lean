/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.PostSelC4.Degree
import FTQCLean.FT.Threshold.PostSelC4.Destructive
import FTQCLean.ForMathlib.Probability.UnionBound

/-!
# The accuracy threshold of the postselected `[[4, 2, 2]]` simulation

The level-`(k + 1)` postselected simulation of a circuit `C` of the model of AGP (every qubit
begins with a preparation) is `FT^(k+1)` applied to the circuit `measAnc C`, in which every
measurement is destructive. Under locally correlated stochastic noise of strength `ε` on the
simulation with `5001 ε ≤ 1`:

* the probability of acceptance is at least `(1 - ε) ^ L`, for `L` the number of locations of the
  simulation (AGP-PS eq. (68); AGP-PS give no other lower bound);
* conditioned on acceptance, the outcome distribution is within statistical distance
  `3 |C| (2169 ε / (1 - ε)) ^ (2 ^ (k + 1)) / 1859` of the ideal outcome distribution of `C`
  (`PostSelC4.Compile.threshold`).

So the threshold proved here is `1 / 5001 ≈ 2.0 × 10⁻⁴`, with no hypothesis beyond the noise
model. A wrong accepted run has a connected set `U` of locations of all levels meeting the level
zero and witnessed level by level by the malignant pairs and the triples of faulty locations of
the extended rectangles (`PostSelC4.Compile.exists_levPiece`); peeling its locations in the
simulation costs `(ε / (1 - ε)) ^ n` times the probability of acceptance
(`CSSTower.Circuit.sum_faultsWeight_peel_le`), and the witnessed connected sets are counted level
by level by their witness trees (`WitnessTrees.sum_pow_card_filter_le`).

**Scope restriction (the threshold value):** the value `1 / 5001` is that of the repaired count,
not the value `ε₀ ≥ 1.04 × 10⁻³` printed by the source (AGP-PS eq. (57); Gottesman L8920–8921,
L13863), which is neither proved nor refuted here; `PostSelC4.Compile.threshold`,
`PostSelC4.Compile.statDist_out_some_le` and `PostSelC4.Compile.sum_wrong_le` carry it. The
source's derivation of its value fails above level one: the error detections that seal its
clusters in §8 do not separate the faults of two clusters of level two, which a cluster of level
one can join through them (the counterexample is in the note), and Lemma 4 is applied above level
one without the independence it needs. See `docs/paper-gaps/postselection_c4_counts.tex`.

## Main statements

* `PostSelC4.Compile.sum_abs_out_some_sub_le`: the accepted outcomes differ from the ideal ones
  only on the runs with faults left at the level zero.
* `PostSelC4.Compile.sum_wrong_le`: the weight of those runs.
* `PostSelC4.Compile.threshold`: the threshold theorem.

Source: P. Aliferis, D. Gottesman and J. Preskill, *Accuracy threshold for postselected quantum
computation*, arXiv:quant-ph/0703264, §§4–8 and Theorem 1; Gottesman L8920–8921, L13863.
-/

open Finset CSSTower

namespace PostSelC4.Compile

variable {Out : Type}

theorem isPrepInit_toOption {C : Circuit Out} (h : C.IsPrepInit) : C.toOption.IsPrepInit := h

theorem isMeasDestructive_toOption {C : Circuit Out} (h : C.IsMeasDestructive) :
    C.toOption.IsMeasDestructive := h

variable [Fintype Out] [DecidableEq Out]

omit [Fintype Out] in
theorem lawOf_toOption_some (C : Circuit Out) (G : C.L → Fault) (x : Out) :
    lawOf (C.toOption.outcome G) (some x) = lawOf (C.outcome G) x := by
  change lawOf (fun ω => some (C.outcome G ω)) (some x) = _
  simp [lawOf]

/-! ### Acceptance and the faults left at the level zero -/

variable {C : Circuit Out} {k : ℕ}

/-- **Acceptance by every error detection of every level** of the faults `F` of the level-`(k + 1)`
simulation. -/
def AccLevels (C : Circuit Out) (k : ℕ) (F : (towerUp C.toOption (k + 1)).L → Fault) : Prop :=
  ∀ m < k + 1, LevAcc (levRed^[m] (embF (k + 1) le_rfl F))

/-- **The faults left at the level zero**: the faults `F` reduced through all the levels. -/
noncomputable def baseF (C : Circuit Out) (k : ℕ) (F : (towerUp C.toOption (k + 1)).L → Fault) :
    C.L → Fault :=
  fun x => levRed^[k + 1] (embF (k + 1) le_rfl F) (LevLoc.emb 0 (Nat.zero_le (k + 1)) x)

omit [Fintype Out] in
open Classical in
/-- **The accepted outcomes** of the simulation are those of `C` with the faults left at the level
zero. -/
theorem lawOf_towerUp_some (hPI : C.IsPrepInit) (hMD : C.IsMeasDestructive)
    (F : (towerUp C.toOption (k + 1)).L → Fault) (x : Out) :
    lawOf ((towerUp C.toOption (k + 1)).outcome F) (some x) =
      if AccLevels C k F then lawOf (C.outcome (baseF C k F)) x else 0 := by
  rw [lawOf_towerUp_eq (k := k + 1) (isPrepInit_toOption hPI) (isMeasDestructive_toOption hMD)
    (k + 1) le_rfl F]
  unfold AccLevels baseF
  split_ifs
  · exact lawOf_toOption_some C _ x
  · simp

variable {I : Type*} [Fintype I]

open Classical in
theorem out_some_eq (hPI : C.IsPrepInit) (hMD : C.IsMeasDestructive)
    (ν : AdvNoise (noisy (towerUp C.toOption (k + 1))) I) (x : Out) :
    ν.out (some x) = ∑ p : Finset (towerUp C.toOption (k + 1)).L ×
        ((towerUp C.toOption (k + 1)).L → Fault) with AccLevels C k p.2,
      Circuit.faultsWeight ν p.1 p.2 * lawOf (C.outcome (baseF C k p.2)) x := by
  have h := Circuit.sum_out_eq_sum_faultsWeight ν {some x}
  simp only [sum_singleton] at h
  rw [h, sum_filter]
  refine sum_congr rfl fun p _ => ?_
  rw [lawOf_towerUp_some hPI hMD p.2 x]
  split_ifs <;> simp

open Classical in
/-- **The probability of acceptance** is the weight of the runs accepted at every level. -/
theorem sum_out_some_eq (hPI : C.IsPrepInit) (hMD : C.IsMeasDestructive)
    (ν : AdvNoise (noisy (towerUp C.toOption (k + 1))) I) :
    ∑ x, ν.out (some x) = ∑ p : Finset (towerUp C.toOption (k + 1)).L ×
        ((towerUp C.toOption (k + 1)).L → Fault) with AccLevels C k p.2,
      Circuit.faultsWeight ν p.1 p.2 := by
  simp_rw [out_some_eq hPI hMD ν]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [← mul_sum, (isProbDist_lawOf _).sum_eq_one, mul_one]

open Classical in
/-- **The accepted outcomes differ from the ideal ones only on the runs with faults left at the
level zero.** -/
theorem sum_abs_out_some_sub_le (hPI : C.IsPrepInit) (hMD : C.IsMeasDestructive)
    (ν : AdvNoise (noisy (towerUp C.toOption (k + 1))) I) :
    ∑ x, |ν.out (some x) - (∑ y, ν.out (some y)) * lawOf (C.outcome 0) x| ≤
      2 * ∑ p : Finset (towerUp C.toOption (k + 1)).L ×
        ((towerUp C.toOption (k + 1)).L → Fault) with
          AccLevels C k p.2 ∧ baseF C k p.2 ≠ 0, Circuit.faultsWeight ν p.1 p.2 := by
  set B := univ.filter fun p : Finset (towerUp C.toOption (k + 1)).L ×
    ((towerUp C.toOption (k + 1)).L → Fault) => AccLevels C k p.2 ∧ baseF C k p.2 ≠ 0
  have key : ∀ x, ν.out (some x) - (∑ y, ν.out (some y)) * lawOf (C.outcome 0) x =
      ∑ p ∈ B, Circuit.faultsWeight ν p.1 p.2 *
        (lawOf (C.outcome (baseF C k p.2)) x - lawOf (C.outcome 0) x) := by
    intro x
    rw [out_some_eq hPI hMD ν, sum_out_some_eq hPI hMD ν, sum_mul, ← sum_sub_distrib]
    simp_rw [← mul_sub]
    rw [show B = (univ.filter fun p : Finset (towerUp C.toOption (k + 1)).L ×
      ((towerUp C.toOption (k + 1)).L → Fault) => AccLevels C k p.2).filter
        (fun p => baseF C k p.2 ≠ 0) from (filter_filter _ _ _).symm]
    refine (sum_filter_of_ne fun p _ hp => ?_).symm
    intro h0
    rw [h0, sub_self, mul_zero] at hp
    exact hp rfl
  have hw : ∀ p : Finset (towerUp C.toOption (k + 1)).L ×
      ((towerUp C.toOption (k + 1)).L → Fault), 0 ≤ Circuit.faultsWeight ν p.1 p.2 :=
    fun p => Circuit.faultsWeight_nonneg ν p.1 p.2
  calc ∑ x, |ν.out (some x) - (∑ y, ν.out (some y)) * lawOf (C.outcome 0) x|
      = ∑ x, |∑ p ∈ B, Circuit.faultsWeight ν p.1 p.2 *
          (lawOf (C.outcome (baseF C k p.2)) x - lawOf (C.outcome 0) x)| := by simp_rw [key]
    _ ≤ ∑ x, ∑ p ∈ B, Circuit.faultsWeight ν p.1 p.2 *
          |lawOf (C.outcome (baseF C k p.2)) x - lawOf (C.outcome 0) x| :=
        sum_le_sum fun x _ => (abs_sum_le_sum_abs _ _).trans_eq
          (sum_congr rfl fun p _ => by rw [abs_mul, abs_of_nonneg (hw p)])
    _ = ∑ p ∈ B, Circuit.faultsWeight ν p.1 p.2 *
          ∑ x, |lawOf (C.outcome (baseF C k p.2)) x - lawOf (C.outcome 0) x| := by
        rw [sum_comm]
        simp_rw [mul_sum]
    _ ≤ ∑ p ∈ B, Circuit.faultsWeight ν p.1 p.2 * 2 :=
        sum_le_sum fun p _ => mul_le_mul_of_nonneg_left
          (sum_abs_sub_le_two (isProbDist_lawOf _) (isProbDist_lawOf _)) (hw p)
    _ = 2 * ∑ p ∈ B, Circuit.faultsWeight ν p.1 p.2 := by rw [← sum_mul, mul_comm]

/-! ### The weight of the wrong accepted runs -/

omit [Fintype Out] [DecidableEq Out] in
/-- The locations of the level zero. -/
theorem card_levelZero_le :
    #(univ.filter fun x : LevLoc C.toOption (k + 1) => (x.1 : ℕ) = 0) ≤ Fintype.card C.L := by
  have hsub : (univ.filter fun x : LevLoc C.toOption (k + 1) => (x.1 : ℕ) = 0) ⊆
      univ.map ⟨LevLoc.emb 0 (Nat.zero_le (k + 1)), LevLoc.emb_injective _ _⟩ := fun x hx => by
    obtain ⟨⟨i, hi⟩, z⟩ := x
    have h0 : i = 0 := (mem_filter.mp hx).2
    subst h0
    exact mem_map_of_mem _ (mem_univ z)
  exact (card_le_card hsub).trans (by rw [card_map, card_univ]; rfl)

theorem choose_118_3 : Nat.choose 118 3 = 266916 := by
  rw [Nat.choose_eq_descFactorial_div_factorial]
  rfl

/-- The ratio `Q = 1531 ρ t ^ 2 + 266916 ρ ^ 2 t ^ 3` of the count, with `t = 7 / 6`, is at most
`217 / 500` for `ρ ≤ 1 / 5000`. -/
theorem countRatio_le {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1 / 5000) :
    1531 * ρ * (7 / 6) ^ 2 + 266916 * ρ ^ 2 * (7 / 6) ^ 3 ≤ 217 / 500 := by
  have h2 : ρ ^ 2 ≤ (1 / 5000) ^ 2 := pow_le_pow_left₀ hρ0 hρ 2
  norm_num at h2 ⊢
  linarith

/-- The ratio of the count is at most `2169 ρ` for `ρ ≤ 1 / 5000`. -/
theorem countRatio_le_mul {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1 / 5000) :
    1531 * ρ * (7 / 6) ^ 2 + 266916 * ρ ^ 2 * (7 / 6) ^ 3 ≤ 2169 * ρ := by
  have h2 : ρ ^ 2 ≤ ρ * (1 / 5000) := by rw [sq]; exact mul_le_mul_of_nonneg_left hρ hρ0
  norm_num at h2 ⊢
  linarith

/-- The sum over the ancestors: `1 + 2 Q + 4 Q ^ 3 / (1 - 2 Q ^ 4) ≤ 9 / 4` for
`Q ≤ 217 / 500`. -/
theorem ancestorSum_le {Q : ℝ} (hQ0 : 0 ≤ Q) (hQ : Q ≤ 217 / 500) :
    1 + 2 * Q + 4 * Q ^ 3 / (1 - 2 * Q ^ 4) ≤ 9 / 4 := by
  have h4 : Q ^ 4 ≤ (217 / 500) ^ 4 := pow_le_pow_left₀ hQ0 hQ 4
  have h3 : Q ^ 3 ≤ (217 / 500) ^ 3 := pow_le_pow_left₀ hQ0 hQ 3
  have hpos : 0 < 1 - 2 * Q ^ 4 := by norm_num at h4; linarith
  have hprod : (5 / 4 - 2 * (217 / 500)) * (1 - 2 * (217 / 500) ^ 4) ≤
      (5 / 4 - 2 * Q) * (1 - 2 * Q ^ 4) :=
    mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
  have : 4 * Q ^ 3 ≤ (9 / 4 - 1 - 2 * Q) * (1 - 2 * Q ^ 4) := by
    calc 4 * Q ^ 3 ≤ 4 * (217 / 500) ^ 3 := by linarith
      _ ≤ (5 / 4 - 2 * (217 / 500)) * (1 - 2 * (217 / 500) ^ 4) := by norm_num
      _ = (9 / 4 - 1 - 2 * (217 / 500)) * (1 - 2 * (217 / 500) ^ 4) := by norm_num
      _ ≤ _ := by linarith
  have h := (div_le_iff₀ hpos).mpr this
  linarith

variable {bm : (towerUp C.toOption (k + 1)).L → Prop} {ε : ℝ}

open Classical in
/-- **The weight of the wrong accepted runs.** Under locally correlated stochastic noise of
strength `ε` with `5001 ε ≤ 1`, the runs accepted at every level with faults left at the level
zero weigh at most `|C| (2169 ε / (1 - ε)) ^ 2 ^ (k + 1) / 1859` times the probability of
acceptance. A wrong accepted run is peeled by a connected witnessed set `U` of locations of all
levels (`PostSelC4.Compile.exists_levPiece`), at the cost `ρ ^ n` with `ρ = ε / (1 - ε)` and `n`
the number of locations of `U` in the simulation (`CSSTower.Circuit.sum_faultsWeight_peel_le`),
and these sets are counted by `WitnessTrees.sum_pow_card_filter_le`, with the enumerator
`1531 y ^ 2 + 266916 y ^ 3` of the admissible sets of an extended rectangle
(`PostSelC4.Compile.sum_levFam_le`) and at most `259` weighted neighbours in the graph of the
levels (`PostSelC4.Compile.sum_insert_neighborFinset_le`). -/
theorem sum_wrong_le (hPI : C.IsPrepInit) (hMD : C.IsMeasDestructive)
    {ν : AdvNoise (noisy (towerUp C.toOption (k + 1))) I} (h : Circuit.IsLocallyCorrelated ν bm ε)
    (hε0 : 0 ≤ ε) (hε : 5001 * ε ≤ 1) :
    ∑ p : Finset (towerUp C.toOption (k + 1)).L × ((towerUp C.toOption (k + 1)).L → Fault) with
        AccLevels C k p.2 ∧ baseF C k p.2 ≠ 0, Circuit.faultsWeight ν p.1 p.2 ≤
      Fintype.card C.L * (2169 * (ε / (1 - ε))) ^ 2 ^ (k + 1) / 1859 *
        ∑ p : Finset (towerUp C.toOption (k + 1)).L × ((towerUp C.toOption (k + 1)).L → Fault)
          with AccLevels C k p.2, Circuit.faultsWeight ν p.1 p.2 := by
  have hε1 : ε < 1 := by linarith
  have hpos : 0 < 1 - ε := sub_pos.mpr hε1
  have hρ0 : 0 ≤ ε / (1 - ε) := by positivity
  have hρ : ε / (1 - ε) ≤ 1 / 5000 := by
    rw [div_le_div_iff₀ hpos (by norm_num)]
    linarith
  set ρ := ε / (1 - ε) with hρdef
  generalize ha' : ∑ p : Finset (towerUp C.toOption (k + 1)).L ×
    ((towerUp C.toOption (k + 1)).L → Fault) with AccLevels C k p.2,
      Circuit.faultsWeight ν p.1 p.2 = a
  have ha : 0 ≤ a := ha' ▸ sum_nonneg fun p _ => Circuit.faultsWeight_nonneg ν p.1 p.2
  have hH : ∀ n, SimHyp (towerUp C.toOption n).prog := fun n =>
    simHyp_of _ (isPrepInit_towerUp (isPrepInit_toOption hPI) (isMeasDestructive_toOption hMD)
      n).1 (isPrepInit_towerUp (isPrepInit_toOption hPI) (isMeasDestructive_toOption hMD) n).2
  -- the numbers of the count
  set t : ℝ := 7 / 6 with htdef
  set Q : ℝ := 1531 * ρ * (7 / 6) ^ 2 + 266916 * ρ ^ 2 * (7 / 6) ^ 3 with hQdef
  have hQ0 : 0 ≤ Q := by positivity
  have hQle : Q ≤ 217 / 500 := countRatio_le hρ0 hρ
  have hQ4 : 2 * Q ^ 4 < 1 := by
    have := pow_le_pow_left₀ hQ0 hQle 4
    norm_num at this
    linarith
  have hS0 : 0 ≤ 1 + 2 * Q + 4 * Q ^ 3 / (1 - 2 * Q ^ 4) := by
    have : 0 < 1 - 2 * Q ^ 4 := by linarith
    positivity
  have hS := ancestorSum_le hQ0 hQle
  set Sf := 1 + 2 * Q + 4 * Q ^ 3 / (1 - 2 * Q ^ 4) with hSf
  have hQfam : ∀ x, ∑ P ∈ levFam C.toOption (k + 1) x, (ρ * t) ^ P.card ≤ ρ * Q := fun x => by
    refine (sum_levFam_le hH (by positivity) x).trans_eq ?_
    rw [choose_118_3, hQdef, htdef]
    push_cast
    ring
  have hts : ∀ u, 1 ≤ t * (1 - ∑ u' ∈ insert u ((levGraph C.toOption (k + 1)).neighborFinset u),
      ρ * t * Q ^ (2 ^ levDepth u' - 1) * Sf) := fun u => by
    have hsum := sum_insert_neighborFinset_le (c := ρ * t * Sf) (by positivity) hQ0
      (by linarith) u
    have e : ∑ u' ∈ insert u ((levGraph C.toOption (k + 1)).neighborFinset u),
        ρ * t * Q ^ (2 ^ levDepth u' - 1) * Sf =
        ∑ u' ∈ insert u ((levGraph C.toOption (k + 1)).neighborFinset u),
          ρ * t * Sf * Q ^ (2 ^ levDepth u' - 1) := sum_congr rfl fun b _ => by ring
    have h2 : ρ * t * Sf ≤ ρ * t * (9 / 4) := mul_le_mul_of_nonneg_left hS (by positivity)
    rw [e]
    rw [htdef] at hsum h2 ⊢
    nlinarith
  -- the pieces
  let 𝒰 := univ.filter fun U : Finset (LevLoc C.toOption (k + 1)) =>
    (levGraph C.toOption (k + 1)).IsConnectedFinset U ∧
      (∃ ω, WitnessTrees.IsWitnessed (levFam C.toOption (k + 1)) levDepth U ω) ∧
        ∃ r ∈ U, levDepth r = k + 1
  let T : Finset (LevLoc C.toOption (k + 1)) → Finset (Finset (towerUp C.toOption (k + 1)).L ×
    ((towerUp C.toOption (k + 1)).L → Fault)) := fun U =>
    univ.filter fun p => topPart U ⊆ p.1 ∧
      (∀ a ∈ topPart U, ∀ b ∈ p.1,
        (towerUp C.toOption (k + 1)).wiring.SameCluster bm p.1 a b → b ∈ topPart U) ∧
      (∀ l, l ∉ p.1 → p.2 l = 0) ∧
        AccLevels C k ((towerUp C.toOption (k + 1)).restrictFaults (p.1 \ topPart U) p.2)
  set B := univ.filter fun p : Finset (towerUp C.toOption (k + 1)).L ×
      ((towerUp C.toOption (k + 1)).L → Fault) =>
    AccLevels C k p.2 ∧ baseF C k p.2 ≠ 0
  have hw : ∀ p : Finset (towerUp C.toOption (k + 1)).L ×
      ((towerUp C.toOption (k + 1)).L → Fault), 0 ≤ Circuit.faultsWeight ν p.1 p.2 :=
    fun p => Circuit.faultsWeight_nonneg ν p.1 p.2
  -- every wrong accepted run with its faults on its fault path is peeled by a piece
  have hB : ∑ p ∈ B, Circuit.faultsWeight ν p.1 p.2 ≤
      ∑ p ∈ 𝒰.biUnion T, Circuit.faultsWeight ν p.1 p.2 := by
    rw [← sum_filter_of_ne (p := fun p : Finset (towerUp C.toOption (k + 1)).L ×
      ((towerUp C.toOption (k + 1)).L → Fault) =>
      ∀ l, l ∉ p.1 → p.2 l = 0) fun p _ hp =>
        by_contra fun hF => hp (Circuit.faultsWeight_eq_zero ν hF)]
    refine sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun p _ _ => hw p
    obtain ⟨hpB, hF⟩ := mem_filter.mp hp
    obtain ⟨hacc, hne⟩ := (mem_filter.mp hpB).2
    have hne' : levRed^[k + 1] (embF (k + 1) le_rfl p.2) ≠ 0 := fun h0 =>
      hne (funext fun x => congrFun h0 _)
    obtain ⟨U, hc, ⟨x, hxU, hx0⟩, hsub, hcl, hacc', -, -, hW⟩ :=
      exists_levPiece (isPrepInit_toOption hPI) (isMeasDestructive_toOption hMD) bm hF hacc hne'
    refine mem_biUnion.mpr ⟨U, mem_filter.mpr ⟨mem_univ _, hc, hW, x, hxU, ?_⟩,
      mem_filter.mpr ⟨mem_univ _, hsub, hcl, hF, hacc'⟩⟩
    simp only [levDepth, hx0, Nat.sub_zero]
  -- each piece is peeled
  have hT : ∀ U ∈ 𝒰, ∑ p ∈ T U, Circuit.faultsWeight ν p.1 p.2 ≤
      ρ ^ (U.filter fun u => levDepth u = 0).card * a := fun U _ => by
    refine (Circuit.sum_faultsWeight_peel_le h hε1 (topPart U) (AccLevels C k)).trans ?_
    rw [card_topPart, ha']
  -- the count
  have hcount := WitnessTrees.sum_pow_card_filter_le isFamily_levFam
    (fun _ _ h => levDepth_eq_of_levPar h) card_filter_levPar_swap_le
    (fun x => Nat.sub_le (k + 1) x.1) hρ0 (by linarith) (by norm_num [htdef])
    (by rw [htdef]; nlinarith) hQ0 (by linarith) hQfam hQ4 hts 𝒰 fun U hU => (mem_filter.mp hU).2
  have hlev0 : ((univ.filter fun r : LevLoc C.toOption (k + 1) => levDepth r = k + 1).card : ℝ) ≤
      Fintype.card C.L := by
    have hsub : (univ.filter fun r : LevLoc C.toOption (k + 1) => levDepth r = k + 1).card ≤
        (univ.filter fun x : LevLoc C.toOption (k + 1) => (x.1 : ℕ) = 0).card :=
      card_le_card fun r hr => mem_filter.mpr ⟨mem_univ _, by
        have h1 := (mem_filter.mp hr).2
        have h2 : (r.1 : ℕ) ≤ k + 1 := Nat.lt_succ_iff.mp r.1.isLt
        simp only [levDepth] at h1
        omega⟩
    exact_mod_cast hsub.trans (card_levelZero_le (C := C) (k := k))
  have hQρ : Q ≤ 2169 * ρ := countRatio_le_mul hρ0 hρ
  have hfin : ρ * t * Q ^ (2 ^ (k + 1) - 1) ≤ (2169 * ρ) ^ 2 ^ (k + 1) / 1859 := by
    have h1 : Q ^ (2 ^ (k + 1) - 1) ≤ (2169 * ρ) ^ (2 ^ (k + 1) - 1) :=
      pow_le_pow_left₀ hQ0 hQρ _
    have h2 : (2169 * ρ) ^ 2 ^ (k + 1) = 2169 * ρ * (2169 * ρ) ^ (2 ^ (k + 1) - 1) := by
      rw [← pow_succ']
      congr 1
      have := Nat.one_le_two_pow (n := k + 1)
      omega
    rw [h2, htdef]
    have h3 : 0 ≤ (2169 * ρ) ^ (2 ^ (k + 1) - 1) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ ρ * (7 / 6))]
  calc ∑ p ∈ B, Circuit.faultsWeight ν p.1 p.2
      ≤ ∑ p ∈ 𝒰.biUnion T, Circuit.faultsWeight ν p.1 p.2 := hB
    _ ≤ ∑ U ∈ 𝒰, ∑ p ∈ T U, Circuit.faultsWeight ν p.1 p.2 :=
        sum_biUnion_le_sum_of_nonneg _ _ _ hw
    _ ≤ ∑ U ∈ 𝒰, ρ ^ (U.filter fun u => levDepth u = 0).card * a := sum_le_sum hT
    _ = a * ∑ U ∈ 𝒰, ρ ^ (U.filter fun u => levDepth u = 0).card := by
        rw [mul_sum]
        exact sum_congr rfl fun U _ => by ring
    _ ≤ a * ((univ.filter fun r : LevLoc C.toOption (k + 1) => levDepth r = k + 1).card *
          (ρ * t * Q ^ (2 ^ (k + 1) - 1))) := mul_le_mul_of_nonneg_left hcount ha
    _ ≤ a * (Fintype.card C.L * ((2169 * ρ) ^ 2 ^ (k + 1) / 1859)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hlev0 hfin (by positivity) (by positivity)) ha
    _ = Fintype.card C.L * (2169 * ρ) ^ 2 ^ (k + 1) / 1859 * a := by ring

/-! ### The threshold theorem -/

open Classical in
/-- **The probability of acceptance** is at least `(1 - ε) ^ L` for `L` the number of locations of
the simulation (AGP-PS eq. (68)): the run without faults is accepted. -/
theorem pow_le_sum_out_some (hPI : C.IsPrepInit) (hMD : C.IsMeasDestructive)
    {ν : AdvNoise (noisy (towerUp C.toOption (k + 1))) I} (h : Circuit.IsLocallyCorrelated ν bm ε) :
    (1 - ε) ^ Fintype.card (towerUp C.toOption (k + 1)).L ≤ ∑ x, ν.out (some x) := by
  have hH : ∀ n, SimHyp (towerUp C.toOption n).prog := fun n =>
    simHyp_of _ (isPrepInit_towerUp (isPrepInit_toOption hPI) (isMeasDestructive_toOption hMD)
      n).1 (isPrepInit_towerUp (isPrepInit_toOption hPI) (isMeasDestructive_toOption hMD) n).2
  have hemb : embF (C := C.toOption) (k + 1) le_rfl 0 = 0 := funext fun x => by
    by_cases hx : (x.1 : ℕ) = k + 1
    · obtain ⟨⟨i, hi⟩, z⟩ := x
      simp only at hx
      subst hx
      exact embF_emb _ _ _ z
    · exact embF_eq_zero _ _ _ hx
  have hred : ∀ m, levRed^[m] (embF (C := C.toOption) (k + 1) le_rfl 0) = 0 := fun m => by
    rw [hemb]
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply', ih]
      funext x
      unfold levRed
      split_ifs
      · change redF _ _ 0 _ = 0
        rw [redF_zero _ _ (hH x.1)]
        rfl
      · rfl
  have hacc : AccLevels C k 0 := fun m _ i hi => by
    rw [hred m]
    exact accF_zero _
  have h1 := AdvNoise.sum_out_ge_of_pathWeight_eq ν h.pathWeight_eq (univ.map ⟨some,
    Option.some_injective _⟩)
  rw [sum_map, sum_map] at h1
  refine le_trans (le_of_eq ?_) h1
  have h2 : ∀ x : Out, (noisy (towerUp C.toOption (k + 1))).ideal (some x) =
      lawOf (C.outcome (baseF C k 0)) x := fun x => by
    rw [noisy_ideal]
    rw [lawOf_towerUp_some hPI hMD 0 x]
    simp only [hacc, ↓reduceIte]
  simp only [Function.Embedding.coeFn_mk, h2, (isProbDist_lawOf _).sum_eq_one, mul_one]

open Classical in
/-- **The threshold for the level-`(k + 1)` simulation of a circuit with destructive
measurements.** Under locally correlated stochastic noise of strength `ε` with
`5001 ε ≤ 1`, the probability of acceptance is at least `(1 - ε) ^ L`, and the outcome
distribution conditioned on acceptance is within statistical distance
`|C| (2169 ε / (1 - ε)) ^ 2 ^ (k + 1) / 1859` of the ideal one. -/
theorem statDist_out_some_le (hPI : C.IsPrepInit) (hMD : C.IsMeasDestructive)
    {ν : AdvNoise (noisy (towerUp C.toOption (k + 1))) I} (h : Circuit.IsLocallyCorrelated ν bm ε)
    (hε0 : 0 ≤ ε) (hε : 5001 * ε ≤ 1) :
    (1 - ε) ^ Fintype.card (towerUp C.toOption (k + 1)).L ≤ ∑ x, ν.out (some x) ∧
      statDist (fun x => ν.out (some x) / ∑ y, ν.out (some y)) (lawOf (C.outcome 0)) ≤
        Fintype.card C.L * (2169 * (ε / (1 - ε))) ^ 2 ^ (k + 1) / 1859 := by
  have hacc := pow_le_sum_out_some hPI hMD h
  refine ⟨hacc, ?_⟩
  have hε1 : ε < 1 := by linarith
  set a := ∑ y, ν.out (some y)
  have ha : 0 < a := lt_of_lt_of_le (pow_pos (sub_pos.mpr hε1) _) hacc
  have h1 := sum_abs_out_some_sub_le hPI hMD ν
  have h2 := sum_wrong_le hPI hMD h hε0 hε
  rw [← sum_out_some_eq hPI hMD ν] at h2
  have h3 : ∑ x, |ν.out (some x) / a - lawOf (C.outcome 0) x| =
      (∑ x, |ν.out (some x) - a * lawOf (C.outcome 0) x|) / a := by
    rw [sum_div]
    refine sum_congr rfl fun x _ => ?_
    rw [← abs_of_pos ha, ← abs_div, abs_of_pos ha, sub_div, mul_div_cancel_left₀ _ ha.ne']
  unfold statDist
  rw [h3, div_eq_mul_inv]
  calc 1 / 2 * ((∑ x, |ν.out (some x) - a * lawOf (C.outcome 0) x|) * a⁻¹)
      ≤ 1 / 2 * ((2 * (Fintype.card C.L * (2169 * (ε / (1 - ε))) ^ 2 ^ (k + 1) / 1859 * a))
          * a⁻¹) := by
        gcongr
        exact h1.trans (by linarith)
    _ = Fintype.card C.L * (2169 * (ε / (1 - ε))) ^ 2 ^ (k + 1) / 1859 := by
        field_simp

omit [Fintype Out] [DecidableEq Out] in
/-- **The size of the simulation**: at most `3 · 62 ^ (k + 1)` locations per location of `C`. -/
theorem card_towerUp_measAnc_le (C : Circuit Out) (k : ℕ) :
    Fintype.card (towerUp (measAnc C).toOption (k + 1)).L ≤
      3 * 62 ^ (k + 1) * Fintype.card C.L := by
  rw [towerUp_eq_tower]
  refine (card_tower_le _ _).trans ?_
  change 62 ^ (k + 1) * Fintype.card (measAnc C).L ≤ _
  rw [card_L_measAnc]
  ring_nf
  exact le_rfl

open Classical in
/-- **The threshold theorem for postselected computation with the `[[4, 2, 2]]` code** (AGP-PS
Theorem 1; Gottesman L8920–8921, L13863), for the concatenated simulation of this library and with
the value of its count. Let `C` be a circuit of the model of AGP (every qubit begins with a
preparation), and simulate it at the level `k + 1` after making its measurements destructive
(`measAnc`), with at most `3 · 62 ^ (k + 1)` locations per location of `C`
(`PostSelC4.Compile.card_towerUp_measAnc_le`). Under locally correlated stochastic noise of
strength `ε` with `5001 ε ≤ 1` on the simulation, the probability of acceptance is at least
`(1 - ε) ^ L`, and conditioned on acceptance the outcome distribution is within statistical
distance `3 |C| (2169 ε / (1 - ε)) ^ 2 ^ (k + 1) / 1859` of the ideal outcome distribution of
`C`, which tends to zero doubly exponentially in `k`.

**Scope restriction (the threshold value):** see the module docstring. -/
theorem threshold (hPI : C.IsPrepInit)
    {ν : AdvNoise (noisy (towerUp (measAnc C).toOption (k + 1))) I}
    {bm : (towerUp (measAnc C).toOption (k + 1)).L → Prop}
    (h : Circuit.IsLocallyCorrelated ν bm ε) (hε0 : 0 ≤ ε) (hε : 5001 * ε ≤ 1) :
    (1 - ε) ^ Fintype.card (towerUp (measAnc C).toOption (k + 1)).L ≤ ∑ x, ν.out (some x) ∧
      statDist (fun x => ν.out (some x) / ∑ y, ν.out (some y)) (lawOf (C.outcome 0)) ≤
        3 * Fintype.card C.L * (2169 * (ε / (1 - ε))) ^ 2 ^ (k + 1) / 1859 := by
  have h := statDist_out_some_le (isPrepInit_measAnc hPI) (isMeasDestructive_measAnc C) h hε0
    hε
  rw [lawOf_measAnc, card_L_measAnc] at h
  refine ⟨h.1, h.2.trans_eq ?_⟩
  push_cast
  ring

end PostSelC4.Compile
