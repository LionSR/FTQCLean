/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.LatticeSurgery.MergeSplit.FreeLines
import FTQCLean.FT.Surface.LatticeSurgery.MergeSplit.Outcome

/-!
# Joint measurement of two patches by merge and split: the preserved logical operator

The experiment of `Outcome.lean` measures `Z ⊗ Z` (or `X ⊗ X`) of two patches. This file treats the
errors that the checks of the **other** basis `b` see, and the logical operator that the measurement
preserves, `X ⊗ X` (or `Z ⊗ Z`): the logical operator of the basis `b` of the merged patch.

In the roles of the basis `b` the patches are the columns `Y ≤ k` and `Y > k`. The data qubits of
the seam, with the roles `v i k`, are prepared and measured in the other basis. So the two checks
`(i + 1, k)` and `(i + 1, k + 1)`, which share a seam qubit, are random at both ends, and only their
product is known. The detectors are those of the memory experiment, with these two **replaced by
their sum** in the first round and after the last round (`PairDet`, `pairDetectors`). No detector
and no observable uses the outcome of a seam qubit.

* `preservedFail_le`: for depolarizing noise of rate `p < 1/4900` on every operation and a matching
  decoder that takes the seam lines at both ends as free, the logical operator of the merged patch
  fails with probability at most `4 (T + 2) (m + 1) ρ ^ (m + 1) / (1 - ρ)`, `ρ = √(4900 p)`.

The exponent is the full width `m + 1` of the merged patch. The threshold is lower than that of the
other sector because every path may use free lines (`FreeLines.lean`).
-/

open Finset Matrix QuantumCircuit ComposableFT

/-- A detector that is the sum of one or two detectors of another list. -/
theorem dem_mulVec_eq_add {ι D D' O O' : Type*} [Fintype ι] [DecidableEq ι] [Fintype D] [Fintype D']
    [Fintype O] [Fintype O'] {c : FlatCircuit ι} (δ : DetectorData c D O)
    (δ' : DetectorData c D' O') (Λ : FaultModel c) {d : D} {d₁ d₂ : D'} {C : Prop} [Decidable C]
    (h : δ.det d = δ'.det d₁ + if C then δ'.det d₂ else 0) (v : Λ.Mech → F2) :
    ((dem c δ Λ).H *ᵥ v) d =
      ((dem c δ' Λ).H *ᵥ v) d₁ + if C then ((dem c δ' Λ).H *ᵥ v) d₂ else 0 := by
  have h1 : ∀ μ, (dem c δ Λ).H d μ = (dem c δ' Λ).H d₁ μ +
      if C then (dem c δ' Λ).H d₂ μ else 0 := by
    intro μ
    simp only [dem_H_apply, mulVec, h, add_dotProduct]
    split_ifs
    · rfl
    · rw [zero_dotProduct]
  simp only [mulVec, dotProduct, h1, add_mul, sum_add_distrib]
  congr 1
  split_ifs
  · rfl
  · simp

namespace FowlerCircuit

variable {m T : ℕ} {b : CheckBasis} {k : ℕ}

/-! ### Detectors -/

/-- The first round, or the data measurement after the last round. -/
def IsEndTime (T t : ℕ) : Prop := t = 0 ∨ t = T + 1

instance (T t : ℕ) : Decidable (IsEndTime T t) := inferInstanceAs (Decidable (_ ∨ _))

/-- **The detectors of the preserved sector**: at both ends the check `(i + 1, k + 1)` is dropped,
and the check `(i + 1, k)` stands for the sum of the two. -/
abbrev PairDet (m T k : ℕ) : Type :=
  {d : Det m T // ¬ (IsEndTime T d.1.val ∧ d.2.2.val = k + 1)}

/-- The partner of a check on the seam at one of the ends. -/
def partner (hk : k < m) (d : Det m T) : Det m T := (d.1, d.2.1, ⟨k + 1, by omega⟩)

/-- The detectors and the observable of the preserved sector. -/
noncomputable def pairDetectors (b : CheckBasis) (m T : ℕ) (hk : k < m) :
    DetectorData (circuit b m T).flat (PairDet m T k) (Fin 1) where
  det d := (detectors b m T).det d.val +
    if IsEndTime T d.val.1.val ∧ d.val.2.2.val = k then (detectors b m T).det (partner hk d.val)
    else 0
  obs := (detectors b m T).obs

/-- The detector error model of the preserved sector. -/
noncomputable abbrev pairProblem (b : CheckBasis) (m T : ℕ) (hk : k < m) :
    DistProblem (PairDet m T k) (Fin 1) (circuit b m T).Mech :=
  dem (circuit b m T).flat (pairDetectors b m T hk) (circuit b m T).faultModel

theorem pairProblem_mulVec (hk : k < m) (v : (circuit b m T).Mech → F2) (d : PairDet m T k) :
    ((pairProblem b m T hk).H *ᵥ v) d = ((problem b m T).H *ᵥ v) d.val +
      if IsEndTime T d.val.1.val ∧ d.val.2.2.val = k then
        ((problem b m T).H *ᵥ v) (partner hk d.val) else 0 :=
  dem_mulVec_eq_add (pairDetectors b m T hk) (detectors b m T) (circuit b m T).faultModel
    (d := d) (d₁ := d.val) (d₂ := partner hk d.val) rfl v

/-! ### The free lines -/

/-- The lines of the seam qubits at both ends. -/
def IsSeamLine (m T k : ℕ) (e : Sym2 (ℤ × ℤ × ℤ)) : Prop :=
  ∃ t X : ℕ, IsEndTime T t ∧ 1 ≤ X ∧ X ≤ m ∧
    e = s(((t : ℤ), (X : ℤ), (k : ℤ)), ((t : ℤ), (X : ℤ), (k : ℤ) + 1))

open Classical in
/-- The rates for the decoder of the preserved sector: the lines of the seam qubits at both ends
have the rate one, so they cost nothing. -/
noncomputable def pairRate (b : CheckBasis) (m T k : ℕ) (p : ℝ) (e : Sym2 (ℤ × ℤ × ℤ)) : ℝ :=
  if IsSeamLine m T k e then 1 else lineRate b m p p e

/-- A matching decoder for the preserved sector. -/
def IsPairDecoder (p : ℝ) {hk : k < m} (dec : Decoder (pairProblem b m T hk)) : Prop :=
  dec.IsMinCost ((matchingGraph b m T).linkCost (pairRate b m T k p))

theorem exists_isPairDecoder (p : ℝ) (hk : k < m) :
    ∃ dec : Decoder (pairProblem b m T hk), IsPairDecoder p dec :=
  ⟨_, (pairProblem b m T hk).isMinCost_minCostDecoder _⟩

/-- An error of a seam qubit at one of the ends: of its preparation, or of its measurement. -/
def seamFault (b : CheckBasis) (m T : ℕ) (hk : k < m) (x : Bool × Fin m) : (circuit b m T).Mech :=
  if x.1 then (⟨8 * T + 7, by simp⟩, .meas b ((Qubit.v x.2 ⟨k, hk⟩).role b), (b.flipError, (0, 0)))
  else (⟨0, by simp⟩, .prep b ((Qubit.v x.2 ⟨k, hk⟩).role b), (b.flipError, (0, 0)))

/-- The time of an end. -/
def endTime (T : ℕ) (x : Bool) : ℕ := if x then T + 1 else 0

theorem lab_seamFault (hk : k < m) (x : Bool × Fin m) :
    (matchingGraph b m T).lab (seamFault b m T hk x) =
      some s(((endTime T x.1 : ℤ), (x.2 : ℤ) + 1, (k : ℤ)),
        ((endTime T x.1 : ℤ), (x.2 : ℤ) + 1, (k : ℤ) + 1)) := by
  obtain ⟨x, i⟩ := x
  change ((circuit b m T).wire (frame b) _).bind (fun w => link b w.1 (w.2.role b)) = _
  cases b <;> cases x <;>
    simp [seamFault, endTime, TimedCircuit.wire, HasOp, IsMeasured, Qubit.role, Qubit.transpose,
      TimedOp.wire, frame, CheckBasis.flips, CheckBasis.flipError, link, lag] <;>
    omega

theorem isSeamLine_seamFault (hk : k < m) (x : Bool × Fin m) :
    ∃ e, (matchingGraph b m T).lab (seamFault b m T hk x) = some e ∧ IsSeamLine m T k e := by
  refine ⟨_, lab_seamFault hk x, endTime T x.1, x.2 + 1, ?_, by omega, by omega, by push_cast; rfl⟩
  unfold endTime IsEndTime
  split_ifs <;> simp

/-- The detectors that an error of a seam qubit at an end flips. -/
theorem H_seamFault (hk : k < m) (x : Bool × Fin m) (d : Det m T) :
    (problem b m T).H d (seamFault b m T hk x) =
      if d.1.val = endTime T x.1 ∧ d.2.1 = x.2 ∧ (d.2.2.val = k ∨ d.2.2.val = k + 1) then 1
      else 0 := by
  classical
  rw [(matchingGraph b m T).H_eq d, lab_seamFault, Option.elim_some, Sym2.incidence_mk]
  obtain ⟨t, i, Y⟩ := d
  simp only [matchingGraph, detPos, Set.mem_singleton_iff, Prod.mk.injEq]
  by_cases h1 : t.val = endTime T x.1 ∧ i = x.2
  · obtain ⟨h1, rfl⟩ := h1
    by_cases h2 : Y.val = k
    · have h3 : ¬ ((k : ℤ) + 1 = (Y.val : ℤ)) := by omega
      simp [h1, h2]
    · by_cases h4 : Y.val = k + 1
      · simp [h1, h4]
      · have h3 : ¬ ((k : ℤ) = (Y.val : ℤ)) := by omega
        have h5 : ¬ ((k : ℤ) + 1 = (Y.val : ℤ)) := by omega
        simp [h2, h3, h4, h5]
  · have h2 : ¬ ((endTime T x.1 : ℤ) = (t.val : ℤ) ∧ (x.2.val : ℤ) = (i.val : ℤ)) := by
      rintro ⟨h3, h4⟩
      exact h1 ⟨by omega, Fin.ext (by omega)⟩
    rw [ite_eq_right fun h => h2 ⟨h.1, by linarith [h.2.1]⟩,
      ite_eq_right fun h => h2 ⟨h.1, by linarith [h.2.1]⟩,
      ite_eq_right fun h => h1 ⟨h.1, h.2.1⟩, add_zero]

theorem L_seamFault (hk : k < m) (x : Bool × Fin m) (o : Fin 1) :
    (problem b m T).L o (seamFault b m T hk x) = 0 := by
  rw [(matchingGraph b m T).L_eq o, lab_seamFault, Option.elim_some]
  refine Sym2.incidence_eq_zero_of_forall_notMem fun v hv => ?_
  rcases Sym2.mem_iff.1 hv with rfl | rfl <;>
    simp only [matchingGraph, boundaryA, Set.mem_ofPred_eq] <;> omega

/-- The errors of the seam qubits at the ends with the coefficients `β`. -/
noncomputable def seamErrors (b : CheckBasis) (m T : ℕ) (hk : k < m) (β : Bool × Fin m → F2) :
    (circuit b m T).Mech → F2 :=
  ∑ x, β x • Pi.single (seamFault b m T hk x) 1

theorem mulVec_seamErrors (hk : k < m) (β : Bool × Fin m → F2) {R : Type}
    (M : Matrix R (circuit b m T).Mech F2) (i : R) :
    (M *ᵥ seamErrors b m T hk β) i = ∑ x, β x * M i (seamFault b m T hk x) := by
  rw [seamErrors, mulVec_sum, Finset.sum_apply]
  refine sum_congr rfl fun x _ => ?_
  rw [mulVec_smul, Pi.smul_apply, smul_eq_mul, mulVec_single_one]
  rfl

/-- **The syndrome is only known up to errors of the seam qubits**: if a vector satisfies the checks
of the preserved sector, its syndrome in the memory experiment is that of errors of the seam qubits
at the ends. -/
theorem exists_seamErrors (hk : k < m) {r : (circuit b m T).Mech → F2}
    (hr : (pairProblem b m T hk).H *ᵥ r = 0) :
    ∃ β, (problem b m T).H *ᵥ seamErrors b m T hk β = (problem b m T).H *ᵥ r := by
  set s := (problem b m T).H *ᵥ r with hs
  have h0 : ∀ d : PairDet m T k, s d.val +
      (if IsEndTime T d.val.1.val ∧ d.val.2.2.val = k then s (partner hk d.val) else 0) = 0 := by
    intro d
    rw [← pairProblem_mulVec, hr]
    rfl
  have hend : ∀ x : Bool, endTime T x < T + 2 := fun x => by
    unfold endTime
    split_ifs <;> omega
  refine ⟨fun x => s (⟨endTime T x.1, hend x.1⟩, x.2, ⟨k, by omega⟩), ?_⟩
  funext d
  obtain ⟨t, i, Y⟩ := d
  rw [mulVec_seamErrors]
  simp only [H_seamFault, mul_ite, mul_one, mul_zero]
  by_cases ht : IsEndTime T t.val ∧ (Y.val = k ∨ Y.val = k + 1)
  · obtain ⟨ht, hY⟩ := ht
    obtain ⟨x, hx⟩ : ∃ x : Bool, t.val = endTime T x := by
      rcases ht with ht | ht
      · exact ⟨false, ht⟩
      · exact ⟨true, ht⟩
    rw [sum_eq_single (x, i)]
    · rw [ite_eq_left ⟨hx, rfl, hY⟩]
      have e1 : (⟨endTime T x, hend x⟩ : Fin (T + 2)) = t := Fin.ext hx.symm
      rw [e1]
      rcases hY with hY | hY
      · rw [show (⟨k, by omega⟩ : Fin (m + 1)) = Y from Fin.ext hY.symm]
      · have h1 := h0 ⟨(t, i, ⟨k, by omega⟩), fun h => by simp at h⟩
        rw [ite_eq_left ⟨ht, rfl⟩] at h1
        have h2 : partner hk ((t, i, ⟨k, by omega⟩) : Det m T) = (t, i, Y) := by
          simp only [partner, Prod.mk.injEq, true_and]
          exact Fin.ext hY.symm
        rw [h2] at h1
        exact CharTwo.add_eq_zero.1 h1
    · rintro ⟨x', i'⟩ _ hne
      refine ite_eq_right fun h => hne ?_
      have h1 : endTime T x' = endTime T x := h.1.symm.trans hx
      have h2 : x' = x := by
        unfold endTime at h1
        cases x <;> cases x' <;> simp at h1 ⊢
      rw [h2, show i = i' from h.2.1]
    · exact fun h => absurd (mem_univ _) h
  · have h1 : s (t, i, Y) = 0 := by
      have h2 := h0 ⟨(t, i, Y), fun h => ht ⟨h.1, Or.inr h.2⟩⟩
      rwa [ite_eq_right fun h => ht ⟨h.1, Or.inl h.2⟩, add_zero] at h2
    rw [h1]
    refine sum_eq_zero fun x _ => ite_eq_right fun h => ht ⟨?_, h.2.2⟩
    rw [show t.val = endTime T x.1 from h.1]
    unfold endTime IsEndTime
    split_ifs <;> simp

/-! ### The failure probability -/

/-- The probability that the decoder flips the preserved logical operator. -/
noncomputable def preservedFail (p : ℝ) {hk : k < m} (dec : Decoder (pairProblem b m T hk)) : ℝ :=
  eventProb ((circuit b m T).depolWeight (strength p p)) fun Φ =>
    (pairProblem b m T hk).L *ᵥ (F2.indicator Φ +
      dec.decode ((pairProblem b m T hk).H *ᵥ F2.indicator Φ)) ≠ 0

/-- **A failure of the decoder is a biased correction**, if errors of the seam qubits at the ends
may be added to the faults. -/
theorem freeBiased_of_fail {p : ℝ} (hk : k < m) {dec : Decoder (pairProblem b m T hk)}
    (hdec : IsPairDecoder p dec) {Φ : Finset (circuit b m T).Mech}
    (hΦ : (pairProblem b m T hk).L *ᵥ (F2.indicator Φ +
      dec.decode ((pairProblem b m T hk).H *ᵥ F2.indicator Φ)) ≠ 0) :
    (matchingGraph b m T).FreeBiased (IsSeamLine m T k) (pairRate b m T k p) Φ := by
  classical
  set f : (circuit b m T).Mech → F2 := F2.indicator Φ with hf
  set n := dec.decode ((pairProblem b m T hk).H *ᵥ f) with hn
  have hsynd : (pairProblem b m T hk).H *ᵥ n = (pairProblem b m T hk).H *ᵥ f := hdec.1 f
  obtain ⟨β, hβ⟩ := exists_seamErrors hk (r := f + n) (by
    rw [mulVec_add, hsynd, F2.vec_add_self])
  set g := seamErrors b m T hk β with hg
  have hgL : (problem b m T).L *ᵥ g = 0 := by
    funext o
    rw [mulVec_seamErrors]
    exact sum_eq_zero fun x _ => by rw [L_seamFault, mul_zero]
  have hgsupp : ∀ μ, g μ ≠ 0 →
      ∃ e, (matchingGraph b m T).lab μ = some e ∧ IsSeamLine m T k e := by
    intro μ hμ
    rw [hg, seamErrors, Finset.sum_apply] at hμ
    obtain ⟨x, -, hx⟩ := exists_ne_zero_of_sum_ne_zero hμ
    have h1 : μ = seamFault b m T hk x := by
      by_contra h
      exact hx (by rw [Pi.smul_apply, Pi.single_eq_of_ne h, smul_zero])
    rw [h1]
    exact isSeamLine_seamFault hk x
  have hind : F2.indicator (univ.filter fun μ => (f + g) μ ≠ 0) = f + g := by
    funext μ
    rw [F2.indicator_apply]
    rcases F2.eq_zero_or_eq_one ((f + g) μ) with h | h
    · have h1 : μ ∉ univ.filter fun μ => (f + g) μ ≠ 0 := fun h' => (mem_filter.1 h').2 h
      rw [ite_eq_right h1, h]
    · rw [ite_eq_left (mem_filter.2 ⟨mem_univ _, by rw [h]; exact one_ne_zero⟩), h]
  refine ⟨univ.filter fun μ => (f + g) μ ≠ 0, n, fun μ hμ => ?_, ?_⟩
  · by_cases h : g μ = 0
    · left
      have h1 := (mem_filter.1 hμ).2
      rw [Pi.add_apply, h, add_zero, hf, F2.indicator_apply] at h1
      by_contra h2
      exact h1 (ite_eq_right h2)
    · exact Or.inr (hgsupp μ h)
  · rw [hind]
    refine ⟨?_, fun h => hΦ ?_, fun s hs _ => ?_⟩
    · rw [mulVec_add, hβ, mulVec_add, ← add_assoc, F2.vec_add_self, zero_add]
    · have h1 : f + g + n = f + n + g := by abel
      rw [h1, mulVec_add, hgL, add_zero] at h
      exact h
    · rw [add_zero]
      refine hdec.2 f _ ?_
      have h1 : (pairProblem b m T hk).H *ᵥ s = 0 := by
        funext d
        rw [pairProblem_mulVec, hs]
        simp
      rw [mulVec_add, h1, add_zero, hsynd]

/-- The bound of `preservedFail_le` for every local stochastic distribution `w` of the faults. -/
theorem eventProb_preservedFail_le {p : ℝ} (hp : 0 < p) (hp0 : p < 1 / 4900) (hk : k < m)
    {w : Finset (circuit b m T).Mech → ℝ}
    (hw : IsLocalStochastic w ((circuit b m T).faultRate (strength p p)))
    {dec : Decoder (pairProblem b m T hk)} (hdec : IsPairDecoder p dec) :
    (eventProb w fun Φ => (pairProblem b m T hk).L *ᵥ (F2.indicator Φ +
      dec.decode ((pairProblem b m T hk).H *ᵥ F2.indicator Φ)) ≠ 0) ≤
      4 * (T + 2) * (m + 1) * √(p * 4900) ^ (m + 1) / (1 - √(p * 4900)) := by
  classical
  set ρ := √(p * 4900) with hρ
  have hρ0 : 0 < ρ := Real.sqrt_pos.2 (by positivity)
  have hρ1 : ρ < 1 := (Real.sqrt_lt_sqrt (by positivity) (by linarith)).trans_eq Real.sqrt_one
  have hρ2 : ρ ^ 2 = 4900 * p := by rw [hρ, Real.sq_sqrt (by positivity), mul_comm]
  have hroot : ∀ {x c : ℝ}, 0 ≤ c → x ≤ (c / 2) ^ 2 * (4900 * p) → 2 * √x ≤ c * ρ := by
    intro x c hc hx
    have h1 : √x ≤ c / 2 * ρ :=
      Real.sqrt_le_iff.2 ⟨by positivity, by rw [mul_pow, hρ2]; exact hx⟩
    linarith
  have hsum := sum_lineRate_le (b := b) (m := m) (p := p) (h := p) (ρ := ρ / 2)
    (w₁ := 0.0627 * ρ) (w₂ := 0.0512 * ρ) (w₃ := 0.0296 * ρ) (w₄ := 0.0209 * ρ) (w₅ := 0.0347 * ρ)
    (g := fun ε => 2 * √ε) (by simp) (by positivity) (by positivity) (by positivity)
    (by positivity) (hroot (by norm_num) (by linarith)) (hroot (by norm_num) (by linarith))
    (hroot (by norm_num) (by linarith)) (hroot (by norm_num) (by linarith))
    (hroot (by norm_num) (by linarith)) (by linarith) (by linarith)
  have hseam : ∀ {u x : ℤ × ℤ × ℤ}, IsSeamLine m T k s(u, u + x) →
      (1 ≤ u.2.1 ∧ u.2.1 ≤ m) ∧ x.1 = 0 ∧ x.2.1 = 0 ∧
        x.2.2 = if u.2.2 = k then 1 else -1 := by
    rintro ⟨a, c, d⟩ ⟨a', c', d'⟩ ⟨t, X, -, h1, h2, h3⟩
    simp only [Sym2.eq_iff, Prod.mk_add_mk, Prod.mk.injEq] at h3 ⊢
    split_ifs <;> omega
  have key := (matchingGraph b m T).prob_freeBiased_le (J := IsSeamLine m T k)
    (σ := fun u => (0, 0, if u.2.2 = k then 1 else -1)) (ε := pairRate b m T k p)
    (steps := directions b) (S := startVertices m T) (ξ := fun u => u.2.1) (d := m + 1) (κ := 2)
    (s := ρ / 2) (fun μ u v h => sub_mem_directions h)
    (fun μ e h => by
      unfold pairRate
      split_ifs
      · exact one_pos
      · exact lineRate_pos_of_lab hp h)
    (fun e he => ite_eq_left he)
    (fun v h1 h2 => by
      simp only [matchingGraph, boundaryA, boundaryB, Set.mem_ofPred_eq] at h1 h2
      omega)
    (fun a ha μ e he hae => mem_startVertices_of_lab ha he hae)
    (fun u x hx => by
      have := (walk_bounds hx).2.1.2
      simp only [Prod.snd_add, Prod.fst_add]
      omega)
    (fun u x h => by simp only [Prod.snd_add, Prod.fst_add, (hseam h).2.2.1, add_zero])
    (fun u x h => Prod.ext (hseam h).2.1 (Prod.ext (hseam h).2.2.1 (hseam h).2.2.2))
    (fun e he v hv hve => by
      obtain ⟨t, X, -, h1, h2, rfl⟩ := he
      simp only [matchingGraph, boundaryB, Set.mem_ofPred_eq] at hv
      rcases Sym2.mem_iff.1 hve with rfl | rfl <;> simp only at hv <;> omega)
    (fun a ha => by
      obtain ⟨⟨t, Y⟩, -, rfl⟩ := mem_image.1 ha
      exact le_rfl)
    (fun v hv => by
      simp only [matchingGraph, boundaryB, Set.mem_ofPred_eq] at hv
      push_cast
      exact hv.ge)
    hw one_le_two
    (fun e he => by
      rw [pairRate, ite_eq_right he]
      exact rate_le hp.le hp.le (by omega) e)
    (fun u => by
      refine le_trans ?_ (hsum u)
      rw [sum_filter]
      refine sum_le_sum fun x _ => ?_
      by_cases h : IsSeamLine m T k s(u, u + x)
      · rw [ite_eq_right (not_not.2 h)]
        positivity
      · rw [ite_eq_left h, pairRate, ite_eq_right h])
    (fun e => by
      unfold MatchingGraph.freeWeight
      split_ifs with h
      · exact le_rfl
      · rw [pairRate, ite_eq_right h]
        have h1 : √(lineRate b m p p e) ≤ 1 / 2 := Real.sqrt_le_iff.2
          ⟨by norm_num, (injLineRate_le hp e).trans (by norm_num; linarith)⟩
        linarith)
    (by positivity) (by linarith)
  refine (eventProb_mono hw.nonneg fun Φ h => freeBiased_of_fail hk hdec h).trans (key.trans ?_)
  have hc : (#(startVertices m T) : ℝ) ≤ (T + 2) * (m + 1) := by
    exact_mod_cast card_startVertices_le (m := m) (T := T)
  have h0 : 0 ≤ (2 : ℝ) ^ 2 * (ρ ^ (m + 1) / (1 - ρ)) :=
    mul_nonneg (by norm_num) (div_nonneg (by positivity) (by linarith))
  rw [show 2 * (ρ / 2) = ρ by ring]
  refine (mul_le_mul_of_nonneg_right hc h0).trans_eq ?_
  ring

/-- **The logical operator that a joint measurement by merge and split preserves** (circuit-level
noise). Two patches are merged for `T + 1` rounds of the printed circuit, where every operation
fails with probability `p < 1/4900`. The product of the logical operators of the basis `b` of the
two patches, which commutes with the joint measurement in the other basis, fails with probability
at most `4 (T + 2) (m + 1) ρ ^ (m + 1) / (1 - ρ)`, `ρ = √(4900 p)`. The exponent is the full width
of the merged patch. -/
theorem preservedFail_le {p : ℝ} (hp : 0 < p) (hp0 : p < 1 / 4900) (hk : k < m)
    {dec : Decoder (pairProblem b m T hk)} (hdec : IsPairDecoder p dec) :
    preservedFail p dec ≤
      4 * (T + 2) * (m + 1) * √(p * 4900) ^ (m + 1) / (1 - √(p * 4900)) :=
  eventProb_preservedFail_le hp hp0 hk ((circuit b m T).isLocalStochastic_depolWeight
    (strength_nonneg hp.le hp.le) fun n => by unfold strength; split_ifs <;> linarith) hdec

end FowlerCircuit
