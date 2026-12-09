/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SurfaceComputationSoundness

/-!
# Cluster witnesses for Pauli frames: the outgoing frame of a merge and noisy memory

# Spacetime frame witnesses: the outgoing frame of a merge and noisy memory

`SurfaceComputation.mergeStep` charges the merge's outgoing frame to an unwitnessed residual
event `¬ Corrects (outgoing h)`: the decoder reads only the final inherited syndrome, so the
data errors of all `T + 1` rounds at a site add up, and a witness of its failure needs a fault
graph whose degree grows with `T`. This file replaces it by a **spacetime frame decoder** over
the whole record of the inherited checks plus a perfect final readout, and proves that its
failure has a cluster witness (§17.2.3, robust syndrome decoding; §17.3.3, lattice merging).
The same frame problem gives a phenomenological memory step. Both steps have the law of a
`Step` with every failure witnessed, so the residual term `Prob(R)` of
`Step.prob_runWrong_le` disappears.

## Main results

* `DistProblem.pull`, `DistProblem.pull_distGE`, `DistProblem.pull_degree_le`: pulling a
  decoding problem back along an embedding of fault locations keeps its distance and degree.
* `FrameDem.problem A Lo T`: the **frame problem** of a check matrix `A` (detectors the
  consecutive differences of `T + 1` noisy rounds and a perfect final readout of `A`, data
  errors before each round and after the last, report flips; observable `Lo` of the
  accumulated error). `FrameDem.distGE`: if `A` protects `Lo` to distance `d`
  (`FrameDem.Protects`), so does the frame problem for every `T`; it has no time-like logical.
  `FrameDem.degree_le`: row weight `≤ w`, column weight `≤ c` give degree `≤ (w + 1) max c 2`.
  `FrameDem.detect_record`, `FrameDem.syndrome_residual`, `FrameDem.obs_residual`: its
  syndrome is the detector record of the run, and a consistent decoder leaves a residual
  with zero final syndrome whose observable is the failure event.
* `SurfaceComputation.witnessed_decoder`: a cluster-halving decoder of a problem of degree
  `≤ Δ` and distance `≥ d` fails with weight `clusterBound |S| Δ d p`.
* `SurfaceComputation.outProblem`: the frame problem of the inherited `Z` checks of the two
  patches of a `Z̄ Z̄` merge, on the merge's own fault locations (`Detector.Slot`): distance
  `m + 1` (`outProblem_distGE`), degree `≤ 10` (`outProblem_degree_le`), and its syndrome is the
  detector record of the merge's tape (`frameDetect_tape`).
* `SurfaceComputation.mergeStepFT`: the merge, its noisy rounds, the split and the frame
  correction of the decoder, as a `Step` whose failure is `mergeZZFails ∨ FrameFails`. Its law
  (no residual hypothesis): when neither fails, the Kraus operator acts on the code space as a
  scalar multiple of the ideal parity projection, with **no outgoing frame**.
  `witnessed_mergeStepFT` (weight `clusterBound V 10 (distance m T) p +
  clusterBound V 10 (m + 1) p`) and `witnessed_mergeStepFT_uniform` (`m = T = d - 1`, weight
  `uniformBound c Δ p d`, `Δ ≥ 10`, `c ≥ 24`).
* `SurfaceComputation.memoryStepFT`: `T + 1` rounds of data `X` errors and noisy measurement of
  the inherited checks of the two patches (`memRounds_apply`), a final perfect readout and the
  spacetime correction, as a `Step` with ideal `1`; `witnessed_memoryStepFT` (distance `m + 1`,
  degree `≤ 10`).
* `outProblem_minWeight_clusterHalving`, `memProblem_minWeight_clusterHalving`: the minimum
  weight decoders satisfy the decoder hypothesis.
* `SurfaceComputation.Step.prob_runWrong_le_of_witnessed`: runs of steps whose failures are all
  witnessed fail with probability at most `G β + nT u`.

## Model and restrictions

The Hilbert-space model is that of `LatticeSurgery.Seam.Time`: `X` errors on the data,
bridges and terminal, flips of the reports of the merged `Z` checks; `Z` errors are not in the
model (their frame for a split is treated at the level of decoding problems in
`FTQCLean.FT.SurfaceSplitWitness`). The final readout of the inherited checks is perfect, as in
the book's phenomenological model with a final perfect round. The frame correction of
`mergeStepFT` and `memoryStepFT` is applied as a Pauli frame (a shift); the decoder is any
cluster-halving decoder.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World*, 2026 draft,
§17.2.3 ("Robust Syndrome Decoding"), §17.3.3 ("Lattice Surgery"), §17.3.5.
-/

open Finset Matrix

/-! ### Pulling a decoding problem back along an embedding -/

namespace DistProblem

variable {Con Obs F S : Type*} [Fintype Con] [Fintype Obs] [Fintype F] [Fintype S]
  [DecidableEq S]

/-- The `0/1` matrix of an embedding `e : F ↪ S`: `(sel e *ᵥ x) f = x (e f)`. -/
def sel (e : F ↪ S) : Matrix F S F2 := fun f s => if e f = s then 1 else 0

omit [Fintype F] in
theorem sel_mulVec (e : F ↪ S) (x : S → F2) : sel e *ᵥ x = x ∘ e := by
  funext f
  simp [sel, Matrix.mulVec, dotProduct]

/-- **A decoding problem pulled back along an embedding** `e : F ↪ S`: the checks and
observables of `P` read the coordinates `e f`; the coordinates outside the range of `e` are
seen by no check and no observable. -/
def pull (P : DistProblem Con Obs F) (e : F ↪ S) : DistProblem Con Obs S :=
  ⟨P.H * sel e, P.L * sel e⟩

variable (P : DistProblem Con Obs F) (e : F ↪ S)

theorem pull_H_mulVec (x : S → F2) : (P.pull e).H *ᵥ x = P.H *ᵥ (x ∘ e) := by
  change (P.H * sel e) *ᵥ x = _
  rw [← Matrix.mulVec_mulVec, sel_mulVec]

theorem pull_L_mulVec (x : S → F2) : (P.pull e).L *ᵥ x = P.L *ᵥ (x ∘ e) := by
  change (P.L * sel e) *ᵥ x = _
  rw [← Matrix.mulVec_mulVec, sel_mulVec]

theorem pull_H_apply_emb (k : Con) (f : F) : (P.pull e).H k (e f) = P.H k f := by
  change ∑ g, P.H k g * sel e g (e f) = _
  rw [Finset.sum_eq_single f]
  · simp [sel]
  · intro g _ hg
    simp [sel, e.injective.ne hg]
  · simp

theorem pull_H_apply_of_not_mem (k : Con) {s : S} (hs : ∀ f, e f ≠ s) :
    (P.pull e).H k s = 0 := by
  change ∑ g, P.H k g * sel e g s = 0
  exact Finset.sum_eq_zero fun g _ => by simp [sel, hs g]

omit [DecidableEq S] in
theorem hammingNorm_comp_emb_le (x : S → F2) : hammingNorm (x ∘ e) ≤ hammingNorm x := by
  classical
  unfold hammingNorm
  calc #(univ.filter fun f => (x ∘ e) f ≠ 0)
      = #((univ.filter fun f => (x ∘ e) f ≠ 0).map e) := (card_map _).symm
    _ ≤ #(univ.filter fun s => x s ≠ 0) := by
        apply card_le_card
        intro s hs
        obtain ⟨f, hf, rfl⟩ := mem_map.mp hs
        simpa using hf

/-- The pulled-back problem has the distance of the original one. -/
theorem pull_distGE {d : ℕ} (h : P.DistGE d) : (P.pull e).DistGE d := by
  intro x ⟨hH, hL⟩
  rw [pull_H_mulVec] at hH
  rw [pull_L_mulVec] at hL
  exact (h _ ⟨hH, hL⟩).trans (hammingNorm_comp_emb_le e x)

/-- The pulled-back problem has the degree bound of the original one. -/
theorem pull_degree_le [DecidableEq F] {Δ : ℕ} (hΔ : ∀ v, (P.adjGraph.neighborFinset v).card ≤ Δ)
    (s : S) : ((P.pull e).adjGraph.neighborFinset s).card ≤ Δ := by
  by_cases hs : ∃ f, e f = s
  · obtain ⟨f, rfl⟩ := hs
    refine (card_le_card ?_).trans ((card_map e).le.trans (hΔ f))
    intro s' hs'
    obtain ⟨hne, k, h1, h2⟩ := (SimpleGraph.mem_neighborFinset _ _ _).mp hs'
    by_cases hs'' : ∃ f', e f' = s'
    · obtain ⟨f', rfl⟩ := hs''
      rw [pull_H_apply_emb] at h1 h2
      refine mem_map.mpr ⟨f', (SimpleGraph.mem_neighborFinset _ _ _).mpr
        ⟨fun h => hne (by rw [h]), k, h1, h2⟩, rfl⟩
    · push Not at hs''
      exact absurd (pull_H_apply_of_not_mem P e k hs'') h2
  · push Not at hs
    have : (P.pull e).adjGraph.neighborFinset s = ∅ := by
      ext s'
      simp only [SimpleGraph.mem_neighborFinset, Finset.notMem_empty, iff_false]
      rintro ⟨-, k, h1, -⟩
      exact h1 (pull_H_apply_of_not_mem P e k hs)
    rw [this, card_empty]
    exact Nat.zero_le _

end DistProblem

/-! ### The frame of a repeated readout with a final perfect round -/

namespace FrameDem

section Records

variable {P Q : Type*}

/-- Fault locations of `T + 1` noisy rounds followed by a perfect readout: a data error on site
`q` before round `j` (`.inl (j, q)`, `j ≤ T + 1`; `j = T + 1` is an error after the last noisy
round, before the perfect readout) or a flip of the report of check `c` in noisy round `j`
(`.inr (j, c)`). -/
abbrev Fault (P Q : Type*) (T : ℕ) := (Fin (T + 2) × P) ⊕ (Fin (T + 1) × Q)

variable {T : ℕ}

/-- The data error inserted before round `j`. -/
def data (f : Fault P Q T → F2) (j : Fin (T + 2)) : P → F2 := fun q => f (.inl (j, q))

/-- The report flips of noisy round `j`. -/
def flip (f : Fault P Q T → F2) (j : Fin (T + 1)) : Q → F2 := fun c => f (.inr (j, c))

/-- The report flips of round `i`, extended by zero to the perfect round `T + 1`. -/
def flipE (f : Fault P Q T → F2) (i : Fin (T + 2)) : Q → F2 :=
  if h : i.val < T + 1 then flip f ⟨i.val, h⟩ else 0

/-- The report flips of the round before `i` (zero before the first round). -/
def flipP (f : Fault P Q T → F2) (i : Fin (T + 2)) : Q → F2 :=
  if h : i.val = 0 then 0 else flip f ⟨i.val - 1, by omega⟩

/-- The data error accumulated up to round `i`. -/
def acc (f : Fault P Q T → F2) (i : Fin (T + 2)) : P → F2 :=
  ∑ j ∈ univ.filter (· ≤ i), data f j

/-- **The outgoing frame**: the data error accumulated before the perfect readout. -/
def final (f : Fault P Q T → F2) : P → F2 := ∑ j, data f j

theorem acc_last (f : Fault P Q T → F2) : acc f (Fin.last (T + 1)) = final f := by
  simp [acc, final, Fin.le_last]

theorem acc_zero (f : Fault P Q T → F2) : acc f 0 = data f 0 := by
  simp [acc, Finset.filter_eq']

theorem acc_pred (f : Fault P Q T → F2) (i : Fin (T + 2)) (hi : i.val ≠ 0) :
    acc f i = data f i + acc f ⟨i.val - 1, by omega⟩ := by
  have eq : univ.filter (· ≤ i) = insert i (univ.filter (· ≤ (⟨i.val - 1, by omega⟩ :
      Fin (T + 2)))) := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.le_def, Fin.ext_iff]
    omega
  rw [acc, eq, sum_insert]
  · rfl
  · simp only [mem_filter, mem_univ, true_and, Fin.le_def, not_le]
    omega

theorem final_add (f g : Fault P Q T → F2) : final (f + g) = final f + final g := by
  simp only [final, ← sum_add_distrib]
  rfl

variable [Fintype P] [Fintype Q]

/-- The weight of a fault history: one per data error and one per flipped report. -/
theorem hammingNorm_eq (f : Fault P Q T → F2) :
    hammingNorm f = ∑ j, hammingNorm (data f j) + ∑ j, hammingNorm (flip f j) := by
  simp only [hammingNorm, card_filter, Fintype.sum_sum_type, Fintype.sum_prod_type]
  rfl

omit [Fintype Q] in
theorem norm_sum_le (S : Finset (Fin (T + 2))) (f : Fault P Q T → F2) :
    hammingNorm (∑ j ∈ S, data f j) ≤ ∑ j ∈ S, hammingNorm (data f j) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert j S hj ih =>
    simp only [sum_insert hj]
    exact (hammingNorm_add_le _ _).trans (Nat.add_le_add_left ih _)

/-- The outgoing frame is no heavier than the fault history. -/
theorem norm_final_le (f : Fault P Q T → F2) : hammingNorm (final f) ≤ hammingNorm f := by
  rw [hammingNorm_eq]
  exact (norm_sum_le univ f).trans (Nat.le_add_right _ _)

end Records

variable {P Q O : Type*} [Fintype P] [Fintype Q] [Fintype O] [DecidableEq Q]
variable (A : Matrix Q P F2) (Lo : Matrix O P F2) (T : ℕ)

/-- The detector matrix: detector `(i, c)` is the change of check `c` between rounds `i - 1` and
`i` (for `i = 0`, its first value; for `i = T + 1`, the perfect readout against the last noisy
report). -/
def detMat : Matrix (Fin (T + 2) × Q) (Fault P Q T) F2 := fun k f =>
  match f with
  | .inl (j, q) => if j = k.1 then A k.2 q else 0
  | .inr (j, c) => if c = k.2 then
      (if j.val = k.1.val then 1 else 0) + (if j.val + 1 = k.1.val then 1 else 0)
    else 0

/-- The observables of the outgoing frame. -/
def obsMat : Matrix O (Fault P Q T) F2 := fun o f =>
  match f with
  | .inl (_, q) => Lo o q
  | .inr _ => 0

/-- **The decoding problem of the outgoing frame** of the checks `A` measured in `T + 1` noisy
rounds and then once perfectly. -/
def problem : DistProblem (Fin (T + 2) × Q) O (Fault P Q T) where
  H := detMat A T
  L := obsMat Lo T

variable {A Lo T}

omit [DecidableEq Q] [Fintype O] in
theorem obsMat_mulVec (f : Fault P Q T → F2) : obsMat Lo T *ᵥ f = Lo *ᵥ final f := by
  funext o
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, obsMat,
    zero_mul, sum_const_zero, add_zero, final, Finset.sum_apply]
  rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  rw [mul_sum]
  rfl

/-- The detector values of a fault history. -/
theorem detMat_mulVec (f : Fault P Q T → F2) (k : Fin (T + 2) × Q) :
    (detMat A T *ᵥ f) k = (A *ᵥ data f k.1) k.2 + flipE f k.1 k.2 + flipP f k.1 k.2 := by
  obtain ⟨i, c⟩ := k
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, detMat]
  have h1 : ∑ j : Fin (T + 2), ∑ q : P, (if j = i then A c q else 0) * f (.inl (j, q)) =
      ∑ q, A c q * data f i q := by
    rw [Fintype.sum_eq_single i (fun j hj => by simp [hj])]
    simp [data]
  have h2 : ∑ j : Fin (T + 1), ∑ c' : Q, (if c' = c then
      (if j.val = i.val then (1 : F2) else 0) + (if j.val + 1 = i.val then 1 else 0) else 0) *
        f (.inr (j, c')) = flipE f i c + flipP f i c := by
    have inner : ∀ j : Fin (T + 1), ∑ c' : Q, (if c' = c then
        (if j.val = i.val then (1 : F2) else 0) + (if j.val + 1 = i.val then 1 else 0) else 0) *
          f (.inr (j, c')) =
        ((if j.val = i.val then (1 : F2) else 0) + (if j.val + 1 = i.val then 1 else 0)) *
          flip f j c := by
      intro j
      rw [Fintype.sum_eq_single c (fun c' hc' => by simp [hc'])]
      simp [flip]
    simp only [inner, add_mul, sum_add_distrib]
    congr 1
    · unfold flipE
      split_ifs with hi
      · rw [Fintype.sum_eq_single ⟨i.val, hi⟩ (fun j hj => by
          have : j.val ≠ i.val := fun h => hj (Fin.ext h)
          simp [this])]
        simp
      · refine sum_eq_zero fun j _ => ?_
        have : j.val ≠ i.val := by omega
        simp [this]
    · unfold flipP
      split_ifs with hi
      · refine sum_eq_zero fun j _ => ?_
        have : j.val + 1 ≠ i.val := by omega
        simp [this]
      · rw [Fintype.sum_eq_single ⟨i.val - 1, by omega⟩ (fun j hj => by
          have : j.val + 1 ≠ i.val := fun h => hj (Fin.ext (by simp; omega))
          simp [this])]
        have : i.val - 1 + 1 = i.val := by omega
        simp [this]
  rw [h1, h2, add_assoc]

omit [Fintype P] [Fintype Q] [DecidableEq Q] in
/-- The flips of all noisy rounds, summed with and without the shift by one round. -/
theorem sum_flipE (f : Fault P Q T → F2) : ∑ i, flipE f i = ∑ j, flip f j := by
  rw [Fin.sum_univ_castSucc]
  simp only [flipE, Fin.val_castSucc, Fin.is_lt, ↓reduceDIte, Fin.val_last, lt_self_iff_false,
    add_zero]

omit [Fintype P] [Fintype Q] [DecidableEq Q] in
theorem sum_flipP (f : Fault P Q T → F2) : ∑ i, flipP f i = ∑ j, flip f j := by
  rw [Fin.sum_univ_succ]
  simp [flipP]

/-- **The perfect readout from the detectors.** The syndrome of the outgoing frame is the sum
over time of the detectors of each check. -/
theorem syndrome_final (f : Fault P Q T → F2) (c : Q) :
    (A *ᵥ final f) c = ∑ i, (detMat A T *ᵥ f) (i, c) := by
  simp only [detMat_mulVec, sum_add_distrib]
  have e1 : ∑ i, flipE f i c = ∑ j, flip f j c := by
    rw [← Finset.sum_apply, sum_flipE, Finset.sum_apply]
  have e2 : ∑ i, flipP f i c = ∑ j, flip f j c := by
    rw [← Finset.sum_apply, sum_flipP, Finset.sum_apply]
  rw [e1, e2, add_assoc, CharTwo.add_self_eq_zero, add_zero, final, Matrix.mulVec_sum,
    Finset.sum_apply]

omit [DecidableEq Q] in
variable (A) in
/-- `A` **protects the observables `Lo` to distance `d`**: every error invisible to `A` and
lighter than `d` is invisible to `Lo`. -/
def Protects (Lo : Matrix O P F2) (d : ℕ) : Prop :=
  ∀ v : P → F2, A *ᵥ v = 0 → hammingNorm v < d → Lo *ᵥ v = 0

/-- **Distance of the frame problem.** If the checks protect the observables to distance `d`,
the frame problem has distance `d`: a history with no detection event has a frame invisible to
the perfect readout, no heavier than the history. Unlike the parity of a merge there is no
time-like logical error: the frame does not depend on the report flips. -/
theorem distGE {d : ℕ} (hA : Protects A Lo d) : (problem A Lo T).DistGE d := by
  intro f ⟨hH, hL⟩
  change detMat A T *ᵥ f = 0 at hH
  change obsMat Lo T *ᵥ f ≠ 0 at hL
  rw [obsMat_mulVec] at hL
  by_contra small
  push Not at small
  apply hL
  refine hA _ ?_ ((norm_final_le f).trans_lt small)
  funext c
  rw [syndrome_final, Pi.zero_apply]
  exact sum_eq_zero fun i _ => by rw [hH]; rfl

/-! #### Degree -/

omit [Fintype P] [Fintype Q] in
private theorem card_times_le (i : Fin (T + 2)) :
    #(univ.filter fun j : Fin (T + 1) => j.val = i.val ∨ j.val + 1 = i.val) ≤ 2 := by
  have hsub : (univ.filter fun j : Fin (T + 1) => j.val = i.val ∨ j.val + 1 = i.val) ⊆
      (univ.filter fun j : Fin (T + 1) => j.val = i.val) ∪
        univ.filter fun j : Fin (T + 1) => j.val + 1 = i.val := by
    intro j hj
    simp only [mem_filter, mem_univ, true_and, mem_union] at hj ⊢
    exact hj
  have h1 : #(univ.filter fun j : Fin (T + 1) => j.val = i.val) ≤ 1 :=
    card_le_one.mpr fun a ha b hb => by
      simp only [mem_filter, mem_univ, true_and] at ha hb
      exact Fin.ext (by omega)
  have h2 : #(univ.filter fun j : Fin (T + 1) => j.val + 1 = i.val) ≤ 1 :=
    card_le_one.mpr fun a ha b hb => by
      simp only [mem_filter, mem_univ, true_and] at ha hb
      exact Fin.ext (by omega)
  exact (card_le_card hsub).trans ((card_union_le _ _).trans (by omega))

/-- Every detector involves at most `w + 2` fault locations when every check has weight at most
`w`. -/
theorem row_le {w : ℕ} (hw : A.RowWeightLe w) (k : Fin (T + 2) × Q) :
    hammingNorm ((detMat A T).row k) ≤ w + 2 := by
  classical
  obtain ⟨i, c⟩ := k
  have hsub : (univ.filter fun f => (detMat A T).row (i, c) f ≠ 0) ⊆
      ((univ.filter fun q => A c q ≠ 0).image fun q => (Sum.inl (i, q) : Fault P Q T)) ∪
        (univ.filter fun j : Fin (T + 1) => j.val = i.val ∨ j.val + 1 = i.val).image
          fun j => (Sum.inr (j, c) : Fault P Q T) := by
    intro f hf
    simp only [mem_filter, mem_univ, true_and, Matrix.row, detMat] at hf
    rcases f with ⟨j, q⟩ | ⟨j, c'⟩
    · dsimp only at hf
      refine mem_union_left _ (mem_image.mpr ⟨q, ?_, ?_⟩)
      · simp only [mem_filter, mem_univ, true_and]
        intro hq
        apply hf
        split_ifs <;> simp [hq]
      · by_cases hj : j = i
        · rw [hj]
        · simp [hj] at hf
    · dsimp only at hf
      refine mem_union_right _ (mem_image.mpr ⟨j, ?_, ?_⟩)
      · simp only [mem_filter, mem_univ, true_and]
        by_contra hn
        push Not at hn
        apply hf
        split_ifs <;> simp_all
      · by_cases hc : c' = c
        · rw [hc]
        · simp [hc] at hf
  calc hammingNorm ((detMat A T).row (i, c))
      ≤ #(((univ.filter fun q => A c q ≠ 0).image fun q => (Sum.inl (i, q) : Fault P Q T)) ∪
        (univ.filter fun j : Fin (T + 1) => j.val = i.val ∨ j.val + 1 = i.val).image
          fun j => (Sum.inr (j, c) : Fault P Q T)) := card_le_card hsub
    _ ≤ #(univ.filter fun q => A c q ≠ 0) +
        #(univ.filter fun j : Fin (T + 1) => j.val = i.val ∨ j.val + 1 = i.val) :=
      (card_union_le _ _).trans (add_le_add card_image_le card_image_le)
    _ ≤ w + 2 := add_le_add (hw c) (card_times_le i)

omit [Fintype P] in
/-- Every fault location triggers at most `max c 2` detectors when every site lies in at most
`c` checks. -/
theorem col_le {cw : ℕ} (hc : A.ColWeightLe cw) (f : Fault P Q T) :
    hammingNorm ((detMat A T).col f) ≤ max cw 2 := by
  classical
  rcases f with ⟨j, q⟩ | ⟨j, c⟩
  · have hsub : (univ.filter fun k => (detMat A T).col (.inl (j, q)) k ≠ 0) ⊆
        (univ.filter fun c => A c q ≠ 0).image fun c => (j, c) := by
      intro k hk
      have hk : detMat A T k (.inl (j, q)) ≠ 0 := (mem_filter.mp hk).2
      simp only [detMat] at hk
      refine mem_image.mpr ⟨k.2, ?_, ?_⟩
      · simp only [mem_filter, mem_univ, true_and]
        intro h0
        apply hk
        split_ifs <;> simp [h0]
      · by_cases hj : j = k.1
        · rw [hj]
        · simp [hj] at hk
    exact (card_le_card hsub).trans (card_image_le.trans ((hc q).trans (le_max_left _ _)))
  · have hsub : (univ.filter fun k => (detMat A T).col (.inr (j, c)) k ≠ 0) ⊆
        (univ.filter fun i : Fin (T + 2) => i.val = j.val ∨ j.val + 1 = i.val).image
          fun i => (i, c) := by
      intro k hk
      have hk : detMat A T k (.inr (j, c)) ≠ 0 := (mem_filter.mp hk).2
      simp only [detMat] at hk
      refine mem_image.mpr ⟨k.1, ?_, ?_⟩
      · simp only [mem_filter, mem_univ, true_and]
        by_contra hn
        push Not at hn
        apply hk
        split_ifs <;> simp_all [eq_comm]
      · by_cases hc' : c = k.2
        · rw [hc']
        · simp [hc'] at hk
    refine (card_le_card hsub).trans (card_image_le.trans ((?_ : _ ≤ 2).trans (le_max_right _ _)))
    have hsub2 : (univ.filter fun i : Fin (T + 2) => i.val = j.val ∨ j.val + 1 = i.val) ⊆
        (univ.filter fun i : Fin (T + 2) => i.val = j.val) ∪
          univ.filter fun i : Fin (T + 2) => j.val + 1 = i.val := by
      intro i hi
      simp only [mem_filter, mem_univ, true_and, mem_union] at hi ⊢
      exact hi
    have h1 : #(univ.filter fun i : Fin (T + 2) => i.val = j.val) ≤ 1 :=
      card_le_one.mpr fun a ha b hb => by
        simp only [mem_filter, mem_univ, true_and] at ha hb
        exact Fin.ext (by omega)
    have h2 : #(univ.filter fun i : Fin (T + 2) => j.val + 1 = i.val) ≤ 1 :=
      card_le_one.mpr fun a ha b hb => by
        simp only [mem_filter, mem_univ, true_and] at ha hb
        exact Fin.ext (by omega)
    exact (card_le_card hsub2).trans ((card_union_le _ _).trans (by omega))

instance [DecidableEq P] : DecidableRel (problem A Lo T).adjGraph.Adj :=
  DistProblem.instDecidableRelAdjGraph _

/-- **Degree of the frame problem.** Checks of weight `≤ w` with every site in `≤ c` checks give
a fault-adjacency graph of degree `≤ (w + 1) max c 2`. -/
theorem degree_le [DecidableEq P] {w cw : ℕ} (hw : A.RowWeightLe w) (hc : A.ColWeightLe cw)
    (f : Fault P Q T) :
    ((problem A Lo T).adjGraph.neighborFinset f).card ≤ (w + 1) * max cw 2 := by
  have h := (problem A Lo T).degree_adjGraph_le (r := w + 2) (c := max cw 2)
    (row_le hw) (col_le hc) f
  simpa using h

/-! #### The record and the decoder -/

omit [DecidableEq Q] in
variable (A) in
/-- The record of a fault history: the reported value of every check in every round, the round
`T + 1` being the perfect readout (the error-free values are zero). -/
def record (f : Fault P Q T → F2) : Fin (T + 2) → Q → F2 := fun i => A *ᵥ acc f i + flipE f i

omit [Fintype P] [Fintype Q] [DecidableEq Q] in
variable (T) in
/-- The detectors computed from a record: the change of every report between rounds. -/
def detect (r : Fin (T + 2) → Q → F2) : Fin (T + 2) × Q → F2 := fun k =>
  r k.1 k.2 + if h : k.1.val = 0 then 0 else r ⟨k.1.val - 1, by omega⟩ k.2

/-- **The decoder sees only the record.** The detectors of a fault history are computed from
its record. -/
theorem detect_record (f : Fault P Q T → F2) : detect T (record A f) = detMat A T *ᵥ f := by
  funext ⟨i, c⟩
  rw [detMat_mulVec]
  by_cases hi : i.val = 0
  · have : i = 0 := Fin.ext hi
    subst this
    simp [detect, record, acc_zero, flipP]
  · simp only [detect, hi, ↓reduceDIte, record, Pi.add_apply]
    rw [acc_pred f i hi, Matrix.mulVec_add, Pi.add_apply]
    have hE : flipE f ⟨i.val - 1, by omega⟩ c = flipP f i c := by
      simp only [flipE, flipP, hi, ↓reduceDIte, show i.val - 1 < T + 1 by omega]
    rw [hE]
    linear_combination (exp := 1) CharTwo.add_self_eq_zero ((A *ᵥ acc f ⟨i.val - 1, by omega⟩) c)

/-- **The residual of a consistent decoder.** For a consistent decoder, the frame of the
history plus the frame of the decoder's estimate is invisible to the perfect readout; it is
harmless exactly when the observables vanish on it. -/
theorem syndrome_residual {dec : Decoder (problem A Lo T)} (hdec : dec.IsConsistent)
    (f : Fault P Q T → F2) :
    A *ᵥ final (f + dec.decode ((problem A Lo T).H *ᵥ f)) = 0 := by
  funext c
  rw [syndrome_final, Pi.zero_apply]
  refine sum_eq_zero fun i _ => ?_
  change (detMat A T *ᵥ (f + dec.decode (detMat A T *ᵥ f))) (i, c) = 0
  have h := hdec f
  change detMat A T *ᵥ dec.decode (detMat A T *ᵥ f) = detMat A T *ᵥ f at h
  rw [Matrix.mulVec_add, h, Pi.add_apply, CharTwo.add_self_eq_zero]

theorem obs_residual (dec : Decoder (problem A Lo T)) (f : Fault P Q T → F2) :
    (problem A Lo T).L *ᵥ (f + dec.decode ((problem A Lo T).H *ᵥ f)) =
      Lo *ᵥ final (f + dec.decode ((problem A Lo T).H *ᵥ f)) :=
  obsMat_mulVec _

end FrameDem

namespace FrameDem

variable {P Q O : Type*} [Fintype P] [Fintype Q] [Fintype O] [DecidableEq Q]
variable {A : Matrix Q P F2} {Lo : Matrix O P F2} {T : ℕ}

/-- A history with no detection event has a frame invisible to the perfect readout. -/
theorem syndrome_final_eq_zero {f : Fault P Q T → F2} (hf : detMat A T *ᵥ f = 0) :
    A *ᵥ final f = 0 := by
  funext c
  rw [syndrome_final, Pi.zero_apply]
  exact sum_eq_zero fun i _ => by rw [hf]; rfl

end FrameDem

namespace SurfaceComputation

variable {Loc : Type*} {Ω : Type*} {path : Ω → Finset Loc}

/-- **A decoding failure has a cluster witness.** For a decoding problem of degree `≤ Δ` and
distance `d` on the locations `emb`, decoded by a cluster-halving (e.g. minimum-weight) decoder,
the event that the decoder leaves a logical residual on the faults of the run is witnessed with
weight `clusterBound |S| Δ d p`. -/
theorem witnessed_decoder {Con Obs S : Type*} [Fintype Con] [Fintype Obs] [Fintype S]
    [DecidableEq S] (Pb : DistProblem Con Obs S) [DecidableRel Pb.adjGraph.Adj]
    {dec : Decoder Pb} (hdec : dec.IsClusterHalving) {Δ d : ℕ}
    (hΔ : ∀ v, (Pb.adjGraph.neighborFinset v).card ≤ Δ) (hΔ1 : 1 ≤ Δ) (hdist : Pb.DistGE d)
    (hd : 1 ≤ d) (emb : S ↪ Loc) {p : ℝ} (hp : 0 ≤ p)
    (hr : 2 * Real.exp 1 * Δ * Real.sqrt p < 1) (loc : Ω → Finset S)
    (hloc : ∀ ω, (loc ω).map emb ⊆ path ω) :
    Witnessed path (fun _ => p) (univ.map emb)
      (fun ω => Pb.L *ᵥ (F2.indicator (loc ω) + dec.decode (Pb.H *ᵥ F2.indicator (loc ω))) ≠ 0)
      (clusterBound (Fintype.card S) Δ d p) := by
  refine Witnessed.ofCluster emb Pb.adjGraph hΔ hΔ1 hd hp hr loc hloc ?_
  intro ω hω
  obtain ⟨C, hdC, hconn, hhalf⟩ := hdec.exists_halfFaulty_cluster_of_fail hdist hω
  exact ⟨C, hdC, hconn, by rwa [F2.support_indicator] at hhalf⟩

theorem two_mul_clusterBound (V : ℝ) (Δ d : ℕ) (p : ℝ) :
    2 * clusterBound V Δ d p = clusterBound (2 * V) Δ d p := by
  unfold clusterBound
  ring

end SurfaceComputation

/-! ### The outgoing frame of the noisy `Z̄ Z̄` merge -/

namespace LatticeSurgery.Seam.Time.Detector

/-- Decidable equality of the slots of a merge (instance search does not find it unaided). -/
instance instDecidableEqSlotFrame (m T : ℕ) : DecidableEq (Slot m T) :=
  @instDecidableEqSum _ _
    (@instDecidableEqSum _ _ (inferInstanceAs (DecidableEq (Fin (T + 1) × Data m)))
      (inferInstanceAs (DecidableEq (Point m T))))
    (inferInstanceAs (DecidableEq (Patches m)))

end LatticeSurgery.Seam.Time.Detector

namespace SurfaceComputation

open LatticeSurgery LatticeSurgery.Seam LatticeSurgery.Seam.Noise LatticeSurgery.Seam.Time
  LatticeSurgery.Seam.Time.Detector
open LatticeSurgery.Seam.Persistent (shift)

variable {m T : ℕ}

private theorem hammingNorm_sumElim {α β : Type*} [Fintype α] [Fintype β] (a : α → F2)
    (b : β → F2) : hammingNorm (Sum.elim a b) = hammingNorm a + hammingNorm b := by
  simp only [hammingNorm, Finset.card_filter, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  congr 1

/-- Every inherited check of the two patches has weight at most `4`. -/
theorem capH_rowWeightLe (m : ℕ) : (capH m).RowWeightLe 4 := by
  intro k
  rcases k with k | k
  · have : (capH m).row (.inl k) =
        Sum.elim ((hgpHZ (openRepCheck m) (openRepCheck m)).row k) (0 : SurfaceQubit m → F2) := by
      funext q; rcases q with q | q <;> rfl
    rw [this, hammingNorm_sumElim, hammingNorm_zero, add_zero]
    exact rowWeightLe_hgpHZ_openRepCheck m k
  · have : (capH m).row (.inr k) =
        Sum.elim (0 : SurfaceQubit m → F2) ((hgpHZ (openRepCheck m) (openRepCheck m)).row k) := by
      funext q; rcases q with q | q <;> rfl
    rw [this, hammingNorm_sumElim, hammingNorm_zero, zero_add]
    exact rowWeightLe_hgpHZ_openRepCheck m k

/-- Every qubit of the two patches lies in at most `2` inherited checks. -/
theorem capH_colWeightLe (m : ℕ) : (capH m).ColWeightLe 2 := by
  intro q
  rcases q with q | q
  · have : (capH m).col (.inl q) =
        Sum.elim ((hgpHZ (openRepCheck m) (openRepCheck m)).col q)
          (0 : Fin (m + 1) × Fin m → F2) := by
      funext k; rcases k with k | k <;> rfl
    rw [this, hammingNorm_sumElim, hammingNorm_zero, add_zero]
    exact colWeightLe_hgpHZ_openRepCheck m q
  · have : (capH m).col (.inr q) =
        Sum.elim (0 : Fin (m + 1) × Fin m → F2)
          ((hgpHZ (openRepCheck m) (openRepCheck m)).col q) := by
      funext k; rcases k with k | k <;> rfl
    rw [this, hammingNorm_sumElim, hammingNorm_zero, zero_add]
    exact colWeightLe_hgpHZ_openRepCheck m q

/-- The inherited checks protect the logical classes of the two patches to distance `m + 1`. -/
theorem cap_protects (m : ℕ) : FrameDem.Protects (capH m) (capL m) (m + 1) := by
  intro v hH hw
  by_contra hL
  exact absurd (cap_distGE m v ⟨hH, hL⟩) (by omega)

/-- **The frame faults of the merge among its slots**: a data `X` on a patch qubit before noisy
round `j ≤ T`, the charged `X` after the split (`j = T + 1`), and a flip of an inherited report.
Data errors on the bridges and flips of seam reports do not reach the outgoing frame. -/
def frameEmb (m T : ℕ) : FrameDem.Fault (Patches m) (OldZ m) T ↪ Slot m T where
  toFun
    | .inl (j, q) => if h : j.val < T + 1 then .inl (.inl (⟨j.val, h⟩, .inl q)) else .inr q
    | .inr (j, r) => .inl (.inr (j, .inl r))
  inj' := by
    rintro (⟨j, q⟩ | ⟨j, r⟩) (⟨j', q'⟩ | ⟨j', r'⟩) h
    · dsimp only at h
      by_cases h1 : j.val < T + 1 <;> by_cases h2 : j'.val < T + 1
      · simp only [h1, h2, ↓reduceDIte, Sum.inl.injEq, Prod.mk.injEq, Fin.mk.injEq] at h
        rw [Fin.ext h.1, h.2]
      · simp [h1, h2] at h
      · simp [h1, h2] at h
      · simp only [h1, h2, ↓reduceDIte, Sum.inr.injEq] at h
        rw [h, show j = j' from Fin.ext (by omega)]
    · dsimp only at h
      by_cases h1 : j.val < T + 1 <;> simp [h1] at h
    · dsimp only at h
      by_cases h1 : j'.val < T + 1 <;> simp [h1] at h
    · simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at h
      rw [h.1, h.2]

/-- **The decoding problem of the outgoing frame of the merge**, on the slots of the merge: the
inherited checks of the two patches measured in the `T + 1` noisy rounds of the merge and then
once perfectly by the ideal syndrome measurement after the split. -/
noncomputable def outProblem (m T : ℕ) :
    DistProblem (Fin (T + 2) × OldZ m)
      (Fin (Module.finrank F2 (surfaceCode m).C_X.dual) ⊕
        Fin (Module.finrank F2 (surfaceCode m).C_X.dual)) (Slot m T) :=
  open scoped Classical in
  (FrameDem.problem (capH m) (capL m) T).pull (frameEmb m T)

noncomputable instance (m T : ℕ) : DecidableRel (outProblem m T).adjGraph.Adj :=
  DistProblem.instDecidableRelAdjGraph _

theorem outProblem_H_mulVec (f : Slot m T → F2) :
    (outProblem m T).H *ᵥ f = FrameDem.detMat (capH m) T *ᵥ (f ∘ frameEmb m T) :=
  DistProblem.pull_H_mulVec _ _ _

theorem outProblem_L_mulVec (f : Slot m T → F2) :
    (outProblem m T).L *ᵥ f = capL m *ᵥ FrameDem.final (f ∘ frameEmb m T) :=
  (DistProblem.pull_L_mulVec _ _ _).trans (FrameDem.obsMat_mulVec _)

/-- **Distance of the outgoing frame**: `m + 1`, whatever the number of rounds. -/
theorem outProblem_distGE (m T : ℕ) : (outProblem m T).DistGE (m + 1) :=
  DistProblem.pull_distGE _ _ (FrameDem.distGE (cap_protects m))

/-- **Degree of the outgoing frame**: at most `10`. -/
theorem outProblem_degree_le (m T : ℕ) (s : Slot m T) :
    ((outProblem m T).adjGraph.neighborFinset s).card ≤ 10 := by
  classical
  exact DistProblem.pull_degree_le _ _ (fun f => by
    simpa using FrameDem.degree_le (Lo := capL m) (T := T) (capH_rowWeightLe m)
      (capH_colWeightLe m) f) s

theorem comp_frameEmb_data (f : Slot m T → F2) (j : Fin (T + 1)) :
    FrameDem.data (f ∘ frameEmb m T) j.castSucc = patch ((history f).data j) := by
  funext q
  simp [FrameDem.data, frameEmb, history, patch, Fin.is_le]

theorem comp_frameEmb_last (f : Slot m T → F2) :
    FrameDem.data (f ∘ frameEmb m T) (Fin.last (T + 1)) = (history f).terminal := by
  funext q
  simp [FrameDem.data, frameEmb, history]

theorem comp_frameEmb_flip (f : Slot m T → F2) (j : Fin (T + 1)) :
    FrameDem.flip (f ∘ frameEmb m T) j = (history f).flip j ∘ Sum.inl := by
  funext r
  simp [FrameDem.flip, frameEmb, history]

/-- **The outgoing frame of the merge is the frame of the frame problem.** -/
theorem final_comp_frameEmb (f : Slot m T → F2) :
    FrameDem.final (f ∘ frameEmb m T) = outgoing (history f) := by
  rw [FrameDem.final, Fin.sum_univ_castSucc, comp_frameEmb_last, outgoing, add_comm]
  congr 1
  simp only [comp_frameEmb_data, lastData, accumulated, Fin.le_last, filter_true_of_mem,
    mem_univ, forall_const, patch]
  funext q
  simp [Finset.sum_apply]

theorem acc_comp_frameEmb (f : Slot m T → F2) :
    ∀ (n : ℕ) (hn : n < T + 1), FrameDem.acc (f ∘ frameEmb m T) ⟨n, by omega⟩ =
      patch (accumulated (history f) ⟨n, hn⟩)
  | 0, _ => by
    rw [show (⟨0, _⟩ : Fin (T + 2)) = 0 from rfl, FrameDem.acc_zero,
      show (⟨0, _⟩ : Fin (T + 1)) = 0 from rfl, accumulated_zero, ← comp_frameEmb_data]
    rfl
  | n + 1, hn => by
    have ih := acc_comp_frameEmb f n (by omega)
    rw [FrameDem.acc_pred _ _ (by simp), show (⟨n + 1, hn⟩ : Fin (T + 1)) =
      (⟨n, by omega⟩ : Fin T).succ from rfl, accumulated_succ]
    simp only [add_tsub_cancel_right] at ih ⊢
    rw [ih]
    have hnT : n < T := by omega
    funext q
    simp [FrameDem.data, frameEmb, history, patch, hnT, Fin.succ, Fin.castSucc]

/-- The record of the merge as seen by the frame decoder: the inherited part of the noisy
reports of the `T + 1` rounds, then the syndrome `w` of the ideal measurement after the split. -/
def frameRecord (o : Tape m T) (w : Early.OldWord m) : Fin (T + 2) → OldZ m → F2 :=
  fun i => if h : i.val < T + 1 then o ⟨i.val, h⟩ ∘ Sum.inl else w

/-- The detectors of the outgoing frame computed from the record of the merge. -/
def frameDetect (o : Tape m T) (w : Early.OldWord m) : Fin (T + 2) × OldZ m → F2 :=
  FrameDem.detect T (frameRecord o w)

/-- **The frame decoder sees only the record.** On every attainable transcript of the merge
(the tape of the history for some latent seam word `s`) and the true final syndrome, the
detectors computed from the record are the detectors of the fault history. -/
theorem frameDetect_tape (f : Slot m T → F2) (s : Rows m) :
    frameDetect (tape (history f) s) (Early.oldWord (outgoing (history f))) =
      (outProblem m T).H *ᵥ f := by
  rw [outProblem_H_mulVec, ← FrameDem.detect_record, frameDetect]
  congr 1
  funext i r
  unfold frameRecord FrameDem.record
  split_ifs with hi
  · have hacc := acc_comp_frameEmb f i.val hi
    rw [show (⟨i.val, by omega⟩ : Fin (T + 2)) = i from rfl] at hacc
    rw [hacc]
    simp only [tape, expected, Function.comp_apply, Pi.add_apply, Sum.elim_inl, FrameDem.flipE,
      hi, ↓reduceDIte, comp_frameEmb_flip, capH_mulVec]
  · have hi' : i = Fin.last (T + 1) := Fin.ext (by simp; omega)
    subst hi'
    rw [FrameDem.acc_last, final_comp_frameEmb, capH_mulVec]
    simp [FrameDem.flipE]

/-- The correction of the outgoing frame computed from the record: the frame of the decoder's
estimate of the fault history. -/
noncomputable def frameCorrection (dec : Decoder (outProblem m T)) (o : Tape m T)
    (w : Early.OldWord m) : Early.Word m :=
  outgoing (history (dec.decode (frameDetect o w)))

/-- **The Kraus operator of the spacetime frame decoder**: project onto the measured syndrome
`w`, then apply the frame correction computed from the whole record. -/
noncomputable def frameKraus (dec : Decoder (outProblem m T)) (o : Tape m T)
    (w : Early.OldWord m) : Matrix (Early.Word m) (Early.Word m) ℂ :=
  shift (frameCorrection dec o w) * synProj w

/-- **The failure event of the frame decoder** on the fault history `f`: the residual of the
decoder's estimate flips a logical class of the two patches. -/
def FrameFails (dec : Decoder (outProblem m T)) (f : Slot m T → F2) : Prop :=
  (outProblem m T).L *ᵥ (f + dec.decode ((outProblem m T).H *ᵥ f)) ≠ 0

theorem outgoing_history_add (f g : Slot m T → F2) :
    outgoing (history (f + g)) = outgoing (history f) + outgoing (history g) := by
  rw [← final_comp_frameEmb, ← final_comp_frameEmb, ← final_comp_frameEmb, ← FrameDem.final_add]
  rfl

/-- **The frame decoder on a branch of the merge.** If the frame decoder does not fail on the
fault history `f`, then on every attainable transcript, on the state `X^{outgoing} φ` left by
the merge (`φ` encoded) it returns `φ` on the branch of the true final syndrome and `0` on every
other branch. -/
theorem frameKraus_shift (dec : Decoder (outProblem m T)) {f : Slot m T → F2}
    (good : ¬ FrameFails dec f) (s : Rows m) (w : Early.OldWord m) {φ : Early.Word m → ℂ}
    (hφ : φ ∈ (incoming m).codeSpace) :
    frameKraus dec (tape (history f) s) w *ᵥ (shift (outgoing (history f)) *ᵥ φ) =
      (if Early.oldWord (outgoing (history f)) = w then (1 : ℂ) else 0) • φ := by
  classical
  rw [frameKraus, ← Matrix.mulVec_mulVec, synProj_shift hφ]
  split_ifs with hw
  · subst hw
    rw [one_smul, frameCorrection, frameDetect_tape, Matrix.mulVec_mulVec, ← map_mul,
      ← GenPauli.ofX_add]
    have e : outgoing (history (dec.decode ((outProblem m T).H *ᵥ f))) + outgoing (history f) =
        FrameDem.final ((f + dec.decode ((outProblem m T).H *ᵥ f)) ∘ frameEmb m T) := by
      rw [final_comp_frameEmb, outgoing_history_add, add_comm]
    have hL : capL m *ᵥ (outgoing (history (dec.decode ((outProblem m T).H *ᵥ f))) +
        outgoing (history f)) = 0 := by
      have h := not_not.mp good
      rwa [outProblem_L_mulVec, ← e] at h
    rw [capL_mulVec_eq_zero_iff] at hL
    exact StabCode.mem_codeSpace.mp hφ _ (ofX_mem_incoming hL.1 hL.2)
  · simp

variable {Ω : Type*}

/-- The fault history of a merge whose faulty slots on run `ω` are `loc ω`. -/
def mergeHistory (loc : Ω → Finset (Slot m T)) (ω : Ω) : History m T :=
  history (F2.indicator (loc ω))

theorem mergeZZFails_iff_bad (alg : Selection) (loc : Ω → Finset (Slot m T)) (ω : Ω) :
    mergeZZFails alg loc ω ↔ Bad alg (mergeHistory loc ω) := by
  unfold mergeZZFails mergeHistory
  congr!

/-- **A fault-tolerant `Z̄ Z̄` merge step**: the noisy merge-and-split of
`LatticeSurgery.Seam.Time.finished` on the fault history of the faulty slots `loc ω`, transcript
`o ω` and bridge word `t ω`, followed by the ideal syndrome measurement (syndrome `w ω`) and the
correction of the outgoing frame computed by the **spacetime** decoder `dec` from the whole
record. Its ideal operation is the Lüders projector for the decoded outcome; it fails when the
decoded parity can be wrong (`mergeZZFails`) or the frame decoder fails (`FrameFails`). -/
noncomputable def mergeStepFT (alg : Selection) (dec : Decoder (outProblem m T))
    (loc : Ω → Finset (Slot m T)) (o : Ω → Tape m T) (t : Ω → Fin m → F2)
    (w : Ω → Early.OldWord m) : Step Ω (Early.Word m) (incoming m).codeSpace where
  op ω := frameKraus dec (o ω) (w ω) * finished (mergeHistory loc ω) (o ω) (t ω)
  ideal ω := Split.parityProj m (alg.label (o ω))
  fails ω := mergeZZFails alg loc ω ∨ FrameFails dec (F2.indicator (loc ω))
  needs _ := True
  law ω hf _ := by
    push Not at hf
    obtain ⟨hgood, hframe⟩ := hf
    refine ⟨(if o ω = tape (mergeHistory loc ω) (seed (mergeHistory loc ω) (o ω)) then
        Split.scalar (seed (mergeHistory loc ω) (o ω) + syndrome (lastData (mergeHistory loc ω)))
          (t ω) else 0) *
        (if Early.oldWord (outgoing (mergeHistory loc ω)) = w ω then 1 else 0), fun ψ hψ => ?_⟩
    rw [← Matrix.mulVec_mulVec,
      good_branch alg (mergeHistory loc ω) ((mergeZZFails_iff_bad alg loc ω).not.mp hgood) _ _ hψ,
      Matrix.mulVec_smul]
    by_cases hfit : o ω = tape (mergeHistory loc ω) (seed (mergeHistory loc ω) (o ω))
    · have key := frameKraus_shift dec hframe (seed (mergeHistory loc ω) (o ω)) (w ω)
        (Split.projected_mem (alg.label (o ω)) hψ)
      rw [show history (F2.indicator (loc ω)) = mergeHistory loc ω from rfl, ← hfit] at key
      rw [key, smul_smul]
    · rw [ite_eq_right hfit, zero_smul, zero_mul, zero_smul]
  maps _ ψ hψ := Split.projected_mem _ hψ

variable {Loc : Type*} {path : Ω → Finset Loc}

/-- **The outgoing frame of the merge has a cluster witness**: with a cluster-halving (e.g.
minimum-weight) spacetime decoder, the frame decoder fails with weight
`clusterBound |Slot m T| 10 (m + 1) p`. -/
theorem witnessed_frame (dec : Decoder (outProblem m T)) (hdec : dec.IsClusterHalving)
    (emb : Slot m T ↪ Loc) {p : ℝ} (hp : 0 ≤ p) (hr : 2 * Real.exp 1 * 10 * Real.sqrt p < 1)
    (loc : Ω → Finset (Slot m T)) (hloc : ∀ ω, (loc ω).map emb ⊆ path ω) :
    Witnessed path (fun _ => p) (univ.map emb) (fun ω => FrameFails dec (F2.indicator (loc ω)))
      (clusterBound (Fintype.card (Slot m T)) 10 (m + 1) p) := by
  classical
  exact witnessed_decoder (outProblem m T) hdec (outProblem_degree_le m T) (by norm_num)
    (outProblem_distGE m T) (by omega) emb hp (by exact_mod_cast hr) loc hloc

/-- **The fault-tolerant merge step is witnessed**: both the parity and the outgoing frame,
with weight `clusterBound V 10 (min (m + 1) (T + 1)) p + clusterBound V 10 (m + 1) p`,
`V = |Slot m T|`. -/
theorem witnessed_mergeStepFT (alg : Selection)
    (dec : Decoder (outProblem m T)) (hdec : dec.IsClusterHalving) (emb : Slot m T ↪ Loc)
    {p : ℝ} (hp : 0 ≤ p) (hr : 2 * Real.exp 1 * 10 * Real.sqrt p < 1)
    (loc : Ω → Finset (Slot m T)) (hloc : ∀ ω, (loc ω).map emb ⊆ path ω) (o : Ω → Tape m T)
    (t : Ω → Fin m → F2) (w : Ω → Early.OldWord m) :
    Witnessed path (fun _ => p) (univ.map emb) (mergeStepFT alg dec loc o t w).fails
      (clusterBound (Fintype.card (Slot m T)) 10 (LatticeSurgery.Seam.Time.distance m T) p +
        clusterBound (Fintype.card (Slot m T)) 10 (m + 1) p) := by
  classical
  exact ((witnessed_mergeZZ alg m T emb hp hr loc hloc).or (fun _ => hp)
    (witnessed_frame dec hdec emb hp hr loc hloc)).mono (by rw [union_self]) (fun _ h => h) le_rfl

/-- **The fault-tolerant merge at distance `d` has the uniform bound**: two distance-`d`
patches merged over `d` noisy rounds (`m = T = d - 1`), `Δ ≥ 10`, `c ≥ 24`. -/
theorem witnessed_mergeStepFT_uniform (alg : Selection) {d : ℕ} (hd : 1 ≤ d)
    (dec : Decoder (outProblem (d - 1) (d - 1))) (hdec : dec.IsClusterHalving)
    (emb : Slot (d - 1) (d - 1) ↪ Loc) {Δ : ℕ} (hΔ : 10 ≤ Δ) {c : ℝ} (hc : 24 ≤ c) {p : ℝ}
    (hp : 0 ≤ p) (hr : 2 * Real.exp 1 * Δ * Real.sqrt p < 1)
    (loc : Ω → Finset (Slot (d - 1) (d - 1))) (hloc : ∀ ω, (loc ω).map emb ⊆ path ω)
    (o : Ω → Tape (d - 1) (d - 1)) (t : Ω → Fin (d - 1) → F2) (w : Ω → Early.OldWord (d - 1)) :
    Witnessed path (fun _ => p) (univ.map emb) (mergeStepFT alg dec loc o t w).fails
      (uniformBound c Δ p d) := by
  obtain ⟨hdist, hcard⟩ := mergeZZ_card_le d hd
  have h := witnessed_mergeStepFT (path := path) alg dec hdec emb hp
    (by exact_mod_cast rate_le_of_le hΔ hr) loc hloc o t w
  rw [hdist] at h
  refine h.mono subset_rfl (fun _ h => h) ?_
  have hV0 : (0 : ℝ) ≤ Fintype.card (Slot (d - 1) (d - 1)) := by positivity
  have hb1 : clusterBound (Fintype.card (Slot (d - 1) (d - 1))) 10 d p ≤
      uniformBound 12 Δ p d := clusterBound_le_uniform hV0 hcard (by norm_num) hΔ hd hr
  have hb2 : clusterBound (Fintype.card (Slot (d - 1) (d - 1))) 10 (d - 1 + 1) p ≤
      uniformBound 12 Δ p d := clusterBound_mono hV0 hcard (by norm_num) hΔ hd (by omega) hr
  have hu : 2 * uniformBound 12 Δ p d ≤ uniformBound c Δ p d := by
    rw [uniformBound, uniformBound, two_mul_clusterBound]
    exact clusterBound_mono (by positivity)
      (by nlinarith [pow_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d) 3]) (by omega) le_rfl hd
      le_rfl hr
  linarith

/-! ### Memory under phenomenological noise -/

/-- The fault locations of `T + 1` noisy rounds of the inherited checks of the two patches
followed by a perfect readout. -/
abbrev MemSlot (m T : ℕ) := FrameDem.Fault (Patches m) (OldZ m) T

/-- **The decoding problem of noisy memory** on the two patches: the frame problem of the
inherited checks. -/
noncomputable abbrev memProblem (m T : ℕ) := FrameDem.problem (capH m) (capL m) T

theorem memProblem_distGE (m T : ℕ) : (memProblem m T).DistGE (m + 1) :=
  FrameDem.distGE (cap_protects m)

theorem memProblem_degree_le (m T : ℕ) (f : MemSlot m T) :
    ((memProblem m T).adjGraph.neighborFinset f).card ≤ 10 := by
  simpa using FrameDem.degree_le (Lo := capL m) (T := T) (capH_rowWeightLe m)
    (capH_colWeightLe m) f

/-- The rounds of noisy memory on run with fault history `f` and reports `o`: in round `i` the
data error `data f i`, then the projective measurement of the inherited checks, whose outcome is
reported as `o i` (the true outcome is `o i + flip f i`). -/
noncomputable def memRounds (f : MemSlot m T → F2) (o : Fin (T + 1) → Early.OldWord m) :
    Fin (T + 1) → Matrix (Early.Word m) (Early.Word m) ℂ :=
  fun i => Fin.induction (motive := fun _ => Matrix (Early.Word m) (Early.Word m) ℂ)
    (synProj (o 0 + FrameDem.flip f 0) * shift (FrameDem.data f 0))
    (fun j M => synProj (o j.succ + FrameDem.flip f j.succ) *
      (shift (FrameDem.data f j.succ.castSucc) * M)) i

private theorem shift_shift (a b : Early.Word m) (φ : Early.Word m → ℂ) :
    shift a *ᵥ (shift b *ᵥ φ) = shift (a + b) *ᵥ φ := by
  rw [Matrix.mulVec_mulVec, ← map_mul, ← GenPauli.ofX_add]

private theorem syn_eq_iff (o fl s : Early.OldWord m) : s = o + fl ↔ o = s + fl := by
  constructor <;> intro h <;> rw [h] <;> funext r <;> simp only [Pi.add_apply] <;>
    rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]

/-- **The rounds of noisy memory on an encoded state**: the accumulated `X` error, on the
branch on which every report is the record of the fault history, and `0` otherwise. -/
theorem memRounds_apply (f : MemSlot m T → F2) (o : Fin (T + 1) → Early.OldWord m)
    {ψ : Early.Word m → ℂ} (hψ : ψ ∈ (incoming m).codeSpace) (i : Fin (T + 1)) :
    memRounds f o i *ᵥ ψ = (if ∀ j ≤ i, o j = FrameDem.record (capH m) f j.castSucc then
      (1 : ℂ) else 0) • (shift (FrameDem.acc f i.castSucc) *ᵥ ψ) := by
  have hrec (j : Fin (T + 1)) : FrameDem.record (capH m) f j.castSucc =
      Early.oldWord (FrameDem.acc f j.castSucc) + FrameDem.flip f j := by
    rw [FrameDem.record, capH_mulVec]
    congr 1
    simp only [FrameDem.flipE, Fin.val_castSucc, Fin.is_lt, ↓reduceDIte]
  induction i using Fin.induction with
  | zero =>
    simp only [memRounds, Fin.induction_zero]
    rw [← Matrix.mulVec_mulVec, synProj_shift hψ]
    have hacc : FrameDem.acc f (0 : Fin (T + 1)).castSucc = FrameDem.data f 0 :=
      FrameDem.acc_zero f
    have hall : (∀ j ≤ (0 : Fin (T + 1)), o j = FrameDem.record (capH m) f j.castSucc) ↔
        Early.oldWord (FrameDem.data f 0) = o 0 + FrameDem.flip f 0 := by
      rw [syn_eq_iff, ← hacc, ← hrec]
      simp only [Fin.le_zero_iff, forall_eq]
    rw [hacc]
    by_cases h : Early.oldWord (FrameDem.data f 0) = o 0 + FrameDem.flip f 0
    · rw [ite_eq_left h, ite_eq_left (hall.mpr h), one_smul]
    · rw [ite_eq_right h, ite_eq_right (fun hh => h (hall.mp hh)), zero_smul]
  | succ j ih =>
    have hM : memRounds f o j.succ = synProj (o j.succ + FrameDem.flip f j.succ) *
        (shift (FrameDem.data f j.succ.castSucc) * memRounds f o j.castSucc) := by
      simp only [memRounds, Fin.induction_succ]
    rw [hM, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul,
      Matrix.mulVec_smul, shift_shift]
    have hacc : FrameDem.data f j.succ.castSucc + FrameDem.acc f j.castSucc.castSucc =
        FrameDem.acc f j.succ.castSucc := by
      rw [FrameDem.acc_pred f j.succ.castSucc (by simp)]
      congr 2
    rw [hacc, synProj_shift hψ]
    have hall : (∀ k ≤ j.succ, o k = FrameDem.record (capH m) f k.castSucc) ↔
        (∀ k ≤ j.castSucc, o k = FrameDem.record (capH m) f k.castSucc) ∧
          o j.succ = FrameDem.record (capH m) f j.succ.castSucc := by
      constructor
      · intro h
        exact ⟨fun k hk => h k (hk.trans (Fin.castSucc_le_succ j)), h _ le_rfl⟩
      · rintro ⟨h1, h2⟩ k hk
        rcases (Fin.le_iff_val_le_val.mp hk).lt_or_eq with hlt | heq
        · exact h1 k (Fin.le_iff_val_le_val.mpr (by simp at hlt ⊢; omega))
        · rw [show k = j.succ from Fin.ext heq]
          exact h2
    have hstep : o j.succ = FrameDem.record (capH m) f j.succ.castSucc ↔
        Early.oldWord (FrameDem.acc f j.succ.castSucc) = o j.succ + FrameDem.flip f j.succ := by
      rw [syn_eq_iff, hrec]
    by_cases h1 : ∀ k ≤ j.castSucc, o k = FrameDem.record (capH m) f k.castSucc
    · rw [ite_eq_left h1, one_smul]
      by_cases h2 : Early.oldWord (FrameDem.acc f j.succ.castSucc) =
          o j.succ + FrameDem.flip f j.succ
      · rw [ite_eq_left h2, ite_eq_left (hall.mpr ⟨h1, hstep.mpr h2⟩), one_smul]
      · rw [ite_eq_right h2, ite_eq_right (fun hh => h2 (hstep.mp (hall.mp hh).2)), zero_smul]
    · rw [ite_eq_right h1, ite_eq_right (fun hh => h1 (hall.mp hh).1)]
      simp

/-- The record of noisy memory seen by the decoder: the reports, then the perfect readout. -/
def memRecord (o : Fin (T + 1) → Early.OldWord m) (w : Early.OldWord m) :
    Fin (T + 2) → OldZ m → F2 :=
  fun i => if h : i.val < T + 1 then o ⟨i.val, h⟩ else w

/-- **The decoder of noisy memory**: project onto the measured syndrome `w`, then apply the
frame of the decoder's estimate from the detectors of the whole record. -/
noncomputable def memKraus (dec : Decoder (memProblem m T)) (o : Fin (T + 1) → Early.OldWord m)
    (w : Early.OldWord m) : Matrix (Early.Word m) (Early.Word m) ℂ :=
  shift (FrameDem.final (dec.decode (FrameDem.detect T (memRecord o w)))) * synProj w

/-- The failure event of the memory decoder on the fault history `f`. -/
def MemFails (dec : Decoder (memProblem m T)) (f : MemSlot m T → F2) : Prop :=
  (memProblem m T).L *ᵥ (f + dec.decode ((memProblem m T).H *ᵥ f)) ≠ 0

/-- **A memory step under phenomenological noise**: `T + 1` rounds of data errors and noisy
inherited syndrome measurements with the fault history of the faulty locations `loc ω` and
reports `o ω`, a data error after the last round, the perfect syndrome measurement (outcome
`w ω`) and the correction computed by the spacetime decoder `dec`. Its ideal operation is the
identity; it fails when the decoder leaves a logical residual. -/
noncomputable def memoryStepFT (dec : Decoder (memProblem m T)) (loc : Ω → Finset (MemSlot m T))
    (o : Ω → Fin (T + 1) → Early.OldWord m) (w : Ω → Early.OldWord m) :
    Step Ω (Early.Word m) (incoming m).codeSpace where
  op ω := memKraus dec (o ω) (w ω) * (shift (FrameDem.data (F2.indicator (loc ω))
    (Fin.last (T + 1))) * memRounds (F2.indicator (loc ω)) (o ω) (Fin.last T))
  ideal _ := 1
  fails ω := MemFails dec (F2.indicator (loc ω))
  needs _ := True
  law ω hf _ := by
    set f := F2.indicator (loc ω) with hfdef
    refine ⟨(if ∀ j ≤ Fin.last T, o ω j = FrameDem.record (capH m) f j.castSucc then
      (1 : ℂ) else 0) * (if Early.oldWord (FrameDem.final f) = w ω then 1 else 0),
      fun ψ hψ => ?_⟩
    rw [Matrix.one_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, memRounds_apply f _ hψ,
      Matrix.mulVec_smul, Matrix.mulVec_smul, shift_shift]
    have hlast : FrameDem.data f (Fin.last (T + 1)) + FrameDem.acc f (Fin.last T).castSucc =
        FrameDem.final f := by
      rw [← FrameDem.acc_last, FrameDem.acc_pred f (Fin.last (T + 1)) (by simp)]
      congr 2
    rw [hlast, memKraus, ← Matrix.mulVec_mulVec, synProj_shift hψ]
    by_cases h1 : ∀ j ≤ Fin.last T, o ω j = FrameDem.record (capH m) f j.castSucc
    · rw [ite_eq_left h1, one_smul, one_mul]
      by_cases h2 : Early.oldWord (FrameDem.final f) = w ω
      · rw [ite_eq_left h2, ite_eq_left h2, one_smul, shift_shift]
        have hrec : memRecord (o ω) (w ω) = FrameDem.record (capH m) f := by
          funext i
          unfold memRecord
          split_ifs with hi
          · rw [h1 ⟨i.val, hi⟩ (Fin.le_last _)]
            rfl
          · have : i = Fin.last (T + 1) := Fin.ext (by simp; omega)
            subst this
            rw [← h2]
            simp [FrameDem.record, FrameDem.flipE, FrameDem.acc_last, capH_mulVec]
        rw [hrec, FrameDem.detect_record]
        have hL : capL m *ᵥ (FrameDem.final (dec.decode ((memProblem m T).H *ᵥ f)) +
            FrameDem.final f) = 0 := by
          have h := not_not.mp hf
          rw [FrameDem.obs_residual, FrameDem.final_add] at h
          rwa [add_comm (FrameDem.final f)] at h
        rw [capL_mulVec_eq_zero_iff] at hL
        exact StabCode.mem_codeSpace.mp hψ _ (ofX_mem_incoming hL.1 hL.2)
      · rw [ite_eq_right h2, ite_eq_right h2, zero_smul, Matrix.mulVec_zero]
    · rw [ite_eq_right h1, zero_smul, zero_mul, zero_smul]
  maps _ ψ hψ := by simpa using hψ

/-- **Noisy memory has a cluster witness**: with a cluster-halving (e.g. minimum-weight)
spacetime decoder, a memory step fails with weight `clusterBound |MemSlot m T| 10 (m + 1) p`. -/
theorem witnessed_memoryStepFT (dec : Decoder (memProblem m T)) (hdec : dec.IsClusterHalving)
    (emb : MemSlot m T ↪ Loc) {p : ℝ} (hp : 0 ≤ p) (hr : 2 * Real.exp 1 * 10 * Real.sqrt p < 1)
    (loc : Ω → Finset (MemSlot m T)) (hloc : ∀ ω, (loc ω).map emb ⊆ path ω)
    (o : Ω → Fin (T + 1) → Early.OldWord m) (w : Ω → Early.OldWord m) :
    Witnessed path (fun _ => p) (univ.map emb) (memoryStepFT dec loc o w).fails
      (clusterBound (Fintype.card (MemSlot m T)) 10 (m + 1) p) :=
  witnessed_decoder (memProblem m T) hdec (memProblem_degree_le m T) (by norm_num)
    (memProblem_distGE m T) (by omega) emb hp (by exact_mod_cast hr) loc hloc

/-! ### No unwitnessed residual -/

/-- The minimum-weight decoders of the frame problems are cluster-halving: the hypotheses of the
witnesses above are satisfiable. -/
theorem outProblem_minWeight_clusterHalving (m T : ℕ) :
    (outProblem m T).minWeightDecoder.IsClusterHalving :=
  (DistProblem.isMinWeight_minWeightDecoder _).isClusterHalving

theorem memProblem_minWeight_clusterHalving (m T : ℕ) :
    (memProblem m T).minWeightDecoder.IsClusterHalving := by
  classical
  exact (DistProblem.isMinWeight_minWeightDecoder _).isClusterHalving

open scoped Classical in
/-- **Runs of fully witnessed steps.** If the failure of every step is witnessed with weight `β`
(as for `mergeStepFT` and `memoryStepFT`) and the magic slots have slot bound `u`, the run fails
to implement the ideal operation selected by its record with probability at most
`G β + nT u`: the residual term `Prob(R)` of `Step.prob_runWrong_le` is gone. -/
theorem Step.prob_runWrong_le_of_witnessed {V : Type*} [Fintype V] [DecidableEq V]
    {S : Submodule ℂ (V → ℂ)} [Fintype Loc] [DecidableEq Loc] [Fintype Ω] {ρ : Loc → ℝ}
    (hρ : ∀ l, 0 ≤ ρ l) {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω)
    (noise : IsLocalStochastic (pathLaw path μ) ρ) (l : List (Step Ω V S)) {nT : ℕ}
    (slotRegion : Fin nT → Finset Loc) (slot : Fin nT → Ω → Distillation.Outcome)
    (hneeds : ∀ g ∈ l, ∀ ω, (∀ j, slot j ω = .good) → g.needs ω)
    (region : Fin l.length → Finset Loc) {β u : ℝ}
    (hW : ∀ i, Witnessed path ρ (region i) (l.get i).fails β)
    (hslot : ∀ j, SlotBound path ρ (slotRegion j) (slot j) u) :
    ∑ ω with RunWrong l ω, μ ω ≤ l.length * β + nT * u := by
  have h := Step.prob_runWrong_le hρ hμ noise l slotRegion slot hneeds region
    (fun i => (l.get i).fails) hW (fun _ => False) (fun _ _ h => Or.inl h) hslot
  simpa using h

end SurfaceComputation
