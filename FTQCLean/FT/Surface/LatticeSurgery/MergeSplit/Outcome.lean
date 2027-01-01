/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Magic.Injection.CornerCircuit
import FTQCLean.FT.Decoding.UnionFind.FowlerGraph

/-!
# Joint measurement of two patches by merge and split: the outcome

Two rectangular patches of the surface code are the rows `X ≤ k` and `X > k` of data qubits of the
patch of `Circuit.lean`. They are merged by `T + 1` rounds of the printed circuit of Fowler
(`1206.0800v2`) on the whole patch. The checks `(k + 1, Y)` of the basis `b`, on the *seam*, belong
to none of the patches. Their product is the product of the logical operators of the basis `b` of
the two patches, so the parity of their first outcomes measures `Z ⊗ Z` (basis `Z`) or `X ⊗ X`
(basis `X`). After the merge the patches are split: the seam checks stop.

This file treats the errors that the checks of the basis `b` see. The detectors are those of the
memory experiment **without the seam checks at both ends**: their first outcomes are random, and
after the split they are not measured (`SeamDet`). There are three observables: the logical
operators of the basis `b` of the two patches at the end, and the outcome of the joint measurement.

For depolarizing noise of rate `p < 1/980` on every operation and one matching decoder, with
`ρ = √(980 p)`:

* `patchFail_le`: the logical operator of a patch fails with probability at most
  `5 (T + 2) (m + 1) ρ ^ d / (1 - ρ)`, where `d` is the distance of the patch, `k + 1` or `m - k`;
* `outcomeFail_le`: the outcome of the joint measurement fails with probability at most
  `5 (m + 1) (ρ ^ (T + 1) + ρ ^ min (k + 1) (m - k)) / (1 - ρ)`. The first term is the
  **time-like** failure, a chain of errors from the first to the last round of the seam, and the
  second one the **space-like** failure, a chain from the seam to the side of a patch.

The library also has circuit-level theorems for lattice surgery of rotated patches with cluster
bounds (`FT/CircuitTV/SurgeryJoint.lean`), which include the rounds before the merge and after the
split. Here the bounds are from path counting, with explicit constants.
-/

open Finset Matrix QuantumCircuit ComposableFT

namespace FowlerCircuit

variable {m T : ℕ} {b : CheckBasis} {k : ℕ}

/-! ### Detectors and observables -/

/-- The checks on the seam in the first round and after the last round. -/
def IsSeamEnd (k : ℕ) (d : Det m T) : Prop := d.2.1.val = k ∧ (d.1.val = 0 ∨ d.1.val = T + 1)

instance : DecidablePred (IsSeamEnd k : Det m T → Prop) := fun _ =>
  inferInstanceAs (Decidable (_ ∧ _))

/-- **The detectors of merge and split**: those of the memory experiment, without the seam checks in
the first round and after the last round. -/
abbrev SeamDet (m T k : ℕ) : Type := {d : Det m T // ¬ IsSeamEnd k d}

/-- The data qubits `h m Y` on the side of the second patch. -/
def farParity : Qubit m T → F2
  | .h X _ => if X.val = m then 1 else 0
  | _ => 0

/-- The first outcomes of the seam checks. -/
def outcomeParity (k : ℕ) : Qubit m T → F2
  | .za r i _ => if r.val = 0 ∧ i.val = k then 1 else 0
  | _ => 0

/-- The seam at the time of the first outcomes. -/
def seamStart (k : ℕ) : Set (ℤ × ℤ × ℤ) := {v | v.1 = 0 ∧ v.2.1 = k + 1}

/-- The seam after the split. -/
def seamEnd (T k : ℕ) : Set (ℤ × ℤ × ℤ) := {v | v.1 = T + 1 ∧ v.2.1 = k + 1}

/-- The part of the boundary on which an observable is read: the sides of the two patches and the
start of the seam. -/
def readSet (m k : ℕ) (j : Fin 3) : Set (ℤ × ℤ × ℤ) :=
  ![boundaryA, boundaryB m, seamStart k] j

/-- All boundary vertices: the two sides, and the seam at its start and at its end. -/
def surgeryBoundary (m T k : ℕ) : Set (ℤ × ℤ × ℤ) :=
  {v | v.2.1 = 0 ∨ v.2.1 = m + 1 ∨ (v.2.1 = k + 1 ∧ (v.1 = 0 ∨ v.1 = T + 1))}

/-- The measured qubits of the observables. -/
def surgeryParity (k : ℕ) (j : Fin 3) : Qubit m T → F2 :=
  ![obsParity, farParity, outcomeParity k] j

open Classical in
theorem surgeryParity_eq (j : Fin 3) (q : Qubit m T) :
    surgeryParity k j q =
      potential b (fun v => if v ∈ readSet m k j then 1 else 0) (measStep q) q := by
  have hl := lag_mem b
  fin_cases j
  · exact obsParity_eq q
  · change farParity q = potential b (fun v => if v ∈ boundaryB m then 1 else 0) (measStep q) q
    cases q with
    | h X Y =>
      rw [measStep, potential_h _ (s := T + 1) (s' := T + 1) le_rfl (by omega) (by omega)]
      have h1 : ¬ ((X.val : ℤ) = m + 1) := by omega
      simp [boundaryB, farParity, h1]
    | v i Y =>
      rw [measStep, potential_v _ (s := T + 1) (s' := T + 1) le_rfl (by omega) (by omega)]
      have h1 : ¬ (i.val = m) := by omega
      simp [boundaryB, farParity, h1]
    | za r i Y =>
      rw [measStep, potential_za _ le_rfl]
      have h1 : ¬ (i.val = m) := by omega
      simp [boundaryB, farParity, h1]
    | xa r X Y =>
      simp only [measStep]
      rw [potential_xa_eq_zero _ (by omega) (by omega) (by omega)]
      rfl
  · change outcomeParity k q =
      potential b (fun v => if v ∈ seamStart k then 1 else 0) (measStep q) q
    cases q with
    | h X Y =>
      rw [measStep, potential_h _ (s := T + 1) (s' := T + 1) le_rfl (by omega) (by omega)]
      have h1 : ¬ ((T : ℤ) + 1 = 0) := by omega
      simp [seamStart, outcomeParity, h1]
    | v i Y =>
      rw [measStep, potential_v _ (s := T + 1) (s' := T + 1) le_rfl (by omega) (by omega)]
      have h1 : ¬ ((T : ℤ) + 1 = 0) := by omega
      simp [seamStart, outcomeParity, h1]
    | za r i Y =>
      rw [measStep, potential_za _ le_rfl]
      have h1 : ¬ ((r.val : ℤ) + 1 = 0) := by omega
      simp [seamStart, outcomeParity, h1]
    | xa r X Y =>
      simp only [measStep]
      rw [potential_xa_eq_zero _ (by omega) (by omega) (by omega)]
      rfl

open Classical in
theorem isRegion_surgeryParity (hk : k < m) (j : Fin 3) :
    (circuit b m T).IsRegion (frame b) (fun q => surgeryParity k j (q.role b))
      (fun n q => potential b (fun v => if v ∈ readSet m k j then 1 else 0) n (q.role b)) := by
  simp only [surgeryParity_eq (b := b) j, measStep_role]
  fin_cases j
  · refine isRegion_potential (a := 1) (a' := 0) (fun t Y => ite_eq_left rfl) fun t Y =>
      ite_eq_right ?_
    simp only [readSet, boundaryA, Fin.zero_eta, Matrix.cons_val_zero, Set.mem_ofPred_eq]
    omega
  · refine isRegion_potential (a := 0) (a' := 1) (fun t Y => ite_eq_right ?_) fun t Y =>
      ite_eq_left rfl
    simp only [readSet, boundaryB, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero,
      Set.mem_ofPred_eq]
    omega
  · refine isRegion_potential (a := 0) (a' := 0) (fun t Y => ite_eq_right ?_) fun t Y =>
      ite_eq_right ?_ <;>
      simp only [readSet, seamStart, Fin.reduceFinMk, Matrix.cons_val, Set.mem_ofPred_eq] <;>
      omega

/-- **The detectors and the observables of merge and split** in the basis `b`: the logical operators
of the two patches at the end, and the outcome of the joint measurement. -/
noncomputable def surgeryDetectors (b : CheckBasis) (m T k : ℕ) :
    DetectorData (circuit b m T).flat (SeamDet m T k) (Fin 3) where
  det d := (detectors b m T).det d.val
  obs j := FlatCircuit.parityMask (fun q => surgeryParity k j (q.role b)) (circuit b m T).flat

/-- The detector error model of merge and split. -/
noncomputable abbrev surgeryProblem (b : CheckBasis) (m T k : ℕ) :
    DistProblem (SeamDet m T k) (Fin 3) (circuit b m T).Mech :=
  dem (circuit b m T).flat (surgeryDetectors b m T k) (circuit b m T).faultModel

/-- The detector error model with only the observable `j`. -/
noncomputable def surgeryPart (b : CheckBasis) (m T k : ℕ) (j : Fin 3) :
    DistProblem (SeamDet m T k) (Fin 1) (circuit b m T).Mech where
  H := (surgeryProblem b m T k).H
  L _ := (surgeryProblem b m T k).L j

theorem readSet_subset (j : Fin 3) : readSet m k j ⊆ surgeryBoundary m T k := by
  intro v hv
  fin_cases j <;> simp [readSet, boundaryA, boundaryB, seamStart, surgeryBoundary] at hv ⊢ <;> omega

/-- **The matching graph of merge and split** for the observable `j`: the lines of the memory
experiment, with the ends of the seam as additional boundary vertices. -/
noncomputable def surgeryGraph (b : CheckBasis) (m T : ℕ) (hk : k < m) (j : Fin 3) :
    MatchingGraph (surgeryPart b m T k j) (ℤ × ℤ × ℤ) where
  pos d := detPos d.val
  A := readSet m k j
  B := surgeryBoundary m T k \ readSet m k j
  lab := (matchingGraph b m T).lab
  H_eq d μ := (matchingGraph b m T).H_eq d.val μ
  L_eq o μ := by
    classical
    refine ((isRegion_surgeryParity hk j).parityMask_dotProduct_flipVec μ).trans ?_
    change _ = (((circuit b m T).wire (frame b) μ).bind fun w => link b w.1 (w.2.role b)).elim 0 _
    cases (circuit b m T).wire (frame b) μ with
    | none => rfl
    | some w => simp only [Option.elim_some, Option.bind_some, potential, endSum_ite]
  interior μ e he x hx hA hB := by
    have hno : x ∉ surgeryBoundary m T k := fun h => hB ⟨h, hA⟩
    simp only [surgeryBoundary, Set.mem_ofPred_eq, not_or, not_and] at hno
    obtain ⟨d, hd⟩ := (matchingGraph b m T).interior μ e he x hx hno.1 hno.2.1
    refine ⟨⟨d, fun h => ?_⟩, hd⟩
    have h1 : x = detPos d := hd.symm
    rw [h1] at hno
    simp only [detPos, IsSeamEnd] at hno h
    omega
  pos_notMem d := by
    have h2 := d.property
    have h3 := d.val.2.1.isLt
    rintro (h | h)
    · have h4 := readSet_subset (T := T) j h
      simp only [detPos, surgeryBoundary, IsSeamEnd, Set.mem_ofPred_eq] at h4 h2
      omega
    · have h4 := h.1
      simp only [detPos, surgeryBoundary, IsSeamEnd, Set.mem_ofPred_eq] at h4 h2
      omega

/-! ### Distances -/

/-- A matching decoder for merge and split, with the costs `-log (lineRate)`. -/
def IsSurgeryDecoder (p : ℝ) (dec : Decoder (surgeryProblem b m T k)) : Prop :=
  dec.IsMinCost ((matchingGraph b m T).linkCost (lineRate b m p p))

theorem exists_isSurgeryDecoder (p : ℝ) :
    ∃ dec : Decoder (surgeryProblem b m T k), IsSurgeryDecoder p dec :=
  ⟨_, (surgeryProblem b m T k).isMinCost_minCostDecoder _⟩

/-- The boundary vertices on which the observable `j` is read. -/
def readVertices (m T k : ℕ) (j : Fin 3) : Finset (ℤ × ℤ × ℤ) :=
  ![startVertices m T,
    (range (T + 2) ×ˢ range (m + 1)).image fun a => ((a.1 : ℤ), m + 1, (a.2 : ℤ)),
    (range (m + 1)).image fun Y : ℕ => ((0 : ℤ), (k : ℤ) + 1, (Y : ℤ))] j

theorem card_readVertices_le (j : Fin 3) :
    #(readVertices m T k j) ≤ ![(T + 2) * (m + 1), (T + 2) * (m + 1), m + 1] j := by
  fin_cases j
  · exact card_startVertices_le
  · exact card_image_le.trans (by simp)
  · exact card_image_le.trans (by simp)

theorem mem_readVertices_of_lab {j : Fin 3} {a : ℤ × ℤ × ℤ} (ha : a ∈ readSet m k j)
    {μ : (circuit b m T).Mech} {e : Sym2 (ℤ × ℤ × ℤ)}
    (he : (matchingGraph b m T).lab μ = some e) (hae : a ∈ e) : a ∈ readVertices m T k j := by
  fin_cases j
  · exact mem_startVertices_of_lab ha he hae
  · obtain ⟨ht, -, hY⟩ := mem_box_of_lab he hae
    obtain ⟨t, X, Y⟩ := a
    obtain rfl : X = m + 1 := ha
    simp only at ht hY
    refine mem_image.2 ⟨(t.toNat, Y.toNat), mem_product.2 ⟨mem_range.2 ?_, mem_range.2 ?_⟩, ?_⟩
    · simp only; omega
    · simp only; omega
    · simp only [Prod.mk.injEq, true_and]; omega
  · obtain ⟨-, -, hY⟩ := mem_box_of_lab he hae
    obtain ⟨t, X, Y⟩ := a
    obtain ⟨rfl, rfl⟩ : t = 0 ∧ X = k + 1 := ha
    simp only at hY
    refine mem_image.2 ⟨Y.toNat, mem_range.2 (by omega), ?_⟩
    simp only [Prod.mk.injEq, true_and]; omega

/-- The distance from the vertices on which the observable `j` is read to the rest of the
boundary. -/
def readDist (m T k : ℕ) (j : Fin 3) : ℕ :=
  ![k + 1, m - k, min (T + 1) (min (k + 1) (m - k))] j

theorem readDist_le (hk : k < m) {j : Fin 3} {a : ℤ × ℤ × ℤ} (ha : a ∈ readVertices m T k j)
    {l : List (ℤ × ℤ × ℤ)} (hl : ∀ x ∈ l, x ∈ directions b)
    (hend : a + l.sum ∈ (surgeryGraph b m T hk j).B) : readDist m T k j ≤ l.length := by
  have h := sum_bounds hl
  obtain ⟨h1, h2⟩ := hend
  fin_cases j
  · obtain ⟨⟨t, Y⟩, -, rfl⟩ := mem_image.1 ha
    change k + 1 ≤ l.length
    simp only [surgeryBoundary, readSet, boundaryA, Fin.zero_eta, Matrix.cons_val_zero,
      Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add] at h1 h2
    omega
  · obtain ⟨⟨t, Y⟩, -, rfl⟩ := mem_image.1 ha
    change m - k ≤ l.length
    simp only [surgeryBoundary, readSet, boundaryB, Fin.mk_one, Matrix.cons_val_one,
      Matrix.cons_val_zero, Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add] at h1 h2
    omega
  · obtain ⟨Y, -, rfl⟩ := mem_image.1 ha
    change min (T + 1) (min (k + 1) (m - k)) ≤ l.length
    simp only [surgeryBoundary, readSet, seamStart, Fin.reduceFinMk, Matrix.cons_val,
      Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add] at h1 h2
    omega

/-! ### The failure probabilities -/

/-- The probability that the decoder flips the observable `j`: the logical operator of the first
patch (`0`) or of the second patch (`1`), or the outcome of the joint measurement (`2`). -/
noncomputable def surgeryFail (p : ℝ) (dec : Decoder (surgeryProblem b m T k)) (j : Fin 3) : ℝ :=
  eventProb ((circuit b m T).depolWeight (strength p p)) fun Φ =>
    ((surgeryProblem b m T k).L *ᵥ (F2.indicator Φ +
      dec.decode ((surgeryProblem b m T k).H *ᵥ F2.indicator Φ))) j ≠ 0

theorem surgeryGraph_rate_le (hk : k < m) (j : Fin 3) {p : ℝ} (hp : 0 < p)
    (e : Sym2 (ℤ × ℤ × ℤ)) :
    linkRate (surgeryGraph b m T hk j).lab ((circuit b m T).faultRate (strength p p)) e ≤
      (surgeryGraph b m T hk j).boundaryFactor 2 e * lineRate b m p p e := by
  refine (rate_le hp.le hp.le (by omega) e).trans
    (mul_le_mul_of_nonneg_right ?_ (lineRate_nonneg hp.le hp.le e))
  unfold MatchingGraph.boundaryFactor
  split_ifs with h1 h2
  · exact le_rfl
  · obtain ⟨x, hx, hxA⟩ := h1
    refine absurd ⟨x, hx, ?_⟩ h2
    have h3 : x ∈ surgeryBoundary m T k := by
      rcases hxA with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    by_cases h4 : x ∈ readSet m k j
    · exact Or.inl h4
    · exact Or.inr ⟨h3, h4⟩
  · exact one_le_two
  · exact le_rfl

/-- The bound of `surgeryFail_le` for every local stochastic distribution `w` of the faults. -/
theorem eventProb_surgeryFail_le {p : ℝ} (hp : 0 < p) (hp0 : p < 1 / 980) (hk : k < m)
    {w : Finset (circuit b m T).Mech → ℝ}
    (hw : IsLocalStochastic w ((circuit b m T).faultRate (strength p p)))
    {dec : Decoder (surgeryProblem b m T k)} (hdec : IsSurgeryDecoder p dec) (j : Fin 3) :
    (eventProb w fun Φ => ((surgeryProblem b m T k).L *ᵥ (F2.indicator Φ +
      dec.decode ((surgeryProblem b m T k).H *ᵥ F2.indicator Φ))) j ≠ 0) ≤
      #(readVertices m T k j) *
        (5 * √(p * 980) ^ readDist m T k j / (1 - √(p * 980))) := by
  classical
  set ρ := √(p * 980) with hρ
  have hρ0 : 0 < ρ := Real.sqrt_pos.2 (by positivity)
  have hρ1 : ρ < 1 := (Real.sqrt_lt_sqrt (by positivity) (by linarith)).trans_eq Real.sqrt_one
  have hρ2 : ρ ^ 2 = 980 * p := by rw [hρ, Real.sq_sqrt (by positivity), mul_comm]
  have s₁ := step_term_le (ε := (52 * p + 20 * p) / 15) hρ0 (by norm_num : (0 : ℝ) ≤ 0.13998)
    (by rw [hρ2]; linarith)
  have s₂ := step_term_le (ε := (28 * p + 20 * p) / 15) hρ0 (by norm_num : (0 : ℝ) ≤ 0.11429)
    (by rw [hρ2]; linarith)
  have s₃ := step_term_le (ε := 16 * p / 15) hρ0 (by norm_num : (0 : ℝ) ≤ 0.06599)
    (by rw [hρ2]; linarith)
  have s₄ := step_term_le (ε := 8 * p / 15) hρ0 (by norm_num : (0 : ℝ) ≤ 0.04666)
    (by rw [hρ2]; linarith)
  have s₅ := step_term_le (ε := 22 * p / 15) hρ0 (by norm_num : (0 : ℝ) ≤ 0.0774)
    (by rw [hρ2]; linarith)
  have hK : ∀ e, ρ + 2 * √(lineRate b m p p e) ≤ 5 / 4 * ρ := by
    intro e
    have h1 : √(lineRate b m p p e) ≤ √((52 * p + 20 * p) / 15) :=
      Real.sqrt_le_sqrt ((injLineRate_le hp e).trans (by linarith))
    linarith [s₁.1]
  have hsum := sum_lineRate_le (b := b) (m := m) (p := p) (h := p) (ρ := 1)
    (g := fun ε => 2 * √ε / (ρ + 2 * √ε)) (by simp) (by positivity) (by positivity) (by positivity)
    (by positivity) s₁.2 s₂.2 s₃.2 s₄.2 s₅.2 (by norm_num) (by norm_num)
  let dec' : Decoder (surgeryPart b m T k j) := ⟨dec.decode⟩
  have hdec' : dec'.IsMinCost ((surgeryGraph b m T hk j).linkCost (lineRate b m p p)) := hdec
  have hD : 1 ≤ readDist m T k j := by
    fin_cases j
    · exact Nat.succ_le_succ (Nat.zero_le k)
    · change 1 ≤ m - k; omega
    · change 1 ≤ min (T + 1) (min (k + 1) (m - k)); omega
  have key := (surgeryGraph b m T hk j).prob_and_logicalFail_le (ε := lineRate b m p p)
    (steps := directions b) (S := readVertices m T k j) (D := fun _ => readDist m T k j) (M := 1)
    (Acc := fun _ => True) (Bad := fun _ => False)
    (κ := 2) (ρ := ρ) (K := 5 / 4 * ρ) neg_mem_directions (fun μ u v h => sub_mem_directions h)
    (fun μ e h => lineRate_pos_of_lab hp h) (fun v h1 h2 => h2.2 h1)
    (fun a ha μ e he hae => mem_readVertices_of_lab ha he hae)
    (fun a ha l hl hend => readDist_le hk ha hl hend) le_rfl
    (fun Φ _ a _ l _ hlt h => absurd h.pos (by omega)) hdec' hw
    one_le_two (surgeryGraph_rate_le hk j hp) hρ0 hρ1 hsum (by positivity)
    (fun u x _ => hK _)
  rw [eventProb_eq_zero (R := fun _ => False) fun _ => not_false, zero_add, sum_const,
    nsmul_eq_mul] at key
  refine (eventProb_mono hw.nonneg fun Φ h => ⟨trivial, fun h0 => h (congrFun h0 0)⟩).trans
    (key.trans_eq ?_)
  · obtain ⟨n, hn⟩ : ∃ n, readDist m T k j = n + 1 := ⟨_, (Nat.sub_add_cancel hD).symm⟩
    simp only [hn]
    rw [max_eq_left (by omega), Nat.add_sub_cancel, pow_succ]
    ring

theorem surgeryFail_le {p : ℝ} (hp : 0 < p) (hp0 : p < 1 / 980) (hk : k < m)
    {dec : Decoder (surgeryProblem b m T k)} (hdec : IsSurgeryDecoder p dec) (j : Fin 3) :
    surgeryFail p dec j ≤ #(readVertices m T k j) *
      (5 * √(p * 980) ^ readDist m T k j / (1 - √(p * 980))) :=
  eventProb_surgeryFail_le hp hp0 hk ((circuit b m T).isLocalStochastic_depolWeight
    (strength_nonneg hp.le hp.le) fun n => by unfold strength; split_ifs <;> linarith) hdec j

/-- The distances of the two patches. -/
def patchDist (m k : ℕ) (j : Fin 2) : ℕ := ![k + 1, m - k] j

/-- The bound for a logical operator of a patch, in closed form. -/
theorem readVertices_patch_le {p : ℝ} (hp0 : p < 1 / 980) (hp : 0 < p) (j : Fin 2) :
    (#(readVertices m T k j.castSucc) : ℝ) *
      (5 * √(p * 980) ^ readDist m T k j.castSucc / (1 - √(p * 980))) ≤
      5 * (T + 2) * (m + 1) * √(p * 980) ^ patchDist m k j / (1 - √(p * 980)) := by
  have hρ1 : √(p * 980) < 1 :=
    (Real.sqrt_lt_sqrt (by positivity) (by linarith)).trans_eq Real.sqrt_one
  have h0 : 0 ≤ 5 * √(p * 980) ^ patchDist m k j / (1 - √(p * 980)) :=
    div_nonneg (by positivity) (by linarith)
  have hd : readDist m T k j.castSucc = patchDist m k j := by fin_cases j <;> rfl
  have hc : (#(readVertices m T k j.castSucc) : ℝ) ≤ (T + 2) * (m + 1) := by
    have h1 := card_readVertices_le (m := m) (T := T) (k := k) j.castSucc
    have h2 : #(readVertices m T k j.castSucc) ≤ (T + 2) * (m + 1) := by
      fin_cases j <;> exact h1
    exact_mod_cast h2
  rw [hd]
  refine (mul_le_mul_of_nonneg_right hc h0).trans_eq ?_
  ring

/-- **The logical operators of the two patches after merge and split** (circuit-level noise). With
one matching decoder and `p < 1/980`, the logical operator of the basis `b` of patch `j` fails with
probability at most `5 (T + 2) (m + 1) ρ ^ d / (1 - ρ)`, where `d` is the distance of the patch. -/
theorem patchFail_le {p : ℝ} (hp : 0 < p) (hp0 : p < 1 / 980) (hk : k < m)
    {dec : Decoder (surgeryProblem b m T k)} (hdec : IsSurgeryDecoder p dec) (j : Fin 2) :
    surgeryFail p dec j.castSucc ≤
      5 * (T + 2) * (m + 1) * √(p * 980) ^ patchDist m k j / (1 - √(p * 980)) :=
  (surgeryFail_le hp hp0 hk hdec _).trans (readVertices_patch_le hp0 hp j)

/-- The bound for the outcome, in closed form. -/
theorem readVertices_outcome_le {p : ℝ} (hp0 : p < 1 / 980) (hp : 0 < p) :
    (#(readVertices m T k 2) : ℝ) *
      (5 * √(p * 980) ^ readDist m T k 2 / (1 - √(p * 980))) ≤
      5 * (m + 1) * √(p * 980) ^ (T + 1) / (1 - √(p * 980)) +
        5 * (m + 1) * √(p * 980) ^ min (k + 1) (m - k) / (1 - √(p * 980)) := by
  set ρ := √(p * 980) with hρ
  have hρ0 : 0 ≤ ρ := Real.sqrt_nonneg _
  have hρ1 : ρ < 1 := (Real.sqrt_lt_sqrt (by positivity) (by linarith)).trans_eq Real.sqrt_one
  have h0 : 0 < 1 - ρ := by linarith
  have hc : (#(readVertices m T k 2) : ℝ) ≤ m + 1 := by
    exact_mod_cast (card_readVertices_le (m := m) (T := T) (k := k) 2 : _ ≤ m + 1)
  have hpow : ρ ^ readDist m T k 2 ≤ ρ ^ (T + 1) + ρ ^ min (k + 1) (m - k) := by
    change ρ ^ min (T + 1) (min (k + 1) (m - k)) ≤ _
    rcases min_choice (T + 1) (min (k + 1) (m - k)) with h | h <;> rw [h]
    · exact le_add_of_nonneg_right (by positivity)
    · exact le_add_of_nonneg_left (by positivity)
  calc _ ≤ ((m : ℝ) + 1) * (5 * (ρ ^ (T + 1) + ρ ^ min (k + 1) (m - k)) / (1 - ρ)) := by
        refine mul_le_mul hc ?_ (div_nonneg (by positivity) h0.le) (by positivity)
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by norm_num)) h0.le
    _ = _ := by ring

/-- **The outcome of the joint measurement by merge and split** (circuit-level noise). Two patches
of distances `k + 1` and `m - k` are merged for `T + 1` rounds of the printed circuit, where every
operation fails with probability `p < 1/980`. The decoded outcome of the joint measurement of the
logical operators of the basis `b` is wrong with probability at most
`5 (m + 1) ρ ^ (T + 1) / (1 - ρ) + 5 (m + 1) ρ ^ min (k + 1) (m - k) / (1 - ρ)`, `ρ = √(980 p)`: a
**time-like** term for the chains of errors along the seam from the first to the last round, and a
**space-like** term for the chains from the seam to a side of a patch. -/
theorem outcomeFail_le {p : ℝ} (hp : 0 < p) (hp0 : p < 1 / 980) (hk : k < m)
    {dec : Decoder (surgeryProblem b m T k)} (hdec : IsSurgeryDecoder p dec) :
    surgeryFail p dec 2 ≤ 5 * (m + 1) * √(p * 980) ^ (T + 1) / (1 - √(p * 980)) +
      5 * (m + 1) * √(p * 980) ^ min (k + 1) (m - k) / (1 - √(p * 980)) :=
  (surgeryFail_le hp hp0 hk hdec 2).trans (readVertices_outcome_le hp0 hp)

end FowlerCircuit
