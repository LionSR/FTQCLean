/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.LatticeSurgery.MergeSplit.State

/-!
# The checks of the other basis in the memory experiment

In the memory experiment in the basis `b` the data qubits are prepared and measured in the basis
`b`, but the checks of both bases are measured in every round. This file treats the errors that the
checks of the **other** basis `a` see in the circuit of the basis `b`. The matching graph is that of
the experiment in the basis `a`, except that all checks of the last time layer are unknown, because
the final data measurement does not reveal them.

* `isRegion_potential_other`: the detecting regions.
* `otherLab`: the lines of the faults, with rates at most those of the experiment in the basis `a`
  (`linkRate_otherLab_le`).
* `mergeOutcomeFail_le`: the outcome of the joint measurement of `Outcome.lean`, read in the circuit
  of the basis `b`, fails with probability at most
  `5 (m + 1) (ρ ^ (T + 1) + ρ ^ min (k + 1) (m - k)) / (1 - ρ)`, `ρ = √(980 p)`, for `p < 1/980`.
-/

open Finset Matrix QuantumCircuit ComposableFT

/-- The other basis. -/
def CheckBasis.other : CheckBasis → CheckBasis
  | .X => .Z
  | .Z => .X

namespace FowlerCircuit

variable {m T : ℕ} {b : CheckBasis} {k : ℕ}

/-! ### Regions -/

/-- The operation of the circuit of the basis `a` in the place of an operation of the circuit of the
basis `b`: preparations and measurements of data qubits change the basis. -/
def rebase (a : CheckBasis) : TimedOp (Qubit m T) → TimedOp (Qubit m T)
  | .prep _ (.h X Y) => .prep a (.h X Y)
  | .prep _ (.v i Y) => .prep a (.v i Y)
  | .meas _ (.h X Y) => .meas a (.h X Y)
  | .meas _ (.v i Y) => .meas a (.v i Y)
  | op => op

theorem rebase_support (a : CheckBasis) (op : TimedOp (Qubit m T)) :
    (rebase a op).support = op.support := by
  cases op with
  | prep b' q => cases q <;> rfl
  | meas b' q => cases q <;> rfl
  | _ => rfl

theorem HasOp.rebase {n : ℕ} {op : TimedOp (Qubit m T)} (h : HasOp b n op) (a : CheckBasis) :
    HasOp a n (rebase a op) := by
  cases op with
  | prep b' q => cases q <;> first | exact ⟨rfl, h.2⟩ | exact h
  | meas b' q => cases q <;> first | exact ⟨rfl, h.2⟩ | exact h
  | had q => cases q <;> exact h
  | _ => exact h

/-- **The regions of the other basis.** Let `f` be a function on the vertices that is constant on
each side and vanishes after the last round. In the circuit of the basis `b`, `potential a f` is the
detecting region of a parity of ancilla outcomes. -/
theorem isRegion_potential_other (a : CheckBasis) {f : ℤ × ℤ × ℤ → F2} {c c' : F2}
    (ha : ∀ t Y, f (t, 0, Y) = c) (hb : ∀ t Y, f (t, (m : ℤ) + 1, Y) = c')
    (hT : ∀ X Y, f ((T : ℤ) + 1, X, Y) = 0) :
    (circuit b m T).IsRegion (frame a) (fun q => potential a f (measStep q) (q.role a))
      (fun n q => potential a f n (q.role a)) := by
  have h := isRegion_potential (b := a) (T := T) ha hb
  have hl := lag_mem a
  have hdata : ∀ q : Qubit m T, measStep q = 8 * T + 7 → (∃ X Y, q = .h X Y) ∨ (∃ i Y, q = .v i Y) →
      potential a f (measStep q) (q.role a) = 0 ∧
        potential a f (8 * T + 7 + 1) (q.role a) = 0 := by
    intro q hq hdat
    have h2 : potential a f (8 * T + 7 + 1) (q.role a) = 0 := by
      unfold potential
      rcases hdat with ⟨X, Y, rfl⟩ | ⟨i, Y, rfl⟩ <;> cases a <;>
        simp [Qubit.role, Qubit.transpose, link]
    refine ⟨?_, h2⟩
    rw [hq]
    rcases hdat with ⟨X, Y, rfl⟩ | ⟨i, Y, rfl⟩ <;> cases a <;>
      simp only [Qubit.role, Qubit.transpose] <;>
      first
      | rw [potential_h _ (s := T + 1) (s' := T + 1) le_rfl (by omega) (by omega)]
        push_cast
        rw [hT, hT, add_zero]
      | rw [potential_v _ (s := T + 1) (s' := T + 1) le_rfl (by omega) (by omega)]
        push_cast
        rw [hT, hT, add_zero]
  refine ⟨h.last, fun n hn op hop => ?_, fun n hn q hq => h.stay n hn q fun op hop hq' => ?_⟩
  swap
  · refine hq (rebase b op) (mem_ops.2 ((mem_ops.1 hop).rebase b)) ?_
    rwa [rebase_support]
  have hop' := mem_ops.1 hop
  have h1 := h.pull n hn _ (mem_ops.2 (hop'.rebase a))
  cases op with
  | prep b' q => cases q <;> exact h1
  | meas b' q =>
    have hstep := hop'.meas_eq.2
    cases q with
    | h X Y =>
      obtain rfl : n = 8 * T + 7 := hstep
      have h2 := hdata (.h X Y) rfl (Or.inl ⟨X, Y, rfl⟩)
      exact ⟨h1.1, h1.2.1, fun _ => h2⟩
    | v i Y =>
      obtain rfl : n = 8 * T + 7 := hstep
      have h2 := hdata (.v i Y) rfl (Or.inr ⟨i, Y, rfl⟩)
      exact ⟨h1.1, h1.2.1, fun _ => h2⟩
    | _ => exact h1
  | _ => exact h1

/-! ### Lines and rates -/

/-- The line of a fault of the circuit of the basis `b`, as seen by the checks of the basis `a`. -/
noncomputable def otherLab (a b : CheckBasis) (m T : ℕ) (μ : (circuit b m T).Mech) :
    Option (Sym2 (ℤ × ℤ × ℤ)) :=
  ((circuit b m T).wire (frame a) μ).bind fun w => link a w.1 (w.2.role a)

theorem frame_data {a : CheckBasis} {n : ℕ} {q : Qubit m T}
    (h : (∃ X Y, q = .h X Y) ∨ (∃ i Y, q = .v i Y)) : frame a n q = a := by
  rcases h with ⟨X, Y, rfl⟩ | ⟨i, Y, rfl⟩ <;> cases a <;> rfl

/-- Every line of the other sector is a line of the experiment in the basis `a`. -/
theorem exists_lab_of_otherLab {a : CheckBasis} {μ : (circuit b m T).Mech}
    {e : Sym2 (ℤ × ℤ × ℤ)} (h : otherLab a b m T μ = some e) :
    ∃ μ', (matchingGraph a m T).lab μ' = some e := by
  obtain ⟨n, op, P⟩ := μ
  refine ⟨(n, rebase a op, P), ?_⟩
  rw [← h]
  change ((circuit a m T).wire (frame a) _).bind _ = ((circuit b m T).wire (frame a) _).bind _
  congr 1
  unfold otherLab TimedCircuit.wire at h
  by_cases hop : op ∈ (circuit b m T).ops n
  · have hop' : rebase a op ∈ (circuit a m T).ops n := mem_ops.2 ((mem_ops.1 hop).rebase a)
    simp only [TimedCircuit.wire, hop, hop', ite_true]
    cases op with
    | prep b' q => cases q <;> rfl
    | meas b' q => cases q <;> rfl
    | _ => rfl
  · simp [hop] at h

/-- **The rates of the other sector** are at most those of the experiment in the basis `a`: the
errors of the preparation and of the measurement of the data qubits are not seen. -/
theorem linkRate_otherLab_le {p : ℝ} (hp : 0 ≤ p) (e : Sym2 (ℤ × ℤ × ℤ)) :
    linkRate (otherLab b.other b m T) ((circuit b m T).faultRate (strength p p)) e ≤
      rate b.other m T p p e := by
  classical
  unfold rate linkRate
  rw [sum_filter, sum_filter]
  refine sum_le_sum fun μ _ => ?_
  have hnn : 0 ≤ if (matchingGraph b.other m T).lab μ = some e then
      (circuit b.other m T).faultRate (strength p p) μ else 0 := by
    split_ifs
    · exact (circuit b.other m T).faultRate_nonneg (strength_nonneg hp hp) μ
    · exact le_rfl
  obtain ⟨n, op, P⟩ := μ
  by_cases hop : op ∈ (circuit b m T).ops n
  swap
  · refine le_trans (le_of_eq ?_) hnn
    simp [TimedCircuit.faultRate, hop]
  have hop' := mem_ops.1 hop
  -- an operation that is common to the two circuits
  have hsame : HasOp b.other n op → (if otherLab b.other b m T (n, op, P) = some e then
      (circuit b m T).faultRate (strength p p) (n, op, P) else 0) ≤
        if (matchingGraph b.other m T).lab (n, op, P) = some e then
          (circuit b.other m T).faultRate (strength p p) (n, op, P) else 0 := by
    intro h
    have h1 := mem_ops.2 h
    refine le_of_eq ?_
    have h2 : (matchingGraph b.other m T).lab (n, op, P) = otherLab b.other b m T (n, op, P) := by
      change ((circuit b.other m T).wire (frame b.other) _).bind _ =
        ((circuit b m T).wire (frame b.other) _).bind _
      congr 1
      simp only [TimedCircuit.wire, hop, h1, ite_true]
    have h3 : (circuit b.other m T).faultRate (strength p p) (n, op, P) =
        (circuit b m T).faultRate (strength p p) (n, op, P) := by
      simp only [TimedCircuit.faultRate, hop, h1, ite_true]
    rw [h2, h3]
  -- the preparations and measurements of the data qubits
  have hflip : b.other.flips b.flipError = 0 := by cases b <;> rfl
  have hprep : ∀ q : Qubit m T, ((∃ X Y, q = .h X Y) ∨ ∃ i Y, q = .v i Y) →
      (op = .prep b q ∨ op = .meas b q) →
      (if otherLab b.other b m T (n, op, P) = some e then
        (circuit b m T).faultRate (strength p p) (n, op, P) else 0) = 0 := by
    intro q hq hqop
    by_cases hP : P = (b.flipError, (0, 0))
    · refine ite_eq_right ?_
      have hwire : (circuit b m T).wire (frame b.other) (n, op, P) = none := by
        simp only [TimedCircuit.wire, hop, ite_true]
        rcases hqop with rfl | rfl <;>
          simp [TimedOp.wire, frame_data hq, hP, hflip]
      unfold otherLab
      rw [hwire]
      simp
    · have hrate : (circuit b m T).faultRate (strength p p) (n, op, P) = 0 := by
        simp only [TimedCircuit.faultRate, hop, ite_true]
        rcases hqop with rfl | rfl <;> simp [TimedOp.errorProb, hP]
      rw [hrate, ite_self]
  cases op with
  | prep b' q =>
    cases q with
    | h X Y =>
      obtain rfl : b' = b := hop'.1
      exact (hprep _ (Or.inl ⟨X, Y, rfl⟩) (Or.inl rfl)).trans_le hnn
    | v i Y =>
      obtain rfl : b' = b := hop'.1
      exact (hprep _ (Or.inr ⟨i, Y, rfl⟩) (Or.inl rfl)).trans_le hnn
    | _ => exact hsame hop'
  | meas b' q =>
    cases q with
    | h X Y =>
      obtain rfl : b' = b := hop'.1
      exact (hprep _ (Or.inl ⟨X, Y, rfl⟩) (Or.inr rfl)).trans_le hnn
    | v i Y =>
      obtain rfl : b' = b := hop'.1
      exact (hprep _ (Or.inr ⟨i, Y, rfl⟩) (Or.inr rfl)).trans_le hnn
    | _ => exact hsame hop'
  | had q => cases q <;> exact hsame hop'
  | _ => exact hsame hop'

/-! ### The outcome of the joint measurement -/

/-- The checks of the other basis that are known: those of the rounds, without the first outcomes
of the seam. -/
abbrev EarlyDet (m T k : ℕ) : Type :=
  {d : Det m T // d.1.val ≠ T + 1 ∧ ¬ (d.1.val = 0 ∧ d.2.1.val = k)}

/-- The detectors of the other basis in the circuit of the basis `b`, and the outcome of the joint
measurement of the logical operators of the other basis. -/
noncomputable def mergeDetectors (b : CheckBasis) (m T k : ℕ) :
    DetectorData (circuit b m T).flat (EarlyDet m T k) (Fin 1) where
  det d := FlatCircuit.parityMask (fun q => detParity d.val (q.role b.other)) (circuit b m T).flat
  obs _ := FlatCircuit.parityMask (fun q => outcomeParity k (q.role b.other)) (circuit b m T).flat

/-- The detector error model of the outcome. -/
noncomputable abbrev mergeProblem (b : CheckBasis) (m T k : ℕ) :
    DistProblem (EarlyDet m T k) (Fin 1) (circuit b m T).Mech :=
  dem (circuit b m T).flat (mergeDetectors b m T k) (circuit b m T).faultModel

open Classical in
theorem isRegion_earlyDet (d : EarlyDet m T k) :
    (circuit b m T).IsRegion (frame b.other) (fun q => detParity d.val (q.role b.other))
      (fun n q => potential b.other (fun v => if v ∈ ({detPos d.val} : Set _) then 1 else 0) n
        (q.role b.other)) := by
  have h1 := d.val.2.1.isLt
  have h2 := d.property.1
  simp only [detParity_eq (b := b.other) d.val, measStep_role]
  refine isRegion_potential_other b.other (c := 0) (c' := 0) (fun t Y => ?_) (fun t Y => ?_)
    fun X Y => ?_ <;>
    refine ite_eq_right ?_ <;> simp only [detPos, Set.mem_singleton_iff, Prod.mk.injEq] <;> omega

open Classical in
theorem isRegion_outcome (hk : k < m) :
    (circuit b m T).IsRegion (frame b.other) (fun q => outcomeParity k (q.role b.other))
      (fun n q => potential b.other (fun v => if v ∈ seamStart k then 1 else 0) n
        (q.role b.other)) := by
  have h0 : ∀ q : Qubit m T, outcomeParity k q = potential b.other
      (fun v => if v ∈ seamStart k then 1 else 0) (measStep q) q := fun q =>
    surgeryParity_eq (b := b.other) (k := k) 2 q
  simp only [h0, measStep_role]
  refine isRegion_potential_other b.other (c := 0) (c' := 0) (fun t Y => ?_) (fun t Y => ?_)
    fun X Y => ?_ <;>
    refine ite_eq_right ?_ <;> simp only [seamStart, Set.mem_ofPred_eq] <;> omega

/-- The boundary opposite to the start of the seam: the two sides, and the time after the last
round. -/
def openEnd (m T : ℕ) : Set (ℤ × ℤ × ℤ) := {v | v.2.1 = 0 ∨ v.2.1 = m + 1 ∨ v.1 = T + 1}

/-- **The matching graph of the outcome** in the circuit of the basis `b`. -/
noncomputable def mergeGraph (b : CheckBasis) (m T : ℕ) (hk : k < m) :
    MatchingGraph (mergeProblem b m T k) (ℤ × ℤ × ℤ) where
  pos d := detPos d.val
  A := seamStart k
  B := openEnd m T
  lab := otherLab b.other b m T
  H_eq d μ := by
    classical
    refine ((isRegion_earlyDet d).parityMask_dotProduct_flipVec μ).trans ?_
    unfold otherLab
    cases (circuit b m T).wire (frame b.other) μ with
    | none => rfl
    | some w => simp only [Option.elim_some, Option.bind_some, potential, endSum_ite]
  L_eq o μ := by
    classical
    refine ((isRegion_outcome hk).parityMask_dotProduct_flipVec μ).trans ?_
    unfold otherLab
    cases (circuit b m T).wire (frame b.other) μ with
    | none => rfl
    | some w => simp only [Option.elim_some, Option.bind_some, potential, endSum_ite]
  interior μ e he x hx hA hB := by
    obtain ⟨μ', he'⟩ := exists_lab_of_otherLab he
    simp only [openEnd, seamStart, Set.mem_ofPred_eq, not_or] at hA hB
    obtain ⟨d, hd⟩ := (matchingGraph b.other m T).interior μ' e he' x hx hB.1 hB.2.1
    have h1 : x = detPos d := hd.symm
    rw [h1] at hA hB
    simp only [detPos] at hA hB
    exact ⟨⟨d, by omega, by omega⟩, hd⟩
  pos_notMem d := by
    have h1 := d.val.2.1.isLt
    have h2 := d.property
    simp only [detPos, openEnd, seamStart, Set.mem_union, Set.mem_ofPred_eq]
    omega

/-- A matching decoder for the outcome. -/
def IsMergeDecoder (p : ℝ) (dec : Decoder (mergeProblem b m T k)) : Prop :=
  dec.IsMinCost fun μ => (otherLab b.other b m T μ).elim 0 fun e =>
    -Real.log (lineRate b.other m p p e)

theorem exists_isMergeDecoder (p : ℝ) :
    ∃ dec : Decoder (mergeProblem b m T k), IsMergeDecoder p dec :=
  ⟨_, (mergeProblem b m T k).isMinCost_minCostDecoder _⟩

/-- The probability that the decoded outcome of the joint measurement is wrong. -/
noncomputable def mergeOutcomeFail (p : ℝ) (dec : Decoder (mergeProblem b m T k)) : ℝ :=
  eventProb ((circuit b m T).depolWeight (strength p p)) fun Φ =>
    (mergeProblem b m T k).L *ᵥ (F2.indicator Φ +
      dec.decode ((mergeProblem b m T k).H *ᵥ F2.indicator Φ)) ≠ 0

/-- **The outcome of the joint measurement in the circuit of the other basis** (circuit-level
noise). The bound is the one of `outcomeFail_le`: a time-like and a space-like term. -/
theorem mergeOutcomeFail_le {p : ℝ} (hp : 0 < p) (hp0 : p < 1 / 980) (hk : k < m)
    {dec : Decoder (mergeProblem b m T k)} (hdec : IsMergeDecoder p dec) :
    mergeOutcomeFail p dec ≤ 5 * (m + 1) * √(p * 980) ^ (T + 1) / (1 - √(p * 980)) +
      5 * (m + 1) * √(p * 980) ^ min (k + 1) (m - k) / (1 - √(p * 980)) := by
  classical
  set ρ := √(p * 980) with hρ
  have hρ0 : 0 < ρ := Real.sqrt_pos.2 (by positivity)
  have hρ1 : ρ < 1 := (Real.sqrt_lt_sqrt (by positivity) (by linarith)).trans_eq Real.sqrt_one
  have hρ2 : ρ ^ 2 = 980 * p := by rw [hρ, Real.sq_sqrt (by positivity), mul_comm]
  have hw := (circuit b m T).isLocalStochastic_depolWeight (strength_nonneg hp.le hp.le)
    fun n => by unfold strength; split_ifs <;> linarith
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
  have hK : ∀ e, ρ + 2 * √(lineRate b.other m p p e) ≤ 5 / 4 * ρ := by
    intro e
    have h1 : √(lineRate b.other m p p e) ≤ √((52 * p + 20 * p) / 15) :=
      Real.sqrt_le_sqrt ((injLineRate_le hp e).trans (by linarith))
    linarith [s₁.1]
  have hsum := sum_lineRate_le (b := b.other) (m := m) (p := p) (h := p) (ρ := 1)
    (g := fun ε => 2 * √ε / (ρ + 2 * √ε)) (by simp) (by positivity) (by positivity) (by positivity)
    (by positivity) s₁.2 s₂.2 s₃.2 s₄.2 s₅.2 (by norm_num) (by norm_num)
  have hrate : ∀ e,
      linkRate (mergeGraph b m T hk).lab ((circuit b m T).faultRate (strength p p)) e ≤
      (mergeGraph b m T hk).boundaryFactor 2 e * lineRate b.other m p p e := by
    intro e
    refine ((linkRate_otherLab_le hp.le e).trans (rate_le hp.le hp.le (by omega) e)).trans
      (mul_le_mul_of_nonneg_right ?_ (lineRate_nonneg hp.le hp.le e))
    unfold MatchingGraph.boundaryFactor
    split_ifs with h1 h2
    · exact le_rfl
    · obtain ⟨x, hx, hxA⟩ := h1
      refine absurd ⟨x, hx, Or.inr ?_⟩ h2
      rcases hxA with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · exact one_le_two
    · exact le_rfl
  set D := min (T + 1) (min (k + 1) (m - k)) with hD
  have hD1 : 1 ≤ D := by omega
  have key := (mergeGraph b m T hk).prob_and_logicalFail_le (ε := lineRate b.other m p p)
    (steps := directions b.other) (S := readVertices m T k 2) (D := fun _ => D) (M := 1)
    (Acc := fun _ => True) (Bad := fun _ => False)
    (κ := 2) (ρ := ρ) (K := 5 / 4 * ρ) neg_mem_directions
    (fun μ u v h => (exists_lab_of_otherLab h).elim fun μ' h' => sub_mem_directions h')
    (fun μ e h => (exists_lab_of_otherLab h).elim fun μ' h' => lineRate_pos_of_lab hp h')
    (fun v h1 h2 => by
      simp only [mergeGraph, openEnd, seamStart, Set.mem_ofPred_eq] at h1 h2
      omega)
    (fun a ha μ e he hae => (exists_lab_of_otherLab he).elim fun μ' h' =>
      mem_readVertices_of_lab (j := 2) ha h' hae)
    (fun a ha l hl hend => by
      have h := sum_bounds hl
      obtain ⟨Y, -, rfl⟩ := mem_image.1 ha
      simp only [mergeGraph, openEnd, Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add] at hend
      omega)
    le_rfl (fun Φ _ a _ l _ hlt h => absurd h.pos (by omega)) hdec hw
    one_le_two hrate hρ0 hρ1 hsum (by positivity) (fun u x _ => hK _)
  rw [eventProb_eq_zero (R := fun _ => False) fun _ => not_false, zero_add, sum_const,
    nsmul_eq_mul] at key
  have h0 : 0 < 1 - ρ := by linarith
  have hc : (#(readVertices m T k 2) : ℝ) ≤ m + 1 := by
    exact_mod_cast (card_readVertices_le (m := m) (T := T) (k := k) 2 : _ ≤ m + 1)
  have hpow : ρ ^ D ≤ ρ ^ (T + 1) + ρ ^ min (k + 1) (m - k) := by
    rcases min_choice (T + 1) (min (k + 1) (m - k)) with h | h <;> rw [hD, h]
    · exact le_add_of_nonneg_right (by positivity)
    · exact le_add_of_nonneg_left (by positivity)
  refine (eventProb_mono hw.nonneg fun Φ h => ⟨trivial, h⟩).trans (key.trans ?_)
  obtain ⟨n, hn⟩ : ∃ n, D = n + 1 := ⟨_, (Nat.sub_add_cancel hD1).symm⟩
  calc _ = (#(readVertices m T k 2) : ℝ) * (5 * ρ ^ D / (1 - ρ)) := by
        simp only [hn]
        rw [max_eq_left (by omega), Nat.add_sub_cancel, pow_succ]
        ring
    _ ≤ ((m : ℝ) + 1) * (5 * (ρ ^ (T + 1) + ρ ^ min (k + 1) (m - k)) / (1 - ρ)) := by
        refine mul_le_mul hc ?_ (div_nonneg (by positivity) h0.le) (by positivity)
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by norm_num)) h0.le
    _ = _ := by ring

end FowlerCircuit
