/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.FowlerCircuit.OutputLaw
import FTQCLean.FT.Postselection.Gap.FowlerCircuit
import FTQCLean.FT.Postselection.Gap.OutputLaw
import QICLean.Analysis.TraceNorm.TraceDistance

/-!
# An encoded state that is accepted by the gap

In magic-state cultivation (Gidney, Shutty and Jones, arXiv:2409.17595) a magic state is grown
into a surface code of larger distance and is then accepted or rejected by the gap of the matching
decoder. This file proves what the gap contributes to the error of the accepted state.

Let `ψ` be an encoded state, for example a magic state, and let the input be a state `σ` within
trace distance `ε` of `ψ`. It is stored for `T + 1` rounds of Fowler's circuit with depolarizing
noise of rate `p < 1/980` on every operation, and a logical operator is measured. A run is rejected
if the gap is at most `g d log (1 / (980 p))`. **Given acceptance, the law of the decoded operator
is within `(ε + F) / (1 - R - ε)` of its law in `ψ`** in total variation
(`FowlerCircuit.eightStep_tvDist_accepted_le`), where, with `ρ = √(980 p)`,

* `F = 5 (T + 2) d ρ ^ ((1 + g) d) / (1 - ρ)` bounds the accepted failures;
* `R = 5 (T + 2) d ρ ^ ((1 - g) d) / (1 - ρ)` bounds the rejected runs.

So the storage adds an error with the larger exponent `(1 + g) d`, and the error `ε` of the input is
kept up to the factor `1 / (1 - R - ε)`.

## What is not proved

The circuit that injects and grows the state is not modelled: its error enters as `ε`. The gap
cannot lower `ε`, because an error of the input can look like a logical operator. The theorem is
about the measurement of one logical operator, `Z` or `X`, and not about the state after the last
round.

## Main statements

* `ComposableFT.tvDist_mixedPostselectedLaw_le_traceDistance`: the output law is a contraction from
  the trace distance to the total variation distance.
* `ComposableFT.tvDist_acceptedLaw_le_add`: the law given acceptance for a perturbed input.
* `FlatCircuit.cleanDetObsProb_eq_zero_of_fixed`: detectors are deterministic on a state that is
  fixed by their operators.
* `FowlerCircuit.IsEncoded`: the encoded states: the checks of the basis `b` fix the state, and the
  ancillas are in `|0⟩`.
* `FowlerCircuit.cleanObsLaw_eq`: the noiseless law is the Born law of the logical operator.
* `FowlerCircuit.eightStep_tvDist_accepted_le`: the theorem above.
-/

open Finset Matrix FTQCLean.Semantics QuantumCircuit ManyBody
open scoped ComplexOrder MatrixOrder

/-! ### Output laws and the trace distance -/

namespace QuantumCircuit.Circuit

variable {S : Type} [Fintype S] [DecidableEq S] {Γ : Geometry S}
  {G : Finset S → (S → Type) → (S → Type) → Type 1} [GateFamily G]
  {X Z : S → Type} [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)] [∀ s, Fintype (Z s)]
  (ev : Interpretation G) (c : Circuit Γ G X Z) {Ω : Type} [DecidableEq Ω] (r : c.Index → Ω)

theorem outcomeProb_sub (ρ σ : Matrix (Config X) (Config X) ℂ) (ω : Ω) :
    c.outcomeProb ev r (ρ - σ) ω = c.outcomeProb ev r ρ ω - c.outcomeProb ev r σ ω := by
  simp only [outcomeProb, prob, ← sum_sub_distrib, Matrix.mul_sub, Matrix.sub_mul, trace_sub,
    Complex.sub_re]

theorem outcomeProb_nonneg {ρ : Matrix (Config X) (Config X) ℂ} (hρ : ρ.PosSemidef) (ω : Ω) :
    0 ≤ c.outcomeProb ev r ρ ω :=
  sum_nonneg fun _ _ => (Complex.nonneg_iff.1 (hρ.mul_mul_conjTranspose_same _).trace_nonneg).1

/-- **A measured circuit does not increase distances**: the output laws of two states are at most as
far apart in total variation as the states in trace distance. -/
theorem statDist_outcomeProb_le [Fintype Ω] (hc : c.Forall ev KrausFamily.IsTP)
    {ρ σ : Matrix (Config X) (Config X) ℂ} (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian)
    (ht : ρ.trace = σ.trace) :
    statDist (c.outcomeProb ev r ρ) (c.outcomeProb ev r σ) ≤ traceDistance ρ σ := by
  obtain ⟨h1, h2⟩ := re_trace_posPart_eq_traceDistance hρ hσ ht
  have hpos : ((ρ - σ)⁺).PosSemidef := Matrix.nonneg_iff_posSemidef.1 (CFC.posPart_nonneg _)
  have hneg : ((ρ - σ)⁻).PosSemidef := Matrix.nonneg_iff_posSemidef.1 (CFC.negPart_nonneg _)
  have hle : ∀ ω, |c.outcomeProb ev r ρ ω - c.outcomeProb ev r σ ω| ≤
      c.outcomeProb ev r (ρ - σ)⁺ ω + c.outcomeProb ev r (ρ - σ)⁻ ω := by
    intro ω
    rw [← outcomeProb_sub]
    conv_lhs => rw [← CFC.posPart_sub_negPart (ρ - σ) (hρ.sub hσ), outcomeProb_sub]
    have a := outcomeProb_nonneg ev c r hpos ω
    have b := outcomeProb_nonneg ev c r hneg ω
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have h3 := sum_le_sum fun ω (_ : ω ∈ univ) => hle ω
  rw [sum_add_distrib, sum_outcomeProb_eq_trace ev c hc, sum_outcomeProb_eq_trace ev c hc, h1,
    h2] at h3
  unfold statDist
  linarith

end QuantumCircuit.Circuit

namespace ComposableFT

variable {Q D O : Type} [Fintype Q] [DecidableEq Q] [Fintype D] [Fintype O] [DecidableEq D]
  [DecidableEq O]

/-- The output law of the postselected decoder is a contraction from the trace distance of the input
states to the total variation distance. -/
theorem tvDist_mixedPostselectedLaw_le_traceDistance (c : FlatCircuit Q)
    (hc : FlatCircuit.MeasHermitian c) (δ : DetectorData c D O) (Λ : FaultModel c)
    (dec : Decoder (dem c δ Λ)) (rej : (D → F2) → Prop) (d₀ : D → F2)
    {ρ σ : Matrix (Q → F2) (Q → F2) ℂ} (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian)
    (ht : ρ.trace = σ.trace) {w : Finset Λ.Mech → ℝ} (hw0 : ∀ E, 0 ≤ w E) (hw1 : ∑ E, w E = 1) :
    tvDist (mixedPostselectedLaw c δ Λ dec rej d₀ ρ w)
      (mixedPostselectedLaw c δ Λ dec rej d₀ σ w) ≤ traceDistance ρ σ := by
  have h1 : ∀ E : Finset Λ.Mech,
      ∑ y, |postselectedLaw c δ Λ dec rej d₀ ρ (F2.indicator E) y -
        postselectedLaw c δ Λ dec rej d₀ σ (F2.indicator E) y| ≤ 2 * traceDistance ρ σ := by
    intro E
    have h := Circuit.statDist_outcomeProb_le StabGate.ev
      (FlatCircuit.toNoisyQICCircuit c Λ (F2.indicator E))
      (postselectDetObs (dem c δ Λ) dec rej d₀ ∘
        FlatCircuit.noisyDetObsReadout c δ Λ (F2.indicator E))
      (FlatCircuit.toNoisyQICCircuit_forall_isTP c hc Λ _) hρ hσ ht
    unfold statDist at h
    unfold postselectedLaw
    linarith
  rw [tvDist_eq_statDist]
  unfold statDist mixedPostselectedLaw mixedLaw
  have h2 : ∑ y : Option (O → F2),
      |∑ E, w E * postselectedLaw c δ Λ dec rej d₀ ρ (F2.indicator E) y -
        ∑ E, w E * postselectedLaw c δ Λ dec rej d₀ σ (F2.indicator E) y| ≤
      ∑ E, w E * (2 * traceDistance ρ σ) := by
    calc _ ≤ ∑ y : Option (O → F2), ∑ E, w E *
          |postselectedLaw c δ Λ dec rej d₀ ρ (F2.indicator E) y -
            postselectedLaw c δ Λ dec rej d₀ σ (F2.indicator E) y| := by
          refine sum_le_sum fun y _ => ?_
          rw [← sum_sub_distrib]
          refine (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun E _ => ?_)
          rw [← mul_sub, abs_mul, abs_of_nonneg (hw0 E)]
      _ ≤ _ := by
          rw [sum_comm]
          refine sum_le_sum fun E _ => ?_
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left (h1 E) (hw0 E)
  rw [← sum_mul, hw1, one_mul] at h2
  linarith

/-- **The law given acceptance for a perturbed law.** Let the law `A` have the abort probability
`1 - a`, let its accepted part be within `η / a` of `π`, and let `M` be within `ε < a` of `A`. Then
the accepted part of `M` is within `(ε + η) / (a - ε)` of `π`. -/
theorem tvDist_acceptedLaw_le_add {Out : Type*} [Fintype Out] {A M : OptionOutLaw Out}
    {π : Out → ℝ} (hπ : IsProbDist π) (hA : IsProbDist A) (hM : IsProbDist M) {ε η : ℝ}
    (hη : 0 ≤ η) (hMA : tvDist M A ≤ ε) (hε : ε < 1 - abortProb A)
    (hacc : tvDist (acceptedLaw A) π ≤ η / (1 - abortProb A)) :
    tvDist (acceptedLaw M) π ≤ (ε + η) / (1 - abortProb A - ε) := by
  have hε0 : 0 ≤ ε := (tvDist_nonneg _ _).trans hMA
  set a := 1 - abortProb A with ha
  set b := 1 - abortProb M with hb
  have ha0 : 0 < a := by linarith
  have hnone : |M none - A none| ≤ ε := by
    have h := abs_sum_sub_le_statDist (hM.sum_eq_one.trans hA.sum_eq_one.symm)
      ({none} : Finset (Option Out))
    simp only [sum_singleton] at h
    exact h.trans hMA
  have hab : |a - b| = |M none - A none| := by
    congr 1
    simp only [ha, hb, abortProb]
    ring
  have hb0 : a - ε ≤ b := by linarith [(abs_le.1 (hab.trans_le hnone)).2]
  have hbpos : 0 < b := by linarith
  -- the two parts of the error
  have h1 : ∑ o, |M (some o) - A (some o)| + |M none - A none| ≤ 2 * ε := by
    have h := hMA
    rw [tvDist_eq_statDist] at h
    unfold statDist at h
    rw [Fintype.sum_option] at h
    linarith
  have h2 : ∑ o, |A (some o) - a * π o| ≤ 2 * η := by
    have h := hacc
    rw [tvDist_eq_statDist, le_div_iff₀ ha0] at h
    unfold statDist at h
    have h3 : ∑ o, |A (some o) - a * π o| = (∑ o, |acceptedLaw A o - π o|) * a := by
      rw [sum_mul]
      refine sum_congr rfl fun o _ => ?_
      rw [← abs_of_pos ha0, ← abs_mul, abs_of_pos ha0]
      congr 1
      rw [acceptedLaw, ← ha]
      field_simp
    rw [h3]
    linarith
  have h3 : ∑ o, |M (some o) - b * π o| ≤ 2 * (ε + η) := by
    calc ∑ o, |M (some o) - b * π o|
        ≤ ∑ o, (|M (some o) - A (some o)| + |A (some o) - a * π o| + |a - b| * π o) := by
          refine sum_le_sum fun o _ => ?_
          have h4 : M (some o) - b * π o =
              (M (some o) - A (some o)) + (A (some o) - a * π o) + (a - b) * π o := by ring
          rw [h4, ← abs_of_nonneg (hπ.nonneg o), ← abs_mul, abs_of_nonneg (hπ.nonneg o)]
          exact abs_add_three _ _ _
      _ ≤ 2 * (ε + η) := by
          rw [sum_add_distrib, sum_add_distrib, ← mul_sum, hπ.sum_eq_one, hab]
          linarith
  have h4 : tvDist (acceptedLaw M) π * b ≤ ε + η := by
    rw [tvDist_eq_statDist]
    unfold statDist
    have h5 : (∑ o, |acceptedLaw M o - π o|) * b = ∑ o, |M (some o) - b * π o| := by
      rw [sum_mul]
      refine sum_congr rfl fun o _ => ?_
      rw [← abs_of_pos hbpos, ← abs_mul, abs_of_pos hbpos]
      congr 1
      rw [acceptedLaw, ← hb]
      field_simp
    rw [mul_assoc, h5]
    linarith
  exact ((le_div_iff₀ hbpos).2 h4).trans
    (div_le_div_of_nonneg_left (by linarith) (by linarith) hb0)

end ComposableFT

/-! ### Deterministic detectors on encoded states -/

namespace FlatCircuit

variable {Q D O : Type} [Fintype Q] [DecidableEq Q] [Fintype D] [Fintype O] [DecidableEq D]
  [DecidableEq O]

/-- The empty parity has the trivial operator. -/
theorem backPropPauli_zero (c : FlatCircuit Q) : backPropPauli c 0 = 1 := by
  induction c with
  | nil => rfl
  | cons a c ih =>
    cases a with
    | gate g => exact (congrArg _ ih).trans (map_one _)
    | mpp P =>
      change (if (0 : F2) = 1 then P else 1) * backPropPauli c 0 = 1
      rw [ih, ite_eq_right zero_ne_one, one_mul]

/-- The empty parity commutes with every measurement. -/
theorem isCommutingCheck_zero (c : FlatCircuit Q) : IsCommutingCheck c 0 := by
  induction c with
  | nil => trivial
  | cons a c ih =>
    cases a with
    | gate g => exact ih
    | mpp P =>
      refine ⟨?_, ih⟩
      change Symp.form (backPropSymp c 0) P.toSymp = 0
      rw [← toSymp_backPropPauli, backPropPauli_zero]
      simp

/-- **Detectors on a state fixed by their operators.** The operator of a detector at the start of
the circuit is its back-propagated parity. If these operators fix `ψ`, all detectors of the
noiseless circuit are `0` with certainty on the input `ψ`. -/
theorem cleanDetObsProb_eq_zero_of_fixed {c : FlatCircuit Q} (hc : MeasHermitian c)
    (δ : DetectorData c D O) (hcomm : ∀ d, IsCommutingCheck c (δ.det d)) {ψ : (Q → F2) → ℂ}
    (hfix : ∀ d, Pauli.toMatrix (backPropPauli c (δ.det d)) *ᵥ ψ = ψ) (d : D → F2) (o : O → F2)
    (hd : d ≠ 0) : cleanDetObsProb c δ (vecMulVec ψ (star ψ)) (d, o) = 0 := by
  rw [cleanDetObsProb, Circuit.outcomeProb]
  refine sum_eq_zero fun p hp => ?_
  have hp' : δ.det *ᵥ readout c p = d := congrArg Prod.fst (mem_filter.1 hp).2
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hd
  have hk1 : δ.det k ⬝ᵥ readout c p = 1 := by
    have h := congrFun hp' k
    rw [← (F2.eq_zero_or_eq_one (d k)).resolve_left hk, ← h]
    rfl
  have hzero : branchOp c (readout c p) *ᵥ ψ = 0 := by
    have h1 := congrArg (· *ᵥ ψ) (branchOp_mul_toMatrix_backPropPauli c hc (hcomm k) (readout c p))
    simp only [← mulVec_mulVec, hfix k, hk1, smul_mulVec] at h1
    rw [show ((1 : F2).val) = 1 from rfl, pow_one, neg_smul, one_smul] at h1
    exact funext fun s => CharZero.eq_neg_self_iff.1 (congrFun h1 s)
  rw [Circuit.prob, toQICCircuit_kraus_eq_branchOp c p, mul_vecMulVec, hzero]
  simp

end FlatCircuit

/-! ### Fowler's circuit -/

namespace FowlerCircuit

open ComposableFT

variable {m T : ℕ} {b : CheckBasis}

/-- The data qubits of the check `(i + 1, Y)`, by their roles. -/
def checkSupport (i : Fin m) (Y : Fin (m + 1)) : Qubit m T → F2
  | .h X Y' => if (X.val = i ∨ X.val = i + 1) ∧ Y' = Y then 1 else 0
  | .v i' Y' => if i' = i ∧ (Y.val = Y' ∨ Y.val = Y' + 1) then 1 else 0
  | _ => 0

/-- The Pauli operator at the start of the circuit that acts on the qubits whose roles lie in `r`:
by the operator of the basis `b` on the data qubits, and by `Z` on the ancillas of the checks of
the basis `b`. -/
def startOp (b : CheckBasis) (r : Qubit m T → F2) : Pauli (Qubit m T) :=
  Pauli.framed (frame b 0) fun q => r (q.role b)

/-- **An encoded state** `ψ` at the start of the memory experiment in the basis `b`: a unit vector
that is fixed by all checks of the basis `b`, with the ancillas of these checks in `|0⟩`. The
logical qubit is in an arbitrary state, for example a magic state. -/
structure IsEncoded (b : CheckBasis) (m T : ℕ) (ψ : (Qubit m T → F2) → ℂ) : Prop where
  /-- The state is normalized. -/
  norm : star ψ ⬝ᵥ ψ = 1
  /-- The checks of the basis `b` fix the state. -/
  check : ∀ i Y, Pauli.toMatrix (startOp b (checkSupport i Y)) *ᵥ ψ = ψ
  /-- The ancillas of the checks are in `|0⟩`. -/
  ancilla : ∀ r i Y, Pauli.toMatrix (startOp b (Pi.single (Qubit.za r i Y) 1)) *ᵥ ψ = ψ

open Classical in
/-- The region of a detector at the start of the circuit: the data qubits of its check, if it is a
detector of the first round, and the ancillas of the check in the rounds that it compares. -/
theorem potential_zero_eq (t : Fin (T + 2)) (i : Fin m) (Y : Fin (m + 1)) :
    (fun q : Qubit m T => potential b
      (fun v => if v ∈ ({detPos ((t, i, Y) : Det m T)} : Set _) then (1 : F2) else 0) 0 q) =
      (if t.val = 0 then checkSupport i Y else 0) +
        ∑ r : Fin (T + 1),
          if t.val = r ∨ t.val = r + 1 then Pi.single (Qubit.za r i Y) 1 else 0 := by
  have hl := lag_mem b
  have h2 : ∀ {p p' r : Prop} [Decidable p] [Decidable p'] [Decidable r], ¬ (p ∧ p') →
      (p ∨ p' ↔ r) → (if p then (1 : F2) else 0) + (if p' then 1 else 0) = if r then 1 else 0 := by
    intro p p' r _ _ _ h h'
    by_cases hp : p <;> by_cases hp' : p' <;> simp_all
  funext q
  rw [Pi.add_apply, Finset.sum_apply]
  cases q with
  | h X Y' =>
    rw [potential_h _ (s := 0) (s' := 0) (by omega) (by omega) (by omega),
      sum_eq_zero fun r _ => by split_ifs <;> simp, add_zero]
    have : (if t.val = 0 then checkSupport i Y else 0 : Qubit m T → F2) (.h X Y') =
        if t.val = 0 ∧ (X.val = i ∨ X.val = i + 1) ∧ Y' = Y then 1 else 0 := by
      by_cases ht : t.val = 0 <;> simp [ht, checkSupport]
    rw [this]
    refine h2 ?_ ?_ <;>
      simp only [detPos, Set.mem_singleton_iff, Prod.mk.injEq, Fin.ext_iff] <;> omega
  | v i' Y' =>
    rw [potential_v _ (s := 0) (s' := 0) (by omega) (by omega) (by omega),
      sum_eq_zero fun r _ => by split_ifs <;> simp, add_zero]
    have : (if t.val = 0 then checkSupport i Y else 0 : Qubit m T → F2) (.v i' Y') =
        if t.val = 0 ∧ i' = i ∧ (Y.val = Y' ∨ Y.val = Y' + 1) then 1 else 0 := by
      by_cases ht : t.val = 0 <;> simp [ht, checkSupport]
    rw [this]
    refine h2 ?_ ?_ <;>
      simp only [detPos, Set.mem_singleton_iff, Prod.mk.injEq, Fin.ext_iff] <;> omega
  | za r i' Y' =>
    rw [potential_za _ (by omega)]
    have h3 : (if t.val = 0 then checkSupport i Y else 0 : Qubit m T → F2) (.za r i' Y') = 0 := by
      split_ifs <;> rfl
    have h4 : ∑ r' : Fin (T + 1), (if t.val = r' ∨ t.val = r' + 1 then
        Pi.single (Qubit.za r' i Y) 1 else 0 : Qubit m T → F2) (.za r i' Y') =
        if (t.val = r ∨ t.val = r + 1) ∧ i' = i ∧ Y' = Y then 1 else 0 := by
      rw [sum_eq_single r]
      · by_cases h : t.val = r ∨ t.val = r + 1 <;> simp [h, Pi.single_apply]
      · intro r' _ hr
        split_ifs
        · simp [Ne.symm hr]
        · rfl
      · simp
    rw [h3, h4, zero_add]
    refine h2 ?_ ?_ <;>
      simp only [detPos, Set.mem_singleton_iff, Prod.mk.injEq, Fin.ext_iff] <;> omega
  | xa r X Y' =>
    rw [potential_xa_eq_zero _ (by omega) (by omega) (by omega),
      sum_eq_zero fun r _ => by split_ifs <;> simp, add_zero]
    split_ifs <;> rfl

theorem startOp_add (b : CheckBasis) (r r' : Qubit m T → F2) :
    startOp b (r + r') = startOp b r * startOp b r' := by
  have h : (startOp b r).z ⬝ᵥ (startOp b r').x = 0 := by
    refine sum_eq_zero fun q _ => ?_
    simp only [startOp, Pauli.framed]
    cases frame b 0 q <;> simp
  ext q
  · simp only [startOp, Pauli.framed, GenPauli.mul_x, Pi.add_apply]
    split_ifs <;> simp
  · simp only [startOp, Pauli.framed, GenPauli.mul_z, Pi.add_apply]
    split_ifs <;> simp
  · rw [GenPauli.mul_phase, h]
    simp [startOp, Pauli.framed]

theorem startOp_zero (b : CheckBasis) : startOp b (0 : Qubit m T → F2) = 1 :=
  Pauli.framed_zero _

/-- The operators of all detectors fix an encoded state. -/
theorem IsEncoded.fixed {ψ : (Qubit m T → F2) → ℂ} (h : IsEncoded b m T ψ) (d : Det m T) :
    Pauli.toMatrix (FlatCircuit.backPropPauli (circuit b m T).flat ((detectors b m T).det d)) *ᵥ ψ =
      ψ := by
  classical
  obtain ⟨t, i, Y⟩ := d
  have hreg := ((isRegion_detParity (b := b) ((t, i, Y) : Det m T)).hasRegion_tail
    (Nat.zero_le _)).backProp
  have hstart : FlatCircuit.backPropPauli (circuit b m T).flat
      ((detectors b m T).det (t, i, Y)) = startOp b fun q => potential b
        (fun v => if v ∈ ({detPos ((t, i, Y) : Det m T)} : Set _) then (1 : F2) else 0) 0 q := hreg
  rw [hstart, potential_zero_eq]
  have hzero : Pauli.toMatrix (startOp b (0 : Qubit m T → F2)) *ᵥ ψ = ψ := by
    rw [startOp_zero, map_one, one_mulVec]
  have hadd : ∀ r r' : Qubit m T → F2, Pauli.toMatrix (startOp b r) *ᵥ ψ = ψ →
      Pauli.toMatrix (startOp b r') *ᵥ ψ = ψ → Pauli.toMatrix (startOp b (r + r')) *ᵥ ψ = ψ := by
    intro r r' h1 h2
    rw [startOp_add, map_mul, ← mulVec_mulVec, h2, h1]
  refine hadd _ _ ?_ ?_
  · split_ifs
    · exact h.check i Y
    · exact hzero
  · refine sum_induction _ (fun r => Pauli.toMatrix (startOp b r) *ᵥ ψ = ψ) hadd hzero
      fun r _ => ?_
    split_ifs
    · exact h.ancilla r i Y
    · exact hzero

/-- The product state in which the data qubits are in `|0⟩` or `|+⟩` is an encoded state. -/
theorem isEncoded_productKet : IsEncoded b m T (productKet (measBasis b)) where
  norm := star_productKet_dotProduct _
  check i Y := toMatrix_framed_mulVec_productKet fun q hq => by
    cases b <;> cases q <;> first | rfl | exact (hq rfl).elim
  ancilla r i Y := toMatrix_framed_mulVec_productKet fun q hq => by
    cases b <;> cases q <;> first | rfl | exact (hq (by simp [Qubit.role, Qubit.transpose])).elim

theorem isCommutingCheck_det (d : Det m T) :
    FlatCircuit.IsCommutingCheck (circuit b m T).flat ((detectors b m T).det d) :=
  ((isRegion_detParity (b := b) d).hasRegion_tail (Nat.zero_le _)).comm

theorem IsEncoded.cleanDetObsProb_eq_zero {ψ : (Qubit m T → F2) → ℂ} (h : IsEncoded b m T ψ)
    (d : Det m T → F2) (o : Fin 1 → F2) (hd : d ≠ 0) :
    FlatCircuit.cleanDetObsProb (circuit b m T).flat (detectors b m T)
      (vecMulVec ψ (star ψ)) (d, o) = 0 :=
  FlatCircuit.cleanDetObsProb_eq_zero_of_fixed (circuit b m T).measHermitian_flat _
    isCommutingCheck_det h.fixed d o hd

/-- **The noiseless law of the logical operator** for the input `ψ`: the law of the measured logical
operator of the basis `b` when no fault occurs. -/
noncomputable def logicalLaw (b : CheckBasis) (m T : ℕ) (ψ : (Qubit m T → F2) → ℂ) :
    (Fin 1 → F2) → ℝ :=
  cleanObsLaw (circuit b m T).flat (detectors b m T) (vecMulVec ψ (star ψ))

theorem IsEncoded.isProbDist_logicalLaw {ψ : (Qubit m T → F2) → ℂ} (h : IsEncoded b m T ψ) :
    IsProbDist (logicalLaw b m T ψ) :=
  isProbDist_cleanObsLaw _ (circuit b m T).measHermitian_flat _ h.norm

/-- **The Born rule for the logical operator**, for any choice of detectors that are deterministic
on the input `ψ`: the noiseless law of the experiment is the law of the logical operator of the
basis `b`. -/
theorem cleanObsLaw_obs_eq {D : Type} [Fintype D] [DecidableEq D]
    (δ : DetectorData (circuit b m T).flat D (Fin 1)) (hobs : δ.obs = (detectors b m T).obs)
    {ψ : (Qubit m T → F2) → ℂ} (hnorm : star ψ ⬝ᵥ ψ = 1)
    (hz : ∀ (d : D → F2) (o : Fin 1 → F2), d ≠ 0 → FlatCircuit.cleanDetObsProb
      (circuit b m T).flat δ (vecMulVec ψ (star ψ)) (d, o) = 0) (o : Fin 1 → F2) :
    cleanObsLaw (circuit b m T).flat δ (vecMulVec ψ (star ψ)) o =
      (1 + (-1) ^ (o 0).val * (star ψ ⬝ᵥ (Pauli.toMatrix (startOp b obsParity) *ᵥ ψ)).re) / 2 := by
  classical
  have hreg := (isRegion_obsParity (b := b) (m := m) (T := T)).hasRegion_tail (Nat.zero_le _)
  have hpot : (fun q : Qubit m T => potential b
      (fun v => if v ∈ boundaryA then (1 : F2) else 0) 0 q) = obsParity := by
    have hl := lag_mem b
    funext q
    cases q with
    | h X Y =>
      rw [potential_h _ (s := 0) (s' := 0) (by omega) (by omega) (by omega)]
      have : ¬ ((X.val : ℤ) + 1 = 0) := by omega
      simp [boundaryA, obsParity, this]
    | v i Y =>
      rw [potential_v _ (s := 0) (s' := 0) (by omega) (by omega) (by omega)]
      have : ¬ ((i.val : ℤ) + 1 = 0) := by omega
      simp [boundaryA, obsParity, this]
    | za r i Y =>
      rw [potential_za _ (by omega)]
      have : ¬ ((i.val : ℤ) + 1 = 0) := by omega
      simp [boundaryA, obsParity, this]
    | xa r X Y => exact potential_xa_eq_zero _ (by omega) (by omega) (by omega) _ _
  have hback : FlatCircuit.backPropPauli (circuit b m T).flat ((detectors b m T).obs 0) =
      startOp b obsParity := by
    rw [← hpot]
    exact hreg.backProp
  have hcomm1 : FlatCircuit.IsCommutingCheck (circuit b m T).flat ((detectors b m T).obs 0) :=
    hreg.comm
  have hrow : ∀ s : Fin 1 → F2, s ᵥ* (detectors b m T).obs = s 0 • (detectors b m T).obs 0 := by
    intro s
    funext k
    simp [vecMul, dotProduct]
  have hborn := FlatCircuit.sum_cleanDetObsProb_eq (circuit b m T).flat
    (circuit b m T).measHermitian_flat δ (fun s => ?_) (vecMulVec ψ (star ψ)) o
  · rw [hobs] at hborn
    rw [sum_eq_single 0 (fun d _ hd => hz d o hd)
      (fun h => absurd (mem_univ _) h)] at hborn
    rw [cleanObsLaw_apply hz]
    refine Eq.trans hborn ?_
    have htwo : ∀ f : F2 → ℂ, ∑ x, f x = f 0 + f 1 := Fin.sum_univ_two
    rw [← (Equiv.funUnique (Fin 1) F2).symm.sum_comp, htwo]
    have h0 : ((Equiv.funUnique (Fin 1) F2).symm 0) ᵥ* (detectors b m T).obs = 0 := by
      rw [hrow]
      exact zero_smul _ _
    have h1 : ((Equiv.funUnique (Fin 1) F2).symm 1) ᵥ* (detectors b m T).obs =
        (detectors b m T).obs 0 := by
      rw [hrow]
      exact one_smul _ _
    have h2 : ∀ x : F2, ((Equiv.funUnique (Fin 1) F2).symm x) ⬝ᵥ o = x * o 0 := by
      intro x
      simp [dotProduct]
    rw [h0, h1, h2, h2, FlatCircuit.backPropPauli_zero, hback, map_one, Matrix.one_mul,
      trace_vecMulVec, dotProduct_comm ψ, hnorm, zero_mul, one_mul, mul_vecMulVec,
      trace_vecMulVec, dotProduct_comm _ (star ψ)]
    have h3 : ((-1 : ℂ) ^ (o 0).val) = (((-1 : ℝ) ^ (o 0).val : ℝ) : ℂ) := by push_cast; rfl
    rw [h3, show ((0 : F2).val) = 0 from rfl, pow_zero, one_mul, Fintype.card_fin, pow_one,
      show ((2 : ℂ)⁻¹) = (((2 : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul,
      Complex.add_re, Complex.one_re, Complex.re_ofReal_mul]
    ring
  · rw [hobs, hrow]
    rcases F2.eq_zero_or_eq_one (s 0) with hs | hs
    · rw [hs, zero_smul]
      exact FlatCircuit.isCommutingCheck_zero _
    · rw [hs, one_smul]
      exact hcomm1

/-- **The Born rule for the logical operator.** The noiseless law of the memory experiment is the
law of the logical operator `L` of the basis `b`, the product of the operators of the basis over the
data qubits `h 0 Y` (in the basis `X`: `h X 0`): the value `o` has probability
`(1 ± ⟨ψ, L ψ⟩) / 2`. -/
theorem IsEncoded.logicalLaw_eq {ψ : (Qubit m T → F2) → ℂ} (h : IsEncoded b m T ψ)
    (o : Fin 1 → F2) :
    logicalLaw b m T ψ o =
      (1 + (-1) ^ (o 0).val * (star ψ ⬝ᵥ (Pauli.toMatrix (startOp b obsParity) *ᵥ ψ)).re) / 2 :=
  cleanObsLaw_obs_eq (detectors b m T) rfl h.norm h.cleanDetObsProb_eq_zero o

/-- **An encoded state that is accepted by the gap** (circuit-level noise, the printed circuit). Let
`ψ` be an encoded state, `σ` a state within trace distance `ε` of `ψ`, and `p < 1/980`. The state
`σ` is stored for `T + 1` rounds, the logical operator of the basis `b` is measured, and a matching
decoder rejects the run if the gap is at most `g d log (1 / (980 p))`, where `d = m + 1`. Let

`F = 5 (T + 2) d ρ ^ ((1 + g) d) / (1 - ρ)`, `R = 5 (T + 2) d ρ ^ ((1 - g) d) / (1 - ρ)`,
`ρ = √(980 p)`.

If `R + ε < 1`, the law of the decoded logical operator, given that the run is accepted, is within
`(ε + F) / (1 - R - ε)` of its law in the state `ψ`. -/
theorem eightStep_tvDist_accepted_le {p g : ℝ} (hg : 0 ≤ g) (hp : 0 < p) (hp0 : p < 1 / 980)
    (hm : 1 ≤ m) {dec : Decoder (problem b m T)} (hdec : IsMatchingDecoder p p dec)
    {ψ : (Qubit m T → F2) → ℂ} (hψ : IsEncoded b m T ψ)
    {σ : Matrix (Qubit m T → F2) (Qubit m T → F2) ℂ} (hσ : σ.PosSemidef) (hσ1 : σ.trace = 1)
    {ε F R : ℝ} (hε : traceDistance σ (vecMulVec ψ (star ψ)) ≤ ε)
    (hF : 5 * (T + 2) * (m + 1) * √(p * 980) ^ ((1 + g) * (m + 1)) / (1 - √(p * 980)) ≤ F)
    (hR : 5 * (T + 2) * (m + 1) * √(p * 980) ^ ((1 - g) * (m + 1)) / (1 - √(p * 980)) ≤ R)
    (hRε : R + ε < 1) :
    tvDist (acceptedLaw (mixedPostselectedLaw (circuit b m T).flat (detectors b m T)
        (circuit b m T).faultModel dec
        ((problem b m T).SmallGap ((matchingGraph b m T).linkCost (lineRate b m p p))
          (gapThreshold 980 m p g)) 0 σ ((circuit b m T).depolWeight (strength p p))))
      (logicalLaw b m T ψ) ≤ (ε + F) / (1 - R - ε) := by
  set rej := (problem b m T).SmallGap ((matchingGraph b m T).linkCost (lineRate b m p p))
    (gapThreshold 980 m p g)
  set w := (circuit b m T).depolWeight (strength p p)
  have hw : IsLocalStochastic w _ := (circuit b m T).isLocalStochastic_depolWeight
    (strength_nonneg hp.le hp.le) fun n => by unfold strength; split_ifs <;> linarith
  have hρ : (vecMulVec ψ (star ψ)).PosSemidef := posSemidef_vecMulVec_self_star ψ
  have hρ1 : (vecMulVec ψ (star ψ)).trace = 1 := by
    rw [trace_vecMulVec, dotProduct_comm, hψ.norm]
  have hz := hψ.cleanDetObsProb_eq_zero
  have hπ := hψ.isProbDist_logicalLaw
  have habort := abortProb_mixedPostselectedLaw (circuit b m T).flat (detectors b m T)
    (circuit b m T).faultModel rej (vecMulVec ψ (star ψ)) 0 hdec.1 hz hπ w
  have hrej := habort.trans_le ((eightStep_rejected_le hg hp hp0 hm).trans hR)
  have hε0 : 0 ≤ ε := (traceDistance_nonneg _ _).trans hε
  have h1 := tvDist_acceptedLaw_le (circuit b m T).flat (detectors b m T)
    (circuit b m T).faultModel rej (vecMulVec ψ (star ψ)) 0 hdec.1 hz hπ hw.nonneg hw.sum_eq_one
    (by rw [← habort]; linarith)
  rw [← habort] at h1
  have hdist : ∀ ρ : Matrix (Qubit m T → F2) (Qubit m T → F2) ℂ, ρ.PosSemidef → ρ.trace = 1 →
      IsProbDist (mixedPostselectedLaw (circuit b m T).flat (detectors b m T)
        (circuit b m T).faultModel dec rej 0 ρ w) := by
    intro ρ h1 h2
    refine isProbDist_mixedLaw hw.nonneg hw.sum_eq_one fun E => ⟨fun y => ?_, ?_⟩
    · exact Circuit.outcomeProb_nonneg _ _ _ h1 y
    · refine (sum_outcomeProb_eq_trace StabGate.ev _ (FlatCircuit.toNoisyQICCircuit_forall_isTP _
        (circuit b m T).measHermitian_flat _ _) _ ρ).trans ?_
      rw [h2, Complex.one_re]
  have hfail : 0 ≤ acceptedFail p p (gapThreshold 980 m p g) dec :=
    Finset.sum_nonneg fun Φ _ => hw.nonneg Φ
  have hF' := (eightStep_acceptedFail_le g hp hp0 hm hdec).trans hF
  refine (tvDist_acceptedLaw_le_add hπ (hdist _ hρ hρ1) (hdist _ hσ hσ1) hfail
    ((tvDist_mixedPostselectedLaw_le_traceDistance _ (circuit b m T).measHermitian_flat _ _ dec rej
      0 hσ.isHermitian hρ.isHermitian (hσ1.trans hρ1.symm) hw.nonneg hw.sum_eq_one).trans hε)
    (by linarith) h1).trans ?_
  exact div_le_div₀ (by linarith) (by linarith) (by linarith) (by linarith)

end FowlerCircuit
