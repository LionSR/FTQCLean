/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.FowlerCircuit.LayeredDeterminism
import FTQCLean.FT.FowlerCircuit.LayeredThreshold

/-!
# The threshold of the surface code for the measured outcomes

`Threshold.lean` bounds the probability that the errors of the syndrome extraction circuit of the
planar surface code flip the corrected logical readout. This file turns the bound into a statement
on the measurement outcomes of the noisy quantum circuit, with probabilities given by the Born rule.
The data qubits start in the logical state `|0⟩` of the code, the ancillas of the `X`-checks in
`|+⟩` and the ancillas of the `Z`-checks in `|0⟩` (Fowler `1206.0800`, Fig. 2, where the state `|+⟩`
is prepared by a Hadamard gate).

Without errors all detection events and the logical readout have fixed values, since the `X`-checks
commute with the `Z`-checks and with the logical `Z` operator. The decoder corrects the measured
logical readout by the parity of the matching of the changed detection events. The corrected readout
differs from its fixed value with at most the probability of `prob_fails_le`.

## Main definitions

* `PlanarCode.stabX m C`: the span of the `X`-checks.
* `PlanarCode.inputState m C T`: the stabilizer state at the start of the circuit.
* `PlanarCode.outcomeLaw O cyc p ψ`: the distribution of the detection events and of the logical
  readout of the noisy circuit on the input state `ψ`, by the Born rule.

## Main results

* `PlanarCode.exists_mem_codeSpace_inputState`: the input state exists.
* `PlanarCode.isStateDeterministic_detectors`: without errors the detection events and the logical
  readout are deterministic.
* `PlanarCode.prob_wrong_readout_le`: **the threshold theorem for the measured outcomes**.
-/

open Matrix ParallelSched FlatCircuit Finset

namespace PlanarCode

variable {m C T : ℕ}

/-! ### Deterministic detection events -/

/-- Equality of qubits of the circuit is decidable. -/
instance instDecidableEqQubit : DecidableEq (Qubit m C T) := fun a b => instDecidableEqSum a b

/-- The `X`-check `a` as a vector on the data qubits. -/
def xCheck (a : XCheck m C) (q : Data m C) : F2 :=
  ∑ k : Fin 4, if xData a k = some q then 1 else 0

variable (m C) in
/-- The span of the `X`-checks: the `X`-type stabilizers of the logical state `|0⟩`. -/
def stabX : LinearCode F2 (Data m C) := Submodule.span F2 (Set.range xCheck)

/-- An `X`-check, applied as an error at the start of the circuit, has no effect. -/
theorem IsEndSum.xCheck_dotProduct {δ : ℕ → ℕ → ℕ → F2} {f : ℕ → Data m C → F2}
    (hf : IsEndSum C δ f) (a : XCheck m C) : xCheck a ⬝ᵥ f 0 = 0 := by
  obtain ⟨i, c⟩ := a
  have h1 : xCheck (i, c) ⬝ᵥ f 0 = ∑ k : Fin 4, (xData (i, c) k).elim 0 (f 0) := by
    simp only [dotProduct, xCheck, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    cases xData (i, c) k <;> simp
  have hN : f 0 (Sum.inl (i.castSucc, c)) = δ i c 0 + δ i (c + 1) 0 := by
    simpa using hf.horizontal 0 0 i.castSucc c (by norm_num)
  have hS : f 0 (Sum.inl (i.succ, c)) = δ (i + 1) c 0 + δ (i + 1) (c + 1) 0 := by
    simpa using hf.horizontal 0 0 i.succ c (by norm_num)
  have hW : (xData (i, c) 1).elim 0 (f 0) = δ i c 0 + δ (i + 1) c 0 := by
    refine Fin.cases ?_ (fun c' => ?_) c
    · rw [xData_west_zero, Option.elim_none, Fin.val_zero, hf.left i (i + 1) 0 0]
      grind
    · rw [xData_west_succ]
      simpa using hf.vertical 0 0 i c' (by norm_num)
  have hE : (xData (i, c) 2).elim 0 (f 0) = δ i (c + 1) 0 + δ (i + 1) (c + 1) 0 := by
    refine Fin.lastCases ?_ (fun c' => ?_) c
    · rw [xData_east_last]
      simp [hf.right]
    · rw [xData_east_castSucc]
      simpa using hf.vertical 0 0 i c' (by norm_num)
  rw [h1, Fin.sum_univ_four, hW, hE, xData_north, xData_south]
  rw [Option.elim_some, Option.elim_some, hN, hS]
  grind

/-- The stabilizers of the logical state `|0⟩` have no effect at the start of the circuit. -/
theorem IsEndSum.dotProduct_eq_zero {δ : ℕ → ℕ → ℕ → F2} {f : ℕ → Data m C → F2}
    (hf : IsEndSum C δ f) {x : Data m C → F2} (hx : x ∈ stabX m C) : x ⬝ᵥ f 0 = 0 := by
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨a, rfl⟩ := h
    exact hf.xCheck_dotProduct a
  | zero => exact zero_dotProduct _
  | add x y _ _ hx hy => rw [add_dotProduct, hx, hy, add_zero]
  | smul c x _ hx => rw [smul_dotProduct, hx, smul_zero]

variable (O : Serialization (Data m C) (XCheck m C) (ZCheck m C) T) (cyc : Cycle)

variable (m C T) in
/-- **The input state**: the data qubits in the logical state `|0⟩` of the code, whose `X`-type
stabilizers are the `X`-checks and whose `Z`-type stabilizers are all `Z`-type operators that
commute with them, the ancillas of the `X`-checks in `|+⟩` and the ancillas of the `Z`-checks in
`|0⟩`. -/
def inputState : StabCode (Qubit m C T) :=
  xStateCode (inputX (A := XCheck m C) (B := ZCheck m C) (T := T) (stabX m C))

/-- The stabilizers `inputState` define a single state. -/
theorem finrank_codeSpace_inputState :
    Module.finrank ℂ (inputState m C T).codeSpace = 1 :=
  finrank_codeSpace_xStateCode _

/-- The input state exists. -/
theorem exists_mem_codeSpace_inputState :
    ∃ ψ ∈ (inputState m C T).codeSpace, star ψ ⬝ᵥ ψ = 1 :=
  exists_mem_codeSpace_xStateCode _

/-- **Without errors the detection events and the logical readout are deterministic.** -/
theorem isStateDeterministic_detectors :
    (detectors O).IsStateDeterministic (inputState m C T) := by
  have hspread : ∀ {δ : ℕ → ℕ → ℕ → F2} {f : ℕ → Data m C → F2}, IsEndSum C δ f →
      ∀ (r : Fin T) (a : XCheck m C), (sched m C).spread f 0 r.val a = 0 := by
    intro δ f hf r a
    rw [spread_start]
    exact hf.spread_zero r.val a.1 a.2
  constructor
  · intro d
    refine deterministicCheck_xStateCode _ _ _ fun E hE => ?_
    change (sched m C).eventRow O d.1 d.2 ⬝ᵥ _ = 0
    rw [← (sched m C).layerFin_zero O, eventRow_dotProduct _ O _ _ (Nat.zero_le _)]
    have h1 := (isEndSum_event d).dotProduct_eq_zero hE.1
    rw [dotProduct] at h1
    rw [h1]
    simp [hspread (isEndSum_event d), hE.2]
  · intro u
    refine deterministicCheck_xStateCode _ _ _ fun E hE => ?_
    change (sched m C).readoutRow O leftColumn ⬝ᵥ _ = 0
    rw [← (sched m C).layerFin_zero O, readoutRow_dotProduct _ O _ (Nat.zero_le _)]
    have h1 := (isEndSum_leftColumn (m := m) (C := C)).dotProduct_eq_zero hE.1
    rw [dotProduct] at h1
    rw [h1]
    simp [hspread isEndSum_leftColumn]

/-! ### The distribution of the outcomes -/

/-- The set of errors with a given indicator vector. -/
noncomputable def errorSet (f : Fault cyc m C T → F2) : Finset (Fault cyc m C T) :=
  univ.filter fun μ => f μ = 1

theorem indicator_errorSet (f : Fault cyc m C T → F2) : F2.indicator (errorSet cyc f) = f := by
  funext μ
  have h : ∀ x : F2, (if x = 1 then (1 : F2) else 0) = x := by decide
  simpa [F2.indicator_apply, errorSet] using h (f μ)

theorem errorSet_indicator (Φ : Finset (Fault cyc m C T)) : errorSet cyc (F2.indicator Φ) = Φ := by
  ext μ
  simp [F2.indicator_apply, errorSet]

/-- The joint distribution of the detection events and of the logical readout of the noisy circuit
on the input state `ψ`: the errors are drawn from the circuit noise and act as Pauli operators in
the circuit, and the measurement outcomes follow the Born rule. -/
noncomputable def outcomeLaw (p : ℝ) (ψ : (Qubit m C T → F2) → ℂ)
    (x : (Fin (T + 1) × ZCheck m C → F2) × (Unit → F2)) : ℝ :=
  noisyDetObsProb (circuit O) (detectors O) (faultModel O cyc)
    (fun f => noise cyc p (errorSet cyc f)) (Matrix.vecMulVec ψ (star ψ)) x

open Classical in
/-- **The threshold theorem for the measured outcomes** (Fowler `1206.0800`, p. 4). There are values
`d₀` of the detection events and `o₀` of the logical readout, those of the circuit without errors,
with the following property. The circuit without errors gives these values with probability one.
Prepare the data qubits in the logical state `|0⟩`, run the circuit with failure probability
`p < 1 / (484 c)` of every operation, where `c` is the constant `Cycle.lineRate`, and correct the
logical readout by the parity of a minimum-weight matching of the detection events that differ from
`d₀`. Then the corrected readout differs from `o₀` with probability at most
`(3 (m + 1) (T + 1) / 11) (22 √(c p)) ^ (C + 1) / (1 - 22 √(c p))`. Both values are zero
(`PlanarCode.cleanDetObsProb_circuit`); `PlanarCode.prob_wrong_readoutZ_eq` gives the probability
without them. -/
theorem prob_wrong_readout_le (hm : 1 ≤ m) :
    ∃ (d₀ : Fin (T + 1) × ZCheck m C → F2) (o₀ : F2),
      (∀ {ψ : (Qubit m C T → F2) → ℂ}, ψ ∈ (inputState m C T).codeSpace → star ψ ⬝ᵥ ψ = 1 →
        cleanDetObsProb (circuit O) (detectors O) (Matrix.vecMulVec ψ (star ψ))
          (d₀, fun _ => o₀) = 1) ∧
      ∀ {p : ℝ}, 0 ≤ p → p < 1 / (484 * cyc.lineRate) →
      ∀ {dec : (Fin (T + 1) × ZCheck m C → F2) → Finset (Line m C T)},
        Fowler.IsMinWeightMatching ends vtx dec →
      ∀ {ψ : (Qubit m C T → F2) → ℂ}, ψ ∈ (inputState m C T).codeSpace → star ψ ⬝ᵥ ψ = 1 →
        ∑ x with x.2 () + Fowler.leftParity ends IsLeft (dec (x.1 + d₀)) ≠ o₀,
            outcomeLaw O cyc p ψ x ≤
          3 * ((m + 1) * (T + 1)) / 11 * (22 * √(cyc.lineRate * p)) ^ (C + 1) /
            (1 - 22 * √(cyc.lineRate * p)) := by
  obtain ⟨d₀, o₀, hclean⟩ := cleanDetObsProb_deterministic_of_isStateDeterministic (circuit O)
    ((sched m C).measHermitian_circ O) (detectors O) (inputState m C T)
    (isStateDeterministic_detectors O)
    (fun d => (sched m C).isCommutingCheck_of_zSupp O ((sched m C).zSupp_eventRow O d.1 d.2))
    (fun _ => (sched m C).isCommutingCheck_of_zSupp O ((sched m C).zSupp_readoutRow O leftColumn))
  refine ⟨d₀, o₀ (), fun {ψ} hψ hnorm => (hclean hψ hnorm _).trans (ite_eq_left rfl),
    fun {p} hp0 hp {dec} hdec {ψ} hψ hnorm => ?_⟩
  refine le_trans (le_of_eq ?_) (prob_fails_le O cyc hm hp0 hp hdec)
  have h1 : ∀ x : (Fin (T + 1) × ZCheck m C → F2) × (Unit → F2), outcomeLaw O cyc p ψ x =
      ∑ f : Fault cyc m C T → F2 with
        (d₀ + (detectors O).det *ᵥ recordFlips O cyc (errorSet cyc f),
          o₀ + (detectors O).obs *ᵥ recordFlips O cyc (errorSet cyc f)) = x,
        noise cyc p (errorSet cyc f) := by
    intro x
    refine (dem_sound_law (circuit O) (detectors O) (faultModel O cyc) _ _ d₀ o₀
      (hclean hψ hnorm) x.1 x.2).trans (sum_congr (filter_congr fun f _ => ?_) fun _ _ => rfl)
    obtain ⟨h2, h3⟩ :=
      dem_sound_recordShift (circuit O) (detectors O) (faultModel O cyc) (errorSet cyc f)
    have h4 : F2.indicator (errorSet cyc f) = f := indicator_errorSet cyc f
    have h5 : (detectors O).det *ᵥ recordFlips O cyc (errorSet cyc f) =
        (dem (circuit O) (detectors O) (faultModel O cyc)).H *ᵥ f :=
      h2.trans (congrArg _ h4)
    have h6 : (detectors O).obs *ᵥ recordFlips O cyc (errorSet cyc f) =
        (dem (circuit O) (detectors O) (faultModel O cyc)).L *ᵥ f :=
      h3.trans (congrArg _ h4)
    rw [h5, h6]
  simp only [h1]
  rw [sum_comm' (t' := univ.filter fun f => Fails O cyc dec (errorSet cyc f))
    (s' := fun f => {(d₀ + (detectors O).det *ᵥ recordFlips O cyc (errorSet cyc f),
      o₀ + (detectors O).obs *ᵥ recordFlips O cyc (errorSet cyc f))})]
  · simp only [sum_singleton]
    exact sum_nbij' (errorSet cyc) F2.indicator (by simp) (by simp [errorSet_indicator])
      (by simp [indicator_errorSet]) (by simp [errorSet_indicator]) (by simp)
  · intro x f
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    unfold Fails
    have h2 : ∀ a b c : F2, c + a + b ≠ c ↔ b ≠ a := by decide
    have h3 : ∀ u v : Fin (T + 1) × ZCheck m C → F2, u + v + u = v := fun u v => by
      rw [add_right_comm, F2.vec_add_self, zero_add]
    constructor
    · rintro ⟨hx, rfl⟩
      rw [h3] at hx
      exact ⟨rfl, (h2 _ _ _).1 hx⟩
    · rintro ⟨rfl, hx⟩
      rw [h3]
      exact ⟨(h2 _ _ _).2 hx, rfl⟩

end PlanarCode
