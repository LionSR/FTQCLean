/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Universal.Schedule.ParMeasure
import FTQCLean.FT.Universal.Schedule.LinWord

/-!
# Ideal circuits in time steps with measurements and controlled gates

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Theorem 10.4 (threshold
theorem for the basic model of fault tolerance: an ideal circuit `C` of `T` locations, wait
locations included, is simulated to accuracy `ε` by `F^T_l(C)` with `O(T polylog (T / ε))`
locations), in the circuit model of Definition 10.1 (time steps, a wait location on every idle
qubit, measurements at any time, free and flawless classical computation controlling later
gates) with the noise of Definition 10.3; the proof of Section 14.7.2 with Section 15.5.1 for
the wait locations and Section 15.1.1 for other gates.

An ideal circuit in time steps over a finite family of classically controlled gates
(`LCircuit`) is deferred instruction by instruction (`ParMeasure`): every record slot becomes a
qubit, a measurement a `CNOT` into it, a controlled gate a gate controlled by those qubits. The
deferred circuit is a circuit in time steps over a finite gate set with the same steps and the
same footprints, so with the same number of locations; it is compiled into a Clifford + `T` word
in time steps (`LinWord`), whose fault-tolerant circuit (`LinBook`) has the size of the book.
Theorem 10.4 itself, for every finite family of instruments chosen by the records, is
`CRec.threshold_instrument` (`FTQCLean.FT.Universal.Adaptive.InstrumentFinal`).

## Main definitions

* `FProg.MInstr.foot`: the qubits and record slots of an instruction.
* `FProg.LCircuit`: an ideal circuit in time steps with measurements and controlled gates.
* `FProg.LCircuit.size`: its number of locations.

## Main statements

* `FProg.polyBound_comp_exp`, `FProg.polyBound_comp_lin`: composition of the size bounds.
-/

open Finset

namespace HilbertMB

namespace MemTower

namespace FProg

open MagicRealize

/-! ### Composition of the size bounds -/

/-- **Polylogarithmic size bounds compose**: if a circuit of `T` locations is replaced by one of
`T' ≤ K₂ T log (2 + T / (ε / 2)) ^ b`, a bound `K₁ T' log (2 + T' / (ε / 2)) ^ a` is a bound
`K T log (2 + T / ε) ^ (a + b)`. -/
theorem polyBound_comp_pow (a b : ℕ) {K₁ K₂ : ℝ} (h₁ : 0 ≤ K₁) (h₂ : 0 ≤ K₂) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (T T' : ℕ) {ε : ℝ}, 0 < ε → (T' : ℝ) ≤ polyBound K₂ b T (ε / 2) →
      polyBound K₁ a T' (ε / 2) ≤ polyBound K (a + b) T ε := by
  set C : ℝ := 2 * (1 + K₂ * 2 ^ b) with hC
  have hC1 : 1 ≤ C := by
    have : 0 ≤ K₂ * 2 ^ b := by positivity
    linarith
  have hlc : 0 ≤ Real.log C := Real.log_nonneg hC1
  set c : ℝ := 2 * Real.log C + (b + 1) with hc
  have hc0 : 0 ≤ c := by positivity
  refine ⟨K₁ * (K₂ * 2 ^ b) * c ^ a, by positivity, fun T T' ε hε hN => ?_⟩
  unfold polyBound at hN ⊢
  have hn : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  have hy : 0 ≤ (T : ℝ) / ε := by positivity
  set X : ℝ := 2 + T / ε with hX
  have hX2 : 2 ≤ X := by linarith
  set Λ := Real.log X with hΛ
  have hΛh : 1 / 2 ≤ Λ := by
    have := Real.log_le_log (by norm_num) hX2
    linarith [Real.log_two_gt_d9]
  have hΛX : Λ ≤ X := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have h1 : Real.log (2 + T / (ε / 2)) ≤ 2 * Λ := by
    have hle : 2 + T / (ε / 2) ≤ X ^ 2 := by
      have : (T : ℝ) / (ε / 2) = 2 * (T / ε) := by field_simp
      nlinarith
    calc _ ≤ Real.log (X ^ 2) := Real.log_le_log (by positivity) hle
      _ = 2 * Λ := by rw [Real.log_pow]; push_cast; ring
  have hN' : (T' : ℝ) ≤ K₂ * 2 ^ b * T * Λ ^ b := by
    refine hN.trans ?_
    have h2 := pow_le_pow_left₀ (Real.log_nonneg (by
      linarith [show 0 ≤ (T : ℝ) / (ε / 2) by positivity])) h1 b
    calc _ ≤ K₂ * T * (2 * Λ) ^ b := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by rw [mul_pow]; ring
  have h2 : 2 + T' / (ε / 2) ≤ C * X ^ (b + 1) := by
    have e1 : (T' : ℝ) / (ε / 2) = 2 * (T' / ε) := by field_simp
    have e2 : (T' : ℝ) / ε ≤ K₂ * 2 ^ b * X ^ (b + 1) := by
      calc (T' : ℝ) / ε ≤ K₂ * 2 ^ b * T * Λ ^ b / ε := div_le_div_of_nonneg_right hN' hε.le
        _ = K₂ * 2 ^ b * (Λ ^ b * (T / ε)) := by ring
        _ ≤ K₂ * 2 ^ b * (X ^ b * X) := by
          gcongr
          linarith
        _ = _ := by rw [pow_succ]
    have e3 : 1 ≤ X ^ (b + 1) := one_le_pow₀ (by linarith)
    rw [e1, hC]
    linarith
  have h3 : Real.log (2 + T' / (ε / 2)) ≤ c * Λ := by
    calc _ ≤ Real.log (C * X ^ (b + 1)) := Real.log_le_log (by positivity) h2
      _ = Real.log C + (b + 1) * Λ := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
        push_cast
        ring
      _ ≤ c * Λ := by nlinarith
  have hL0 : 0 ≤ Real.log (2 + T' / (ε / 2)) :=
    Real.log_nonneg (by linarith [show 0 ≤ (T' : ℝ) / (ε / 2) by positivity])
  calc K₁ * T' * Real.log (2 + T' / (ε / 2)) ^ a
      ≤ K₁ * (K₂ * 2 ^ b * T * Λ ^ b) * (c * Λ) ^ a :=
        mul_le_mul (mul_le_mul_of_nonneg_left hN' h₁) (pow_le_pow_left₀ hL0 h3 a)
          (pow_nonneg hL0 a) (by positivity)
    _ = _ := by rw [mul_pow, pow_add]; ring

/-- **The size bound of a compiled circuit in time steps**: `FProg.polyBound_comp_pow` for a circuit
of `T ≥ 1` locations replaced by a word in time steps of size
`T' ≤ K₂ T log (2 + T / (ε / 2)) ^ 4`. -/
theorem polyBound_comp_exp (a : ℕ) {K₁ K₂ : ℝ} (h₁ : 0 ≤ K₁) (h₂ : 0 ≤ K₂) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (T T' : ℕ) {ε : ℝ}, 0 < T → 0 < ε →
      (T' : ℝ) ≤ polyBound K₂ 4 T (ε / 2) →
      polyBound K₁ a T' (ε / 2) ≤ polyBound K (a + 4) T ε :=
  (polyBound_comp_pow a 4 h₁ h₂).imp fun _ h => ⟨h.1, fun T T' _ _ hε => h.2 T T' hε⟩

/-- `FProg.polyBound_comp_exp` for the exponent `24` of the Steane tower with wait locations. -/
theorem polyBound_comp_lin {K₁ K₂ : ℝ} (h₁ : 0 ≤ K₁) (h₂ : 0 ≤ K₂) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (T T' : ℕ) {ε : ℝ}, 0 < T → 0 < ε →
      (T' : ℝ) ≤ polyBound K₂ 4 T (ε / 2) →
      polyBound K₁ 24 T' (ε / 2) ≤ polyBound K 28 T ε :=
  polyBound_comp_exp 24 h₁ h₂

/-! ### Circuits in time steps with measurements and controlled gates -/

section Meas

variable {G : Type} {κ lam : G → Type} [∀ g, Fintype (κ g)] [∀ g, Fintype (lam g)]
  {ι R : Type} [DecidableEq ι] [DecidableEq R]

/-- **The qubits and record slots of an instruction**: those of a gate and of its controls; the
measured qubit and the written slot. -/
def MInstr.foot : MInstr κ lam ι R → Finset (ι ⊕ R)
  | .gate _ e s => (univ.map e).disjSum (univ.map s)
  | .meas q s => {.inl q, .inr s}

/-- **An ideal circuit in time steps with intermediate measurements and classically controlled
gates** (Definition 10.1, items 1 to 5): the instructions of every step; the instructions of one
step act on disjoint qubits and record slots, and every record slot is written at most once. -/
structure LCircuit (κ lam : G → Type) [∀ g, Fintype (κ g)] [∀ g, Fintype (lam g)] (ι R : Type)
    [DecidableEq ι] [DecidableEq R] where
  /-- The instructions of every step. -/
  layers : List (List (MInstr κ lam ι R))
  /-- Every record slot is written at most once. -/
  nodup : (layers.flatten.filterMap MInstr.slot).Nodup
  /-- The instructions of one step act on disjoint qubits and record slots. -/
  disj : LayersDisj MInstr.foot layers

/-- The instructions of a circuit in time steps, one after the other. -/
def LCircuit.toM (c : LCircuit κ lam ι R) : MCircuit κ lam ι R :=
  ⟨c.layers.flatten, c.nodup⟩

/-- **The number of locations of an ideal circuit in time steps**: its instructions, the
preparation and the final measurement of every qubit and record slot, and the wait locations of
every qubit and record slot between two steps using it. -/
def LCircuit.size [Fintype ι] [Fintype R] (c : LCircuit κ lam ι R) : ℕ :=
  sizeT MInstr.foot c.layers

/-- **The deferred instruction acts on the footprint of the instruction.** -/
theorem gFoot_defer (a : MInstr κ lam ι R) : gFoot (defer a) = a.foot := by
  cases a with
  | gate g e s =>
    change (univ : Finset (κ g ⊕ lam g)).map (e.sumMap s) = _
    ext (i | r) <;> simp [MInstr.foot]
  | meas q s =>
    change (univ : Finset (Unit ⊕ Unit)).map ((Function.Embedding.punit q).sumMap
      (Function.Embedding.punit s)) = _
    ext (i | r) <;> simp [MInstr.foot, Function.Embedding.punit, eq_comm]

/-- **Relabelling the instructions keeps the number of locations.** -/
theorem sizeT_map {α β V : Type} [Fintype V] [DecidableEq V] (f : α → β) (foot : β → Finset V)
    (c : List (List α)) : sizeT foot (c.map (List.map f)) = sizeT (foot ∘ f) c := by
  have hs : ∀ q, stepsOn foot (c.map (List.map f)) q = stepsOn (foot ∘ f) c q := fun q => by
    ext t
    have hg : (c.map (List.map f)).getD t [] = (c.getD t []).map f := by
      rw [← List.getD_map c [] (List.map f), List.map_nil]
    simp only [stepsOn, Finset.mem_filter, Finset.mem_range, List.length_map, hg]
    simp
  simp only [sizeT, waitsOn, hs, List.length_map, ← List.map_flatten]

/-- **Relabelling the instructions keeps the steps disjoint.** -/
theorem layersDisj_map {α β V : Type} (f : α → β) (foot : β → Finset V) (c : List (List α)) :
    LayersDisj foot (c.map (List.map f)) ↔ LayersDisj (foot ∘ f) c := by
  simp [LayersDisj, List.pairwise_map]

end Meas

end FProg

end MemTower

end HilbertMB
