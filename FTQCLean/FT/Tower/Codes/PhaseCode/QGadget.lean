/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Codes.PhaseCode.Adaptive

/-!
# The logical Hadamard gate by `Q` (Figure 15.10) on the phase-code tower with feed-forward

Gottesman's Section 15.7.2 completes the Clifford group of the phase-code protocol with `Q`
(`Y ↔ Z`): "`Q` can be performed using `|0⟩ + i|1⟩` preparation, `CNOT`, `Y` (which can be
absorbed into the Pauli frame), and `X` measurement using the circuit in Figure 15.10". The
threshold theorem of `FTQCLean.FT.Tower.Codes.PhaseCode.Adaptive` covers circuits with feed-forward
and no Hadamard gate. This file shows on an instance that the Hadamard gate is run by them, as the
book does it: `H = Z S Q S` (`PhaseCodeGates.hU_eq`), `|Y⟩ = S |+⟩`, `Q` by Figure 15.10 (the data
moves into the `|Y⟩` qubit, the `Y` correction goes into the readout), together with `T` by
injection of `|A⟩` and its feed-forward `S` correction.

## Main statements

* `PhaseQ.hT`: `H T |+⟩` measured in the `Z` basis, as a circuit with feed-forward without
  Hadamard gate (11 locations, two qubits: the data, and the magic qubit reused as the `|Y⟩`
  ancilla of `Q`).
* `PhaseQ.hT_adaptLaw`: its ideal outcome distribution is `((2 + √2) / 4, (2 - √2) / 4)`
  (`cos² (π / 8)`, which no Clifford circuit on stabilizer inputs produces);
  `PhaseQ.hT_noCorrection`: without the `Y` correction of Figure 15.10 the outcome is uniform.
* `PhaseQ.hT_phase_statDist_le`: on the phase code under the Steane tower, with phase rate
  `10⁻⁵` above the Steane threshold and no other fault, every level `l` reproduces it within
  `11 p_th (3 p_b / p_th) ^ (2 ^ l)` (adversarial form, `PhaseAdaptive.adaptive_statDist_le`).

## Restrictions

`Q̄` is a logical gadget of the circuit run by the tower, not a compiled location of the phase
code; the general compilation of Hadamard gates into Hadamard-free circuits with feed-forward
(tracking the `Y` corrections through later gates) is not formalized. The restrictions of
`FTQCLean.FT.Tower.Codes.PhaseCode.Adaptive` apply (noiseless encoded `|A⟩`, `|Y⟩`, adversarial
form).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.7.2 (Figure 15.10, p. 304), Section 13.2 (`T` by injection).
-/

open Matrix Finset

namespace PhaseQ

open CSSTower HTower STower ATower MTower PhaseAdaptive PhaseCodeThreshold

/-! ### The circuit -/

/-- **`H T |+⟩` measured in the `Z` basis, without Hadamard gate**, with the correction `S`
applied at the location `3` when `b`. Qubit `0` is the data, qubit `1` the magic qubit and then
the `|Y⟩` ancilla of `Q`.
* `T` by injection: prepare `|+⟩` on `0` (location `0`), `CNOT` from `0` to the magic qubit `1`
  (`1`), measure `1` in the `Z` basis (`2`), the correction `S` on `0` (`3`, when `b`).
* `H = Z S Q S`: `S` on `0` (`4`); `Q` by Figure 15.10: prepare `|+⟩` on `1` (`5`) and apply `S`
  (`6`, so that `1` holds `|Y⟩ = |0⟩ + i|1⟩`), `CNOT` from `0` into `1` (`7`), measure `0` in the
  `X` basis (`8`): the qubit `1` holds `Y^{1-m} Q` of the data; `S` on `1` (`9`); the `Z` of `H`
  commutes with the final measurement.
* Measure `1` in the `Z` basis (`10`). The `Y^{1-m}` of `Q`, pushed through `S`, is `X^{1-m}`:
  the readout is the outcome of `10` corrected by `1 - m`, `r 10 + !r 8`. -/
abbrev qC (b : Bool) : STower.Circuit Bool where
  Q := Fin 2
  L := Fin 11
  prog := [(0, .prep 0), (1, .cnot 0 1 (by decide)), (2, .meas 1), (3, .wait 0), (4, .wait 0),
    (5, .prep 1), (6, .wait 1), (7, .cnot 0 1 (by decide)), (8, .meas 0), (9, .wait 1),
    (10, .meas 1)]
  nodup := by decide
  complete := by decide
  basis l := l == 0 || l == 5 || l == 8
  readout r := r 10 + !r 8
  had _ := false
  ph l := (l == 3 && b) || l == 4 || l == 6 || l == 9
  dg _ := false

/-- **`H T |+⟩` with feed-forward and no Hadamard gate**: the `T` gate by injection of `|A⟩`
(the correction `S` chosen on the outcome of the magic qubit), the Hadamard gate as `Z S Q S`
with `Q` by Figure 15.10 (its `Y` correction in the readout). -/
abbrev hT : FCircuit Bool where
  C := qC false
  had _ _ := false
  ph ρ l := (l == 3 && ρ 2) || l == 4 || l == 6 || l == 9
  rk l := l.val
  causal :=
    { sorted := by decide
      flags := fun ρ ρ' s h => by
        refine ⟨rfl, ?_⟩
        by_cases hs : 2 < s.val
        · simp only [h 2 hs]
        · have key : ∀ s : Fin 11, ¬ 2 < s.val → (s == 3) = false := by decide
          simp only [key s hs, Bool.false_and, Bool.false_or] }

/-- The character on the three measurements `2`, `8`, `10`. -/
def chq (a2 a8 a10 : Bool) : Fin 11 → Bool :=
  fun l => (l == 2 && a2) || (l == 8 && a8) || (l == 10 && a10)

/-- The Heisenberg evolution of the identity through `qC b` with the character `chq`. -/
def qHeis (b a2 a8 a10 : Bool) : PW (Fin 2) :=
  if b then (if a2 && a8 && a10 then some (1, e1, e1)
    else if !a2 && !a8 && !a10 then some (0, 0, 0) else none)
  else (if !a2 && a8 && a10 then some (2, e1, 0)
    else if !a2 && !a8 && !a10 then some (0, 0, 0) else none)

theorem qC_heis (b a2 a8 a10 : Bool) : (qC b).heis 0 (chq a2 a8 a10) = qHeis b a2 a8 a10 := by
  simp only [STower.Circuit.heis, sback, List.foldr, Pi.zero_apply]
  revert b a2 a8 a10
  decide +kernel

theorem re_trace_qHeis (b a2 a8 a10 : Bool) :
    (trace (rhoA * pmatO (qHeis b a2 a8 a10))).re =
      if b then (if a2 && a8 && a10 then (Real.sqrt 2)⁻¹
        else if !a2 && !a8 && !a10 then 1 else 0)
      else (if !a2 && a8 && a10 then -(Real.sqrt 2)⁻¹
        else if !a2 && !a8 && !a10 then 1 else 0) := by
  have h1 := re_trace_rhoA false true true
  have h0 := re_trace_rhoA true false false
  have hx := re_trace_rhoA true false true
  simp only [tHeis, ↓reduceIte, Bool.false_eq_true] at h1 h0 hx
  have h2 : (trace (rhoA * pmatO (some ((2 : ZMod 4), e1, 0)))).re = -(Real.sqrt 2)⁻¹ := by
    have e : (some ((2 : ZMod 4), e1, 0) : PW (Fin 2)) = addPh 2 (some (0, e1, 0)) := by
      simp [addPh]
    rw [e, pmatO_addPh, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
      show Pauli.phaseChar (2 : ZMod 4) = -1 by
        rw [Pauli.phaseChar_apply, show (2 : ZMod 4).val = 2 from rfl, Complex.I_sq]]
    simp [hx]
  have hn : (trace (rhoA * pmatO (none : PW (Fin 2)))).re = 0 := by simp [pmatO]
  cases b <;> cases a2 <;> cases a8 <;> cases a10 <;>
    simp only [qHeis, Bool.and_false, Bool.and_true,
      Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, h1, h0, h2, hn]

theorem fhat_qC (b a2 a8 a10 : Bool) :
    fhat (recDistI (qC b) rhoA 0) (chq a2 a8 a10) =
      if b then (if a2 && a8 && a10 then (Real.sqrt 2)⁻¹
        else if !a2 && !a8 && !a10 then 1 else 0)
      else (if !a2 && a8 && a10 then -(Real.sqrt 2)⁻¹
        else if !a2 && !a8 && !a10 then 1 else 0) := by
  rw [fourier_recDistI, qC_heis, re_trace_qHeis]

theorem chiR_chq (a2 a8 a10 : Bool) (r : Fin 11 → Bool) :
    chiR (chq a2 a8 a10) r = (if (a2 && r 2) = true then -1 else 1) *
      (if (a8 && r 8) = true then -1 else 1) * (if (a10 && r 10) = true then -1 else 1) := by
  simp [chiR, Fin.prod_univ_succ, chq]

/-- The probability of the outcome `b` at `2` and of the parity `(r 10 + !r 8) = x`, in the Fourier
transform. -/
theorem sum_indQ (μ : (Fin 11 → Bool) → ℝ) (b x : Bool) :
    ∑ r, (if r 2 = b ∧ (r 10 + !r 8) = x then μ r else 0) =
      (fhat μ (chq false false false) + F2.boolSign ℝ b * fhat μ (chq true false false) +
        F2.boolSign ℝ (!x) * fhat μ (chq false true true) +
          F2.boolSign ℝ b * F2.boolSign ℝ (!x) * fhat μ (chq true true true)) / 4 := by
  have e : ∀ r, (if r 2 = b ∧ (r 10 + !r 8) = x then μ r else 0) =
      (μ r * chiR (chq false false false) r + F2.boolSign ℝ b * (μ r * chiR (chq true false false)
        r) +
        F2.boolSign ℝ (!x) * (μ r * chiR (chq false true true) r) +
          F2.boolSign ℝ b * F2.boolSign ℝ (!x) * (μ r * chiR (chq true true true) r)) / 4 := by
    intro r
    rw [chiR_chq, chiR_chq, chiR_chq, chiR_chq]
    have hadd : ∀ a c : Bool, a + c = (a ^^ c) := fun a c => by cases a <;> cases c <;> rfl
    simp only [hadd]
    generalize r 2 = u
    generalize r 8 = v
    generalize r 10 = w
    cases u <;> cases v <;> cases w <;> cases b <;> cases x <;> norm_num [F2.boolSign] <;> ring
  rw [Finset.sum_congr rfl fun r _ => e r]
  simp only [fhat, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- **The ideal outcome distribution of `H T |+⟩` measured in the `Z` basis**: the outcome is `0`
with probability `(2 + √2) / 4 = cos² (π / 8)`. -/
theorem hT_adaptLaw : hT.adaptLaw rhoA = fun x =>
    if x then (2 - Real.sqrt 2) / 4 else (2 + Real.sqrt 2) / 4 := by
  funext x
  unfold FCircuit.adaptLaw
  have e : ∀ r : Fin 11 → Bool, (if (qC false).readout r = x then
      recDistI (reflag (qC false) (hT.had r) (hT.ph r) (qC false).readout) rhoA 0 r else 0) =
      ∑ b, if r 2 = b ∧ (r 10 + !r 8) = x then recDistI (qC b) rhoA 0 r else 0 := by
    intro r
    change (if (r 10 + !r 8) = x then recDistI (qC (r 2)) rhoA 0 r else 0) = _
    rw [Fintype.sum_bool]
    generalize r 2 = u
    cases u <;> simp
  rw [Finset.sum_congr rfl fun r _ => e r, Finset.sum_comm, Fintype.sum_bool, sum_indQ, sum_indQ]
  repeat rw [fhat_qC]
  have hs : (Real.sqrt 2)⁻¹ = Real.sqrt 2 / 2 := by
    field_simp
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  cases x <;> norm_num [F2.boolSign, hs] <;> ring

/-- The probability of the outcome `b` at `2` and `0` at `10`, in the Fourier transform. -/
theorem sum_indR (μ : (Fin 11 → Bool) → ℝ) (b : Bool) :
    ∑ r, (if r 2 = b ∧ r 10 = false then μ r else 0) =
      (fhat μ (chq false false false) + F2.boolSign ℝ b * fhat μ (chq true false false) +
        fhat μ (chq false false true) + F2.boolSign ℝ b * fhat μ (chq true false true)) / 4 := by
  have e : ∀ r, (if r 2 = b ∧ r 10 = false then μ r else 0) =
      (μ r * chiR (chq false false false) r + F2.boolSign ℝ b * (μ r * chiR (chq true false false)
        r) +
        μ r * chiR (chq false false true) r +
          F2.boolSign ℝ b * (μ r * chiR (chq true false true) r)) / 4 := by
    intro r
    rw [chiR_chq, chiR_chq, chiR_chq, chiR_chq]
    generalize r 2 = u
    generalize r 10 = w
    cases u <;> cases w <;> cases b <;> norm_num [F2.boolSign] <;> ring
  rw [Finset.sum_congr rfl fun r _ => e r]
  simp only [fhat, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- **The `Y` correction of Figure 15.10 is needed**: with the raw outcome of the last
measurement as readout, the outcome `0` has probability `1 / 2`. -/
theorem hT_noCorrection : ∑ r : Fin 11 → Bool, (if r 10 = false then
    recDistI (reflag (qC false) (hT.had r) (hT.ph r) (qC false).readout) rhoA 0 r else 0) =
      1 / 2 := by
  have e : ∀ r : Fin 11 → Bool, (if r 10 = false then
      recDistI (reflag (qC false) (hT.had r) (hT.ph r) (qC false).readout) rhoA 0 r else 0) =
      ∑ b, if r 2 = b ∧ r 10 = false then recDistI (qC b) rhoA 0 r else 0 := by
    intro r
    change (if r 10 = false then recDistI (qC (r 2)) rhoA 0 r else 0) = _
    rw [Fintype.sum_bool]
    generalize r 2 = u
    cases u <;> simp
  rw [Finset.sum_congr rfl fun r _ => e r, Finset.sum_comm, Fintype.sum_bool, sum_indR, sum_indR]
  repeat rw [fhat_qC]
  norm_num [F2.boolSign]

/-! ### On the phase code under biased noise -/

/-- `H T |+⟩` without Hadamard gate has no Hadamard gate. -/
theorem hFree_hT : HFree hT := fun _ _ => rfl

/-- **`H̄` by `Q` (Figure 15.10) and `T̄` by `|A⟩` with feed-forward, on the phase code under
biased noise above the Steane threshold.** The circuit `hT` (`T` by injection with its `S`
correction chosen on the outcome, then `H = Z S Q S` with `Q` by Figure 15.10 and its `Y`
correction in the readout) on `|0⟩ ⊗ |A⟩`, with phase rate `p_Z = 10⁻⁵ > p_th` and no other
fault: every level `l` of the bottom of the tower (the phase-code simulation of the level `l` of
the Steane tower with its phase gates, chosen on the logical record, compiled into `|Y⟩` gadgets)
is within `11 p_th (3 p_b / p_th) ^ (2 ^ l)` of `((2 + √2) / 4, (2 - √2) / 4)`, the statistics of
`H T |+⟩` in the `Z` basis. -/
theorem hT_phase_statDist_le {I : Type} [Fintype I] (l : ℕ)
    (ν : AdvNoise (pnoisy (ilevel hT rhoA l) (igood_level isDensity_rhoA l)
      (hadK_ilevel hFree_hT rhoA l)) I)
    (hν : ∀ x, ν.rate x ≤ biasedRate (1 / 100000) 0 x) :
    statDist ν.out (fun x => if x then (2 - Real.sqrt 2) / 4 else (2 + Real.sqrt 2) / 4) ≤
      11 * (towerThreshold * (3 * failBound 51 1 (1 / 100000) 0 / towerThreshold) ^ (2 ^ l)) := by
  have h := adaptive_statDist_le hFree_hT isDensity_rhoA (by norm_num) le_rfl
    three_failBound_lt.le l ν hν
  rwa [hT_adaptLaw, show Fintype.card hT.C.L = 11 from rfl, Nat.cast_ofNat] at h

end PhaseQ
