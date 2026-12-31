/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.FT.Reliability.Entropy.BellBudget
import FTQCLean.FT.Reliability.Entropy.PauliMixing

/-!
# Entropy accounting for a schedule of different noise mechanisms

If a fraction w of the conditional entropy deficit survives a step which
also costs x per nat of surviving coherent information and y in absolute
entropy, the recurrence below gives a bound for arbitrary controls. An
export of r nats can remove no more than the joint entropy entering that
control. Thus excess cooling at one date cannot be credited to a later date.
-/

open Matrix EntropyFresh DephasingStorage
open scoped ComplexOrder

namespace Reliability.Budget

noncomputable section

variable {d n r e : ℕ}

/-- An affine inequality on one use of a channel, at all reference dimensions. -/
def Step (N : Map d d) (w x y : ℝ) : Prop :=
  ∀ (r : ℕ) (A : State r d), A.PosSemidef → A.trace = 1 →
    (1 - w) * (Real.log d + stateEntropy (partialTraceRight A)) + w * stateEntropy A +
      x * coherentInfo (idTensorMap N A) + y ≤ stateEntropy (idTensorMap N A)

/-- Minimal accumulated joint entropy according to the given one-step bounds. -/
def floorEntropy (M H I : ℝ) (w x y c : ℕ → ℝ) : ℕ → ℝ
  | 0 => H
  | j + 1 => (1 - w j) * M + w j * max 0 (floorEntropy M H I w x y c j - c j) + x j * I + y j

variable {N : ℕ → Map d d} {C : ℕ → KrausFamily (Fin d) (Fin d)} {ρ : State r d}
  {D : Map d e} {w x y : ℕ → ℝ} {I : ℝ}

/-- Converse for a mixture of tracial and partially dephasing noise steps.
I can be any certified lower bound on the final coherent information. -/
theorem ledger (hn : ∀ t, IsKrausCPTP (N t)) (hc : ∀ t, (C t).IsTP)
    (hp : ρ.PosSemidef) (ht : ρ.trace = 1) (hw : ∀ t, 0 ≤ w t) (hx : ∀ t, 0 ≤ x t)
    (hl : ∀ t, Step (N t) (w t) (x t) (y t)) (T : ℕ)
    (hi : I ≤ coherentInfo (run N C ρ T)) :
    floorEntropy (Real.log d + stateEntropy (partialTraceRight ρ)) (stateEntropy ρ) I
      w x y (cost C) T + I ≤ Real.log d := by
  let M := Real.log d + stateEntropy (partialTraceRight ρ)
  have he (j : ℕ) (hj : j ≤ T) :
      floorEntropy M (stateEntropy ρ) I w x y (cost C) j ≤ stateEntropy (run N C ρ j) := by
    induction j with
    | zero => exact le_rfl
    | succ j ih =>
      have hI := hi.trans (decreasing hn hc hp ht hj)
      obtain ⟨ha, ta⟩ := exposed_states hn hc hp ht j
      obtain ⟨hs, ts⟩ := states hn hc hp ht j
      have h0 := stateEntropy_nonneg ha ta
      have hu := Entropy.export_le (hc j) hs ts
      have hfloor :
          max 0 (floorEntropy M (stateEntropy ρ) I w x y (cost C) j - cost C j) ≤
            stateEntropy (exposed N C ρ j) := by
        apply max_le h0
        rw [sub_le_iff_le_add]
        exact (ih (Nat.le_of_succ_le hj)).trans hu
      have hm : partialTraceRight (exposed N C ρ j) = partialTraceRight ρ := by
        rw [exposed, EntropyFresh.partialTraceRight_idTensorMap
          (KrausFamily.isKrausCPTP_map (hc j)).trace_map, marginal hn hc]
      have h := hl j r _ ha ta
      rw [hm] at h
      rw [floorEntropy]
      exact le_trans (add_le_add_left
        (add_le_add (add_le_add_right (mul_le_mul_of_nonneg_left hfloor (hw j)) _)
          (mul_le_mul_of_nonneg_left hI (hx j))) _) h
  obtain ⟨hs, ts⟩ := states hn hc hp ht T
  have hlog := _root_.Entropy.vonNeumannEntropy_le_log_card hs.partialTraceLeft
    (by rw [trace_partialTraceLeft, ts])
  rw [← stateEntropy_eq, Fintype.card_fin] at hlog
  change floorEntropy M (stateEntropy ρ) I w x y (cost C) T + I ≤ _
  rw [coherentInfo] at hi
  linarith only [hi, he T le_rfl, hlog]

/-- Bell readout after a schedule of supplies of zero qubits. -/
theorem bell_ledger [NeZero r] (hn : ∀ t, IsKrausCPTP (N t))
    {u : ℕ → ℕ} {U : ∀ t, Gate d (u t)} (hu : ∀ t, (U t)ᴴ * U t = 1)
    (hp : ρ.PosSemidef) (ht : ρ.trace = 1) (hm : partialTraceRight ρ
      = Matrix.maximallyMixedOn (dA := r))
    (hw : ∀ t, 0 ≤ w t) (hx : ∀ t, 0 ≤ x t) (hl : ∀ t, Step (N t) (w t) (x t) (y t))
    (T : ℕ) {D : Map d r} (hd : IsKrausCPTP D) :
    let A := idTensorMap D (run N (fun t ↦ fresh (U t)) ρ T)
    let L := certified r (maxEntangledOverlap r A)
    floorEntropy (Real.log d + Real.log r) (stateEntropy ρ) L w x y
      (fun t ↦ u t * Real.log 2) T + L ≤ Real.log d := by
  intro A L
  have hc := fun t ↦ fresh_tp (hu t)
  obtain ⟨hs, ts⟩ := states hn hc hp ht T
  have hD := idTensorMapLM_isKrausCPTP (δ := Fin r) hd
  have ha : A.PosSemidef := hD.map_posSemidef hs
  have ta : A.trace = 1 := (hD.trace_map _).trans ts
  have hh : partialTraceRight A = Matrix.maximallyMixedOn (dA := r) := by
    unfold A
    rw [_root_.partialTraceRight_idTensorMap hd.trace_map, marginal hn hc, hm]
  have h := ledger hn hc hp ht hw hx hl T
    ((bell ha ta hh).trans (coherentInfo_idTensorMap_le hd hs ts))
  rw [hm, Matrix.maximallyMixedOn, stateEntropy_maximallyMixed, funext (fresh_cost U)] at h
  exact h

theorem phase_step {v : ℝ} (hv : 0 < v) (hw : v ≤ 1) :
    Step (dephN v n) 1 (price v) 0 := by
  intro r A ha ta
  simp only [sub_self, zero_mul, zero_add, one_mul, add_zero]
  unfold price
  linarith only [Entropy.charge hv hw ha ta]

theorem tracial_step {T : Tracial.Channel d} (ht : IsKrausCPTP T) {w b : ℝ}
    (hl : Tracial.Line T (1 - w) b) :
    Step (Tracial.power T n) w 0 (n * b) := by
  intro r A ha ta
  rw [Nat.cast_pow, Real.log_pow, zero_mul]
  linarith only [Tracial.tensorize ht hl ha ta]

theorem pauli_step {a b : Fin 3} (hab : a ≠ b) {g h t : ℝ} (hg : 0 ≤ g)
    (hh : 0 ≤ h) (ht : 0 ≤ t) :
    Step (Pauli.noise a b g h n t) (Real.exp (-4 * min g h * t)) 0 0 := by
  obtain ⟨hc, hl⟩ := Pauli.one_time hab hg hh ht
  simpa only [Pauli.noise, mul_zero] using tracial_step (n := n) hc hl

end

end Reliability.Budget
