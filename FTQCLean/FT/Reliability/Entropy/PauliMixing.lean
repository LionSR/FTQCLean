/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.FT.Reliability.Entropy.PauliPulse
import FTQCLean.FT.Reliability.Entropy.Tracial

/-!
# Entropy and trace norm for the two-Pauli semigroup

For distinct axes and rates g,h, the conditional entropy deficit after
time t is at most exp(-4 min(g,h) t) times the initial deficit. This
supplies the entropy and trace-distance inputs for QICLean's
PauliDissipation.q3_traceNorm_le_rpow_of_logarithmic_time. The n-qubit
channel here is the tensor power of the exponential of its generator.
-/

open Matrix SpinCover PauliDissipation EntropyFresh Reliability.Entropy
open scoped ComplexOrder Kronecker

namespace Reliability.Pauli

noncomputable section

variable {β : Type} [Fintype β] [DecidableEq β]

private def axis (β : Type) [DecidableEq β] (a : Fin 3) :=
  pauli a ⊗ₖ (1 : Matrix β β ℂ)

private theorem lifted (a : Fin 3) (x : ℝ)
    (A : Matrix (Fin 2 × β) (Fin 2 × β) ℂ) :
    tensorMapId (pulse (pauli a) x) A = pulse (axis β a) x A := by
  ext ⟨i, r⟩ ⟨j, s⟩
  simp only [tensorMapId_apply, pulse_apply, mix, Matrix.add_apply, Matrix.smul_apply, axis,
    Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply, kroneckerMap_apply,
    Matrix.one_apply, star_mul']
  simp [bipartiteSlice]

private theorem pair_lifted (a b : Fin 3) (x y : ℝ)
    (A : Matrix (Fin 2 × β) (Fin 2 × β) ℂ) :
    tensorMapId (pair a b x y) A = pulse (axis β b) y (pulse (axis β a) x A) := by
  have hi {T U : Tracial.Channel 2} :
      tensorMapId (U ∘ₗ T) A = tensorMapId U (tensorMapId T A) := by
    ext ⟨i, r⟩ ⟨j, s⟩
    rw [tensorMapId_apply, LinearMap.comp_apply, tensorMapId_apply]
    have he : bipartiteSlice (tensorMapId T A) r s = T (bipartiteSlice A r s) := by
      ext k l
      rfl
    rw [he]
  rw [pair, hi, lifted, lifted]

omit [Fintype β] [DecidableEq β] in
private theorem erased {a b : Fin 3} (hab : a ≠ b)
    (A : Matrix (Fin 2 × β) (Fin 2 × β) ℂ) :
    tensorMapId (pair a b 0 0) A = Matrix.maximallyMixedOn (dA := 2) ⊗ₖ partialTraceLeft A := by
  ext ⟨i, r⟩ ⟨j, s⟩
  rw [tensorMapId_apply, pair_erase hab]
  simp only [Matrix.maximallyMixedOn, Matrix.smul_apply, kroneckerMap_apply, partialTraceLeft_apply,
    trace, Matrix.diag, bipartiteSlice_apply, smul_eq_mul]
  push_cast
  ring

private theorem axis_self (β : Type) [DecidableEq β] (a : Fin 3) :
    (axis β a).IsHermitian := by
  simp only [axis, IsHermitian, conjTranspose_kronecker, pauli_conjTranspose, conjTranspose_one]

private theorem axis_unit (β : Type) [Fintype β] [DecidableEq β] (a : Fin 3) :
    (axis β a)ᴴ * axis β a = 1 := by
  simp [axis, conjTranspose_kronecker, ← mul_kronecker_mul]

private theorem axis_compatible {a b : Fin 3} (hab : a ≠ b) :
    Compatible (axis β a) (axis β b) := by
  apply compatible_of_sign
  right
  have he := pauli_mul_pauli_mul a b
  rw [ite_eq_right hab] at he
  have hf := congrArg (pauli a * ·) he
  simp only [← Matrix.mul_assoc, pauli_sq, Matrix.one_mul, Matrix.mul_neg] at hf
  rw [axis, axis, ← mul_kronecker_mul, ← mul_kronecker_mul, hf]
  ext i j
  simp

/-- Complete one-qubit contraction for two Pauli averages. -/
theorem one {a b : Fin 3} (hab : a ≠ b) {x y v : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hx' : x ≤ v) (hy' : y ≤ v) (hv : v ≤ 1) :
    Tracial.Line (pair a b x y) (1 - v ^ 2) 0 := by
  intro γ _ _ A ha ta
  let L : Pulses (Fin 2 × γ) := [(axis γ a, x), (axis γ b, y)]
  have hb : Bounded v L := by
    intro p hp
    simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨axis_unit γ a, axis_self γ a, hx, hx'⟩
    · exact ⟨axis_unit γ b, axis_self γ b, hy, hy'⟩
  have hc : L.Pairwise fun p q ↦ Compatible p.1 q.1 := by
    simp [L, axis_compatible hab]
  have h := train_contraction hb hv hc ha ta
  have ht := vonNeumannEntropy_kronecker (Matrix.maximallyMixedOn_posSemidef
      (dA := 2)) ha.partialTraceLeft
    Matrix.maximallyMixedOn_trace (by rw [trace_partialTraceLeft, ta])
  have hm : stateEntropy (Matrix.maximallyMixedOn (dA := 2)) = Real.log (2 : ℕ) :=
    stateEntropy_maximallyMixed (d := 2)
  rw [← stateEntropy_eq, ← stateEntropy_eq, ← stateEntropy_eq, hm] at ht
  change v ^ 2 * stateEntropy A + (1 - v ^ 2) *
    stateEntropy (pulse (axis γ b) 0 (pulse (axis γ a) 0 A)) ≤
      stateEntropy (pulse (axis γ b) y (pulse (axis γ a) x A)) at h
  rw [← pair_lifted, ← pair_lifted, erased hab, ht] at h
  linarith

variable {a b : Fin 3} {g h t : ℝ} {n : ℕ}

/-- The rates may vanish. With distinct axes the smaller rate controls the estimate. -/
theorem one_time (hab : a ≠ b) (hg : 0 ≤ g) (hh : 0 ≤ h) (ht : 0 ≤ t) :
    IsKrausCPTP (expSemigroup (twoPauliGenerator a b g h) t) ∧
    Tracial.Line (expSemigroup (twoPauliGenerator a b g h) t)
      (1 - Real.exp (-4 * min g h * t)) 0 := by
  let v := Real.exp (-2 * min g h * t)
  have he (r : ℝ) (hr : min g h ≤ r) : Real.exp (-2 * r * t) ≤ v :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) ht)
  have hv : v ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (le_min hg hh)) ht)
  have hv' : Real.exp (-4 * min g h * t) = v ^ 2 := by
    unfold v
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  rw [semigroup a b g h ht, hv']
  have hx := he g (min_le_left _ _)
  have hy := he h (min_le_right _ _)
  exact ⟨pair_channel a b (Real.exp_pos _).le (hx.trans hv) (Real.exp_pos _).le (hy.trans hv),
    one hab (Real.exp_pos _).le (Real.exp_pos _).le hx hy hv⟩

/-- The same channel on every qubit of the register. -/
def noise (a b : Fin 3) (g h : ℝ) (n : ℕ) (t : ℝ) : Tracial.Channel (2 ^ n) :=
  Tracial.power (expSemigroup (twoPauliGenerator a b g h) t) n

theorem noise_channel (hab : a ≠ b) (hg : 0 ≤ g) (hh : 0 ≤ h) (ht : 0 ≤ t) :
    IsKrausCPTP (noise a b g h n t) :=
  Tracial.power_channel (one_time hab hg hh ht).1 n

/-- Dimension-independent decay with an arbitrary spectator. -/
theorem complete (hab : a ≠ b) (hg : 0 ≤ g) (hh : 0 ≤ h) (ht : 0 ≤ t)
    {A : Matrix (β × Fin (2 ^ n)) (β × Fin (2 ^ n)) ℂ} (ha : A.PosSemidef) (ta : A.trace = 1) :
    let M := n * Real.log 2 + stateEntropy (partialTraceRight A)
    M - stateEntropy (idTensorMap (noise a b g h n t) A) ≤
      Real.exp (-4 * min g h * t) * (M - stateEntropy A) := by
  obtain ⟨hc, hl⟩ := one_time hab hg hh ht
  dsimp only [noise]
  have h := Tracial.tensorize hc hl ha ta
  rw [Nat.cast_ofNat] at h
  linarith only [h]

/-- The entropy decay input to Q3, with the exponent 4 min(g,h). -/
theorem decay (hab : a ≠ b) (hg : 0 ≤ g) (hh : 0 ≤ h) (ht : 0 ≤ t)
    {A : Tracial.Mat (2 ^ n)} (ha : A.PosSemidef) (ta : A.trace = 1) :
    quantumRelativeEntropy (noise a b g h n t A) (maxMixed _) ≤
      Real.exp (-4 * min g h * t) * quantumRelativeEntropy A (maxMixed _) := by
  have hn := noise_channel (n := n) hab hg hh ht
  rw [relEntropy_maxMixed (hn.map_posSemidef ha).isHermitian ((hn.trace_map A).trans ta),
    relEntropy_maxMixed ha.isHermitian ta, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat,
    Real.log_pow]
  obtain ⟨hc, hl⟩ := one_time hab hg hh ht
  unfold noise
  have h := Tracial.entropy (n := n) hc hl ha ta
  rw [Nat.cast_ofNat] at h
  linarith only [h]

/-- Trace-norm estimate on the actual exponential evolution, including t = 0. -/
theorem trace_decay (hab : a ≠ b) (hg : 0 ≤ g) (hh : 0 ≤ h) (ht : 0 ≤ t)
    {A : Tracial.Mat (2 ^ n)} (ha : A.PosSemidef) (ta : A.trace = 1) :
    traceNorm (noise a b g h n t A - maxMixed _) ^ 2 ≤
      2 * Real.exp (-4 * min g h * t) * (n * Real.log 2 - stateEntropy A) := by
  have hn := noise_channel (n := n) hab hg hh ht
  have hpin := pinsker (hn.map_posSemidef ha) ((hn.trace_map A).trans ta) posSemidef_maxMixed
    trace_maxMixed (Tracial.tracial_support _)
  have h := hpin.trans (mul_le_mul_of_nonneg_left (decay hab hg hh ht ha ta) (by norm_num))
  rw [relEntropy_maxMixed ha.isHermitian ta, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat,
    Real.log_pow, ← mul_assoc] at h
  exact h

/-- QICLean's Q3 conclusion at the improved logarithmic time. In the notation
of its conditional theorem we can take γstar = 8 min(g,h). -/
theorem logarithmic_time (hab : a ≠ b) (hg : 0 < g) (hh : 0 < h) (hn : 0 < n)
    {p : ℝ} (hp : 0 ≤ p) (ht : 0 ≤ t)
    {A : Tracial.Mat (2 ^ n)} (ha : A.PosSemidef) (ta : A.trace = 1)
    (htime : ((2 * p + 1) * Real.log n + Real.log (2 * Real.log 2)) / (4 * min g h) ≤ t) :
    traceNorm (noise a b g h n t A - maxMixed _) ≤ (n : ℝ) ^ (-p) := by
  have hm := noise_channel (n := n) hab hg.le hh.le ht
  have hpos : 0 < min g h := lt_min hg hh
  refine q3_traceNorm_le_rpow_of_logarithmic_time n hn p (8 * min g h) t hp (by positivity)
    (fun s X ↦ noise a b g h n s X) A (maxMixed _) ?_ ?_ ?_ ?_
  · rw [show -(8 * min g h / 2) = -4 * min g h by ring]
    exact decay hab hg.le hh.le ht ha ta
  · rw [relEntropy_maxMixed ha.isHermitian ta, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat,
      Real.log_pow]
    exact sub_le_self _ (stateEntropy_nonneg ha ta)
  · exact pinsker (hm.map_posSemidef ha) ((hm.trace_map A).trans ta) posSemidef_maxMixed
      trace_maxMixed (Tracial.tracial_support _)
  · convert htime using 1
    ring

end

end Reliability.Pauli
