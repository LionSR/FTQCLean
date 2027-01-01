/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalDecoder.SweepingMachine.Circuit.ClusterMemory
import FTQCLean.ForMathlib.LinearAlgebra.ScalarOfForallSmul

/-!
# The local memory preserves entanglement with a reference system

`ClusterMemory.lean` has a translation-invariant memory for the toric code with arbitrary channels
at all locations of the syndrome extraction, for encoded pure states. Here the encoded state may be
entangled with a reference system of any finite dimension, on which nothing acts. So the memory as a
whole is close to the identity channel of the encoded qubits, not only on single states.

* `exists_scalar_of_restores`: Pauli errors that the memory corrects act as a scalar on the code
  space, together with the correction.
* `referenceState`: the decoded state of the toric code and the reference system.
* `reference_channel_memory`: **the memory**, with the bound of `cluster_channel_memory`.
-/

open Finset Matrix QAuth IndependentNoise SignedNoise LocationChannels ClusterChannels
open scoped ComplexOrder

namespace LocalDecoder.Sweep.Circuit

open Torus Memory Memory.Invariant
open Toric.Extraction (Anc Slot memoryOperator)

variable {L T : ℕ} [NeZero L] {A : Type} [Fintype A] [DecidableEq A]

/-- An operator for which all vectors of a subspace are eigenvectors is a scalar there. -/
theorem exists_scalar_of_forall {n : Type} [Fintype n] {W : Submodule ℂ (n → ℂ)} {O : Matrix n n ℂ}
    (h : ∀ ψ ∈ W, ∃ c : ℂ, O *ᵥ ψ = c • ψ) : ∃ c : ℂ, ∀ ψ ∈ W, O *ᵥ ψ = c • ψ := by
  have hW : ∀ ψ ∈ W, O.mulVecLin ψ ∈ W := fun ψ hψ => by
    obtain ⟨c, hc⟩ := h ψ hψ
    rw [mulVecLin_apply, hc]
    exact W.smul_mem c hψ
  obtain ⟨c, hc⟩ := LinearMap.exists_eq_smul_id_of_forall_exists_smul (O.mulVecLin.restrict hW)
    fun ψ => by
      obtain ⟨c, hc⟩ := h ψ ψ.property
      exact ⟨c, Subtype.ext hc⟩
  exact ⟨c, fun ψ hψ => congrArg Subtype.val (LinearMap.congr_fun hc ⟨ψ, hψ⟩)⟩

theorem exists_scalar_of_restores {h2 : 2 ≤ L} {B : Type} {M : InvariantMachine 2 B} {ℓ : ℕ}
    {hs : List (List (Toric.Extraction.Fault L))} (h : Restores h2 M ℓ T hs)
    (rs : List (Anc L → F2)) : ∃ c : ℂ, ∀ ψ ∈ (toricCode L h2).toStabCode.codeSpace,
      (Pauli.toMatrix (correction M ℓ T rs) * memoryOperator hs rs) *ᵥ ψ = c • ψ :=
  exists_scalar_of_forall fun ψ hψ => by
    obtain ⟨c, hc, -⟩ := h ψ hψ rs
    exact ⟨c, by rw [← mulVec_mulVec, hc]⟩

/-- **The decoded state of the toric code and a reference system**, on which nothing acts. -/
noncomputable def referenceState {B : Type} (M : InvariantMachine 2 B) (ℓ : ℕ) {J : Type}
    [Fintype J] [DecidableEq J] (a : Fin T × Slot L → J → Coef)
    (ψ : (Toric.Edge L → F2) × A → ℂ) :
    Matrix ((Toric.Edge L → F2) × A) ((Toric.Edge L → F2) × A) ℂ :=
  ∑ j : Fin T × Slot L → J, ∑ rs, vecMulVec (act (channelKraus M ℓ (fun l => a l (j l)) rs) ψ)
    (star (act (channelKraus M ℓ (fun l => a l (j l)) rs) ψ))

/-- The vector after the circuit with one Pauli operator at every location, and the correction. -/
noncomputable def referenceVector {B : Type} (M : InvariantMachine 2 B) (ℓ : ℕ)
    (ψ : (Toric.Edge L → F2) × A → ℂ) (ω : Fin T × Slot L → Label)
    (rs : Fin (T + 1) → Anc L → F2) : (Toric.Edge L → F2) × A → ℂ :=
  act (Pauli.toMatrix (correction M ℓ T (List.ofFn rs)) *
    memoryOperator (List.ofFn fun t => roundFaults fun s => ω (t, s)) (List.ofFn rs)) ψ

theorem out_referenceVector {B : Type} (M : InvariantMachine 2 B) (ℓ : ℕ)
    (ψ : (Toric.Edge L → F2) × A → ℂ) (v : Fin T × Slot L → Coef)
    (rs : Fin (T + 1) → Anc L → F2) :
    out (referenceVector M ℓ ψ) v rs = act (channelKraus M ℓ v rs) ψ := by
  unfold channelKraus out referenceVector
  rw [noisyMemory_expand, Matrix.mul_sum]
  simp only [Matrix.mul_smul]
  rw [act_sum, ← (Equiv.curry (Fin T) (Slot L) Label).sum_comp]
  refine sum_congr rfl fun ω _ => ?_
  rw [Fintype.prod_prod_type]
  rfl

theorem normalized_referenceVector {B : Type} (M : InvariantMachine 2 B) (ℓ : ℕ) {J : Type}
    [Fintype J] [Nonempty J] {ψ : (Toric.Edge L → F2) × A → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1)
    {b : Fin T × Slot L → J → Coef} (hb : ∀ l, IsChannelAt l.2 (b l)) :
    Normalized (referenceVector M ℓ ψ) b := by
  classical
  unfold Normalized
  have h1 : ∀ (v : Fin T × Slot L → Coef) (rs : Fin (T + 1) → Anc L → F2),
      (channelKraus M ℓ v rs)ᴴ * channelKraus M ℓ v rs =
        (noisyMemory (List.ofFn fun t s => v (t, s)) (List.ofFn rs))ᴴ *
          noisyMemory (List.ofFn fun t s => v (t, s)) (List.ofFn rs) := by
    intro v rs
    have hU := (Unitary.mem_iff.1 (Pauli.toMatrix_mem_unitaryGroup
      (correction M ℓ T (List.ofFn rs)))).1
    rw [star_eq_conjTranspose] at hU
    unfold channelKraus
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ (noisyMemory _ _), hU,
      Matrix.one_mul]
  have h2 := complete_noisyMemory (T := T) (a := fun t s => b (t, s)) fun t s => hb (t, s)
  rw [← (Equiv.curry (Fin T) (Slot L) J).sum_comp] at h2
  have h3 : ∑ j : Fin T × Slot L → J, ∑ rs : Fin (T + 1) → Anc L → F2,
      (channelKraus M ℓ (fun l => b l (j l)) rs)ᴴ * channelKraus M ℓ (fun l => b l (j l)) rs =
        1 := by
    simp only [h1]
    exact h2
  have h4 : ∑ q : (Fin T × Slot L → J) × (Fin (T + 1) → Anc L → F2), (1 : ℂ) •
      ((channelKraus M ℓ (fun l => b l (q.1 l)) q.2)ᴴ *
        channelKraus M ℓ (fun l => b l (q.1 l)) q.2) = 1 := by
    simp only [one_smul, Fintype.sum_prod_type]
    exact h3
  simp only [out_referenceVector, star_act_dotProduct]
  have h5 := congrArg (fun O => star ψ ⬝ᵥ act O ψ) h4
  rw [act_sum, dotProduct_sum, Fintype.sum_prod_type] at h5
  simp only [one_smul] at h5
  rw [h5, act, one_kronecker_one, one_mulVec, hψ]

theorem referenceState_eq {B : Type} (M : InvariantMachine 2 B) (ℓ : ℕ) {J : Type}
    [Fintype J] [DecidableEq J] (a : Fin T × Slot L → J → Coef)
    (ψ : (Toric.Edge L → F2) × A → ℂ) :
    referenceState M ℓ a ψ = outState (referenceVector M ℓ ψ) a := by
  unfold referenceState outState
  simp only [out_referenceVector]

/-- The trace distance of the output is at most `1`. -/
theorem traceDistance_outState_le_one {Loc Lab J R N : Type} [Fintype Loc] [DecidableEq Loc]
    [Fintype Lab] [Fintype J] [DecidableEq J] [Fintype R] [Fintype N] [DecidableEq N]
    {x : (Loc → Lab) → R → N → ℂ} {a : Loc → J → Lab → ℂ} {ψ : N → ℂ} (h1 : star ψ ⬝ᵥ ψ = 1)
    (h : Normalized x a) : traceDistance (vecMulVec ψ (star ψ)) (outState x a) ≤ 1 := by
  have htr : (vecMulVec ψ (star ψ)).trace = 1 := by rw [trace_vecMulVec, dotProduct_comm, h1]
  have htr' : (outState x a).trace = 1 := by
    unfold outState
    simp only [trace_sum, trace_vecMulVec]
    refine Eq.trans (sum_congr rfl fun j _ => sum_congr rfl fun r _ => ?_) h
    rw [dotProduct_comm]
  have hpos : (outState x a).PosSemidef :=
    posSemidef_sum _ fun j _ => posSemidef_sum _ fun r _ => posSemidef_vecMulVec_self_star _
  refine (traceDistance_le_re_trace (posSemidef_vecMulVec_self_star ψ) hpos
    (htr.trans htr'.symm)).trans ?_
  rw [htr, Complex.one_re]

/-- **A translation-invariant memory for the toric code that preserves entanglement.** The statement
is that of `cluster_channel_memory`: one machine for every `L ≥ 5000`, arbitrary channels, which may
be coherent, at all locations of the syndrome extraction, at distance at most `exp(-A)`, `A ≥ 578`,
from the identity, and any number `T` of rounds. Now `ψ` is any state of the toric code and a
reference system of any finite dimension, whose components are in the code space. The decoded state
has trace distance at most `128 T L² exp(-A L^(1/7) / 8)` to `ψ`. -/
theorem reference_channel_memory (hL : 5000 ≤ L) :
    ∃ (B : Type) (_ : Fintype B) (M : InvariantMachine 2 B) (ℓ : ℕ),
      Fintype.card B ≤ 2 ^ (2 * Nat.log 2 L ^ 2) ∧ ℓ ≤ L ∧
      ∀ (T : ℕ) (Λ : ℝ), 578 ≤ Λ → ∀ (J A : Type) [Fintype J] [DecidableEq J] [Nonempty J]
        [Fintype A] [DecidableEq A] (a : Fin T × Slot L → J → Coef),
        (∀ l, IsChannelAt l.2 (a l)) →
        (∀ l, ∑ q, ‖gram (a l) (a l) q - idGram q‖ ≤ Real.exp (-Λ)) →
        ∀ ψ : (Toric.Edge L → F2) × A → ℂ, star ψ ⬝ᵥ ψ = 1 →
          (∀ i, (fun x => ψ (x, i)) ∈
            (toricCode L (le_trans (by norm_num) hL)).toStabCode.codeSpace) →
          traceDistance (vecMulVec ψ (star ψ)) (referenceState M ℓ a ψ) ≤
            128 * (T * (L : ℝ) ^ 2 * Real.exp (-(Λ * (L : ℝ) ^ ((1 : ℝ) / 7) / 8))) := by
  classical
  set m := Nat.log 128 (L / 5000) with hm
  have hpos : L / 5000 ≠ 0 := by omega
  have h1 : 128 ^ m ≤ L / 5000 := Nat.pow_log_le_self _ hpos
  have h2 : 5000 * 128 ^ m ≤ L := by omega
  have h3 : L < 5000 * 128 ^ (m + 1) := by
    have : L / 5000 < 128 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
    omega
  have hone : 1 ≤ 128 ^ m := Nat.one_le_pow _ _ (by norm_num)
  refine ⟨PlaneState m, inferInstance, planeSweeper m, 2000 * 128 ^ m + 30, card_planeState_le h2,
    by omega, fun T Λ hΛ J A _ _ _ _ _ a ha hp ψ hψ1 hψ => ?_⟩
  set M := planeSweeper m
  set ℓ := 2000 * 128 ^ m + 30
  have hL2 : 2 ≤ L := by omega
  rw [referenceState_eq]
  refine channel_bound_le h3 hΛ
    (traceDistance_outState_le_one hψ1 (normalized_referenceVector M ℓ hψ1 ha)) ?_
  obtain ⟨j₀⟩ := ‹Nonempty J›
  obtain ⟨Bad, ε, hexp, hε, hgood⟩ :=
    exists_expands_fails hL2 h2 T (Real.exp_nonneg _) (exp_neg_le_threshold hΛ)
  have hnorm : ∀ (S : Finset (Fin T × Slot L)) (y : Fin T × Slot L → Label),
      Normalized (referenceVector M ℓ ψ) fun l =>
        if l ∈ S then pauliFamily j₀ (y l) else a l := by
    intro S y
    have : Nonempty J := ⟨j₀⟩
    refine normalized_referenceVector M ℓ hψ1 fun l => ?_
    by_cases hl : l ∈ S
    · rw [ite_eq_left hl]; exact isChannelAt_single j₀ _ _
    · rw [ite_eq_right hl]; exact ha l
  refine (traceDistance_le_of_expands j₀ hψ1 hnorm hp hexp fun Φ hΦ ω hω rs => ?_).trans
    (by gcongr)
  have h4 : Restores hL2 M ℓ T (List.ofFn fun t => roundFaults fun s => ω (t, s)) := by
    by_contra hno
    exact hgood Φ hΦ ⟨_, at_roundFaults hω, hno⟩
  obtain ⟨c, hc⟩ := exists_scalar_of_restores h4 (List.ofFn rs)
  refine ⟨c, ?_⟩
  funext ⟨y, i⟩
  rw [referenceVector, act_apply, hc _ (hψ i)]
  rfl

end LocalDecoder.Sweep.Circuit
