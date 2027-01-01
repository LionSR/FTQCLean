/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.FreshAncillas.WaitingNonUnital
import FTQCLean.Quantum.Channel.Diamond.NearIdentity

/-!
# Preparations by waiting and cooling under a non-unital noise

Gottesman, Section 15.4.3, asks for ancillas when no fresh qubit is available and every qubit is
subject to a non-unital channel at every time step: used qubits wait until they are close to the
fixed state of their channel, and if this state is not pure enough, unitary gates move the entropy
of several qubits into all but one of them. The gates of the cooling are themselves subject to the
noise. The channels `K i` may differ from qubit to qubit; the one of a qubit `i` is the same in all
time steps, as it has to be applied repeatedly to bring the qubit to a fixed state.

This file bounds the error of such a preparation. A register of `3 ^ L` qubits in any state, which
may be the state of a used qubit and of further qubits, waits for `k` time steps, is rotated to the
eigenbases of the fixed states, and passes through the gates of the cooling circuit
`NonUnitalQubit.gates L`, one gate in a time step. In every time step each of the `3 ^ L` qubits is
subject to its channel. The qubit at the root of the circuit is the prepared qubit. In diamond norm
it is within `(N + 1) 3 ^ L δ + 3 ^ L 32 √μ ^ k + (1 - b_L)` of a preparation of `|0⟩`, with `N` the
number of cooling gates, `δ` a bound of the distance of the channels from the identity, `μ < 1` a
bound of their contraction and `b_L → 1` the bias after `L` levels of cooling. For a weak noise with
fixed states that are not too close to the maximally mixed state this is as small as desired. The
number of time steps is the same for all channels that move the maximally mixed state by at least
some `s > 0`.

## Main definitions

* `NonUnitalQubit.noisyRun`: a circuit of unitary steps, every step followed by the noise on every
  qubit; waiting is the step `1`.
* `NonUnitalQubit.discardPrep`: the preparation of a pure state in place of the input.
* `NonUnitalQubit.coolSteps`, `NonUnitalQubit.coolPrep`: the cooling circuit and the preparation by
  waiting and cooling.

## Main statements

* `NonUnitalQubit.diamondNorm_noisyRun_sub_le`: the noise adds at most `δ` for every qubit and step.
* `NonUnitalQubit.diamondNorm_wait_cool_sub_le`, `NonUnitalQubit.diamondNorm_coolPrep_sub_le`: the
  error of waiting and cooling, and of the preparation.
* `NonUnitalQubit.exists_conj_eq_biasState`: a state of a qubit is diagonal with a bias
  `b = √(2 ‖ρ - 1/2‖²)` in some basis.
* `NonUnitalQubit.exists_coolPrep_close`: **preparations by waiting and cooling are as good as
  desired** for every weak non-unital noise whose fixed states have a bias at least `r`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.4.3.
-/

open Matrix Finset FreshAncilla IndependentNoise NonUnital WaitingAncillas
open scoped ComplexOrder

namespace NonUnitalQubit

/-! ### Independent maps on a register -/

section Register

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Independent maps on the sites of a register are as close to other ones as the maps of the sites
together. -/
theorem diamondNorm_piMap_sub_le {φ ψ : ι → QubitMat →ₗ[ℂ] QubitMat}
    (hφ : ∀ i, diamondNorm (φ i) ≤ 1)
    (hψ : ∀ i, diamondNorm (ψ i) ≤ 1) :
    diamondNorm (piMap φ - piMap ψ) ≤ ∑ i, diamondNorm (φ i - ψ i) := by
  suffices h : ∀ S : Finset ι, diamondNorm (piMap (fun i => if i ∈ S then φ i else LinearMap.id) -
      piMap fun i => if i ∈ S then ψ i else LinearMap.id) ≤ ∑ i ∈ S, diamondNorm (φ i - ψ i) by
    simpa only [mem_univ, ite_true] using h univ
  intro S
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    have h1 : diamondNorm (piMap fun i => if i ∈ S then φ i else LinearMap.id) ≤ 1 :=
      (diamondNorm_piMap_ite_le φ S).trans
        (prod_le_one₀ (fun _ _ => diamondNorm_nonneg _) fun _ _ => hφ _)
    have h2 := diamondNorm_onSite_le a (ψ a)
    rw [piMap_insert φ ha, piMap_insert ψ ha, sum_insert ha]
    have h3 : ∀ (A A' B B' : QubitOp ι →ₗ[ℂ] QubitOp ι), A ∘ₗ B - A' ∘ₗ B' =
        (A - A') ∘ₗ B + A' ∘ₗ (B - B') := fun A A' B B' => by
      rw [LinearMap.sub_comp, LinearMap.comp_sub, sub_add_sub_cancel]
    rw [h3]
    have h4 : diamondNorm ((onSite a (φ a) - onSite a (ψ a)) ∘ₗ
        piMap fun i => if i ∈ S then φ i else LinearMap.id) ≤ diamondNorm (φ a - ψ a) := by
      refine (diamondNorm_comp_le _ _).trans
        ((mul_le_of_le_one_right (diamondNorm_nonneg _) h1).trans ?_)
      rw [onSite_sub]
      exact diamondNorm_onSite_le a _
    have h5 : diamondNorm (onSite a (ψ a) ∘ₗ
        (piMap (fun i => if i ∈ S then φ i else LinearMap.id) -
          piMap fun i => if i ∈ S then ψ i else LinearMap.id)) ≤
            ∑ i ∈ S, diamondNorm (φ i - ψ i) :=
      (diamondNorm_comp_le _ _).trans ((mul_le_of_le_one_left (diamondNorm_nonneg _)
        (h2.trans (hψ a))).trans ih)
    exact (diamondNorm_add_le _ _).trans (add_le_add h4 h5)

/-- Preparing every qubit `i` of a register in the state `ρ i`. -/
theorem piMap_prepMap (ρ : ι → QubitMat) (X : QubitOp ι) :
    piMap (fun i => prepMap (ρ i)) X = X.trace • piKron ρ := by
  have h : piMap (fun i => prepMap (ρ i)) =
      (Matrix.traceLinearMap (ι → ZMod 2) ℂ ℂ).smulRight (piKron ρ) := by
    refine linearMap_ext_single fun x y => ?_
    have ht : ∀ {n : Type} [Fintype n] [DecidableEq n] (a b : n),
        (single a b (1 : ℂ)).trace = if a = b then 1 else 0 := fun a b => by
      split_ifs with h
      · rw [h, trace_single_eq_same]
      · exact trace_single_eq_of_ne a b 1 h
    rw [piMap_single, LinearMap.smulRight_apply, traceLinearMap_apply, ht]
    ext p q
    simp only [prepMap_apply, piKron_apply, Matrix.smul_apply, smul_eq_mul, prod_mul_distrib, ht,
      prod_boole, mem_univ, true_imp_iff, funext_iff]
  rw [h]
  rfl

/-! ### Noisy circuits -/

/-- **A circuit of unitary steps under the noise `K`**: every step is followed by the channel `K i`
on every qubit `i`. A qubit waits during the step `1`. -/
noncomputable def noisyRun (K : ι → KrausFamily (ZMod 2) (ZMod 2)) :
    List (QubitOp ι) → KrausFamily (ι → ZMod 2) (ι → ZMod 2)
  | [] => KrausFamily.single 1
  | U :: Us => (noisyRun K Us).comp ((KrausFamily.pi K).comp (KrausFamily.single U))

/-- The operator of a circuit without noise. -/
def runOp : List (QubitOp ι) → QubitOp ι
  | [] => 1
  | U :: Us => runOp Us * U

theorem isTP_single {α β : Type} [DecidableEq α] [Fintype β] {U : Matrix β α ℂ}
    (hU : Uᴴ * U = 1) : (KrausFamily.single U).IsTP :=
  (Fintype.sum_unique (ι := Unit) _).trans hU

variable {K : ι → KrausFamily (ZMod 2) (ZMod 2)}

theorem noisyRun_isTP (hK : ∀ i, (K i).IsTP) : ∀ {Us : List (QubitOp ι)}, (∀ U ∈ Us, Uᴴ * U = 1) →
    (noisyRun K Us).IsTP
  | [], _ => isTP_single (by rw [conjTranspose_one, Matrix.one_mul])
  | U :: Us, h => (noisyRun_isTP hK fun V hV => h V (List.mem_cons_of_mem _ hV)).comp
      ((KrausFamily.isTP_pi hK).comp (isTP_single (h U List.mem_cons_self)))

theorem runOp_isometry : ∀ {Us : List (QubitOp ι)}, (∀ U ∈ Us, Uᴴ * U = 1) →
    (runOp Us)ᴴ * runOp Us = 1
  | [], _ => by rw [runOp, conjTranspose_one, Matrix.one_mul]
  | U :: Us, h => by
    rw [runOp, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ (runOp Us) U,
      runOp_isometry fun V hV => h V (List.mem_cons_of_mem _ hV), Matrix.one_mul]
    exact h U List.mem_cons_self

/-- **The noise adds at most `δ` for every qubit and every step.** -/
theorem diamondNorm_noisyRun_sub_le (hK : ∀ i, (K i).IsTP) {δ : ℝ}
    (hδ : ∀ i, diamondNorm ((K i).map - LinearMap.id) ≤ δ) : ∀ {Us : List (QubitOp ι)},
    (∀ U ∈ Us, Uᴴ * U = 1) → diamondNorm ((noisyRun K Us).map -
      (KrausFamily.single (runOp Us)).map) ≤ Us.length * (Fintype.card ι * δ)
  | [], _ => by simp [noisyRun, runOp]
  | U :: Us, h => by
    have h' : ∀ V ∈ Us, Vᴴ * V = 1 := fun V hV => h V (List.mem_cons_of_mem _ hV)
    have hU := diamondNorm_map_le_one (isTP_single (h U List.mem_cons_self))
    have h1 : (noisyRun K (U :: Us)).map - (KrausFamily.single (runOp (U :: Us))).map =
        ((noisyRun K Us).map - (KrausFamily.single (runOp Us)).map) ∘ₗ
          ((KrausFamily.pi K).map ∘ₗ (KrausFamily.single U).map) +
        (KrausFamily.single (runOp Us)).map ∘ₗ
          (((KrausFamily.pi K).map - LinearMap.id) ∘ₗ (KrausFamily.single U).map) := by
      refine LinearMap.ext fun X => ?_
      simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, noisyRun,
        KrausFamily.map_comp, map_sub, LinearMap.id_apply, sub_add_sub_cancel, sub_right_inj]
      simp only [KrausFamily.map_single, runOp, conjTranspose_mul, Matrix.mul_assoc]
    rw [h1]
    refine (diamondNorm_add_le _ _).trans ?_
    have hpi : diamondNorm (KrausFamily.pi K).map ≤ 1 :=
      diamondNorm_map_le_one (KrausFamily.isTP_pi hK)
    have h2 := (diamondNorm_comp_le ((noisyRun K Us).map - (KrausFamily.single (runOp Us)).map)
      ((KrausFamily.pi K).map ∘ₗ (KrausFamily.single U).map)).trans
        (mul_le_of_le_one_right (diamondNorm_nonneg _) ((diamondNorm_comp_le _ _).trans
          ((mul_le_mul hpi hU (diamondNorm_nonneg _) zero_le_one).trans_eq (one_mul 1))))
    have h3 := (diamondNorm_comp_le (KrausFamily.single (runOp Us)).map
      (((KrausFamily.pi K).map - LinearMap.id) ∘ₗ (KrausFamily.single U).map)).trans
        ((mul_le_of_le_one_left (diamondNorm_nonneg _)
          (diamondNorm_map_le_one (isTP_single (runOp_isometry h')))).trans
            ((diamondNorm_comp_le _ _).trans (mul_le_of_le_one_right (diamondNorm_nonneg _) hU)))
    have h4 := (diamondNorm_pi_sub_id_le hK).trans (sum_le_sum fun i _ => hδ i)
    rw [sum_const, card_univ, nsmul_eq_mul] at h4
    refine (add_le_add (h2.trans (diamondNorm_noisyRun_sub_le hK hδ h')) (h3.trans h4)).trans_eq ?_
    rw [List.length_cons, Nat.cast_succ]
    ring

/-- A register that waits for `k` steps before a circuit. -/
theorem map_noisyRun_wait (Us : List (QubitOp ι)) : ∀ k : ℕ,
    (noisyRun K (List.replicate k 1 ++ Us)).map =
      (noisyRun K Us).map ∘ₗ (piMap fun i => (K i).map ^ k)
  | 0 => by
    rw [List.replicate_zero, List.nil_append]
    simp only [pow_zero]
    exact (congrArg ((noisyRun K Us).map ∘ₗ ·) piMap_id).symm
  | k + 1 => by
    refine LinearMap.ext fun X => ?_
    rw [List.replicate_succ, List.cons_append, noisyRun, KrausFamily.map_comp, KrausFamily.map_comp,
      map_noisyRun_wait Us k, map_single_one, map_pi_eq_piMap, LinearMap.id_apply]
    change _ = (noisyRun K Us).map (piMap (fun i => (K i).map ^ (k + 1)) X)
    simp only [pow_succ]
    rw [show (fun i => (K i).map ^ k * (K i).map) = fun i => ((K i).map ^ k) ∘ₗ (K i).map from rfl,
      ← piMap_comp]
    rfl

end Register

/-! ### Preparations of pure states -/

section Discard

variable {α β l : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype l]
  [DecidableEq l]

/-- **The preparation of the pure state `ψ` in place of the input.** -/
def discardPrep (α : Type) [Fintype α] [DecidableEq α] (ψ : l → ℂ) : KrausFamily α l :=
  ⟨α, fun x => Matrix.of fun y x' => if x' = x then ψ y else 0⟩

omit [Fintype l] [DecidableEq l] in
theorem map_discardPrep (ψ : l → ℂ) (X : Matrix α α ℂ) :
    (discardPrep α ψ).map X = X.trace • vecMulVec ψ (star ψ) := by
  ext y y'
  rw [KrausFamily.map_apply, Matrix.sum_apply, Matrix.smul_apply, trace, smul_eq_mul, sum_mul]
  refine sum_congr rfl fun (x : α) _ => ?_
  simp only [Matrix.mul_apply, conjTranspose_apply, discardPrep, of_apply, ite_mul, zero_mul,
    sum_ite_eq', mem_univ, ite_true, vecMulVec_apply, Pi.star_apply, diag_apply]
  rw [sum_eq_single x (fun b _ hb => by rw [ite_eq_right hb, star_zero, mul_zero])
    fun h => absurd (mem_univ x) h, ite_eq_left rfl]
  ring

omit [DecidableEq l] in
theorem discardPrep_isTP {ψ : l → ℂ} (hψ : ∑ y, ψ y * star (ψ y) = 1) :
    (discardPrep α ψ).IsTP := by
  change ∑ x : α, _ = _
  ext a b
  simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, discardPrep, of_apply]
  have h : ∀ x : α, ∑ y, star (if a = x then ψ y else 0) * (if b = x then ψ y else 0) =
      if a = x then (if b = x then 1 else 0) else 0 := fun x => by
    split_ifs
    · rw [← hψ]
      exact sum_congr rfl fun y _ => mul_comm _ _
    all_goals simp
  rw [sum_congr rfl fun x _ => h x, sum_ite_eq univ a, ite_eq_left (mem_univ a),
    Matrix.one_apply]
  exact if_congr eq_comm rfl rfl

theorem sum_ketBit (a : ZMod 2) : ∑ y, qubitKet a y * star (qubitKet a y) = 1 := by
  simp [qubitKet]

/-- **Preparing a diagonal state of bias `b` is a preparation of `|0⟩` up to `1 - b`.** -/
theorem diamondNorm_biasState_sub_le {b : ℝ} (hb : b ≤ 1) {Φ : Matrix α α ℂ →ₗ[ℂ] QubitMat}
    (hΦ : ∀ X, Φ X = X.trace • biasState b) :
    diamondNorm (Φ - (discardPrep α (qubitKet 0)).map) ≤ 1 - b := by
  have h : Φ - (discardPrep α (qubitKet 0)).map = (((1 - b) / 2 : ℝ) : ℂ) •
      ((discardPrep α (qubitKet 1)).map - (discardPrep α (qubitKet 0)).map) := by
    refine LinearMap.ext fun X => ?_
    rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.sub_apply, hΦ, map_discardPrep,
      map_discardPrep, ← smul_sub, ← smul_sub, smul_comm]
    refine congrArg (X.trace • ·) ?_
    ext y y'
    rcases F2.eq_zero_or_eq_one y with rfl | rfl <;> rcases F2.eq_zero_or_eq_one y' with rfl | rfl
      <;>
      simp [biasState, pr, vecMulVec_apply, qubitKet]; ring
  rw [h, diamondNorm_smul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have h1 := diamondNorm_map_sub_map_le_two (discardPrep_isTP (α := α) (sum_ketBit 1))
    (discardPrep_isTP (α := α) (sum_ketBit 0))
  calc (1 - b) / 2 * _ ≤ (1 - b) / 2 * 2 := mul_le_mul_of_nonneg_left h1 (by linarith)
    _ = 1 - b := by ring

end Discard

/-! ### The cooling circuit -/

section Cool

variable {L : ℕ}

/-- The unitary of a compression gate of the cooling circuit. -/
def gateU (g : Gate L) : QubitOp (CIdx L) := Matrix.of fun y x => if gateFun g 0 x = y then 1 else 0

/-- The operator of a list of gates is the permutation of the basis states of its run. -/
theorem runOp_gates : ∀ G : List (Gate L),
    runOp (G.map gateU) = Matrix.of fun y x => if runC G 0 x = y then 1 else 0
  | [] => by
    ext y x
    simp [runOp, runC, Matrix.one_apply, eq_comm]
  | g :: G => by
    rw [List.map_cons, runOp, runOp_gates G]
    ext y x
    simp only [Matrix.mul_apply, of_apply, gateU, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ,
      ite_true]
    rfl

theorem gateU_isometry {g : Gate L} (hg : g ∈ gates L) : (gateU g)ᴴ * gateU g = 1 := by
  ext x x'
  simp only [gateU, Matrix.mul_apply, conjTranspose_apply, of_apply, KrausFamily.star_ite_one_zero,
      ite_mul,
    one_mul, zero_mul, Matrix.one_apply, sum_ite_eq, mem_univ, ite_true]
  exact if_congr ⟨fun h => (gateFun_injective (gates_distinct L g hg) 0 h).symm, fun h => h ▸ rfl⟩
    rfl rfl

/-- **The cooling circuit**: every qubit `i` is rotated by `W i`, then the compression gates act one
after the other. -/
def coolSteps (W : CIdx L → QubitMat) : List (QubitOp (CIdx L)) :=
  piKron W :: (gates L).map gateU

theorem coolSteps_isometry {W : CIdx L → QubitMat} (hW : ∀ i, (W i)ᴴ * W i = 1) :
    ∀ U ∈ coolSteps W, Uᴴ * U = 1 := by
  intro U hU
  rcases List.mem_cons.1 hU with rfl | hU
  · rw [piKron_conjTranspose, piKron_mul]
    simp only [hW]
    exact piKron_one
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hU
    exact gateU_isometry hg

/-- The cooling circuit on qubits in the states `ρ i` that `W i` makes diagonal. -/
theorem runOp_coolSteps_conj {W ρ : CIdx L → QubitMat} {b : CIdx L → ℝ}
    (h : ∀ i, W i * ρ i * (W i)ᴴ = biasState (b i)) :
    runOp (coolSteps W) * piKron ρ * (runOp (coolSteps W))ᴴ =
      circU L 0 * inState b * (circU L 0)ᴴ := by
  have h1 : piKron W * piKron ρ * (piKron W)ᴴ = inState b := by
    rw [piKron_conjTranspose, piKron_mul, piKron_mul]
    simp only [h]
    ext x y
    rw [piKron_apply, inState, diagonal_apply]
    simp only [biasState, diagonal_apply]
    split_ifs with hxy
    · subst hxy
      simp
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 hxy
      exact prod_eq_zero (mem_univ i) (ite_eq_right hi)
  rw [coolSteps, runOp, runOp_gates, conjTranspose_mul, ← h1]
  simp only [Matrix.mul_assoc]
  rfl

/-- The channel that keeps the root of the cooling circuit and discards the other qubits. -/
def rootFam (L : ℕ) : KrausFamily (Bits L) (ZMod 2) :=
  ⟨Bits L, fun z => Matrix.of fun a x =>
    if z (root L) = 0 ∧ x = Function.update z (root L) a then 1 else 0⟩

theorem map_rootFam (M : QubitOp (CIdx L)) : (rootFam L).map M = margRoot M := by
  ext a a'
  have h : ∀ z : Bits L, ((rootFam L).op z * M * ((rootFam L).op z)ᴴ) a a' =
      if z (root L) = 0 then M (Function.update z (root L) a) (Function.update z (root L) a')
        else 0 := by
    intro z
    simp only [rootFam, Matrix.mul_apply, conjTranspose_apply, of_apply]
    by_cases hz : z (root L) = 0
    · simp [hz]
    · simp [hz]
  rw [KrausFamily.map_apply, Matrix.sum_apply]
  refine (sum_congr rfl fun (z : Bits L) _ => h z).trans ?_
  change ∑ z : Bits L, _ = ∑ z : Bits L, _
  rw [← sum_filter, ← sum_filter]
  refine sum_nbij' (fun z => Function.update z (root L) a) (fun z => Function.update z (root L) 0)
    (fun z _ => ?_) (fun z _ => ?_) (fun z hz => ?_) (fun z hz => ?_) fun z _ => ?_
  · exact mem_filter.2 ⟨mem_univ _, Function.update_self _ _ _⟩
  · exact mem_filter.2 ⟨mem_univ _, Function.update_self _ _ _⟩
  · rw [Function.update_idem, ← (mem_filter.1 hz).2, Function.update_eq_self]
  · rw [Function.update_idem, ← (mem_filter.1 hz).2, Function.update_eq_self]
  · rw [Function.update_idem]

theorem rootFam_isTP : (rootFam L).IsTP := by
  refine KrausFamily.isTP_iff_forall_trace_map.2 fun M => ?_
  rw [map_rootFam]
  change ∑ a, ∑ z : Bits L, (if z (root L) = a then M z (Function.update z (root L) a) else 0) = _
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [sum_ite_eq univ (z (root L)), ite_eq_left (mem_univ _), Function.update_eq_self]
  rfl

/-- **The preparation of a qubit by waiting and cooling** (Gottesman, Section 15.4.3): the channel
`In` puts the input into a register of `3 ^ L` qubits; the register waits for `k` steps and passes
through the cooling circuit, every qubit `i` being subject to `K i` in every step; the root is
kept. -/
noncomputable def coolPrep {α : Type} [Fintype α] (K : CIdx L → KrausFamily (ZMod 2) (ZMod 2))
    (W : CIdx L → QubitMat) (k : ℕ) (In : KrausFamily α (Bits L)) : KrausFamily α (ZMod 2) :=
  (rootFam L).comp ((noisyRun K (List.replicate k 1 ++ coolSteps W)).comp In)

variable {α : Type} [Fintype α] [DecidableEq α] {K : CIdx L → KrausFamily (ZMod 2) (ZMod 2)}
  {W ρ : CIdx L → QubitMat} {In : KrausFamily α (Bits L)}

theorem coolPrep_isTP (hK : ∀ i, (K i).IsTP) (hW : ∀ i, (W i)ᴴ * W i = 1) (hIn : In.IsTP) (k : ℕ) :
    (coolPrep K W k In).IsTP := by
  refine rootFam_isTP.comp ((noisyRun_isTP hK fun U hU => ?_).comp hIn)
  rcases List.mem_append.1 hU with hU | hU
  · rw [List.eq_of_mem_replicate hU, conjTranspose_one, Matrix.one_mul]
  · exact coolSteps_isometry hW U hU

/-- **The error of waiting and cooling**: the noise in the cooling circuit, and the distance from
the fixed states after `k` steps, for channels within `δ` of the identity that contract by at least
the factor `μ`. -/
theorem diamondNorm_wait_cool_sub_le (hK : ∀ i, (K i).IsTP) {δ μ : ℝ}
    (hδ : ∀ i, diamondNorm ((K i).map - LinearMap.id) ≤ δ) (hμ : ∀ i, factor (K i).map ≤ μ)
    (hμ1 : μ < 1) (hρ : ∀ i, (ρ i).PosSemidef) (hρ1 : ∀ i, (ρ i).trace = 1)
    (hρK : ∀ i, (K i).map (ρ i) = ρ i) (hW : ∀ i, (W i)ᴴ * W i = 1) (k : ℕ) :
    diamondNorm ((noisyRun K (List.replicate k 1 ++ coolSteps W)).map -
        (KrausFamily.single (runOp (coolSteps W))).map ∘ₗ piMap fun i => prepMap (ρ i)) ≤
      ((gates L).length + 1) * (3 ^ L * δ) + 3 ^ L * (32 * √μ ^ k) := by
  set N := (noisyRun K (coolSteps W)).map with hN
  set N₀ := (KrausFamily.single (runOp (coolSteps W))).map with hN₀
  set T := piMap fun i => (K i).map ^ k with hT
  set P := piMap fun i => prepMap (ρ i) with hP
  have hiso := coolSteps_isometry hW
  have hN1 : diamondNorm N₀ ≤ 1 := diamondNorm_map_le_one (isTP_single (runOp_isometry hiso))
  have hK1 := fun i => diamondNorm_pow_le_one (diamondNorm_map_le_one (hK i)) k
  have hT1 : diamondNorm T ≤ 1 := (diamondNorm_piMap_le _).trans
    (prod_le_one₀ (fun _ _ => diamondNorm_nonneg _) fun i _ => hK1 i)
  have hcard : (Fintype.card (CIdx L) : ℝ) = 3 ^ L := by
    rw [card_cIdx, Nat.cast_pow, Nat.cast_ofNat]
  have h1 : diamondNorm ((N - N₀) ∘ₗ T) ≤ ((gates L).length + 1) * (3 ^ L * δ) := by
    have h := diamondNorm_noisyRun_sub_le hK hδ hiso
    rw [hcard, coolSteps, List.length_cons, List.length_map, Nat.cast_succ] at h
    exact (diamondNorm_comp_le _ _).trans
      ((mul_le_of_le_one_right (diamondNorm_nonneg _) hT1).trans h)
  have h2 : diamondNorm (N₀ ∘ₗ (T - P)) ≤ 3 ^ L * (32 * √μ ^ k) := by
    have h := (diamondNorm_piMap_sub_le hK1 fun i => diamondNorm_prepMap_fixed_le (hK i)
      ((hμ i).trans_lt hμ1) (hρ i) (hρ1 i) (hρK i)).trans (sum_le_sum fun i _ =>
        (diamondNorm_pow_sub_prepMap_le (hK i) (hρ i) (hρ1 i) (hρK i) k).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _)
            (Real.sqrt_le_sqrt (hμ i)) k) (by norm_num)))
    rw [sum_const, card_univ, nsmul_eq_mul, hcard] at h
    exact (diamondNorm_comp_le _ _).trans
      ((mul_le_of_le_one_left (diamondNorm_nonneg _) hN1).trans h)
  have h4 : (noisyRun K (List.replicate k 1 ++ coolSteps W)).map - N₀ ∘ₗ P =
      (N - N₀) ∘ₗ T + N₀ ∘ₗ (T - P) := by
    rw [map_noisyRun_wait, LinearMap.sub_comp, LinearMap.comp_sub, sub_add_sub_cancel]
  rw [h4]
  exact (diamondNorm_add_le _ _).trans (add_le_add h1 h2)

/-- Waiting and cooling, with the fixed states in place of the states after the waiting. -/
theorem map_cool_prepMap {b : CIdx L → ℝ} (hb : ∀ i, W i * ρ i * (W i)ᴴ = biasState (b i))
    (X : QubitOp (CIdx L)) :
    (KrausFamily.single (runOp (coolSteps W))).map ((piMap fun i => prepMap (ρ i)) X) =
      X.trace • (circU L 0 * inState b * (circU L 0)ᴴ) := by
  rw [piMap_prepMap, map_smul, KrausFamily.map_single, runOp_coolSteps_conj hb]

/-- **The error of a preparation by waiting and cooling**: the noise in the cooling circuit, the
distance from the fixed states after `k` steps, and the entropy left by the cooling. -/
theorem diamondNorm_coolPrep_sub_le (hK : ∀ i, (K i).IsTP) {δ μ : ℝ}
    (hδ : ∀ i, diamondNorm ((K i).map - LinearMap.id) ≤ δ) (hμ : ∀ i, factor (K i).map ≤ μ)
    (hμ1 : μ < 1) (hρ : ∀ i, (ρ i).PosSemidef) (hρ1 : ∀ i, (ρ i).trace = 1)
    (hρK : ∀ i, (K i).map (ρ i) = ρ i) (hW : ∀ i, (W i)ᴴ * W i = 1) {b : CIdx L → ℝ}
    (hb0 : ∀ i, 0 ≤ b i) (hb1 : ∀ i, b i ≤ 1) (hb : ∀ i, W i * ρ i * (W i)ᴴ = biasState (b i))
    (hIn : In.IsTP) (k : ℕ) :
    diamondNorm ((coolPrep K W k In).map - (discardPrep α (qubitKet 0)).map) ≤
      ((gates L).length + 1) * (3 ^ L * δ) + 3 ^ L * (32 * √μ ^ k) + (1 - treeBias 0 b) := by
  set R := (rootFam L).map with hR
  set C := (noisyRun K (List.replicate k 1 ++ coolSteps W)).map with hC
  set C₀ := (KrausFamily.single (runOp (coolSteps W))).map ∘ₗ
    piMap fun i => prepMap (ρ i) with hC₀
  have hR1 : diamondNorm R ≤ 1 := diamondNorm_map_le_one rootFam_isTP
  have hI1 : diamondNorm In.map ≤ 1 := diamondNorm_map_le_one hIn
  have h1 : diamondNorm (R ∘ₗ (C - C₀) ∘ₗ In.map) ≤ _ :=
    ((diamondNorm_comp_le _ _).trans ((mul_le_of_le_one_left (diamondNorm_nonneg _) hR1).trans
      ((diamondNorm_comp_le _ _).trans (mul_le_of_le_one_right (diamondNorm_nonneg _) hI1)))).trans
        (diamondNorm_wait_cool_sub_le hK hδ hμ hμ1 hρ hρ1 hρK hW k)
  have h3 : diamondNorm (R ∘ₗ C₀ ∘ₗ In.map - (discardPrep α (qubitKet 0)).map) ≤
      1 - treeBias 0 b := by
    refine diamondNorm_biasState_sub_le (coolBias_iterate_le_treeBias le_rfl hb0 hb1).2.2
      fun X => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hC₀, LinearMap.comp_apply,
      map_cool_prepMap hb, KrausFamily.isTP_iff_forall_trace_map.1 hIn, map_smul, hR,
      map_rootFam, margRoot_cool]
  have h4 : (coolPrep K W k In).map - (discardPrep α (qubitKet 0)).map =
      R ∘ₗ (C - C₀) ∘ₗ In.map + (R ∘ₗ C₀ ∘ₗ In.map - (discardPrep α (qubitKet 0)).map) := by
    refine LinearMap.ext fun X => ?_
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, map_sub]
    rw [coolPrep, KrausFamily.map_comp, KrausFamily.map_comp]
    abel
  rw [h4]
  exact (diamondNorm_add_le _ _).trans (add_le_add h1 h3)

end Cool

/-! ### The basis of the fixed state -/

/-- **A state of a qubit is diagonal in some basis**, with a bias `b` given by its distance from the
maximally mixed state, `b ^ 2 = 2 ‖ρ - 1/2‖ ^ 2`. -/
theorem exists_conj_eq_biasState {ρ : QubitMat} (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1) :
    ∃ (W : QubitMat) (b : ℝ), Wᴴ * W = 1 ∧ 0 ≤ b ∧ b ≤ 1 ∧ W * ρ * Wᴴ = biasState b ∧
      b ^ 2 = 2 * hsNormSq (ρ - half) := by
  obtain ⟨V, d, hVV, hD, hd0⟩ : ∃ (V : QubitMat) (d : ZMod 2 → ℝ), Vᴴ * V = 1 ∧
      V * ρ * Vᴴ = diagonal (fun i => (d i : ℂ)) ∧ ∀ i, 0 ≤ d i := by
    have hU := hρ.1.eigenvectorUnitary.property
    have hVU : star (hρ.1.eigenvectorUnitary : QubitMat) * (hρ.1.eigenvectorUnitary :
        QubitMat) = 1 :=
      Unitary.star_mul_self_of_mem hU
    refine ⟨star (hρ.1.eigenvectorUnitary : QubitMat), hρ.1.eigenvalues, ?_, ?_,
      hρ.eigenvalues_nonneg⟩
    · rw [star_eq_conjTranspose, conjTranspose_conjTranspose]
      exact Unitary.mul_star_self_of_mem hU
    · have h := hρ.1.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply] at h
      have h' : star (hρ.1.eigenvectorUnitary : QubitMat) * ρ * (hρ.1.eigenvectorUnitary :
          QubitMat) =
          diagonal (RCLike.ofReal ∘ hρ.1.eigenvalues) := by
        refine (congrArg (fun M : QubitMat => star (hρ.1.eigenvectorUnitary : QubitMat) * M *
          (hρ.1.eigenvectorUnitary : QubitMat)) h).trans ?_
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hVU, Matrix.one_mul, Matrix.mul_assoc, hVU,
          Matrix.mul_one]
      rw [star_eq_conjTranspose, conjTranspose_conjTranspose, ← star_eq_conjTranspose]
      exact h'
  have hsum : d 0 + d 1 = 1 := by
    have h := trace_unitary_conj hVV ρ
    rw [hD, hρ1, trace_diagonal, F2.sum_eq] at h
    exact_mod_cast h
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  -- the larger eigenvalue first
  obtain ⟨a, ha⟩ : ∃ a, d (a + 1) ≤ d a := by
    rcases le_total (d 1) (d 0) with h | h
    · exact ⟨0, by rwa [zero_add]⟩
    · exact ⟨1, by rwa [h11]⟩
  have hsum' : d a + d (a + 1) = 1 := by
    rcases F2.eq_zero_or_eq_one a with rfl | rfl
    · rwa [zero_add]
    · rwa [h11, add_comm]
  set W : QubitMat := Matrix.of fun i j => V (a + i) j with hW
  have hWW : Wᴴ * W = 1 := by
    rw [← hVV]
    ext x y
    rw [Matrix.mul_apply, Matrix.mul_apply]
    exact Equiv.sum_comp (Equiv.addLeft a) fun i => star (V i x) * V i y
  have hconj : W * ρ * Wᴴ = biasState (d a - d (a + 1)) := by
    have h : W * ρ * Wᴴ = Matrix.of fun i j => (V * ρ * Vᴴ) (a + i) (a + j) := rfl
    rw [h, hD]
    ext i j
    rw [of_apply, biasState, diagonal_apply, diagonal_apply]
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl, ite_eq_left rfl]
      rcases F2.eq_zero_or_eq_one i with rfl | rfl
      · rw [add_zero, pr, ite_eq_left rfl]
        exact congrArg Complex.ofReal (by linarith)
      · rw [pr, ite_eq_right one_ne_zero]
        exact congrArg Complex.ofReal (by linarith)
    · rw [ite_eq_right fun h => hij (add_left_cancel h), ite_eq_right hij]
  refine ⟨W, d a - d (a + 1), hWW, sub_nonneg.2 ha, ?_, hconj, ?_⟩
  · linarith [hd0 (a + 1), hd0 a]
  · rw [← hsNormSq_unitary_conj hWW, Matrix.mul_sub, Matrix.sub_mul, hconj]
    have h : W * half * Wᴴ = half := by
      rw [half, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, mul_eq_one_comm.1 hWW]
    rw [h, hsNormSq_qubit]
    have h2 : ∀ x : ℝ, Complex.normSq ((((1 + x) / 2 : ℝ) : ℂ) - 1 / 2) = (x / 2) ^ 2 := fun x => by
      rw [show (((1 + x) / 2 : ℝ) : ℂ) - 1 / 2 = ((x / 2 : ℝ) : ℂ) by push_cast; ring,
        Complex.normSq_ofReal]
      ring
    have h3 := h2 (d a - d (a + 1))
    have h4 := h2 (-(d a - d (a + 1)))
    rw [← sub_eq_add_neg] at h4
    simp only [biasState, half, Matrix.sub_apply, Matrix.smul_apply, diagonal_apply_eq,
      one_apply_eq, pr, ite_true, one_ne_zero, ite_false, smul_eq_mul, mul_one, h3, h4]
    simp
    ring

/-- **The parameters of the cooling** (Gottesman, Section 15.4.3): for every bias `r > 0` and every
error `η > 0` there are a number `L` of levels of cooling and a strength `δ₀ > 0` of the noise, and
for every `s > 0` there are a number `k₀` of steps of waiting and a factor `μ < 1`, with the
following property. Let the qubits `i` of a register have channels `K i` within `δ₀` of the identity
in diamond norm that move the maximally mixed state by at least `s` in the squared Hilbert-Schmidt
norm and fix states `ρ i` with a bias at least `r`. Then the channels contract by at least the
factor `μ`, there are bases `W i` in which the states `ρ i` are diagonal, and from `k₀` steps of
waiting on the error of `diamondNorm_coolPrep_sub_le` is at most `η`. -/
theorem exists_cool_error_le {r η : ℝ} (hr : 0 < r) (hη : 0 < η) :
    ∃ (L : ℕ) (δ₀ : ℝ), 0 < δ₀ ∧ ∀ s : ℝ, 0 < s → ∃ (k₀ : ℕ) (μ : ℝ), μ < 1 ∧
      ∀ K : CIdx L → KrausFamily (ZMod 2) (ZMod 2), (∀ i, (K i).IsTP) →
        (∀ i, s ≤ hsNormSq ((K i).map half - half)) → ∀ ρ :
          CIdx L → QubitMat, (∀ i, (ρ i).trace = 1) →
        (∀ i, (K i).map (ρ i) = ρ i) → (∀ i, r ^ 2 ≤ 2 * hsNormSq (ρ i - half)) →
        (∀ i, factor (K i).map ≤ μ) ∧ (∀ i, (ρ i).PosSemidef) ∧
        ∃ (W : CIdx L → QubitMat) (b : CIdx L → ℝ), (∀ i, (W i)ᴴ * W i = 1) ∧
          (∀ i, 0 ≤ b i) ∧ (∀ i, b i ≤ 1) ∧ (∀ i, W i * ρ i * (W i)ᴴ = biasState (b i)) ∧ ∀ k ≥ k₀,
            ((gates L).length + 1) * (3 ^ L * δ₀) + 3 ^ L * (32 * √μ ^ k) + (1 - treeBias 0 b) ≤
              η := by
  have hr' : 0 < min r 1 := lt_min hr one_pos
  obtain ⟨L, hL⟩ := ((tendsto_iterate_coolBias hr' (min_le_right r 1)).eventually
    (lt_mem_nhds (show 1 - η / 3 < 1 by linarith))).exists
  set c : ℝ := ((gates L).length + 1) * 3 ^ L with hc
  have hc0 : 0 < c := by positivity
  refine ⟨L, η / 3 / c, by positivity, fun s hs => ?_⟩
  have hs1 : √(1 - 2 * s) < 1 := (Real.sqrt_lt' one_pos).2 (by linarith)
  have hlim : Filter.Tendsto (fun k : ℕ => 3 ^ L * (32 * √(1 - 2 * s) ^ k)) Filter.atTop
      (nhds (3 ^ L * (32 * 0))) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (Real.sqrt_nonneg _) hs1).const_mul 32).const_mul _
  rw [mul_zero, mul_zero] at hlim
  obtain ⟨k₀, hk₀⟩ := Filter.eventually_atTop.1 (hlim.eventually
    (gt_mem_nhds (show 0 < η / 3 by linarith)))
  refine ⟨k₀, 1 - 2 * s, by linarith, fun K hK hKs ρ hρ1 hρK hrρ => ?_⟩
  have hρ : ∀ i, (ρ i).PosSemidef := fun i => by
    obtain ⟨-, ρ', hρ', -, -, -, huniq, -⟩ := nonUnital_relax (hK i) fun h => by
      have h1 := hKs i
      rw [h, sub_self, hsNormSq_zero] at h1
      linarith
    rwa [huniq (ρ i) (hρ1 i) (hρK i)]
  choose W b hW hb0 hb1 hb hbρ using fun i => exists_conj_eq_biasState (hρ i) (hρ1 i)
  have hrb : ∀ i, min r 1 ≤ b i := fun i => (min_le_left r 1).trans
    (le_of_sq_le_sq ((hrρ i).trans_eq (hbρ i).symm) (hb0 i))
  have h2 := (coolBias_iterate_le_treeBias hr'.le hrb hb1).2.1
  refine ⟨fun i => ?_, hρ, W, b, hW, hb0, hb1, hb, fun k hk => ?_⟩
  · have h1 := hKs i
    rw [factor, center]
    linarith
  · have h1 : ((gates L).length + 1) * (3 ^ L * (η / 3 / c)) = η / 3 := by
      rw [← mul_assoc, ← hc]
      exact mul_div_cancel₀ _ hc0.ne'
    linarith [hk₀ k hk]

/-- **Preparations by waiting and cooling are as good as desired** (Gottesman, Section 15.4.3): for
every bias `r > 0` and every error `η > 0` there are a number `L` of levels of cooling and a
strength `δ₀ > 0` of the noise, and for every `s > 0` a number `k₀` of steps of waiting, with the
following property. Let the qubits `i` of the register have channels `K i` within `δ₀` of the
identity in diamond norm that move the maximally mixed state by at least `s` in the squared
Hilbert-Schmidt norm and fix states whose bias is at least `r`. Then there are bases `W i` such that
from `k₀` steps on the preparation by waiting and cooling is within `η` of the preparation of `|0⟩`,
whatever the state of the register was. -/
theorem exists_coolPrep_close {r η : ℝ} (hr : 0 < r) (hη : 0 < η) :
    ∃ (L : ℕ) (δ₀ : ℝ), 0 < δ₀ ∧ ∀ s : ℝ, 0 < s → ∃ k₀ : ℕ,
      ∀ K : CIdx L → KrausFamily (ZMod 2) (ZMod 2), (∀ i, (K i).IsTP) →
        (∀ i, diamondNorm ((K i).map - LinearMap.id) ≤ δ₀) →
        (∀ i, s ≤ hsNormSq ((K i).map half - half)) → ∀ ρ :
          CIdx L → QubitMat, (∀ i, (ρ i).trace = 1) →
        (∀ i, (K i).map (ρ i) = ρ i) → (∀ i, r ^ 2 ≤ 2 * hsNormSq (ρ i - half)) →
        ∃ W : CIdx L → QubitMat, (∀ i, (W i)ᴴ * W i = 1) ∧ ∀ k ≥ k₀, ∀ (α : Type) [Fintype α]
          [DecidableEq α] (In : KrausFamily α (Bits L)), In.IsTP →
          diamondNorm ((coolPrep K W k In).map - (discardPrep α (qubitKet 0)).map) ≤ η := by
  obtain ⟨L, δ₀, hδ₀, h⟩ := exists_cool_error_le hr hη
  refine ⟨L, δ₀, hδ₀, fun s hs => ?_⟩
  obtain ⟨k₀, μ, hμ1, h⟩ := h s hs
  refine ⟨k₀, fun K hK hδ hKs ρ hρ1 hρK hrρ => ?_⟩
  obtain ⟨hμ, hρ, W, b, hW, hb0, hb1, hb, hk⟩ := h K hK hKs ρ hρ1 hρK hrρ
  exact ⟨W, hW, fun k hkk α _ _ In hIn =>
    (diamondNorm_coolPrep_sub_le hK hδ hμ hμ1 hρ hρ1 hρK hW hb0 hb1 hb hIn k).trans (hk k hkk)⟩

end NonUnitalQubit
