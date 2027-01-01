/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MeasurementFree.Universal.Wires.InitialState
import FTQCLean.FT.Noise.Models.MultilinearExpansion
import FTQCLean.Quantum.Channel.Diamond.DiamondNorm

/-!
# Circuits with classical wires under noise given by channels (Section 15.8.3)

Gottesman, Section 15.8.3 with Section 15.4.3: a noisy location is a channel `T_j` on the wires of
the location and their environments that is close in diamond norm to a channel `G_j` of a location
without fault. The noise need not be a mixture of fault paths: `T_j - G_j` is not positive. The
outcome distribution is multilinear in the channels, so the expansion into fault paths with the
amplitudes `‖T_j - G_j‖_◇` applies (`AmplitudeRep.norm_sub_le_of_multilinear`), and the outcome
distribution differs from the ideal one by at most the cost of the fault paths that change it
(`CohClose`).

The initial state is an arbitrary joint state of the wires and their environments: the faults at the
first locations of the wires do not change the outcome distribution of a circuit that prepares its
own input (`HilbertMB.WSpec.chanOut_eq_of_isInitial`).

## Main statements

* `HilbertMB.WSpec.sum_abs_chanOut_sub_le`: **the distance of the outcome distribution of the noisy
  circuit from the ideal one**.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Sections 15.3.1, 15.4.3, 15.8.3 (Lemma 15.6, eqs. (15.41)–(15.42)).
-/

open Finset Matrix IndependentNoise
open scoped Kronecker ComplexOrder

/-! ### Sequences of linear maps -/

section Prod

variable {X : Type} [Fintype X] [DecidableEq X]

/-- **The maps `Φ 0, …, Φ (N - 1)` one after the other** increase the trace norm at most by the
product of their factors. -/
theorem Matrix.rectangularTraceNorm_prod_le : ∀ {N : ℕ} (Φ : Fin N → Module.End ℂ (Matrix X X ℂ))
    (c : Fin N → ℝ), (∀ i, 0 ≤ c i) →
    (∀ i Y, rectangularTraceNorm (Φ i Y) ≤ c i * rectangularTraceNorm Y) → ∀ Y,
      rectangularTraceNorm ((List.ofFn fun i => Φ i.rev).prod Y) ≤
        (∏ i, c i) * rectangularTraceNorm Y
  | 0, _, _, _, _, Y => by simp
  | N + 1, Φ, c, hc, h, Y => by
    have ih := Matrix.rectangularTraceNorm_prod_le (fun i : Fin N => Φ i.castSucc)
      (fun i => c i.castSucc) (fun i => hc _) (fun i => h _) Y
    rw [List.ofFn_succ, List.prod_cons, mul_apply_eq_comp, Fin.rev_zero, Fin.prod_univ_castSucc]
    simp only [Fin.rev_succ]
    calc _ ≤ c (Fin.last N) * _ := h _ _
      _ ≤ c (Fin.last N) * _ := mul_le_mul_of_nonneg_left ih (hc _)
      _ = _ := by ring

end Prod

namespace HilbertMB

open HilbertStrip AmplitudeRep

variable {W : Type} [Fintype W] [DecidableEq W] {n : ℕ} {Out : Type} [Fintype Out]
  [DecidableEq Out]

open scoped Matrix.Norms.L2Operator in
/-- **The distance of the outcome distribution of a circuit under noise given by channels from the
ideal one** (Gottesman, Section 15.8.3): let every noisy location `T j` and every location `G j`
outside an initial set `J` of locations without fault act on the wires of the location and their
environments, and let `T j` be within `ρ j` of `G j` in diamond norm. If the fault paths that change
the outcome distribution `τ` have the cost `κ < 1` at the rates `ρ`, with any faults at the
locations of `J`, the outcome distribution of the noisy circuit is within `κ` of `τ`, for every
joint initial state `σ` of the wires and their environments. -/
theorem WSpec.sum_abs_chanOut_sub_le (Ws : WSpec W n Out) {J : Finset (Fin (n + 2))}
    (hJ : Ws.IsInitial J) {Eb : Type} [Fintype Eb] [DecidableEq Eb]
    {σ : Matrix ((W → F2) × (W → Eb)) ((W → F2) × (W → Eb)) ℂ} (hσ : σ.PosSemidef)
    (hσ1 : σ.trace = 1) {T G : Fin (n + 2) → KFam ((W → F2) × (W → Eb))} (hT : ∀ j, (T j).IsTP)
    (hG : ∀ j, (G j).IsTP) (hTl : ∀ j k, IsBlockLocal ((T j).op k) (Ws.supp j))
    (hGl : ∀ j k, IsBlockLocal ((G j).op k) (Ws.supp j))
    (hGi : ∀ j ∉ J, KFam.CohIdealOn (Ws.kind j).fam (G j)) {ρ : Fin (n + 2) → ℝ}
    (hTG : ∀ j, diamondNorm ((T j).toKraus.map - (G j).toKraus.map) ≤ ρ j) {τ : Out → ℝ} {κ : ℝ}
    (hκ : CohClose Ws.noisy J τ ρ κ) (hκ1 : κ < 1) :
    ∑ o, |Ws.circuit.shadow.chanOut σ T o - τ o| ≤ κ := by
  classical
  obtain ⟨I, hI, hτ, hc⟩ := hκ
  have hρ : ∀ j, 0 ≤ ρ j := fun j => (diamondNorm_nonneg _).trans (hTG j)
  have h0 : I ∅ = 0 := by
    refine (hI ∅).resolve_right fun h => ?_
    obtain ⟨a, -, ha, hκa⟩ := hc
    have h1 : a ∅ = 1 := by
      have := ha ∅
      rwa [powerset_empty, sum_singleton, h, eq_comm] at this
    have h2 := single_le_sum (f := fun Υ => |a Υ| * ∏ l ∈ Υ, ρ l)
      (fun Υ _ => mul_nonneg (abs_nonneg _) (prod_nonneg fun l _ => hρ l)) (mem_univ ∅)
    simp only [h1, abs_one, prod_empty, mul_one] at h2
    linarith
  set C := Ws.circuit.shadow with hC
  -- the fault paths that do not change the outcome distribution
  have hreal : ∀ Φ, I Φ = 0 → ∀ Ψ ⊆ Φ, C.chanOut σ (Ψ.piecewise T G) = τ := by
    intro Φ hΦ Ψ hΨ
    refine Ws.chanOut_eq_of_isInitial hJ (Φ := Φ) (fun r => hτ r (Φ' := Φ) ?_ hΦ) (fun j => ?_)
      (fun j => ?_) (fun j hj => ?_) hσ hσ1
    · ext j
      by_cases hj : j ∈ J <;> simp [hj]
    · by_cases hj : j ∈ Ψ
      · rw [piecewise_eq_of_mem _ _ _ hj]
        exact hT j
      · rw [piecewise_eq_of_notMem _ _ _ hj]
        exact hG j
    · by_cases hj : j ∈ Ψ
      · rw [piecewise_eq_of_mem _ _ _ hj]
        exact hTl j
      · rw [piecewise_eq_of_notMem _ _ _ hj]
        exact hGl j
    · rw [piecewise_eq_of_notMem _ _ _ fun h => hj (mem_union_left _ (hΨ h))]
      exact hGi j fun h => hj (mem_union_right _ h)
  -- the expectation of a function of the outcome
  have key : ∀ s : Out → ℝ, (∀ o, |s o| ≤ 1) →
      |∑ o, s o * C.chanOut σ T o - ∑ o, s o * τ o| ≤ κ := by
    intro s hs
    have hσ2 : rectangularTraceNorm σ = 1 := by
      rw [rectangularTraceNorm_eq_re_trace_of_posSemidef hσ, hσ1, Complex.one_re]
    set D : Matrix ((W → F2) × (W → Eb)) ((W → F2) × (W → Eb)) ℂ :=
      diagonal fun p => (s (C.read p.1) : ℂ) with hD
    have hD1 : ‖D‖ ≤ 1 := by
      rw [hD, l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
      exact fun p => by simpa using hs _
    let ev : Module.End ℂ (Matrix ((W → F2) × (W → Eb)) ((W → F2) × (W → Eb)) ℂ) →ₗ[ℝ] ℝ :=
      { toFun := fun Φ => (D * Φ σ).trace.re
        map_add' := fun Φ Ψ => by
          rw [LinearMap.add_apply, Matrix.mul_add, trace_add, Complex.add_re]
        map_smul' := fun c Φ => by
          rw [LinearMap.smul_apply, Matrix.mul_smul, trace_smul, Complex.smul_re,
            RingHom.id_apply] }
    let Λ := ev.compMultilinearMap
      ((MultilinearMap.mkPiAlgebraFin ℝ (n + 2)
        (Module.End ℂ (Matrix ((W → F2) × (W → Eb)) ((W → F2) × (W → Eb)) ℂ))).domDomCongr
          Fin.revPerm)
    have hΛ : ∀ Φ, Λ Φ = (D * (List.ofFn fun i : Fin (n + 2) => Φ i.rev).prod σ).trace.re :=
      fun _ => rfl
    have hΛ' : ∀ S : Fin (n + 2) → KFam ((W → F2) × (W → Eb)),
        Λ (fun j => (S j).toKraus.map) = ∑ o, s o * C.chanOut σ S o := by
      intro S
      rw [hΛ]
      exact (C.sum_mul_readout s _).symm
    have hpw : ∀ Ψ : Finset (Fin (n + 2)), (Ψ.piecewise (fun j => (T j).toKraus.map)
        fun j => (G j).toKraus.map) = fun j => ((Ψ.piecewise T G) j).toKraus.map := by
      intro Ψ
      funext j
      by_cases hj : j ∈ Ψ
      · rw [piecewise_eq_of_mem _ _ _ hj, piecewise_eq_of_mem _ _ _ hj]
      · rw [piecewise_eq_of_notMem _ _ _ hj, piecewise_eq_of_notMem _ _ _ hj]
    have h1 := norm_sub_le_of_multilinear Λ (fun j => (T j).toKraus.map)
      (fun j => (G j).toKraus.map) (τ := ∑ o, s o * τ o) hI h0 (fun Φ hΦ Ψ hΨ => ?_)
      (fun Υ => ?_) hc
    · rwa [hΛ', Real.norm_eq_abs] at h1
    · rw [hpw, hΛ', hreal Φ hΦ Ψ hΨ]
    · rw [hΛ, Real.norm_eq_abs]
      refine (Complex.abs_re_le_norm _).trans ?_
      have h2 := norm_trace_conjTranspose_mul_le_rectangularTraceNorm
        ((List.ofFn fun i : Fin (n + 2) => (Υ.piecewise ((fun j => (T j).toKraus.map) -
          fun j => (G j).toKraus.map) fun j => (T j).toKraus.map) i.rev).prod σ)ᴴ D hD1
      rw [conjTranspose_conjTranspose, trace_mul_comm, rectangularTraceNorm_conjTranspose] at h2
      refine h2.trans ?_
      have h3 := rectangularTraceNorm_prod_le (Υ.piecewise ((fun j => (T j).toKraus.map) -
        fun j => (G j).toKraus.map) fun j => (T j).toKraus.map) (fun j => if j ∈ Υ then ρ j else 1)
        (fun j => by split_ifs; exacts [hρ j, zero_le_one]) (fun j Y => ?_) σ
      · rwa [hσ2, mul_one, prod_ite_mem, univ_inter] at h3
      · refine (rectangularTraceNorm_map_le _ _).trans
          (mul_le_mul_of_nonneg_right ?_ (rectangularTraceNorm_nonneg _))
        split_ifs with hj
        · rw [piecewise_eq_of_mem _ _ _ hj]
          exact hTG j
        · rw [piecewise_eq_of_notMem _ _ _ hj]
          exact diamondNorm_map_le_one (hT j)
  have h1 := key (fun o => if 0 ≤ C.chanOut σ T o - τ o then 1 else -1) fun o => by
    split_ifs <;> simp
  rw [← sum_sub_distrib] at h1
  refine le_trans (le_of_eq (sum_congr rfl fun o _ => ?_)) ((le_abs_self _).trans h1)
  rw [← mul_sub]
  split_ifs with h
  · rw [abs_of_nonneg h, one_mul]
  · rw [abs_of_neg (not_le.1 h), neg_one_mul]

end HilbertMB
