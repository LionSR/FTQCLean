/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.KrausBridge
import FTQCLean.FT.MFUniversal.WireSpec
import FTQCLean.FT.Noise.MultilinearExpansion
import FTQCLean.FT.Tower.CoherentReduction
import FTQCLean.Quantum.Channel.DiamondNorm

/-!
# Circuits with classical wires under noise given by channels (Section 15.8.3)

Gottesman, Section 15.8.3 with Section 15.4.3: a noisy location is a channel `T_j` on the wires of
the location and their environments that is close in diamond norm to a channel `G_j` of a location
without fault. The noise need not be a mixture of fault paths: `T_j - G_j` is not positive. The
outcome distribution is multilinear in the channels, so the expansion into fault paths with the
amplitudes `‖T_j - G_j‖_◇` applies (`AmplitudeRep.norm_sub_le_of_multilinear`), and the outcome
distribution differs from the ideal one by at most the cost of the fault paths that change it
(`CohClose`).

## Main definitions

* `HilbertStrip.StripCircuit.chanOut`: the outcome distribution of a sequence of channels.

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

namespace HilbertStrip

namespace StripCircuit

variable {n : ℕ} {L Out : Type} [Fintype L] [DecidableEq L] (C : StripCircuit n L Out)
  {R : Type} [Fintype R] [DecidableEq R]

/-- **The state after the channels `T 0, …, T (n + 1)`** on the register and the environment, for
the initial state `env` of the environment. -/
noncomputable def chanState (env : Matrix R R ℂ) (T : Fin (n + 2) → KFam (L × R)) :
    Matrix (L × R) (L × R) ℂ :=
  (List.ofFn fun i : Fin (n + 2) => ((T i.rev).toKraus.map : Module.End ℂ _)).prod
    (vecMulVec C.input (star C.input) ⊗ₖ env)

/-- **The outcome distribution of the channels `T 0, …, T (n + 1)`** with a final readout of the
register. -/
noncomputable def chanOut [DecidableEq Out] (env : Matrix R R ℂ)
    (T : Fin (n + 2) → KFam (L × R)) : Out → ℝ :=
  C.readout (C.chanState env T)

/-- The state of a realization is the state after its channels. -/
theorem Realization.state_eq_chanState {F : Finset (Fin (n + 2))} (r : C.Realization R F) :
    r.state (n + 2) = C.chanState r.env r.loc := by
  have key : ∀ m, r.state m =
      (List.ofFn fun i : Fin m => ((r.locN i.rev).toKraus.map : Module.End ℂ _)).prod
        r.initState := by
    intro m
    induction m with
    | zero =>
      rw [List.ofFn_zero, List.prod_nil, one_apply_eq_self]
      change (KFam.one : KFam (L × R)).app r.initState = _
      rw [KFam.app_eq_map, KFam.toKraus_one, KrausFamily.map_single, conjTranspose_one,
        Matrix.one_mul, Matrix.mul_one]
    | succ m ih =>
      rw [r.state_succ, ih, List.ofFn_succ, List.prod_cons, mul_apply_eq_comp]
      simp only [Fin.rev_succ, Fin.val_castSucc, Fin.rev_zero, Fin.val_last]
      rfl
  rw [key, chanState]
  refine congrArg (fun l : List (Module.End ℂ (Matrix (L × R) (L × R) ℂ)) => l.prod _)
    (congrArg List.ofFn (funext fun i => ?_))
  rw [Realization.locN, dite_eq_left i.rev.isLt]

/-- The expectation of a function `s` of the outcome is a trace. -/
theorem sum_mul_readout [Fintype Out] [DecidableEq Out] (s : Out → ℝ)
    (ρ : Matrix (L × R) (L × R) ℂ) : ∑ o, s o * C.readout ρ o =
      ((diagonal fun p : L × R => (s (C.read p.1) : ℂ)) * ρ).trace.re := by
  have h1 : ((diagonal fun p : L × R => (s (C.read p.1) : ℂ)) * ρ).trace.re =
      ∑ x, s (C.read x) * ∑ e, (ρ (x, e) (x, e)).re := by
    rw [trace, Complex.re_sum, Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun e _ => ?_
    rw [diag_apply, diagonal_mul, Complex.re_ofReal_mul]
  rw [h1, ← sum_fiberwise univ C.read]
  refine sum_congr rfl fun o _ => ?_
  rw [readout, mul_sum]
  exact sum_congr rfl fun x hx => by rw [(mem_filter.1 hx).2]

end StripCircuit

end HilbertStrip

namespace HilbertMB

open HilbertStrip AmplitudeRep

variable {W : Type} [Fintype W] [DecidableEq W] {n : ℕ} {Out : Type} [Fintype Out]
  [DecidableEq Out]

open scoped Matrix.Norms.L2Operator in
/-- **The distance of the outcome distribution of a circuit under noise given by channels from the
ideal one** (Gottesman, Section 15.8.3): let every noisy location `T j` and every location `G j`
without fault act on the wires of the location and their environments, and let `T j` be within `ρ j`
of `G j` in diamond norm. If the fault paths that change the outcome distribution `τ` have the cost
`κ < 1` at the rates `ρ`, the outcome distribution of the noisy circuit is within `κ` of `τ`, for
every initial state of the environment. -/
theorem WSpec.sum_abs_chanOut_sub_le (Ws : WSpec W n Out) {Eb : Type} [Fintype Eb] [DecidableEq Eb]
    {env : Matrix (W → Eb) (W → Eb) ℂ} (henv : env.PosSemidef) (henv1 : env.trace = 1)
    {T G : Fin (n + 2) → KFam ((W → F2) × (W → Eb))} (hT : ∀ j, (T j).IsTP)
    (hG : ∀ j, (G j).IsTP) (hTl : ∀ j k, IsBlockLocal ((T j).op k) (Ws.supp j))
    (hGl : ∀ j k, IsBlockLocal ((G j).op k) (Ws.supp j))
    (hGi : ∀ j, KFam.CohIdealOn (Ws.kind j).fam (G j)) {ρ : Fin (n + 2) → ℝ}
    (hTG : ∀ j, diamondNorm ((T j).toKraus.map - (G j).toKraus.map) ≤ ρ j) {τ : Out → ℝ} {κ : ℝ}
    (hκ : CohClose Ws.noisy τ ρ κ) (hκ1 : κ < 1) :
    ∑ o, |Ws.circuit.shadow.chanOut env T o - τ o| ≤ κ := by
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
  have hreal : ∀ Φ, I Φ = 0 → ∀ Ψ ⊆ Φ, C.chanOut env (Ψ.piecewise T G) = τ := by
    intro Φ hΦ Ψ hΨ
    let s : C.Realization (W → Eb) univ :=
      { env := env
        env_psd := henv
        env_trace := henv1
        loc := Ψ.piecewise T G
        loc_tp := fun j => by
          by_cases hj : j ∈ Ψ
          · rw [piecewise_eq_of_mem _ _ _ hj]
            exact hT j
          · rw [piecewise_eq_of_notMem _ _ _ hj]
            exact hG j
        loc_ideal := fun j hj => absurd (mem_univ j) hj }
    have hid : ∀ j ∉ Φ, KFam.CohIdealOn (Ws.circuit.gate j) (s.loc j) := by
      intro j hj
      change KFam.CohIdealOn _ (Ψ.piecewise T G j)
      rw [piecewise_eq_of_notMem _ _ _ fun h => hj (hΨ h)]
      exact hGi j
    have hloc : ∀ j k, IsBlockLocal ((s.loc j).op k) (Ws.supp j) := by
      intro j
      change ∀ k : (Ψ.piecewise T G j).idx, IsBlockLocal ((Ψ.piecewise T G j).op k) _
      by_cases hj : j ∈ Ψ
      · rw [piecewise_eq_of_mem _ _ _ hj]
        exact hTl j
      · rw [piecewise_eq_of_notMem _ _ _ hj]
        exact hGl j
    let r : Ws.noisy.Real Φ :=
      ⟨⟨Eb, inferInstance, inferInstance⟩, ChCircuit.CohLocalRealization.ofShadow s hid hloc⟩
    have h1 : Ws.noisy.out r = C.readout (s.state (n + 2)) :=
      (ChCircuit.CohLocalRealization.toCohRealization
        (ChCircuit.CohLocalRealization.ofShadow s hid hloc)).out_eq_readout
    rw [← hτ r hΦ, h1, s.state_eq_chanState]
    rfl
  -- the expectation of a function of the outcome
  have key : ∀ s : Out → ℝ, (∀ o, |s o| ≤ 1) →
      |∑ o, s o * C.chanOut env T o - ∑ o, s o * τ o| ≤ κ := by
    intro s hs
    set ρ₀ : Matrix ((W → F2) × (W → Eb)) ((W → F2) × (W → Eb)) ℂ :=
      vecMulVec C.input (star C.input) ⊗ₖ env with hρ₀
    have hρ₀1 : rectangularTraceNorm ρ₀ = 1 := by
      have h1 := (posSemidef_vecMulVec_self_star C.input).kronecker henv
      rw [rectangularTraceNorm_eq_re_trace_of_posSemidef h1, trace_kronecker, henv1, mul_one,
        trace_vecMulVec, dotProduct_comm]
      exact (congrArg Complex.re C.input_norm).trans Complex.one_re
    set D : Matrix ((W → F2) × (W → Eb)) ((W → F2) × (W → Eb)) ℂ :=
      diagonal fun p => (s (C.read p.1) : ℂ) with hD
    have hD1 : ‖D‖ ≤ 1 := by
      rw [hD, l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
      exact fun p => by simpa using hs _
    let ev : Module.End ℂ (Matrix ((W → F2) × (W → Eb)) ((W → F2) × (W → Eb)) ℂ) →ₗ[ℝ] ℝ :=
      { toFun := fun Φ => (D * Φ ρ₀).trace.re
        map_add' := fun Φ Ψ => by
          rw [LinearMap.add_apply, Matrix.mul_add, trace_add, Complex.add_re]
        map_smul' := fun c Φ => by
          rw [LinearMap.smul_apply, Matrix.mul_smul, trace_smul, Complex.smul_re,
            RingHom.id_apply] }
    let Λ := ev.compMultilinearMap
      ((MultilinearMap.mkPiAlgebraFin ℝ (n + 2)
        (Module.End ℂ (Matrix ((W → F2) × (W → Eb)) ((W → F2) × (W → Eb)) ℂ))).domDomCongr
          Fin.revPerm)
    have hΛ : ∀ Φ, Λ Φ = (D * (List.ofFn fun i : Fin (n + 2) => Φ i.rev).prod ρ₀).trace.re :=
      fun _ => rfl
    have hΛ' : ∀ S : Fin (n + 2) → KFam ((W → F2) × (W → Eb)),
        Λ (fun j => (S j).toKraus.map) = ∑ o, s o * C.chanOut env S o := by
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
          fun j => (G j).toKraus.map) fun j => (T j).toKraus.map) i.rev).prod ρ₀)ᴴ D hD1
      rw [conjTranspose_conjTranspose, trace_mul_comm, rectangularTraceNorm_conjTranspose] at h2
      refine h2.trans ?_
      have h3 := rectangularTraceNorm_prod_le (Υ.piecewise ((fun j => (T j).toKraus.map) -
        fun j => (G j).toKraus.map) fun j => (T j).toKraus.map) (fun j => if j ∈ Υ then ρ j else 1)
        (fun j => by split_ifs; exacts [hρ j, zero_le_one]) (fun j Y => ?_) ρ₀
      · rwa [hρ₀1, mul_one, prod_ite_mem, univ_inter] at h3
      · refine (rectangularTraceNorm_map_le _ _).trans
          (mul_le_mul_of_nonneg_right ?_ (rectangularTraceNorm_nonneg _))
        split_ifs with hj
        · rw [piecewise_eq_of_mem _ _ _ hj]
          exact hTG j
        · rw [piecewise_eq_of_notMem _ _ _ hj]
          exact diamondNorm_map_le_one (hT j)
  have h1 := key (fun o => if 0 ≤ C.chanOut env T o - τ o then 1 else -1) fun o => by
    split_ifs <;> simp
  rw [← sum_sub_distrib] at h1
  refine le_trans (le_of_eq (sum_congr rfl fun o _ => ?_)) ((le_abs_self _).trans h1)
  rw [← mul_sub]
  split_ifs with h
  · rw [abs_of_nonneg h, one_mul]
  · rw [abs_of_neg (not_le.1 h), neg_one_mul]

end HilbertMB
