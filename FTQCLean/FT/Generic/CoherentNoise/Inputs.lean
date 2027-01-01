/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.NoiseThresholds.TerminalThreshold
import FTQCLean.FT.Generic.CoherentNoise.Confined

/-!
# The outcome distribution from the inputs with a certain outcome

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 15.8.3, eqs.
(15.97)-(15.104).

The final state of computer and bath under a noise that does not depend on the input is linear in
the input. Let the input be a superposition `∑ o, c o • u o` of inputs `u o` on which every fault
run on a good fault path gives the outcome `o`. Then the good part of the final state is
`∑ o, c o • T (u o)`, where `T (u o)` is supported on the outcome `o` and has a norm close to one,
as the total final state from the input `u o` is normalized. So the outcome distribution is close to
`‖c o‖ ^ 2`: the bath gives no weight to one outcome over another. This needs no knowledge of the
state of the bath after the runs with different outcomes, which are read by the classical control.

## Main statements

* `QHam.statDist_outDistQ_le_of_inputs`: the statement on vectors.
* `QHam.statDist_le_of_dec_of_sum`: for one decoder for all inputs and families of fault-path
  operators with rates that depend on the location, if the good parts superpose.
* `QHam.statDist_le_of_inputs_of_dec`: for a family that is linear in the input.
* `Kit.statDist_le_of_inputs_of_hamModel`: for Hamiltonian noise.
-/

open Finset Matrix

namespace QHam

open QCoh CoherentTower

/-- **The outcome distribution from the inputs with a certain outcome** (Gottesman, eqs.
(15.97)-(15.104)). Let `Ψ v` be the final state from the input `v` and `T v` its good part, with
`‖Ψ v - T v‖ ≤ e`, for an input `v` and for the inputs `u o`, all final states being normalized. If
the good part from `v` is the superposition `∑ o, c o • T (u o)` and the good part from `u o` is
supported on the outcome `o`, then the outcome distribution from `v` is within `e (2 + 3 e)` of
`‖c o‖ ^ 2`. -/
theorem statDist_outDistQ_le_of_inputs {X Out : Type} [Fintype X] [Fintype Out] [DecidableEq Out]
    {E H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (read : X → Out) (T Ψ : E → StateSp X H) {e : ℝ} {u : Out → E}
    {c : Out → ℂ} (hc : ∑ o, ‖c o‖ ^ 2 = 1) {v : E} (hv : T v = ∑ o, c o • T (u o))
    (hΨ : ‖Ψ v‖ = 1)
    (hu : ∀ o, ‖Ψ (u o)‖ = 1) (he : ‖Ψ v - T v‖ ≤ e) (heu : ∀ o, ‖Ψ (u o) - T (u o)‖ ≤ e)
    (h0 : ∀ o p, read p ≠ o → T (u o) p = 0) :
    statDist (outDistQ read (Ψ v)) (fun o => ‖c o‖ ^ 2) ≤ e * (2 + 3 * e) := by
  have he0 : 0 ≤ e := (norm_nonneg _).trans he
  have hn : ∀ w, ‖Ψ w‖ = 1 → ‖Ψ w - T w‖ ≤ e → |‖T w‖ - 1| ≤ e := fun w h1 h2 => by
    have h := abs_norm_sub_norm_le (Ψ w) (T w)
    rw [h1, abs_sub_comm] at h
    exact h.trans h2
  -- the outcome distribution of the good part
  have hTv : ∀ p, T v p = c (read p) • T (u (read p)) p := fun p => by
    rw [hv, WithLp.ofLp_sum, Finset.sum_apply, sum_eq_single (read p) (fun o _ ho => ?_)
      fun h => absurd (mem_univ _) h]
    · rw [PiLp.smul_apply]
    · rw [PiLp.smul_apply, h0 o p ho.symm, smul_zero]
  have hG : ∀ o, outDistQ read (T v) o = ‖c o‖ ^ 2 * ‖T (u o)‖ ^ 2 := fun o => by
    rw [PiLp.norm_sq_eq_of_L2, mul_sum, outDistQ, sum_filter]
    refine sum_congr rfl fun p _ => ?_
    split_ifs with hp
    · rw [hTv, hp, norm_smul, mul_pow]
    · rw [h0 o p hp, norm_zero, zero_pow two_ne_zero, mul_zero]
  have hG1 : ∑ o, |outDistQ read (T v) o - ‖c o‖ ^ 2| ≤ e * (2 + e) := by
    calc ∑ o, |outDistQ read (T v) o - ‖c o‖ ^ 2| ≤ ∑ o, ‖c o‖ ^ 2 * (e * (2 + e)) := by
          refine sum_le_sum fun o _ => ?_
          rw [hG, ← mul_sub_one, abs_mul, abs_of_nonneg (by positivity)]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have h6 := abs_le.1 (hn _ (hu o) (heu o))
          have h7 : 0 ≤ ‖T (u o)‖ := norm_nonneg _
          rw [abs_le]
          constructor <;> nlinarith
      _ = e * (2 + e) := by rw [← sum_mul, hc, one_mul]
  -- the bad part changes the distribution little
  have hB := sum_abs_outDistQ_add_sub_le read (T v) (Ψ v - T v)
  rw [add_sub_cancel] at hB
  have hT1 := (abs_le.1 (hn _ hΨ he)).2
  have hB2 : ‖Ψ v - T v‖ * (2 * ‖T v‖ + ‖Ψ v - T v‖) ≤ e * (2 * (1 + e) + e) := by
    gcongr
    linarith
  unfold statDist
  calc 1 / 2 * ∑ o, |outDistQ read (Ψ v) o - ‖c o‖ ^ 2|
      ≤ 1 / 2 * ∑ o, (|outDistQ read (Ψ v) o - outDistQ read (T v) o| +
          |outDistQ read (T v) o - ‖c o‖ ^ 2|) := by
        gcongr with o
        exact abs_sub_le _ _ _
    _ ≤ 1 / 2 * (e * (2 * (1 + e) + e) + e * (2 + e)) := by
        rw [sum_add_distrib]
        gcongr
        exact hB.trans hB2
    _ ≤ e * (2 + 3 * e) := by nlinarith

open HilbertMB NonMarkovianModel

universe w

/-- **The outcome distribution for a simulation with a decoder, from the inputs with a certain
outcome** (Gottesman, eqs. (15.97)-(15.104)). For the inputs `ψ` let one decoder map the subspaces
`S ψ Φ` of the fault runs of a simulation to the subspaces `S₁ ψ (bad Φ)` of the fault runs of a
circuit. Let the sums over the fault paths with the same bad locations have the rates `ρ`, for which
the fault paths of the circuit outside `𝒢` have the total amplitude `e`. On the paths of `𝒢` let
the decoded final state from the input `v` be the superposition with the coefficients `c o` of those
from the inputs `u o`, and let the fault runs from the input `u o` give the outcome `o`. Then the
outcome distribution from the input `v` is within `e (2 + 3 e)` of `‖c o‖ ^ 2`. -/
theorem statDist_le_of_dec_of_sum {X Y L L₁ J Out : Type} [Fintype X] [DecidableEq X]
    [Fintype Y] [Fintype L] [Fintype L₁] [DecidableEq L₁]
    [Fintype J] [Fintype Out] [DecidableEq Out] {E : Type*}
    {S : E → Finset L → Submodule ℂ (X → ℂ)} {S₁ : E → Finset L₁ → Submodule ℂ (Y → ℂ)}
    {bad : Finset L → Finset L₁} {f : X → Out} {g : Y → Out} {Dec : (X → ℂ) →ₗ[ℂ] (Y × J → ℂ)}
    (hDec : ∀ ψ, IsSpanDecoder (S ψ) (S₁ ψ) bad f g J Dec)
    {H₀ H : Type w} [NormedAddCommGroup H₀] [NormedSpace ℂ H₀] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {Wt : E → Finset L → H₀ →L[ℂ] StateSp X H}
    (hW : ∀ ψ Φ h, Wt ψ Φ h ∈ tensSp H (S ψ Φ)) {ρ : L₁ → ℝ}
    (hq : ∀ ψ, IsLocallyBounded (fun Ω => ∑ Φ with bad Φ = Ω, Wt ψ Φ) ρ)
    {𝒢 : Set (Finset L₁)} {e : ℝ} (he : AmpLE.{w} 𝒢 ρ e) {u : Out → E} {c : Out → ℂ}
    (hc : ∑ o, ‖c o‖ ^ 2 = 1) {v : E} {h₀ : H₀}
    (hin : ∀ Φ, bad Φ ∈ 𝒢 → decI Dec (hDec v).isRec.1 (Wt v Φ h₀) =
      ∑ o, c o • decI Dec (hDec v).isRec.1 (Wt (u o) Φ h₀))
    (hG : ∀ o, ∀ Φ ∈ 𝒢, ∀ ξ ∈ S₁ (u o) Φ, ∀ p, g p ≠ o → ξ p = 0)
    (h1 : ‖h₀‖ ≤ 1) (hn : ∀ ψ, ‖(∑ Φ, Wt ψ Φ) h₀‖ = 1) :
    statDist (outDistQ f ((∑ Φ, Wt v Φ) h₀)) (fun o => ‖c o‖ ^ 2) ≤ e * (2 + 3 * e) := by
  classical
  have h0 := hDec v
  -- the good part and the bad part
  have hsplit : ∀ ψ, ‖decI Dec h0.isRec.1 ((∑ Φ, Wt ψ Φ) h₀) -
      decI Dec h0.isRec.1 ((∑ Φ with bad Φ ∈ 𝒢, Wt ψ Φ) h₀)‖ ≤ e := fun ψ => by
    have h2 : (∑ Φ, Wt ψ Φ) h₀ - (∑ Φ with bad Φ ∈ 𝒢, Wt ψ Φ) h₀ =
        (∑ Ω with Ω ∉ 𝒢, ∑ Φ with bad Φ = Ω, Wt ψ Φ) h₀ := by
      rw [← sum_filter_add_sum_filter_not univ (fun Φ => bad Φ ∈ 𝒢) (Wt ψ),
        _root_.add_apply, add_sub_cancel_left]
      refine congrArg (fun F : H₀ →L[ℂ] _ => F h₀) ?_
      rw [← sum_fiberwise_of_maps_to (s := univ.filter fun Φ => bad Φ ∉ 𝒢)
        (t := univ.filter fun Ω => Ω ∉ 𝒢) (g := bad) fun Φ hΦ => by simpa using hΦ]
      refine sum_congr rfl fun Ω hΩ => sum_congr ?_ fun _ _ => rfl
      rw [filter_filter]
      exact filter_congr fun Φ _ =>
        ⟨fun h => h.2, fun h => ⟨fun h' => (mem_filter.1 hΩ).2 (h ▸ h'), h⟩⟩
    have h3 := he _ _ (hq ψ)
    rw [← map_sub, LinearIsometry.norm_map, h2]
    refine (ContinuousLinearMap.le_opNorm _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) h1).trans ?_)
    convert h3
  have h := statDist_outDistQ_le_of_inputs g
    (fun ψ => decI Dec h0.isRec.1 ((∑ Φ with bad Φ ∈ 𝒢, Wt ψ Φ) h₀))
    (fun ψ => decI Dec h0.isRec.1 ((∑ Φ, Wt ψ Φ) h₀)) (u := u) hc (v := v) ?_
    ((LinearIsometry.norm_map _ _).trans (hn v))
    (fun o => (LinearIsometry.norm_map _ _).trans (hn (u o))) (hsplit v)
    (fun o => hsplit (u o)) fun o p hp => ?_
  · rwa [← funext (h0.outDistQ_sum_spanFam (fun Φ => Wt v Φ) h₀), h0.sum_spanFam]
  · simp only [_root_.sum_apply, map_sum, smul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun Φ hΦ => hin Φ (mem_filter.1 hΦ).2
  · rw [_root_.sum_apply, map_sum, WithLp.ofLp_sum, Finset.sum_apply]
    refine sum_eq_zero fun Φ hΦ => ?_
    have h2 := (hDec (u o)).decI_mem (hW (u o) Φ h₀)
    refine Submodule.span_induction (p := fun Ψ _ => Ψ p = 0) ?_ rfl
      (fun Ψ Ψ' _ _ h h' => by rw [PiLp.add_apply, h, h', add_zero])
      (fun c Ψ _ h => by rw [PiLp.smul_apply, h, smul_zero]) h2
    rintro _ ⟨ξ, hξ, h, rfl⟩
    rw [tensV_apply, hG o _ (mem_filter.1 hΦ).2 ξ hξ p hp, zero_smul]

/-- **The outcome distribution for a simulation with a decoder and a noise that is linear in the
input** (Gottesman, eqs. (15.97)-(15.104)): `QHam.statDist_le_of_dec_of_sum` for the normalized
inputs, the input `∑ o, c o • u o` and a family of fault-path operators that is linear in the
input. -/
theorem statDist_le_of_inputs_of_dec {X Y L L₁ J Out : Type} [Fintype X] [DecidableEq X]
    [Fintype Y] [Fintype L] [Fintype L₁] [DecidableEq L₁]
    [Fintype J] [Fintype Out] [DecidableEq Out] {E : Type*} [AddCommGroup E] [Module ℂ E]
    {U : E → Prop} {S : ∀ ψ, U ψ → Finset L → Submodule ℂ (X → ℂ)}
    {S₁ : ∀ ψ, U ψ → Finset L₁ → Submodule ℂ (Y → ℂ)} {bad : Finset L → Finset L₁} {f : X → Out}
    {g : Y → Out} {Dec : (X → ℂ) →ₗ[ℂ] (Y × J → ℂ)}
    (hDec : ∀ ψ hψ, IsSpanDecoder (S ψ hψ) (S₁ ψ hψ) bad f g J Dec)
    {H₀ H : Type w} [NormedAddCommGroup H₀] [NormedSpace ℂ H₀] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {Wt : Finset L → E →ₗ[ℂ] H₀ →L[ℂ] StateSp X H}
    (hW : ∀ ψ hψ Φ h, Wt Φ ψ h ∈ tensSp H (S ψ hψ Φ)) {ρ : L₁ → ℝ}
    (hq : ∀ ψ, U ψ → IsLocallyBounded (fun Ω => ∑ Φ with bad Φ = Ω, Wt Φ ψ) ρ)
    {𝒢 : Set (Finset L₁)} {e : ℝ} (he : AmpLE.{w} 𝒢 ρ e) {u : Out → E} (hu : ∀ o, U (u o))
    {c : Out → ℂ} (hc : ∑ o, ‖c o‖ ^ 2 = 1) {v : E} (hv : U v) (hin : v = ∑ o, c o • u o)
    (hG : ∀ o, ∀ Φ ∈ 𝒢, ∀ ξ ∈ S₁ (u o) (hu o) Φ, ∀ p, g p ≠ o → ξ p = 0)
    {h₀ : H₀} (h1 : ‖h₀‖ ≤ 1) (hn : ∀ ψ, U ψ → ‖(∑ Φ, Wt Φ ψ) h₀‖ = 1) :
    statDist (outDistQ f ((∑ Φ, Wt Φ v) h₀)) (fun o => ‖c o‖ ^ 2) ≤ e * (2 + 3 * e) := by
  subst hin
  exact statDist_le_of_dec_of_sum (E := {ψ // U ψ}) (S := fun ψ => S ψ.val ψ.property)
    (S₁ := fun ψ => S₁ ψ.val ψ.property) (fun ψ => hDec ψ.val ψ.property)
    (Wt := fun ψ Φ => Wt Φ ψ.val) (fun ψ => hW ψ.val ψ.property)
    (fun ψ => hq ψ.val ψ.property) he (u := fun o => ⟨u o, hu o⟩) hc (v := ⟨_, hv⟩)
    (fun Φ _ => by simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply])
    hG h1 fun ψ => hn ψ.val ψ.property

end QHam

namespace HilbertMB

open HilbertStrip Compile QHam QCoh CoherentTower NonMarkovianLevel NonMarkovianModel

namespace Kit

universe w

variable {Lb' Lb : Type} [Fintype Lb'] [DecidableEq Lb'] [Fintype Lb] [DecidableEq Lb]
  {A' : Alphabet Lb'} {A : Alphabet Lb} {Out : Type} [DecidableEq Out] [Fintype Out]

/-- **The outcome distribution for Hamiltonian noise and a simulation with a decoder, from the
inputs with a certain outcome** (Gottesman, Theorem 15.5, eqs. (15.97)-(15.104)): as
`QHam.statDist_le_of_inputs_of_dec`, for a Hamiltonian model of the simulation `s₁` with coupling
terms of norm at most `η`, at most `m` of them at each location, where the sums over the fault paths
with the same bad locations have the rates `ρ` for all families with the rate `m η`. -/
theorem statDist_le_of_inputs_of_hamModel {s : KSpec A' Out} {s₁ : KSpec A Out}
    {enc : ((s.B → Lb') → ℂ) →ₗ[ℂ] (s₁.B → Lb) → ℂ}
    (henc : ∀ ψ : (s.B → Lb') → ℂ, star ψ ⬝ᵥ ψ = 1 → star (enc ψ) ⬝ᵥ enc ψ = 1)
    (hin₁ : enc s.circ.input = s₁.circ.input)
    {bad : Finset (Fin (s₁.n + 2)) → Finset (Fin (s.n + 2))} {J : Type} [Fintype J]
    {Dec : (s₁.circ.Rec × (s₁.B → Lb) → ℂ) →ₗ[ℂ] ((s.circ.Rec × (s.B → Lb')) × J → ℂ)}
    (hDec : ∀ (ψ : (s.B → Lb') → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1),
      IsSpanDecoder (s₁.circ.withInput (enc ψ) (henc ψ hψ)).runSpan (s.circ.withInput ψ hψ).runSpan
        bad s₁.circ.readR s.circ.readR J Dec)
    {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {r : ℕ}
    (Mh : s₁.circ.HamModel H r) {η : ℝ} {m : ℕ}
    (hη : ∀ a, ∀ x ∈ Set.Icc (0 : ℝ) Mh.steps, ‖Mh.hSB a x‖ ≤ η)
    (hm : ∀ i, locCount Mh.cloc Mh.steps (some i) ≤ m) {ρ : Fin (s.n + 2) → ℝ}
    (hq : ∀ Wt : Finset (Fin (s₁.n + 2)) → H →L[ℂ] StateSp (s₁.circ.Rec × (s₁.B → Lb)) H,
      IsLocallyBounded Wt (fun _ => m * η) →
        IsLocallyBounded (fun Ω => ∑ Φ with bad Φ = Ω, Wt Φ) ρ)
    {𝒢 : Set (Finset (Fin (s.n + 2)))} {e : ℝ} (he : AmpLE.{w} 𝒢 ρ e)
    {u : Out → (s.B → Lb') → ℂ} (hu : ∀ o, star (u o) ⬝ᵥ u o = 1) {c : Out → ℂ}
    (hc : ∑ o, ‖c o‖ ^ 2 = 1) (hin : s.circ.input = ∑ o, c o • u o)
    (hG : ∀ o, ∀ Φ ∈ 𝒢, ∀ ξ ∈ (s.circ.withInput (u o) (hu o)).runSpan Φ,
      ∀ p, s.circ.readR p ≠ o → ξ p = 0) {h₀ : H} (h1 : ‖h₀‖ = 1) :
    statDist (outDistQ s₁.circ.readR (Mh.evolution (Mh.initI h₀))) (fun o => ‖c o‖ ^ 2) ≤
      e * (2 + 3 * e) := by
  have hf : ∀ (ψ : (s.B → Lb') → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1) Φ,
      (Mh.famL Φ ∘ₗ enc) ψ = (Mh.withInput (enc ψ) (henc ψ hψ)).fam Φ := fun ψ hψ Φ =>
    Mh.famL_eq Φ _ _
  have hfam := fun (ψ : (s.B → Lb') → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1) =>
    (Mh.withInput (enc ψ) (henc ψ hψ)).isSpanFamily_fam hη hm
  have h := statDist_le_of_inputs_of_dec (Y := s.circ.Rec × (s.B → Lb')) (g := s.circ.readR)
    (S₁ := fun ψ (hψ : star ψ ⬝ᵥ ψ = 1) => (s.circ.withInput ψ hψ).runSpan) hDec
    (Wt := fun Φ => Mh.famL Φ ∘ₗ enc)
    (fun ψ hψ => by simpa only [hf ψ hψ] using (hfam ψ hψ).mem)
    (fun ψ hψ => by simpa only [hf ψ hψ] using hq _ (hfam ψ hψ).bound) he hu hc
    s.circ.input_norm hin hG h1.le
    (fun ψ hψ => by
      simp only [hf ψ hψ]
      exact ((Mh.withInput _ (henc ψ hψ)).norm_sum_fam_apply h₀).trans h1)
  have e : (∑ Φ, (Mh.famL Φ ∘ₗ enc) s.circ.input) h₀ = Mh.evolution (Mh.initI h₀) := by
    rw [← Mh.sum_fam_apply]
    refine congrArg (fun F : H →L[ℂ] _ => F h₀) (sum_congr rfl fun Φ _ => ?_)
    rw [LinearMap.comp_apply, hin₁]
    exact Mh.famL_eq Φ _ s₁.circ.input_norm
  rwa [e] at h

end Kit

end HilbertMB
