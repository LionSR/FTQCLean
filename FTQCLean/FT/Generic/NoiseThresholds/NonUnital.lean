/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.FreshAncillas.NonUnitalPreparation
import FTQCLean.FT.Generic.NoiseThresholds.IndependentVisible
import FTQCLean.FT.Generic.Stabilizer.Coherent

/-!
# The threshold theorem for non-unital noise without fresh ancillas

Gottesman, Section 15.4.3, states that fault-tolerant computation is possible without fresh ancillas
when every qubit is subject to a non-unital channel `K` in every time step: used qubits wait until
they are close to the fixed state of `K`, unitary gates cool them further, and the cooled qubits are
the ancillas. The source omits the analysis. This file gives it for the simulation of a circuit over
a finite gate set by the concatenation of any stabilizer code with a logical qubit and distance at
least `3`.

A location that is a gate, a measurement or a waiting step is followed by `K` on each of its qubits.
A location that prepares `|0⟩` replaces its qubit by the root of a register of `3 ^ L` qubits. The
register started in any state, which may contain the used qubit, waited for `w` time steps and
passed through the cooling circuit, `K` acting on each of its qubits in each of these steps
(`NonUnitalQubit.coolPrep`). A location that prepares the magic state does the same and applies one
more gate, with its noise. No qubit is supplied in a pure state.

For every `r > 0` there are a number of levels of cooling and a strength `δ₀ > 0` of the noise such
that the simulation works for every non-unital `K` within `δ₀` of the identity in diamond norm whose
fixed state has a Bloch vector of length at least `r`. As in the source, the threshold depends on
the fixed state, and the waiting time depends on `K`.

**Scope restriction (measurements, registers).** The gadgets of this file measure qubits, and the
classical computer is without error. Every preparation has its own register for the cooling, whose
state before the waiting is arbitrary and may depend on the used qubit, but not on the rest of the
computer. In the source the control is only unitary and the used qubits are cooled and used again.
That theorem, with a common pool of registers, is `StabKit.threshold_nonUnital_stabCode` of
`FTQCLean.FT.MeasurementFree.General.NonUnitalThreshold`.

The simulation runs in time steps with a wait location on every idle qubit
(`StabKit.prep_inTimeSteps`), those of the blocks that no gate of the simulated circuit touches
included. Every wait location is followed by `K`.

## Main definitions

* `SteaneKit.nonUnitalLoc`: the locations of the qubit alphabet under the noise.
* `StabKit.nonUnitalChans`, `StabKit.NonUnitalClose`: the noise on a circuit, and the statement that
  the simulation under this noise is close to a distribution.

## Main statements

* `SteaneKit.diamondNorm_nonUnitalLoc_sub_le`: every location is close to the ideal one.
* `StabKit.threshold_nonUnital_gateSet`: **the threshold theorem for non-unital noise with waiting
  and cooling.**

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.4.3.
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertMB

open DiamondKraus NonUnitalQubit IndependentNoise

namespace SteaneKit

open HilbertStrip MemEC MemTower BlockCode SteaneCh PauliFrame.ECCircuit

/-! ### The ideal locations as channels -/

section Vis

variable {k O Ov : Type} [Fintype k] [DecidableEq k] [Fintype O] [DecidableEq Ov] [Fintype Ov]

/-- The channel of an instrument into the system and the visible outcome is trace preserving. -/
theorem visFamily_isTP {J : O → Matrix k k ℂ} (vis : O → Ov) (hJ : ∑ b, (J b)ᴴ * J b = 1) :
    (visFamily J vis).IsTP := by
  refine Eq.trans (sum_congr rfl fun (b : O) _ => ?_) hJ
  ext x x'
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_eq_single (vis b) (fun v _ hv => ?_) fun h => absurd (mem_univ _) h]
  · simp only [visFamily, conjTranspose_apply, of_apply, ite_true]
  · simp only [visFamily, conjTranspose_apply, of_apply]
    rw [ite_eq_right hv, ite_eq_right hv, mul_zero]

/-- **Noise after a location** changes it by at most the noise on its qubits. -/
theorem diamondNorm_ampl_comp_sub_le {N : KrausFamily k k} {V : KrausFamily k (k × Ov)}
    (hV : V.IsTP) :
    diamondNorm (((N.ampl Ov).comp V).map - V.map) ≤ diamondNorm (N.map - LinearMap.id) := by
  have h : ((N.ampl Ov).comp V).map - V.map =
      blockExtLin (N.map - LinearMap.id) Ov ∘ₗ V.map := by
    refine LinearMap.ext fun X => ?_
    rw [LinearMap.sub_apply, KrausFamily.map_comp, KrausFamily.map_ampl, LinearMap.comp_apply,
      blockExtLin_apply]
    rfl
  rw [h]
  exact (diamondNorm_comp_le _ _).trans ((mul_le_of_le_one_right (diamondNorm_nonneg _)
    (diamondNorm_map_le_one hV)).trans (diamondNorm_blockExtLin_le _ _))

end Vis

/-- A qubit as the system of a location with one qubit and nothing visible. -/
def toLoc : KrausFamily F2 ((Fin 1 → F2) × Unit) :=
  KrausFamily.single (Matrix.of fun y x => if x = y.1 0 then 1 else 0)

theorem toLoc_isTP : toLoc.IsTP := by
  refine isTP_single ?_
  ext x x'
  rw [Matrix.mul_apply, Fintype.sum_prod_type, ← Equiv.sum_comp (Equiv.funUnique (Fin 1) F2).symm]
  simp only [conjTranspose_apply, of_apply, univ_unique, sum_singleton]
  have h : ∀ a : F2, star (if x = (Equiv.funUnique (Fin 1) F2).symm a 0 then (1 : ℂ) else 0) *
      (if x' = (Equiv.funUnique (Fin 1) F2).symm a 0 then 1 else 0) = if a = x then (if x' = x then
        1 else 0) else 0 := by
    intro a
    change star (if x = a then (1 : ℂ) else 0) * (if x' = a then 1 else 0) = _
    by_cases ha : x = a
    · subst ha
      simp
    · rw [ite_eq_right ha, ite_eq_right (Ne.symm ha), star_zero, zero_mul]
  rw [sum_congr rfl fun a _ => h a, sum_ite_eq' univ x, ite_eq_left (mem_univ x), Matrix.one_apply]
  exact if_congr eq_comm rfl rfl

/-- **The ideal preparation of `ψ`** as a location is the preparation of `ψ` in place of the
qubit. -/
theorem map_visFamily_prep {ψ : F2 → ℂ} {J : F2 → Matrix (Fin 1 → F2) (Fin 1 → F2) ℂ}
    (hJ : ∀ x, J x = place1 (0 : Fin 1) (Matrix.of fun a b => if b = x then ψ a else 0)) :
    (visFamily J fun _ => ()).map = toLoc.map ∘ₗ (discardPrep (Fin 1 → F2) ψ).map := by
  refine LinearMap.ext fun X => ?_
  rw [LinearMap.comp_apply, toLoc, KrausFamily.map_single, KrausFamily.map_apply,
    KrausFamily.map_apply, Matrix.mul_sum, Matrix.sum_mul]
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) F2).symm _ _ fun x => ?_
  have h : (visFamily J fun _ => ()).op x = (Matrix.of fun (y : (Fin 1 → F2) × Unit) (a : F2) =>
      if a = y.1 0 then (1 : ℂ) else 0) * (discardPrep (Fin 1 → F2) ψ).op ((Equiv.funUnique (Fin 1)
        F2).symm x) := by
    ext y x'
    rw [Matrix.mul_apply]
    simp only [visFamily, hJ, place1_prep, discardPrep, of_apply, ite_mul, one_mul, zero_mul,
      sum_ite_eq', mem_univ, ite_true]
  rw [h, conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- A gate after the preparation of a pure state. -/
theorem map_single_discardPrep {α : Type} [Fintype α] [DecidableEq α] (U : QubitMat) {ψ φ : F2 → ℂ}
    (h : U *ᵥ ψ = φ) : (KrausFamily.single U).map ∘ₗ (discardPrep α ψ).map =
      (discardPrep α φ).map := by
  refine LinearMap.ext fun X => ?_
  rw [LinearMap.comp_apply, map_discardPrep, map_discardPrep, map_smul, KrausFamily.map_single,
    mul_vecMulVec, vecMulVec_mul, ← h, star_mulVec]

/-- A gate that maps `|0⟩` to the magic state. -/
noncomputable def magicU : QubitMat :=
  Matrix.diagonal (fun a : F2 => if a = 0 then 1 else Complex.exp (Real.pi / 4 * Complex.I)) * hadM

theorem magicU_isometry : magicUᴴ * magicU = 1 := by
  have h : (Matrix.diagonal fun a : F2 =>
      if a = 0 then (1 : ℂ) else Complex.exp (Real.pi / 4 * Complex.I))ᴴ *
        (Matrix.diagonal fun a : F2 => if a = 0 then 1 else Complex.exp (Real.pi / 4 * Complex.I)) =
      1 := by
    rw [diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
    refine congrArg _ (funext fun a => ?_)
    rw [Pi.star_apply]
    split_ifs
    · rw [star_one, one_mul]
    · rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
        show ((Real.pi : ℂ) / 4 * Complex.I) = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I by
          push_cast; rfl,
        Complex.norm_exp_ofReal_mul_I, one_pow, Complex.ofReal_one]
  rw [magicU, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ hadM, h, Matrix.one_mul,
    hadM_unitary]

theorem magicU_mulVec : magicU *ᵥ qubitKet 0 = magicAmp := by
  funext a
  rw [mulVec, dotProduct, sum_eq_single 0 (fun b _ hb => by
    rw [qubitKet, ite_eq_right hb, mul_zero]) fun h => absurd (mem_univ _) h]
  rw [qubitKet, ite_eq_left rfl, mul_one, magicU, diagonal_mul]
  change _ * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * sgn (a * 0)) = _
  rw [mul_zero, sgn_zero, mul_one, mul_comm]
  rfl

/-! ### The noisy locations -/

variable {u : Prop}

/-- **The locations of the qubit alphabet under a noise `K` without fresh ancillas** (Gottesman,
Section 15.4.3): gates and measurements are followed by `K` on each of their qubits; `|0⟩` is
prepared by waiting and cooling, and the magic state from it by a gate followed by `K`. -/
noncomputable def nonUnitalLoc (K : KrausFamily F2 F2) {L : ℕ} (W : CIdx L → QubitMat) (k : ℕ) :
    ∀ σ : SSh u, σ.P → KrausFamily (Fin σ.ar → F2) (Bits L) →
      KrausFamily (Fin σ.ar → F2) ((Fin σ.ar → F2) × σ.Ov)
  | .prep, _, In => toLoc.comp (coolPrep (fun _ => K) W k In)
  | .inj _, _, In =>
      toLoc.comp (K.comp ((KrausFamily.single magicU).comp (coolPrep (fun _ => K) W k In)))
  | .had, p, _ =>
      ((KrausFamily.pi fun _ => K).ampl _).comp (visFamily (SSh.gate .had p) (SSh.vis _))
  | .cx, p, _ =>
      ((KrausFamily.pi fun _ => K).ampl _).comp (visFamily (SSh.gate .cx p) (SSh.vis _))
  | .measZ, p, _ =>
      ((KrausFamily.pi fun _ => K).ampl _).comp (visFamily (SSh.gate .measZ p) (SSh.vis _))
  | .measX, p, _ =>
      ((KrausFamily.pi fun _ => K).ampl _).comp (visFamily (SSh.gate .measX p) (SSh.vis _))
  | .pauli, p, _ =>
      ((KrausFamily.pi fun _ => K).ampl _).comp (visFamily (SSh.gate .pauli p) (SSh.vis _))
  | .phase, p, _ =>
      ((KrausFamily.pi fun _ => K).ampl _).comp (visFamily (SSh.gate .phase p) (SSh.vis _))

variable {K : KrausFamily F2 F2} {L k : ℕ} {W : CIdx L → QubitMat}

theorem isTP_visFamily_gate (σ : SSh u) (p : σ.P) : (visFamily (SSh.gate σ p) σ.vis).IsTP :=
  visFamily_isTP _ (SSh.gate_proj σ p).tp

theorem nonUnitalLoc_isTP (hK : K.IsTP) (hW : ∀ i, (W i)ᴴ * W i = 1) (σ : SSh u) (p : σ.P)
    {In : KrausFamily (Fin σ.ar → F2) (Bits L)} (hIn : In.IsTP) :
    (nonUnitalLoc K W k σ p In).IsTP := by
  have h := isTP_visFamily_gate σ p
  cases σ with
  | prep => exact toLoc_isTP.comp (coolPrep_isTP (fun _ => hK) hW hIn k)
  | inj _ => exact toLoc_isTP.comp (hK.comp ((isTP_single magicU_isometry).comp
      (coolPrep_isTP (fun _ => hK) hW hIn k)))
  | _ => exact ((KrausFamily.isTP_pi fun _ => hK).ampl _).comp h

/-- A preparation of a qubit as a location is as close to the ideal location as the preparation is
to the ideal one. -/
theorem diamondNorm_toLoc_comp_sub_le {ψ : F2 → ℂ} {J : F2 → Matrix (Fin 1 → F2) (Fin 1 → F2) ℂ}
    (hJ : ∀ x, J x = place1 (0 : Fin 1) (Matrix.of fun a b => if b = x then ψ a else 0))
    {P : KrausFamily (Fin 1 → F2) F2} {ε : ℝ}
    (h : diamondNorm (P.map - (discardPrep (Fin 1 → F2) ψ).map) ≤ ε) :
    diamondNorm ((toLoc.comp P).map - (visFamily J fun _ => ()).map) ≤ ε := by
  rw [map_visFamily_prep hJ, show (toLoc.comp P).map = toLoc.map ∘ₗ P.map from
    LinearMap.ext fun X => KrausFamily.map_comp _ _ X, ← LinearMap.comp_sub]
  exact (diamondNorm_comp_le _ _).trans ((mul_le_of_le_one_left (diamondNorm_nonneg _)
    (diamondNorm_map_le_one toLoc_isTP)).trans h)

/-- The magic state prepared by a noisy gate from an approximate `|0⟩`. -/
theorem diamondNorm_magic_sub_le {α : Type} [Fintype α] [DecidableEq α] {ε : ℝ}
    (hε : diamondNorm (K.map - LinearMap.id) ≤ ε) {P : KrausFamily α F2} (hP : P.IsTP)
    (h : diamondNorm (P.map - (discardPrep α (qubitKet 0)).map) ≤ ε) :
    diamondNorm ((K.comp ((KrausFamily.single magicU).comp P)).map -
      (discardPrep α magicAmp).map) ≤ 2 * ε := by
  have hU := diamondNorm_map_le_one (isTP_single magicU_isometry)
  have h1 : (K.comp ((KrausFamily.single magicU).comp P)).map - (discardPrep α magicAmp).map =
      (K.map - LinearMap.id) ∘ₗ (KrausFamily.single magicU).map ∘ₗ P.map +
        (KrausFamily.single magicU).map ∘ₗ (P.map - (discardPrep α (qubitKet 0)).map) := by
    rw [LinearMap.comp_sub, map_single_discardPrep magicU magicU_mulVec, LinearMap.sub_comp,
      LinearMap.id_comp, sub_add_sub_cancel]
    refine congrArg (· - _) (LinearMap.ext fun X => ?_)
    rw [KrausFamily.map_comp, KrausFamily.map_comp]
    rfl
  rw [h1, two_mul]
  refine (diamondNorm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (diamondNorm_comp_le _ _).trans ((mul_le_of_le_one_right (diamondNorm_nonneg _)
      ((diamondNorm_comp_le _ _).trans ((mul_le_mul hU (diamondNorm_map_le_one hP)
        (diamondNorm_nonneg _) zero_le_one).trans_eq (one_mul 1)))).trans hε)
  · exact (diamondNorm_comp_le _ _).trans ((mul_le_of_le_one_left (diamondNorm_nonneg _)
      hU).trans h)

/-- **Every location under the noise is close to the ideal one**, by the strength of the noise on
its qubits and the error of the preparation by waiting and cooling. -/
theorem diamondNorm_nonUnitalLoc_sub_le (hK : K.IsTP) (hW : ∀ i, (W i)ᴴ * W i = 1) {ε : ℝ}
    (hε : diamondNorm (K.map - LinearMap.id) ≤ ε) (σ : SSh u) (p : σ.P)
    {In : KrausFamily (Fin σ.ar → F2) (Bits L)} (hIn : In.IsTP)
    (h : diamondNorm ((coolPrep (fun _ => K) W k In).map - (discardPrep _ (qubitKet 0)).map) ≤ ε) :
    diamondNorm ((nonUnitalLoc K W k σ p In).map - (visFamily (SSh.gate σ p) σ.vis).map) ≤
      2 * ε := by
  have hε0 := (diamondNorm_nonneg _).trans hε
  -- the gates and measurements
  have h1 : ∀ {n : ℕ} {Ov : Type} [Fintype Ov] [DecidableEq Ov]
      {V : KrausFamily (Fin n → F2) ((Fin n → F2) × Ov)}, n ≤ 2 → V.IsTP →
      diamondNorm ((((KrausFamily.pi fun _ => K).ampl Ov).comp V).map - V.map) ≤ 2 * ε := by
    intro n Ov _ _ V hn hV
    refine (diamondNorm_ampl_comp_sub_le hV).trans ((diamondNorm_pi_sub_id_le fun _ => hK).trans ?_)
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_le_mul (by exact_mod_cast hn) hε (diamondNorm_nonneg _) two_pos.le
  have hv := isTP_visFamily_gate σ p
  cases σ with
  | prep =>
    refine diamondNorm_toLoc_comp_sub_le (ψ := qubitKet 0) (J := SSh.gate (u := u) .prep p)
      (fun x => ?_) (h.trans (by linarith))
    refine congrArg (place1 (0 : Fin 1)) (Matrix.ext fun a b => ?_)
    have hk := Matrix.single_zero_one_apply
    rw [hk]
    simp only [of_apply, qubitKet]
    by_cases ha : a = 0 <;> by_cases hb : b = x <;> simp [ha, hb]
  | inj hu =>
    exact diamondNorm_toLoc_comp_sub_le (ψ := magicAmp) (J := SSh.gate (.inj hu) p) (fun x => rfl)
      (diamondNorm_magic_sub_le hε (coolPrep_isTP (fun _ => hK) hW hIn k) h)
  | cx => exact h1 le_rfl hv
  | _ => exact h1 one_le_two hv

end SteaneKit

/-! ### The noise on a circuit and the threshold theorem -/

namespace StabKit

open HilbertStrip CMCircuit Kit KitMeas SteaneKit MemTower FProg MagicRealize QHam QCoh
  CoherentTower Compile DistillTower CDist

instance fintypeOvTowA (k : ℕ) (u : Prop) (σ : (towA k u 0).Sh) : Fintype ((towA k u 0).Ov σ) :=
  SSh.instFintypeOv (u := u) σ

instance decEqOvTowA (k : ℕ) (u : Prop) (σ : (towA k u 0).Sh) :
    DecidableEq ((towA k u 0).Ov σ) :=
  SSh.instDecEqOv (u := u) σ

section Chans

variable {k n : ℕ} {B M Out : Type} [Fintype B] [DecidableEq B] {u : Prop}
  {C : ACircuit (towA k u 0) n B M Out} {Lc : ℕ}

variable (C) in
/-- **The noise `K` on a circuit without fresh ancillas**: the location `i` waits for `w i m` steps
in its preparations, and `In i m` is the state of its register before. -/
noncomputable def nonUnitalChans (K : KrausFamily F2 F2) (W : CIdx Lc → QubitMat)
    (w : Fin (n + 2) → M → ℕ)
    (In : ∀ i : Fin (n + 2), M → KrausFamily (C.LocY i) (Bits Lc)) : C.Chans :=
  C.visChans fun i m =>
    nonUnitalLoc (u := u) K W (w i m) (C.prog.sh i) (C.prog.sel i m) (In i m)

theorem nonUnitalChans_isTP {K : KrausFamily F2 F2} (hK : K.IsTP) {W : CIdx Lc → QubitMat}
    (hW : ∀ i, (W i)ᴴ * W i = 1)
    (w : Fin (n + 2) → M → ℕ) {In : ∀ i : Fin (n + 2), M → KrausFamily (C.LocY i) (Bits Lc)}
    (hIn : ∀ i m, (In i m).IsTP) (i : Fin (n + 2)) (m : M) :
    (nonUnitalChans C K W w In i m).IsTP :=
  ACircuit.visChans_isTP (fun i m => nonUnitalLoc_isTP (u := u) hK hW (C.prog.sh i) (C.prog.sel i m)
    (hIn i m)) i m

end Chans

variable {ι : Type} [Fintype ι] [DecidableEq ι] {S : StabCode ι} {t : ℕ} {κ : Type} [Fintype κ]
  [DecidableEq κ]

/-- **The outcome distributions under the noise `K` without fresh ancillas are within `ε` of `τ`**:
for the simulation of the program with the preparation of its qubits, every pure initial state `ψ`
of the physical qubits, all states of the registers of the preparations and all waiting times of at
least `k₀` steps. -/
def NonUnitalClose (hk : 0 < S.numLogical) (t : ℕ) (gl : List (RGate κ)) (r L : ℕ) {V : Type}
    [Fintype V] [DecidableEq V] (e : (magicSpec gl r).B ↪ V × Lam S.numLogical L)
    {K : KrausFamily F2 F2} (hK : K.IsTP) {Lc : ℕ} {W : CIdx Lc → QubitMat}
    (hW : ∀ i, (W i)ᴴ * W i = 1) (k₀ : ℕ)
    (τ : (κ → F2) → ℝ) (ε : ℝ) : Prop :=
  ∀ (ψ : ((levSeq (towK hk t True) (L + 1) (waitPlace (prepSpec gl r) e)).B →
      TowLb S.numLogical 0) → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1)
    (w : Fin ((levSeq (towK hk t True) (L + 1) (waitPlace (prepSpec gl r) e)).n + 2) →
      (levSeq (towK hk t True) (L + 1) (waitPlace (prepSpec gl r) e)).M → ℕ)
    (In : ∀ i, _ → KrausFamily (((levSeq (towK hk t True) (L + 1)
      (waitPlace (prepSpec gl r) e)).circ.withInput ψ hψ).LocY i) (Bits Lc))
    (hIn : ∀ i m, (In i m).IsTP), (∀ i m, k₀ ≤ w i m) →
      statDist (ACircuit.noisy _ (nonUnitalChans_isTP (C := (levSeq (towK hk t True) (L + 1)
        (waitPlace (prepSpec gl r) e)).circ.withInput ψ hψ) hK hW w hIn)).out τ ≤ ε

/-- **The threshold theorem for non-unital noise without fresh ancillas** (Gottesman, Section
15.4.3). Let `S` be a stabilizer code with a logical qubit and distance at least `2 t + 1`, `t ≥ 1`.
For every `r₀ > 0` there are a number `Lc` of levels of cooling and a strength `δ₀ > 0` of the noise
with the following property. Let `K` be a non-unital channel on a qubit within `δ₀` of the identity
in diamond norm, whose fixed state has a Bloch vector of length at least `r₀`. There are bases `W`
and a waiting time `k₀` such that for every finite family of unitary gates, every circuit `c` of
gates of the family and every `ε > 0` the simulation of `c` with enough levels of concatenation, in
which every location is followed by `K` on its qubits and all ancillas are used qubits that waited
for at least `k₀` steps and were cooled by noisy gates, has an outcome distribution within `ε` of
the measurement distribution of `c` on `|0…0⟩`. -/
theorem threshold_nonUnital_gateSet (hk : 0 < S.numLogical) (hd : S.DistGE (2 * t + 1))
    (ht : 1 ≤ t) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ (Lc : ℕ) (δ₀ : ℝ), 0 < δ₀ ∧ ∀ (K : KrausFamily F2 F2) (hK : K.IsTP), K.map half ≠ half →
      diamondNorm (K.map - LinearMap.id) ≤ δ₀ → ∀ ρ : QubitMat, ρ.trace = 1 → K.map ρ = ρ →
      r₀ ^ 2 ≤ 2 * FreshAncilla.hsNormSq (ρ - half) →
      ∃ (W : CIdx Lc → QubitMat) (hW : ∀ i, (W i)ᴴ * W i = 1) (k₀ : ℕ),
        ∀ {G : Type} [Finite G] {θ : G → Type} [∀ g, Fintype (θ g)] [∀ g, DecidableEq (θ g)]
        [∀ g, Nonempty (θ g)] (U : ∀ g, Matrix.unitaryGroup (θ g → F2) ℂ)
        (c : List (Σ g, θ g ↪ κ)) {ε : ℝ}, 0 < ε →
        ∃ (gl : List (RGate κ)) (r L₀ : ℕ), ∀ L ≥ L₀, ∀ (V : Type) [Fintype V] [DecidableEq V]
          (e : (magicSpec gl r).B ↪ V × Lam S.numLogical L), (magicSpec gl r).Alone e isInj →
            NonUnitalClose hk t gl r L e hK hW k₀ (gateSetLaw U c) ε := by
  set q := towThreshold S t with hq
  have hq0 : 0 < q := towThreshold_pos hk t
  obtain ⟨Lc, δ₁, hδ₁, hcool⟩ := exists_coolPrep_close hr₀ (show 0 < q ^ 2 / 8 by positivity)
  refine ⟨Lc, min δ₁ (q ^ 2 / 8), lt_min hδ₁ (by positivity), fun K hK hnon hδ ρ hρ1 hρK hr => ?_⟩
  have hs : 0 < FreshAncilla.hsNormSq (K.map half - half) :=
    (FreshAncilla.hsNormSq_nonneg _).lt_of_ne' fun h =>
      hnon (sub_eq_zero.1 (NonUnital.eq_zero_of_hsNormSq_eq_zero h))
  obtain ⟨k₀, hcool⟩ := hcool _ hs
  obtain ⟨W, hW, hP⟩ := hcool (fun _ => K) (fun _ => hK) (fun _ => hδ.trans (min_le_left _ _))
    (fun _ => le_rfl) (fun _ => ρ) (fun _ => hρ1) (fun _ => hρK) fun _ => hr
  refine ⟨W, hW, k₀, fun {G} _ {θ} _ _ _ U c {ε} hε => ?_⟩
  obtain ⟨gl, r, L₀, h⟩ := threshold_prep_gateSet.{0} hk hd ht hq0.le le_rfl U c hε
  -- every location has a record close to the ideal one
  have hloc : ∀ (σ : SSh True) (p : σ.P) (In : KrausFamily (Fin σ.ar → F2) (Bits Lc)) (k : ℕ),
      In.IsTP → k₀ ≤ k → ∃ T : KrausFamily (Fin σ.ar → F2) ((Fin σ.ar → F2) × σ.O), T.IsTP ∧
        AmpClose T (SSh.gate σ p) q ∧ ∀ v X,
          ∑ a, ∑ o with σ.vis o = v, outcomeOp T a o * X * (outcomeOp T a o)ᴴ =
            ∑ a, outcomeOp (nonUnitalLoc K W k σ p In) a v * X *
              (outcomeOp (nonUnitalLoc K W k σ p In) a v)ᴴ := by
    intro σ p In k hIn hw
    refine exists_recorded σ p (nonUnitalLoc_isTP hK hW σ p hIn) ?_
    have hcard : Fintype.card (Fin σ.ar → F2) ≤ 4 := by
      rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]
      exact (Nat.pow_le_pow_right two_pos (ar_le_two σ)).trans_eq (by norm_num)
    refine (mul_le_mul (Nat.cast_le.2 hcard) (diamondNorm_nonUnitalLoc_sub_le hK hW
      (hδ.trans (min_le_right _ _)) σ p hIn (hP k hw _ _ hIn)) (diamondNorm_nonneg _)
        (Nat.cast_nonneg _)).trans_eq ?_
    rw [Nat.cast_ofNat]
    ring
  refine ⟨gl, r, L₀, fun L hL V _ _ e he ψ hψ w In hIn hw => ?_⟩
  have hcut := prepCut_le hk t gl r L e
  exact ((h L hL V e he).withInput ψ hψ).statDist_visChans hcut hq0.le (fun i m =>
    nonUnitalLoc_isTP (u := True) hK hW _ _ (hIn i m)) fun i m =>
      hloc _ _ (In i m) (w i m) (hIn i m) (hw i m)

end StabKit

end HilbertMB
