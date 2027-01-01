/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Coherent.PrefixRuns
import FTQCLean.FT.Hamiltonian.MagicTower.DistanceSupport
import FTQCLean.FT.Hamiltonian.Coherent.Levels157Decoder

/-!
# Lemma 15.7 iterated: families of fault-path operators

Lemma 15.7 passes from the fault-path operators of a simulation to the operators `W'` of the
simulated circuit. To iterate it, the hypothesis has to be one that `W'` satisfies again, not that
the operators come from a Hamiltonian. This file states the lemma for such a class:
`QHam.IsFaultFamily D W p` says that `W Φ`, for every fault path `Φ` of `D`, maps the initial
states of the bath to combinations of fault runs of `D` on `Φ` with a bath (the ideal operation
outside `Φ`, eqs. (15.59) and (15.60)), and that the sum of the `W Φ` over `Φ ⊇ S` has norm at
most `p ^ |S|` (eq. (15.61)). The decoder of `QHam.exists_levelDecoder` or of
`QHam.exists_towerDecoder` maps such a family for the simulation to such a family for the simulated
circuit; the new bath is the old one together with the junk of the decoder. The total operator of
the new family is the decoded total operator, from every initial state its value has the same norm
and the same outcome distribution as before.

## Main definitions

* `QHam.IsFaultFamily`: a locally bounded family of fault-path operators of a circuit.
* `QHam.decI`: a decoder as an isometry of the states with a bath, the junk becoming a part of the
  bath.
* `QHam.decFam`: the decoded family (eq. (15.67)).

## Main statements

* `QHam.IsCircuitDecoder.sum_decFam`, `QHam.IsCircuitDecoder.norm_sum_decFam`,
  `QHam.IsCircuitDecoder.outDistQ_sum_decFam`: the total operator of the decoded family.
* `QHam.IsFaultFamily.level`: **Lemma 15.7 in the form that is iterated**: a family of rate `p` for
  the simulation of `E` is decoded to a family of rate `QHam.levelRateW p ≤ c p ^ 2` for `E`.
* `QHam.IsFaultFamily.tower`: **`k` levels at once, by one decoder**: the rate is
  `p_k / p_T = (p / p_T) ^ (2 ^ k)`, `p_T = 1 / c` (eq. (15.96)).
* `QHam.decFam_decFam_apply`: decoding level by level is decoding by the composite decoder.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Lemma 15.7 (p. 312), eqs. (15.59)-(15.67), and its iteration, eqs. (15.91)-(15.96).
-/

open Finset

namespace QHam

open QCoh CSSTower HTower STower CoherentTower NonMarkovianModel NonMarkovianLimit

variable {Out : Type}

/-! ### A decoder on states with a bath, the junk in the bath -/

section Decode

variable {X Y J : Type} [Fintype X] [DecidableEq X] [Fintype Y] [Fintype J]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A linear map from amplitude vectors to amplitude vectors with junk, on states with a bath; the
junk becomes a part of the bath. -/
noncomputable def decH (D : (X → ℂ) →ₗ[ℂ] (Y × J → ℂ)) (Ψ : StateSp X H) :
    StateSp Y (StateSp J H) :=
  WithLp.toLp 2 fun y => WithLp.toLp 2 fun j => liftH D Ψ (y, j)

omit [Fintype Y] in
theorem decH_apply (D : (X → ℂ) →ₗ[ℂ] (Y × J → ℂ)) (Ψ : StateSp X H) (y : Y) (j : J) :
    decH D Ψ y j = liftH D Ψ (y, j) :=
  rfl

/-- `QHam.decH` has the norm of the lift. -/
theorem norm_decH (D : (X → ℂ) →ₗ[ℂ] (Y × J → ℂ))
    (hD : ∀ ξ ξ' : X → ℂ, ∑ q, star (D ξ q) * D ξ' q = ∑ p, star (ξ p) * ξ' p)
    (Ψ : StateSp X H) : ‖decH D Ψ‖ = ‖Ψ‖ := by
  have h : ‖decH D Ψ‖ ^ 2 = ‖liftH D Ψ‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
    exact sum_congr rfl fun y _ => PiLp.norm_sq_eq_of_L2 _ _
  rw [← norm_liftH D hD Ψ]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

/-- **An isometric decoder as an isometry of the states with a bath**, from the bath `H` to the
bath with the junk. -/
noncomputable def decI (D : (X → ℂ) →ₗ[ℂ] (Y × J → ℂ))
    (hD : ∀ ξ ξ' : X → ℂ, ∑ q, star (D ξ q) * D ξ' q = ∑ p, star (ξ p) * ξ' p) :
    StateSp X H →ₗᵢ[ℂ] StateSp Y (StateSp J H) where
  toFun := decH D
  map_add' Ψ Ψ' := by
    ext y j
    exact congrFun (congrArg WithLp.ofLp (liftH_add D Ψ Ψ')) (y, j)
  map_smul' c Ψ := by
    ext y j
    exact congrFun (congrArg WithLp.ofLp (liftH_smul D c Ψ)) (y, j)
  norm_map' := norm_decH D hD

omit [Fintype Y] in
/-- The decoder on a product of an amplitude vector and a bath vector. -/
theorem decH_tensV [DecidableEq J] (D : (X → ℂ) →ₗ[ℂ] (Y × J → ℂ)) (ξ : X → ℂ) (h : H) :
    decH D (tensV ξ h) = ∑ j, tensV (fun y => D ξ (y, j))
      (WithLp.toLp 2 (Pi.single j h) : StateSp J H) := by
  ext y j
  rw [decH_apply, liftH_tensV, tensV_apply, sum_apply_X, sum_apply_X, sum_eq_single j]
  · rw [tensV_apply, PiLp.smul_apply]
    simp
  · intro j' _ hj
    rw [tensV_apply, PiLp.smul_apply]
    simp [Pi.single_eq_of_ne (Ne.symm hj)]
  · exact fun h => absurd (mem_univ j) h

/-- The distribution of a function of the configuration after the decoder. -/
theorem outDistQ_decH {Rc : Type} [DecidableEq Rc] (g : Y → Rc) (D : (X → ℂ) →ₗ[ℂ] (Y × J → ℂ))
    (Ψ : StateSp X H) (o : Rc) :
    outDistQ g (decH D Ψ) o = outDistQ (fun q : Y × J => g q.1) (liftH D Ψ) o := by
  unfold outDistQ
  rw [sum_filter, sum_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun y _ => ?_
  by_cases hy : g y = o
  · simp only [hy, ite_true]
    exact PiLp.norm_sq_eq_of_L2 _ _
  · simp [hy]

end Decode

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A combination of fault runs tensored with a bath vector is a combination of products of fault
runs and bath vectors. -/
theorem tensV_mem_runSpan (D : STower.Circuit Out) (Φ : Finset D.L) {ξ : Cfg D.L D.Q → ℂ}
    (hξ : ξ ∈ runSpanC D Φ) (h : H) : tensV ξ h ∈ runSpanP (H := H) D Φ D.prog := by
  induction hξ using Submodule.span_induction with
  | mem ξ hξ => exact Submodule.subset_span ⟨ξ, hξ, h, rfl⟩
  | zero =>
    have e : tensV (0 : Cfg D.L D.Q → ℂ) h = 0 := by
      ext p
      simp [tensV_apply]
    rw [e]
    exact zero_mem _
  | add ξ ξ' _ _ h1 h2 =>
    have e : tensV (ξ + ξ') h = tensV ξ h + tensV ξ' h := by
      ext p
      simp [tensV_apply, add_smul]
    rw [e]
    exact add_mem h1 h2
  | smul c ξ _ h1 =>
    have e : tensV (c • ξ) h = c • tensV ξ h := by
      ext p
      simp [tensV_apply, mul_smul]
    rw [e]
    exact Submodule.smul_mem _ c h1

/-- A combination of products of fault runs and bath vectors that does not vanish at `p` involves
a combination of fault runs that does not vanish at `p`. -/
theorem exists_runSpanC_ne_zero (D : STower.Circuit Out) (Φ : Finset D.L)
    {Ψ : StateSp (Cfg D.L D.Q) H} (hΨ : Ψ ∈ runSpanP (H := H) D Φ D.prog) {p : Cfg D.L D.Q}
    (hp : Ψ p ≠ 0) : ∃ ξ ∈ runSpanC D Φ, ξ p ≠ 0 := by
  by_contra! hc
  refine hp ?_
  refine Submodule.span_induction (p := fun Ψ _ => Ψ p = 0) ?_ rfl ?_ ?_ hΨ
  · rintro _ ⟨ξ, hξ, h, rfl⟩
    rw [tensV_apply, hc ξ (Submodule.subset_span hξ), zero_smul]
  · intro x y _ _ hx hy
    rw [PiLp.add_apply, hx, hy, add_zero]
  · intro c x _ hx
    rw [PiLp.smul_apply, hx, smul_zero]

/-! ### Families of fault-path operators -/

variable {H₀ : Type*} [NormedAddCommGroup H₀] [NormedSpace ℂ H₀]

/-- **A locally bounded family of fault-path operators of the circuit `D`** with the rate `p`
(Gottesman, the hypotheses of Lemma 15.7, eqs. (15.59)-(15.61)): operators `W Φ` from the initial
states `H₀` of the bath to the states of the computer and the bath `H` at the end, one for every
set `Φ` of locations, such that `W Φ` performs the ideal circuit outside `Φ` (its values are
combinations of fault runs on `Φ` from the clear register and the qubits in `|0…0⟩`), and the sum
of the `W Φ` over `Φ ⊇ S` has norm at most `p ^ |S|`. No Hamiltonian is involved. -/
structure IsFaultFamily (D : STower.Circuit Out)
    (W : Finset D.L → H₀ →L[ℂ] StateSp (Cfg D.L D.Q) H) (p : ℝ) : Prop where
  mem : ∀ (Φ : Finset D.L) (h₀ : H₀), W Φ h₀ ∈ runSpanP (H := H) D Φ D.prog
  bound : IsLocallyBounded W fun _ => p

variable {F E : STower.Circuit Out} {bad : Finset F.L → Finset E.L}
  {dr : (F.L → Bool) → E.L → Bool} {J : Type} [Fintype J]
  {Dec : (Cfg F.L F.Q → ℂ) →ₗ[ℂ] (Cfg E.L E.Q × J → ℂ)}

/-- **The decoded family** `W'` (Gottesman, eq. (15.67)): `W' Ω` is the decoder after the sum of
the operators `W Φ` over the fault paths `Φ` with `bad Φ = Ω`. The junk of the decoder is a part of
the new bath. -/
noncomputable def decFam (hDec : IsCircuitDecoder F E bad dr J Dec)
    (W : Finset F.L → H₀ →L[ℂ] StateSp (Cfg F.L F.Q) H) (Ω : Finset E.L) :
    H₀ →L[ℂ] StateSp (Cfg E.L E.Q) (StateSp J H) :=
  (decI Dec hDec.isRec.1).toContinuousLinearMap ∘L ∑ Φ with bad Φ = Ω, W Φ

theorem decFam_apply (hDec : IsCircuitDecoder F E bad dr J Dec)
    (W : Finset F.L → H₀ →L[ℂ] StateSp (Cfg F.L F.Q) H) (Ω : Finset E.L) (h₀ : H₀) :
    decFam hDec W Ω h₀ = decI Dec hDec.isRec.1 (∑ Φ with bad Φ = Ω, W Φ h₀) := by
  rw [decFam, ContinuousLinearMap.comp_apply, _root_.sum_apply]
  rfl

/-- **The decoder on fault runs with a bath** (Lemma 15.7, eq. (15.63)): it maps the fault runs of
`F` on `Φ` with a bath to combinations of fault runs of `E` on `bad Φ` with the new bath. -/
theorem IsCircuitDecoder.decH_mem_runSpan (hDec : IsCircuitDecoder F E bad dr J Dec)
    {Φ : Finset F.L} {Ψ : StateSp (Cfg F.L F.Q) H} (hΨ : Ψ ∈ runSpanP (H := H) F Φ F.prog) :
    decI Dec hDec.isRec.1 Ψ ∈ runSpanP (H := StateSp J H) E (bad Φ) E.prog := by
  classical
  refine (Submodule.span_le (p := (runSpanP (H := StateSp J H) E (bad Φ) E.prog).comap
    (decI Dec hDec.isRec.1).toLinearMap)).mpr ?_ hΨ
  rintro _ ⟨ξ, hξ, h, rfl⟩
  change decH Dec (tensV ξ h) ∈ runSpanP (H := StateSp J H) E (bad Φ) E.prog
  rw [decH_tensV]
  exact Submodule.sum_mem _ fun j _ =>
    tensV_mem_runSpan E (bad Φ) (hDec.mem Φ ξ (Submodule.subset_span hξ) j) _

/-- **The ideal operation outside `Ω`** (Lemma 15.7, eq. (15.63)): the values of `W' Ω` are
combinations of fault runs of `E` on `Ω`. -/
theorem IsCircuitDecoder.decFam_mem (hDec : IsCircuitDecoder F E bad dr J Dec)
    {W : Finset F.L → H₀ →L[ℂ] StateSp (Cfg F.L F.Q) H}
    (hW : ∀ Φ h₀, W Φ h₀ ∈ runSpanP (H := H) F Φ F.prog) (Ω : Finset E.L) (h₀ : H₀) :
    decFam hDec W Ω h₀ ∈ runSpanP (H := StateSp J H) E Ω E.prog := by
  rw [decFam_apply, map_sum]
  refine Submodule.sum_mem _ fun Φ hΦ => ?_
  have h := hDec.decH_mem_runSpan (hW Φ h₀)
  rwa [(mem_filter.mp hΦ).2] at h

/-- **The total operator of the decoded family** is the decoded total operator (Lemma 15.7,
eq. (15.62)). -/
theorem IsCircuitDecoder.sum_decFam (hDec : IsCircuitDecoder F E bad dr J Dec)
    (W : Finset F.L → H₀ →L[ℂ] StateSp (Cfg F.L F.Q) H) (h₀ : H₀) :
    (∑ Ω, decFam hDec W Ω) h₀ = decI Dec hDec.isRec.1 ((∑ Φ, W Φ) h₀) := by
  rw [_root_.sum_apply, _root_.sum_apply]
  simp only [decFam_apply]
  rw [← map_sum, sum_fiberwise]

/-- The decoded state has the norm of the state of the simulation. -/
theorem IsCircuitDecoder.norm_sum_decFam (hDec : IsCircuitDecoder F E bad dr J Dec)
    (W : Finset F.L → H₀ →L[ℂ] StateSp (Cfg F.L F.Q) H) (h₀ : H₀) :
    ‖(∑ Ω, decFam hDec W Ω) h₀‖ = ‖(∑ Φ, W Φ) h₀‖ := by
  rw [hDec.sum_decFam, LinearIsometry.norm_map]

/-- **The decoder keeps the outcome distribution** (Lemma 15.7, eq. (15.62)): the readout of `E` on
the decoded state has the distribution of the readout of the simulation. -/
theorem IsCircuitDecoder.outDistQ_sum_decFam [DecidableEq Out]
    (hDec : IsCircuitDecoder F E bad dr J Dec)
    {W : Finset F.L → H₀ →L[ℂ] StateSp (Cfg F.L F.Q) H}
    (hW : ∀ Φ h₀, W Φ h₀ ∈ runSpanP (H := H) F Φ F.prog) (h₀ : H₀) (o : Out) :
    outDistQ (readQ E) ((∑ Ω, decFam hDec W Ω) h₀) o =
      outDistQ (readQ F) ((∑ Φ, W Φ) h₀) o := by
  have hmem : (∑ Φ, W Φ) h₀ ∈ runSpanP (H := H) F univ F.prog := by
    rw [_root_.sum_apply]
    exact Submodule.sum_mem _ fun Φ _ => runSpan_mono F (subset_univ Φ) _ (hW Φ h₀)
  set Ψ := (∑ Φ, W Φ) h₀ with hΨ
  have hrec : IsRecDecoder (fun p : Cfg F.L F.Q => E.readout (dr (regRec F.prog p.1)))
      (fun q : Cfg E.L E.Q => readQ E q) Dec :=
    ⟨hDec.isRec.1, fun p q h => congrArg E.readout (hDec.isRec.2 p q h)⟩
  rw [hDec.sum_decFam]
  refine (outDistQ_decH (readQ E) Dec Ψ o).trans ((outDistQ_liftH hrec Ψ o).trans ?_)
  unfold outDistQ
  rw [sum_filter, sum_filter]
  refine sum_congr rfl fun p _ => ?_
  by_cases hp : Ψ p = 0
  · simp [hp]
  · obtain ⟨ξ, hξ, hξp⟩ := exists_runSpanC_ne_zero F univ hmem hp
    rw [hDec.readout univ ξ hξ p hξp]

/-- The decoder does not change the norms of the sums of the family. -/
theorem IsCircuitDecoder.isLocallyBounded_decFam (hDec : IsCircuitDecoder F E bad dr J Dec)
    (W : Finset F.L → H₀ →L[ℂ] StateSp (Cfg F.L F.Q) H) {q : E.L → ℝ}
    (h : IsLocallyBounded (fun Ω => ∑ Φ with bad Φ = Ω, W Φ) q) :
    IsLocallyBounded (decFam hDec W) q := by
  intro S
  have e : ∑ Ω with S ⊆ Ω, decFam hDec W Ω = (decI Dec hDec.isRec.1).toContinuousLinearMap ∘L
      ∑ Ω with S ⊆ Ω, ∑ Φ with bad Φ = Ω, W Φ := by
    ext h₀ : 1
    rw [ContinuousLinearMap.comp_apply, _root_.sum_apply, _root_.sum_apply, map_sum]
    rfl
  rw [e, LinearIsometry.norm_toContinuousLinearMap_comp]
  exact h S

/-! ### One level and `k` levels -/

/-- **Lemma 15.7 in the form that is iterated** (Gottesman, p. 312, eqs. (15.59)-(15.67), with the
corrected rate `QHam.levelRateW`). Let `E` be a scheduled circuit in which no alive
qubit waits, `Dec` a decoder of one level for all fault paths (`QHam.exists_levelDecoder`) and `W`
a locally bounded family of fault-path operators of the simulation of `E` with the rate `p`,
`c p ≤ 1`, `c = QHam.cohW`. Then the decoded family is a locally bounded family of fault-path
operators of `E` with the rate `QHam.levelRateW p ≤ c p ^ 2`. The decoder does not depend on the
family. -/
theorem IsFaultFamily.level {E : STower.Circuit Out} {σ : E.L → ℕ} (hσ : IsSched E.prog σ)
    (hfull : IsFull E.prog σ) {J : Type} [Fintype J] {dr : ((ftW E σ).L → Bool) → E.L → Bool}
    {Dec : (Cfg (ftW E σ).L (ftW E σ).Q → ℂ) →ₗ[ℂ] (Cfg E.L E.Q × J → ℂ)}
    (hDec : IsCircuitDecoder (ftW E σ) E (badW E σ) dr J Dec)
    {W : Finset (ftW E σ).L → H₀ →L[ℂ] StateSp (Cfg (ftW E σ).L (ftW E σ).Q) H} {p : ℝ}
    (hW : IsFaultFamily (ftW E σ) W p) (hp : 0 ≤ p) (hsmall : cohW * p ≤ 1) :
    IsFaultFamily E (decFam hDec W) (levelRateW p) :=
  ⟨hDec.decFam_mem hW.mem, hDec.isLocallyBounded_decFam W
    (isLocallyBounded_levelW E σ hσ hfull hp hsmall hW.bound)⟩

/-- A locally bounded family is locally bounded with a larger rate. -/
theorem IsFaultFamily.mono {D : STower.Circuit Out}
    {W : Finset D.L → H₀ →L[ℂ] StateSp (Cfg D.L D.Q) H} {p p' : ℝ} (hW : IsFaultFamily D W p)
    (hp : 0 ≤ p) (h : p ≤ p') : IsFaultFamily D W p' :=
  ⟨hW.mem, fun S => (hW.bound S).trans (prod_le_prod₀ (fun _ _ => hp) fun _ _ => h)⟩

/-- The rate stays below the threshold, so that the lemma applies to the next level:
`c p' ≤ 1` for `p' = QHam.levelRateW p` if `c p ≤ 1`. -/
theorem cohW_mul_levelRateW_le_one {p : ℝ} (hp : 0 ≤ p) (hsmall : cohW * p ≤ 1) :
    cohW * levelRateW p ≤ 1 := by
  have hc := cohW_pos
  calc cohW * levelRateW p ≤ cohW * (cohW * p ^ 2) := by
        gcongr
        exact levelRateW_le hp hsmall
    _ = (cohW * p) ^ 2 := by ring
    _ ≤ 1 := pow_le_one₀ (by positivity) hsmall

/-- **Lemma 15.7 iterated over `k` levels of concatenation, with one decoder for all fault paths**
(Gottesman, eqs. (15.91)-(15.96)). Let `C` be a scheduled circuit in which no alive qubit waits,
`Dec` a decoder of `k` levels for all fault paths (`QHam.exists_towerDecoder`) and `W` a locally
bounded family of fault-path operators of the level-`k` simulation with the rate `p ≤ p_T`,
`p_T = 1 / QHam.cohW`. Then the decoded family is a locally bounded family of fault-path operators
of `C` with the rate `p_k`, `p_k / p_T = (p / p_T) ^ (2 ^ k)`. -/
theorem IsFaultFamily.tower {C : STower.Circuit Out} {τ : C.L → ℕ} (hτ : IsSched C.prog τ)
    (hfull : IsFull C.prog τ) {k : ℕ} {J : Type} [Fintype J]
    {dr : ((towerW C τ k).L → Bool) → C.L → Bool}
    {Dec : (Cfg (towerW C τ k).L (towerW C τ k).Q → ℂ) →ₗ[ℂ] (Cfg C.L C.Q × J → ℂ)}
    (hDec : IsCircuitDecoder (towerW C τ k) C (cbadW C τ k) dr J Dec)
    {W : Finset (towerW C τ k).L → H₀ →L[ℂ] StateSp (Cfg (towerW C τ k).L (towerW C τ k).Q) H}
    {p : ℝ} (hW : IsFaultFamily (towerW C τ k) W p) (hp : 0 ≤ p) (hth : p ≤ 1 / cohW) :
    IsFaultFamily C (decFam hDec W) (NonMarkovianLevel.towerRate cohW 1 p k) :=
  ⟨hDec.decFam_mem hW.mem, hDec.isLocallyBounded_decFam W
    (isLocallyBounded_pushW C τ hτ hfull hth k W p hp le_rfl hW.bound)⟩

/-- **Decoding level by level is decoding by the composite decoder** (Gottesman, eq. (15.94)): the
family decoded twice is the family decoded by the composite of the two decoders, the two junks and
the bath forming the new bath in either order of grouping. -/
theorem decFam_decFam_apply {C : STower.Circuit Out} {bad₂ : Finset E.L → Finset C.L}
    {dr₂ : (E.L → Bool) → C.L → Bool} {J₂ : Type} [Fintype J₂]
    {Dec₂ : (Cfg E.L E.Q → ℂ) →ₗ[ℂ] (Cfg C.L C.Q × J₂ → ℂ)}
    (hDec : IsCircuitDecoder F E bad dr J Dec) (hDec₂ : IsCircuitDecoder E C bad₂ dr₂ J₂ Dec₂)
    (W : Finset F.L → H₀ →L[ℂ] StateSp (Cfg F.L F.Q) H) (Ω : Finset C.L) (h₀ : H₀)
    (y : Cfg C.L C.Q) (j₂ : J₂) (j : J) :
    decFam hDec₂ (decFam hDec W) Ω h₀ y j₂ j = decFam (hDec.comp hDec₂) W Ω h₀ y (j₂, j) := by
  have hcomp : ∀ Ψ : StateSp (Cfg F.L F.Q) H,
      decH Dec₂ (decH Dec Ψ) y j₂ j = decH (compDec Dec Dec₂) Ψ y (j₂, j) := by
    intro Ψ
    rw [decH_apply, decH_apply, liftH_apply, liftH_apply, sum_apply_X]
    simp only [PiLp.smul_apply, decH_apply, liftH_apply, compDec_apply, smul_sum, smul_smul]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_smul, map_eq_sum_smul_single Dec₂ fun y' => Dec (Pi.single x 1) (y', j),
      Finset.sum_apply]
    refine congrArg (· • Ψ x) (sum_congr rfl fun y' _ => ?_)
    rw [Pi.smul_apply, smul_eq_mul, mul_comm]
  have hsum : ∑ Ξ with bad₂ Ξ = Ω, decFam hDec W Ξ h₀ =
      decI Dec hDec.isRec.1 (∑ Φ with bad₂ (bad Φ) = Ω, W Φ h₀) := by
    simp only [decFam_apply]
    rw [← map_sum]
    refine congrArg _ ?_
    rw [← sum_fiberwise_of_maps_to (s := univ.filter fun Φ => bad₂ (bad Φ) = Ω)
      (t := univ.filter fun Ξ => bad₂ Ξ = Ω) (g := bad)
      (fun Φ hΦ => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hΦ).2⟩)]
    refine sum_congr rfl fun Ξ hΞ => ?_
    rw [filter_filter]
    refine sum_congr (filter_congr fun Φ _ => ?_) fun _ _ => rfl
    exact ⟨fun h => ⟨h ▸ (mem_filter.mp hΞ).2, h⟩, fun h => h.2⟩
  rw [decFam_apply, decFam_apply, hsum]
  exact hcomp _

end QHam
