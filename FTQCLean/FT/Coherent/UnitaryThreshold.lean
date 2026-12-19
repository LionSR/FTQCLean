/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Coherent.UnitaryNoise
import FTQCLean.FT.Tower.CompiledDistilled
import FTQCLean.FT.Universal.GateSet

/-!
# The threshold for independent coherent noise in quantum circuits

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 15.8.2 (2026 draft;
Section 15.4.1 of the earlier numbering): "the threshold theorem can be extended to apply to all
independent error models", in particular to coherent errors such as systematic over-rotations,
whose faults add in amplitude, eqs. (15.33)-(15.38). Here: every Clifford + `T` word, and every
circuit over a finite gate set, is simulated to any accuracy `δ` in statistical distance under
independent coherent (pure) noise of amplitude `q₀ < 1 / 10484640` at every location
(`QCohU.UNoise`), with its magic states distilled inside the tower from raw states of infidelity
`p < 1 / 105`.

## Why not the stochastic universal theorems

The universal CP-fault theorems (`HilbertMB.MemTower.FProg.threshold_gateSet_wait`,
`CRec.threshold_adaptive`) assume a noise that is a convex combination of fault paths
(`AdvNoise`): weights `w_i` with `∑_{i : S ⊆ path i} w_i ≤ ∏_{l ∈ S} rate l`. A deterministic
unitary error is an extreme point of the channels and is no such mixture: on `n` idle locations
of a qubit, each followed by `exp (-i θ X)`, the wrong outcome has probability `sin² (n θ)`,
while a mixture of rate `p` gives at most `n p`; with `n θ ≈ π / 2` this forces `p ≳ 2 θ / π`.
No rate of order `θ²` exists, and the library has no reduction at rate `O(θ)`. The faithful route
is the amplitude model of the section, `QFF.FFNoise`, which the coherent towers already handle:
the rate is the amplitude `q₀ = ‖V_L - c U_L‖`, of order `θ`, not `θ²`.

## Main definitions

* `QCohU.ffLaw`: the outcome distribution of the level-`L` feed-forward simulation.
* `QCohU.wRaw`: the raw input of a word consumer: single-qubit raw states on the factory leaves.

## Main statements

* `QCohU.exists_distill_unitary_le`: the threshold for a Clifford circuit with magic inputs.
* `QCohU.threshold_word_encRaw`, `QCohU.threshold_gateSet_encRaw`: Clifford + `T` words and
  circuits over a finite gate set.
* `QCohU.threshold_word_rot_encRaw`: the book's example, over-rotations at every location.

The versions with a polylogarithmic overhead are in `FTQCLean.FT.Coherent.UnitaryOverhead`.

## Restrictions (in the names: `encRaw`)

* The raw magic states enter the tower encoded noiselessly (`encN`). The in-tower injection under
  coherent noise is not proved here; the Hamiltonian route handles injected factories through the
  Gram form on the union of the bad leaves and record-conditional factory correctness
  (`FTQCLean.FT.Hamiltonian.RwFactor`), not yet carried over to this noise model.
* Pure locations in the amplitude form (15.33) (`QCohU.UNoise`); not the diamond form (15.31)
  and not general channels with feed-forward.
* The Steane tower with its constant `10484640`, a noiseless classical controller, and no wait
  locations (the levels are sequential).
-/

open Matrix Finset

namespace QCohU

open CSSTower HTower STower QCoh CoherentTower MTower QRead ATower QIn QFF MagicTwirl
  GateTeleportation DistillTower QDistill

/-! ### The outcome distribution of a level -/

section Law

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {Out : Type} [Fintype Out] [DecidableEq Out]

/-- **The outcome distribution of the level-`L` feed-forward simulation** of `A` on the encoded
input `ψ` under the coherent noise `N`, the bath starting in `h₀`: the Born law of the final
state of computer and bath, read out by the decoded logical record. -/
noncomputable def ffLaw (A : FCircuit Out) (ψ : (A.C.Q → F2) → ℂ) (L : ℕ) {q : ℝ}
    (N : FFNoise (ilevel A (vecMulVec ψ (star ψ)) L) H q) (h₀ : H) : Out → ℝ :=
  outDistQ (fun x => A.C.readout ((ilevel A (vecMulVec ψ (star ψ)) L).dec
      (regRec (ilevel A (vecMulVec ψ (star ψ)) L).B.prog x.1)))
    (N.evolution (vec 0 (encN A (vecMulVec ψ (star ψ)) L ψ) h₀))

end Law

/-! ### Clifford circuits with magic inputs -/

section Tower

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Nontrivial H]
variable {Out Rm : Type} [Fintype Out] [DecidableEq Out] [Fintype Rm] [DecidableEq Rm]
variable (A : FCircuit Out) (M : MInj.MagicIn A Rm)

/-- **The threshold for independent coherent noise, Clifford circuits with magic inputs**
(Section 15.8.2 on the coherent feed-forward tower): for every amplitude `q₀ < 1 / 10484640`,
raw infidelity `p < 1 / 105` and `δ > 0` there are a number of distillation rounds `r` and a
level `L₀` such that at every level `L ≥ L₀`, for every raw input with locally stochastic leaf
errors of infidelity `p` (encoded) and every independent coherent noise of amplitude `q₀`
(`QCohU.UNoise`), the outcome distribution is within `δ` of that of `A` on perfect magic
states. -/
theorem exists_distill_unitary_le {q₀ : ℝ} (hq₀ : 0 ≤ q₀) (hlt : q₀ < 1 / 10484640) {p : ℝ}
    (hp0 : 0 ≤ p) (hp : 105 * p < 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r L₀, ∀ L ≥ L₀, ∀ ψ : (A.C.Q ⊕ (Rm × (Fac.depth r).Q) → F2) → ℂ,
      ∀ hn : ∑ τ, ‖ψ τ‖ ^ 2 = 1, (∀ q, (∀ r', M.ι r' ≠ q) → ZeroAt ψ (.inl q)) →
      LeafStoch (leafQ A M (Fac.depth r)) ψ p →
      ∀ N : UNoise (ilevel (comp A M (Fac.depth r)) (vecMulVec ψ (star ψ)) L) q₀,
      ∀ h₀ : H, ‖h₀‖ = 1 →
        statDist (ffLaw (comp A M (Fac.depth r)) ψ L
            (N.toFFNoise H hq₀ (igood_level (DistillTower.isDensity_pure ψ hn) L)) h₀)
          (A.adaptLaw (MInj.embed M.ι sigmaT)) ≤ δ := by
  obtain ⟨r, L₀, h⟩ := exists_distill_ff_le (H := H) A M hq₀ hlt hp0 hp hδ
  refine ⟨r, L₀, fun L hL ψ hn hz hLs N h₀ hn₀ => ?_⟩
  exact h L hL ψ hn hz hLs (N.toFFNoise H hq₀ (igood_level (DistillTower.isDensity_pure ψ hn) L))
    (fun κ => N.toQNoise_isIsometric H hq₀ κ) (fun κ => N.toQNoise_bathIndep H hq₀ κ) h₀ hn₀

end Tower

/-! ### Clifford + `T` words -/

section Word

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Nontrivial H]
variable {ι : Type} [Fintype ι] [DecidableEq ι]

open CDist MagicRealize HilbertMB.MemTower

/-- **The raw input of a word**: the single-qubit raw states `a y` on the leaves of the
`r`-round factories of the `T` gates of the word, `|0⟩` on every other qubit. -/
noncomputable def wRaw (gl : List (RGate ι)) (r : ℕ)
    (a : TIdx gl.get × (Fac.depth r).Lv → F2 → ℂ) :
    ((ccirc gl.get).C.Q ⊕ (TIdx gl.get × (Fac.depth r).Q) → F2) → ℂ :=
  prodIn (leafQ (ccirc gl.get) (cmag gl.get) (Fac.depth r)) a

theorem sum_norm_wRaw (gl : List (RGate ι)) (r : ℕ)
    {a : TIdx gl.get × (Fac.depth r).Lv → F2 → ℂ} (ha : ∀ y, ∑ b, ‖a y b‖ ^ 2 = 1) :
    ∑ τ, ‖wRaw gl r a τ‖ ^ 2 = 1 :=
  sum_norm_prodIn (leafQ_injective _ _ _) ha

/-- The ideal law of the consumer of a word on perfect magic states is that of the word. -/
theorem adaptLaw_cmag (gl : List (RGate ι)) :
    (ccirc gl.get).adaptLaw (MInj.embed (cmag gl.get).ι sigmaT) = FProg.wordLaw gl :=
  adaptLaw_ccirc_word gl

/-- **The threshold for independent coherent noise, Clifford + `T` words** (Section 15.8.2): for
every amplitude `q₀ < 1 / 10484640`, raw infidelity `p < 1 / 105`, word `gl` and `δ > 0`, there
are `r` and `L₀` such that at every level `L ≥ L₀`, for all raw single-qubit states of
infidelity at most `p` and every independent coherent noise of amplitude `q₀`, the outcome
distribution is within `δ` of the measurement distribution of the word on `|0…0⟩`. The raw
states enter encoded noiselessly (`encRaw`). -/
theorem threshold_word_encRaw {q₀ : ℝ} (hq₀ : 0 ≤ q₀) (hlt : q₀ < 1 / 10484640) {p : ℝ}
    (hp0 : 0 ≤ p) (hp : 105 * p < 1) (gl : List (RGate ι)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r L₀, ∀ L ≥ L₀, ∀ a : TIdx gl.get × (Fac.depth r).Lv → F2 → ℂ,
      ∀ ha : (∀ y, ∑ b, ‖a y b‖ ^ 2 = 1), (∀ y, 1 - ‖amp magicStateT (a y)‖ ^ 2 ≤ p) →
      ∀ N : UNoise (ilevel (comp (ccirc gl.get) (cmag gl.get) (Fac.depth r))
        (vecMulVec (wRaw gl r a) (star (wRaw gl r a))) L) q₀,
      ∀ h₀ : H, ‖h₀‖ = 1 →
        statDist (ffLaw (comp (ccirc gl.get) (cmag gl.get) (Fac.depth r)) (wRaw gl r a) L
            (N.toFFNoise H hq₀
              (igood_level (DistillTower.isDensity_pure _ (sum_norm_wRaw gl r ha)) L)) h₀)
          (FProg.wordLaw gl) ≤ δ := by
  obtain ⟨r, L₀, h⟩ := exists_distill_unitary_le (H := H) (ccirc gl.get) (cmag gl.get) hq₀ hlt
    hp0 hp hδ
  refine ⟨r, L₀, fun L hL a ha hinf N h₀ hn₀ => ?_⟩
  have hz : ∀ q, (∀ r', (cmag gl.get).ι r' ≠ q) → ZeroAt (wRaw gl r a) (.inl q) := fun q hq =>
    zeroAt_prodIn _ fun y e => gr_ne_inl _ (cmag gl.get) (Fac.depth r) hq e
  have h1 := h L hL (wRaw gl r a) (sum_norm_wRaw gl r ha) hz
    (leafStoch_prod (leafQ_injective _ _ _) ha hinf) N h₀ hn₀
  rwa [adaptLaw_cmag] at h1

/-- **The book's example** (Section 15.8.2, systematic over-rotations, raw magic states
over-rotated too): every location `l` of the level followed by `exp (-i θ_l Z)` on its first
qubit with `|θ_l| ≤ θ₀ < 1 / 10484640`, every raw magic state `exp (-i φ Z) |T⟩` with
`105 sin² φ < 1`. -/
theorem threshold_word_rot_encRaw {θ₀ : ℝ} (hθ0 : 0 ≤ θ₀) (hθ₀ : θ₀ < 1 / 10484640) {φ : ℝ}
    (hφ : 105 * Real.sin φ ^ 2 < 1) (gl : List (RGate ι)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r L₀, ∀ L ≥ L₀,
      ∀ θ : (ilevel (comp (ccirc gl.get) (cmag gl.get) (Fac.depth r))
        (vecMulVec (wRaw gl r fun _ => aRot φ) (star (wRaw gl r fun _ => aRot φ))) L).B.L → ℝ,
      ∀ hθ : (∀ l, |θ l| ≤ θ₀), ∀ h₀ : H, ‖h₀‖ = 1 →
        statDist (ffLaw (comp (ccirc gl.get) (cmag gl.get) (Fac.depth r))
            (wRaw gl r fun _ => aRot φ) L
            ((UNoise.rot θ hθ).toFFNoise H hθ0
              (igood_level (DistillTower.isDensity_pure _
                (sum_norm_wRaw gl r fun _ => sum_norm_aRot φ)) L)) h₀)
          (FProg.wordLaw gl) ≤ δ := by
  obtain ⟨r, L₀, h⟩ := threshold_word_encRaw (H := H) hθ0 hθ₀ (sq_nonneg (Real.sin φ)) hφ gl hδ
  exact ⟨r, L₀, fun L hL θ hθ h₀ hn₀ => h L hL (fun _ => aRot φ) (fun _ => sum_norm_aRot φ)
    (fun _ => (infid_aRot φ).le) (UNoise.rot θ hθ) h₀ hn₀⟩

end Word

/-! ### Circuits over a finite gate set -/

section GateSet

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Nontrivial H]
variable {G : Type} {ν : G → Type} [∀ g, Fintype (ν g)] [∀ g, DecidableEq (ν g)]

open CDist MagicRealize HilbertMB.MemTower

/-- **The threshold for independent coherent noise in quantum circuits** (Section 15.8.2 with
Section 15.1.1): for a finite gate set `U`, every amplitude `q₀ < 1 / 10484640` and raw
infidelity `p < 1 / 105` there is a constant `K` such that every circuit `c` of `n` gates of the
set and every `δ > 0` have a Clifford + `T` word of at most `K n log (2 + 2 n / δ) ^ 4` gates
whose simulation, at every level `L ≥ L₀` with `r` distillation rounds, under every independent
coherent noise of amplitude `q₀`, with raw states of infidelity at most `p` encoded noiselessly,
has outcome distribution within `δ` of that of `c` on `|0…0⟩`. -/
theorem threshold_gateSet_encRaw [Finite G] [∀ g, Nonempty (ν g)]
    (U : ∀ g, Matrix.unitaryGroup (ν g → F2) ℂ) {q₀ : ℝ} (hq₀ : 0 ≤ q₀)
    (hlt : q₀ < 1 / 10484640) {p : ℝ} (hp0 : 0 ≤ p) (hp : 105 * p < 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (c : List (Σ g, ν g ↪ ι))
      {δ : ℝ}, 0 < δ → ∃ gl : List (RGate ι),
      (gl.length : ℝ) ≤ FProg.polyBound K 4 c.length (δ / 2) ∧
      ∃ r L₀, ∀ L ≥ L₀, ∀ a : TIdx gl.get × (Fac.depth r).Lv → F2 → ℂ,
      ∀ ha : (∀ y, ∑ b, ‖a y b‖ ^ 2 = 1), (∀ y, 1 - ‖amp magicStateT (a y)‖ ^ 2 ≤ p) →
      ∀ N : UNoise (ilevel (comp (ccirc gl.get) (cmag gl.get) (Fac.depth r))
        (vecMulVec (wRaw gl r a) (star (wRaw gl r a))) L) q₀,
      ∀ h₀ : H, ‖h₀‖ = 1 →
        statDist (ffLaw (comp (ccirc gl.get) (cmag gl.get) (Fac.depth r)) (wRaw gl r a) L
            (N.toFFNoise H hq₀
              (igood_level (DistillTower.isDensity_pure _ (sum_norm_wRaw gl r ha)) L)) h₀)
          (FProg.gateSetLaw U c) ≤ δ := by
  obtain ⟨K, hK, hw⟩ := FProg.exists_word_approx U
  refine ⟨K, hK, fun {ι} _ _ c δ hδ => ?_⟩
  obtain ⟨gl, hlen, hgl⟩ := hw c (half_pos hδ)
  obtain ⟨r, L₀, h⟩ := threshold_word_encRaw (H := H) hq₀ hlt hp0 hp gl (half_pos hδ)
  refine ⟨gl, hlen, r, L₀, fun L hL a ha hinf N h₀ hn₀ => ?_⟩
  have h1 := h L hL a ha hinf N h₀ hn₀
  linarith [statDist_triangle (ffLaw (comp (ccirc gl.get) (cmag gl.get) (Fac.depth r))
    (wRaw gl r a) L (N.toFFNoise H hq₀
      (igood_level (DistillTower.isDensity_pure _ (sum_norm_wRaw gl r ha)) L)) h₀)
    (FProg.wordLaw gl) (FProg.gateSetLaw U c)]

end GateSet

end QCohU
