/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.Stabilizer.AdaptLaw

/-!
# Adaptive words under Hamiltonian noise in the time steps of the simulation

Gottesman, Theorem 15.5 with Definitions 10.1 and 15.2 and Sections 15.3 and 15.8.3. The simulation
of the program of an adaptive word by `L + 1` levels of a stabilizer code runs in time steps
(`Kit.exists_sched_levSeq`), and its locations are listed in the order of these steps. A Hamiltonian
model of Definition 15.2 is defined over the time steps of the circuit (Section 15.3): it performs
every location in its time step. For every such model with integrable terms and every mixed state
of the bath, the outcome of the word decoded from the records of the simulation has a distribution
within `T (4 e + 3 e ^ 2 / 2)` of the outcome law of the word, `T` the number of steps of the
consumer and `e = StabKit.adaptErr`.

## Main definitions

* `Kit.ACircuit.HamTimeClose`: a circuit in time steps is close to a distribution under every
  Hamiltonian model over its time steps.
* `CRec.awSteps`: a bound on the number of steps of the consumer of an adaptive word.
* `StabKit.adaptOut`: the decoded outcome of the simulation, read from its records.

## Main statements

* `StabKit.exists_sched_awLaw`: **the outcome law of an adaptive word under Hamiltonian noise in
  the time steps of its simulation.**

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.1 and 15.2, Sections 15.3 and 15.8.3, Theorem 15.5.
-/

open Finset Matrix

namespace CRec

open HilbertMB HilbertMB.MemTower HilbertMB.MemTower.FProg CSSTower MTower MInj DistillTower CDist

variable {ι R : Type} [Fintype ι] [DecidableEq ι] [DecidableEq R] {k : ℕ}
  {g : Fin k → ALetter ι R} {Out : Type} (rd : (ι → F2) → (R → F2) → Out)

/-- **A bound on the number of steps of the consumer of an adaptive word in time steps** `σ` with
`r` rounds of distillation: its locations come before the step `245 r + 3 max σ + 5`. -/
def awSteps (σ : Fin k → ℕ) (r : ℕ) : ℕ :=
  245 * r + 3 * univ.sup σ + 5

/-- **Every location of the consumer comes before the step `CRec.awSteps`.** -/
theorem awLabTime_inr_lt (σ : Fin k → ℕ) (r : ℕ) (l : (accirc g rd).C.L) :
    awLabTime g rd σ r (.inr l) < awSteps σ r := by
  have hσ : ∀ i, σ i ≤ univ.sup σ := fun i => le_sup (mem_univ i)
  have hf : ∀ j, wfirst (sh g) σ j ≤ univ.sup σ := fun j => by
    unfold wfirst
    split_ifs with h
    · obtain ⟨i, hi⟩ := h
      exact (inf'_le _ hi).trans (hσ i)
    · exact Nat.zero_le _
  have hl : ∀ j, wlast (sh g) σ j ≤ univ.sup σ := fun j => sup_mono (subset_univ _)
  change consTime (sh g) σ (245 * r) l < 245 * r + 3 * univ.sup σ + 5
  rcases l with i | (j | i) | (⟨i, jj⟩ | j)
  · have := hσ i.val
    simp only [consTime]
    omega
  · have := hf j
    simp only [consTime]
    omega
  · have := hσ i.val
    simp only [consTime]
    omega
  · have := hσ i
    have := jj.isLt
    simp only [consTime]
    omega
  · have := hl j
    simp only [consTime]
    omega

end CRec

namespace HilbertMB

open HilbertStrip CMCircuit KitMeas MemEC MemTower FProg Kit CRec CSSTower MTower MInj DistillTower
  CausalLaw QCoh CoherentTower HamNoise

universe w

namespace Kit

namespace ACircuit

variable {Lb : Type} [Fintype Lb] [DecidableEq Lb] {A : Alphabet Lb} {n : ℕ} {B Mm Out : Type}
  [Fintype B] [DecidableEq B]

/-- **A circuit in time steps under Hamiltonian noise is within `ε` of `τ`** (Gottesman,
Definition 15.2 and Section 15.3): the circuit runs in the time steps `τ₀`, its locations listed in
their order. For every Hamiltonian model of Definition 15.2 over these time steps, that is, one
that performs every location in its time step, with terms integrable in time, a bath on any Hilbert
space, coupling terms of norm at most `η` and at most `m` of them at each location, and for every
mixed state of the bath, the outcome `f` read from the records and the systems has a distribution
within `ε` of `τ`. -/
def HamTimeClose (C : ACircuit A n B Mm Out) (τ₀ : Fin (n + 2) → ℕ) {Out' : Type} [Fintype Out']
    [DecidableEq Out'] (f : (C.relist (Tuple.sort τ₀)).Rec × (B → Lb) → Out') (η : ℝ) (m : ℕ)
    (τ : Out' → ℝ) (ε : ℝ) : Prop :=
  ∀ (H : Type w) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {nH : ℕ}
    (b : (C.relist (Tuple.sort τ₀)).Rec)
    (M : HamNoise.HamModel (HamNoise.kitData (C.relist (Tuple.sort τ₀)) b) H nH),
    M.IsRegular → (∀ j, M.time j = τ₀ (Tuple.sort τ₀ j)) →
    (∀ a, ∀ x ∈ Set.Icc (0 : ℝ) M.steps, ‖M.hSB a x‖ ≤ η) →
    (∀ j, NonMarkovianModel.locCount M.cloc M.steps (some j) ≤ m) →
    ∀ {β : Type} (ρ : QHam.BathMixture (StateSp (B → Lb) H) β),
      statDist (ρ.law fun h => outDistQ f (M.evolution (blankI b H h))) τ ≤ ε

/-- A looser bound. -/
theorem HamTimeClose.mono {C : ACircuit A n B Mm Out} {τ₀ : Fin (n + 2) → ℕ} {Out' : Type}
    [Fintype Out'] [DecidableEq Out'] {f : (C.relist (Tuple.sort τ₀)).Rec × (B → Lb) → Out'}
    {η : ℝ} {m : ℕ} {τ : Out' → ℝ} {ε ε' : ℝ} (h : HamTimeClose.{w} C τ₀ f η m τ ε)
    (hε : ε ≤ ε') : HamTimeClose.{w} C τ₀ f η m τ ε' :=
  fun H _ _ _ _ b M hM ht hη hm _ ρ => (h H b M hM ht hη hm ρ).trans hε

end ACircuit

end Kit

namespace StabKit

open SteaneKit

variable {ι : Type} [Fintype ι] [DecidableEq ι] {S : StabCode ι} {t : ℕ}

section Programs

variable {κ R : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ] [Fintype R] [DecidableEq R] {k : ℕ}
  {g : Fin k → ALetter κ R} {Out : Type} [Fintype Out] [DecidableEq Out]
  (rd : (κ → F2) → (R → F2) → Out) {σ : Fin k → ℕ}

variable (g σ) in
/-- **The decoded outcome of the simulation of an adaptive word** by `L + 1` levels of a stabilizer
code, its locations listed in the order `π`: the readout of the outcomes of the consumer, decoded
from the records of the simulation after the last step of the consumer. -/
noncomputable def adaptOut (hk : 0 < S.numLogical) (t r L : ℕ) (j₀ : Lam S.numLogical L)
    (π : Equiv.Perm (Fin ((levSeq (towK hk t True) (L + 1) (adaptStretch g rd σ r L j₀)).n + 2)))
    (p : ((levSeq (towK hk t True) (L + 1) (adaptStretch g rd σ r L j₀)).circ.relist π).Rec ×
      ((levSeq (towK hk t True) (L + 1) (adaptStretch g rd σ r L j₀)).B →
        TowLb S.numLogical 0)) : Out :=
  (accirc g rd).C.readout (adaptCls g rd σ r L j₀ (awSteps σ r)
    (decRSeq (towK hk t True) (L + 1) (adaptStretch g rd σ r L j₀)
      ((levSeq (towK hk t True) (L + 1) (adaptStretch g rd σ r L j₀)).circ.relistRec π p.1)))

omit [Nonempty κ] in
/-- **The outcome law of an adaptive word under Hamiltonian noise in the time steps of its
simulation** (Gottesman, Theorem 15.5 with Definitions 10.1 and 15.2 and Sections 15.3 and
15.8.3). Let the program of an adaptive word in time steps whose measurements write different
record slots, with its intermediate measurements and classical feed-forward, be simulated by
`L + 1` levels of a stabilizer code, and let the sets of bad faults of the simulation have the
amplitude `q` at the ordinary locations and `ω` at the preparations of the magic state (`hρ`). Then
the simulation runs in time steps `τ₀`, and under every Hamiltonian model of Definition 15.2 over
these time steps (Section 15.3; `Kit.ACircuit.HamTimeClose`) the decoded outcome
`StabKit.adaptOut` has a distribution within `T (4 e + 3 e ^ 2 / 2)` of the outcome law of the
word, `T = CRec.awSteps σ r` and `e = StabKit.adaptErr`. -/
theorem exists_sched_awLaw (hk : 0 < S.numLogical) (hd : S.DistGE (2 * t + 1))
    (hσ : AWSched g σ) (hg : SlotsInj g) (r L : ℕ) (j₀ : Lam S.numLogical L) {η : ℝ} {m : ℕ}
    {q ω : ℝ} (hq0 : 0 ≤ q) (hω0 : 0 ≤ ω)
    (hρ : ∀ (E : Type w) [NormedAddCommGroup E] [NormedSpace ℝ E]
      (Wt : Finset (Fin ((levSeq (towK hk t True) (L + 1) (adaptStretch g rd σ r L j₀)).n + 2)) →
        E), IsLocallyBounded Wt (fun _ => (m : ℝ) * η) →
        IsLocallyBounded (fun Ω => ∑ Φ with badSeqF (towK hk t True) (towInj S.numLogical True) t
          (L + 1) (adaptStretch g rd σ r L j₀) Φ = Ω, Wt Φ) fun j =>
            if towInj S.numLogical True (L + 1) ((adaptStretch g rd σ r L j₀).circ.prog.sh j) = true
            then ω else q) :
    ∃ τ₀ : Fin ((levSeq (towK hk t True) (L + 1) (adaptStretch g rd σ r L j₀)).n + 2) → ℕ,
      (levSeq (towK hk t True) (L + 1) (adaptStretch g rd σ r L j₀)).circ.prog.IsSched id τ₀ ∧
      (levSeq (towK hk t True) (L + 1) (adaptStretch g rd σ r L j₀)).circ.prog.IsFull τ₀ ∧
      ACircuit.HamTimeClose.{w} (levSeq (towK hk t True) (L + 1) (adaptStretch g rd σ r L j₀)).circ
        τ₀ (adaptOut g rd σ hk t r L j₀ (Tuple.sort τ₀)) η m (awLaw g rd)
        (awSteps σ r * (4 * adaptErr g rd σ r L j₀ q ω +
          3 / 2 * adaptErr g rd σ r L j₀ q ω ^ 2)) := by
  obtain ⟨τ₀, T₀, hτ₀, hfull, hT₀, hcut⟩ := exists_sched_levSeq (towK_inTimeSteps hk t True)
    (L + 1) (isSched_adaptStretch rd hσ r L j₀) (isFull_adaptStretch rd hσ r L j₀)
  refine ⟨τ₀, hτ₀, hfull, fun H _ _ _ nH b M hM htime hη hm β ρ => ?_⟩
  refine statDist_law_le_of_isRegular_of_time (blankI b H).toContinuousLinearMap
    (fun M' hM' ht' hη' hm' => ρ.statDist_law_le fun h₀ h1 => ?_) hM hη hm
  have key := sum_abs_awLaw_le rd hk hd hσ hg r L j₀ hq0 hω0 hρ hτ₀
    (fun i => 2 * (2 * i + 2) * T₀) (fun i => Nat.mul_pos (by omega) hT₀)
    (fun i x => hcut _ _ (fun j => lt_adaptCut_iff rd r L j₀ _ j) x) (Tuple.monotone_sort τ₀) hM'
    (fun j => by rw [ht']; exact htime j) hη' hm' h1 (awLabTime_inr_lt rd σ r)
  unfold statDist
  change 1 / 2 * ∑ x, |outDistQ (adaptOut g rd σ hk t r L j₀ (Tuple.sort τ₀))
    (M'.evolution (blankI b H h₀)) x - awLaw g rd x| ≤ _
  unfold adaptOut
  linarith

end Programs

end StabKit

end HilbertMB
