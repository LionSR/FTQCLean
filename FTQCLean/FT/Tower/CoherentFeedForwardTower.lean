/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.CoherentFeedForward

/-!
# Theorem 15.5 for Clifford + `T` circuits (`T` by injection with feed-forward) under coherent noise

`FTQCLean.FT.Tower.CoherentInput` proves Gottesman's Theorem 15.5, as a statistical distance,
for Clifford circuits on noiselessly encoded inputs (magic states included) under coherent
non-Markovian noise with a shared bath, but without classical feed-forward, so without `T`
gates. This file adds the feed-forward: **every Clifford circuit with causal classical
feed-forward on an encoded input** (`MTower.FCircuit`; in particular every Clifford + `T`
circuit, each `T` gate an injection of an encoded magic state `|A⟩` with the `S` correction
controlled by the outcome), simulated by the feed-forward Steane tower `MTower.ilevel` whose
controller decodes the logical record in time order and chooses the transversal gates, under
coherent noise (`QFF.FFNoise`), reproduces the adaptive Born law of the circuit
(`MTower.FCircuit.adaptLaw`) to within `2 ε (1 + ε)`, `ε = (1 + p_L) ^ T - 1`, **with no
dependence on the number of branches of the feed-forward**.

## The argument

The covariance argument of `QIn.gram_runsI` does not pass a controlled `S` (a logical `X̄` on the
magic input flips the decoded control and comes out as a transversal `S̄`, not a Pauli frame).
It is not needed:

1. **The slices are input towers.** For every logical record `κ`, the level `L` with the gates
   chosen on `κ` is the level `L` of the input tower `MTower.towerI` of the circuit with the gates
   chosen on `κ` (`QFF.slice_eq_towerI`); its bad sets, encoded input and decoder are those of
   `QIn` (`QFF.cbadN_heq`, `QFF.encN_heq`, `QFF.recN_heq`), so Lemma 15.7 on encoded inputs
   (`QIn.gram_runsI`) and its level reduction transport to the slices (`QFF.factorAt_slice`,
   `QFF.norm_sum_cbadN_ne_le`): the good part `G_κ` of the noise of the branch `κ`, read by the
   decoder of `κ`, has distribution `c_κ P_κ`, `P_κ` the Born rule of the branch, and
   `c_κ = ‖G_κ‖ ^ 2 ∈ [(1 - ε) ^ 2, (1 + ε) ^ 2]`.
2. **Causality** (`QFF.FFNoise.pathOp_apply`): the good part `G` of the feed-forward evolution
   equals, at every configuration `p`, the good part `G_κ` of the branch `κ` decoded from `p`.
   As the decoded record of `p` is `κ` exactly when the decoder of `κ` reads `κ` from `p`
   (`MTower.ILevel.roK_eq_iff`), the decoded record distribution of `G` is `r ↦ c_r P_r(r)`:
   the ideal adaptive law reweighted by factors within `ε (2 + ε)` of `1`.
3. **The bad part** of the feed-forward expansion has norm at most `ε` by the same level
   reduction applied to the feed-forward fault paths, which are locally bounded
   (`QFF.FFNoise.sum_pathOp_and_isLocallyBounded`).

## Main statements

* `QFF.statDist_ff_le` (**Theorem 15.5 with feed-forward on encoded inputs**): below the
  threshold `p_th = 1 / 10484640`, the outcome distribution of the level `L` is within
  `2 ε (1 + ε)` of the adaptive Born law, `ε = (1 + p_th (q₀ / p_th) ^ (2 ^ L)) ^ T - 1`.
* `QFF.exists_level_statDist_ff_le` (**the threshold**) and `QFF.exists_level_polylog_statDist_ff`
  (**with the overhead**: accuracy `4 δ` at a level with at most `450 x ^ (log₂ 450) T`
  locations, `x = O(log (T / δ))`, for random outcomes).
* `QFF.statDist_ff_le_of_near` (**imperfect encoded inputs**): an initial state of computer and
  bath within `η` of the ideal encoded input adds at most `η (2 + η) / 2`.
* `QFF.rotFF`, `QFF.exists_level_rot_ff`: the coherent over-rotations `exp(-i θ Z)` after every
  location, on every branch, are such noise; every Clifford circuit with feed-forward on every
  encoded input is simulated to any accuracy for `|θ| < 1 / 10484640`.
* `QFF.exists_level_tInj_rot` (**the `T` gate by injection under coherent noise**): the circuit
  `MTower.tInj` on `|0⟩ ⊗ |A⟩` gives `0` with probability `(2 + √2) / 4` to any accuracy under
  over-rotations of every angle `|θ| < 1 / 10484640`: non-stabilizer statistics that require the
  feed-forward (without it the outcome is uniform, `MTower.tInj_noFF`).

## Restrictions, and what remains

* The magic states are an input supplied noiselessly encoded `L` times, as in `MTower`; their
  fault-tolerant preparation inside the coherent tower (injection by noisy encoders as in
  `MInj`, then distillation as in `CTower`) is not modelled. `QFF.statDist_ff_le_of_near`
  reduces it to producing a state within `η` of the ideal encoded input, entangled with the bath
  or not.
* The classical controller is noiseless (it decodes and chooses the gates exactly), as in the
  book; the noise may depend on the classical information it has.
* The noise is isometric with outcome-independent ideal bath dynamics, as in the Clifford theorem
  (`QIn.statDist_input_le`); the constant is `10484640` and the code the Steane code.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3 (Theorem 15.5, Lemma 15.7, eqs. (15.34)-(15.38), (15.67), (15.97)-(15.104)),
Section 15.1.1 (approximate gates), Section 13.2 (magic states, `T` by injection), Section 14.7
(Definition 14.9, Theorem 14.7).
-/

open Matrix Finset

namespace QFF

open CSSTower HTower STower QCoh CoherentTower MTower QRead ATower QIn

/-! ### Transport along equal circuits -/

section Transport

variable {Out' : Type}

theorem heq_badX {D D' : STower.Circuit Out'} (e : D = D') {X : Type} {f : Finset D.L → X}
    {f' : Finset D'.L → X} (h : HEq f f') :
    HEq (fun Φ : Finset (sft D).L => f (badX D.nodup Φ))
      (fun Φ : Finset (sft D').L => f' (badX D'.nodup Φ)) := by
  subst e
  cases h
  rfl

theorem heq_encM {D D' : STower.Circuit Out'} (e : D = D') {x : (D.Q → F2) → ℂ}
    {x' : (D'.Q → F2) → ℂ} (h : HEq x x') : HEq (encM D.prog *ᵥ x) (encM D'.prog *ᵥ x') := by
  subst e
  cases h
  rfl

theorem heq_decRecS {D D' : STower.Circuit Out'} (e : D = D') {X : Type}
    {f : (D.L → Bool) → X} {f' : (D'.L → Bool) → X} (h : HEq f f') :
    HEq (fun r : (sft D).L → Bool => f (decRecS D.prog D.had D.ph D.basis false r))
      (fun r : (sft D').L → Bool => f' (decRecS D'.prog D'.had D'.ph D'.basis false r)) := by
  subst e
  cases h
  rfl

theorem heq_regRec {D D' : STower.Circuit Out'} (e : D = D') {X : Type}
    {f : (D.L → Bool) → X} {f' : (D'.L → Bool) → X} (h : HEq f f') :
    HEq (fun p : Cfg D.L D.Q => f (regRec D.prog p.1))
      (fun p : Cfg D'.L D'.Q => f' (regRec D'.prog p.1)) := by
  subst e
  cases h
  rfl

/-- Transport of a property of a circuit and a datum on it along an equality of circuits. -/
theorem heq_motive {β : STower.Circuit Out' → Type*} {D D' : STower.Circuit Out'} (e : D = D')
    {x : β D} {x' : β D'} (h : HEq x x') (P : ∀ D, β D → Prop) (hP : P D' x') : P D x := by
  subst e
  cases h
  exact hP

end Transport

/-! ### The levels of the feed-forward tower as input towers -/

section Native

variable {Out : Type} (A : FCircuit Out) (ρ : Matrix (A.C.Q → F2) (A.C.Q → F2) ℂ)

/-- **The level-`0` fault path** of a fault path of the level `k` of the feed-forward tower: the
bad locations of Procedure 14.1 at every level (as `QIn.cbadI`; it does not see the gates
chosen by the controller). -/
noncomputable def cbadN : (k : ℕ) → Finset (ilevel A ρ k).B.L → Finset A.C.L
  | 0, Φ => Φ
  | k + 1, Φ => cbadN k (badX (ilevel A ρ k).B.nodup Φ)

/-- **The encoded input of the level `k`**: the input vector encoded `k` times (the vector form
of the input of `MTower.ilevel`). -/
noncomputable def encN : (k : ℕ) → ((A.C.Q → F2) → ℂ) → ((ilevel A ρ k).B.Q → F2) → ℂ
  | 0, φ => φ
  | k + 1, φ => encM (ilevel A ρ k).B.prog *ᵥ encN k φ

/-- The logical record decoded by the decoder of the slice `κ` from a configuration. -/
noncomputable def recN (κ : A.C.L → Bool) (k : ℕ) :
    Cfg (ilevel A ρ k).B.L (ilevel A ρ k).B.Q → A.C.L → Bool :=
  fun p => (ilevel A ρ k).roK κ (regRec (ilevel A ρ k).B.prog p.1)

/-- **The circuit `A` with the gates chosen on the logical record `κ`**, read out by its record:
the slice of the level `0` of the feed-forward tower. -/
abbrev base (κ : A.C.L → Bool) : STower.Circuit (A.C.L → Bool) :=
  reflag A.C (A.had κ) (A.ph κ) fun r => r

/-- **The slices of the feed-forward tower are input towers**: the level-`k` circuit with the
gates chosen on `κ` is the level `k` of the tower `MTower.towerI` of the circuit with the gates
chosen on `κ`. -/
theorem slice_eq_towerI (κ : A.C.L → Bool) :
    ∀ k, (ilevel A ρ k).slice κ = towerI (base A κ) k
  | 0 => rfl
  | k + 1 => congrArg sft (slice_eq_towerI κ k)

theorem cbadN_heq (κ : A.C.L → Bool) :
    ∀ k, HEq (cbadN A ρ k) (cbadI (base A κ) k)
  | 0 => HEq.rfl
  | k + 1 => heq_badX (slice_eq_towerI A ρ κ k) (cbadN_heq κ k)

theorem encN_heq (κ : A.C.L → Bool) (ψ : (A.C.Q → F2) → ℂ) :
    ∀ k, HEq (encN A ρ k ψ) (encVI (base A κ) k ψ)
  | 0 => HEq.rfl
  | k + 1 => heq_encM (slice_eq_towerI A ρ κ k) (encN_heq κ ψ k)

theorem roK_heq (κ : A.C.L → Bool) :
    ∀ k, HEq ((ilevel A ρ k).roK κ) (decI (base A κ) k)
  | 0 => HEq.rfl
  | k + 1 => heq_decRecS (slice_eq_towerI A ρ κ k) (roK_heq κ k)

theorem recN_heq (κ : A.C.L → Bool) (k : ℕ) :
    HEq (recN A ρ κ k) (recI (base A κ) k) :=
  heq_regRec (slice_eq_towerI A ρ κ k) (roK_heq A ρ κ k)

end Native

/-! ### The facts of the branches, transported to the slices -/

section Branch

variable {Out' : Type} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- **The good part of a noisy circuit factorizes**: for every coherent noise with
outcome-independent ideal bath dynamics, the outcome distribution (read through `rec`) of the
sum of the fault-path operators with empty level-`0` image (through `bad`) applied to the input
`enc ⊗ h₀` is a constant times `P`. -/
def FactorAt (D : STower.Circuit Out') (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (q : ℝ) {X R : Type} [DecidableEq X] [DecidableEq R] (bad : Finset D.L → Finset X)
    (enc : (D.Q → F2) → ℂ) (rec : Cfg D.L D.Q → R) (P : R → ℝ) : Prop :=
  ∀ N : QNoise D H q, N.BathIndep → ∀ h₀ : H, ∃ c : ℝ, ∀ r,
    outDistQ rec (∑ Φ with bad Φ = ∅, N.pathOp Φ (vec 0 enc h₀)) r = c * P r

theorem FactorAt.of_eq {D D' : STower.Circuit Out'} (e : D = D') {q : ℝ} {X R : Type}
    [DecidableEq X] [DecidableEq R] {bad : Finset D.L → Finset X} {bad' : Finset D'.L → Finset X}
    {enc : (D.Q → F2) → ℂ} {enc' : (D'.Q → F2) → ℂ} {rec : Cfg D.L D.Q → R}
    {rec' : Cfg D'.L D'.Q → R} {P : R → ℝ} (h1 : HEq bad bad') (h2 : HEq enc enc')
    (h3 : HEq rec rec') (h : FactorAt D' H q bad' enc' rec' P) : FactorAt D H q bad enc rec P := by
  subst e
  cases h1
  cases h2
  cases h3
  exact h

/-- **Lemma 15.7 in operator form on encoded inputs, distribution form** (from
`QIn.gram_runsI`): the good part of the level-`L` input tower of any Clifford circuit `S` on the
encoded input `ψ` has a decoded record distribution proportional to the Born rule of `S` on
`ψ`. -/
theorem factorAt_towerI (S : STower.Circuit Out') (L : ℕ) (q : ℝ) (ψ : (S.Q → F2) → ℂ) :
    FactorAt (towerI S L) H q (cbadI S L) (encVI S L ψ) (recI S L)
      (recDistI S (vecMulVec ψ (star ψ)) 0) := by
  intro N hB h₀
  set T : Set (Cfg (towerI S L).L (towerI S L).Q → ℂ) := {ξ | ∃ Φ : Finset (towerI S L).L,
    cbadI S L Φ = ∅ ∧ ∃ M ∈ Frames (towerI S L) Φ, ξ = runI S L M ψ}
  have hT : ∀ ξ ∈ T, ∀ ξ' ∈ T, ∃ c : ℂ, ∀ o, gramQ (recI S L) ξ ξ' o =
      c * recDistI S (vecMulVec ψ (star ψ)) 0 o := by
    rintro _ ⟨Φ, hΦ, M, hM, rfl⟩ _ ⟨Φ', hΦ', M', hM', rfl⟩
    obtain ⟨κ, hκ⟩ := gram_runsI hΦ hΦ' hM hM'
    exact ⟨κ, fun o => by rw [hκ, dot_gE]⟩
  refine factor_of_gram (recI S L) hT (Submodule.sum_mem _ fun Φ hΦ => ?_)
  have h := pathOp_mem_runSpanF N hB Φ (cfgOf (encVI S L ψ)) h₀
  rw [← vec_eq_tensV] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨_, ⟨M, hM, rfl⟩, h, rfl⟩
  exact ⟨_, ⟨Φ, (mem_filter.mp hΦ).2, M, hM, rfl⟩, h, rfl⟩

variable {Out : Type} (A : FCircuit Out) (ρ : Matrix (A.C.Q → F2) (A.C.Q → F2) ℂ)

/-- **Lemma 15.7 on the slices of the feed-forward tower**: for every logical record `κ`, the
good part of the level `L` with the gates chosen on `κ`, on the encoded input `ψ`, read by the
decoder of `κ`, has a distribution proportional to the Born rule of the circuit with the gates
chosen on `κ`. -/
theorem factorAt_slice (L : ℕ) (q : ℝ) (κ : A.C.L → Bool) (ψ : (A.C.Q → F2) → ℂ) :
    FactorAt ((ilevel A ρ L).slice κ) H q (cbadN A ρ L) (encN A ρ L ψ) (recN A ρ κ L)
      (recDistI (base A κ)
        (vecMulVec ψ (star ψ) : Matrix (A.C.Q → F2) (A.C.Q → F2) ℂ) 0) :=
  FactorAt.of_eq (slice_eq_towerI A ρ κ L) (cbadN_heq A ρ κ L) (encN_heq A ρ κ ψ L)
    (recN_heq A ρ κ L) (factorAt_towerI (base A κ) L q ψ)

/-- **Lemma 15.7's level reduction for the feed-forward tower**: the fault paths with a
nonempty level-`0` image sum to at most `(1 + p_L) ^ T - 1`, for every locally bounded family. -/
theorem norm_sum_cbadN_ne_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] (L : ℕ)
    {q₀ : ℝ} (hq₀ : 0 ≤ q₀) (hsmall : (1 + 4 * q₀) ^ 810 ≤ 2)
    (hth : q₀ ≤ thresholdRate cohS 1) (Wt : Finset (ilevel A ρ L).B.L → E)
    (hW : IsLocallyBounded Wt fun _ => q₀) :
    ‖∑ Φ with cbadN A ρ L Φ ≠ ∅, Wt Φ‖ ≤
      (1 + NonMarkovianLevel.towerRate cohS 1 q₀ L) ^ Fintype.card A.C.L - 1 :=
  heq_motive (β := fun D : STower.Circuit (A.C.L → Bool) => Finset D.L → Finset A.C.L)
    (slice_eq_towerI A ρ 0 L) (cbadN_heq A ρ 0 L)
    (fun D f => ∀ Wt : Finset D.L → E, IsLocallyBounded Wt (fun _ => q₀) →
      ‖∑ Φ with f Φ ≠ ∅, Wt Φ‖ ≤
        (1 + NonMarkovianLevel.towerRate cohS 1 q₀ L) ^ Fintype.card A.C.L - 1)
    (fun Wt hW => norm_sum_cbadI_ne_le _ hq₀ hsmall hth L Wt hW) Wt hW

/-- The encoded input has norm one. -/
theorem sum_norm_encN {ψ : (A.C.Q → F2) → ℂ} (hψ : ∑ y, ‖ψ y‖ ^ 2 = 1) (L : ℕ) :
    ∑ y, ‖encN A ρ L ψ y‖ ^ 2 = 1 :=
  heq_motive (β := fun D : STower.Circuit (A.C.L → Bool) => (D.Q → F2) → ℂ)
    (slice_eq_towerI A ρ 0 L) (encN_heq A ρ 0 ψ L) (fun _ x => ∑ y, ‖x y‖ ^ 2 = 1)
    (sum_norm_encVI (base A 0) hψ L)

end Branch

/-! ### Theorem 15.5 for Clifford circuits with feed-forward -/

section Main

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

omit [InnerProductSpace ℂ H] in
/-- The outcome distribution through a classical post-processing of the readout. -/
theorem outDistQ_comp {X O O' : Type} [Fintype X] [Fintype O] [DecidableEq O] [DecidableEq O']
    (f : X → O) (g : O → O') (Ψ : StateSp X H) (o : O') :
    outDistQ (fun p => g (f p)) Ψ o = ∑ r, if g r = o then outDistQ f Ψ r else 0 := by
  unfold outDistQ
  simp only [sum_filter]
  have e : ∀ r, (if g r = o then ∑ p, (if f p = r then ‖Ψ p‖ ^ 2 else 0) else 0) =
      ∑ p, if f p = r then (if g (f p) = o then ‖Ψ p‖ ^ 2 else 0) else 0 := by
    intro r
    split_ifs with hr
    · exact sum_congr rfl fun p _ => by split_ifs with h1 h2 <;> simp_all
    · exact (sum_eq_zero fun p _ => by split_ifs with h1 h2 <;> simp_all).symm
  rw [sum_congr rfl fun r _ => e r, sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_ite_eq, ite_eq_left (mem_univ _)]

variable {Out : Type}

/-- The adaptive Born law of a circuit with feed-forward is a probability distribution. -/
theorem isProbDist_adaptLaw [Fintype Out] [DecidableEq Out] (A : FCircuit Out)
    {ρ : Matrix (A.C.Q → F2) (A.C.Q → F2) ℂ} (hρ : IsDensity ρ) : IsProbDist (A.adaptLaw ρ) := by
  rw [← anoisyI_level_zero_ideal hρ]
  exact (anoisyI _ _).isProbDist_ideal

/-- The level `0` of the feed-forward tower on the logical record `κ` has the Born rule of the
circuit with the gates chosen on `κ`. -/
theorem recDistI_slice (A : FCircuit Out) (ρ : Matrix (A.C.Q → F2) (A.C.Q → F2) ℂ)
    (κ : A.C.L → Bool) (F : A.C.L → Fault) (r : A.C.L → Bool) :
    recDistI (base A κ) ρ F r =
      recDistI (reflag A.C (A.had κ) (A.ph κ) A.C.readout) ρ F r :=
  rfl

/-- The Born probabilities of the records under feed-forward sum to one. -/
theorem sum_recDistI_slice [Finite Out] (A : FCircuit Out) {ρ : Matrix (A.C.Q → F2) (A.C.Q → F2) ℂ}
    (hρ : IsDensity ρ) : ∑ r, recDistI (base A r) ρ 0 r = 1 := by
  classical
  have := Fintype.ofFinite Out
  have h := (isProbDist_adaptLaw A hρ).sum_eq_one
  unfold FCircuit.adaptLaw at h
  rw [sum_comm] at h
  simp only [sum_ite_eq, mem_univ, ite_true] at h
  simp only [recDistI_slice]
  exact h

variable [Fintype Out] [DecidableEq Out] [Nontrivial H]

/-- `QFF.statDist_ff_le` with the input density matrix named. -/
theorem statDist_ff_le_aux (A : FCircuit Out) {ψ : (A.C.Q → F2) → ℂ}
    (hψ : ∑ y, ‖ψ y‖ ^ 2 = 1) {ρ : Matrix (A.C.Q → F2) (A.C.Q → F2) ℂ}
    (hρψ : ρ = vecMulVec ψ (star ψ)) (L : ℕ) {q₀ : ℝ} (hq₀ : 0 ≤ q₀)
    (hsmall : (1 + 4 * q₀) ^ 810 ≤ 2) (hth : q₀ ≤ thresholdRate cohS 1)
    (N : FFNoise (ilevel A ρ L) H q₀) (hN : ∀ κ, (N.N κ).IsIsometric)
    (hB : ∀ κ, (N.N κ).BathIndep) (h₀ : H) (hn₀ : ‖h₀‖ = 1) :
    totalVariationDistance (outDistQ (fun p => A.C.readout ((ilevel A ρ L).dec
        (regRec (ilevel A ρ L).B.prog p.1))) (N.evolution (vec 0 (encN A ρ L ψ) h₀)))
      (A.adaptLaw ρ) ≤
      2 * ((1 + NonMarkovianLevel.towerRate cohS 1 q₀ L) ^ Fintype.card A.C.L - 1) *
        (1 + ((1 + NonMarkovianLevel.towerRate cohS 1 q₀ L) ^ Fintype.card A.C.L - 1)) := by
  have hρ : IsDensity ρ := hρψ ▸ QIn.isDensity_pure hψ
  have hg : IGood A (ilevel A ρ L) := igood_level hρ L
  set ε := (1 + NonMarkovianLevel.towerRate cohS 1 q₀ L) ^ Fintype.card A.C.L - 1 with hεdef
  have hε0 : 0 ≤ ε := by
    have := NonMarkovianLevel.towerRate_nonneg (t := 1) cohS_pos hq₀ L
    have : (1 : ℝ) ≤ (1 + NonMarkovianLevel.towerRate cohS 1 q₀ L) ^ Fintype.card A.C.L :=
      one_le_pow₀ (by linarith)
    linarith
  set v : StateSp (Cfg (ilevel A ρ L).B.L (ilevel A ρ L).B.Q) H := vec 0 (encN A ρ L ψ) h₀
    with hvdef
  have hv1 : ‖v‖ = 1 := by
    have h := norm_vec_zero (L := (ilevel A ρ L).B.L) (encN A ρ L ψ) h₀
    rw [sum_norm_encN A ρ hψ L, hn₀, one_pow, one_mul] at h
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).mp (h.trans (one_pow 2).symm)
  have hvc : ClearOff (fun _ => False) v := vec_zero_clearOff _ _
  have hbad := norm_sum_cbadN_ne_le A ρ L hq₀ hsmall hth
    (E := CoherentTower.Op (Cfg (ilevel A ρ L).B.L (ilevel A ρ L).B.Q) H)
  -- the feed-forward evolution: good and bad part
  set Gf := ∑ Φ with cbadN A ρ L Φ = ∅, N.pathOp Φ v with hGf
  set Bf := ∑ Φ with cbadN A ρ L Φ ≠ ∅, N.pathOp Φ v with hBf
  have hev : N.evolution v = Gf + Bf := by
    rw [← (N.sum_pathOp_and_isLocallyBounded hg).1, _root_.sum_apply]
    exact (sum_filter_add_sum_filter_not _ _ _).symm
  have hn : ‖Gf + Bf‖ = 1 := by rw [← hev, N.norm_evolution hg hN hvc, hv1]
  have hb : ‖Bf‖ ≤ ε := by
    have e : Bf = (∑ Φ with cbadN A ρ L Φ ≠ ∅, N.pathOp Φ) v := by
      rw [hBf, _root_.sum_apply]
    rw [e]
    refine ((ContinuousLinearMap.le_opNorm _ v)).trans ?_
    rw [hv1, mul_one]
    exact hbad _ (N.sum_pathOp_and_isLocallyBounded hg).2
  have hG1 : ‖Gf‖ ≤ 1 + ε := by
    have h := norm_sub_le (Gf + Bf) Bf
    rw [add_sub_cancel_right, hn] at h
    linarith
  -- the branches
  set Gb : (A.C.L → Bool) → StateSp (Cfg (ilevel A ρ L).B.L (ilevel A ρ L).B.Q) H :=
    fun κ => ∑ Φ with cbadN A ρ L Φ = ∅, (N.N κ).pathOp Φ v with hGb
  set P : (A.C.L → Bool) → ℝ := fun r => recDistI (base A r) ρ 0 r with hP
  have hfac : ∀ κ, ∃ c : ℝ, ∀ r, outDistQ (recN A ρ κ L) (Gb κ) r =
      c * recDistI (base A κ) ρ 0 r := by
    intro κ
    have h := factorAt_slice A ρ L q₀ κ ψ (N.N κ) (hB κ) h₀
    rw [← hρψ] at h
    exact h
  choose c hc using hfac
  have hcb : ∀ κ, |c κ - 1| ≤ ε * (2 + ε) := by
    intro κ
    have hsum : c κ = ‖Gb κ‖ ^ 2 := by
      rw [← sum_outDistQ (recN A ρ κ L) (Gb κ)]
      simp only [hc]
      have h1 := sum_recDistI_eq_one (base A κ) hρ 0
      calc c κ = c κ * 1 := (mul_one _).symm
        _ = _ := by rw [← h1, Finset.mul_sum]
    set Bκ := ∑ Φ with cbadN A ρ L Φ ≠ ∅, (N.N κ).pathOp Φ v with hBκ
    have hevκ : (N.N κ).evolution v = Gb κ + Bκ := by
      rw [← (N.N κ).sum_pathOp_and_isLocallyBounded.1, _root_.sum_apply]
      exact (sum_filter_add_sum_filter_not _ _ _).symm
    have hnκ : ‖Gb κ + Bκ‖ = 1 := by rw [← hevκ, norm_evolution_of_clear _ (hN κ) hvc, hv1]
    have hbκ : ‖Bκ‖ ≤ ε := by
      have e : Bκ = (∑ Φ with cbadN A ρ L Φ ≠ ∅, (N.N κ).pathOp Φ) v := by
        rw [hBκ, _root_.sum_apply]
      rw [e]
      refine ((ContinuousLinearMap.le_opNorm _ v)).trans ?_
      rw [hv1, mul_one]
      exact hbad _ (N.N κ).sum_pathOp_and_isLocallyBounded.2
    have h1 : |‖Gb κ‖ - 1| ≤ ε := by
      have h := abs_norm_sub_norm_le (Gb κ + Bκ) (Gb κ)
      rw [hnκ, add_sub_cancel_left, abs_sub_comm] at h
      exact h.trans hbκ
    rw [hsum]
    have e : ‖Gb κ‖ ^ 2 - 1 = (‖Gb κ‖ - 1) * (‖Gb κ‖ - 1 + 2) := by ring
    rw [e, abs_mul]
    have h2 : |‖Gb κ‖ - 1 + 2| ≤ ε + 2 := (abs_add_le _ _).trans (by
      rw [abs_two]; linarith)
    calc |‖Gb κ‖ - 1| * |‖Gb κ‖ - 1 + 2| ≤ ε * (ε + 2) :=
          mul_le_mul h1 h2 (abs_nonneg _) hε0
      _ = ε * (2 + ε) := by ring
  -- causality: the good part of the feed-forward evolution is that of the decoded branch
  have hcaus : ∀ p, Gf p = Gb ((ilevel A ρ L).dec (regRec (ilevel A ρ L).B.prog p.1)) p := by
    intro p
    rw [hGf, hGb, QCoh.sum_apply', QCoh.sum_apply']
    exact sum_congr rfl fun Φ _ => N.pathOp_apply hg Φ v p
  have hrec : ∀ r, outDistQ (fun p => (ilevel A ρ L).dec (regRec (ilevel A ρ L).B.prog p.1)) Gf r =
      c r * P r := by
    intro r
    rw [← hc r r]
    unfold outDistQ
    have e : ∀ p : Cfg (ilevel A ρ L).B.L (ilevel A ρ L).B.Q,
        (ilevel A ρ L).dec (regRec (ilevel A ρ L).B.prog p.1) = r ↔ recN A ρ r L p = r :=
      fun p => by
      rw [eq_comm, ← ILevel.roK_eq_iff hg]
      rfl
    rw [Finset.filter_congr fun p _ => e p]
    refine sum_congr rfl fun p hp => ?_
    rw [hcaus p, (e p).mpr (mem_filter.mp hp).2]
  -- the estimate
  have hPn : ∀ r, 0 ≤ P r := fun r => recDistI_nonneg (base A r) hρ.psd 0 r
  have hP1 : ∑ r, P r = 1 := sum_recDistI_slice A hρ
  have hadapt : ∀ x, A.adaptLaw ρ x = ∑ r, if A.C.readout r = x then P r else 0 := by
    intro x
    unfold FCircuit.adaptLaw
    simp only [hP, recDistI_slice]
  set f : Cfg (ilevel A ρ L).B.L (ilevel A ρ L).B.Q → A.C.L → Bool :=
    fun p => (ilevel A ρ L).dec (regRec (ilevel A ρ L).B.prog p.1) with hf
  have hGx : ∀ x, outDistQ (fun p => A.C.readout (f p)) Gf x =
      ∑ r, if A.C.readout r = x then c r * P r else 0 := by
    intro x
    rw [outDistQ_comp f A.C.readout Gf x]
    exact sum_congr rfl fun r _ => by rw [hrec r]
  have h1 := sum_abs_outDistQ_add_sub_le (fun p => A.C.readout (f p)) Gf Bf
  have h2 : ∑ x, |outDistQ (fun p => A.C.readout (f p)) Gf x - A.adaptLaw ρ x| ≤
      ε * (2 + ε) := by
    calc ∑ x, |outDistQ (fun p => A.C.readout (f p)) Gf x - A.adaptLaw ρ x|
          ≤ ∑ x, ∑ r, if A.C.readout r = x then |c r - 1| * P r else 0 := by
          refine sum_le_sum fun x _ => ?_
          rw [hGx, hadapt, ← sum_sub_distrib]
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r _ => ?_)
          split_ifs
          · rw [← sub_one_mul, abs_mul, abs_of_nonneg (hPn r)]
          · simp
      _ = ∑ r, |c r - 1| * P r := by
          rw [sum_comm]
          exact sum_congr rfl fun r _ => by rw [sum_ite_eq, ite_eq_left (mem_univ _)]
      _ ≤ ∑ r, ε * (2 + ε) * P r :=
          sum_le_sum fun r _ => mul_le_mul_of_nonneg_right (hcb r) (hPn r)
      _ = ε * (2 + ε) := by rw [← Finset.mul_sum, hP1, mul_one]
  have hb' : ‖Bf‖ * (2 * ‖Gf‖ + ‖Bf‖) ≤ ε * (2 * (1 + ε) + ε) := by gcongr
  rw [hev]
  simp only [totalVariationDistance_eq_half_mul]
  calc 1 / 2 * ∑ x, |outDistQ (fun p => A.C.readout (f p)) (Gf + Bf) x - A.adaptLaw ρ x|
        ≤ 1 / 2 * ∑ x, (|outDistQ (fun p => A.C.readout (f p)) (Gf + Bf) x -
            outDistQ (fun p => A.C.readout (f p)) Gf x| +
          |outDistQ (fun p => A.C.readout (f p)) Gf x - A.adaptLaw ρ x|) := by
        gcongr with x
        exact abs_sub_le _ _ _
    _ ≤ 1 / 2 * (ε * (2 * (1 + ε) + ε) + ε * (2 + ε)) := by
        rw [sum_add_distrib]
        gcongr
        exact h1.trans hb'
    _ = 2 * ε * (1 + ε) := by ring

/-- **Theorem 15.5 for Clifford circuits with classical feed-forward on encoded inputs, under
coherent noise** (Clifford + `T` by injection of encoded magic states). Let `A` be a Clifford
circuit with causal feed-forward (`MTower.FCircuit`: the gates of a location chosen on the
outcomes of smaller rank, e.g. the `S` correction of a `T` injection), `ψ` a unit input vector
(magic states on the magic qubits), supplied noiselessly encoded `L` times. Let the level `L`
of the feed-forward tower (`MTower.ilevel`) run under coherent non-Markovian noise with a shared
bath (`QFF.FFNoise`: on every branch an isometric `QCoh.QNoise` of amplitude `q₀` below the
threshold, with outcome-independent ideal bath dynamics, causal in the branch), its controller
decoding the logical record in time order and choosing the gates. Then the outcome distribution
(the readout of the decoded record) is within statistical distance `2 ε (1 + ε)` of the adaptive
Born law of `A` on `ψ`, `ε = (1 + p_L) ^ T - 1`, `p_L = p_th (q₀ / p_th) ^ (2 ^ L)`,
`p_th = 1 / 10484640`, `T` the number of locations of `A`, **independently of the number of
branches**. -/
theorem statDist_ff_le (A : FCircuit Out) {ψ : (A.C.Q → F2) → ℂ} (hψ : ∑ y, ‖ψ y‖ ^ 2 = 1)
    (L : ℕ) {q₀ : ℝ} (hq₀ : 0 ≤ q₀) (hsmall : (1 + 4 * q₀) ^ 810 ≤ 2)
    (hth : q₀ ≤ thresholdRate cohS 1) (N : FFNoise (ilevel A (vecMulVec ψ (star ψ)) L) H q₀)
    (hN : ∀ κ, (N.N κ).IsIsometric) (hB : ∀ κ, (N.N κ).BathIndep) (h₀ : H) (hn₀ : ‖h₀‖ = 1) :
    totalVariationDistance (outDistQ (fun p => A.C.readout ((ilevel A (vecMulVec ψ (star ψ)) L).dec
        (regRec (ilevel A (vecMulVec ψ (star ψ)) L).B.prog p.1)))
        (N.evolution (vec 0 (encN A (vecMulVec ψ (star ψ)) L ψ) h₀)))
      (A.adaptLaw (vecMulVec ψ (star ψ))) ≤
      2 * ((1 + NonMarkovianLevel.towerRate cohS 1 q₀ L) ^ Fintype.card A.C.L - 1) *
        (1 + ((1 + NonMarkovianLevel.towerRate cohS 1 q₀ L) ^ Fintype.card A.C.L - 1)) :=
  statDist_ff_le_aux A hψ rfl L hq₀ hsmall hth N hN hB h₀ hn₀

end Main

/-! ### The threshold and the overhead -/

section Threshold

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Nontrivial H]
variable {Out : Type} [Fintype Out] [DecidableEq Out]

/-- **Theorem 15.5 with feed-forward, the threshold**: for every coherent amplitude
`q₀ < 1 / 10484640` and every `δ > 0`, from some level on, every isometric causal coherent noise
with feed-forward of amplitude `q₀` with outcome-independent ideal bath dynamics gives, for every
unit input `ψ` (magic states included), an outcome distribution within statistical distance `δ`
of the adaptive Born law of `A` on `ψ`. -/
theorem exists_level_statDist_ff_le (A : FCircuit Out) {q₀ : ℝ} (hq₀ : 0 ≤ q₀)
    (hlt : q₀ < 1 / 10484640) {δ : ℝ} (hδ : 0 < δ) :
    ∃ L₀, ∀ L ≥ L₀, ∀ ψ : (A.C.Q → F2) → ℂ, ∑ y, ‖ψ y‖ ^ 2 = 1 →
      ∀ N : FFNoise (ilevel A (vecMulVec ψ (star ψ)) L) H q₀, (∀ κ, (N.N κ).IsIsometric) →
        (∀ κ, (N.N κ).BathIndep) → ∀ h₀ : H, ‖h₀‖ = 1 →
          totalVariationDistance (outDistQ (fun p => A.C.readout ((ilevel A (vecMulVec ψ (star ψ))
              L).dec
              (regRec (ilevel A (vecMulVec ψ (star ψ)) L).B.prog p.1)))
              (N.evolution (vec 0 (encN A (vecMulVec ψ (star ψ)) L ψ) h₀)))
            (A.adaptLaw (vecMulVec ψ (star ψ))) ≤ δ := by
  have hth : q₀ < thresholdRate cohS 1 := by rw [thresholdRate_cohS]; exact hlt
  set η := min 1 (δ / 4) with hη
  have hη0 : 0 < η := lt_min one_pos (by positivity)
  obtain ⟨L₀, hL₀⟩ := NonMarkovianLevel.exists_level_tower_lt cohS_pos one_ne_zero hq₀ hth
    (Fintype.card A.C.L) hη0
  refine ⟨L₀, fun L hL ψ hψ N hN hB h₀ hn₀ => ?_⟩
  refine (statDist_ff_le A hψ L hq₀ (small_cohS hq₀ hlt.le) hth.le N hN hB h₀ hn₀).trans ?_
  set e := (1 + NonMarkovianLevel.towerRate cohS 1 q₀ L) ^ Fintype.card A.C.L - 1
  have he : e < η := hL₀ L hL
  have he0 : 0 ≤ e := by
    have := NonMarkovianLevel.towerRate_nonneg (t := 1) cohS_pos hq₀ L
    have : (1 : ℝ) ≤ (1 + NonMarkovianLevel.towerRate cohS 1 q₀ L) ^ Fintype.card A.C.L :=
      one_le_pow₀ (by linarith)
    simp only [e]
    linarith
  have h1 : η ≤ 1 := min_le_left _ _
  have h2 : η ≤ δ / 4 := min_le_right _ _
  nlinarith

/-- **Theorem 15.5 with feed-forward and its overhead** (Gottesman, Theorem 15.5: "the overhead
is polylogarithmic in `T / ε`"): for every Clifford circuit with causal feed-forward `A` of `T`
locations, every coherent amplitude `0 < q < 1 / 10484640` and every accuracy `0 < δ ≤ 1`, there
is a level `L` at which every isometric causal coherent noise with feed-forward of amplitude `q`
with outcome-independent ideal bath dynamics, on every encoded unit input, gives an outcome
distribution within statistical distance `4 δ` of the adaptive Born law, and the level-`L`
circuit has at most `450 x ^ (log₂ 450) T` locations,
`x = max 1 (log (e T / (c δ)) / log (1 / (c q)))`, `c = 10484640`. -/
theorem exists_level_polylog_statDist_ff (A : FCircuit Out) {q : ℝ} (hq : 0 < q)
    (hq1 : q < 1 / 10484640) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ L : ℕ, (∀ ψ : (A.C.Q → F2) → ℂ, ∑ y, ‖ψ y‖ ^ 2 = 1 →
      ∀ N : FFNoise (ilevel A (vecMulVec ψ (star ψ)) L) H q, (∀ κ, (N.N κ).IsIsometric) →
        (∀ κ, (N.N κ).BathIndep) → ∀ h₀ : H, ‖h₀‖ = 1 →
          totalVariationDistance (outDistQ (fun p => A.C.readout ((ilevel A (vecMulVec ψ (star ψ))
              L).dec
              (regRec (ilevel A (vecMulVec ψ (star ψ)) L).B.prog p.1)))
              (N.evolution (vec 0 (encN A (vecMulVec ψ (star ψ)) L ψ) h₀)))
            (A.adaptLaw (vecMulVec ψ (star ψ))) ≤ 4 * δ) ∧
      ∀ ρ : Matrix (A.C.Q → F2) (A.C.Q → F2) ℂ, (Fintype.card (ilevel A ρ L).B.L : ℝ) ≤ 450 *
        max 1 (Real.log (Real.exp 1 * Fintype.card A.C.L / (10484640 * δ)) /
          Real.log (1 / (10484640 * q))) ^ Real.logb 2 450 * Fintype.card A.C.L := by
  set x := max 1 (Real.log (Real.exp 1 * Fintype.card A.C.L / (10484640 * δ)) /
    Real.log (1 / (10484640 * q))) with hx
  have hx1 : 1 ≤ x := le_max_left _ _
  refine ⟨⌈Real.logb 2 x⌉₊, fun ψ hψ N hN hB h₀ hn₀ => ?_, fun ρ => ?_⟩
  · have hth : q ≤ thresholdRate cohS 1 := by rw [thresholdRate_cohS]; exact hq1.le
    have h := statDist_ff_le A hψ _ hq.le (small_cohS hq.le hq1.le) hth N hN hB h₀ hn₀
    have he := polylog_level_le (Fintype.card A.C.L) hq hq1 hδ hδ1
    set e := (1 + NonMarkovianLevel.towerRate cohS 1 q ⌈Real.logb 2 x⌉₊) ^
      Fintype.card A.C.L - 1 with he_def
    have he0 : 0 ≤ e := by
      have := NonMarkovianLevel.towerRate_nonneg (t := 1) cohS_pos hq.le ⌈Real.logb 2 x⌉₊
      have : (1 : ℝ) ≤ (1 + NonMarkovianLevel.towerRate cohS 1 q ⌈Real.logb 2 x⌉₊) ^
          Fintype.card A.C.L := one_le_pow₀ (by linarith)
      simp only [e]
      linarith
    refine h.trans ?_
    nlinarith
  · have h1 : (Fintype.card (ilevel A ρ ⌈Real.logb 2 x⌉₊).B.L : ℝ) ≤
        ((450 ^ ⌈Real.logb 2 x⌉₊ : ℕ) : ℝ) * Fintype.card A.C.L := by
      exact_mod_cast card_ilevel_le ρ _
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
    have h2 := pow_natCeil_logb_le one_lt_two (by norm_num : (1 : ℝ) ≤ 450) hx1
    push_cast
    exact h2

end Threshold

/-! ### The `T` gate by injection under coherent over-rotations -/

section Rot

variable {Out : Type} {A : FCircuit Out}

theorem opOf_slice (lv : ILevel A) (κ : A.C.L → Bool) (l : lv.B.L) :
    opOf (lv.slice κ) l = opOf lv.B l :=
  rfl

theorem idealK_slice (lv : ILevel A) {κ κ' : A.C.L → Bool} {l : lv.B.L}
    (h1 : lv.hadK κ l = lv.hadK κ' l) (h2 : lv.phK κ l = lv.phK κ' l) (op : Op lv.B.Q)
    (b : Bool) : idealK (lv.slice κ) (l, op) b = idealK (lv.slice κ') (l, op) b := by
  change skraus (lv.B.basis l) (lv.hadK κ l) (lv.phK κ l) (lv.B.dg l) op 0 b =
    skraus (lv.B.basis l) (lv.hadK κ' l) (lv.phK κ' l) (lv.B.dg l) op 0 b
  rw [h1, h2]

/-- **Coherent over-rotations with feed-forward** (Section 15.1.1): on every branch, every
location of the slice is followed by `exp(-i θ Z)` on its first qubit (`QCoh.rotNoise`), the
bath idle. Causal since the gates are (`MTower.IGood.flags`). -/
noncomputable def rotFF (lv : ILevel A) (hg : IGood A lv) (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (θ : ℝ) : FFNoise lv H (Real.sqrt (2 - 2 * Real.cos θ)) where
  N κ := rotNoise (lv.slice κ) θ
  causal κ κ' l h := by
    obtain ⟨h1, h2⟩ := hg.flags κ κ' l h
    constructor
    · change slotOp l (fun b => zRot θ (opQ (opOf (lv.slice κ) l)) *
          idealK (lv.slice κ) (l, opOf (lv.slice κ) l) b) (fun _ => ContinuousLinearMap.id ℂ H) =
        slotOp l (fun b => zRot θ (opQ (opOf (lv.slice κ') l)) *
          idealK (lv.slice κ') (l, opOf (lv.slice κ') l) b) (fun _ => ContinuousLinearMap.id ℂ H)
      simp only [opOf_slice, idealK_slice lv h1 h2]
    · change slotOp l (fun b => idealK (lv.slice κ) (l, opOf (lv.slice κ) l) b)
          (fun _ => ContinuousLinearMap.id ℂ H) =
        slotOp l (fun b => idealK (lv.slice κ') (l, opOf (lv.slice κ') l) b)
          (fun _ => ContinuousLinearMap.id ℂ H)
      simp only [opOf_slice, idealK_slice lv h1 h2]

theorem sum_norm_psiA : ∑ y, ‖MTower.psiA y‖ ^ 2 = 1 := by
  have h := isDensity_rhoA.trace_eq
  rw [rhoA, Matrix.trace_vecMulVec] at h
  have h' := congrArg Complex.re h
  rwa [re_dotProduct_star', Complex.one_re] at h'

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Nontrivial H]

/-- **Theorem 15.5 for the `T` gate by injection under coherent over-rotations** (concrete
instance): the circuit `MTower.tInj` (prepare `|+⟩`, inject `T` from the magic qubit in
`|A⟩ = T |+⟩` by a `CNOT` and a `Z` measurement, apply `S` **when the decoded outcome is `1`**,
apply `S†`, measure in the `X` basis), its input `|0⟩ ⊗ |A⟩` encoded `L` times, run on the level
`L` of the feed-forward Steane tower with every physical location followed by the over-rotation
`exp(-i θ Z)`, the controller decoding in time order and choosing the transversal `S` gates. For
every angle `|θ| < 1 / 10484640` and every `δ > 0`, from some level on the outcome distribution
is within statistical distance `δ` of `((2 + √2) / 4, (2 - √2) / 4)`: the statistics of
`T† |+⟩` measured in the `X` basis, which no stabilizer input gives and which without the
feed-forward would be uniform (`MTower.tInj_noFF`). -/
theorem exists_level_tInj_rot {θ : ℝ} (hθ : |θ| < 1 / 10484640) {δ : ℝ} (hδ : 0 < δ) :
    ∃ L₀, ∀ L ≥ L₀, ∀ h₀ : H, ‖h₀‖ = 1 →
      totalVariationDistance (outDistQ (fun p => tInj.C.readout ((ilevel tInj rhoA L).dec
          (regRec (ilevel tInj rhoA L).B.prog p.1)))
          ((rotFF (ilevel tInj rhoA L) (igood_level isDensity_rhoA L) H θ).evolution
            (vec 0 (encN tInj rhoA L MTower.psiA) h₀)))
        (fun x => if x then (2 - Real.sqrt 2) / 4 else (2 + Real.sqrt 2) / 4) ≤ δ := by
  obtain ⟨L₀, hL₀⟩ := exists_level_statDist_ff_le (H := H) tInj
    (Real.sqrt_nonneg (2 - 2 * Real.cos θ)) ((sqrt_two_sub_two_cos_le θ).trans_lt hθ) hδ
  refine ⟨L₀, fun L hL h₀ hn₀ => ?_⟩
  have h := hL₀ L hL MTower.psiA sum_norm_psiA
    (rotFF (ilevel tInj rhoA L) (igood_level isDensity_rhoA L) H θ)
    (fun κ => rotNoise_isIsometric _ θ) (fun κ => rotNoise_bathIndep _ θ) h₀ hn₀
  have e : tInj.adaptLaw (vecMulVec MTower.psiA (star MTower.psiA)) =
      fun x => if x then (2 - Real.sqrt 2) / 4 else (2 + Real.sqrt 2) / 4 := tInj_adaptLaw
  rw [e] at h
  exact h

end Rot

/-! ### Imperfect encoded inputs -/

section Robust

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Nontrivial H]

/-- The evolution with feed-forward is a contraction. -/
theorem FFNoise.norm_evolution_le {Out : Type} {A : FCircuit Out} {lv : ILevel A} {q : ℝ}
    (N : FFNoise lv H q) (hg : IGood A lv) : ‖N.evolution‖ ≤ 1 :=
  (norm_evolS_le lv.B N.V).trans (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
    fun l _ => N.norm_V_le hg l)

variable {Out : Type} [Fintype Out] [DecidableEq Out]

/-- **Theorem 15.5 with feed-forward on imperfect encoded inputs**: if the actual initial state
`Ψ₀` of computer and bath (the magic states prepared by any process, possibly entangled with the
bath) is within `η` of the ideal encoded input `|0⟩ ⊗ Enc ψ ⊗ h₀`, the outcome distribution is
within `2 ε (1 + ε) + η (2 + η) / 2` of the adaptive Born law of `A` on `ψ`. -/
theorem statDist_ff_le_of_near (A : FCircuit Out) {ψ : (A.C.Q → F2) → ℂ}
    (hψ : ∑ y, ‖ψ y‖ ^ 2 = 1) (L : ℕ) {q₀ : ℝ} (hq₀ : 0 ≤ q₀) (hsmall : (1 + 4 * q₀) ^ 810 ≤ 2)
    (hth : q₀ ≤ thresholdRate cohS 1) (N : FFNoise (ilevel A (vecMulVec ψ (star ψ)) L) H q₀)
    (hN : ∀ κ, (N.N κ).IsIsometric) (hB : ∀ κ, (N.N κ).BathIndep) (h₀ : H) (hn₀ : ‖h₀‖ = 1)
    {η : ℝ} (Ψ₀ : StateSp (Cfg (ilevel A (vecMulVec ψ (star ψ)) L).B.L
      (ilevel A (vecMulVec ψ (star ψ)) L).B.Q) H)
    (hΨ₀ : ‖Ψ₀ - vec 0 (encN A (vecMulVec ψ (star ψ)) L ψ) h₀‖ ≤ η) :
    totalVariationDistance (outDistQ (fun p => A.C.readout ((ilevel A (vecMulVec ψ (star ψ)) L).dec
        (regRec (ilevel A (vecMulVec ψ (star ψ)) L).B.prog p.1))) (N.evolution Ψ₀))
      (A.adaptLaw (vecMulVec ψ (star ψ))) ≤
      2 * ((1 + NonMarkovianLevel.towerRate cohS 1 q₀ L) ^ Fintype.card A.C.L - 1) *
        (1 + ((1 + NonMarkovianLevel.towerRate cohS 1 q₀ L) ^ Fintype.card A.C.L - 1)) +
        η * (2 + η) / 2 := by
  have hρ := QIn.isDensity_pure hψ
  have hg := igood_level hρ L
  set v : StateSp (Cfg (ilevel A (vecMulVec ψ (star ψ)) L).B.L
    (ilevel A (vecMulVec ψ (star ψ)) L).B.Q) H := vec 0 (encN A (vecMulVec ψ (star ψ)) L ψ) h₀
    with hv
  set f := fun p : Cfg (ilevel A (vecMulVec ψ (star ψ)) L).B.L
    (ilevel A (vecMulVec ψ (star ψ)) L).B.Q => A.C.readout
      ((ilevel A (vecMulVec ψ (star ψ)) L).dec
        (regRec (ilevel A (vecMulVec ψ (star ψ)) L).B.prog p.1)) with hf
  have h1 := statDist_ff_le A hψ L hq₀ hsmall hth N hN hB h₀ hn₀
  have hv1 : ‖N.evolution v‖ = 1 := by
    rw [N.norm_evolution hg hN (vec_zero_clearOff _ _)]
    have h := norm_vec_zero (L := (ilevel A (vecMulVec ψ (star ψ)) L).B.L)
      (encN A (vecMulVec ψ (star ψ)) L ψ) h₀
    rw [sum_norm_encN A _ hψ L, hn₀, one_pow, one_mul] at h
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).mp (h.trans (one_pow 2).symm)
  have hd : ‖N.evolution (Ψ₀ - v)‖ ≤ η :=
    (N.evolution.le_opNorm _).trans (by
      calc ‖N.evolution‖ * ‖Ψ₀ - v‖ ≤ 1 * η :=
            mul_le_mul (N.norm_evolution_le hg) hΨ₀ (norm_nonneg _) zero_le_one
        _ = η := one_mul η)
  have hη : 0 ≤ η := (norm_nonneg _).trans hΨ₀
  have h2 := sum_abs_outDistQ_add_sub_le f (N.evolution v) (N.evolution (Ψ₀ - v))
  rw [← map_add, add_sub_cancel, hv1] at h2
  have h3 : ‖N.evolution (Ψ₀ - v)‖ * (2 * 1 + ‖N.evolution (Ψ₀ - v)‖) ≤ η * (2 + η) := by
    have h0 := norm_nonneg (N.evolution (Ψ₀ - v))
    generalize ‖N.evolution (Ψ₀ - v)‖ = x at h0 hd ⊢
    calc x * (2 * 1 + x) ≤ η * (2 * 1 + x) := mul_le_mul_of_nonneg_right hd (by positivity)
      _ ≤ η * (2 + η) := mul_le_mul_of_nonneg_left (by linarith only [hd]) hη
  have htri : totalVariationDistance (outDistQ f (N.evolution Ψ₀)) (A.adaptLaw (vecMulVec ψ
      (star ψ))) ≤
      1 / 2 * ∑ o, |outDistQ f (N.evolution Ψ₀) o - outDistQ f (N.evolution v) o| +
        totalVariationDistance (outDistQ f (N.evolution v)) (A.adaptLaw (vecMulVec ψ (star ψ))) :=
            by
    simp only [totalVariationDistance_eq_half_mul]
    rw [← mul_add, ← sum_add_distrib]
    gcongr with o
    exact abs_sub_le _ _ _
  refine htri.trans ?_
  have h1' : totalVariationDistance (outDistQ f (N.evolution v)) (A.adaptLaw (vecMulVec ψ (star ψ)))
      ≤
      2 * ((1 + NonMarkovianLevel.towerRate cohS 1 q₀ L) ^ Fintype.card A.C.L - 1) *
        (1 + ((1 + NonMarkovianLevel.towerRate cohS 1 q₀ L) ^ Fintype.card A.C.L - 1)) := h1
  have h4 := mul_le_mul_of_nonneg_left (h2.trans h3) (by norm_num : (0 : ℝ) ≤ 1 / 2)
  generalize totalVariationDistance (outDistQ f (N.evolution v)) (A.adaptLaw (vecMulVec ψ (star ψ)))
      = a
    at h1' ⊢
  generalize 1 / 2 * ∑ o, |outDistQ f (N.evolution Ψ₀) o - outDistQ f (N.evolution v) o| = b
    at h4 ⊢
  generalize (1 + NonMarkovianLevel.towerRate cohS 1 q₀ L) ^ Fintype.card A.C.L - 1 = e
    at h1' ⊢
  linarith only [h1', h4]

end Robust

/-! ### Every Clifford + `T` circuit under coherent over-rotations -/

section RotAll

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Nontrivial H]
variable {Out : Type} [Fintype Out] [DecidableEq Out]

/-- **Theorem 15.5 for every Clifford circuit with feed-forward under coherent over-rotations**
(Section 15.1.1 with Theorem 15.5): for every angle `|θ| < 1 / 10484640` and every `δ > 0`, from
some level on, the feed-forward tower of `A` with every physical location followed by
`exp(-i θ Z)`, on every noiselessly encoded unit input `ψ`, gives an outcome distribution within
statistical distance `δ` of the adaptive Born law of `A` on `ψ`. -/
theorem exists_level_rot_ff (A : FCircuit Out) {θ : ℝ} (hθ : |θ| < 1 / 10484640) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ L₀, ∀ L ≥ L₀, ∀ ψ : (A.C.Q → F2) → ℂ, ∀ hψ : ∑ y, ‖ψ y‖ ^ 2 = 1, ∀ h₀ : H, ‖h₀‖ = 1 →
      totalVariationDistance (outDistQ (fun p => A.C.readout ((ilevel A (vecMulVec ψ (star ψ))
          L).dec
          (regRec (ilevel A (vecMulVec ψ (star ψ)) L).B.prog p.1)))
          ((rotFF (ilevel A (vecMulVec ψ (star ψ)) L)
            (igood_level (QIn.isDensity_pure (v := ψ) hψ) L) H θ).evolution
            (vec 0 (encN A (vecMulVec ψ (star ψ)) L ψ) h₀)))
        (A.adaptLaw (vecMulVec ψ (star ψ))) ≤ δ := by
  obtain ⟨L₀, hL₀⟩ := exists_level_statDist_ff_le (H := H) A
    (Real.sqrt_nonneg (2 - 2 * Real.cos θ)) ((sqrt_two_sub_two_cos_le θ).trans_lt hθ) hδ
  refine ⟨L₀, fun L hL ψ hψ h₀ hn₀ => ?_⟩
  exact hL₀ L hL ψ hψ (rotFF (ilevel A (vecMulVec ψ (star ψ)) L)
    (igood_level (QIn.isDensity_pure (v := ψ) hψ) L) H θ) (fun _ => rotNoise_isIsometric _ θ)
    (fun _ => rotNoise_bathIndep _ θ) h₀ hn₀

end RotAll

end QFF
