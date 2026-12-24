/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.KitHamiltonianThreshold
import FTQCLean.FT.Generic.Lemma157Terminal

/-!
# The threshold theorem for non-Markovian noise with a terminal measurement by gadgets

Gottesman, Section 15.8.3, Theorem 15.5: below a threshold on the strength of the coupling to the
bath, a computer performs any quantum computation with an outcome distribution as close to the
ideal one as desired. The computations of the proof are unitary, with a measurement at the end.
`Kit.exists_level_statDist_of_hamModel` measures the qubits of the code blocks and decodes the
result, as for the codes of Calderbank, Shor and Steane. For a general code the measurement of a
logical qubit is a gadget, whose locations are faulty as all others and whose outcomes are kept in
the classical memory. This file proves the theorem for these computations
(`Kit.ACircuit.IsTerminal`), for every kit of gadgets that is fault tolerant for a code correcting
`t ≥ 1` errors.

The noise does not depend on the input state. This is a hypothesis on families of fault-path
operators, which are linear in the input, and a fact for a Hamiltonian model
(`Kit.ACircuit.HamModel`), where the input enters only the initial state.

## Main definitions

* `Kit.encTow`: the encoding of an input state of a circuit by the level `k` of its simulation.
* `Kit.ACircuit.HamModel.withInput`: the same Hamiltonian model with another input state.

## Main statements

* `Kit.exists_towDec_withInput`: one decoder of the level `k` for all fault paths and all inputs.
* `Kit.statDist_le_of_isTerminal_of_dec`, `Kit.statDist_le_of_hamModel_of_dec`: the distance from
  the ideal outcome distribution for any simulation with a decoder for all fault paths and inputs.
* `Kit.statDist_tower_le_of_isTerminal`: the distance from the ideal outcome distribution at the
  level `k`, for families of fault-path operators.
* `Kit.exists_level_statDist_of_isTerminal`: **the threshold theorem for Hamiltonian noise and
  unitary circuits with a terminal measurement by gadgets**, for any fault-tolerant kit, any input
  state and any mixed state of the bath.

**Scope restriction (noiseless encoding of the input):** as in `Kit.exists_level_statDist`, the
input state of the circuit is arbitrary and is encoded without noise; preparations of qubits
belong to it.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3, Definition 15.2 (p. 308), Theorem 15.5 (p. 309), Lemmas 15.6 and 15.7,
eqs. (15.91)-(15.104).
-/

open Finset Matrix

namespace QHam

open CoherentTower NonMarkovianModel

/-- **The operators of the nonempty fault paths are small** (Gottesman, eq. (15.98)): for a locally
bounded family with the rate `p` on `T` locations their sum has norm at most `(1 + p) ^ T - 1` on
a state of norm at most `1`. -/
theorem IsSpanFamily.norm_sum_sub_le {X L : Type} {H H₀ : Type*} [Fintype X] [Fintype L]
    [DecidableEq L] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup H₀]
    [NormedSpace ℂ H₀]
    {S : Finset L → Submodule ℂ (X → ℂ)} {W : Finset L → H₀ →L[ℂ] StateSp X H} {p : ℝ}
    (hW : IsSpanFamily S W p) {h₀ : H₀} (h1 : ‖h₀‖ ≤ 1) :
    ‖(∑ Φ, W Φ) h₀ - W ∅ h₀‖ ≤ (1 + p) ^ Fintype.card L - 1 := by
  have hB := NonMarkovianThreshold.norm_sum_nonempty_le hW.bound
  rw [prod_const, card_univ] at hB
  have hempty : (univ.filter fun Φ : Finset L => ¬ Φ.Nonempty) = {∅} := by
    ext Φ
    simp [not_nonempty_iff_eq_empty]
  rw [← sum_filter_add_sum_filter_not univ (fun Φ : Finset L => Φ.Nonempty) W, hempty,
    sum_singleton, _root_.add_apply, add_sub_cancel_right]
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) h1).trans hB)

/-- A decoder, with its data replaced by equal data. -/
theorem IsSpanDecoder.congr {X Y L L₁ Rc J : Type} [Fintype X] [DecidableEq X] [Fintype Y]
    [Fintype J] {S S' : Finset L → Submodule ℂ (X → ℂ)} {S₁ : Finset L₁ → Submodule ℂ (Y → ℂ)}
    {bad bad' : Finset L → Finset L₁} {f f' : X → Rc} {g : Y → Rc}
    {D D' : (X → ℂ) →ₗ[ℂ] (Y × J → ℂ)} (h : IsSpanDecoder S S₁ bad f g J D) (hS : S = S')
    (hb : bad = bad') (hf : f = f') (hD : D = D') : IsSpanDecoder S' S₁ bad' f' g J D' := by
  subst hS hb hf hD
  exact h

end QHam

namespace HilbertMB

open HilbertStrip Compile QHam QCoh CoherentTower NonMarkovianLevel NonMarkovianModel

namespace Kit

variable {Lb' Lb : Type} [Fintype Lb'] [DecidableEq Lb'] [Fintype Lb] [DecidableEq Lb]
  {A' : Alphabet Lb'} {A : Alphabet Lb} {W Sc Rb : Type}
  [Fintype W] [DecidableEq W] [Fintype Rb] [DecidableEq Rb]

/-! ### The encoding of the input by a level of the simulation -/

/-- The encoding `Kit.encIn` of an input state is linear. -/
noncomputable def encInL (K : Kit A' A W Sc Rb) (B : Type) [Fintype B] [DecidableEq B] :
    ((B → Lb') → ℂ) →ₗ[ℂ] (B × W → Lb) → ℂ where
  toFun := K.encIn
  map_add' ψ ψ' := by
    rw [encIn, encIn, encIn, ← mulVec_add]
    exact congrArg _ (funext fun x => add_mul _ _ _)
  map_smul' c ψ := by
    rw [encIn, encIn, RingHom.id_apply, ← mulVec_smul]
    exact congrArg _ (funext fun x => mul_assoc _ _ _)

-- The locations of the compiled circuit are matched on in definitions that have the circuit as a
-- parameter; the two sides are equal by definition when these matches are unfolded.
set_option smartUnfolding false in
/-- **The compiled circuit with another input** is the circuit compiled from the circuit with this
input. -/
theorem compile_withInput (K : Kit A' A W Sc Rb) {n : ℕ} {B M Out : Type} [Fintype B]
    [DecidableEq B] (C : ACircuit A' n B M Out) (ψ : (B → Lb') → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1) :
    K.compile (C.withInput ψ hψ) =
      (K.compile C).withInput (K.encIn ψ) (K.encIn_norm hψ) := rfl

section OneLevel

variable (K : Kit A' A W Sc Rb) {n : ℕ} {B M Out : Type} [Fintype B] [DecidableEq B]
  (C : ACircuit A' n B M Out) (ψ : (B → Lb') → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1)

set_option smartUnfolding false in
/-- The fault runs of the compiled circuit with another input. -/
theorem runSpan_compile_withInput : (K.compile (C.withInput ψ hψ)).runSpan =
    ((K.compile C).withInput (K.encIn ψ) (K.encIn_norm hψ)).runSpan := rfl

set_option smartUnfolding false in
/-- The readout of the compiled circuit does not depend on the input. -/
theorem readR_compile_withInput :
    (K.compile (C.withInput ψ hψ)).readR = (K.compile C).readR := rfl

set_option smartUnfolding false in
/-- **The decoder of one level does not depend on the input.** -/
theorem runDec_withInput : K.runDec (C.withInput ψ hψ) = K.runDec C := rfl

set_option smartUnfolding false in
/-- The bad locations of a fault path do not depend on the input. -/
theorem bad_withInput [DecidableEq Out] (t : ℕ) (F' : Finset (Fin (K.nc C + 2))) :
    (K.level (C.withInput ψ hψ)).bad t F' = (K.level C).bad t F' := rfl

variable {K}

set_option smartUnfolding false in
/-- **The decoder of one level serves all inputs** (Gottesman, Lemma 15.7). -/
theorem isSpanDecoder_runDec_withInput [Inhabited Lb] [DecidableEq Out] {t : ℕ}
    (hK : K.IsFT t) :
    IsSpanDecoder ((K.compile C).withInput (K.encIn ψ) (K.encIn_norm hψ)).runSpan
      (C.withInput ψ hψ).runSpan (fun F' => (K.level C).bad t F') (K.compile C).readR C.readR
        ((K.compile C).Rec × (B → Rb)) (K.runDec C) :=
  (isSpanDecoder_runDec (C := C.withInput ψ hψ) hK).congr
    (K.runSpan_compile_withInput C ψ hψ) (funext fun F' => K.bad_withInput C ψ hψ t F')
    (K.readR_compile_withInput C ψ hψ) (K.runDec_withInput C ψ hψ)

end OneLevel

/-! ### The distance for a simulation with a decoder -/

/-- **The distance from the ideal outcome distribution for a simulation with a decoder**
(Gottesman, eqs. (15.97)-(15.104)), for a unitary circuit `s` with a terminal measurement. The
circuit `s₁` simulates `s` on the inputs encoded by `enc`; one decoder maps the fault runs of `s₁`
on `Φ` to fault runs of `s` on `bad Φ`, for all inputs. Let the family of fault-path operators of
`s₁` be linear in the input state `ψ` of `s`, let its sums over the fault paths with the same bad
locations be locally bounded with the rate `q` for every normalized `ψ`, and let its total value on
the state `h₀` of the bath be normalized. Then the statistical distance is at most `e (2 + 3 e)`,
`e = (1 + q) ^ T - 1`, `T` the number of locations of `s`. -/
theorem statDist_le_of_isTerminal_of_dec {Out : Type} [DecidableEq Out] [Fintype Out]
    {s : KSpec A' Out} {s₁ : KSpec A Out} {enc : ((s.B → Lb') → ℂ) →ₗ[ℂ] (s₁.B → Lb) → ℂ}
    (henc : ∀ ψ : (s.B → Lb') → ℂ, star ψ ⬝ᵥ ψ = 1 → star (enc ψ) ⬝ᵥ enc ψ = 1)
    {bad : Finset (Fin (s₁.n + 2)) → Finset (Fin (s.n + 2))} {J : Type} [Fintype J]
    {Dec : (s₁.circ.Rec × (s₁.B → Lb) → ℂ) →ₗ[ℂ] ((s.circ.Rec × (s.B → Lb')) × J → ℂ)}
    (hDec : ∀ (ψ : (s.B → Lb') → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1),
      IsSpanDecoder (s₁.circ.withInput (enc ψ) (henc ψ hψ)).runSpan (s.circ.withInput ψ hψ).runSpan
        bad s₁.circ.readR s.circ.readR J Dec) (hs : s.circ.IsTerminal)
    {H₀ : Type*} [NormedAddCommGroup H₀] [NormedSpace ℂ H₀]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {Wt : Finset (Fin (s₁.n + 2)) → ((s.B → Lb') → ℂ) →ₗ[ℂ]
      H₀ →L[ℂ] StateSp (s₁.circ.Rec × (s₁.B → Lb)) H}
    (hW : ∀ (ψ : (s.B → Lb') → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1) Φ h,
      Wt Φ ψ h ∈ tensSp H ((s₁.circ.withInput (enc ψ) (henc ψ hψ)).runSpan Φ)) {q : ℝ}
    (hq : ∀ ψ : (s.B → Lb') → ℂ, star ψ ⬝ᵥ ψ = 1 →
      IsLocallyBounded (fun Ω => ∑ Φ with bad Φ = Ω, Wt Φ ψ) fun _ => q)
    {h₀ : H₀} (h1 : ‖h₀‖ ≤ 1)
    (hn : ∀ ψ : (s.B → Lb') → ℂ, star ψ ⬝ᵥ ψ = 1 → ‖(∑ Φ, Wt Φ ψ) h₀‖ = 1) :
    statDist (outDistQ s₁.circ.readR ((∑ Φ, Wt Φ s.circ.input) h₀)) s.circ.cm.ideal ≤
      ((1 + q) ^ (s.n + 2) - 1) * (2 + 3 * ((1 + q) ^ (s.n + 2) - 1)) := by
  have h0 := hDec _ s.circ.input_norm
  have hfam := fun ψ hψ => (hDec ψ hψ).isSpanFamily (hW ψ hψ) (hq ψ hψ)
  have hsum : ∀ ψ : (s.B → Lb') → ℂ, ((∑ Φ with bad Φ = ∅, Wt Φ) ψ) h₀ =
      ∑ Φ with bad Φ = ∅, Wt Φ ψ h₀ := fun ψ => by
    rw [LinearMap.sum_apply, _root_.sum_apply]
  have h := hs.statDist_le_of_linear
    ((decI (H := H) Dec h0.isRec.1).toLinearMap ∘ₗ
      (ContinuousLinearMap.apply ℂ _ h₀).toLinearMap ∘ₗ ∑ Φ with bad Φ = ∅, Wt Φ)
    (fun ψ => decI Dec h0.isRec.1 ((∑ Φ, Wt Φ ψ) h₀)) (e := (1 + q) ^ (s.n + 2) - 1)
    (fun ψ hψ => ?_) (fun ψ hψ => ?_) fun ψ hψ => ?_
  · rwa [← funext (h0.outDistQ_sum_spanFam (fun Φ => Wt Φ s.circ.input) h₀), h0.sum_spanFam]
  · have h2 := (hfam ψ hψ).mem ∅ h₀
    rw [spanFam_apply, ← hsum] at h2
    exact h2
  · rw [LinearIsometry.norm_map, hn ψ hψ]
  · have h2 := (hfam ψ hψ).norm_sum_sub_le h1
    rw [(hDec ψ hψ).sum_spanFam, spanFam_apply, ← hsum, Fintype.card_fin] at h2
    exact h2

section Tower

variable [Nonempty W] [Fintype Sc] [DecidableEq Sc] {Out : Type}

/-- **The encoding of an input state by the level `k`** of the simulation of a circuit. -/
noncomputable def encTow (K : Kit A A W Sc Rb) (s : KSpec A Out) :
    ∀ k, ((s.B → Lb) → ℂ) →ₗ[ℂ] ((K.lev s k).B → Lb) → ℂ
  | 0 => LinearMap.id
  | k + 1 => K.encInL (K.lev s k).B ∘ₗ encTow K s k

/-- The encoded input is normalized. -/
theorem encTow_norm (K : Kit A A W Sc Rb) (s : KSpec A Out) {ψ : (s.B → Lb) → ℂ}
    (hψ : star ψ ⬝ᵥ ψ = 1) : ∀ k, star (K.encTow s k ψ) ⬝ᵥ K.encTow s k ψ = 1
  | 0 => hψ
  | k + 1 => K.encIn_norm (encTow_norm K s hψ k)

/-- The input of the level `k` is the encoded input of the circuit. -/
theorem encTow_input (K : Kit A A W Sc Rb) (s : KSpec A Out) :
    ∀ k, K.encTow s k s.circ.input = (K.lev s k).circ.input
  | 0 => rfl
  | k + 1 => congrArg K.encIn (encTow_input K s k)

variable [DecidableEq Out] [Inhabited Lb]

/-- **One decoder for the level `k` of the simulation, for all fault paths and all inputs**
(Lemma 15.7 and eq. (15.94)). -/
theorem exists_towDec_withInput {K : Kit A A W Sc Rb} {t : ℕ} (hK : K.IsFT t) (s : KSpec A Out) :
    ∀ k, ∃ (J : Type) (_ : Fintype J)
      (Dec : ((K.lev s k).circ.Rec × ((K.lev s k).B → Lb) → ℂ) →ₗ[ℂ]
        ((s.circ.Rec × (s.B → Lb)) × J → ℂ)),
      ∀ (ψ : (s.B → Lb) → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1),
        IsSpanDecoder
          ((K.lev s k).circ.withInput (K.encTow s k ψ) (K.encTow_norm s hψ k)).runSpan
          (s.circ.withInput ψ hψ).runSpan (K.badTow t s k) (K.lev s k).circ.readR s.circ.readR J Dec
  | 0 => ⟨Unit, inferInstance, idDec _, fun _ _ => IsSpanDecoder.refl _ _⟩
  | k + 1 => by
    obtain ⟨J, hJ, Dec, hDec⟩ := exists_towDec_withInput hK s k
    refine ⟨J × ((K.compile (K.lev s k).circ).Rec × ((K.lev s k).B → Rb)), inferInstance,
      compDec (K.runDec (K.lev s k).circ) Dec, fun ψ hψ => ?_⟩
    exact (isSpanDecoder_runDec_withInput (K.lev s k).circ (K.encTow s k ψ)
      (K.encTow_norm s hψ k) hK).comp (hDec ψ hψ)

variable [Fintype Out] {K : Kit A A W Sc Rb} {t : ℕ}

/-- **The distance from the ideal outcome distribution at the level `k`** (Gottesman,
eqs. (15.97)-(15.104)), for a unitary circuit with a terminal measurement and any fault-tolerant
protocol. Let the family of fault-path operators of the level `k` be linear in the input state `ψ`
of the circuit, for every normalized `ψ` be locally bounded with the rate `p ≤ p_T`, and have a
normalized total value on the state `h₀` of the bath. Then the statistical distance is at most
`e (2 + 3 e)`, `e = (1 + p_k) ^ T - 1`, `p_k = p_th (p / p_th) ^ ((t + 1) ^ k)`, `T` the number of
locations of the circuit. -/
theorem statDist_tower_le_of_isTerminal (hK : K.IsFT t) (ht : 1 ≤ t) {s : KSpec A Out}
    (hs : s.circ.IsTerminal) {k : ℕ} {H₀ : Type*} [NormedAddCommGroup H₀] [NormedSpace ℂ H₀]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {Wt : Finset (Fin ((K.lev s k).n + 2)) → ((s.B → Lb) → ℂ) →ₗ[ℂ]
      H₀ →L[ℂ] StateSp ((K.lev s k).circ.Rec × ((K.lev s k).B → Lb)) H}
    {p : ℝ} (hp : 0 ≤ p) (hle : p ≤ K.cohThreshold t)
    (hW : ∀ (ψ : (s.B → Lb) → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1), IsSpanFamily
      ((K.lev s k).circ.withInput (K.encTow s k ψ) (K.encTow_norm s hψ k)).runSpan
        (fun Φ => Wt Φ ψ) p) {h₀ : H₀} (h1 : ‖h₀‖ ≤ 1)
    (hn : ∀ ψ : (s.B → Lb) → ℂ, star ψ ⬝ᵥ ψ = 1 → ‖(∑ Φ, Wt Φ ψ) h₀‖ = 1) :
    statDist (outDistQ (K.lev s k).circ.readR ((∑ Φ, Wt Φ s.circ.input) h₀)) s.circ.cm.ideal ≤
      ((1 + towerRate (truncConst (K.recSize t) t) t p k) ^ (s.n + 2) - 1) *
        (2 + 3 * ((1 + towerRate (truncConst (K.recSize t) t) t p k) ^ (s.n + 2) - 1)) := by
  obtain ⟨J, hJ, Dec, hDec⟩ := exists_towDec_withInput hK s k
  exact statDist_le_of_isTerminal_of_dec (fun ψ hψ => K.encTow_norm s hψ k) hDec hs
    (fun ψ hψ => (hW ψ hψ).mem)
    (fun ψ hψ => isLocallyBounded_badTow K ht s k _ p hp hle (hW ψ hψ).bound) h1 hn

end Tower

/-! ### Hamiltonian noise -/

namespace ACircuit.HamModel

variable {n : ℕ} {B M Out : Type} [Fintype B] [DecidableEq B] {C : ACircuit A n B M Out}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {r : ℕ}
  (Mh : C.HamModel H r)

/-- **The same Hamiltonian model with another input state**: the Hamiltonian, the schedule and the
initial values of the cells are unchanged. -/
def withInput (ψ : (B → Lb) → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1) : (C.withInput ψ hψ).HamModel H r where
  steps := Mh.steps
  one_le_steps := Mh.one_le_steps
  time := Mh.time
  time_lt := Mh.time_lt
  time_mono := Mh.time_mono
  disjoint := Mh.disjoint
  causal := Mh.causal
  blank := Mh.blank
  k := Mh.k
  k_isHermitian := Mh.k_isHermitian
  k_continuousOn := Mh.k_continuousOn
  k_ideal := Mh.k_ideal
  HB := Mh.HB
  HB_isSelfAdjoint := Mh.HB_isSelfAdjoint
  HB_stepwise := Mh.HB_stepwise
  hSB := Mh.hSB
  hSB_isSelfAdjoint := Mh.hSB_isSelfAdjoint
  hSB_stepwise := Mh.hSB_stepwise
  cloc := Mh.cloc
  cloc_some := Mh.cloc_some
  cloc_none := Mh.cloc_none

/-- **The evolution does not depend on the input state.** -/
theorem evolution_withInput (ψ : (B → Lb) → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1) :
    (Mh.withInput ψ hψ).evolution = Mh.evolution := rfl

/-- The basis states are normalized. -/
theorem star_dotProduct_single (q : B → Lb) :
    star (Pi.single q 1 : (B → Lb) → ℂ) ⬝ᵥ Pi.single q 1 = 1 := by
  simp [dotProduct, Pi.single_apply]

/-- The initial states as a linear function of the input state. -/
noncomputable def initL : ((B → Lb) → ℂ) →ₗ[ℂ] H →L[ℂ] StateSp (C.Rec × (B → Lb)) H where
  toFun ψ := ∑ q, ψ q •
    (Mh.withInput (Pi.single q 1) (star_dotProduct_single q)).initI.toContinuousLinearMap
  map_add' ψ ψ' := by simp only [Pi.add_apply, add_smul, sum_add_distrib]
  map_smul' c ψ := by simp only [Pi.smul_apply, smul_assoc, smul_sum, RingHom.id_apply]

/-- On a normalized input state the linear function gives the initial states of the model. -/
theorem initL_eq (ψ : (B → Lb) → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1) :
    Mh.initL ψ = (Mh.withInput ψ hψ).initI.toContinuousLinearMap := by
  ext h p
  change (∑ q, ψ q • (Mh.withInput (Pi.single q 1)
    (star_dotProduct_single q)).initI.toContinuousLinearMap :
      H →L[ℂ] StateSp (C.Rec × (B → Lb)) H) h p = (Mh.withInput ψ hψ).initI h p
  have e : ∀ q, (ψ q • (Mh.withInput (Pi.single q 1)
      (star_dotProduct_single q)).initI.toContinuousLinearMap :
        H →L[ℂ] StateSp (C.Rec × (B → Lb)) H) h p =
      if q = p.2 then (if p.1 = Mh.blank then ψ q else 0) • h else 0 := by
    intro q
    change ψ q • ((if p.1 = Mh.blank then (Pi.single q 1 : (B → Lb) → ℂ) p.2 else 0) • h) = _
    rw [Pi.single_apply]
    by_cases h1 : p.2 = q
    · subst h1
      split_ifs <;> simp
    · rw [ite_eq_right h1, ite_eq_right (Ne.symm h1), ite_self, zero_smul, smul_zero]
  rw [_root_.sum_apply, WithLp.ofLp_sum, Finset.sum_apply, sum_congr rfl fun q _ => e q,
    sum_ite_eq' univ p.2, ite_eq_left (mem_univ _)]
  rfl

/-- **The fault-path operators of the model as linear functions of the input state.** -/
noncomputable def famL (Φ : Finset (Fin (n + 2))) :
    ((B → Lb) → ℂ) →ₗ[ℂ] H →L[ℂ] StateSp (C.Rec × (B → Lb)) H :=
  (ContinuousLinearMap.compL ℂ H _ _ (Mh.toSpan.W Φ)).toLinearMap ∘ₗ Mh.initL

/-- On a normalized input state the linear functions give the fault-path operators of the model. -/
theorem famL_eq (Φ : Finset (Fin (n + 2))) (ψ : (B → Lb) → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1) :
    Mh.famL Φ ψ = (Mh.withInput ψ hψ).fam Φ :=
  congrArg (Mh.toSpan.W Φ ∘L ·) (Mh.initL_eq ψ hψ)

end ACircuit.HamModel

/-- **The distance from the ideal outcome distribution for Hamiltonian noise and a simulation with
a decoder** (Gottesman, Theorem 15.5, eqs. (15.97)-(15.104)): as
`Kit.statDist_le_of_isTerminal_of_dec`, for a Hamiltonian model of the simulation `s₁` with coupling
terms of norm at most `η`, at most `m` of them at each location, where the sums over the fault paths
with the same bad locations have the rate `q` for all families with the rate `m η`. -/
theorem statDist_le_of_hamModel_of_dec {Out : Type} [DecidableEq Out] [Fintype Out]
    {s : KSpec A' Out} {s₁ : KSpec A Out} {enc : ((s.B → Lb') → ℂ) →ₗ[ℂ] (s₁.B → Lb) → ℂ}
    (henc : ∀ ψ : (s.B → Lb') → ℂ, star ψ ⬝ᵥ ψ = 1 → star (enc ψ) ⬝ᵥ enc ψ = 1)
    (hin : enc s.circ.input = s₁.circ.input)
    {bad : Finset (Fin (s₁.n + 2)) → Finset (Fin (s.n + 2))} {J : Type} [Fintype J]
    {Dec : (s₁.circ.Rec × (s₁.B → Lb) → ℂ) →ₗ[ℂ] ((s.circ.Rec × (s.B → Lb')) × J → ℂ)}
    (hDec : ∀ (ψ : (s.B → Lb') → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1),
      IsSpanDecoder (s₁.circ.withInput (enc ψ) (henc ψ hψ)).runSpan (s.circ.withInput ψ hψ).runSpan
        bad s₁.circ.readR s.circ.readR J Dec) (hs : s.circ.IsTerminal)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {r : ℕ}
    (Mh : s₁.circ.HamModel H r) {η : ℝ} {m : ℕ}
    (hη : ∀ a, ∀ x ∈ Set.Icc (0 : ℝ) Mh.steps, ‖Mh.hSB a x‖ ≤ η)
    (hm : ∀ i, locCount Mh.cloc Mh.steps (some i) ≤ m) {q : ℝ}
    (hq : ∀ Wt : Finset (Fin (s₁.n + 2)) → H →L[ℂ] StateSp (s₁.circ.Rec × (s₁.B → Lb)) H,
      IsLocallyBounded Wt (fun _ => m * η) →
        IsLocallyBounded (fun Ω => ∑ Φ with bad Φ = Ω, Wt Φ) fun _ => q)
    {h₀ : H} (h1 : ‖h₀‖ = 1) :
    statDist (outDistQ s₁.circ.readR (Mh.evolution (Mh.initI h₀))) s.circ.cm.ideal ≤
      ((1 + q) ^ (s.n + 2) - 1) * (2 + 3 * ((1 + q) ^ (s.n + 2) - 1)) := by
  have hf : ∀ (ψ : (s.B → Lb') → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1) Φ,
      (Mh.famL Φ ∘ₗ enc) ψ = (Mh.withInput (enc ψ) (henc ψ hψ)).fam Φ := fun ψ hψ Φ =>
    Mh.famL_eq Φ _ _
  have hfam := fun (ψ : (s.B → Lb') → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1) =>
    (Mh.withInput (enc ψ) (henc ψ hψ)).isSpanFamily_fam hη hm
  have h := statDist_le_of_isTerminal_of_dec henc hDec hs (Wt := fun Φ => Mh.famL Φ ∘ₗ enc)
    (fun ψ hψ => by simpa only [hf ψ hψ] using (hfam ψ hψ).mem)
    (fun ψ hψ => by simpa only [hf ψ hψ] using hq _ (hfam ψ hψ).bound) h1.le
    (fun ψ hψ => by
      simp only [hf ψ hψ]
      exact ((Mh.withInput _ (henc ψ hψ)).norm_sum_fam_apply h₀).trans h1)
  have e : (∑ Φ, (Mh.famL Φ ∘ₗ enc) s.circ.input) h₀ = Mh.evolution (Mh.initI h₀) := by
    rw [← Mh.sum_fam_apply]
    refine congrArg (fun F : H →L[ℂ] _ => F h₀) (sum_congr rfl fun Φ _ => ?_)
    rw [LinearMap.comp_apply, hin]
    exact Mh.famL_eq Φ _ s₁.circ.input_norm
  rwa [e] at h

section Hamiltonian

variable [Nonempty W] [Fintype Sc] [DecidableEq Sc] {Out : Type} [DecidableEq Out] [Fintype Out]
  [Inhabited Lb] {K : Kit A A W Sc Rb} {t : ℕ}

/-- **The distance from the ideal outcome distribution at the level `k` for Hamiltonian noise and a
terminal measurement by gadgets** (Gottesman, Theorem 15.5, eqs. (15.97)-(15.104)): for a
Hamiltonian model of the level-`k` simulation by a fault-tolerant kit with coupling terms of norm at
most `η`, at most `m` of them at each location, and `m η ≤ p_T`, the statistical distance is at most
`e (2 + 3 e)`, `e = (1 + p_k) ^ T - 1`, where `p_k = p_th (m η / p_th) ^ ((t + 1) ^ k)` and `T` is
the number of locations of the circuit. -/
theorem statDist_tower_le_of_isTerminal_of_hamModel (hK : K.IsFT t) (ht : 1 ≤ t)
    {s : KSpec A Out} (hs : s.circ.IsTerminal) {k : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {r : ℕ} (Mh : (K.lev s k).circ.HamModel H r)
    {η : ℝ} {m : ℕ} (hη : ∀ a, ∀ x ∈ Set.Icc (0 : ℝ) Mh.steps, ‖Mh.hSB a x‖ ≤ η)
    (hm : ∀ i, locCount Mh.cloc Mh.steps (some i) ≤ m) (hle : m * η ≤ K.cohThreshold t) {h₀ : H}
    (h1 : ‖h₀‖ = 1) :
    statDist (outDistQ (K.lev s k).circ.readR (Mh.evolution (Mh.initI h₀))) s.circ.cm.ideal ≤
      ((1 + towerRate (truncConst (K.recSize t) t) t (m * η) k) ^ (s.n + 2) - 1) *
        (2 + 3 * ((1 + towerRate (truncConst (K.recSize t) t) t (m * η) k) ^ (s.n + 2) - 1)) := by
  have hη0 : 0 ≤ η := (norm_nonneg _).trans (hη 0 0 ⟨le_rfl, Nat.cast_nonneg _⟩)
  obtain ⟨J, hJ, Dec, hDec⟩ := exists_towDec_withInput hK s k
  exact statDist_le_of_hamModel_of_dec (fun ψ hψ => K.encTow_norm s hψ k) (K.encTow_input s k) hDec
    hs Mh hη hm (fun Wt hW => isLocallyBounded_badTow K ht s k Wt _ (by positivity) hle hW) h1

/-- **The threshold theorem for Hamiltonian noise and a terminal measurement by gadgets**
(Gottesman, Theorem 15.5), for any fault-tolerant protocol. Let the gadgets of a kit be fault
tolerant for a code correcting `t ≥ 1` errors, and let the circuit consist of unitary gates and a
terminal measurement whose outcomes are kept in the classical memory. Let `m η < p_T`. For every
`ε > 0`, from some level of concatenation on, for every Hamiltonian model of the simulation
(Definition 15.2) with a bath on any Hilbert space, coupling terms of norm at most `η` and at most
`m` of them at each location, and for every mixed state of the bath, the outcome distribution is
within statistical distance `ε` of the ideal one. The gadgets of the terminal measurement are
subject to the noise as all others. -/
theorem exists_level_statDist_of_isTerminal (hK : K.IsFT t) (ht : 1 ≤ t) (s : KSpec A Out)
    (hs : s.circ.IsTerminal) {η : ℝ} (hη0 : 0 ≤ η) {m : ℕ} (hlt : m * η < K.cohThreshold t)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀, ∀ L ≥ L₀, ∀ (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [CompleteSpace H] {r : ℕ} (Mh : (K.lev s L).circ.HamModel H r),
      (∀ a, ∀ x ∈ Set.Icc (0 : ℝ) Mh.steps, ‖Mh.hSB a x‖ ≤ η) →
      (∀ i, locCount Mh.cloc Mh.steps (some i) ≤ m) → ∀ {ι : Type} (ρ : BathMixture H ι),
        statDist (ρ.law fun h => outDistQ (K.lev s L).circ.readR (Mh.evolution (Mh.initI h)))
          s.circ.cm.ideal ≤ ε := by
  have hp : 0 ≤ m * η := by positivity
  have hc := K.truncConst_recSize_pos t
  obtain ⟨L₀, hL₀⟩ := exists_level_tower_lt hc (by omega : t ≠ 0) hp
    (hlt.trans_le (min_le_right _ _)) (s.n + 2) (lt_min one_pos (by positivity : 0 < ε / 5))
  refine ⟨L₀, fun L hL H _ _ _ r Mh hη hm ι ρ => ρ.statDist_law_le fun h₀ h1 => ?_⟩
  have he := hL₀ L hL
  have he0 := one_add_pow_sub_one_nonneg (towerRate_nonneg (t := t) hc hp L) (s.n + 2)
  refine (statDist_tower_le_of_isTerminal_of_hamModel hK ht hs Mh hη hm hlt.le h1).trans
    ((mul_two_add_three_mul_le he0 (he.le.trans (min_le_left _ _))).trans ?_)
  linarith [he.trans_le (min_le_right _ _)]

end Hamiltonian

end Kit

end HilbertMB
