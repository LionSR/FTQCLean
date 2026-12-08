/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.MultiBlockSimulation

/-!
# Locations of the gadgets of Theorem 13.3, and level reduction for the concrete protocol

The generic level reduction of `FTQCLean.FT.ExRec.Simulation` (and its multi-block version in
`FTQCLean.FT.ExRec.MultiBlockSimulation`) needs the *locations* of the faults of every gadget: a
finite type of locations and, for every branch, its faulty locations, at least as many as its
faults (`PauliFrame.Located`). For the protocols of Theorem 13.3 this datum was an explicit
hypothesis (`PauliFrame.FTProtocol.Locations`). This file constructs it for the concrete gadgets
used in the proof of Theorem 13.3 (`PauliFrame.exists_ftProtocol`), so that the generic level
reduction applies to that protocol with no assumed location data.

## The model

* Every gadget is the Pauli-frame gadget of `FTQCLean.FT.FTErrorCorrection`,
  `FTQCLean.FT.FTMeasurement`, `FTQCLean.FT.FTPreparation` and `FTQCLean.FT.FTProtocol`. Its
  locations are read off its fault type: one location per qubit of an ideal-with-errors
  preparation (cat states, encoders), one per controlled gate of a cat-state measurement, one per
  measured qubit, one per transversal two-qubit gate of a Bell measurement, one per qubit of a
  transversal correction or storage step. On every branch the number of faults is *equal* to the
  number of faulty locations.
* The concrete protocol `PauliFrame.stdProtocol` is the protocol built in the proof of
  `PauliFrame.exists_ftProtocol`, written as a definition (generators chosen with
  `exists_generators`): Shor-verified preparation of `|0̄…0̄⟩` (Theorem 13.1), Knill measurement of
  `Z̄` (Theorem 12.6), Shor EC with cat states and `(t + 1)²` rounds (Theorem 12.3), transversal
  storage, Clifford gates by teleportation (Theorem 13.2), `T` by magic-state injection.
* The Clifford gadgets use Shor-verified ancillas whose number of generators depends on the gate;
  `PauliFrame.cliffGenBound` bounds it over the finitely many additive maps on frames, so that all
  gate gadgets share one finite type of locations, as `FTProtocol.Locations` requires.

## Main definitions

* `PauliFrame.catStepLocated`, `PauliFrame.shorECLocated`, `PauliFrame.stdShorPrepLocated`,
  `PauliFrame.bellFaultsLocated`, `PauliFrame.knillMeasLocated`, `PauliFrame.teleportLocated`:
  the locations of the building blocks.
* `PauliFrame.stdProtocol`: the protocol of Theorem 13.3, as a definition.
* `PauliFrame.stdLocations`: its locations, an inhabitant of `FTProtocol.Locations` with the
  explicit types `StdLe`, `StdLp`, `StdLg`, `StdLm`.
* `PauliFrame.stdExRecSize`: the size of its largest exRec.
* `PauliFrame.stdCSSProtocol`: for a CSS code, the concrete protocol with the transversal `CNOT`
  as two-block gate, a located multi-block protocol.

## Main statements

* `PauliFrame.stdProtocol_levelReduces` (**Theorem 14.6 for the concrete protocol**): rate `q`
  on `FT(C)` becomes rate at most `A.choose (t + 1) * q ^ (t + 1)` on `C`, `A = stdExRecSize`.
* `PauliFrame.stdProtocol_statDist_out_le_thresholdRate` (one level of the threshold theorem for
  the concrete protocol, eqs. (14.49), (14.50)).
* `PauliFrame.stdCSSProtocol_statDist_out_le_thresholdRate`: the same for multi-block circuits of
  logical Clifford gates, waits and transversal `CNOT`s on a CSS code.
* `PauliFrame.card_stdLe`, `PauliFrame.two_mul_add_one_le_card`,
  `PauliFrame.t_add_one_le_stdExRecSize`: the size of the EC gadget, and `t + 1 ≤ A`.
* `PauliFrame.stdProtocol_isDeterministic_waits`,
  `PauliFrame.stdCSSProtocol_isDeterministic_waits`: the determinism hypothesis holds for circuits
  of waits (non-vacuity).

## Left out

* The concatenation `C_{k+1} = FT(C_k)` (Section 14.7.1) is not formed: the gadgets are Pauli-frame
  gadgets (an output frame and a set of faulty locations per branch), not circuits of the
  locations of the same kind, so `FT(C)` is not again a circuit of the gate set of `C`. The
  multi-level Theorem 10.4 remains conditional on per-level reductions
  (`toleratesRate_of_lt_thresholdRate`).
* The `T` exRec (`FTQCLean.FT.ExRec.Magic`) is not part of the frame-model level reduction: a
  logical `T` does not act on logical Pauli frames.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Theorems 12.3, 12.6, 13.1–13.3, Definition 14.2, Theorem 14.6, eqs. (14.49),
(14.50).
-/

open Finset

namespace PauliFrame

/-! ### Locations of the building blocks -/

section Building

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Flips of single-qubit measurements are located at the measurements they affect. -/
def flipsLocated (κ : Type) [Fintype κ] : Located (fun f : κ → F2 => hammingNorm f) κ where
  supp f := univ.filter fun i => f i ≠ 0
  faults_le _ := le_rfl

/-- **The locations of a cat-state measurement** (Gottesman, Section 12.1.2, Figure 12.2) with a
cat state from an ideal preparation followed by Pauli errors: one location per qubit of the cat
preparation, one per controlled gate, and one per `X` measurement of a cat qubit. -/
def catStepLocated (M : Symp ι F2) :
    Located ((CatCircuit.full M).gadget (PrepGadget.idealWithError ι)).faults (ι ⊕ ι ⊕ ι) where
  supp ψ := (Symp.support ψ.1).disjSum ((Symp.support ψ.2.gateCat ∪
    Symp.support ψ.2.gateData).disjSum (univ.filter fun i => ψ.2.flip i ≠ 0))
  faults_le ψ := by
    rw [card_disjSum, card_disjSum]
    exact le_rfl

/-- The locations of the Shor EC gadget with `N` rounds of `m` generator measurements, as a
finite type when `m ≤ K`: the locations `Ls` of measurement `j < K` of round `i < N`, and one
location per qubit for the final correction. -/
abbrev ShorLoc (N K : ℕ) (Ls ι : Type) : Type :=
  (Σ _ : Fin N × Fin K, Ls) ⊕ ι

omit [Fintype ι] [DecidableEq ι] in
/-- A double sum over `i < N` and `j < m` is a sum over the pairs `(i, j)` of `Fin N × Fin K`
with `j < m`, when `m ≤ K`. -/
theorem sum_range_range_eq_sum_filter {N m K : ℕ} (hmK : m ≤ K) (h : ℕ → ℕ → ℕ) :
    ∑ i ∈ range N, ∑ j ∈ range m, h i j =
      ∑ p ∈ (univ : Finset (Fin N × Fin K)).filter (fun p => p.2.val < m), h p.1.val p.2.val := by
  rw [sum_filter, Fintype.sum_prod_type, ← Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ range m,
    h i j)]
  refine sum_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_eq_sum_range (fun j => if j < m then h i j else 0), ← sum_filter]
  congr 1
  ext j
  simp only [mem_range, mem_filter]
  omega

/-- **The locations of a Shor EC gadget** (Gottesman, Sections 12.2.1 and 12.2.2): the locations
of every generator measurement of every round, and the final transversal correction. -/
def shorECLocated {Ψ : ℕ → Type*} (G : (j : ℕ) → StepGadget ι (Ψ j)) {Ls : Type}
    (loc : ∀ j, Located (G j).faults Ls) {m K : ℕ} (hmK : m ≤ K)
    (δ : (Fin m → F2) → Symp ι F2) (t N : ℕ) :
    Located (shorEC G m δ t N).faults (ShorLoc N K Ls ι) where
  supp φ := (((univ : Finset (Fin N × Fin K)).filter fun p => p.2.val < m).sigma
    fun p => (loc p.2.val).supp (φ.rounds p.1.val p.2.val)).disjSum (Symp.support φ.corr)
  faults_le φ := by
    rw [card_disjSum, card_sigma]
    change (∑ i ∈ range N, ∑ j ∈ range m, (G j).faults (φ.rounds i j)) + Symp.weight φ.corr ≤ _
    rw [sum_range_range_eq_sum_filter hmK (fun i j => (G j).faults (φ.rounds i j))]
    exact Nat.add_le_add (sum_le_sum fun p _ => (loc p.2.val).faults_le _) le_rfl

/-- The number of generators used by the standard Shor-verified preparation of `T`. -/
noncomputable def stdGenCount {κ : Type} [Fintype κ] (T : Submodule F2 (Symp κ F2)) : ℕ :=
  (exists_generators T).choose

/-- The locations of the standard Shor-verified preparation of a state of `κ` qubits, with the
generator measurements indexed by `Fin K`: the qubits of the encoder, and the locations of the
Shor EC gadget. -/
abbrev StdPrepLoc (κ : Type) (N K : ℕ) : Type :=
  κ ⊕ ShorLoc N K (κ ⊕ κ ⊕ κ) κ

/-- **The locations of the standard Shor-verified preparation** (Theorem 13.1): the encoder (an
ideal encoder followed by Pauli errors on the qubits) and the Shor EC gadget with cat-state
measurements of the generators, for every bound `K` on the number of generators. -/
noncomputable def stdShorPrepLocated {κ : Type} [Fintype κ] [DecidableEq κ]
    (T : Submodule F2 (Symp κ F2)) (t : ℕ) {K : ℕ} (hK : stdGenCount T ≤ K) :
    Located (stdShorPrep T t).faults (StdPrepLoc κ ((t + 1) * (t + 1)) K) where
  supp φ := (Symp.support φ.1).disjSum ((shorECLocated
    (fun j => (CatCircuit.full ((exists_generators T).choose_spec.choose j)).gadget
      (PrepGadget.idealWithError κ))
    (fun j => catStepLocated ((exists_generators T).choose_spec.choose j)) hK
    (minWeightSympDecoder fun j : Fin (exists_generators T).choose =>
      (exists_generators T).choose_spec.choose j) t ((t + 1) * (t + 1))).supp φ.2)
  faults_le φ := by
    rw [card_disjSum]
    exact Nat.add_le_add le_rfl ((shorECLocated _ _ hK _ t _).faults_le φ.2)

/-- A two-block preparation from a preparation of the doubled code has the locations of the
latter. -/
def twoOfPrepLocated {Φ Lb : Type} {P : PrepGadget (ι ⊕ ι) Φ} (loc : Located P.faults Lb) :
    Located (twoOfPrep P).faults Lb :=
  ⟨loc.supp, loc.faults_le⟩

/-- **The locations of a transversal Bell measurement** (Gottesman, Section 12.4): one location
per transversal `CNOT` gate, per `Z` measurement of the ancilla and per `X` measurement of the
data. -/
def bellFaultsLocated : Located (fun g : BellFaults ι => g.count) (ι ⊕ ι ⊕ ι) where
  supp g := (Symp.support g.gateData ∪ Symp.support g.gateAnc).disjSum
    ((univ.filter fun i => g.flipX i ≠ 0).disjSum (univ.filter fun i => g.flipZ i ≠ 0))
  faults_le g := by
    rw [card_disjSum, card_disjSum]
    change gateCount g.gateData g.gateAnc + hammingNorm g.flipX + hammingNorm g.flipZ ≤ _
    unfold gateCount hammingNorm
    omega

/-- **The locations of a Knill measurement** (Theorem 12.6): those of the ancilla preparation and
those of the transversal Bell measurement. -/
def knillMeasLocated {κ Φa La : Type} (V : Submodule F2 (Symp ι F2)) (M : κ → Symp ι F2)
    (δ : (κ → F2) → Symp ι F2) (P : Symp ι F2) {A : PrepGadget ι Φa} (locA : Located A.faults La) :
    Located (knillMeas V M δ P A).faults (La ⊕ (ι ⊕ ι ⊕ ι)) where
  supp φ := (locA.supp φ.anc).disjSum (bellFaultsLocated.supp φ.bell)
  faults_le φ := by
    rw [card_disjSum]
    exact Nat.add_le_add (locA.faults_le _) (bellFaultsLocated.faults_le φ.bell)

/-- **The locations of a gate-teleportation gadget** (Theorem 13.2): those of the ancilla
preparation, those of the transversal Bell measurement, and one per qubit of the transversal
Pauli correction. -/
def teleportLocated {κ Φb Lb : Type} (V : Submodule F2 (Symp ι F2)) (M : κ → Symp ι F2)
    (δ : (κ → F2) → Symp ι F2) (w : Symp ι F2 →+ Symp ι F2) {Gb : TwoPrepGadget ι Φb}
    (locB : Located Gb.faults Lb) :
    Located (cliffordTeleport V M δ w Gb).faults (Lb ⊕ (ι ⊕ ι ⊕ ι) ⊕ ι) where
  supp φ := (locB.supp φ.bell).disjSum
    ((bellFaultsLocated.supp φ.meas).disjSum (Symp.support φ.corr))
  faults_le φ := by
    rw [card_disjSum, card_disjSum, ← add_assoc]
    exact Nat.add_le_add (Nat.add_le_add (locB.faults_le _) (bellFaultsLocated.faults_le φ.meas))
      le_rfl

end Building

/-! ### The fault-tolerant protocol of Theorem 13.3 -/

section Std

variable {ι lam : Type} [Fintype ι] [DecidableEq ι] [Fintype lam] [DecidableEq lam]

/-- The number of generators of the stabilizer space used by the Shor EC gadget of the standard
protocol. -/
noncomputable def ecGenCount (S : StabCode ι) : ℕ :=
  (exists_generators S.hat).choose

/-- The generators of the stabilizer space used by the Shor EC gadget of the standard protocol. -/
noncomputable def ecGens (S : StabCode ι) : ℕ → Symp ι F2 :=
  (exists_generators S.hat).choose_spec.choose

omit [DecidableEq ι] in
theorem span_ecGens (S : StabCode ι) :
    Submodule.span F2 (Set.range fun j : Fin (ecGenCount S) => ecGens S j) = S.hat :=
  (exists_generators S.hat).choose_spec.choose_spec

/-- **The EC gadget of the standard protocol**: Shor EC (Theorem 12.3) with cat-state
measurements of the generators, the minimum-weight decoder and `(t + 1)²` rounds. -/
noncomputable def stdEC (S : StabCode ι) (t : ℕ) :
    ECGadget ι (ShorFaults ι fun _ => Symp ι F2 × CatFaults ι) :=
  shorEC (fun j => (CatCircuit.full (ecGens S j)).gadget (PrepGadget.idealWithError ι))
    (ecGenCount S) (minWeightSympDecoder fun j : Fin (ecGenCount S) => ecGens S j) t
    ((t + 1) * (t + 1))

/-- **The measurement gadget of the standard protocol**: Knill measurement (Theorem 12.6) of the
logical `Z̄` of the logical qubit `j₀`, with a Shor-verified `|0̄…0̄⟩` ancilla. -/
noncomputable def stdMeas {S : StabCode ι} (L : S.LogicalFrame lam) (j₀ : lam) (t : ℕ) :
    MeasGadget ι (Symp.dual S.hat) (KnillMeasFaults ι (StdPrepFaults ι)) F2 :=
  knillMeas S.hat (Subtype.val : S.hat → Symp ι F2) (minWeightSympDecoder Subtype.val)
    (L.zbar j₀).toSymp (stdShorPrep (zeroLogHat L) t)

/-- **The magic-state preparation of the standard protocol**: the Shor-verified preparation of the
encoded Bell pair, which describes `(I ⊗ T̄)|Φ̄⟩` in the `T̄`-conjugated frame (Lemma 13.5). -/
noncomputable def stdMagic {S : StabCode ι} (L : S.LogicalFrame lam) (t : ℕ) :
    TwoPrepGadget ι (StdPrepFaults (ι ⊕ ι)) :=
  twoOfPrep (stdShorPrep (pairHat (bellHatMap S.hat (cliffordAction L 1))) t)

/-- **The fault-tolerant protocol of Theorem 13.3** (`PauliFrame.exists_ftProtocol`), as a
definition: Shor-verified preparation of `|0̄…0̄⟩` (Theorem 13.1), Knill measurement of `Z̄_{j₀}`
(Theorem 12.6), Shor EC with cat states (Theorem 12.3), transversal storage, every logical
Clifford gate by teleportation through a Shor-verified ancilla (Theorem 13.2), and `T` by
magic-state injection with a Shor-verified magic state and the minimum-weight Bell decoder. -/
noncomputable def stdProtocol (S : StabCode ι) (L : S.LogicalFrame lam) {t : ℕ}
    (hd : S.DistGE (2 * t + 1)) (j₀ : lam) : FTProtocol S L t where
  Φp := StdPrepFaults ι
  prep := stdShorPrep (zeroLogHat L) t
  prepTarget := zeroLogHat L
  prepTarget_isStateHat := isStateHat_zeroLogHat L
  hat_le_prepTarget := hat_le_zeroLogHat L
  prepTarget_le_dual := zeroLogHat_le_dual L
  prep_ppp := (stdShorPrep_isPPP_isPCP (isStateHat_zeroLogHat L) (zeroLogHat_le_dual L) t).1
  prep_pcp := (stdShorPrep_isPPP_isPCP (V := S.hat) (isStateHat_zeroLogHat L)
    (zeroLogHat_le_dual L) t).2
  measOp := (L.zbar j₀).toSymp
  measOp_mem := zeroLogHat_le_dual L (zbar_mem_zeroLogHat L j₀)
  measOp_notMem := zbar_notMem_hat L j₀
  Φm := KnillMeasFaults ι (StdPrepFaults ι)
  meas := stdMeas L j₀ t
  meas_mcp := knillMeas_isMCP S.hat_le_dual (span_range_subtype_val S.hat)
    (StabCode.distGE_iff_frame.1 hd) (isSympDecoder_minWeightSympDecoder _ t)
    (hat_le_zeroLogHat L) (zeroLogHat_le_dual L)
    ((isStateHat_zeroLogHat L).le_dual (zbar_mem_zeroLogHat L j₀))
    (stdShorPrep_isPPP_isPCP (isStateHat_zeroLogHat L) (zeroLogHat_le_dual L) t).1
    (stdShorPrep_isPPP_isPCP (V := S.hat) (isStateHat_zeroLogHat L) (zeroLogHat_le_dual L) t).2
  Φe := ShorFaults ι fun _ => Symp ι F2 × CatFaults ι
  ec := stdEC S t
  ec_ftec := shorEC_fullCat_isFTEC S (span_ecGens S) hd
  Φs := Symp ι F2
  storage := storage ι
  storage_ft := storage_isFTGate S.hat t
  Φc := TeleportFaults S.hat (StdPrepFaults (ι ⊕ ι))
  clifford := cliffordGadget L t
  clifford_ft := cliffordGadget_isFTGate L hd
  Φμ := StdPrepFaults (ι ⊕ ι)
  magic _ := stdMagic L t
  magic_ppp _ := (twoOfPrep_isPPP_isPCP (V := S.hat)
    (T₂ := bellHatMap S.hat (cliffordAction L 1)) (fun p hp => ⟨hp.1, hp.2.1⟩) _
    (stdShorPrep_decodes (isStateHat_pairHat (isPairStateHat_bellHatMap_cliffordAction L 1))
      t)).1
  magic_pcp _ φ hφ := by
    obtain ⟨f₁, f₂, h₁, h₂, hm⟩ := (twoOfPrep_isPPP_isPCP (V := S.hat)
      (T₂ := bellHatMap S.hat (cliffordAction L 1)) (fun p hp => ⟨hp.1, hp.2.1⟩) _
      (stdShorPrep_decodes (isStateHat_pairHat (isPairStateHat_bellHatMap_cliffordAction L 1))
        t)).2 φ hφ
    exact ⟨f₁, f₂, h₁, h₂, (bellHatMap_cliffordAction_one L).le hm⟩
  bellDecoder := minWeightSympDecoder Subtype.val
  bellDecoder_spec := isSympDecoder_minWeightSympDecoder _ t

omit [DecidableEq ι] in
/-- The concrete protocol is a witness of Theorem 13.3. -/
theorem nonempty_ftProtocol_of_stdProtocol (S : StabCode ι) (L : S.LogicalFrame lam) {t : ℕ}
    (hd : S.DistGE (2 * t + 1)) (j₀ : lam) : Nonempty (FTProtocol S L t) := by
  classical
  exact ⟨stdProtocol S L hd j₀⟩

omit [Fintype ι] [DecidableEq ι] in
instance [Finite ι] : Finite (Symp ι F2 →+ Symp ι F2) :=
  Finite.of_injective _ DFunLike.coe_injective

/-- A bound on the number of generators of the ancilla states of all Clifford gadgets: the
largest number of generators used by the Shor-verified preparation of `(I ⊗ Ū)|Φ̄⟩`, over all
additive maps (finitely many) as frame actions. -/
noncomputable def cliffGenBound (S : StabCode ι) : ℕ :=
  sSup (Set.range fun w : Symp ι F2 →+ Symp ι F2 => stdGenCount (pairHat (bellHatMap S.hat w)))

omit [DecidableEq ι] in
theorem stdGenCount_le_cliffGenBound (S : StabCode ι) (w : Symp ι F2 →+ Symp ι F2) :
    stdGenCount (pairHat (bellHatMap S.hat w)) ≤ cliffGenBound S :=
  le_csSup (Set.finite_range _).bddAbove ⟨w, rfl⟩

variable (ι) in
/-- The locations of the EC gadget of the standard protocol. -/
abbrev StdLe (N mS : ℕ) : Type := ShorLoc N mS (ι ⊕ ι ⊕ ι) ι

variable (ι) in
/-- The locations of the preparation gadget of the standard protocol. -/
abbrev StdLp (N mZ : ℕ) : Type := StdPrepLoc ι N mZ

variable (ι) in
/-- The locations of the measurement gadget of the standard protocol: the ancilla preparation and
the transversal Bell measurement. -/
abbrev StdLm (N mZ : ℕ) : Type := StdLp ι N mZ ⊕ (ι ⊕ ι ⊕ ι)

variable (ι) in
/-- The locations of the gate gadgets of the standard protocol: the ancilla preparation of a
Clifford gadget, its transversal Bell measurement, and its transversal correction (the storage
gadget uses the latter). -/
abbrev StdLg (N K : ℕ) : Type := StdPrepLoc (ι ⊕ ι) N K ⊕ (ι ⊕ ι ⊕ ι) ⊕ ι

/-- The number of generator measurements per round of the preparation of `|0̄…0̄⟩`. -/
noncomputable abbrev zeroGenCount {S : StabCode ι} (L : S.LogicalFrame lam) : ℕ :=
  stdGenCount (zeroLogHat L)

/-- **The locations of the fault-tolerant protocol of Theorem 13.3**, constructed: explicit finite
types of locations for the Shor EC gadget (cat preparations, controlled gates, cat measurements
of every generator measurement of every round, final correction), the Shor-verified preparation
(encoder and Shor EC), the Knill measurement (ancilla preparation and transversal Bell
measurement), the Clifford gadgets (ancilla preparation, Bell measurement, correction) and the
storage gadget, with at least as many faulty locations as faults on every branch. -/
noncomputable def stdLocations (S : StabCode ι) (L : S.LogicalFrame lam) {t : ℕ}
    (hd : S.DistGE (2 * t + 1)) (j₀ : lam) :
    (stdProtocol S L hd j₀).Locations (StdLe ι ((t + 1) * (t + 1)) (ecGenCount S))
      (StdLp ι ((t + 1) * (t + 1)) (zeroGenCount L)) (StdLg ι ((t + 1) * (t + 1)) (cliffGenBound S))
      (StdLm ι ((t + 1) * (t + 1)) (zeroGenCount L)) where
  ec := shorECLocated _ (fun j => catStepLocated (ecGens S j)) le_rfl _ t _
  prep := stdShorPrepLocated (zeroLogHat L) t le_rfl
  storage := ⟨fun φ => (Symp.support φ).map ⟨fun i => Sum.inr (Sum.inr i), fun a b h => by
    simpa using h⟩, fun φ => by rw [card_map]; exact le_rfl⟩
  clifford C := teleportLocated S.hat _ _ _ (twoOfPrepLocated (stdShorPrepLocated _ t
    (stdGenCount_le_cliffGenBound S (cliffordAction L C))))
  meas := knillMeasLocated S.hat _ _ _ (stdShorPrepLocated (zeroLogHat L) t le_rfl)

omit [DecidableEq ι] [DecidableEq lam] in
/-- A code of distance at least `2 t + 1` with a logical qubit has at least `2 t + 1` qubits: a
logical Pauli operator outside the stabilizer has weight at least `2 t + 1`. -/
theorem two_mul_add_one_le_card {S : StabCode ι} (L : S.LogicalFrame lam) {t : ℕ}
    (hd : S.DistGE (2 * t + 1)) (j₀ : lam) : 2 * t + 1 ≤ Fintype.card ι := by
  by_contra h
  exact zbar_notMem_hat L j₀ (StabCode.distGE_iff_frame.1 hd _
    (zeroLogHat_le_dual L (zbar_mem_zeroLogHat L j₀))
    (lt_of_le_of_lt (Symp.weight_le_card _) (by omega)))

omit [Fintype ι] [Fintype lam] [DecidableEq lam] in
set_option synthInstance.maxSize 2000 in
instance instDecidableEqStdLe (N mS : ℕ) : DecidableEq (StdLe ι N mS) :=
  inferInstanceAs (DecidableEq (ShorLoc N mS (ι ⊕ ι ⊕ ι) ι))

omit [Fintype ι] [Fintype lam] [DecidableEq lam] in
set_option synthInstance.maxSize 2000 in
instance instDecidableEqStdLp (N mZ : ℕ) : DecidableEq (StdLp ι N mZ) :=
  inferInstanceAs (DecidableEq (StdPrepLoc ι N mZ))

omit [Fintype ι] [Fintype lam] [DecidableEq lam] in
set_option synthInstance.maxSize 2000 in
instance instDecidableEqStdLm (N mZ : ℕ) : DecidableEq (StdLm ι N mZ) :=
  inferInstanceAs (DecidableEq (StdLp ι N mZ ⊕ (ι ⊕ ι ⊕ ι)))

omit [Fintype ι] [Fintype lam] [DecidableEq lam] in
set_option synthInstance.maxSize 2000 in
instance instDecidableEqStdLg (N K : ℕ) : DecidableEq (StdLg ι N K) :=
  inferInstanceAs (DecidableEq (StdPrepLoc (ι ⊕ ι) N K ⊕ (ι ⊕ ι ⊕ ι) ⊕ ι))

variable (S : StabCode ι) (L : S.LogicalFrame lam) (t : ℕ)

/-- **The size of the largest exRec of the standard protocol**: the largest of the preparation
exRec, the gate exRecs (two Shor EC gadgets and a Clifford gadget or the storage) and the
measurement exRec, computed from the explicit location types. -/
noncomputable def stdExRecSize : ℕ :=
  max (Fintype.card (StdLe ι ((t + 1) * (t + 1)) (ecGenCount S)) +
      Fintype.card (StdLp ι ((t + 1) * (t + 1)) (zeroGenCount L)))
    (max (2 * Fintype.card (StdLe ι ((t + 1) * (t + 1)) (ecGenCount S)) +
        Fintype.card (StdLg ι ((t + 1) * (t + 1)) (cliffGenBound S)))
      (Fintype.card (StdLe ι ((t + 1) * (t + 1)) (ecGenCount S)) +
        Fintype.card (StdLm ι ((t + 1) * (t + 1)) (zeroGenCount L))))

omit [DecidableEq ι] in
theorem exRecSizeLE_std :
    ExRecSizeLE (StdLe ι ((t + 1) * (t + 1)) (ecGenCount S))
      (StdLp ι ((t + 1) * (t + 1)) (zeroGenCount L))
      (StdLm ι ((t + 1) * (t + 1)) (zeroGenCount L))
      (fun _ : FTProtocol.GateLabel lam => StdLg ι ((t + 1) * (t + 1)) (cliffGenBound S))
      (stdExRecSize S L t) :=
  ⟨le_max_left _ _, fun _ => (le_max_left _ _).trans (le_max_right _ _),
    (le_max_right _ _).trans (le_max_right _ _)⟩

omit [DecidableEq ι] in
/-- The size of the EC gadget of the standard protocol: `(t + 1)²` rounds of `m` cat-state
measurements of `3 n` locations each, and the `n` locations of the correction. -/
theorem card_stdLe :
    Fintype.card (StdLe ι ((t + 1) * (t + 1)) (ecGenCount S)) =
      (t + 1) * (t + 1) * ecGenCount S * (3 * Fintype.card ι) + Fintype.card ι := by
  simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin,
    sum_const, card_univ, smul_eq_mul]
  ring

variable {S L t}

omit [DecidableEq ι] [DecidableEq lam] in
theorem t_add_one_le_stdExRecSize (hd : S.DistGE (2 * t + 1)) (j₀ : lam) :
    t + 1 ≤ stdExRecSize S L t := by
  have h := two_mul_add_one_le_card L hd j₀
  have : Fintype.card ι ≤ Fintype.card (StdLe ι ((t + 1) * (t + 1)) (ecGenCount S)) := by
    rw [card_stdLe]
    omega
  exact le_trans (by omega) ((Nat.le_add_right _ _).trans (le_max_left _ _))

/-- **Theorem 14.6 for the concrete protocol of Theorem 13.3**, with its locations constructed
(`stdLocations`): for every one-block circuit `C` of logical Clifford gates and waits with a
deterministic ideal outcome, noise of rate at most `q` on `FT(C)` is simulated by noise of rate at
most `A.choose (t + 1) * q ^ (t + 1)` on `C`, with `A = stdExRecSize` the size of the largest
exRec. No location data is assumed: it is that of the gadgets of the protocol. -/
theorem stdProtocol_levelReduces (hd : S.DistGE (2 * t + 1)) (j₀ : lam) {n : ℕ}
    (c : Fin n → FTProtocol.GateLabel lam)
    (hdet : ((stdProtocol S L hd j₀).toLocated hd (stdLocations S L hd j₀)).IsDeterministic c)
    (I : Type*) [Fintype I] {q : ℝ} (hq : 0 ≤ q) :
    LevelReduces I (((stdProtocol S L hd j₀).toLocated hd (stdLocations S L hd j₀)).ftCircuit c
      hdet) (((stdProtocol S L hd j₀).toLocated hd (stdLocations S L hd j₀)).logCircuit c) q
      ((stdExRecSize S L t).choose (t + 1) * q ^ (t + 1)) :=
  (stdProtocol S L hd j₀).levelReduces hd (stdLocations S L hd j₀) c hdet I (exRecSizeLE_std S L t)
    hq

/-- **One level of fault tolerance for the concrete protocol of Theorem 13.3, in threshold form**
(Gottesman, eqs. (14.49), (14.50)): with `A = stdExRecSize`, `c = A.choose (t + 1)` and
`p_th = c ^ (-1 / t)`, the outcome of `FT(C)` under adversarial local stochastic noise of rate
`p` is within `(n + 2) * p_th * (p / p_th) ^ (t + 1)` of the ideal one, for every one-block
circuit `C` of logical Clifford gates and waits with a deterministic ideal outcome. -/
theorem stdProtocol_statDist_out_le_thresholdRate (hd : S.DistGE (2 * t + 1)) (j₀ : lam)
    (ht : t ≠ 0) {n : ℕ} (c : Fin n → FTProtocol.GateLabel lam)
    (hdet : ((stdProtocol S L hd j₀).toLocated hd (stdLocations S L hd j₀)).IsDeterministic c)
    {I : Type*} [Fintype I] {p : ℝ} (hp : 0 ≤ p)
    (ν : AdvNoise (((stdProtocol S L hd j₀).toLocated hd (stdLocations S L hd j₀)).ftCircuit c
      hdet) I) (hν : ∀ l, ν.rate l ≤ p) :
    totalVariationDistance ν.out (pointDist 0) ≤ (n + 2) *
      (thresholdRate ((stdExRecSize S L t).choose (t + 1)) t *
        (p / thresholdRate ((stdExRecSize S L t).choose (t + 1)) t) ^ (t + 1)) := by
  obtain ⟨ν', hout, hrate⟩ := stdProtocol_levelReduces hd j₀ c hdet I hp ν hν
  rw [← hout]
  have h := ν'.totalVariationDistance_out_ideal_le_card_mul hrate
  have hc : (0 : ℝ) < (stdExRecSize S L t).choose (t + 1) :=
    by exact_mod_cast Nat.choose_pos (t_add_one_le_stdExRecSize hd j₀)
  have hform := mul_pow_sum_eq_thresholdRate hc ht p 1
  simp only [range_one, sum_singleton, pow_zero, pow_one] at hform
  rw [show ((stdExRecSize S L t).choose (t + 1) : ℝ) * p ^ (t + 1) =
    p * (((stdExRecSize S L t).choose (t + 1) : ℝ) * p ^ t) by ring, hform] at h
  simpa [LocatedProtocol.logCircuit] using h

/-- Circuits of waits have a deterministic ideal outcome for the concrete protocol: the measured
`Z̄` is a stabilizer of the prepared `|0̄…0̄⟩`. -/
theorem stdProtocol_isDeterministic_waits (hd : S.DistGE (2 * t + 1)) (j₀ : lam) (n : ℕ) :
    ((stdProtocol S L hd j₀).toLocated hd (stdLocations S L hd j₀)).IsDeterministic
      (fun _ : Fin n => (none : FTProtocol.GateLabel lam)) :=
  LocatedProtocol.isDeterministic_of_act_eq_id _ _ (fun _ => rfl) fun τ hτ =>
    (isStateHat_zeroLogHat L).le_dual (zbar_mem_zeroLogHat L j₀) τ hτ

end Std

/-! ### Multi-block circuits with transversal `CNOT`s for the concrete protocol -/

section StdCSS

variable {ι lam : Type} [Fintype ι] [DecidableEq ι] [Fintype lam] [DecidableEq lam]
  (C : CSSCode ι) (L : C.toStabCode.LogicalFrame lam) {t : ℕ}
  (hd : C.toStabCode.DistGE (2 * t + 1)) (j₀ : lam)

/-- **The concrete multi-block protocol for a CSS code**: the protocol of Theorem 13.3 with its
constructed locations for the preparation, measurement, EC and one-block gates (every logical
Clifford gate by teleportation, and the wait), and the transversal `CNOT` as the two-block
gate. -/
noncomputable def stdCSSProtocol :
    MBProtocol ι C.toStabCode.hat t (FTProtocol.GateLabel lam) Unit
      (StdLe ι ((t + 1) * (t + 1)) (ecGenCount C.toStabCode))
      (StdLp ι ((t + 1) * (t + 1)) (zeroGenCount L))
      (StdLm ι ((t + 1) * (t + 1)) (zeroGenCount L))
      (fun _ => StdLg ι ((t + 1) * (t + 1)) (cliffGenBound C.toStabCode)) (fun _ => ι) where
  toLocatedProtocol := (stdProtocol C.toStabCode L hd j₀).toLocated hd
    (stdLocations C.toStabCode L hd j₀)
  Φ₂ _ := Symp ι F2 × Symp ι F2
  gate₂ _ := transversalCNOT
  act₂ _ := cnotHom
  act₂_frame _ := isPairFrameAction_cnotHom C
  gate₂_ft _ := transversalCNOT_isFTGate C t
  gate₂Loc _ := transversalCNOTLocated

/-- The size of the largest exRec of the concrete multi-block protocol, transversal `CNOT`
exRecs (four EC gadgets and `n` gate locations) included. -/
noncomputable def stdCSSExRecSize (t : ℕ) : ℕ :=
  max (stdExRecSize C.toStabCode L t)
    (4 * Fintype.card (StdLe ι ((t + 1) * (t + 1)) (ecGenCount C.toStabCode)) + Fintype.card ι)

omit [DecidableEq ι] in
theorem exRecSizeLE_stdCSS :
    MBProtocol.ExRecSizeLE (StdLe ι ((t + 1) * (t + 1)) (ecGenCount C.toStabCode))
      (StdLp ι ((t + 1) * (t + 1)) (zeroGenCount L))
      (StdLm ι ((t + 1) * (t + 1)) (zeroGenCount L))
      (fun _ : FTProtocol.GateLabel lam =>
        StdLg ι ((t + 1) * (t + 1)) (cliffGenBound C.toStabCode)) (fun _ : Unit => ι)
      (stdCSSExRecSize C L t) := by
  obtain ⟨h1, h2, h3⟩ := exRecSizeLE_std C.toStabCode L t
  exact ⟨h1.trans (le_max_left _ _), fun g => (h2 g).trans (le_max_left _ _),
    fun _ => le_max_right _ _, h3.trans (le_max_left _ _)⟩

/-- **One level of fault tolerance for multi-block circuits of the concrete protocol on a CSS
code**, in threshold form: for every circuit on `m` blocks of logical Clifford gates (by
teleportation), waits and transversal `CNOT`s with deterministic ideal outcomes, the outcomes of
`FT(C)` under adversarial local stochastic noise of rate `p` are within
`(2 m + n) * p_th * (p / p_th) ^ (t + 1)` of ideal, with `p_th = c ^ (-1 / t)`,
`c = A.choose (t + 1)` and `A = stdCSSExRecSize` the size of the largest exRec, computed from the
constructed locations. -/
theorem stdCSSProtocol_statDist_out_le_thresholdRate (ht : t ≠ 0) {m n : ℕ}
    (op : Fin n → MBGate m (FTProtocol.GateLabel lam) Unit)
    (hdet : (stdCSSProtocol C L hd j₀).IsDeterministic op) {I : Type*} [Fintype I] {p : ℝ}
    (hp : 0 ≤ p) (ν : AdvNoise ((stdCSSProtocol C L hd j₀).ftCircuit op hdet) I)
    (hν : ∀ l, ν.rate l ≤ p) :
    totalVariationDistance ν.out (pointDistOn 0) ≤ (2 * m + n) *
      (thresholdRate ((stdCSSExRecSize C L t).choose (t + 1)) t *
        (p / thresholdRate ((stdCSSExRecSize C L t).choose (t + 1)) t) ^ (t + 1)) :=
  (stdCSSProtocol C L hd j₀).statDist_out_le_thresholdRate op hdet (exRecSizeLE_stdCSS C L) ht
    ((t_add_one_le_stdExRecSize hd j₀).trans (le_max_left _ _)) hp ν hν

/-- Multi-block circuits of waits have deterministic ideal outcomes for the concrete multi-block
protocol. -/
theorem stdCSSProtocol_isDeterministic_waits {m n : ℕ} (b : Fin n → Fin m) :
    (stdCSSProtocol C L hd j₀).IsDeterministic
      (fun i => MBGate.one (none : FTProtocol.GateLabel lam) (b i)) := by
  refine MBProtocol.isDeterministic_of_opAct_eq_id _ _ (fun i => ?_) fun τ hτ =>
    (isStateHat_zeroLogHat L).le_dual (zbar_mem_zeroLogHat L j₀) τ hτ
  refine AddMonoidHom.ext fun s => funext fun b' => ?_
  change (if b' = b i then (AddMonoidHom.id _) (s (b i)) else s b') = s b'
  split_ifs with h
  · rw [h]
    rfl
  · rfl

end StdCSS

end PauliFrame
