/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.PhaseCodeTower
import FTQCLean.FT.Tower.QuantumTower

/-!
# The phase code under the quantum Steane tower: the Born rule

`FTQCLean.FT.Tower.PhaseCodeTower` proves the threshold of the three-qubit phase code feeding the
Steane tower (`PhaseTower.toleratesRate_phaseCode`) in the two-bit sampling semantics of CSS
circuits. This file transfers it to quantum mechanics: the outcome distributions are the
Born-rule outcome distributions of the quantum circuits (`CSSTower.Circuit.bornLaw`, with the
Kraus operators of `FTQCLean.FT.Tower.BornBridge`) and the outer tower is the quantum tower
`CSSTower.towerQ` of `FTQCLean.FT.Tower.QuantumTower`.

## The transfer

The two-bit semantics is the Born rule for every circuit whose `CNOT`s and measurements act on
prepared qubits (`CSSTower.Circuit.bornLaw_eq_lawOf`). The phase-code simulation `PFT(D)` has
this property as soon as every location of `D`, waits included, acts on prepared qubits
(`PhaseTower.prepFirst_pft`): its gadgets prepare their ancillas (the cat state of the EC gadget,
the parity ancilla of the `Z` measurement), and the EC gadget of a link couples its ancilla to a
data block which was prepared by the gadget of a preparation of `D`. For the levels of the
quantum tower this is arranged by `CSSTower.fixC` (the waits on unprepared qubits become
preparations, which changes no outcome), exactly as between two levels of `towerQ`.

## Main statements

* `PhaseTower.prepFirst_pft`: `PFT(D)` acts on prepared qubits if every location of `D` does.
* `CSSTower.qbiased`: the quantum circuit under the two-kind (biased) noise model of
  `CSSTower.biased` — a phase fault `inl x` or any fault `inr x` per location, Born-rule outcome
  distributions.
* `PhaseTower.phaseReductionQ` (**Lemma 14.5 and Theorem 14.6 for the phase code, Born rule**):
  `PFT(D')` under biased noise and `D` under Pauli noise form a `LevelReduction` between the
  quantum noisy circuits, with the bad locations and malignant sets of `PhaseTower.phaseReduction`
  (two phase faults or one other fault in an extended rectangle of at most `51` locations).
* `PhaseTower.phaseCode_born_statDist_le` (**Theorem 14.7 for the phase code under the quantum
  Steane tower**): if `p_b = C(51, 2) p_Z² + 51 p_X ≤ 1 / 327645`, the Born-rule outcome
  distribution of the phase-code compilation of the level `l` of the quantum tower of a CSS
  circuit `C`, under every adversarial local stochastic biased noise of rates `p_Z`, `p_X`, is
  within `T p_th (p_b / p_th) ^ (2 ^ l)` of the Born-rule outcome distribution of the ideal
  quantum circuit `C`.
* `PhaseTower.toleratesRate_phaseCode_born` (Theorem 10.4 in the same setting) and
  `PhaseTower.bell_phaseCode_born` (the quantum Bell circuit, with `p_Z = 10⁻⁵ > p_th`).

## Restrictions

* CSS circuits only (`|0⟩`/`|+⟩` preparations, `CNOT`, waits, `Z`/`X` measurements) at the
  outer level: the phase code has no gadget for `H` or `S` here. The book's gadgets for the
  missing Clifford gates (`Q` by Figure 15.10, `R_{π/4}` by the magic state `|0⟩ + i|1⟩`) are
  checked as Hilbert-space identities in `FTQCLean.FT.Tower.PhaseCodeGates`; composing them with
  the tower needs magic-state inputs on the phase code, which this two-bit-based transfer cannot
  represent.
* The noise model is that of `PhaseTower.phaseReduction`: Pauli faults fixed in advance, phase
  faults at rate `p_Z` and other faults at rate `p_X` at every location, `CNOT`s included (the
  physical mechanism of a bias-preserving `CNOT` is not modelled; see
  `FTQCLean.FT.Tower.PhaseCodeGates` for why a qubit `CNOT` cannot be one).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.7.2 (pp. 301-304), Lemma 14.5, Theorems 14.6, 14.7 and 10.4, Section 2.3 (the Born
rule).
-/

open Finset

namespace PhaseTower

open CSSTower

/-! ### `PFT(D)` acts on prepared qubits -/

section PrepFirstPFT

/-- **`PrepFirst` along an injective placement**: a program placed by an injective map of qubits
(and any map of labels) acts on prepared qubits if the original program does. -/
theorem prepFirst_map {Q₁ Q₂ L₁ L₂ : Type} (ι : Q₁ → Q₂) (hι : Function.Injective ι)
    (lab : L₁ → L₂) {S : Set Q₁} {T : Set Q₂}
    (hST : ι '' S ⊆ T) {P : List (L₁ × Op Q₁)} (hP : PrepFirst S P) :
    PrepFirst T (P.map fun x => (lab x.1, x.2.map ι hι)) := by
  induction P generalizing S T with
  | nil => trivial
  | cons x P ih =>
    obtain ⟨l, op⟩ := x
    cases op with
    | prep q =>
      exact ih (S := insert q S) (T := insert (ι q) T)
        (by rw [Set.image_insert_eq]; exact Set.insert_subset_insert hST) hP
    | cnot a b h => exact ⟨hST ⟨a, hP.1, rfl⟩, hST ⟨b, hP.2.1, rfl⟩, ih hST hP.2.2⟩
    | meas q => exact ⟨hST ⟨q, hP.1, rfl⟩, ih hST hP.2⟩
    | wait q => exact ih hST hP

/-- A preparation of the original program is a preparation of the placed one. -/
theorem mem_prepSet_map {Q₁ Q₂ L₁ L₂ : Type} (ι : Q₁ → Q₂) (hι : Function.Injective ι)
    (lab : L₁ → L₂) {P : List (L₁ × Op Q₁)} {q : Q₁}
    (hq : q ∈ prepSet P) : ι q ∈ prepSet (P.map fun x => (lab x.1, x.2.map ι hι)) := by
  obtain ⟨l, hl⟩ := hq
  exact ⟨lab l, List.mem_map.mpr ⟨_, hl, rfl⟩⟩

theorem progL_eleven {X : Type} (f : Fin 11 → Op X) :
    progL f = [(0, f 0), (1, f 1), (2, f 2), (3, f 3), (4, f 4), (5, f 5), (6, f 6), (7, f 7),
      (8, f 8), (9, f 9), (10, f 10)] := rfl

theorem progL_seven {X : Type} (f : Fin 7 → Op X) :
    progL f = [(0, f 0), (1, f 1), (2, f 2), (3, f 3), (4, f 4), (5, f 5), (6, f 6)] := rfl

/-- The EC gadget acts on prepared qubits once its data block is prepared. -/
theorem pf_ecL : PrepFirst (Set.range Sum.inl) (progL ecOpL) := by
  rw [progL_eleven]
  simp [PrepFirst, ecOpL]

/-- The preparation gadgets act on prepared qubits. -/
theorem pf_prepL (b : Bool) : PrepFirst (∅ : Set GQ1) (progL (prepOpL b)) := by
  rw [progL_seven]
  cases b <;> simp [PrepFirst, prepOpL]

/-- The preparation gadgets prepare the whole block. -/
theorem mem_prepSet_prepL (b : Bool) (i : Fin 3) :
    (Sum.inl i : GQ1) ∈ prepSet (progL (prepOpL b)) := by
  rw [progL_seven]
  cases b <;> fin_cases i
  · exact ⟨2, by simp [prepOpL]⟩
  · exact ⟨0, by simp [prepOpL]⟩
  · exact ⟨1, by simp [prepOpL]⟩
  · exact ⟨2, by simp [prepOpL]⟩
  · exact ⟨3, by simp [prepOpL]⟩
  · exact ⟨4, by simp [prepOpL]⟩

/-- The measurement gadgets act on prepared qubits once their block is prepared. -/
theorem pf_measL (b : Bool) : PrepFirst (Set.range Sum.inl : Set GQ1) (progL (measOpL b)) := by
  rw [progL_seven]
  cases b <;> simp [PrepFirst, measOpL]

/-- The wait gadget acts on prepared qubits. -/
theorem pf_waitL : PrepFirst (∅ : Set GQ1) (progL waitOpL) := by
  rw [progL_seven]
  simp [PrepFirst, waitOpL]

/-- The `CNOT` gadget acts on prepared qubits once its two blocks are prepared. -/
theorem pf_cnotL : PrepFirst (Set.range Sum.inl : Set GQ2) (progL cnotOpL) := by
  rw [progL_seven]
  simp [PrepFirst, cnotOpL]

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] {P : List (L × Op Q)}

/-- The data blocks of the qubits `S` in `PFT(D)`. -/
def dataP (P : List (L × Op Q)) (S : Set Q) : Set (PQ P) :=
  {y | ∃ q ∈ S, ∃ i, y = Sum.inl (q, i)}

/-- **The EC gadget of a link acts on prepared qubits** once its data block is prepared. -/
theorem pf_ecProg (k : Lnk P) {T : Set (PQ P)} (hT : ∀ i, (Sum.inl (k.val.2, i) : PQ P) ∈ T) :
    PrepFirst T (ecProg P k) :=
  prepFirst_map _ _ _ (by rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩; exact hT i) pf_ecL

/-- **The EC gadgets of the outgoing links of a location act on prepared qubits.** -/
theorem pf_ecsOf (l : L) (qs : List Q) {T : Set (PQ P)}
    (hT : ∀ q ∈ qs, ∀ i, (Sum.inl (q, i) : PQ P) ∈ T) : PrepFirst T (ecsOf P l qs) := by
  refine PrepFirst.flatMap fun q hq => ?_
  split_ifs with h
  · exact pf_ecProg ⟨(l, q), h⟩ (hT q hq)
  · trivial

/-- **The gadget of a location acts on prepared qubits** if the data blocks it acts on (when it is
not a preparation) are prepared. -/
theorem pf_gadProg (l : L) (b : Bool) (op : Op Q) {T : Set (PQ P)}
    (hT : ∀ q ∈ op.supp, (∀ q', op ≠ .prep q') → ∀ i, (Sum.inl (q, i) : PQ P) ∈ T) :
    PrepFirst T (gadProg P l b op) := by
  cases op with
  | prep q => exact prepFirst_map _ _ _ (by simp) (pf_prepL b)
  | cnot a c h =>
    have ha := hT a (by simp [Op.supp]) (fun _ he => by cases he)
    have hc := hT c (by simp [Op.supp]) (fun _ he => by cases he)
    refine prepFirst_map _ _ _ ?_ pf_cnotL
    rintro _ ⟨_, ⟨(i | i), rfl⟩, rfl⟩
    · exact ha i
    · exact hc i
  | meas q =>
    have hq := hT q (by simp [Op.supp]) (fun _ he => by cases he)
    refine prepFirst_map _ _ _ ?_ (pf_measL b)
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact hq i
  | wait q => exact prepFirst_map _ _ _ (by simp) pf_waitL

/-- The preparation gadget of `q` prepares the data block of `q`. -/
theorem mem_prepSet_gadProg (l : L) (b : Bool) (q : Q) (i : Fin 3) :
    (Sum.inl (q, i) : PQ P) ∈ prepSet (gadProg P l b (.prep q)) :=
  mem_prepSet_map (ι1 P q l) (ι1_injective P q l) (pg P l) (mem_prepSet_prepL b i)

/-- **`PFT(D)` acts on prepared qubits only**, if every location of `D` (waits included) acts on
prepared qubits. -/
theorem prepFirst_flatMap_phaseBlock (β : L → Bool) (R : List (L × Op Q)) (S : Set Q)
    (hR : PrepFirstS S R) : PrepFirst (dataP P S) (R.flatMap (blockProg P β)) := by
  induction R generalizing S with
  | nil => trivial
  | cons x R ih =>
    obtain ⟨l, op⟩ := x
    rw [List.flatMap_cons, blockProg, List.append_assoc]
    have hdat : ∀ {S : Set Q} {q : Q}, q ∈ S → ∀ i, (Sum.inl (q, i) : PQ P) ∈ dataP P S :=
      fun hq i => ⟨_, hq, i, rfl⟩
    cases op with
    | prep q =>
      refine PrepFirst.append (pf_gadProg l _ _ fun _ _ hne => absurd rfl (hne q))
        (PrepFirst.append (pf_ecsOf l _ fun q' hq' i => ?_) ((ih _ hR).mono fun y hy => ?_))
      · simp only [Op.supp, List.mem_singleton] at hq'
        subst hq'
        exact Or.inr (mem_prepSet_gadProg l _ _ i)
      · obtain ⟨q', hq', i, rfl⟩ := hy
        rcases hq' with rfl | hq'
        · exact Or.inl (Or.inr (mem_prepSet_gadProg l _ _ i))
        · exact Or.inl (Or.inl (hdat hq' i))
    | cnot a c h =>
      obtain ⟨ha, hc, hR⟩ := hR
      have hsub : ∀ q' ∈ (Op.cnot a c h).supp, ∀ i, (Sum.inl (q', i) : PQ P) ∈ dataP P S := by
        intro q' hq'
        simp only [Op.supp, List.mem_cons, List.not_mem_nil, or_false] at hq'
        rcases hq' with rfl | rfl
        · exact hdat ha
        · exact hdat hc
      exact (pf_gadProg l _ _ fun q' hq' _ => hsub q' hq').append
        ((pf_ecsOf l _ fun q' hq' i => Or.inl (hsub q' hq' i)).append
          ((ih S hR).mono (Set.subset_union_left.trans Set.subset_union_left)))
    | meas q =>
      obtain ⟨hq, hR⟩ := hR
      have hsub : ∀ q' ∈ (Op.meas q).supp, ∀ i, (Sum.inl (q', i) : PQ P) ∈ dataP P S := by
        intro q' hq'
        simp only [Op.supp, List.mem_singleton] at hq'
        subst hq'
        exact hdat hq
      exact (pf_gadProg l _ _ fun q' hq' _ => hsub q' hq').append
        ((pf_ecsOf l _ fun q' hq' i => Or.inl (hsub q' hq' i)).append
          ((ih S hR).mono (Set.subset_union_left.trans Set.subset_union_left)))
    | wait q =>
      obtain ⟨hq, hR⟩ := hR
      have hsub : ∀ q' ∈ (Op.wait q).supp, ∀ i, (Sum.inl (q', i) : PQ P) ∈ dataP P S := by
        intro q' hq'
        simp only [Op.supp, List.mem_singleton] at hq'
        subst hq'
        exact hdat hq
      exact (pf_gadProg l _ _ fun q' hq' _ => hsub q' hq').append
        ((pf_ecsOf l _ fun q' hq' i => Or.inl (hsub q' hq' i)).append
          ((ih S hR).mono (Set.subset_union_left.trans Set.subset_union_left)))

variable {Out : Type}

/-- **`PFT(D)` acts on prepared qubits only** (its `CNOT`s and measurements), if every location
of `D`, waits included, does. -/
theorem prepFirst_pft (C : Circuit Out) (hC : PrepFirstS ∅ C.prog) :
    PrepFirst ∅ (pft C).prog :=
  (prepFirst_flatMap_phaseBlock C.basis C.prog ∅ hC).mono fun _ hy => by
    obtain ⟨_, hq, -⟩ := hy
    exact hq.elim

/-- **The phase-code compilation of `D'` acts on prepared qubits**, for every `D` whose `CNOT`s and
measurements do (`D'` = `CSSTower.fixC D`). -/
theorem prepFirst_pft_fixC (D : Circuit Out) (hD : PrepFirst ∅ D.prog) :
    PrepFirst ∅ (pft (fixC D)).prog :=
  prepFirst_pft _ (prepFirstS_fixC D hD)

end PrepFirstPFT

end PhaseTower

/-! ### The quantum circuit under biased noise -/

namespace CSSTower

variable {Out : Type} [Fintype Out] [DecidableEq Out]

/-- **The quantum circuit under the two-kind (biased) noise model**: the realizations of
`CSSTower.biased` (a phase fault at `l` if `inl l` is in the fault path, any fault if `inr l` is),
with the Born-rule outcome distribution of the quantum circuit with these Pauli faults on
`|0…0⟩`. -/
noncomputable def qbiased (C : Circuit Out) : NoisyCircuit (C.L ⊕ C.L) Out where
  Real Φ := (biased C).Real Φ
  out F := C.bornLaw F.val
  ideal := C.bornLaw 0
  isProbDist_out _ := C.isProbDist_bornLaw _
  isProbDist_ideal := C.isProbDist_bornLaw _
  out_empty F := by
    have : F.val = 0 := funext fun l => (F.property l).2 (notMem_empty _) (notMem_empty _)
    change C.bornLaw F.val = _
    rw [this]

theorem qbiased_out (C : Circuit Out) {Φ : Finset (C.L ⊕ C.L)} (F : (qbiased C).Real Φ) :
    (qbiased C).out F = C.bornLaw F.val := rfl

theorem qbiased_ideal (C : Circuit Out) : (qbiased C).ideal = C.bornLaw 0 := rfl

/-- On a circuit whose `CNOT`s and measurements act on prepared qubits, the quantum biased noisy
circuit has the outcome distributions of the two-bit one. -/
theorem qbiased_out_eq (C : Circuit Out) (hC : PrepFirst ∅ C.prog) {Φ : Finset (C.L ⊕ C.L)}
    (F : (qbiased C).Real Φ) : (qbiased C).out F = (biased C).out F :=
  C.bornLaw_eq_lawOf hC _

end CSSTower

namespace PhaseTower

open CSSTower PhaseCodeThreshold

/-! ### The level reduction in the Born rule -/

section Reduction

variable {Out : Type} [Fintype Out] [DecidableEq Out]

/-- **Biased noise on `PFT(D')` reduces to Pauli noise on `D`, in the Born rule** (Gottesman,
Lemma 14.5 and Theorem 14.6 for the phase code, `t = 1`): for a CSS circuit `D` whose `CNOT`s and
measurements act on prepared qubits, the Born-rule outcome distribution of the phase-code
compilation of `D' = CSSTower.fixC D` with biased faults confined to `Φ` is that of `D` with Pauli
faults confined to the bad locations of `Φ`. The bad locations and malignant sets are those of
`PhaseTower.phaseReduction` (`D'`). -/
noncomputable def phaseReductionQ (D : Circuit Out) (hD : PrepFirst ∅ D.prog) :
    LevelReduction (qbiased (pft (fixC D))) (qnoisy D) where
  bad := (phaseReduction (fixC D)).bad
  malignant := (phaseReduction (fixC D)).malignant
  sim {Φ} F := by
    obtain ⟨f, hf⟩ := F
    obtain ⟨⟨g, hg⟩, h⟩ := (phaseReduction (fixC D)).sim (Φ := Φ) ⟨f, hf⟩
    refine ⟨⟨g, hg⟩, ?_⟩
    change lawOf ((fixC D).outcome g) = lawOf ((pft (fixC D)).outcome f) at h
    change D.bornLaw g = (pft (fixC D)).bornLaw f
    exact (D.bornLaw_eq_lawOf hD g).trans
      ((congrArg lawOf (congrFun (outcome_fixC D hD) g)).symm.trans
        (h.trans ((pft (fixC D)).bornLaw_eq_lawOf (prepFirst_pft_fixC D hD) f).symm))
  exists_disjoint_witness := (phaseReduction (fixC D)).exists_disjoint_witness

theorem malignant_phaseReductionQ (D : Circuit Out) (hD : PrepFirst ∅ D.prog) (j : D.L) :
    (phaseReductionQ D hD).malignant j = PhaseCodeTower.exMal
      ((wir (fixC D).nodup).exRec (Le := Fin 11) (Lg := fun _ => Fin 7) j fun _ => false) 1 :=
  rfl

/-- **The rate of a location of `D` after the reduction** is at most
`p_b = C(51, 2) p_Z² + 51 p_X`. -/
theorem rate_phaseReductionQ_le (D : Circuit Out) (hD : PrepFirst ∅ D.prog) {pZ pX : ℝ}
    (hZ : 0 ≤ pZ) (hX : 0 ≤ pX) (j : D.L) :
    (phaseReductionQ D hD).rate (biasedRate pZ pX) j ≤ failBound 51 1 pZ pX := by
  rw [LevelReduction.rate, malignant_phaseReductionQ]
  exact PhaseCodeTower.sum_exMal_le _ 1 hZ hX (card_exRec_le (fixC D) j _)

omit [Fintype Out] in
/-- Without faults, the phase-code compilation of `D'` has the Born-rule ideal outcome distribution
of `D`. -/
theorem bornLaw_pft_fixC_zero [Finite Out] (D : Circuit Out) (hD : PrepFirst ∅ D.prog) :
    (pft (fixC D)).bornLaw 0 = D.bornLaw 0 := by
  have := Fintype.ofFinite Out
  have h := ideal_pft (fixC D)
  change lawOf ((pft (fixC D)).outcome 0) = lawOf ((fixC D).outcome 0) at h
  exact ((pft (fixC D)).bornLaw_eq_lawOf (prepFirst_pft_fixC D hD) 0).trans (h.trans
    ((congrArg lawOf (congrFun (outcome_fixC D hD) 0)).trans (D.bornLaw_eq_lawOf hD 0).symm))

end Reduction

/-! ### The threshold theorem -/

section Tower

variable {Out : Type} [Fintype Out] [DecidableEq Out] {I : Type} [Fintype I]

/-- **The bottom of the phase-code tower**: the phase-code compilation of the level `l` of the
quantum Steane tower of `C` (with its waits on unprepared qubits turned into preparations). -/
noncomputable abbrev phaseTowerQ (C : Circuit Out) (l : ℕ) : Circuit Out :=
  pft (fixC (towerQ C l))

/-- **Theorem 14.7 for the phase code under the quantum Steane tower** (Gottesman, Section 15.7.2,
Theorems 14.6 and 14.7, Born rule). Let `C` be a CSS circuit with `T` locations whose `CNOT`s and
measurements act on prepared qubits, and let `p_Z, p_X ≥ 0` with
`p_b = C(51, 2) p_Z² + 51 p_X ≤ p_th = 1 / 327645`. Under every adversarial local stochastic biased
noise (phase faults of rate at most `p_Z`, other Pauli faults of rate at most `p_X`) on the
phase-code compilation of the level `l` of the quantum tower of `C`, the Born-rule outcome
distribution is within `T p_th (p_b / p_th) ^ (2 ^ l)` of the Born-rule outcome distribution of
the ideal quantum circuit `C`. No hypothesis on the levels. -/
theorem phaseCode_born_statDist_le (C : Circuit Out) (hC : PrepFirst ∅ C.prog) {pZ pX : ℝ}
    (hZ : 0 ≤ pZ) (hX : 0 ≤ pX) (hreg : failBound 51 1 pZ pX ≤ towerThreshold) (l : ℕ)
    (ν : AdvNoise (qbiased (phaseTowerQ C l)) I) (hν : ∀ x, ν.rate x ≤ biasedRate pZ pX x) :
    totalVariationDistance ν.out (C.bornLaw 0) ≤
      Fintype.card C.L * (towerThreshold * (failBound 51 1 pZ pX / towerThreshold) ^ (2 ^ l)) := by
  set R := phaseReductionQ (towerQ C l) (prepFirst_towerQ C hC l)
  have hf : 0 ≤ failBound 51 1 pZ pX := by unfold failBound; positivity
  have hrate : ∀ j, (R.reduce ν).rate j ≤ failBound 51 1 pZ pX := fun j => by
    rw [LevelReduction.reduce_rate]
    refine le_trans (sum_le_sum fun S _ => prod_le_prod₀ (fun x _ => ν.rate_nonneg x)
      fun x _ => hν x) (rate_phaseReductionQ_le _ _ hZ hX j)
  rw [← R.reduce_out ν, ← qnoisy_ideal]
  exact towerQ_born_statDist_le C hC hf hreg l (R.reduce ν) hrate

/-- **Theorem 10.4 for the phase code under the quantum Steane tower**: if
`C(51, 2) p_Z² + 51 p_X < 1 / 327645`, the phase-code compilations of the levels of the quantum
tower of `C` reach every accuracy in the Born rule, under every adversarial local stochastic
biased noise of rates `p_Z` and `p_X`. -/
theorem toleratesRate_phaseCode_born (C : Circuit Out) (hC : PrepFirst ∅ C.prog) {pZ pX : ℝ}
    (hZ : 0 ≤ pZ) (hX : 0 ≤ pX) (hreg : failBound 51 1 pZ pX < towerThreshold) :
    ∀ ε : ℝ, 0 < ε → ∃ l₀ : ℕ, ∀ l, l₀ ≤ l →
      ∀ ν : AdvNoise (qbiased (phaseTowerQ C l)) I,
        (∀ x, ν.rate x ≤ biasedRate pZ pX x) → totalVariationDistance ν.out (C.bornLaw 0) ≤ ε := by
  have hf : 0 ≤ failBound 51 1 pZ pX := by unfold failBound; positivity
  have h := toleratesRate_of_bottom (Loc := fun k => (towerQ C k).L) (I := I)
    (fun k => qnoisy (towerQ C k)) (fun k => qbiased (phaseTowerQ C k))
    (fun k => phaseReductionQ (towerQ C k) (prepFirst_towerQ C hC k))
    (fun _ => biasedRate pZ pX) (fun k j => rate_phaseReductionQ_le _ _ hZ hX j)
    (towerQ_born_toleratesRate C hC hf hreg)
  simpa only [qnoisy_ideal, towerQ_zero] using h

/-- **The quantum Bell circuit under the phase code and the quantum tower**: with phase rate
`p_Z = 10⁻⁵` (above the Steane threshold `1 / 327645`) and no other fault, the Born-rule outcome
distribution of every level `l` gives `(0, 0)` and `(1, 1)` probability `1 / 2` each, up to
`5 p_th (p_b / p_th) ^ (2 ^ l)` with `p_b = C(51, 2) 10⁻¹⁰ < p_th`. -/
theorem bell_phaseCode_born (l : ℕ) (ν : AdvNoise (qbiased (phaseTowerQ bell l)) I)
    (hν : ∀ x, ν.rate x ≤ biasedRate (1 / 100000) 0 x) :
    totalVariationDistance ν.out (fun x : Bool × Bool => if x.1 = x.2 then 1 / 2 else 0) ≤
      5 * (towerThreshold * (failBound 51 1 (1 / 100000) 0 / towerThreshold) ^ (2 ^ l)) := by
  have h := phaseCode_born_statDist_le bell prepFirst_bell (by norm_num) le_rfl
    exists_rate_above_steane.2.le l ν hν
  rwa [bell.bornLaw_zero prepFirst_bell, bell_ideal,
    show Fintype.card bell.L = 5 from rfl, Nat.cast_ofNat] at h

end Tower

end PhaseTower
