/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Knill.Postselection
import FTQCLean.FT.Gadget.Hilbert.KnillCircuit

/-!
# Knill's `C4/C6` scheme: located Bell pairs, a Hilbert circuit and one post-selected level

`FTQCLean.FT.Knill.Postselection` proves that error-detecting teleportation (Knill's `C4/C6`
scheme, Gottesman's Section 16.1, titled only in the 2026 draft) reduces errors when it is used
with post-selection, in the Pauli-frame model, for any Bell-pair preparation whose faults are
bounded by its faulty locations (the hypothesis `hB`). This file

* **discharges `hB` for Knill's verified Bell pair** (`PauliFrame.verifiedBellPrep`): the
  two-level verification of Figure 13.2 and the transversal `CNOT` are located on concrete
  locations (`PauliFrame.TwoLevelLoc`, `PauliFrame.VerifiedBellLoc`), each comparison on one
  location per qubit for its transversal `CNOT` and one for its measurement, each encoder copy on
  the locations of the encoder; the faults of every branch are at most its faulty locations
  (`PauliFrame.twoLevelPrep_faults_le_card`, `PauliFrame.verifiedBellPrep_faults_le_card`),
  given the same property of the (non-fault-tolerant) encoders, which holds for the ideal
  encoder followed by an arbitrary Pauli error on each qubit
  (`PauliFrame.idealWithError_faults_le_card`);
* gives **the error-detecting teleportation through the verified Bell pair** as a post-selected
  factory with explicit location counts: `N = 4 (|L₁| + |L₂|) + 72` for `C4` with encoders on
  `L₁`, `L₂` (`PauliFrame.card_c4VerifiedLoc`), and `N = 104` for the ideal encoders
  (`PauliFrame.c4_verifiedIdeal_isFactory`), with accepted logical error at most
  `N.choose 2 * q ^ 2`; for the level-2 code `C4/C6`, `N.choose 4 * q ^ 4`
  (`PauliFrame.c4c6_verified_prob_logicalError_le`);
* proves **one level of the post-selected threshold** (`PauliFrame.c4_verified_threshold`,
  `PauliFrame.c4_verifiedIdeal_threshold`): below `p_th = 1 / N ^ 2` the teleportation is
  accepted with probability more than `1 / 2` and an accepted run carries a logical error with
  probability less than the physical rate `q`;
* **realizes error-detecting teleportation by a Hilbert-space circuit**
  (`PauliFrame.ECCircuit.edCircuit_realizesEC`): the Knill EC circuit of
  `FTQCLean.FT.Gadget.Hilbert.KnillCircuit` with the trivial decoder (the Bell record is applied as
  it is) realizes the frame gadget `PauliFrame.edTeleport` under arbitrary Pauli faults at its
  locations, and for `C4` with the ideal Bell-pair preparation unconditionally
  (`PauliFrame.ECCircuit.c4_edCircuit_realizesEC`).

## Not formalized

The recursive preparation of level-`l` Bell pairs by teleporting sub-blocks, the multi-level
post-selected threshold (a tower of post-selected levels), Bell-pair purification and the
numerical thresholds of Knill's paper. The Hilbert realization is the statement
`PauliFrame.RealizesEC` of the library (every Pauli branch of the circuit, for every measurement
record, acts on codewords as the output frame of some branch of the frame gadget with at most as
many faults); the acceptance test of the Hilbert circuit is not tied to the record of that branch
here.

Sources: E. Knill, *Quantum computing with realistically noisy devices*, Nature 434, 39 (2005),
arXiv:quant-ph/0410199 (pp. 5–7); D. Gottesman, *Surviving as a Quantum Computer in a Classical
World* (2026 draft), Section 16.1 (titled only), Section 12.4.1, Section 13.1.2 (Figure 13.2),
Section 14.1 (local stochastic noise, eq. (14.29)).
-/

open Finset

namespace PauliFrame

/-! ### Locating the verified Bell pair -/

section Located

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The faulty locations of a comparison: the transversal `CNOT` of each qubit touched by a gate
fault, and the measurement of each flipped qubit. -/
def CompareFaults.locSupp (ψ : CompareFaults ι) : Finset (ι ⊕ ι) :=
  (Symp.support ψ.ctrl ∪ Symp.support ψ.tgt).disjSum (univ.filter fun i => ψ.flip i ≠ 0)

/-- A comparison has exactly as many faults as faulty locations. -/
theorem CompareFaults.card_locSupp (ψ : CompareFaults ι) : #ψ.locSupp = ψ.count := by
  rw [CompareFaults.locSupp, card_disjSum]
  rfl

/-- **The locations of the two-level verification** (Figure 13.2) with the encoder locations
`LocE`: the `(t + 1)²` encoder copies, the `(t + 1) t` phase comparisons and the `t` bit-flip
comparisons, a comparison having one `CNOT` and one measurement location per qubit. -/
abbrev TwoLevelLoc (ι LocE : Type*) (t : ℕ) : Type _ :=
  (Σ _ : Fin (t + 1) × Fin (t + 1), LocE) ⊕ (Σ _ : Fin (t + 1) × Fin t, ι ⊕ ι) ⊕
    (Σ _ : Fin t, ι ⊕ ι)

variable {Φe LocE : Type*}

instance [DecidableEq LocE] (t : ℕ) : DecidableEq (TwoLevelLoc ι LocE t) :=
  inferInstanceAs (DecidableEq ((Σ _ : Fin (t + 1) × Fin (t + 1), LocE) ⊕
    (Σ _ : Fin (t + 1) × Fin t, ι ⊕ ι) ⊕ (Σ _ : Fin t, ι ⊕ ι)))

instance [Fintype LocE] (t : ℕ) : Fintype (TwoLevelLoc ι LocE t) :=
  inferInstanceAs (Fintype ((Σ _ : Fin (t + 1) × Fin (t + 1), LocE) ⊕
    (Σ _ : Fin (t + 1) × Fin t, ι ⊕ ι) ⊕ (Σ _ : Fin t, ι ⊕ ι)))

/-- The faulty locations of a branch of the two-level verification, given the faulty locations
`suppE` of the encoder branches. -/
def TwoLevelFaults.locSupp (suppE : Φe → Finset LocE) (t : ℕ) (φ : TwoLevelFaults ι Φe) :
    Finset (TwoLevelLoc ι LocE t) :=
  (univ.sigma fun gi : Fin (t + 1) × Fin (t + 1) => suppE (φ.enc gi.1 gi.2)).disjSum
    ((univ.sigma fun gi : Fin (t + 1) × Fin t => (φ.phase gi.1 gi.2).locSupp).disjSum
      (univ.sigma fun g : Fin t => (φ.bit g).locSupp))

/-- **The two-level verification has at most as many faults as faulty locations**, if its
encoder has. -/
theorem twoLevelPrep_faults_le_card {E : PrepGadget ι Φe} {suppE : Φe → Finset LocE}
    (hE : ∀ φ, E.faults φ ≤ #(suppE φ)) {A B : Submodule F2 (ι → F2)} {t : ℕ}
    (φ : {φ : TwoLevelFaults ι Φe // φ.Accepted E A B t}) :
    (twoLevelPrep E A B t).faults φ ≤ #(φ.val.locSupp suppE t) := by
  change ∑ g ∈ range (t + 1), φ.val.groupFaults E t g + ∑ g ∈ range t, (φ.val.bit g).count ≤ _
  rw [TwoLevelFaults.locSupp, card_disjSum, card_disjSum, card_sigma, card_sigma, card_sigma]
  simp only [CompareFaults.card_locSupp, TwoLevelFaults.groupFaults, Fintype.sum_prod_type,
    Finset.sum_range, sum_add_distrib, ← add_assoc]
  gcongr with g _ i _
  exact hE _

/-- The locations of Knill's verified Bell pair: the two verified preparations and the
transversal `CNOT` (one location per qubit). -/
abbrev VerifiedBellLoc (ι LocE₁ LocE₂ : Type*) (t : ℕ) : Type _ :=
  TwoLevelLoc ι LocE₁ t ⊕ TwoLevelLoc ι LocE₂ t ⊕ ι

variable {Φe₁ Φe₂ LocE₁ LocE₂ : Type*}

instance [DecidableEq LocE₁] [DecidableEq LocE₂] (t : ℕ) :
    DecidableEq (VerifiedBellLoc ι LocE₁ LocE₂ t) :=
  inferInstanceAs (DecidableEq (TwoLevelLoc ι LocE₁ t ⊕ TwoLevelLoc ι LocE₂ t ⊕ ι))

instance [Fintype LocE₁] [Fintype LocE₂] (t : ℕ) : Fintype (VerifiedBellLoc ι LocE₁ LocE₂ t) :=
  inferInstanceAs (Fintype (TwoLevelLoc ι LocE₁ t ⊕ TwoLevelLoc ι LocE₂ t ⊕ ι))

/-- The faulty locations of a branch of the verified Bell pair. -/
def verifiedBellSupp {P₁ : TwoLevelFaults ι Φe₁ → Prop} {P₂ : TwoLevelFaults ι Φe₂ → Prop}
    (suppE₁ : Φe₁ → Finset LocE₁) (suppE₂ : Φe₂ → Finset LocE₂) (t : ℕ)
    (φ : CSSBellFaults ι {φ // P₁ φ} {φ // P₂ φ}) : Finset (VerifiedBellLoc ι LocE₁ LocE₂ t) :=
  (φ.plus.val.locSupp suppE₁ t).disjSum ((φ.zero.val.locSupp suppE₂ t).disjSum
    (Symp.support φ.gate₁ ∪ Symp.support φ.gate₂))

/-- **The hypothesis `hB` for Knill's verified Bell pair**: every branch has at most as many
faults as faulty locations, if the encoders have. -/
theorem verifiedBellPrep_faults_le_card (C : CSSCode ι) {E₁ : PrepGadget ι Φe₁}
    {E₂ : PrepGadget ι Φe₂} {suppE₁ : Φe₁ → Finset LocE₁} {suppE₂ : Φe₂ → Finset LocE₂}
    (hE₁ : ∀ φ, E₁.faults φ ≤ #(suppE₁ φ)) (hE₂ : ∀ φ, E₂.faults φ ≤ #(suppE₂ φ)) (t : ℕ)
    (φ : CSSBellFaults ι {φ : TwoLevelFaults ι Φe₁ // φ.Accepted E₁ C.C_Z.dual C.C_Z t}
      {φ : TwoLevelFaults ι Φe₂ // φ.Accepted E₂ C.C_X C.C_X.dual t}) :
    (verifiedBellPrep C E₁ E₂ t).faults φ ≤ #(verifiedBellSupp suppE₁ suppE₂ t φ) := by
  change (twoLevelPrep E₁ C.C_Z.dual C.C_Z t).faults φ.plus +
    (twoLevelPrep E₂ C.C_X C.C_X.dual t).faults φ.zero + gateCount φ.gate₁ φ.gate₂ ≤ _
  rw [verifiedBellSupp, card_disjSum, card_disjSum, ← add_assoc]
  gcongr
  · exact twoLevelPrep_faults_le_card hE₁ φ.plus
  · exact twoLevelPrep_faults_le_card hE₂ φ.zero
  · exact le_rfl

omit [DecidableEq ι] in
/-- The ideal preparation followed by an arbitrary Pauli error, located on the qubits, has as
many faults as faulty locations. -/
theorem idealWithError_faults_le_card (φ : Symp ι F2) :
    (PrepGadget.idealWithError ι).faults φ ≤ #(Symp.support φ) :=
  le_rfl

omit [DecidableEq ι] in
theorem idealWithError_out_mem {T : Submodule F2 (Symp ι F2)} (φ : Symp ι F2)
    (h : (PrepGadget.idealWithError ι).faults φ = 0) :
    (PrepGadget.idealWithError ι).out φ ∈ T := by
  have : φ = 0 := Symp.weight_eq_zero.1 h
  change φ ∈ T
  rw [this]
  exact T.zero_mem

end Located

/-! ### One post-selected level -/

section Threshold

/-- **The one-level post-selected threshold arithmetic**: with `N ≥ 2` locations and
`0 < q < 1 / N ^ 2`, the rejection rate `N q` is below `1 / 2` and the conditional logical error
`N.choose 2 * q ^ 2 / (1 - N q)` is below `q`. -/
theorem choose_two_mul_sq_div_lt {N : ℕ} (hN : 2 ≤ N) {q : ℝ} (hq0 : 0 < q)
    (hq : q < 1 / (N : ℝ) ^ 2) :
    (N : ℝ) * q < 1 / 2 ∧ (N.choose 2 : ℝ) * q ^ 2 / (1 - N * q) < q := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hNq2 : (N : ℝ) ^ 2 * q < 1 := by
    rw [lt_div_iff₀ (by positivity)] at hq
    linarith
  have hNq : (N : ℝ) * q < 1 / 2 := by nlinarith
  refine ⟨hNq, ?_⟩
  have hch : (N.choose 2 : ℝ) ≤ (N : ℝ) ^ 2 / 2 := by
    have := Nat.choose_le_pow_div (α := ℝ) 2 N
    simpa using this
  rw [div_lt_iff₀ (by linarith)]
  calc (N.choose 2 : ℝ) * q ^ 2 ≤ (N : ℝ) ^ 2 / 2 * q ^ 2 := by gcongr
    _ = ((N : ℝ) ^ 2 * q) * q / 2 := by ring
    _ < 1 * q / 2 := by gcongr
    _ ≤ q * (1 - N * q) := by nlinarith

end Threshold

/-! ### Knill's `C4` with the verified Bell pair -/

section C4

variable {Φe₁ Φe₂ LocE₁ LocE₂ : Type*} [Fintype LocE₁] [DecidableEq LocE₁] [Fintype LocE₂]
  [DecidableEq LocE₂]

omit [DecidableEq LocE₁] [DecidableEq LocE₂] in
/-- The number of locations of the extended rectangle of error-detecting teleportation with
`C4` through the verified Bell pair (`t = 1`): `4` input locations, `12` Bell-measurement
locations, `4` correction locations, `2 × (4 |Lᵢ| + 24)` locations of the two verified
preparations and `4` of the transversal `CNOT`. -/
theorem card_c4VerifiedLoc :
    Fintype.card (EDLoc (Fin 4) (VerifiedBellLoc (Fin 4) LocE₁ LocE₂ 1)) =
      4 * (Fintype.card LocE₁ + Fintype.card LocE₂) + 72 := by
  simp only [EDLoc, VerifiedBellLoc, TwoLevelLoc, Fintype.card_sum, Fintype.card_sigma,
    Fintype.card_prod, Fintype.card_fin, sum_const, card_univ, smul_eq_mul]
  ring

/-- **Error-detecting teleportation with `C4` through Knill's verified Bell pair**, from
encoders whose faults are located on `LocE₁`, `LocE₂`: under local stochastic noise with rates at
most `q` on the `N` locations, the probability of an accepted logical error is at most
`N.choose 2 * q ^ 2`. No hypothesis on the Bell pair remains. -/
theorem c4_verified_prob_logicalError_le {E₁ : PrepGadget (Fin 4) Φe₁}
    {E₂ : PrepGadget (Fin 4) Φe₂} (hE₁ : ∀ φ, E₁.faults φ = 0 → E₁.out φ ∈ plusHat Code422.css)
    (hE₂ : ∀ φ, E₂.faults φ = 0 → E₂.out φ ∈ zeroHat Code422.css)
    {suppE₁ : Φe₁ → Finset LocE₁} {suppE₂ : Φe₂ → Finset LocE₂}
    (hL₁ : ∀ φ, E₁.faults φ ≤ #(suppE₁ φ)) (hL₂ : ∀ φ, E₂.faults φ ≤ #(suppE₂ φ))
    {l : Symp (Fin 4) F2} (hl : l ∈ Symp.dual Code422.code.hat)
    {w : Finset (EDLoc (Fin 4) (VerifiedBellLoc (Fin 4) LocE₁ LocE₂ 1)) → ℝ}
    {p : EDLoc (Fin 4) (VerifiedBellLoc (Fin 4) LocE₁ LocE₂ 1) → ℝ} {q : ℝ}
    (h : IsLocalStochastic w p) (hq : ∀ x, p x ≤ q)
    {real : Finset (EDLoc (Fin 4) (VerifiedBellLoc (Fin 4) LocE₁ LocE₂ 1)) →
      Symp (Fin 4) F2 × KnillECFaults Code422.code.hat _}
    (hreal : PostSelected.IsRealization (edSupp (verifiedBellSupp suppE₁ suppE₂ 1)) real)
    [DecidablePred (EDLogicalError Code422.code.hat (verifiedBellPrep Code422.css E₁ E₂ 1) l)] :
    ∑ Ψ with EDLogicalError Code422.code.hat (verifiedBellPrep Code422.css E₁ E₂ 1) l (real Ψ),
      w Ψ ≤ (4 * (Fintype.card LocE₁ + Fintype.card LocE₂) + 72).choose 2 * q ^ 2 := by
  rw [← card_c4VerifiedLoc]
  exact c4_prob_edTeleport_logicalError_le (c4_verifiedBellPrep_isBellBounded hE₁ hE₂)
    (verifiedBellPrep_faults_le_card Code422.css hL₁ hL₂ 1) hl h hq hreal

/-- **One level of Knill's post-selected scheme with `C4`, threshold form**: with encoders
located on `LocE₁`, `LocE₂` and `N = 4 (|L₁| + |L₂|) + 72` locations, below
`p_th = 1 / N ^ 2` the error-detecting teleportation through the verified Bell pair is a
post-selected factory accepting with probability more than `1 / 2` whose accepted runs carry a
logical error with probability less than the physical rate `q`. -/
theorem c4_verified_threshold {E₁ : PrepGadget (Fin 4) Φe₁}
    {E₂ : PrepGadget (Fin 4) Φe₂} (hE₁ : ∀ φ, E₁.faults φ = 0 → E₁.out φ ∈ plusHat Code422.css)
    (hE₂ : ∀ φ, E₂.faults φ = 0 → E₂.out φ ∈ zeroHat Code422.css)
    {suppE₁ : Φe₁ → Finset LocE₁} {suppE₂ : Φe₂ → Finset LocE₂}
    (hL₁ : ∀ φ, E₁.faults φ ≤ #(suppE₁ φ)) (hL₂ : ∀ φ, E₂.faults φ ≤ #(suppE₂ φ))
    {l : Symp (Fin 4) F2} (hl : l ∈ Symp.dual Code422.code.hat)
    {w : Finset (EDLoc (Fin 4) (VerifiedBellLoc (Fin 4) LocE₁ LocE₂ 1)) → ℝ}
    {p : EDLoc (Fin 4) (VerifiedBellLoc (Fin 4) LocE₁ LocE₂ 1) → ℝ} {q : ℝ}
    (h : IsLocalStochastic w p) (hq : ∀ x, p x ≤ q) (hq0 : 0 < q)
    (hqth : q < 1 / ((4 * (Fintype.card LocE₁ + Fintype.card LocE₂) + 72 : ℕ) : ℝ) ^ 2)
    {real : Finset (EDLoc (Fin 4) (VerifiedBellLoc (Fin 4) LocE₁ LocE₂ 1)) →
      Symp (Fin 4) F2 × KnillECFaults Code422.code.hat _}
    (hreal : PostSelected.IsRealization (edSupp (verifiedBellSupp suppE₁ suppE₂ 1)) real)
    [DecidablePred (EDRejected Code422.code.hat (verifiedBellPrep Code422.css E₁ E₂ 1) l)]
    [DecidablePred (EDCorrect Code422.code.hat (verifiedBellPrep Code422.css E₁ E₂ 1) l)] :
    ∃ a ε : ℝ, 1 / 2 < a ∧ ε < q ∧
      AncillaFactory.IsFactory (PostSelected.outcomeWeight w real
        (EDRejected Code422.code.hat (verifiedBellPrep Code422.css E₁ E₂ 1) l)
        (EDCorrect Code422.code.hat (verifiedBellPrep Code422.css E₁ E₂ 1) l)) a ε := by
  set N := 4 * (Fintype.card LocE₁ + Fintype.card LocE₂) + 72 with hN
  obtain ⟨hNq, hε⟩ := choose_two_mul_sq_div_lt (N := N) (by omega) hq0 hqth
  have hcard := card_c4VerifiedLoc (LocE₁ := LocE₁) (LocE₂ := LocE₂)
  have hF := c4_edTeleport_isFactory (c4_verifiedBellPrep_isBellBounded hE₁ hE₂)
    (verifiedBellPrep_faults_le_card Code422.css hL₁ hL₂ 1) hl h hq hq0.le hreal
    (by rw [hcard]; linarith)
  rw [hcard] at hF
  exact ⟨_, _, by linarith, hε, hF⟩

/-- The location count for the ideal encoders (`L₁ = L₂ = Fin 4`): `N = 104`. -/
theorem card_c4VerifiedIdealLoc :
    Fintype.card (EDLoc (Fin 4) (VerifiedBellLoc (Fin 4) (Fin 4) (Fin 4) 1)) = 104 := by
  rw [card_c4VerifiedLoc]
  rfl

/-- **Knill's `C4` teleportation through the verified Bell pair from ideal encoders with an
arbitrary Pauli error on each qubit**, fully concrete (`N = 104` locations): the accepted
logical error is at most `104.choose 2 * q ^ 2`, and below `p_th = 1 / 104 ^ 2` the scheme is a
post-selected factory with acceptance more than `1 / 2` and accepted logical error rate below
`q`. -/
theorem c4_verifiedIdeal_threshold {l : Symp (Fin 4) F2} (hl : l ∈ Symp.dual Code422.code.hat)
    {w : Finset (EDLoc (Fin 4) (VerifiedBellLoc (Fin 4) (Fin 4) (Fin 4) 1)) → ℝ}
    {p : EDLoc (Fin 4) (VerifiedBellLoc (Fin 4) (Fin 4) (Fin 4) 1) → ℝ} {q : ℝ}
    (h : IsLocalStochastic w p) (hq : ∀ x, p x ≤ q) (hq0 : 0 < q) (hqth : q < 1 / 104 ^ 2)
    {real : Finset (EDLoc (Fin 4) (VerifiedBellLoc (Fin 4) (Fin 4) (Fin 4) 1)) →
      Symp (Fin 4) F2 × KnillECFaults Code422.code.hat _}
    (hreal : PostSelected.IsRealization
      (edSupp (verifiedBellSupp (P₁ := fun φ => φ.Accepted (PrepGadget.idealWithError (Fin 4))
        Code422.css.C_Z.dual Code422.css.C_Z 1)
        (P₂ := fun φ => φ.Accepted (PrepGadget.idealWithError (Fin 4)) Code422.css.C_X
          Code422.css.C_X.dual 1) Symp.support Symp.support 1)) real)
    [DecidablePred (EDLogicalError Code422.code.hat (verifiedBellPrep Code422.css
      (PrepGadget.idealWithError (Fin 4)) (PrepGadget.idealWithError (Fin 4)) 1) l)]
    [DecidablePred (EDRejected Code422.code.hat (verifiedBellPrep Code422.css
      (PrepGadget.idealWithError (Fin 4)) (PrepGadget.idealWithError (Fin 4)) 1) l)]
    [DecidablePred (EDCorrect Code422.code.hat (verifiedBellPrep Code422.css
      (PrepGadget.idealWithError (Fin 4)) (PrepGadget.idealWithError (Fin 4)) 1) l)] :
    ∑ Ψ with EDLogicalError Code422.code.hat (verifiedBellPrep Code422.css
        (PrepGadget.idealWithError (Fin 4)) (PrepGadget.idealWithError (Fin 4)) 1) l (real Ψ),
      w Ψ ≤ (104 : ℕ).choose 2 * q ^ 2 ∧
    ∃ a ε : ℝ, 1 / 2 < a ∧ ε < q ∧
      AncillaFactory.IsFactory (PostSelected.outcomeWeight w real
        (EDRejected Code422.code.hat (verifiedBellPrep Code422.css
          (PrepGadget.idealWithError (Fin 4)) (PrepGadget.idealWithError (Fin 4)) 1) l)
        (EDCorrect Code422.code.hat (verifiedBellPrep Code422.css
          (PrepGadget.idealWithError (Fin 4)) (PrepGadget.idealWithError (Fin 4)) 1) l)) a ε := by
  have hE := fun φ => idealWithError_out_mem (ι := Fin 4) (T := plusHat Code422.css) φ
  have hE' := fun φ => idealWithError_out_mem (ι := Fin 4) (T := zeroHat Code422.css) φ
  have hL := fun φ => idealWithError_faults_le_card (ι := Fin 4) φ
  refine ⟨?_, c4_verified_threshold hE hE' hL hL hl h hq hq0 (by simpa using hqth) hreal⟩
  have := c4_verified_prob_logicalError_le hE hE' hL hL hl h hq hreal
  simpa using this

end C4

/-! ### The level-2 code `C4/C6` with the verified Bell pair -/

section C4C6

variable {Φe₁ Φe₂ LocE₁ LocE₂ : Type*} [Fintype LocE₁] [DecidableEq LocE₁] [Fintype LocE₂]
  [DecidableEq LocE₂]

set_option synthInstance.maxSize 512 in
/-- **Error-detecting teleportation with the level-2 code through the verified Bell pair**
(`t = 3`), from located encoders: the accepted logical error is at most `N.choose 4 * q ^ 4`,
with `N` the number of locations of the extended rectangle. No hypothesis on the Bell pair
remains. -/
theorem c4c6_verified_prob_logicalError_le {E₁ : PrepGadget (Fin 3 × Fin 4) Φe₁}
    {E₂ : PrepGadget (Fin 3 × Fin 4) Φe₂}
    (hE₁ : ∀ φ, E₁.faults φ = 0 → E₁.out φ ∈ plusHat KnillC4C6.css)
    (hE₂ : ∀ φ, E₂.faults φ = 0 → E₂.out φ ∈ zeroHat KnillC4C6.css)
    {suppE₁ : Φe₁ → Finset LocE₁} {suppE₂ : Φe₂ → Finset LocE₂}
    (hL₁ : ∀ φ, E₁.faults φ ≤ #(suppE₁ φ)) (hL₂ : ∀ φ, E₂.faults φ ≤ #(suppE₂ φ))
    {l : Symp (Fin 3 × Fin 4) F2} (hl : l ∈ Symp.dual KnillC4C6.code.hat)
    {w : Finset (EDLoc (Fin 3 × Fin 4) (VerifiedBellLoc (Fin 3 × Fin 4) LocE₁ LocE₂ 3)) → ℝ}
    {p : EDLoc (Fin 3 × Fin 4) (VerifiedBellLoc (Fin 3 × Fin 4) LocE₁ LocE₂ 3) → ℝ} {q : ℝ}
    (h : IsLocalStochastic w p) (hq : ∀ x, p x ≤ q)
    {real : Finset (EDLoc (Fin 3 × Fin 4) (VerifiedBellLoc (Fin 3 × Fin 4) LocE₁ LocE₂ 3)) →
      Symp (Fin 3 × Fin 4) F2 × KnillECFaults KnillC4C6.code.hat _}
    (hreal : PostSelected.IsRealization (edSupp (verifiedBellSupp suppE₁ suppE₂ 3)) real)
    [DecidablePred (EDLogicalError KnillC4C6.code.hat
      (verifiedBellPrep KnillC4C6.css E₁ E₂ 3) l)] :
    ∑ Ψ with EDLogicalError KnillC4C6.code.hat (verifiedBellPrep KnillC4C6.css E₁ E₂ 3) l
      (real Ψ), w Ψ ≤
      (Fintype.card (EDLoc (Fin 3 × Fin 4) (VerifiedBellLoc (Fin 3 × Fin 4) LocE₁ LocE₂ 3))).choose
        4 * q ^ 4 :=
  c4c6_prob_edTeleport_logicalError_le (c4c6_verifiedBellPrep_isBellBounded hE₁ hE₂)
    (verifiedBellPrep_faults_le_card KnillC4C6.css hL₁ hL₂ 3) hl h hq hreal

end C4C6

/-! ### Error-detecting teleportation as a Hilbert-space circuit -/

namespace ECCircuit

section Hilbert

variable {ι Lb κ' : Type*} [Fintype ι] [DecidableEq ι]

/-- **Error-detecting teleportation in Hilbert space.** The Knill EC circuit with the trivial
decoder (the Bell record is applied to the output block as it is) realizes the frame gadget
`PauliFrame.edTeleport` of error-detecting teleportation: for every measurement record and every
Pauli fault at the locations of a fault path, the branch acts on codewords as the output frame of
a branch of `edTeleport` with at most as many faults as faulty locations. -/
theorem edCircuit_realizesEC (S : StabCode ι) (M : κ' → Symp ι F2) {Φb : Type*}
    {Gb : TwoPrepGadget ι Φb} {Pb : LocGadget (Fin 2 × ι) Lb ((Fin 2 × ι → F2) → ℂ)}
    (hM : ∀ j, M j ∈ S.hat)
    (hPb : ∀ (Ψ : Finset Lb) (Pf : Lb → Pauli (Fin 2 × ι)), Pb.IsPauliFault Ψ Pf →
      RealizesTwoPrep Gb Ψ.card (bellState S) (Pb.pauliBranch Pf))
    (mx mz : ι → F2) {Φ : Finset (KnillLoc ι Lb)} {Pf : KnillLoc ι Lb → Pauli (Fin 3 × ι)}
    (hPf : (knillCircuit M (fun _ => 0) Pb mx mz).IsPauliFault Φ Pf) :
    RealizesEC S (edTeleport S.hat Gb) Φ.card
      ((knillCircuit M (fun _ => 0) Pb mx mz).pauliBranch Pf) := by
  rw [edTeleport_eq_knillEC M]
  exact knillCircuit_realizesEC S M _ hM S.hat.zero_mem hPb mx mz hPf

/-- **Knill's `C4` error-detecting teleportation as a Hilbert-space circuit, unconditionally**:
with the ideal preparation of the encoded `C4` Bell pair (a fault location on each of its eight
qubits), the circuit realizes `PauliFrame.edTeleport` for the ideal Bell pair with arbitrary
errors, so that the frame theorems (`PauliFrame.c4_edTeleport_decodes`,
`PauliFrame.c4_edTeleport_rejects`) describe its Pauli branches. -/
theorem c4_edCircuit_realizesEC (mx mz : Fin 4 → F2)
    {Φ : Finset (KnillLoc (Fin 4) (Fin 2 × Fin 4))}
    {Pf : KnillLoc (Fin 4) (Fin 2 × Fin 4) → Pauli (Fin 3 × Fin 4)}
    (hPf : (knillCircuit (Subtype.val : Code422.code.hat → Symp (Fin 4) F2) (fun _ => 0)
      (idealPrep (bellState Code422.code)) mx mz).IsPauliFault Φ Pf) :
    RealizesEC Code422.code (edTeleport Code422.code.hat (TwoPrepGadget.idealWithError (Fin 4)))
      Φ.card ((knillCircuit (Subtype.val : Code422.code.hat → Symp (Fin 4) F2) (fun _ => 0)
        (idealPrep (bellState Code422.code)) mx mz).pauliBranch Pf) :=
  edCircuit_realizesEC Code422.code _ (fun j => j.property)
    (fun _ _ hPf' => idealPrep_realizesTwoPrep _ hPf') mx mz hPf

end Hilbert

end ECCircuit

end PauliFrame
