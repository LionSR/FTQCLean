/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.InputSteane

/-!
# The threshold theorem for Clifford + `T` circuits with encoded magic states

A universal circuit over Clifford + `T` is a Clifford circuit with classical feed-forward that
consumes magic states: the `T` gate on a qubit `q` is the injection of Gottesman's Section 13.2 —
a `CNOT` from `q` to a qubit in the magic state `|A⟩ = T |+⟩`, a `Z` measurement of that qubit,
and the phase gate `S` on `q` when the outcome is `1` (`T† = S† T`, so `S T† = T`). This file
proves the threshold theorem for this class: the concatenated Steane tower of a Clifford circuit
with causal feed-forward (`ATower`), run on its magic states encoded `l` times, reproduces the
outcome distribution of the ideal circuit within `|L| p_th (p / p_th) ^ (2 ^ l)`, for
`p ≤ p_th = 1 / 327645`, with no hypothesis on the levels.

## The model

* `MTower.FCircuit`: a Clifford circuit `C` (`STower.Circuit`) with Hadamard and phase flags
  `had ρ`, `ph ρ` causal for a rank `rk` (`ATower.Causal`), on an input density matrix `ρ` on all
  of its qubits (magic states on the magic qubits). Unlike `ATower.ACircuit` no location needs to
  act on prepared qubits: the magic qubits are never prepared. Its ideal outcome distribution is
  `MTower.FCircuit.adaptLaw`: the record `r` has the Born probability of `r` on `ρ` with the gates
  chosen on `r`.
* `MTower.ILevel`, `MTower.ilevel`: the levels `B_{k+1} = FT(B_k)` with the transversal gates
  chosen on the decoded logical record (as `ATower.Level`, without turning waits into
  preparations), and the input encoded once more at each level (`MTower.encIn`).
* `MTower.ILevel.physLaw`: the physical outcome distribution of a level under Pauli faults: the
  physical record `ρ` has the Born probability of `ρ` on the encoded input with the gates chosen on
  the logical record decoded from `ρ` in time order.

## Main statements

* `MTower.ilevelReduction` (**level reduction with feed-forward on encoded inputs**).
* `MTower.magic_statDist_le` (**Theorem 14.7 for Clifford + `T` circuits with encoded magic
  states**) and `MTower.magic_statDist_le_of_advNoise`, `MTower.magic_toleratesRate`
  (Theorem 10.4).
* `MTower.tInj`: a concrete `T` gate by injection — prepare `|+⟩`, inject `T` from a magic
  qubit (outcome-controlled `S`), apply `S†`, measure in the `X` basis. Its ideal outcome is `0`
  with probability `(2 + √2) / 4` (`MTower.tInj_adaptLaw`), which no Clifford circuit on stabilizer
  inputs can produce, and `1 / 2` without the feed-forward (`MTower.tInj_noFF`).
  `MTower.tInj_statDist_le`: the tower reproduces it.

## What remains for an unconditional universal tower

The magic states enter as a noiseless input, encoded `l` times; they are not prepared by the
circuit. Removing this needs a fault-tolerant preparation gadget `FT(|A⟩)` built from the
locations of the class, with its own level reduction. Every such gadget needs a non-Clifford
operation (a Clifford circuit with Pauli measurements and Pauli feed-forward maps stabilizer
inputs to stabilizer outputs, and turns `|A⟩` inputs into outputs whose logical part, given the
records, is a Clifford image of `|A⟩` up to a Pauli; the measurement of the Clifford operator
`T X T†` of Lemma 13.5 needs controlled-`(T X T†)`, that is `T` gates on the data). Inside the
gadget the `T` gates are injections with feed-forward on *physical* records, and one fault
flipping such a record applies `S` instead of the identity: a non-Pauli error. The frame
semantics of this file (Pauli faults, frame records shifted, `MTower.recDistI_shift`) does not
represent that error; the Hilbert-space analysis of Lemma 13.5
(`FTQCLean.FT.HilbertCliffordMeasurement`) does, but it is not composed with this tower. The
noise model is Pauli faults fixed in advance or depending on the logical record; CP faults are
not covered.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Sections 13.2 (magic states, `T` by injection), 14.2 (Lemma 14.5), 14.4
(Theorem 14.6), 14.7 (Definition 14.9, Theorem 14.7) and Theorem 10.4.
-/

open Matrix Finset

open scoped ComplexOrder

namespace MTower

open CSSTower HTower STower ATower

/-! ### Circuits with feed-forward on an input -/

/-- **A Clifford circuit with causal classical feed-forward**, run on an input density matrix:
the location `l` is a Hadamard (phase) gate on the record `ρ` if `had ρ l` (`ph ρ l`), the flags
depending only on the outcomes of the locations of smaller rank. -/
structure FCircuit (Out : Type) where
  /-- The underlying circuit. -/
  C : STower.Circuit Out
  /-- The Hadamard flags on a record. -/
  had : (C.L → Bool) → C.L → Bool
  /-- The phase flags on a record. -/
  ph : (C.L → Bool) → C.L → Bool
  /-- The time order of the decisions. -/
  rk : C.L → ℕ
  /-- The flags are causal. -/
  causal : Causal C had ph rk

namespace FCircuit

variable {Out : Type} [DecidableEq Out] (A : FCircuit Out)

/-- **The ideal outcome distribution of a circuit with feed-forward on the input `ρ`**: the
record `r` has the Born probability of `r` on `ρ` in the circuit with the flags `had r`, `ph r`. -/
noncomputable def adaptLaw (ρ : Matrix (A.C.Q → F2) (A.C.Q → F2) ℂ) (x : Out) : ℝ :=
  ∑ r, if A.C.readout r = x then recDistI (reflag A.C (A.had r) (A.ph r) A.C.readout) ρ 0 r
    else 0

end FCircuit

/-! ### The levels of the tower -/

variable {Out : Type} {A : FCircuit Out}

variable (A) in
/-- **A level of the tower on an encoded input**: a circuit `B`, its flags on a logical record,
the decoder of the logical record, the owners of the locations, and the input. -/
structure ILevel where
  /-- The circuit of the level. -/
  B : STower.Circuit (A.C.L → Bool)
  /-- The Hadamard flags on a logical record. -/
  hadK : (A.C.L → Bool) → B.L → Bool
  /-- The phase flags on a logical record. -/
  phK : (A.C.L → Bool) → B.L → Bool
  /-- The decoder of the logical record. -/
  roK : (A.C.L → Bool) → (B.L → Bool) → A.C.L → Bool
  /-- The logical location owning a location. -/
  own : B.L → A.C.L
  /-- The input of the level. -/
  inp : Matrix (B.Q → F2) (B.Q → F2) ℂ

namespace ILevel

/-- **The slice of a level on the logical record `κ`**: the circuit with the flags chosen on `κ`
and the decoder of the logical record as readout. -/
abbrev slice (lv : ILevel A) (κ : A.C.L → Bool) : STower.Circuit (A.C.L → Bool) :=
  reflag lv.B (lv.hadK κ) (lv.phK κ) (lv.roK κ)

/-- **The next level**: `FT` of the level, the gates of the level as transversal gates, the
decoder of `FT` composed with that of the level, the input encoded. -/
noncomputable def next (lv : ILevel A) : ILevel A where
  B := sft lv.B
  hadK κ := ftHad lv.B.prog (lv.hadK κ)
  phK κ := ftHad lv.B.prog (lv.phK κ)
  roK κ ρ := lv.roK κ (decRecS lv.B.prog (lv.hadK κ) (lv.phK κ) lv.B.basis false ρ)
  own s := lv.own (owner lv.B.prog s)
  inp := encIn lv.B lv.inp

/-- **The slices of the next level are the Steane simulations of the slices.** -/
theorem slice_next (lv : ILevel A) (κ : A.C.L → Bool) : (next lv).slice κ = sft (lv.slice κ) :=
  rfl

end ILevel

variable (A) in
/-- The level `0`: the circuit on its input; its logical record is its record. -/
def ilevel0 (ρ : Matrix (A.C.Q → F2) (A.C.Q → F2) ℂ) : ILevel A where
  B := reflag A.C A.C.had A.C.ph id
  hadK := A.had
  phK := A.ph
  roK _ r := r
  own l := l
  inp := ρ

variable (A) in
/-- **The tower of a circuit with feed-forward on an encoded input.** -/
noncomputable def ilevel (ρ : Matrix (A.C.Q → F2) (A.C.Q → F2) ℂ) : ℕ → ILevel A
  | 0 => ilevel0 A ρ
  | k + 1 => (ilevel ρ k).next

/-! ### The invariants of the levels -/

variable (A) in
/-- The invariants of a level: the flags are causal, the program is sorted by the owners, the
decoder is causal, and the input is a density matrix. -/
structure IGood (lv : ILevel A) : Prop where
  flags : ∀ κ κ' s, (∀ i, A.rk i < A.rk (lv.own s) → κ i = κ' i) →
    lv.hadK κ s = lv.hadK κ' s ∧ lv.phK κ s = lv.phK κ' s
  sorted : lv.B.prog.Pairwise fun x y => A.rk (lv.own x.1) ≤ A.rk (lv.own y.1)
  ro : ∀ κ κ' ρ ρ' i, (∀ j, A.rk j < A.rk i → κ j = κ' j) →
    (∀ t, A.rk (lv.own t) ≤ A.rk i → ρ t = ρ' t) → lv.roK κ ρ i = lv.roK κ' ρ' i
  inp : IsDensity lv.inp

theorem igood_level0 {ρ : Matrix (A.C.Q → F2) (A.C.Q → F2) ℂ} (hρ : IsDensity ρ) :
    IGood A (ilevel0 A ρ) where
  flags κ κ' s h := A.causal.flags κ κ' s h
  sorted := A.causal.sorted
  ro _ _ _ _ i _ h := h i le_rfl
  inp := hρ

theorem IGood.next {lv : ILevel A} (hg : IGood A lv) : IGood A lv.next where
  flags κ κ' s h := by
    have h' := hg.flags κ κ' (owner lv.B.prog s) h
    exact ⟨ftHad_congr _ _ s h'.1, ftHad_congr _ _ s h'.2⟩
  sorted := pairwise_ftProg (fun l => A.rk (lv.own l)) hg.sorted
  ro κ κ' ρ ρ' i hκ hρ := by
    refine hg.ro _ _ _ _ i hκ fun t ht => ?_
    refine decRecS_causal lv.B.nodup (fun l => A.rk (lv.own l))
      hg.sorted _ _ t (fun l hl => hg.flags κ κ' l fun j hj => hκ j ?_)
      fun s hs => hρ s (le_trans hs ht)
    exact lt_of_lt_of_le hj (le_trans hl ht)
  inp := isDensity_encIn lv.B hg.inp

theorem igood_level {ρ : Matrix (A.C.Q → F2) (A.C.Q → F2) ℂ} (hρ : IsDensity ρ) :
    ∀ k, IGood A (ilevel A ρ k)
  | 0 => igood_level0 hρ
  | k + 1 => (igood_level hρ k).next

/-! ### Decoding in time order -/

namespace ILevel

variable (lv : ILevel A)

/-- **The logical record decoded from the physical record `ρ`**: the fixed point of the
decoder. -/
noncomputable def dec (ρ : lv.B.L → Bool) : A.C.L → Bool :=
  if h : ∃ κ, lv.roK κ ρ = κ then h.choose else 0

variable {lv}

theorem existsUnique_roK (hg : IGood A lv) (ρ : lv.B.L → Bool) : ∃! κ, lv.roK κ ρ = κ :=
  existsUnique_fix A.rk (fun κ => lv.roK κ ρ) fun κ κ' j h => hg.ro κ κ' ρ ρ j h fun _ _ => rfl

theorem roK_dec (hg : IGood A lv) (ρ : lv.B.L → Bool) : lv.roK (lv.dec ρ) ρ = lv.dec ρ := by
  have h : ∃ κ, lv.roK κ ρ = κ := (existsUnique_roK hg ρ).exists
  rw [dec, dite_eq_left h]
  exact h.choose_spec

theorem roK_eq_iff (hg : IGood A lv) (ρ : lv.B.L → Bool) (κ : A.C.L → Bool) :
    lv.roK κ ρ = κ ↔ κ = lv.dec ρ :=
  ⟨fun h => (existsUnique_roK hg ρ).unique h (roK_dec hg ρ), fun h => h ▸ roK_dec hg ρ⟩

/-- The decoded logical outcome of `j` depends only on the physical outcomes up to the block
of `j`. -/
theorem dec_congr (hg : IGood A lv) {ρ ρ' : lv.B.L → Bool} (j : A.C.L)
    (h : ∀ t, A.rk (lv.own t) ≤ A.rk j → ρ t = ρ' t) : lv.dec ρ j = lv.dec ρ' j := by
  have key : ∀ n, ∀ i, A.rk i = n → A.rk i ≤ A.rk j → lv.dec ρ i = lv.dec ρ' i := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro i hi hij
      rw [← roK_dec hg ρ, ← roK_dec hg ρ']
      exact hg.ro _ _ _ _ i (fun i' hi' => ih _ (hi ▸ hi') i' rfl (by omega))
        fun t ht => h t (le_trans ht hij)
  exact key _ j rfl le_rfl

/-- **The flags applied by the controller are causal.** -/
theorem causal_dec (hg : IGood A lv) :
    Causal lv.B (fun ρ => lv.hadK (lv.dec ρ)) (fun ρ => lv.phK (lv.dec ρ))
      fun s => A.rk (lv.own s) where
  sorted := hg.sorted
  flags _ _ s h := hg.flags _ _ s fun i hi =>
    dec_congr hg i fun t ht => h t (lt_of_le_of_lt ht hi)

theorem sum_recDistI_dec (hg : IGood A lv) (F : lv.B.L → Fault) :
    ∑ ρ, recDistI (lv.slice (lv.dec ρ)) lv.inp F ρ = 1 := by
  have h := sum_adaptive_recDistI lv.B _ _ lv.inp F _ (causal_dec hg) id
  rw [hg.inp.trace_eq, Complex.one_re] at h
  exact h

variable [DecidableEq Out]

variable (lv) in
/-- **The physical outcome distribution of a level** under the Pauli faults `F`: the record `ρ`
has the Born probability of `ρ` on the input of the level, with the gates chosen on the logical
record `dec ρ`; the outcome is the readout of `dec ρ`. -/
noncomputable def physLaw (F : lv.B.L → Fault) (x : Out) : ℝ :=
  ∑ ρ, if A.C.readout (lv.dec ρ) = x then recDistI (lv.slice (lv.dec ρ)) lv.inp F ρ else 0

/-- **The physical outcome distribution of a level is a probability distribution.** -/
theorem isProbDist_physLaw [Fintype Out] (hg : IGood A lv) (F : lv.B.L → Fault) :
    IsProbDist (lv.physLaw F) where
  nonneg x := Finset.sum_nonneg fun ρ _ => by
    split_ifs
    · exact recDistI_nonneg (lv.slice (lv.dec ρ)) (ρ := lv.inp) hg.inp.psd F ρ
    · exact le_rfl
  sum_eq_one := by
    unfold physLaw
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    exact sum_recDistI_dec hg F

variable (lv) in
/-- The outcome distribution of a level with faults `G κ` depending on the logical record. -/
noncomputable def lawG (G : (A.C.L → Bool) → lv.B.L → Fault) (x : Out) : ℝ :=
  ∑ κ, if A.C.readout κ = x then bornLawI (lv.slice κ) lv.inp (G κ) κ else 0

/-- **With faults not depending on the logical record, `lawG` is the physical outcome
distribution.** -/
theorem lawG_const (hg : IGood A lv) (F : lv.B.L → Fault) :
    lv.lawG (fun _ => F) = lv.physLaw F := by
  funext x
  unfold lawG physLaw
  have e : ∀ κ, (if A.C.readout κ = x then bornLawI (lv.slice κ) lv.inp F κ else 0) =
      ∑ ρ, if κ = lv.dec ρ then (if A.C.readout κ = x then
        recDistI (lv.slice κ) lv.inp F ρ else 0) else 0 := by
    intro κ
    rw [bornLawI_eq]
    split_ifs with hx
    · refine Finset.sum_congr rfl fun ρ _ => ?_
      by_cases hk : κ = lv.dec ρ
      · have h1 : lv.roK κ ρ = κ := (roK_eq_iff hg ρ κ).mpr hk
        rw [ite_eq_left_iff.mpr fun h => absurd h1 h, ite_eq_left_iff.mpr fun h => absurd hk h]
      · have h1 : ¬ lv.roK κ ρ = κ := fun h => hk ((roK_eq_iff hg ρ κ).mp h)
        rw [ite_eq_right_iff.mpr fun h => absurd h h1, ite_eq_right_iff.mpr fun h => absurd h hk]
    · simp
  simp only [e]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [Finset.sum_ite_eq' Finset.univ (lv.dec ρ), ite_eq_left_iff.mpr fun h =>
    absurd (Finset.mem_univ _) h]

end ILevel

/-- **The overhead of the tower**: at most `450 ^ l` times the locations of the circuit. -/
theorem card_ilevel_le (ρ : Matrix (A.C.Q → F2) (A.C.Q → F2) ℂ) (l : ℕ) :
    Fintype.card (ilevel A ρ l).B.L ≤ 450 ^ l * Fintype.card A.C.L :=
  card_loc_le_pow_mul (Loc := fun k => (ilevel A ρ k).B.L)
    (fun k => card_sft_le (ilevel A ρ k).B) l

/-! ### The noisy levels and level reduction -/

variable [Fintype Out] [DecidableEq Out]

/-- **The noisy circuit of a level**: realizations confined to `Φ` are fault patterns confined
to `Φ` that may depend on the logical record, with a normalized outcome distribution. -/
noncomputable def anoisyI (lv : ILevel A) (hg : IGood A lv) : NoisyCircuit lv.B.L Out where
  Real Φ := {G : (A.C.L → Bool) → lv.B.L → Fault //
    (∀ κ l, l ∉ Φ → G κ l = 0) ∧ IsProbDist (lv.lawG G)}
  out G := lv.lawG G.val
  ideal := lv.lawG fun _ => 0
  isProbDist_out G := G.property.2
  isProbDist_ideal := by
    rw [ILevel.lawG_const hg]
    exact ILevel.isProbDist_physLaw hg 0
  out_empty G := by
    have : G.val = fun _ => 0 :=
      funext fun κ => funext fun l => G.property.1 κ l (Finset.notMem_empty l)
    change lv.lawG G.val = _
    rw [this]

theorem anoisyI_out_const (lv : ILevel A) (hg : IGood A lv) {Φ : Finset lv.B.L}
    (G : (anoisyI lv hg).Real Φ) (F : lv.B.L → Fault) (hG : G.val = fun _ => F) :
    (anoisyI lv hg).out G = lv.physLaw F := by
  change lv.lawG G.val = _
  rw [hG, ILevel.lawG_const hg]

/-- **Level reduction with feed-forward on encoded inputs** (Lemma 14.5 and Theorem 14.6): the
next level and a level form a `LevelReduction`, with the bad locations and the malignant sets of
the Steane tower. On every logical record the simulation theorem on encoded inputs
(`MTower.bornLawI_sft`) applies to the slice on that record. -/
noncomputable def ilevelReduction (lv : ILevel A) (hg : IGood A lv) :
    LevelReduction (anoisyI lv.next hg.next) (anoisyI lv hg) where
  bad Φ := badX lv.B.nodup Φ
  malignant := (CSSTower.levelReduction false lv.B.toHCircuit.toCircuit).malignant
  sim {Φ} G := by
    have hS : ∀ κ, ∃ G' : lv.B.L → Fault, (∀ l, l ∉ badX lv.B.nodup Φ → G' l = 0) ∧
        bornLawI (lv.slice κ) lv.inp G' = bornLawI (lv.next.slice κ) lv.next.inp (G.val κ) :=
      fun κ => bornLawI_sft (lv.slice κ) hg.inp (Φ := Φ) (G.property.1 κ)
    choose G' hG' hlaw using hS
    have he : lv.lawG G' = lv.next.lawG G.val := by
      funext x
      simp only [ILevel.lawG, hlaw]
    exact ⟨⟨G', fun κ => hG' κ, he ▸ G.property.2⟩, he⟩
  exists_disjoint_witness :=
    (CSSTower.levelReduction false lv.B.toHCircuit.toCircuit).exists_disjoint_witness

/-- **The ideal outcome distribution of the tower is the adaptive Born law of the circuit on its
input.** -/
theorem anoisyI_level_zero_ideal {ρ : Matrix (A.C.Q → F2) (A.C.Q → F2) ℂ} (hρ : IsDensity ρ) :
    (anoisyI (ilevel A ρ 0) (igood_level hρ 0)).ideal = A.adaptLaw ρ := by
  change (ilevel0 A ρ).lawG (fun _ => 0) = _
  rw [ILevel.lawG_const (igood_level0 hρ)]
  have hd : ∀ r, (ilevel0 A ρ).dec r = r := fun r =>
    ((ILevel.roK_eq_iff (igood_level0 hρ) r r).mp rfl).symm
  funext x
  unfold ILevel.physLaw FCircuit.adaptLaw
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [hd]
  rfl

/-- The adaptive Born law of a circuit with feed-forward is a probability distribution. -/
theorem isProbDist_adaptLaw (A : FCircuit Out) {ρ : Matrix (A.C.Q → F2) (A.C.Q → F2) ℂ}
    (hρ : IsDensity ρ) : IsProbDist (A.adaptLaw ρ) := by
  rw [← anoisyI_level_zero_ideal hρ]
  exact (anoisyI _ _).isProbDist_ideal

/-! ### The threshold theorem -/

variable {I : Type} [Fintype I]

/-- **Theorem 14.7 for Clifford + `T` circuits with encoded magic states, adversarial form**: for
`0 ≤ p ≤ p_th = 1 / 327645` and every adversarial local stochastic noise of rate at most `p` on
the level `l` (Pauli fault patterns that may depend on the logical record), the outcome
distribution is within `|L| p_th (p / p_th) ^ (2 ^ l)` of the adaptive Born law of the circuit on
its input. -/
theorem magic_statDist_le_of_advNoise {ρ : Matrix (A.C.Q → F2) (A.C.Q → F2) ℂ}
    (hρ : IsDensity ρ) {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ towerThreshold) (l : ℕ)
    (ν : AdvNoise (anoisyI (ilevel A ρ l) (igood_level hρ l)) I) (hν : ∀ L, ν.rate L ≤ p) :
    statDist ν.out (A.adaptLaw ρ) ≤
      Fintype.card A.C.L * (towerThreshold * (p / towerThreshold) ^ (2 ^ l)) := by
  rw [← anoisyI_level_zero_ideal hρ]
  exact statDist_le_thresholdRate_pow_of_exRecs (Loc := fun k => (ilevel A ρ k).B.L) (A := 810)
    (fun k => anoisyI (ilevel A ρ k) (igood_level hρ k))
    (fun k => ilevelReduction (ilevel A ρ k) (igood_level hρ k)) one_ne_zero (by norm_num)
    (fun k j => (wir (ilevel A ρ k).B.nodup).exRec (Le := Bool × HLoc) (Lg := fun _ => HLoc) j
      fun _ => false)
    (fun _ _ => subset_rfl)
    (fun k j => card_exRec_le (ilevel A ρ k).B.toHCircuit.toCircuit j _) hp0 hp l ν hν

/-- **Theorem 14.7 for Clifford + `T` circuits with encoded magic states.** Let `A` be a Clifford
circuit with causal feed-forward (the `T` gates being injections of magic states, with
classically controlled `S` corrections) and `ρ` its input (magic states on the magic qubits).
Let the Pauli faults on the level `l` of the tower be local stochastic of rate at most
`p ≤ p_th = 1 / 327645`: the fault pattern `F i` confined to `path i` with probability `w i`
(`ν`). Then the physical outcome distribution of the level `l`, run on the input encoded `l`
times, its controller decoding in time order and applying the gates chosen on the decoded
record, is within `|L| p_th (p / p_th) ^ (2 ^ l)` of the adaptive Born law of `A` on `ρ`. No
hypothesis on the levels. -/
theorem magic_statDist_le {ρ : Matrix (A.C.Q → F2) (A.C.Q → F2) ℂ} (hρ : IsDensity ρ) {p : ℝ}
    (hp0 : 0 ≤ p) (hp : p ≤ towerThreshold) (l : ℕ)
    (ν : AdvNoise (snoisy (ilevel A ρ l).B) I) (hν : ∀ L, ν.rate L ≤ p) :
    statDist (fun x => ∑ i, ν.w i * (ilevel A ρ l).physLaw (ν.real i).val x) (A.adaptLaw ρ) ≤
      Fintype.card A.C.L * (towerThreshold * (p / towerThreshold) ^ (2 ^ l)) := by
  have hg := igood_level hρ l
  let ν' : AdvNoise (anoisyI (ilevel A ρ l) hg) I :=
    { w := ν.w
      w_nonneg := ν.w_nonneg
      w_sum := ν.w_sum
      path := ν.path
      real := fun i => ⟨fun _ => (ν.real i).val, fun _ => (ν.real i).property, by
        rw [ILevel.lawG_const hg]; exact ILevel.isProbDist_physLaw hg _⟩
      rate := ν.rate
      sum_superset_le := ν.sum_superset_le }
  have h := magic_statDist_le_of_advNoise hρ hp0 hp l ν' hν
  convert h using 2
  funext x
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [anoisyI_out_const (ilevel A ρ l) hg (ν'.real i) (ν.real i).val rfl]

/-- **Theorem 10.4 for Clifford + `T` circuits with encoded magic states**: every rate below
`p_th = 1 / 327645` is tolerated by the tower. -/
theorem magic_toleratesRate {ρ : Matrix (A.C.Q → F2) (A.C.Q → F2) ℂ} (hρ : IsDensity ρ) {p : ℝ}
    (hp0 : 0 ≤ p) (hp : p < towerThreshold) :
    ToleratesRate (Loc := fun k => (ilevel A ρ k).B.L) I
      (fun k => anoisyI (ilevel A ρ k) (igood_level hρ k)) p :=
  toleratesRate_of_lt_thresholdRate (Loc := fun k => (ilevel A ρ k).B.L) (A := 810) (I := I)
    (fun k => anoisyI (ilevel A ρ k) (igood_level hρ k))
    (fun k => ilevelReduction (ilevel A ρ k) (igood_level hρ k)) one_ne_zero (by norm_num)
    (fun k j => (wir (ilevel A ρ k).B.nodup).exRec (Le := Bool × HLoc) (Lg := fun _ => HLoc) j
      fun _ => false)
    (fun _ _ => subset_rfl)
    (fun k j => card_exRec_le (ilevel A ρ k).B.toHCircuit.toCircuit j _) hp0 hp

/-! ### The `T` gate by injection -/

section Example

/-- The circuit of the `T` injection with the correction `S` applied when `b`: prepare `|+⟩` on
the qubit `0` (location `0`), `CNOT` from `0` to the magic qubit `1` (location `1`), measure `1`
in the `Z` basis (location `2`), apply `S` to `0` if `b` (location `3`), apply `S†` to `0`
(location `4`) and measure `0` in the `X` basis (location `5`). -/
abbrev tC (b : Bool) : STower.Circuit Bool where
  Q := Fin 2
  L := Fin 6
  prog := [(0, .prep 0), (1, .cnot 0 1 (by decide)), (2, .meas 1), (3, .wait 0), (4, .wait 0),
    (5, .meas 0)]
  nodup := by decide
  complete := by decide
  basis l := l == 0 || l == 5
  readout r := r 5
  had _ := false
  ph l := (l == 3 && b) || l == 4
  dg l := l == 4

/-- **The `T` gate by injection** with its feed-forward: the correction `S` is applied when the
outcome of the measurement of the magic qubit is `1`. On the magic state `|A⟩ = T |+⟩` of the
qubit `1` the circuit applies `S† T` to `|+⟩` and measures in the `X` basis. -/
abbrev tInj : FCircuit Bool where
  C := tC false
  had _ _ := false
  ph ρ l := (l == 3 && ρ 2) || l == 4
  rk l := l.val
  causal :=
    { sorted := by decide
      flags := fun ρ ρ' s h => by
        refine ⟨rfl, ?_⟩
        by_cases hs : 2 < s.val
        · simp only [h 2 hs]
        · have key : ∀ s : Fin 6, ¬ 2 < s.val → (s == 3) = false := by decide
          simp only [key s hs, Bool.false_and, Bool.false_or] }

/-- The single-qubit operator on the magic qubit. -/
def e1 : Fin 2 → Bool := fun q => q == 1

/-- The Heisenberg evolution of the identity through `tC b`. -/
def tHeis (b a2 a5 : Bool) : PW (Fin 2) :=
  if b then (if a2 then none else if a5 then some (0, e1, 0) else some (0, 0, 0))
  else if a2 = a5 then (if a5 then some (1, e1, e1) else some (0, 0, 0)) else none

theorem tC_heis (b : Bool) (a : Fin 6 → Bool) : (tC b).heis 0 a = tHeis b (a 2) (a 5) := by
  simp only [STower.Circuit.heis, sback, List.foldr, Pi.zero_apply]
  generalize a 5 = c5
  generalize a 4 = c4
  generalize a 3 = c3
  generalize a 2 = c2
  generalize a 1 = c1
  generalize a 0 = c0
  revert b c0 c1 c2 c3 c4 c5
  decide +kernel

/-- The basis state `|00⟩`. -/
def s00 : Fin 2 → F2 := ![0, 0]

/-- The basis state `|01⟩` (the magic qubit in `|1⟩`). -/
def s01 : Fin 2 → F2 := ![0, 1]

/-- **The input**: the qubit `0` in `|0⟩`, the magic qubit in `|A⟩ = (|0⟩ + e^{iπ/4} |1⟩) / √2`. -/
noncomputable def psiA (s : Fin 2 → F2) : ℂ :=
  if s = s00 then ((Real.sqrt 2)⁻¹ : ℝ) else if s = s01 then (1 + Complex.I) / 2 else 0

/-- The input density matrix `|ψ⟩⟨ψ|`. -/
noncomputable def rhoA : Matrix (Fin 2 → F2) (Fin 2 → F2) ℂ := vecMulVec psiA (star psiA)

theorem trace_rhoA_pmat (a b : Fin 2 → F2) :
    trace (rhoA * pmat a b) = psiA s00 * star (psiA (s00 + a)) * sg (b ⬝ᵥ s00) +
      psiA s01 * star (psiA (s01 + a)) * sg (b ⬝ᵥ s01) := by
  rw [trace_mul_pmat, Finset.sum_eq_add s00 s01 (by decide)]
  · simp [rhoA, vecMulVec_apply]
  · intro c _ hc
    have : psiA c = 0 := by simp [psiA, hc.1, hc.2]
    simp [rhoA, vecMulVec_apply, this]
  · simp
  · simp

theorem sqrt2_sq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
  exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)

/-- **The input is a density matrix.** -/
theorem isDensity_rhoA : IsDensity rhoA where
  psd := posSemidef_vecMulVec_self_star psiA
  trace_eq := by
    have h := trace_rhoA_pmat 0 0
    rw [show pmat (0 : Fin 2 → F2) 0 = 1 from map_one _, Matrix.mul_one] at h
    rw [h]
    simp only [add_zero, zero_dotProduct, sg_zero, mul_one, psiA, s00, s01]
    simp only [show (![0, 1] : Fin 2 → F2) ≠ ![0, 0] by decide, ↓reduceIte]
    push_cast
    simp only [Complex.star_def, map_inv₀, Complex.conj_ofReal, map_div₀, map_add, map_one,
      Complex.conj_I, map_ofNat]
    field_simp
    rw [sqrt2_sq]
    ring_nf
    rw [Complex.I_sq]
    ring

/-- The expectations of the operators of `tHeis` on the input. -/
theorem re_trace_rhoA (b a2 a5 : Bool) :
    (trace (rhoA * pmatO (tHeis b a2 a5))).re =
      if b then (if a2 then 0 else if a5 then (Real.sqrt 2)⁻¹ else 1)
      else if a2 = a5 then (if a5 then (Real.sqrt 2)⁻¹ else 1) else 0 := by
  have hX : trace (rhoA * pmat (toF e1) 0) = ((Real.sqrt 2)⁻¹ : ℝ) := by
    rw [trace_rhoA_pmat]
    have e0 : s00 + toF e1 = s01 := by decide
    have e1' : s01 + toF e1 = s00 := by decide
    simp only [e0, e1', zero_dotProduct, sg_zero, mul_one, psiA,
      show s01 ≠ s00 by decide, ↓reduceIte]
    push_cast
    simp only [Complex.star_def, map_inv₀, Complex.conj_ofReal, map_div₀, map_add, map_one,
      Complex.conj_I, map_ofNat]
    ring
  have hY : trace (rhoA * pmat (toF e1) (toF e1)) = -Complex.I * ((Real.sqrt 2)⁻¹ : ℝ) := by
    rw [trace_rhoA_pmat]
    have e0 : s00 + toF e1 = s01 := by decide
    have e1' : s01 + toF e1 = s00 := by decide
    have d0 : toF e1 ⬝ᵥ s00 = 0 := by decide
    have d1 : toF e1 ⬝ᵥ s01 = 1 := by decide
    simp only [e0, e1', d0, d1, sg_zero, sg_one, mul_one, mul_neg, psiA,
      show s01 ≠ s00 by decide, ↓reduceIte]
    push_cast
    simp only [Complex.star_def, map_inv₀, Complex.conj_ofReal, map_div₀, map_add, map_one,
      Complex.conj_I, map_ofNat]
    ring
  have h1 : (trace rhoA).re = 1 := by rw [isDensity_rhoA.trace_eq, Complex.one_re]
  have hs : Real.sqrt 2 / 2 = (Real.sqrt 2)⁻¹ := by rw [Real.sqrt_div_self', one_div]
  cases b <;> cases a2 <;> cases a5 <;>
    simp [tHeis, pmatO, pmat4_eq, hmat, Matrix.trace_smul, hX, hY, h1, hs,
      show toF (0 : Fin 2 → Bool) = 0 from rfl, show pmat (0 : Fin 2 → F2) 0 = 1 from map_one _]

/-- The character on the two measurements. -/
def ch (a2 a5 : Bool) : Fin 6 → Bool := fun l => (l == 2 && a2) || (l == 5 && a5)

theorem chiR_ch (a2 a5 : Bool) (r : Fin 6 → Bool) :
    chiR (ch a2 a5) r = (if (a2 && r 2) = true then -1 else 1) *
      (if (a5 && r 5) = true then -1 else 1) := by
  simp [chiR, Fin.prod_univ_succ, ch]

/-- The sign of a bit. -/
def sgnB (b : Bool) : ℝ := if b then -1 else 1

/-- The probability of the outcomes `b` at `2` and `x` at `5`, in the Fourier transform. -/
theorem sum_ind (μ : (Fin 6 → Bool) → ℝ) (b x : Bool) :
    ∑ r, (if r 2 = b ∧ r 5 = x then μ r else 0) =
      (fhat μ (ch false false) + sgnB b * fhat μ (ch true false) +
        sgnB x * fhat μ (ch false true) + sgnB b * sgnB x * fhat μ (ch true true)) / 4 := by
  have e : ∀ r, (if r 2 = b ∧ r 5 = x then μ r else 0) =
      (μ r * chiR (ch false false) r + sgnB b * (μ r * chiR (ch true false) r) +
        sgnB x * (μ r * chiR (ch false true) r) +
          sgnB b * sgnB x * (μ r * chiR (ch true true) r)) / 4 := by
    intro r
    rw [chiR_ch, chiR_ch, chiR_ch, chiR_ch]
    generalize r 2 = u
    generalize r 5 = v
    cases u <;> cases v <;> cases b <;> cases x <;> norm_num [sgnB] <;> ring
  rw [Finset.sum_congr rfl fun r _ => e r]
  simp only [fhat, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum]

theorem fhat_tC (b a2 a5 : Bool) :
    fhat (recDistI (tC b) rhoA 0) (ch a2 a5) =
      if b then (if a2 then 0 else if a5 then (Real.sqrt 2)⁻¹ else 1)
      else if a2 = a5 then (if a5 then (Real.sqrt 2)⁻¹ else 1) else 0 := by
  rw [fourier_recDistI, tC_heis, re_trace_rhoA]
  cases a2 <;> cases a5 <;> rfl

/-- **The ideal outcome distribution of the `T` injection**: the outcome is `0` with probability
`(2 + √2) / 4 = cos² (π / 8)`, the statistics of `S† T |+⟩ = T† |+⟩` measured in the `X` basis. -/
theorem tInj_adaptLaw : tInj.adaptLaw rhoA = fun x =>
    if x then (2 - Real.sqrt 2) / 4 else (2 + Real.sqrt 2) / 4 := by
  funext x
  unfold FCircuit.adaptLaw
  have e : ∀ r : Fin 6 → Bool, (if (tC false).readout r = x then
      recDistI (reflag (tC false) (tInj.had r) (tInj.ph r) (tC false).readout) rhoA 0 r else 0) =
      ∑ b, if r 2 = b ∧ r 5 = x then recDistI (tC b) rhoA 0 r else 0 := by
    intro r
    change (if r 5 = x then recDistI (tC (r 2)) rhoA 0 r else 0) = _
    rw [Fintype.sum_bool]
    generalize r 2 = u
    cases u <;> simp
  rw [Finset.sum_congr rfl fun r _ => e r, Finset.sum_comm, Fintype.sum_bool, sum_ind, sum_ind]
  rw [fhat_tC, fhat_tC, fhat_tC, fhat_tC, fhat_tC, fhat_tC, fhat_tC, fhat_tC]
  have hs : (Real.sqrt 2)⁻¹ = Real.sqrt 2 / 2 := by
    field_simp
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  cases x <;> norm_num [sgnB, hs] <;> ring

/-- **Without the feed-forward the outcome is uniform**: the circuit `tC false` on the same input
gives the outcome `0` with probability `1 / 2`. The correction is what makes the `T` gate. -/
theorem tInj_noFF : bornLawI (tC false) rhoA 0 false = 1 / 2 := by
  rw [bornLawI_eq]
  have e : ∀ r : Fin 6 → Bool, (if (tC false).readout r = false then
      recDistI (tC false) rhoA 0 r else 0) =
      ∑ b, if r 2 = b ∧ r 5 = false then recDistI (tC false) rhoA 0 r else 0 := by
    intro r
    change (if r 5 = false then _ else 0) = _
    rw [Fintype.sum_bool]
    generalize r 2 = u
    cases u <;> simp
  rw [Finset.sum_congr rfl fun r _ => e r, Finset.sum_comm, Fintype.sum_bool, sum_ind, sum_ind]
  rw [fhat_tC, fhat_tC, fhat_tC, fhat_tC]
  norm_num [sgnB]
  ring

/-- **The threshold theorem for the `T` injection**: for `0 ≤ p ≤ p_th` and every Pauli noise of
rate at most `p` on the level `l` of the tower, run on the magic state encoded `l` times, the
physical outcome distribution is within `6 p_th (p / p_th) ^ (2 ^ l)` of the distribution
`((2 + √2) / 4, (2 - √2) / 4)` of `T† |+⟩` measured in the `X` basis. -/
theorem tInj_statDist_le {I : Type} [Fintype I] {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p ≤ towerThreshold) (l : ℕ) (ν : AdvNoise (snoisy (ilevel tInj rhoA l).B) I)
    (hν : ∀ L, ν.rate L ≤ p) :
    statDist (fun x => ∑ i, ν.w i * (ilevel tInj rhoA l).physLaw (ν.real i).val x)
      (fun x => if x then (2 - Real.sqrt 2) / 4 else (2 + Real.sqrt 2) / 4) ≤
        6 * (towerThreshold * (p / towerThreshold) ^ (2 ^ l)) := by
  have h := magic_statDist_le (A := tInj) isDensity_rhoA hp0 hp l ν hν
  rw [tInj_adaptLaw] at h
  simpa using h

end Example

end MTower
