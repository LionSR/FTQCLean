/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.AdaptiveDecoder

/-!
# The threshold theorem for Clifford circuits with classical feed-forward

The unconditional tower `STower.towerS` of `FTQCLean.FT.Tower.PhaseThreshold` simulates Clifford
circuits whose gates are fixed in advance. This file extends it to circuits whose Hadamard gates
and phase gates `S`, `S†` are chosen by causal Boolean functions of the outcomes of the earlier
measurements (*classical feed-forward*), as in the classically controlled corrections of
Gottesman, Section 13.2. At level `k` of the tower the controller decodes the logical outcomes in
time order (the decoder of `FT(C)` is causal, `ATower.decRecS_causal`) and applies the
transversal gates chosen on them.

## The model

* `ATower.ACircuit`: a circuit `C` (`STower.Circuit`), with Hadamard and phase flags
  `had ρ l`, `ph ρ l` on the record `ρ` of `C`, causal for a rank `rk` along which the program of
  `C` is sorted, and with its locations (gates included) acting on prepared qubits. The static
  flags `C.had`, `C.ph` are not used. Its ideal outcome distribution `ACircuit.bornLaw` gives the
  record `ρ` the Born probability of `ρ` in the circuit with the flags `had ρ`, `ph ρ`.
* `ATower.Level`: a level of the tower: a circuit `B` with flags `hadK κ`, `phK κ` for every
  logical record `κ`, the decoder `roK κ` of the logical record, and the owner of every location.
  `ATower.level A k` is the level `k`: `B_{k+1} = FT(B_k')` with the transversal gates of the
  gates of `B_k`, and the decoder of `FT` composed with that of `B_k`.
* `ATower.Level.dec`: the logical record decoded in time order from the physical record `ρ`, the
  unique `κ` with `roK κ ρ = κ`.
* `ATower.Level.physLaw`: **the physical outcome distribution of the level** under the Pauli
  faults `F`: the record `ρ` has the Born probability of `ρ` in `B` with the flags
  `hadK (dec ρ)`, `phK (dec ρ)` (the gates applied by the controller), and the outcome is the
  readout of `dec ρ`. It is a probability distribution (`ATower.Level.isProbDist_physLaw`).
* `ATower.anoisy`: the `NoisyCircuit` of a level, whose realizations confined to `Φ` are fault
  patterns confined to `Φ` that may depend on the logical record (the physical ones,
  `ATower.Level.lawG_const`, do not).

## Main statements

* `ATower.levelReductionA` (**level reduction with feed-forward**): a `LevelReduction` from the
  level `k + 1` to the level `k`, with the bad locations and malignant sets of the Steane tower.
* `ATower.adaptive_statDist_le` (**Theorem 14.7 for Clifford circuits with feed-forward**): for
  `p ≤ p_th = 1 / 327645`, under every adversarial local stochastic Pauli noise of rate `p` at
  level `l`, the physical outcome distribution is within `|L| p_th (p / p_th) ^ (2 ^ l)` of the
  ideal adaptive Born law. No hypothesis on the levels.
* `ATower.adaptive_statDist_le_of_advNoise`: the same bound for adversarial noise whose fault
  patterns may depend on the logical record.
* `ATower.adaptive_toleratesRate`: Theorem 10.4 in the same setting.
* `ATower.ffZ_statDist_le`: a concrete circuit whose outcome is deterministic only with its
  feed-forward (prepare a Bell pair, measure one half, apply `Z` controlled by the outcome to the
  other in the `X` basis): its outcome `0` is reproduced by every level of the tower.

## Restrictions

* The gates are Clifford gates. A `T` gate is not a Clifford gate, and the frame and Fourier
  semantics of this tower (Pauli faults pushed through the circuit, stabilizer input `|0…0⟩`)
  do not apply to it. Magic-state injection (Gottesman, Section 13.2) reduces `T` to a
  classically controlled `S` (covered here) and a magic-state input, which this tower cannot
  prepare: that needs a non-stabilizer preparation gadget in `FT`, with its own level reduction.
* The faults are Pauli faults (local stochastic Pauli noise), as in `STower`. The adversarial form
  `ATower.adaptive_statDist_le_of_advNoise` allows fault patterns depending on the logical
  record, not on the physical record; CP faults are not covered.
* `ATower.ffC_false_bornLaw` shows the feed-forward of the example is needed: without it the
  outcome is uniform.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Sections 13.2, 14.2 (Lemma 14.5, Theorems 14.6 and 14.7) and Theorem 10.4.
-/

open Finset

namespace ATower

open CSSTower HTower STower

/-! ### Circuits with feed-forward -/

/-- **A Clifford circuit with classical feed-forward.** The location `l` is a Hadamard (phase)
gate on the record `ρ` if `had ρ l` (`ph ρ l`); these flags depend only on the outcomes of the
locations of smaller rank, along which the program is sorted. Every location (gates included)
acts on prepared qubits, for every choice of the flags. The static flags `C.had` and `C.ph` are
not used. -/
structure ACircuit (Out : Type) where
  /-- The underlying circuit (qubits, locations, program, bases, readout, dagger flags). -/
  C : STower.Circuit Out
  /-- The Hadamard flags on a record. -/
  had : (C.L → Bool) → C.L → Bool
  /-- The phase flags on a record. -/
  ph : (C.L → Bool) → C.L → Bool
  /-- The time order of the decisions. -/
  rk : C.L → ℕ
  /-- The flags are causal. -/
  causal : Causal C had ph rk
  /-- The locations act on prepared qubits. -/
  prepFirst : ∀ κ, PrepFirstH (fun l => had κ l || ph κ l) ∅ C.prog

namespace ACircuit

variable {Out : Type} [DecidableEq Out] (A : ACircuit Out)

/-- **The ideal outcome distribution of a circuit with feed-forward**: the record `ρ` has the Born
probability of `ρ` in the circuit with the flags `had ρ`, `ph ρ`. -/
noncomputable def bornLaw (x : Out) : ℝ :=
  ∑ ρ, if A.C.readout ρ = x then (reflag A.C (A.had ρ) (A.ph ρ) A.C.readout).recDist 0 ρ else 0

end ACircuit

/-! ### The levels of the tower -/

variable {Out : Type} {A : ACircuit Out}

variable (A) in
/-- **A level of the tower**: a circuit `B`, its flags `hadK κ`, `phK κ` when the logical record
is `κ`, the decoder `roK κ` of the logical record, and the logical location owning every
location. -/
structure Level where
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

namespace Level

/-- **The slice of a level on the logical record `κ`**: the circuit of the level with the flags
chosen on `κ` and the decoder of the logical record as its readout. -/
abbrev slice (lv : Level A) (κ : A.C.L → Bool) : STower.Circuit (A.C.L → Bool) :=
  reflag lv.B (lv.hadK κ) (lv.phK κ) (lv.roK κ)

/-- **The next level**: `FT` of the level with its waits on unprepared qubits prepared; the gates
of the level become transversal gates, and the decoder of `FT` is composed with that of the
level. -/
noncomputable def next (lv : Level A) : Level A where
  B := sft lv.B.fixC
  hadK κ := ftHad lv.B.fixC.prog (lv.hadK κ)
  phK κ := ftHad lv.B.fixC.prog (lv.phK κ)
  roK κ ρ := lv.roK κ (decRecS lv.B.fixC.prog (lv.hadK κ) (lv.phK κ) lv.B.fixC.basis false ρ)
  own s := lv.own (owner lv.B.fixC.prog s)

/-- **The slices of the next level are the Steane simulations of the slices.** -/
theorem slice_next (lv : Level A) (κ : A.C.L → Bool) :
    (next lv).slice κ = sft (lv.slice κ).fixC := rfl

end Level

variable (A) in
/-- The level `0`: the circuit itself, whose logical record is its record. -/
def level0 : Level A where
  B := reflag A.C A.C.had A.C.ph id
  hadK := A.had
  phK := A.ph
  roK _ ρ := ρ
  own l := l

variable (A) in
/-- **The tower of a circuit with feed-forward.** -/
noncomputable def level : ℕ → Level A
  | 0 => level0 A
  | k + 1 => (level k).next

/-! ### The invariants of the levels -/

variable (A) in
/-- The invariants of a level: the slices act on prepared qubits, the flags are causal, the
program is sorted by the owners, and the decoder is causal. -/
structure Good (lv : Level A) : Prop where
  prep : ∀ κ, PrepFirstH (lv.slice κ).gates ∅ lv.B.prog
  flags : ∀ κ κ' s, (∀ i, A.rk i < A.rk (lv.own s) → κ i = κ' i) →
    lv.hadK κ s = lv.hadK κ' s ∧ lv.phK κ s = lv.phK κ' s
  sorted : lv.B.prog.Pairwise fun x y => A.rk (lv.own x.1) ≤ A.rk (lv.own y.1)
  ro : ∀ κ κ' ρ ρ' i, (∀ j, A.rk j < A.rk i → κ j = κ' j) →
    (∀ t, A.rk (lv.own t) ≤ A.rk i → ρ t = ρ' t) → lv.roK κ ρ i = lv.roK κ' ρ' i

theorem good_level0 : Good A (level0 A) where
  prep κ := A.prepFirst κ
  flags κ κ' s h := A.causal.flags κ κ' s h
  sorted := A.causal.sorted
  ro _ _ _ _ i _ h := h i le_rfl

theorem Good.sorted_fixC {lv : Level A} (hg : Good A lv) :
    lv.B.fixC.prog.Pairwise fun x y => A.rk (lv.own x.1) ≤ A.rk (lv.own y.1) :=
  pairwise_fixP (P := lv.B.prog) (fun l => A.rk (lv.own l)) ∅ hg.sorted

theorem Good.next {lv : Level A} (hg : Good A lv) : Good A lv.next where
  prep κ := prepFirstH_sft_fixC (lv.slice κ) (hg.prep κ)
  flags κ κ' s h := by
    have h' := hg.flags κ κ' (owner lv.B.fixC.prog s) h
    exact ⟨ftHad_congr _ _ s h'.1, ftHad_congr _ _ s h'.2⟩
  sorted := pairwise_ftProg (fun l => A.rk (lv.own l)) hg.sorted_fixC
  ro κ κ' ρ ρ' i hκ hρ := by
    refine hg.ro _ _ _ _ i hκ fun t ht => ?_
    refine decRecS_causal lv.B.fixC.nodup (fun l => A.rk (lv.own l))
      hg.sorted_fixC _ _ t (fun l hl => hg.flags κ κ' l fun j hj => hκ j ?_)
      fun s hs => hρ s (le_trans hs ht)
    exact lt_of_lt_of_le hj (le_trans hl ht)

theorem good_level : ∀ k, Good A (level A k)
  | 0 => good_level0
  | k + 1 => (good_level k).next

/-! ### Decoding in time order -/

namespace Level

variable (lv : Level A)

/-- **The logical record decoded from the physical record `ρ`**: the fixed point of the decoder
(unique, `Level.roK_eq_iff`: the record decoded by a controller that decodes and acts in time
order). -/
noncomputable def dec (ρ : lv.B.L → Bool) : A.C.L → Bool :=
  if h : ∃ κ, lv.roK κ ρ = κ then h.choose else 0

variable {lv}

theorem existsUnique_roK (hg : Good A lv) (ρ : lv.B.L → Bool) : ∃! κ, lv.roK κ ρ = κ :=
  existsUnique_fix A.rk (fun κ => lv.roK κ ρ) fun κ κ' j h => hg.ro κ κ' ρ ρ j h fun _ _ => rfl

theorem roK_dec (hg : Good A lv) (ρ : lv.B.L → Bool) : lv.roK (lv.dec ρ) ρ = lv.dec ρ := by
  have h : ∃ κ, lv.roK κ ρ = κ := (existsUnique_roK hg ρ).exists
  rw [dec, dite_eq_left h]
  exact h.choose_spec

theorem roK_eq_iff (hg : Good A lv) (ρ : lv.B.L → Bool) (κ : A.C.L → Bool) :
    lv.roK κ ρ = κ ↔ κ = lv.dec ρ :=
  ⟨fun h => (existsUnique_roK hg ρ).unique h (roK_dec hg ρ), fun h => h ▸ roK_dec hg ρ⟩

/-- **The decoded logical outcome of `j` depends only on the physical outcomes up to the block
of `j`.** -/
theorem dec_congr (hg : Good A lv) {ρ ρ' : lv.B.L → Bool} (j : A.C.L)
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
theorem causal_dec (hg : Good A lv) :
    Causal lv.B (fun ρ => lv.hadK (lv.dec ρ)) (fun ρ => lv.phK (lv.dec ρ))
      fun s => A.rk (lv.own s) where
  sorted := hg.sorted
  flags _ _ s h := hg.flags _ _ s fun i hi =>
    dec_congr hg i fun t ht => h t (lt_of_le_of_lt ht hi)

theorem sum_recDist_dec (hg : Good A lv) (F : lv.B.L → Fault) :
    ∑ ρ, (lv.slice (lv.dec ρ)).recDist F ρ = 1 :=
  sum_adaptive_recDist lv.B _ _ F _ (causal_dec hg) id

variable [DecidableEq Out]

variable (lv) in
/-- **The physical outcome distribution of a level** under the Pauli faults `F`: the record `ρ`
has the Born probability of `ρ` in the circuit of the level with the gates chosen on the
logical record `dec ρ`, and the outcome is the readout of `dec ρ`. -/
noncomputable def physLaw (F : lv.B.L → Fault) (x : Out) : ℝ :=
  ∑ ρ, if A.C.readout (lv.dec ρ) = x then (lv.slice (lv.dec ρ)).recDist F ρ else 0

/-- **The physical outcome distribution of a level is a probability distribution.** -/
theorem isProbDist_physLaw [Fintype Out] (hg : Good A lv) (F : lv.B.L → Fault) :
    IsProbDist (lv.physLaw F) where
  nonneg x := Finset.sum_nonneg fun ρ _ => by
    split_ifs
    · exact STower.Circuit.recDist_nonneg _ _ _
    · exact le_rfl
  sum_eq_one := by
    unfold physLaw
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    exact sum_recDist_dec hg F

variable (lv) in
/-- The outcome distribution of a level with faults `G κ` depending on the logical record `κ`. -/
noncomputable def lawG (G : (A.C.L → Bool) → lv.B.L → Fault) (x : Out) : ℝ :=
  ∑ κ, if A.C.readout κ = x then (lv.slice κ).bornLaw (G κ) κ else 0

/-- **With faults not depending on the logical record, `lawG` is the physical outcome
distribution.** -/
theorem lawG_const (hg : Good A lv) (F : lv.B.L → Fault) :
    lv.lawG (fun _ => F) = lv.physLaw F := by
  funext x
  unfold lawG physLaw
  have e : ∀ κ, (if A.C.readout κ = x then (lv.slice κ).bornLaw F κ else 0) =
      ∑ ρ, if κ = lv.dec ρ then (if A.C.readout κ = x then (lv.slice κ).recDist F ρ else 0)
        else 0 := by
    intro κ
    rw [STower.Circuit.bornLaw_eq]
    split_ifs with hx
    · refine Finset.sum_congr rfl fun ρ _ => ?_
      by_cases hk : κ = lv.dec ρ
      · have h1 : lv.roK κ ρ = κ := (roK_eq_iff hg ρ κ).mpr hk
        rw [ite_eq_left h1, ite_eq_left hk]
      · have h1 : ¬ lv.roK κ ρ = κ := fun h => hk ((roK_eq_iff hg ρ κ).mp h)
        rw [ite_eq_right h1, ite_eq_right hk]
    · simp
  simp only [e]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [Finset.sum_ite_eq' Finset.univ (lv.dec ρ), ite_eq_left (Finset.mem_univ _)]

end Level

/-- **The overhead of the tower**: at most `450 ^ l` times the locations of the circuit. -/
theorem card_level_le (l : ℕ) : Fintype.card (level A l).B.L ≤ 450 ^ l * Fintype.card A.C.L :=
  card_loc_le_pow_mul (Loc := fun k => (level A k).B.L)
    (fun k => card_sft_le ((level A k).B.fixC)) l

/-! ### The noisy levels and level reduction -/

variable [Fintype Out] [DecidableEq Out]

/-- **The noisy circuit of a level**: the realizations confined to `Φ` are the fault patterns
confined to `Φ` that may depend on the logical record (those that do not are the physical ones,
`Level.lawG_const`) with a normalized outcome distribution. -/
noncomputable def anoisy (lv : Level A) (hg : Good A lv) : NoisyCircuit lv.B.L Out where
  Real Φ := {G : (A.C.L → Bool) → lv.B.L → Fault //
    (∀ κ l, l ∉ Φ → G κ l = 0) ∧ IsProbDist (lv.lawG G)}
  out G := lv.lawG G.val
  ideal := lv.lawG fun _ => 0
  isProbDist_out G := G.property.2
  isProbDist_ideal := by
    rw [Level.lawG_const hg]
    exact Level.isProbDist_physLaw hg 0
  out_empty G := by
    have : G.val = fun _ => 0 :=
      funext fun κ => funext fun l => G.property.1 κ l (Finset.notMem_empty l)
    change lv.lawG G.val = _
    rw [this]

theorem anoisy_out_const (lv : Level A) (hg : Good A lv) {Φ : Finset lv.B.L}
    (G : (anoisy lv hg).Real Φ) (F : lv.B.L → Fault) (hG : G.val = fun _ => F) :
    (anoisy lv hg).out G = lv.physLaw F := by
  change lv.lawG G.val = _
  rw [hG, Level.lawG_const hg]

/-- **Level reduction with feed-forward** (Lemma 14.5 and Theorem 14.6 for the Born rule): the
next level and a level form a `LevelReduction`, with the bad locations and the malignant sets of
the Steane tower. For every logical record the simulation theorem of the Steane tower applies to
the slice on that record. -/
noncomputable def levelReductionA (lv : Level A) (hg : Good A lv) :
    LevelReduction (anoisy lv.next hg.next) (anoisy lv hg) where
  bad Φ := badX lv.B.fixC.nodup Φ
  malignant := (CSSTower.levelReduction false lv.B.fixC.toHCircuit.toCircuit).malignant
  sim {Φ} G := by
    have hS : ∀ κ, ∃ G' : lv.B.L → Fault, (∀ l, l ∉ badX lv.B.fixC.nodup Φ → G' l = 0) ∧
        (lv.slice κ).bornLaw G' = (lv.next.slice κ).bornLaw (G.val κ) := by
      intro κ
      obtain ⟨G', hG', h⟩ := bornLaw_sft (lv.slice κ).fixC
        (CSSTower.prepFirstS_fixC (lv.slice κ).toHCircuit.toCircuit (hg.prep κ).prepFirst)
        (Φ := Φ) (G.property.1 κ)
      refine ⟨G', hG', ?_⟩
      change (lv.slice κ).bornLaw G' = (sft (lv.slice κ).fixC).bornLaw (G.val κ)
      rw [← h]
      exact ((lv.slice κ).bornLaw_fixC (hg.prep κ) G').symm
    choose G' hG' hlaw using hS
    have he : lv.lawG G' = lv.next.lawG G.val := by
      funext x
      simp only [Level.lawG, hlaw]
    refine ⟨⟨G', fun κ => hG' κ, he ▸ G.property.2⟩, ?_⟩
    change lv.lawG G' = lv.next.lawG G.val
    exact he
  exists_disjoint_witness :=
    (CSSTower.levelReduction false lv.B.fixC.toHCircuit.toCircuit).exists_disjoint_witness

/-- **The ideal outcome distribution of the tower is the adaptive Born law of the circuit.** -/
theorem anoisy_level_zero_ideal :
    (anoisy (level A 0) (good_level 0)).ideal = A.bornLaw := by
  change (level0 A).lawG (fun _ => 0) = _
  rw [Level.lawG_const good_level0]
  have hd : ∀ ρ, (level0 A).dec ρ = ρ := fun ρ =>
    ((Level.roK_eq_iff good_level0 ρ ρ).mp rfl).symm
  funext x
  unfold Level.physLaw ACircuit.bornLaw
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [hd]
  rfl

/-! ### The threshold theorem -/

variable {I : Type} [Fintype I]

/-- **Theorem 14.7 for Clifford circuits with classical feed-forward, unconditionally**: for
`0 ≤ p ≤ p_th = 1 / 327645` and every adversarial local stochastic noise of rate at most `p` on
the level `l` (fault patterns that may even depend on the logical record), the outcome
distribution is within `|L| p_th (p / p_th) ^ (2 ^ l)` of the adaptive Born law of the circuit.
-/
theorem adaptive_statDist_le_of_advNoise {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ towerThreshold) (l : ℕ)
    (ν : AdvNoise (anoisy (level A l) (good_level l)) I) (hν : ∀ L, ν.rate L ≤ p) :
    totalVariationDistance ν.out A.bornLaw ≤
      Fintype.card A.C.L * (towerThreshold * (p / towerThreshold) ^ (2 ^ l)) := by
  rw [← anoisy_level_zero_ideal]
  exact tvDist_le_thresholdRate_pow_of_exRecs (Loc := fun k => (level A k).B.L) (A := 810)
    (fun k => anoisy (level A k) (good_level k))
    (fun k => levelReductionA (level A k) (good_level k)) one_ne_zero (by norm_num)
    (fun k j => (wir (level A k).B.fixC.nodup).exRec (Le := Bool × HLoc) (Lg := fun _ => HLoc) j
      fun _ => false)
    (fun _ _ => subset_rfl)
    (fun k j => card_exRec_le (level A k).B.fixC.toHCircuit.toCircuit j _) hp0 hp l ν hν

/-- **Theorem 14.7 for Clifford circuits with classical feed-forward, physical form.** Let the
Pauli faults on the level `l` of the tower be local stochastic of rate at most
`p ≤ p_th = 1 / 327645`: a fault pattern `F i` confined to `path i` with probability `w i`
(`ν`). Then the physical outcome distribution of the level `l` (the controller decoding in time
order and applying the gates chosen on the decoded record) is within
`|L| p_th (p / p_th) ^ (2 ^ l)` of the adaptive Born law of the circuit. No hypothesis on the
levels. -/
theorem adaptive_statDist_le {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ towerThreshold) (l : ℕ)
    (ν : AdvNoise (snoisy (level A l).B) I) (hν : ∀ L, ν.rate L ≤ p) :
    totalVariationDistance (fun x => ∑ i, ν.w i * (level A l).physLaw (ν.real i).val x) A.bornLaw ≤
      Fintype.card A.C.L * (towerThreshold * (p / towerThreshold) ^ (2 ^ l)) := by
  have hg := good_level (A := A) l
  let ν' : AdvNoise (anoisy (level A l) hg) I :=
    { w := ν.w
      w_nonneg := ν.w_nonneg
      w_sum := ν.w_sum
      path := ν.path
      real := fun i => ⟨fun _ => (ν.real i).val, fun _ => (ν.real i).property, by
        rw [Level.lawG_const hg]; exact Level.isProbDist_physLaw hg _⟩
      rate := ν.rate
      sum_superset_le := ν.sum_superset_le }
  have h := adaptive_statDist_le_of_advNoise hp0 hp l ν' hν
  convert h using 2
  funext x
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [anoisy_out_const (level A l) hg (ν'.real i) (ν.real i).val rfl]

/-- **Theorem 10.4 for Clifford circuits with classical feed-forward**: every rate below
`p_th = 1 / 327645` is tolerated by the tower. -/
theorem adaptive_toleratesRate {p : ℝ} (hp0 : 0 ≤ p) (hp : p < towerThreshold) :
    ToleratesRate (Loc := fun k => (level A k).B.L) I
      (fun k => anoisy (level A k) (good_level k)) p :=
  toleratesRate_of_lt_thresholdRate (Loc := fun k => (level A k).B.L) (A := 810) (I := I)
    (fun k => anoisy (level A k) (good_level k))
    (fun k => levelReductionA (level A k) (good_level k)) one_ne_zero (by norm_num)
    (fun k j => (wir (level A k).B.fixC.nodup).exRec (Le := Bool × HLoc) (Lg := fun _ => HLoc) j
      fun _ => false)
    (fun _ _ => subset_rfl)
    (fun k j => card_exRec_le (level A k).B.fixC.toHCircuit.toCircuit j _) hp0 hp

/-! ### A circuit with feed-forward -/

section Example

/-- The feed-forward circuit with the phase gates of the locations `6` and `7` applied when `b`:
prepare `|0⟩` on the qubits `0`, `1`, apply `H` to `0`, `CNOT` from `0` to `1` (a Bell pair),
`H` to `1`, measure `0` (location `5`), apply `S²` to `1` if `b`, and measure `1` in the `X`
basis (location `8`). -/
abbrev ffC (b : Bool) : STower.Circuit Bool where
  Q := Fin 2
  L := Fin 9
  prog := [(0, .prep 0), (1, .wait 0), (2, .prep 1), (3, .cnot 0 1 (by decide)), (4, .wait 1),
    (5, .meas 0), (6, .wait 1), (7, .wait 1), (8, .meas 1)]
  nodup := by decide
  complete := by decide
  basis l := l == 8
  readout r := r 8
  had l := l == 1 || l == 4
  ph l := (l == 6 || l == 7) && b
  dg _ := false

/-- **The feed-forward circuit**: prepare a Bell pair, rotate its second half by `H`, measure the
first half, apply `Z = S²` to the second half controlled by the outcome, and measure it in the `X`
basis. After the measurement of the first half with outcome `c` the second half is
`H |c⟩ = Z^c |+⟩`, so the correction makes the outcome `0`; without it the outcome would be `c`,
uniformly random. -/
abbrev ffZ : ACircuit Bool where
  C := ffC false
  had _ l := l == 1 || l == 4
  ph ρ l := (l == 6 || l == 7) && ρ 5
  rk l := l.val
  causal :=
    { sorted := by decide
      flags := fun ρ ρ' s h => by
        refine ⟨rfl, ?_⟩
        by_cases hs : 5 < s.val
        · simp only [h 5 hs]
        · have key : ∀ s : Fin 9, ¬ 5 < s.val → (s == 6 || s == 7) = false := by decide
          simp only [key s hs, Bool.false_and] }
  prepFirst _ := by simp [PrepFirstH]

theorem ffC_heis (b : Bool) (a : Fin 9 → Bool) :
    (ffC b).heis 0 a = if a 5 = a 8 then some (sgn4 (a 8 && b), 0, 0) else none := by
  simp only [STower.Circuit.heis, sback, List.foldr, Pi.zero_apply]
  generalize a 8 = c8
  generalize a 7 = c7
  generalize a 6 = c6
  generalize a 5 = c5
  generalize a 4 = c4
  generalize a 3 = c3
  generalize a 2 = c2
  generalize a 1 = c1
  generalize a 0 = c0
  revert b c0 c1 c2 c3 c4 c5 c6 c7 c8
  decide +kernel

/-- The record with the outcome `c` at `5` and `c + b` at `8`. -/
def ffRec (b c : Bool) : Fin 9 → Bool := fun l => (l == 5 && c) || (l == 8 && xor c b)

theorem chiR_ffRec (a : Fin 9 → Bool) (b c : Bool) :
    chiR a (ffRec b c) = (if (a 5 && c) = true then -1 else 1) *
      (if (a 8 && xor c b) = true then -1 else 1) := by
  simp [chiR, Fin.prod_univ_succ, ffRec]

/-- **The Born rule of the circuit with the flags `b`**: the outcome `c` at `5` is uniform and the
outcome at `8` is `c + b`. -/
theorem ffC_recDist (b : Bool) : (ffC b).recDist 0 = fun r =>
    (if r = ffRec b false then 1 / 2 else 0) + (if r = ffRec b true then 1 / 2 else 0) := by
  refine eq_of_fhat_eq fun a => Complex.ofReal_injective ?_
  rw [(ffC b).fourier_recDist, ffC_heis]
  have hf : fhat (fun r => (if r = ffRec b false then (1 : ℝ) / 2 else 0) +
      (if r = ffRec b true then 1 / 2 else 0)) a =
      (chiR a (ffRec b false) + chiR a (ffRec b true)) / 2 := by
    simp only [fhat, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    ring
  rw [hf, chiR_ffRec, chiR_ffRec, (ffC b).pmatO_apply_zero]
  cases a 5 <;> cases a 8 <;> cases b <;> norm_num [phaseChar_sgn4, sg_bf]

/-- **The ideal outcome of the feed-forward circuit is `0`.** -/
theorem ffZ_bornLaw : ffZ.bornLaw = fun x => if x then 0 else 1 := by
  funext x
  unfold ACircuit.bornLaw
  have e : ∀ ρ, (reflag ffZ.C (ffZ.had ρ) (ffZ.ph ρ) ffZ.C.readout).recDist 0 ρ =
      (ffC (ρ 5)).recDist 0 ρ := fun ρ => rfl
  have h0 : ∀ ρ : Fin 9 → Bool, (ρ = ffRec (ρ 5) false) = (ρ = ffRec false false) := by
    intro ρ
    refine propext ⟨fun h => ?_, fun h => ?_⟩
    · have h5 : ρ 5 = false := by rw [h]; rfl
      rwa [h5] at h
    · have h5 : ρ 5 = false := by rw [h]; rfl
      rwa [h5]
  have h1 : ∀ ρ : Fin 9 → Bool, (ρ = ffRec (ρ 5) true) = (ρ = ffRec true true) := by
    intro ρ
    refine propext ⟨fun h => ?_, fun h => ?_⟩
    · have h5 : ρ 5 = true := by rw [h]; rfl
      rwa [h5] at h
    · have h5 : ρ 5 = true := by rw [h]; rfl
      rwa [h5]
  simp only [e, ffC_recDist, h0, h1]
  have h8 : ∀ ρ : Fin 9 → Bool, (if ffZ.C.readout ρ = x then
      (if ρ = ffRec false false then (1 : ℝ) / 2 else 0) +
        (if ρ = ffRec true true then 1 / 2 else 0) else 0) =
      (if ρ = ffRec false false then (if x then 0 else 1 / 2) else 0) +
        (if ρ = ffRec true true then (if x then 0 else 1 / 2) else 0) := by
    intro ρ
    have hne : ffRec false false ≠ ffRec true true := by decide
    have r0 : ffRec false false 8 = false := rfl
    have r1 : ffRec true true 8 = false := rfl
    by_cases ha : ρ = ffRec false false
    · subst ha; cases x <;> simp [r0, hne]
    · by_cases hb : ρ = ffRec true true
      · subst hb; cases x <;> simp [r1, hne.symm]
      · simp [ha, hb]
  simp only [h8, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  cases x <;> norm_num

/-- **Without the feed-forward the outcome is uniform**: the circuit with the correction never
applied gives `0` and `1` with probability `1 / 2` each. -/
theorem ffC_false_bornLaw : (ffC false).bornLaw 0 = fun _ => 1 / 2 := by
  funext x
  rw [STower.Circuit.bornLaw_eq, ffC_recDist]
  have hne : ffRec false false ≠ ffRec false true := by decide
  have r0 : ffRec false false 8 = false := rfl
  have r1 : ffRec false true 8 = true := rfl
  have h8 : ∀ ρ : Fin 9 → Bool, (if (ffC false).readout ρ = x then
      (if ρ = ffRec false false then (1 : ℝ) / 2 else 0) +
        (if ρ = ffRec false true then 1 / 2 else 0) else 0) =
      (if ρ = ffRec false false then (if x then 0 else 1 / 2) else 0) +
        (if ρ = ffRec false true then (if x then 1 / 2 else 0) else 0) := by
    intro ρ
    by_cases ha : ρ = ffRec false false
    · subst ha; cases x <;> simp [r0, hne]
    · by_cases hb : ρ = ffRec false true
      · subst hb; cases x <;> simp [r1, hne.symm]
      · simp [ha, hb]
  simp only [h8, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  cases x <;> norm_num

variable {I : Type} [Fintype I]

/-- **The threshold theorem on the feed-forward circuit**: for `p ≤ 1 / 327645`, under every
adversarial local stochastic Pauli noise of rate `p` on the level `l` of the tower, the outcome of
the level `l`, its controller applying the correction decoded in time order, is `0` up to
`9 * (1 / 327645) * (327645 p) ^ (2 ^ l)` in statistical distance. -/
theorem ffZ_statDist_le (p : ℝ) (hp0 : 0 ≤ p) (hp : p ≤ 1 / 327645) (l : ℕ)
    (ν : AdvNoise (snoisy (level ffZ l).B) I) (hν : ∀ L, ν.rate L ≤ p) :
    totalVariationDistance (fun x => ∑ i, ν.w i * (level ffZ l).physLaw (ν.real i).val x)
        (fun x : Bool => if x then 0 else 1) ≤
      9 * (1 / 327645 * (327645 * p) ^ (2 ^ l)) := by
  have h := adaptive_statDist_le hp0 (towerThreshold_eq ▸ hp) l ν hν
  rw [ffZ_bornLaw, towerThreshold_eq, show Fintype.card ffZ.C.L = 9 from rfl,
    Nat.cast_ofNat] at h
  convert h using 3
  ring

end Example

end ATower
