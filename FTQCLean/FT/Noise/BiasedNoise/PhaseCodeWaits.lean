/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.BiasedNoise.PhaseCodeThreshold

/-!
# The phase-code protocol in time steps, with its wait locations

`FTQCLean.FT.Noise.BiasedNoise.PhaseCodeThreshold` proves the threshold surface of Gottesman's
Section
15.7.2 for extended rectangles made of preparations, gates and measurements. Here the gadgets are
scheduled in time steps, and every qubit of an extended rectangle that no location acts on in a
step has a **wait location** there (Definition 10.1), which can have a phase fault or any other
fault like the other locations.

**Schedules.** A location acts on at most two qubits, `s l false` and `s l true` (`none` if
absent). `IsSched s τ D` says that the times `τ` are below `D` and that no qubit is used twice in
a step. Schedules compose in sequence (`IsSched.seq`), in parallel on two sets of qubits
(`IsSched.par`), and along injections of the qubits (`IsSched.map`). The rounds of Figure 15.8 are
pipelined (`isSched_rounds`): the ancilla of round `k` meets the data qubit number `j` at the step
`k + 1 + j`, so `2 t + 1` rounds on `m` blocks of `n` qubits take `m n + 2 t + 2` steps.

**Phase errors of waits.** Between two locations nothing acts on a qubit, so a phase error in a wait
is one left by the last location on that qubit (`lastOp`): it is added to the phase fault of that
location (`merge`). After a measurement, or before the first location on the qubit, it has no
effect (errors on the incoming data are measured out by the leading error correction). A
realization on all locations has at least as many faults as the merged one (`count_merge_le`), so an
extended rectangle that tolerates `t` phase faults still does with its waits
(`ExRec.IsFT.withWaits`).

**The threshold surface.** An extended rectangle with its waits has at most (qubits) `×` (steps)
locations (`ExRec.card_withWaits_le`). The one-block extended rectangles of the protocol use `3 n`
qubits, the ancilla qubits being reused, and those of the logical `CNOT` use `6 n`, which gives
`waitSize bp t`: `6 n (6 n + 7)` with a bias-preserving `CNOT` and `6 n (13 n + 12)` without
(`n = 2 t + 1`). So the threshold surface with waits, `InWaitRegion`, has the shape of
`InDerivedRegion`, with larger constants.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.7.2 (pp. 301-304), Definition 10.1 (wait locations).

## Main definitions

* `PhaseCodeThreshold.IsSched`: a schedule of locations.
* `PhaseCodeThreshold.lastOp`, `PhaseCodeThreshold.merge`: the phase errors of the waits.
* `PhaseCodeThreshold.ExRec.withWaits`: an extended rectangle with its wait locations.
* `PhaseCodeThreshold.waitGateSet`, `PhaseCodeThreshold.waitSize`: the protocol in time steps.
* `PhaseCodeThreshold.InWaitRegion`: the threshold region.

## Main statements

* `PhaseCodeThreshold.count_merge_le`, `PhaseCodeThreshold.ExRec.IsFT.withWaits`: waits do not
  change the number of tolerated phase faults.
* `PhaseCodeThreshold.isFT_of_mem_waitGateSet`, `PhaseCodeThreshold.card_le_waitSize`.
* `PhaseCodeThreshold.sum_isBad_lt_of_waits`: the threshold surface with wait locations;
  `PhaseCodeThreshold.exists_pos_inWaitRegion`: its shape.
-/

open Finset PhaseRepetition

namespace PhaseCodeThreshold

/-! ### Schedules -/

section Sched

variable {L L' Q Q' : Type}

/-- **A schedule in `D` steps** of locations `L` on the qubits `Q`: the location `l` acts at the
step `τ l` on the qubit `s l false` and, if it acts on two, on `s l true`; no qubit is used twice in
one step. -/
structure IsSched (s : L → Bool → Option Q) (τ : L → ℕ) (D : ℕ) : Prop where
  lt : ∀ l, τ l < D
  isSome : ∀ l, (s l false).isSome
  inj : ∀ {l b l' b' q}, s l b = some q → s l' b' = some q → τ l = τ l' → l = l' ∧ b = b'

/-- A schedule on other qubits, along an injection. -/
theorem IsSched.map {s : L → Bool → Option Q} {τ : L → ℕ} {D : ℕ} (h : IsSched s τ D) {e : Q → Q'}
    (he : Function.Injective e) : IsSched (fun l b => (s l b).map e) τ D where
  lt := h.lt
  isSome l := by simpa using h.isSome l
  inj {l b l' b' q} h₁ h₂ ht := by
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 h₁
    obtain ⟨y, hy, hxy⟩ := Option.map_eq_some_iff.1 h₂
    exact h.inj hx (he hxy ▸ hy) ht

/-- **Two schedules one after the other.** -/
theorem IsSched.seq {s : L → Bool → Option Q} {τ : L → ℕ} {D : ℕ} (h : IsSched s τ D)
    {s' : L' → Bool → Option Q} {τ' : L' → ℕ} {D' : ℕ} (h' : IsSched s' τ' D') :
    IsSched (Sum.elim s s') (Sum.elim τ fun l => D + τ' l) (D + D') where
  lt l := by
    rcases l with l | l
    · exact (h.lt l).trans_le (Nat.le_add_right _ _)
    · exact Nat.add_lt_add_left (h'.lt l) _
  isSome l := by
    rcases l with l | l
    · exact h.isSome l
    · exact h'.isSome l
  inj {l b l' b' q} h₁ h₂ ht := by
    rcases l with l | l <;> rcases l' with l' | l' <;>
      simp only [Sum.elim_inl, Sum.elim_inr] at h₁ h₂ ht
    · exact (h.inj h₁ h₂ ht).imp_left (congrArg Sum.inl)
    · exact absurd ht (by have := h.lt l; omega)
    · exact absurd ht (by have := h.lt l'; omega)
    · exact (h'.inj h₁ h₂ (by omega)).imp_left (congrArg Sum.inr)

/-- **Two copies of a schedule at the same time** on disjoint qubits. -/
theorem IsSched.par {s : L → Bool → Option Q} {τ : L → ℕ} {D : ℕ} (h : IsSched s τ D)
    {e : Fin 2 → Q → Q'} (he : Function.Injective2 e) :
    IsSched (fun (x : Fin 2 × L) b => (s x.2 b).map (e x.1)) (fun x => τ x.2) D where
  lt x := h.lt x.2
  isSome x := by simpa using h.isSome x.2
  inj {l b l' b' q} h₁ h₂ ht := by
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 h₁
    obtain ⟨y, hy, hxy⟩ := Option.map_eq_some_iff.1 h₂
    obtain ⟨h0, rfl⟩ := he hxy
    obtain ⟨h1, h2⟩ := h.inj hx hy ht
    exact ⟨Prod.ext h0.symm h1, h2⟩

/-- **A transversal step**: one location per qubit of a block. -/
theorem isSched_transversal {n : ℕ} {e : Fin n → Q} (he : Function.Injective e) :
    IsSched (fun i b => if b then none else some (e i)) (fun _ => 0) 1 where
  lt _ := Nat.one_pos
  isSome _ := rfl
  inj {l b l' b' q} h₁ h₂ _ := by
    cases b <;> cases b' <;> simp only [Bool.false_eq_true, ↓reduceIte, reduceCtorEq,
      Option.some.injEq] at h₁ h₂
    exact ⟨he (h₁.trans h₂.symm), rfl⟩

/-- The qubits of the locations of the rounds of Figure 15.8: the ancilla of a round is `inr k`,
the data qubits are `inl (b, i)`. -/
def roundSlot {m n t : ℕ} :
    MeasLoc (Fin m) n t → Bool → Option ((Fin m × Fin n) ⊕ Fin (2 * t + 1))
  | (k, .inl ()), b => if b then none else some (.inr k)
  | (k, .inr (.inl p)), b => if b then some (.inr k) else some (.inl p)
  | (k, .inr (.inr ())), b => if b then none else some (.inr k)

/-- The times of the rounds of Figure 15.8, one step apart. -/
def roundTime {m n t : ℕ} : MeasLoc (Fin m) n t → ℕ
  | (k, .inl ()) => k
  | (k, .inr (.inl p)) => k + 1 + finProdFinEquiv p
  | (k, .inr (.inr ())) => k + 1 + m * n

/-- **The pipelined rounds of Figure 15.8** on `m` blocks of `n` qubits take `m n + 2 t + 2`
steps. -/
theorem isSched_rounds (m n t : ℕ) :
    IsSched (roundSlot (m := m) (n := n) (t := t)) roundTime (m * n + 2 * t + 2) where
  lt := by
    rintro ⟨k, u | p | u⟩ <;> simp only [roundTime]
    · omega
    · have := (finProdFinEquiv p).isLt
      omega
    · omega
  isSome := by rintro ⟨k, u | p | u⟩ <;> rfl
  inj {l b l' b' q} h₁ h₂ ht := by
    obtain ⟨k, u | p | u⟩ := l <;> obtain ⟨k', u' | p' | u'⟩ := l' <;> cases b <;> cases b' <;>
      simp only [roundSlot, roundTime, Bool.false_eq_true, ↓reduceIte, reduceCtorEq,
        Option.some.injEq] at h₁ h₂ ht <;> subst h₁ <;>
      simp only [Sum.inr.injEq, Sum.inl.injEq, reduceCtorEq] at h₂
    all_goals try
      (subst h₂; first
        | exact ⟨rfl, rfl⟩
        | (have := (finProdFinEquiv p).isLt; omega)
        | (have := (finProdFinEquiv p').isLt; omega)
        | omega)
    · subst h₂
      obtain rfl : k = k' := Fin.ext (by omega)
      exact ⟨rfl, rfl⟩
    · subst h₂
      obtain rfl : p = p' := finProdFinEquiv.injective (Fin.ext (by omega))
      exact ⟨rfl, rfl⟩

end Sched

/-! ### Phase errors of waits -/

section Merge

variable {L Q : Type} [Fintype L]

open Classical in
/-- The last location on the qubit `q` before the step `σ`, with the place of `q` in it. -/
noncomputable def lastOp (s : L → Bool → Option Q) (τ : L → ℕ) (q : Q) (σ : ℕ) :
    Option (L × Bool) :=
  (({x | s x.1 x.2 = some q ∧ τ x.1 < σ} : Finset (L × Bool)).toList).argmax fun x => τ x.1

variable {W : Type} [Fintype W] [DecidableEq L]

/-- **The phase faults of a gadget with its waits**: the phase error of the wait `w` is added to
that of the location `att w`, on the qubit of `w`, or has no effect if `att w = none`. -/
def merge (att : W → Option (L × Bool)) (ρ : L ⊕ W → Pat) (l : L) : Pat :=
  ρ (.inl l) + (∑ w, if att w = some (l, false) then (ρ (.inr w)).1 else 0,
    ∑ w, if att w = some (l, true) then (ρ (.inr w)).1 else 0)

/-- **Waits do not add faults**: the merged realization has at most as many faulty locations. -/
theorem count_merge_le (att : W → Option (L × Bool)) (ρ : L ⊕ W → Pat) :
    count (merge att ρ) ≤ count ρ := by
  classical
  have key : ∀ l, merge att ρ l ≠ 0 →
      ∃ x, ρ x ≠ 0 ∧ Sum.elim some (fun w => (att w).map Prod.fst) x = some l := by
    intro l hl
    by_contra hn
    simp only [not_exists, not_and'] at hn
    have h0 : ρ (.inl l) = 0 := not_not.1 (hn (.inl l) rfl)
    have hw : ∀ b w, (if att w = some (l, b) then (ρ (.inr w)).1 else 0) = 0 := fun b w => by
      split_ifs with h
      · rw [not_not.1 (hn (.inr w) (by simp [h]))]
        rfl
      · rfl
    exact hl (by simp [merge, h0, hw])
  choose! f hf hf' using key
  refine card_le_card_of_injOn f (fun l hl => ?_) fun l hl l' hl' he => ?_
  · simpa using hf l (by simpa using hl)
  · have h1 := hf' l (by simpa using hl)
    have h2 := hf' l' (by simpa using hl')
    rw [he, h2] at h1
    exact (Option.some.inj h1).symm

end Merge

/-! ### Extended rectangles with their waits -/

namespace ExRec

variable (E : ExRec) {Q : Type}

/-- The wait locations of a schedule: the qubits and steps at which no location acts. -/
def IsWait (s : E.Loc → Bool → Option Q) (τ : E.Loc → ℕ) {D : ℕ} (w : Q × Fin D) : Prop :=
  ∀ l b, s l b = some w.1 → τ l ≠ w.2

noncomputable instance [Finite Q] (s : E.Loc → Bool → Option Q) (τ : E.Loc → ℕ) (D : ℕ) :
    Fintype {w : Q × Fin D // E.IsWait s τ w} := Fintype.ofFinite _

open Classical in
/-- **An extended rectangle with its wait locations** (Gottesman, Definition 10.1): in a schedule
`s`, `τ` of `D` steps, every qubit not acted on in a step waits. The phase error of a wait is one
left by the last location on its qubit, unless that is a measurement (`meas`). -/
noncomputable def withWaits [Finite Q] (s : E.Loc → Bool → Option Q) (τ : E.Loc → ℕ)
    (D : ℕ) (meas : E.Loc → Bool) : ExRec where
  Loc := E.Loc ⊕ {w : Q × Fin D // E.IsWait s τ w}
  fintype := inferInstance
  decEq := inferInstance
  Good ρ := E.Good
    (merge (fun w => (lastOp s τ w.val.1 w.val.2).filter fun x => !meas x.1) ρ)

variable {E}

/-- **With its waits an extended rectangle tolerates as many phase faults as without.** -/
theorem IsFT.withWaits [Finite Q] {t : ℕ} (h : E.IsFT t) (s : E.Loc → Bool → Option Q)
    (τ : E.Loc → ℕ) (D : ℕ) (meas : E.Loc → Bool) : (E.withWaits s τ D meas).IsFT t :=
  fun ρ hρ => h _ ((count_merge_le _ ρ).trans hρ)

/-- **The number of locations with waits** is at most the number of qubits times the number of
steps. -/
theorem card_withWaits_le [Fintype Q] {s : E.Loc → Bool → Option Q} {τ : E.Loc → ℕ} {D : ℕ}
    (h : IsSched s τ D) (meas : E.Loc → Bool) :
    Fintype.card (E.withWaits s τ D meas).Loc ≤ Fintype.card Q * D := by
  classical
  rw [show Fintype.card Q * D = Fintype.card (Q × Fin D) by simp]
  refine Fintype.card_le_of_injective (Sum.elim
    (fun l => ((s l false).get (h.isSome l), ⟨τ l, h.lt l⟩)) Subtype.val) ?_
  rintro (l | w) (l' | w') he <;> simp only [Sum.elim_inl, Sum.elim_inr] at he
  · obtain ⟨h1, h2⟩ := Prod.mk.inj he
    have h3 : s l' false = some ((s l false).get (h.isSome l)) := by rw [h1]; simp
    rw [(h.inj (Option.some_get _).symm h3 (congrArg Fin.val h2)).1]
  · exact absurd (by rw [← he]) (w'.property l false (by rw [← he]; simp))
  · exact absurd (by rw [he]) (w.property l' false (by rw [he]; simp))
  · rw [Subtype.ext he]

end ExRec

/-! ### The protocol in time steps -/

section Protocol

/-- The qubits of a one-block extended rectangle: two blocks, and the ancilla qubits of the rounds
of Figure 15.8. A block measured out by an error correction is the ancilla block of the next one. -/
abbrev Q1 (t : ℕ) : Type := (Fin 2 × Fin (2 * t + 1)) ⊕ Fin (2 * t + 1)

variable (t : ℕ)

/-- The transversal step on the qubits `e i`. -/
def tvSlot {n : ℕ} {Q : Type} (e : Fin n → Q) (i : Fin n) (b : Bool) : Option Q :=
  if b then none else some (e i)

/-- The two blocks exchanged. -/
def swapQ : Q1 t → Q1 t := Sum.map (Prod.map (Equiv.swap 0 1) id) id

/-- Rounds on one block, the block `c`. -/
def oneQ (c : Fin 2) : (Fin 1 × Fin (2 * t + 1)) ⊕ Fin (2 * t + 1) → Q1 t :=
  Sum.map (Prod.map (fun _ => c) id) id

/-- The blocks of the second measurement of Figure 15.9: `A`, `B` and the ancilla block `1`. -/
def threeQ : (Fin 3 × Fin (2 * t + 1)) ⊕ Fin (2 * t + 1) → Fin 2 × Q1 t
  | .inl (b, i) => (![0, 1, 0] b, .inl (![1, 1, 0] b, i))
  | .inr k => (0, .inr k)

theorem swapQ_injective : Function.Injective (swapQ t) :=
  Sum.map_injective.2 ⟨(Equiv.swap (0 : Fin 2) 1).injective.prodMap Function.injective_id,
    Function.injective_id⟩

theorem oneQ_injective (c : Fin 2) : Function.Injective (oneQ t c) :=
  Sum.map_injective.2 ⟨(Function.injective_of_subsingleton _).prodMap Function.injective_id,
    Function.injective_id⟩

theorem threeQ_injective : Function.Injective (threeQ t) := by
  rintro (⟨b, i⟩ | k) (⟨b', i'⟩ | k') h <;>
    simp only [threeQ, Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, and_false,
      true_and] at h
  · obtain ⟨h1, h2, rfl⟩ := h
    have : b = b' := by revert b b'; decide
    rw [this]
  · rw [h]

/-- The measurements among the rounds. -/
def roundMeas {β : Type} {n t : ℕ} : MeasLoc β n t → Bool
  | (_, .inr (.inr ())) => true
  | _ => false

/-! #### Error correction -/

/-- The qubits of the error correction from the block `0` to the block `1`. -/
def ecSlot : ECLoc t → Bool → Option (Q1 t) :=
  Sum.elim (tvSlot fun i => .inl (1, i)) (Sum.elim roundSlot (tvSlot fun i => .inl (0, i)))

/-- The number of steps of the rounds on `m` blocks. -/
abbrev rD (m : ℕ) : ℕ := m * (2 * t + 1) + 2 * t + 2

/-- The times of the error correction. -/
def ecTime : ECLoc t → ℕ :=
  Sum.elim (fun _ => 0) fun l => 1 + Sum.elim roundTime (fun _ => rD t 2 + 0) l

/-- The number of steps of the error correction, `3 n + 3`. -/
abbrev ecD : ℕ := 1 + (rD t 2 + 1)

/-- The measurements of the error correction. -/
def ecMeas : ECLoc t → Bool := Sum.elim (fun _ => false) (Sum.elim roundMeas fun _ => true)

theorem isSched_ec : IsSched (ecSlot t) (ecTime t) (ecD t) :=
  (isSched_transversal fun i j h => by simpa using h).seq
    ((isSched_rounds 2 _ t).seq (isSched_transversal fun i j h => by simpa using h))

/-! #### The six extended rectangles -/

/-- The memory extended rectangle in `6 n + 6` steps. -/
noncomputable def memW : ExRec :=
  (ExRec.mem t).withWaits (Q := Q1 t)
    (Sum.elim (ecSlot t) fun l b => (ecSlot t l b).map (swapQ t))
    (Sum.elim (ecTime t) fun l => ecD t + ecTime t l) (ecD t + ecD t)
    (Sum.elim (ecMeas t) (ecMeas t))

/-- Logical `|0⟩` and an error correction in `3 n + 4` steps. -/
noncomputable def prepZeroW : ExRec :=
  (ExRec.prepZero t).withWaits (Q := Q1 t)
    (Sum.elim (tvSlot fun i => .inl (0, i)) (ecSlot t))
    (Sum.elim (fun _ => 0) fun l => 1 + ecTime t l) (1 + ecD t)
    (Sum.elim (fun _ => false) (ecMeas t))

/-- Logical `|+⟩` and an error correction in `5 n + 5` steps. -/
noncomputable def prepPlusW : ExRec :=
  (ExRec.prepPlus t).withWaits (Q := Q1 t)
    (Sum.elim (Sum.elim (tvSlot fun i => .inl (0, i)) fun l b => (roundSlot l b).map (oneQ t 0))
      (ecSlot t))
    (Sum.elim (Sum.elim (fun _ => 0) fun l => 1 + roundTime l) fun l => 1 + rD t 1 + ecTime t l)
    (1 + rD t 1 + ecD t)
    (Sum.elim (Sum.elim (fun _ => false) roundMeas) (ecMeas t))

/-- An error correction and the logical `Z̄` measurement in `3 n + 4` steps. -/
noncomputable def measZW : ExRec :=
  (ExRec.measZ t).withWaits (Q := Q1 t)
    (Sum.elim (ecSlot t) (tvSlot fun i => .inl (1, i)))
    (Sum.elim (ecTime t) fun _ => ecD t + 0) (ecD t + 1)
    (Sum.elim (ecMeas t) fun _ => true)

/-- An error correction, the logical `X̄` measurement and an error correction in `8 n + 7`
steps. -/
noncomputable def measXW : ExRec :=
  (ExRec.measX t).withWaits (Q := Q1 t)
    (Sum.elim (ecSlot t) (Sum.elim (fun l b => (roundSlot l b).map (oneQ t 1))
      fun l b => (ecSlot t l b).map (swapQ t)))
    (Sum.elim (ecTime t) fun l => ecD t + Sum.elim roundTime (fun l => rD t 1 + ecTime t l) l)
    (ecD t + (rD t 1 + ecD t))
    (Sum.elim (ecMeas t) (Sum.elim roundMeas (ecMeas t)))

/-- The qubits of the transversal `CNOT` between the output blocks of the leading error
corrections. -/
def cnotSlot (i : Fin (2 * t + 1)) (b : Bool) : Option (Fin 2 × Q1 t) :=
  some (if b then 1 else 0, .inl (1, i))

/-- The transversal logical `CNOT` between error corrections in `6 n + 7` steps. -/
noncomputable def cnotW : ExRec :=
  (ExRec.cnot t).withWaits (Q := Fin 2 × Q1 t)
    (Sum.elim (fun x b => (ecSlot t x.2 b).map (Prod.mk x.1)) (Sum.elim (cnotSlot t)
      fun x b => (ecSlot t x.2 b).map fun q => (x.1, swapQ t q)))
    (Sum.elim (fun x => ecTime t x.2) fun l => ecD t +
      Sum.elim (fun _ => 0) (fun x => 1 + ecTime t x.2) l)
    (ecD t + (1 + ecD t))
    (Sum.elim (fun x => ecMeas t x.2) (Sum.elim (fun _ => false) fun x => ecMeas t x.2))

/-- The qubits of the encoded Figure 15.9: the data blocks `A`, `B` are the blocks `1` of the two
halves of the register, the ancilla blocks `1`, `2` their blocks `0`. -/
def mcSlot : MCLoc t → Bool → Option (Fin 2 × Q1 t) :=
  Sum.elim (tvSlot fun i => (0, .inl (0, i))) <| Sum.elim (tvSlot fun i => (1, .inl (0, i))) <|
    Sum.elim (fun l b => (roundSlot l b).map fun q => (1, swapQ t q)) <|
      Sum.elim (fun l b => (roundSlot l b).map (threeQ t)) <|
        Sum.elim (tvSlot fun i => (0, .inl (1, i))) (tvSlot fun i => (1, .inl (1, i)))

/-- The times of the encoded Figure 15.9. -/
def mcTime : MCLoc t → ℕ :=
  Sum.elim (fun _ => 0) fun l => 1 + Sum.elim (fun _ => 0) (fun l => 1 + Sum.elim roundTime
    (fun l => rD t 2 + Sum.elim roundTime (fun l => rD t 3 + Sum.elim (fun _ => 0)
      (fun _ => 1 + 0) l) l) l) l

/-- The number of steps of the encoded Figure 15.9. -/
abbrev mcD : ℕ := 1 + (1 + (rD t 2 + (rD t 3 + (1 + 1))))

/-- The measurements of the encoded Figure 15.9. -/
def mcMeas : MCLoc t → Bool :=
  Sum.elim (fun _ => false) <| Sum.elim (fun _ => false) <| Sum.elim roundMeas <|
    Sum.elim roundMeas <| Sum.elim (fun _ => true) fun _ => true

/-- The measurement-based logical `CNOT` of Figure 15.9 between error corrections in
`13 n + 12` steps. -/
noncomputable def measCnotW : ExRec :=
  (ExRec.measCnot t).withWaits (Q := Fin 2 × Q1 t)
    (Sum.elim (fun x b => (ecSlot t x.2 b).map (Prod.mk x.1)) (Sum.elim (mcSlot t)
      fun x b => (ecSlot t x.2 b).map (Prod.mk x.1)))
    (Sum.elim (fun x => ecTime t x.2) fun l => ecD t +
      Sum.elim (mcTime t) (fun x => mcD t + ecTime t x.2) l)
    (ecD t + (mcD t + ecD t))
    (Sum.elim (fun x => ecMeas t x.2) (Sum.elim (mcMeas t) fun x => ecMeas t x.2))

/-- The extended rectangles of the protocol with their wait locations. -/
noncomputable def waitGateSet (bp : Bool) (t : ℕ) : List ExRec :=
  [memW t, prepZeroW t, prepPlusW t, measZW t, measXW t, if bp then cnotW t else measCnotW t]

/-- **Every extended rectangle of the phase-code protocol, wait locations included, is correct
when it has at most `t` phase faults** (Gottesman, Section 15.7.2). -/
theorem isFT_of_mem_waitGateSet {bp : Bool} {t : ℕ} {E : ExRec} (hE : E ∈ waitGateSet bp t) :
    E.IsFT t := by
  simp only [waitGateSet, List.mem_cons, List.not_mem_nil, or_false] at hE
  rcases hE with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (ExRec.isFT_mem t).withWaits _ _ _ _
  · exact (ExRec.isFT_prepZero t).withWaits _ _ _ _
  · exact (ExRec.isFT_prepPlus t).withWaits _ _ _ _
  · exact (ExRec.isFT_measZ t).withWaits _ _ _ _
  · exact (ExRec.isFT_measX t).withWaits _ _ _ _
  · cases bp
    · exact (ExRec.isFT_measCnot t).withWaits _ _ _ _
    · exact (ExRec.isFT_cnot t).withWaits _ _ _ _

/-- **The size of the largest extended rectangle with its waits**, for `n = 2 t + 1`:
`6 n (6 n + 7)` with a bias-preserving `CNOT`, `6 n (13 n + 12)` without. -/
def waitSize (bp : Bool) (t : ℕ) : ℕ :=
  6 * (2 * t + 1) * if bp then 6 * (2 * t + 1) + 7 else 13 * (2 * t + 1) + 12

theorem isSched_mc : IsSched (mcSlot t) (mcTime t) (mcD t) :=
  (isSched_transversal fun i j h => by simpa using h).seq <|
    (isSched_transversal fun i j h => by simpa using h).seq <|
      ((isSched_rounds 2 _ t).map ((Prod.mk_right_injective _).comp (swapQ_injective t))).seq <|
        ((isSched_rounds 3 _ t).map (threeQ_injective t)).seq <|
          (isSched_transversal fun i j h => by simpa using h).seq
            (isSched_transversal fun i j h => by simpa using h)

theorem isSched_cnot : IsSched (cnotSlot t) (fun _ => 0) 1 where
  lt _ := Nat.one_pos
  isSome _ := rfl
  inj {l b l' b' q} h₁ h₂ _ := by
    have h := h₁.trans h₂.symm
    simp only [cnotSlot, Option.some.injEq, Prod.mk.injEq, Sum.inl.injEq, true_and] at h
    refine ⟨h.2, ?_⟩
    cases b <;> cases b' <;> simp_all

/-- **The number of locations with waits** of the extended rectangles of the protocol. -/
theorem card_le_waitSize {bp : Bool} {t : ℕ} {E : ExRec} (hE : E ∈ waitGateSet bp t) :
    Fintype.card E.Loc ≤ waitSize bp t := by
  have hec := isSched_ec t
  have hsw := hec.map (swapQ_injective t)
  have hpar := hec.par (e := fun c (q : Q1 t) => (c, q)) fun _ _ _ _ h => Prod.mk.inj h
  have hsz : ∀ {m c : ℕ}, c ≤ 3 * (2 * t + 1) * (8 * (2 * t + 1) + 7) → m ≤ c →
      m ≤ waitSize bp t := fun {m c} h h' => by
    refine h'.trans (h.trans ?_)
    unfold waitSize
    cases bp <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> ring_nf <;> omega
  have hQ : Fintype.card (Q1 t) = 3 * (2 * t + 1) := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    ring
  simp only [waitGateSet, List.mem_cons, List.not_mem_nil, or_false] at hE
  rcases hE with rfl | rfl | rfl | rfl | rfl | rfl
  · refine hsz ?_ (ExRec.card_withWaits_le (hec.seq hsw) _)
    rw [hQ]
    exact Nat.mul_le_mul_left _ (by simp only [ecD, rD]; omega)
  · refine hsz ?_ (ExRec.card_withWaits_le
      ((isSched_transversal fun i j h => by simpa using h).seq hec) _)
    rw [hQ]
    exact Nat.mul_le_mul_left _ (by simp only [ecD, rD]; omega)
  · refine hsz ?_ (ExRec.card_withWaits_le
      (((isSched_transversal fun i j h => by simpa using h).seq
        ((isSched_rounds 1 _ t).map (oneQ_injective t 0))).seq hec) _)
    rw [hQ]
    exact Nat.mul_le_mul_left _ (by simp only [ecD, rD]; omega)
  · refine hsz ?_ (ExRec.card_withWaits_le
      (hec.seq (isSched_transversal fun i j h => by simpa using h)) _)
    rw [hQ]
    exact Nat.mul_le_mul_left _ (by simp only [ecD, rD]; omega)
  · refine hsz ?_ (ExRec.card_withWaits_le
      (hec.seq (((isSched_rounds 1 _ t).map (oneQ_injective t 1)).seq hsw)) _)
    rw [hQ]
    exact Nat.mul_le_mul_left _ (by simp only [ecD, rD]; omega)
  · cases bp
    · refine (ExRec.card_withWaits_le (hpar.seq ((isSched_mc t).seq hpar)) _).trans ?_
      rw [Fintype.card_prod, hQ, Fintype.card_fin, waitSize]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact Nat.mul_le_mul (by omega) (by simp only [ecD, mcD, rD]; omega)
    · refine (ExRec.card_withWaits_le (hpar.seq ((isSched_cnot t).seq (hec.par
        (e := fun c (q : Q1 t) => (c, swapQ t q)) fun _ _ _ _ h =>
          ⟨(Prod.mk.inj h).1, swapQ_injective t (Prod.mk.inj h).2⟩))) _).trans ?_
      rw [Fintype.card_prod, hQ, Fintype.card_fin, waitSize]
      simp only [↓reduceIte]
      exact Nat.mul_le_mul (by omega) (by simp only [ecD, rD]; omega)

/-- **The threshold region with wait locations** (Gottesman, Section 15.7.2, p. 304: "there is a
threshold surface in the space of phase and non-phase error rates"): for some `t`, the extended
rectangles of the phase code of length `2 t + 1`, waits included, are bad with probability below
the threshold `p_T` of the outer code. -/
def InWaitRegion (bp : Bool) (pT pZ pX : ℝ) : Prop :=
  ∃ t, failBound (waitSize bp t) t pZ pX < pT

/-- **The threshold surface of the phase-code protocol with wait locations.** For `(p_Z, p_X)` in
the region there is a length `2 t + 1` of the phase code such that, under any local stochastic
noise with rates `p_Z` for phase faults and `p_X` for other faults on all locations, preparations,
gates, measurements and waits, each extended rectangle is bad with probability less than `p_T`. -/
theorem sum_isBad_lt_of_waits {bp : Bool} {pT pZ pX : ℝ}
    (h : InWaitRegion bp pT pZ pX) (hZ : 0 ≤ pZ) (hX : 0 ≤ pX) :
    ∃ t, ∀ E ∈ waitGateSet bp t, E.IsFT t ∧
      ∀ w : Finset (E.Loc ⊕ E.Loc) → ℝ, IsLocalStochastic w (biasedRate pZ pX) →
        ∀ [DecidablePred (IsBad E.Good)], ∑ Φ with IsBad E.Good Φ, w Φ < pT := by
  obtain ⟨t, ht⟩ := h
  refine ⟨t, fun E hE => ⟨isFT_of_mem_waitGateSet hE, fun w hw _ => ?_⟩⟩
  exact ((sum_isBad_le hw hZ hX (isFT_of_mem_waitGateSet hE)).trans
    (failBound_mono (card_le_waitSize hE) hZ hX)).trans_lt ht

/-- **For every `t` the region contains a rectangle**: if `C(A, t + 1) p₀^{t+1} < p_T` with
`A = waitSize bp t`, then for a positive `δ` all rates `p_Z ≤ p₀` and `p_X < δ` are in it. -/
theorem exists_pos_inWaitRegion {bp : Bool} {pT p₀ : ℝ} {t : ℕ}
    (h : ((waitSize bp t).choose (t + 1) : ℝ) * p₀ ^ (t + 1) < pT) :
    ∃ δ > 0, ∀ pZ pX, 0 ≤ pZ → pZ ≤ p₀ → pX < δ → InWaitRegion bp pT pZ pX := by
  set A : ℝ := (waitSize bp t : ℝ)
  set g := pT - ((waitSize bp t).choose (t + 1) : ℝ) * p₀ ^ (t + 1) with hgdef
  have hg : 0 < g := sub_pos.2 h
  have hA : 0 ≤ A := Nat.cast_nonneg _
  refine ⟨g / (A + 1), div_pos hg (by linarith), fun pZ pX h0 hZ hpX => ⟨t, ?_⟩⟩
  have h1 : A * pX ≤ A * (g / (A + 1)) := mul_le_mul_of_nonneg_left hpX.le hA
  have h2 : A * (g / (A + 1)) < g := by
    rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
    nlinarith
  have h3 : ((waitSize bp t).choose (t + 1) : ℝ) * pZ ^ (t + 1) ≤
      ((waitSize bp t).choose (t + 1) : ℝ) * p₀ ^ (t + 1) := by gcongr
  unfold failBound
  linarith

end Protocol

end PhaseCodeThreshold
