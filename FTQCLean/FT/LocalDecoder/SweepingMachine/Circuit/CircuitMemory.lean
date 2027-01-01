/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalDecoder.SweepingMachine.Circuit.CircuitFrame

/-!
# A translation-invariant memory for the toric code with faulty gates

The locations of the circuit of `CircuitFrame.lean` are the preparations and measurements of the
ancillas, the CNOT gates, and the data qubits waiting during preparation and measurement (`Op`,
`Loc`). A fault at a location inserts arbitrary Pauli errors on the qubits of the location, after
it, or flips the outcome (`Compat`).

* `cause`: every equivalent fault of the phenomenological model is touched by a faulty location; a
  location touches at most `8` of them (`card_touch_le`), and at most `144` locations touch a given
  one (`card_touching_le`). So local stochastic noise of rate `p` on the locations becomes
  local stochastic noise of rate `r` if `144 p ≤ r^8`.
* `swap`: the circuit is dual to itself: errors of the second type see the same circuit, with stars
  and faces exchanged (`dual_faceEdge`, `dual_starEdge`).
* `circuit_invariant_memory`: for every `L ≥ 5000` there is one `InvariantMachine` with at most
  `2 (log₂ L)²` bits for every site, such that for every number `T` of rounds and all local
  stochastic noise of rate `exp(-A)`, `A ≥ 828`, on the locations of the circuit, two copies of the
  machine, one for each type of errors, fail with probability at most
  `2 (T+1) L² exp(-A L^(1/7) / 63)`.

## Limits

Errors are followed as Pauli frames; `HilbertMemory.lean` has the result for the physical circuit
on Hilbert space. After `T` noisy rounds the outcomes are correct. The processors of the decoder
have no faults. The rate `exp(-828)` is only a proof that there is a threshold; the numbers `8` and
`144` are crude.
-/

open Finset Peeling UnionFind

namespace LocalDecoder.Sweep.Circuit

open Torus Memory Memory.Invariant

variable {L T : ℕ}

/-- The operations at a site in one round. Idle qubits are the edges `(x, i)` during preparation
(`false`) and measurement (`true`). -/
inductive Op
  | starPrep | starMeas | facePrep | faceMeas
  | starGate (k : Fin 4) | faceGate (k : Fin 4)
  | idle (i : Fin 2) (b : Bool)
  deriving DecidableEq, Fintype

theorem card_op : Fintype.card Op = 16 := by decide

/-- The locations: a round, a site, and an operation. -/
abbrev Loc (L T : ℕ) : Type := Fin T × Site 2 L × Op

/-- The location may insert an error on the data qubit `q` at the step `k` of the round `s`. -/
def MayData (l : Loc L T) (s k : ℕ) (q : Qubit L) : Prop :=
  (l.1 : ℕ) = s ∧ match l.2.2 with
    | .starGate j => k = j + 1 ∧ q = starEdge j l.2.1
    | .faceGate j => k = j + 1 ∧ q = faceEdge j l.2.1
    | .idle i b => k = (if b then 4 else 0) ∧ q = (l.2.1, i)
    | _ => False

/-- The location may insert an error on the ancilla of the face `y` before the layer `k`. -/
def MayFace (l : Loc L T) (s k : ℕ) (y : Site 2 L) : Prop :=
  (l.1 : ℕ) = s ∧ y = l.2.1 ∧ match l.2.2 with
    | .facePrep => k = 0
    | .faceGate j => k = j + 1
    | _ => False

/-- The location may flip the outcome of the star `x`. -/
def MayStar (l : Loc L T) (s : ℕ) (x : Site 2 L) : Prop :=
  (l.1 : ℕ) = s ∧ x = l.2.1 ∧ match l.2.2 with
    | .starPrep => True
    | .starMeas => True
    | .starGate _ => True
    | _ => False

/-- **The errors come from faulty locations.** Errors in rounds from `T` on are not excluded, but
have no influence. -/
structure Compat (Φ : Finset (Loc L T)) (E : Errors L) : Prop where
  data : ∀ s < T, ∀ k ≤ 4, ∀ q, E.data s k q = 1 → ∃ l ∈ Φ, MayData l s k q
  face : ∀ s < T, ∀ k < 4, ∀ y, E.face s k y = 1 → ∃ l ∈ Φ, MayFace l s k y
  star : ∀ s < T, ∀ x, E.star s x = 1 → ∃ l ∈ Φ, MayStar l s x

/-! ### What a location touches -/

/-- What an error on a data qubit in the round `s` touches. -/
def dataTouch (s : Fin T) (q : Qubit L) : Finset (Fault 2 L T) :=
  {.inl (q, s.succ), .inr (q.1, s), .inr (q.1 + Pi.single q.2 1, s)}

/-- What an error on the ancilla of a face in the round `s` touches. -/
def faceTouch (s : Fin T) (y : Site 2 L) : Finset (Fault 2 L T) :=
  {.inl ((y + e₁ L, 0), s.succ), .inl ((y, 1), s.succ), .inl ((y + e₀ L, 1), s.succ),
    .inl ((y, 0), s.succ), .inr (y, s), .inr (y + e₀ L, s), .inr (y + e₁ L, s),
    .inr (y + e₀ L + e₁ L, s)}

/-- **What a location touches.** -/
def touch (l : Loc L T) : Finset (Fault 2 L T) :=
  match l.2.2 with
  | .starPrep => {.inr (l.2.1, l.1)}
  | .starMeas => {.inr (l.2.1, l.1)}
  | .facePrep => faceTouch l.1 l.2.1
  | .faceMeas => ∅
  | .starGate j => insert (.inr (l.2.1, l.1)) (dataTouch l.1 (starEdge j l.2.1))
  | .faceGate _ => faceTouch l.1 l.2.1
  | .idle i _ => dataTouch l.1 (l.2.1, i)

theorem card_dataTouch_le (s : Fin T) (q : Qubit L) : #(dataTouch s q) ≤ 3 := card_le_three

theorem card_faceTouch_le (s : Fin T) (y : Site 2 L) : #(faceTouch s y) ≤ 8 := by
  unfold faceTouch
  iterate 7 refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
  exact (card_singleton _).le

/-- A location touches at most eight faults. -/
theorem card_touch_le (l : Loc L T) : #(touch l) ≤ 8 := by
  obtain ⟨s, x, op⟩ := l
  cases op with
  | starPrep => exact (card_singleton _).le.trans (by norm_num)
  | starMeas => exact (card_singleton _).le.trans (by norm_num)
  | facePrep => exact card_faceTouch_le _ _
  | faceMeas => exact Nat.zero_le _
  | starGate j =>
    refine (card_insert_le _ _).trans ?_
    have := card_dataTouch_le s (starEdge j x)
    change #(dataTouch s (starEdge j x)) + 1 ≤ 8
    omega
  | faceGate j => exact card_faceTouch_le _ _
  | idle i b => exact (card_dataTouch_le _ _).trans (by norm_num)

/-- The edges of a face are touched by it. -/
theorem faceEdge_mem_touch (s : Fin T) (k : Fin 4) (y : Site 2 L) :
    .inl (faceEdge k y, s.succ) ∈ faceTouch s y := by
  fin_cases k <;> simp [faceTouch, faceEdge]

/-- The stars next to a face are touched by it. -/
theorem star_mem_touch (s : Fin T) {k k' : Fin 4} {x y : Site 2 L}
    (h : starEdge k x = faceEdge k' y) : .inr (x, s) ∈ faceTouch s y := by
  have hc : y + e₁ L + Pi.single 0 1 = y + e₀ L + e₁ L := add_right_comm y (e₁ L) (e₀ L)
  rcases star_of_edge h with rfl | rfl <;> fin_cases k' <;> simp [faceTouch, faceEdge, hc]

theorem touch_of_mayData {l : Loc L T} {s : Fin T} {k : ℕ} {q : Qubit L}
    (h : MayData l s k q) : .inl (q, s.succ) ∈ touch l ∧
      ∀ j x, starEdge j x = q → .inr (x, s) ∈ touch l := by
  obtain ⟨s', y, op⟩ := l
  obtain ⟨h1, h2⟩ := h
  obtain rfl : s' = s := Fin.ext h1
  have hd : ∀ q : Qubit L, ∀ j x, starEdge j x = q → .inr (x, s') ∈ dataTouch s' q := by
    intro q j x hx
    unfold dataTouch
    rcases star_of_edge hx with rfl | rfl <;> simp
  cases op with
  | starPrep => exact absurd h2 not_false
  | starMeas => exact absurd h2 not_false
  | facePrep => exact absurd h2 not_false
  | faceMeas => exact absurd h2 not_false
  | starGate j =>
    obtain ⟨-, rfl⟩ := h2
    exact ⟨mem_insert_of_mem (mem_insert_self _ _), fun j x hx =>
      mem_insert_of_mem (hd _ j x hx)⟩
  | faceGate j =>
    obtain ⟨-, rfl⟩ := h2
    exact ⟨faceEdge_mem_touch _ _ _, fun j x hx => star_mem_touch _ hx⟩
  | idle i b =>
    obtain ⟨-, rfl⟩ := h2
    exact ⟨mem_insert_self _ _, hd _⟩

theorem touch_of_mayFace {l : Loc L T} {s : Fin T} {k : ℕ} {y : Site 2 L}
    (h : MayFace l s k y) : touch l = faceTouch s y := by
  obtain ⟨s', y', op⟩ := l
  obtain ⟨h1, h2, h3⟩ := h
  obtain rfl : s' = s := Fin.ext h1
  obtain rfl : y = y' := h2
  cases op with
  | facePrep => rfl
  | faceGate j => rfl
  | starPrep => exact absurd h3 not_false
  | starMeas => exact absurd h3 not_false
  | faceMeas => exact absurd h3 not_false
  | starGate j => exact absurd h3 not_false
  | idle i b => exact absurd h3 not_false

theorem touch_of_mayStar {l : Loc L T} {s : Fin T} {x : Site 2 L} (h : MayStar l s x) :
    .inr (x, s) ∈ touch l := by
  obtain ⟨s', y, op⟩ := l
  obtain ⟨h1, h2, h3⟩ := h
  obtain rfl : s' = s := Fin.ext h1
  obtain rfl : x = y := h2
  cases op with
  | starPrep => exact mem_singleton_self _
  | starMeas => exact mem_singleton_self _
  | starGate j => exact mem_insert_self _ _
  | facePrep => exact absurd h3 not_false
  | faceMeas => exact absurd h3 not_false
  | faceGate j => exact absurd h3 not_false
  | idle i b => exact absurd h3 not_false

/-- **Every equivalent fault is touched by a faulty location.** -/
theorem cause [NeZero L] {Φ : Finset (Loc L T)} {E : Errors L} (hE : Compat Φ E)
    {f : Fault 2 L T} (hf : phen E T f = 1) : ∃ l ∈ Φ, f ∈ touch l := by
  rcases f with ⟨q, s⟩ | ⟨x, s⟩
  · obtain ⟨s', hs, hu⟩ := phen_data hf
    have hs' : s' < T := by have := s.isLt; omega
    have hsucc : s = (⟨s', hs'⟩ : Fin T).succ := Fin.ext hs.symm
    rcases exists_of_touched hu with ⟨k, hk, h⟩ | ⟨k, y, hy, j, hj, h⟩
    · obtain ⟨l, hl, h1⟩ := hE.data s' hs' k hk q h
      exact ⟨l, hl, hsucc ▸ (touch_of_mayData (s := ⟨s', hs'⟩) h1).1⟩
    · obtain ⟨l, hl, h1⟩ := hE.face s' hs' j hj y h
      refine ⟨l, hl, ?_⟩
      rw [touch_of_mayFace (s := ⟨s', hs'⟩) h1, hsucc, ← hy]
      exact faceEdge_mem_touch _ _ _
  · rcases phen_outcome hf with h | ⟨k, hu⟩
    · obtain ⟨l, hl, h1⟩ := hE.star s s.isLt x h
      exact ⟨l, hl, touch_of_mayStar h1⟩
    · rcases exists_of_touched hu with ⟨k', hk, h⟩ | ⟨k', y, hy, j, hj, h⟩
      · obtain ⟨l, hl, h1⟩ := hE.data s s.isLt k' hk _ h
        exact ⟨l, hl, (touch_of_mayData h1).2 k x rfl⟩
      · obtain ⟨l, hl, h1⟩ := hE.face s s.isLt j hj y h
        refine ⟨l, hl, ?_⟩
        rw [touch_of_mayFace h1]
        exact star_mem_touch _ hy.symm

/-! ### The number of locations that touch a fault -/

/-- The site of a fault. -/
def siteOf : Fault 2 L T → Site 2 L
  | .inl (q, _) => q.1
  | .inr (x, _) => x

/-- The offsets `-1, 0, 1`. -/
def offset (L : ℕ) (a : Fin 3 × Fin 3) : Site 2 L :=
  ![(((a.1 : ℕ) : ZMod L) - 1), (((a.2 : ℕ) : ZMod L) - 1)]

/-- The round of the location is determined by the fault. -/
def roundOf : Fault 2 L T → ℕ
  | .inl (_, s) => s - 1
  | .inr (_, s) => s

theorem round_of_touch {l : Loc L T} {f : Fault 2 L T} (h : f ∈ touch l) :
    (l.1 : ℕ) = roundOf f := by
  have hd : ∀ (s : Fin T) (q : Qubit L), f ∈ dataTouch s q → (s : ℕ) = roundOf f := by
    intro s q h
    simp only [dataTouch, mem_insert, mem_singleton] at h
    rcases h with rfl | rfl | rfl <;> simp [roundOf]
  have hy : ∀ (s : Fin T) (y : Site 2 L), f ∈ faceTouch s y → (s : ℕ) = roundOf f := by
    intro s y h
    simp only [faceTouch, mem_insert, mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [roundOf]
  obtain ⟨s, x, op⟩ := l
  cases op with
  | starPrep => rw [mem_singleton.1 h]; rfl
  | starMeas => rw [mem_singleton.1 h]; rfl
  | facePrep => exact hy _ _ h
  | faceMeas => exact absurd h (notMem_empty _)
  | starGate j =>
    rcases mem_insert.1 h with rfl | h
    · rfl
    · exact hd _ _ h
  | faceGate j => exact hy _ _ h
  | idle i b => exact hd _ _ h

theorem exists_offset {x y : Site 2 L} {a b : ℤ} (ha : -1 ≤ a ∧ a ≤ 1) (hb : -1 ≤ b ∧ b ≤ 1)
    (h0 : x 0 = y 0 + a) (h1 : x 1 = y 1 + b) : ∃ o, x = y + offset L o := by
  refine ⟨(⟨(a + 1).toNat, by omega⟩, ⟨(b + 1).toNat, by omega⟩), funext fun i => ?_⟩
  have key : ∀ c : ℤ, -1 ≤ c → (((c + 1).toNat : ℕ) : ZMod L) - 1 = c := by
    intro c hc
    have h5 : (((c + 1).toNat : ℕ) : ℤ) = c + 1 := Int.toNat_of_nonneg (by omega)
    have h6 := congrArg (Int.cast : ℤ → ZMod L) h5
    rw [Int.cast_natCast] at h6
    rw [h6]; push_cast; ring
  fin_cases i
  · change x 0 = y 0 + (((a + 1).toNat : ZMod L) - 1)
    rw [key a ha.1, h0]
  · change x 1 = y 1 + (((b + 1).toNat : ZMod L) - 1)
    rw [key b hb.1, h1]

theorem site_of_touch {l : Loc L T} {f : Fault 2 L T} (h : f ∈ touch l) :
    ∃ o, l.2.1 = siteOf f + offset L o := by
  have hself : ∀ x : Site 2 L, ∃ o, x = x + offset L o := fun x =>
    exists_offset (a := 0) (b := 0) (by norm_num) (by norm_num) (by simp) (by simp)
  have hy : ∀ (s : Fin T) (y : Site 2 L), f ∈ faceTouch s y → ∃ o, y = siteOf f + offset L o := by
    intro s y h
    simp only [faceTouch, mem_insert, mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact exists_offset (a := 0) (b := -1) (by norm_num) (by norm_num) (by simp [siteOf])
        (by simp [siteOf])
    · exact hself y
    · exact exists_offset (a := -1) (b := 0) (by norm_num) (by norm_num) (by simp [siteOf])
        (by simp [siteOf])
    · exact hself y
    · exact hself y
    · exact exists_offset (a := -1) (b := 0) (by norm_num) (by norm_num) (by simp [siteOf])
        (by simp [siteOf])
    · exact exists_offset (a := 0) (b := -1) (by norm_num) (by norm_num) (by simp [siteOf])
        (by simp [siteOf])
    · exact exists_offset (a := -1) (b := -1) (by norm_num) (by norm_num) (by simp [siteOf])
        (by simp [siteOf])
  obtain ⟨s, x, op⟩ := l
  cases op with
  | starPrep => rw [mem_singleton.1 h]; exact hself x
  | starMeas => rw [mem_singleton.1 h]; exact hself x
  | facePrep => exact hy _ _ h
  | faceMeas => exact absurd h (notMem_empty _)
  | starGate j =>
    rcases mem_insert.1 h with rfl | h
    · exact hself x
    · simp only [dataTouch, mem_insert, mem_singleton] at h
      fin_cases j <;> rcases h with rfl | rfl | rfl
      · exact hself x
      · exact hself x
      · exact exists_offset (a := 0) (b := -1) (by norm_num) (by norm_num)
          (by simp [siteOf, starEdge]) (by simp [siteOf, starEdge])
      · exact exists_offset (a := 1) (b := 0) (by norm_num) (by norm_num)
          (by simp [siteOf, starEdge]) (by simp [siteOf, starEdge])
      · exact exists_offset (a := 1) (b := 0) (by norm_num) (by norm_num)
          (by simp [siteOf, starEdge]) (by simp [siteOf, starEdge])
      · exact exists_offset (a := 0) (b := 0) (by norm_num) (by norm_num)
          (by simp [siteOf, starEdge]) (by simp [siteOf, starEdge])
      · exact hself x
      · exact hself x
      · exact exists_offset (a := -1) (b := 0) (by norm_num) (by norm_num)
          (by simp [siteOf, starEdge]) (by simp [siteOf, starEdge])
      · exact exists_offset (a := 0) (b := 1) (by norm_num) (by norm_num)
          (by simp [siteOf, starEdge]) (by simp [siteOf, starEdge])
      · exact exists_offset (a := 0) (b := 1) (by norm_num) (by norm_num)
          (by simp [siteOf, starEdge]) (by simp [siteOf, starEdge])
      · exact exists_offset (a := 0) (b := 0) (by norm_num) (by norm_num)
          (by simp [siteOf, starEdge]) (by simp [siteOf, starEdge])
  | faceGate j => exact hy _ _ h
  | idle i b =>
    simp only [touch, dataTouch, mem_insert, mem_singleton] at h
    rcases h with rfl | rfl | rfl
    · exact hself x
    · exact hself x
    · fin_cases i
      · exact exists_offset (a := -1) (b := 0) (by norm_num) (by norm_num) (by simp [siteOf])
          (by simp [siteOf])
      · exact exists_offset (a := 0) (b := -1) (by norm_num) (by norm_num) (by simp [siteOf])
          (by simp [siteOf])

variable [NeZero L]

/-- At most `144` locations touch a given fault. -/
theorem card_touching_le (f : Fault 2 L T) [DecidablePred fun l : Loc L T => f ∈ touch l] :
    #(univ.filter fun l : Loc L T => f ∈ touch l) ≤ 144 := by
  classical
  have hcard : Fintype.card ((Fin 3 × Fin 3) × Op) = 144 := by
    rw [Fintype.card_prod, card_op]; rfl
  rw [← hcard, ← Finset.card_univ]
  let g : Loc L T → (Fin 3 × Fin 3) × Op := fun l =>
    (if h : ∃ o, l.2.1 = siteOf f + offset L o then h.choose else (0, 0), l.2.2)
  refine card_le_card_of_injOn g (fun _ _ => mem_univ _) fun l hl l' hl' heq => ?_
  have h1 := (mem_filter.1 hl).2
  have h2 := (mem_filter.1 hl').2
  have h3 := site_of_touch h1
  have h4 := site_of_touch h2
  have e1 : (g l).1 = h3.choose := dite_eq_left h3
  have e2 : (g l').1 = h4.choose := dite_eq_left h4
  have h5 : h3.choose = h4.choose := by rw [← e1, ← e2, heq]
  refine Prod.ext (Fin.ext ((round_of_touch h1).trans (round_of_touch h2).symm)) (Prod.ext ?_ ?_)
  · rw [h3.choose_spec, h4.choose_spec, h5]
  · have h6 : (g l).2 = (g l').2 := congrArg Prod.snd heq
    exact h6

/-! ### The memory -/

/-- **The memory with the circuit fails**: `ℓ` rounds after the last noisy round the errors on the
data times all corrections have a syndrome or wind around the torus. -/
def CircuitFails {B : Type} (M : InvariantMachine 2 B) (ℓ T : ℕ) (E : Errors L) : Prop :=
  let total : Qubit L → F2 := fun e =>
    start E T e + ∑ t ∈ range (T + 1 + ℓ), M.out (M.run (circuitOutcome E T) (t + 1) e.1) e.2
  ¬ (relBd ends noOpen total = 0 ∧ total ∈ noWinding 2 L)

theorem circuitFails_iff {B : Type} (M : InvariantMachine 2 B) (ℓ : ℕ) (E : Errors L) :
    CircuitFails M ℓ T E ↔ RunFails M ℓ (phen E T) := by
  unfold CircuitFails RunFails
  rw [accum_phen, outcomes_phen, min_self]

omit [NeZero L] in
/-- The probability of an event for the caused faults, computed on the causes. -/
theorem _root_.sum_eventPathWeight_filter {Ev Loc : Type*} [Fintype Ev] [Fintype Loc]
    [DecidableEq Loc] (supp : Ev → Finset Loc) (w : Finset Ev → ℝ) (P : Finset Loc → Prop)
    [DecidablePred P] [DecidablePred fun ω : Finset Ev => P (ω.biUnion supp)] :
    ∑ Φ with P Φ, eventPathWeight supp w Φ = ∑ ω : Finset Ev with P (ω.biUnion supp), w ω := by
  unfold eventPathWeight
  simp only [sum_filter]
  have h2 : ∀ Φ, (if P Φ then ∑ ω, (if ω.biUnion supp = Φ then w ω else 0) else 0) =
      ∑ ω, if ω.biUnion supp = Φ then
        (if P (ω.biUnion supp) then w ω else 0) else 0 := by
    intro Φ
    by_cases hΦ : P Φ
    · rw [ite_eq_left hΦ]
      refine sum_congr rfl fun ω _ => ?_
      by_cases hf : ω.biUnion supp = Φ
      · rw [ite_eq_left hf, ite_eq_left hf, ite_eq_left (hf ▸ hΦ)]
      · rw [ite_eq_right hf, ite_eq_right hf]
    · rw [ite_eq_right hΦ]
      symm
      refine sum_eq_zero fun ω _ => ?_
      by_cases hf : ω.biUnion supp = Φ
      · rw [ite_eq_left hf, ite_eq_right fun h => hΦ (hf ▸ h)]
      · rw [ite_eq_right hf]
  rw [sum_congr rfl fun Φ _ => h2 Φ, sum_comm]
  refine sum_congr rfl fun ω _ => ?_
  rw [sum_ite_eq]
  exact ite_eq_left (mem_univ _)

open Classical in
/-- **From gates to the phenomenological model**: if a machine fails with probability at most `ε`
for all local stochastic noise of rate `r`, it fails with probability at most `ε` with the circuit
for all local stochastic noise of rate `p`, `144 p ≤ r^8`, on its locations. -/
theorem circuit_fails_le {B : Type} {M : InvariantMachine 2 B} {ℓ : ℕ} {p r ε : ℝ}
    (hM : ∀ w : Finset (Fault 2 L T) → ℝ, IsLocalStochastic w (fun _ => r) →
      ∑ Φ with RunFails M ℓ (F2.indicator Φ), w Φ ≤ ε) (hp : 0 ≤ p) (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (hpr : 144 * p ≤ r ^ 8) {w : Finset (Loc L T) → ℝ} (h : IsLocalStochastic w fun _ => p) :
    ∑ Φ with ∃ E, Compat Φ E ∧ CircuitFails M ℓ T E, w Φ ≤ ε := by
  have hw : IsLocalStochastic (eventPathWeight touch w) fun _ => r := by
    refine h.pathWeight touch (by norm_num) card_touch_le (by positivity) (fun f => ?_) hr hr1 hpr
    rw [sum_const, nsmul_eq_mul]
    gcongr
    norm_cast
    convert card_touching_le f
  have h1 := exists_fails_le hM hw id Function.injective_id
  refine le_trans ?_ h1
  set Bad : Finset (Fault 2 L T) → Prop := SomeFail M ℓ id with hBad
  have hpush := sum_eventPathWeight_filter touch w Bad
  rw [hpush]
  refine sum_le_sum_of_subset_of_nonneg (fun Φ hΦ => ?_) fun Φ _ _ => h.nonneg Φ
  obtain ⟨E, hE, hfail⟩ := (mem_filter.1 hΦ).2
  refine mem_filter.2 ⟨mem_univ _, univ.filter fun f => phen E T f = 1, fun f hf => ?_, ?_⟩
  · obtain ⟨l, hl, h2⟩ := cause hE (mem_filter.1 hf).2
    exact mem_biUnion.2 ⟨l, hl, h2⟩
  · have e : F2.indicator (univ.filter fun f => phen E T f = 1) = phen E T := by
      funext f
      unfold F2.indicator
      rcases F2.eq_zero_or_eq_one (phen E T f) with h0 | h0
      · rw [ite_eq_right (by simp [h0]), h0]
      · rw [ite_eq_left (by simp [h0]), h0]
    rw [e]
    exact (circuitFails_iff M ℓ E).1 hfail

/-! ### The second type of errors -/

omit [NeZero L] in
/-- **Duality of the circuit**: on the dual edges a face becomes a star, with the same order of the
gates. -/
theorem dual_faceEdge (k : Fin 4) (y : Site 2 L) : dual (faceEdge k y) = starEdge k y := by
  fin_cases k <;> simp [dual, faceEdge, starEdge]

omit [NeZero L] in
/-- On the dual edges a star becomes a face, with the same order of the gates. -/
theorem dual_starEdge (k : Fin 4) (x : Site 2 L) :
    dual (starEdge k x) = faceEdge k (x - e₀ L - e₁ L) := by
  fin_cases k <;> simp [dual, faceEdge, starEdge, sub_right_comm]
  abel

/-- The operations with stars and faces exchanged. -/
def swapFun (l : Loc L T) : Loc L T :=
  match l.2.2 with
  | .starPrep => (l.1, l.2.1 - e₀ L - e₁ L, .facePrep)
  | .starMeas => (l.1, l.2.1 - e₀ L - e₁ L, .faceMeas)
  | .facePrep => (l.1, l.2.1, .starPrep)
  | .faceMeas => (l.1, l.2.1, .starMeas)
  | .starGate k => (l.1, l.2.1 - e₀ L - e₁ L, .faceGate k)
  | .faceGate k => (l.1, l.2.1, .starGate k)
  | .idle i b => (l.1, (dual (l.2.1, i)).1, .idle (dual (l.2.1, i)).2 b)

omit [NeZero L] in
/-- **The circuit as seen by the second type of errors**: the location `swapFun l` of the dual
circuit is the location `l`. It is a bijection. -/
theorem swapFun_injective : Function.Injective (swapFun (L := L) (T := T)) := by
  rintro ⟨s, x, a⟩ ⟨s', x', a'⟩ h
  cases a <;> cases a' <;> simp only [swapFun, Prod.mk.injEq, reduceCtorEq, and_false,
    Op.starGate.injEq, Op.faceGate.injEq, Op.idle.injEq, and_true, sub_left_inj] at h ⊢
  · exact h
  · exact h
  · exact h
  · exact h
  · exact h
  · exact h
  · obtain ⟨h1, h2, h3, h4⟩ := h
    have h5 := dual.injective (Prod.ext h2 h3)
    obtain ⟨h6, h7⟩ := Prod.ext_iff.1 h5
    exact ⟨h1, h6, h7, h4⟩

/-- **The memory for both types of errors fails**: for some errors at the faulty locations the copy
of the machine for the first type fails, or that for the second type, which sees the dual
circuit. -/
def BothFail {B : Type} (M : InvariantMachine 2 B) (ℓ : ℕ) (Φ : Finset (Loc L T)) : Prop :=
  (∃ E, Compat Φ E ∧ CircuitFails M ℓ T E) ∨
    ∃ E, Compat (Φ.image swapFun) E ∧ CircuitFails M ℓ T E

open Classical in
/-- **A translation-invariant memory for the toric code with faulty gates.** For every `L ≥ 5000`
there is one machine without positions and without a clock, with at most `2 (log₂ L)²` bits for
every site and latency at most `L`, such that for every number `T` of rounds of syndrome extraction
and all local stochastic noise of rate `exp(-A)`, `A ≥ 828`, on the preparations, gates,
measurements and waiting qubits, two copies of the machine fail with probability at most
`2 (T+1) L² exp(-A L^(1/7) / 63)`. -/
theorem circuit_invariant_memory (hL : 5000 ≤ L) :
    ∃ (B : Type) (_ : Fintype B) (M : InvariantMachine 2 B) (ℓ : ℕ),
      Fintype.card B ≤ 2 ^ (2 * Nat.log 2 L ^ 2) ∧ ℓ ≤ L ∧
      ∀ (T : ℕ) (A : ℝ), 828 ≤ A → ∀ w : Finset (Loc L T) → ℝ,
        IsLocalStochastic w (fun _ => Real.exp (-A)) →
          ∑ Φ with BothFail M ℓ Φ, w Φ ≤
            2 * ((T + 1) * (L : ℝ) ^ 2 * Real.exp (-(A * (L : ℝ) ^ ((1 : ℝ) / 7) / 63))) := by
  obtain ⟨B, hB, M, ℓ, h1, h2, h3⟩ := toric_invariant_memory hL
  refine ⟨B, hB, M, ℓ, h1, h2, fun T A hA w h => ?_⟩
  have hM := h3 T (A / 9) (by linarith)
  have hrate : 144 * Real.exp (-A) ≤ Real.exp (-(A / 9)) ^ 8 := by
    have h4 : (144 : ℝ) ≤ Real.exp (A / 9) := by
      have := Real.add_one_le_exp (A / 9 / 2)
      have h5 : Real.exp (A / 9) = Real.exp (A / 9 / 2) * Real.exp (A / 9 / 2) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [h5]
      nlinarith
    calc 144 * Real.exp (-A) ≤ Real.exp (A / 9) * Real.exp (-A) := by gcongr
      _ = _ := by rw [← Real.exp_add, ← Real.exp_natCast_mul]; congr 1; push_cast; ring
  have hr1 : Real.exp (-(A / 9)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have key := fun (w : Finset (Loc L T) → ℝ) (h : IsLocalStochastic w fun _ => Real.exp (-A)) =>
    circuit_fails_le hM (Real.exp_nonneg _) (Real.exp_nonneg _) hr1 hrate h
  have g1 := key w h
  -- the second type
  have hbij : Function.Bijective (swapFun (L := L) (T := T)) :=
    Finite.injective_iff_bijective.1 swapFun_injective
  let σ := Equiv.ofBijective _ hbij
  have g2 := key _ (h.choose_at σ.symm σ.symm.injective (fun Φ => Φ.image swapFun)
    fun Φ l hl => by
      obtain ⟨l', hl', rfl⟩ := mem_image.1 hl
      have : σ.symm (swapFun l') = l' := σ.symm_apply_apply l'
      rwa [this])
  rw [sum_pathPushWeight] at g2
  have e : A / 9 * (L : ℝ) ^ ((1 : ℝ) / 7) / 7 = A * (L : ℝ) ^ ((1 : ℝ) / 7) / 63 := by ring
  rw [e] at g1 g2
  rw [two_mul]
  refine le_trans ?_ (add_le_add g1 g2)
  rw [← sum_union_inter]
  refine le_add_of_le_of_nonneg (sum_le_sum_of_subset_of_nonneg (fun Φ hΦ => ?_)
    fun Φ _ _ => h.nonneg Φ) (sum_nonneg fun Φ _ => h.nonneg Φ)
  rcases (mem_filter.1 hΦ).2 with hf | hf
  · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, hf⟩)
  · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, hf⟩)

end LocalDecoder.Sweep.Circuit
