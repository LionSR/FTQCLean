/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalDecoder.SweepingMachine.Circuit.JointMemory

/-!
# Syndrome extraction with faulty gates on the torus: the Pauli frame

One round of syndrome extraction for the toric code on `(ℤ/L)²` with one ancilla for every vertex (a
*star*) and every plaquette (a *face*): preparation, four layers of CNOT gates, measurement. In the
layers all ancillas interact with their qubit in the north, west, east and south (`starEdge`,
`faceEdge`). In every layer every data qubit takes part in exactly one gate (`layer_bijective`).

Errors of the first type are followed through the circuit as a Pauli frame (`layer`, `start`):

* a star reads: an error on a data qubit is copied to the ancilla of a star by their gate;
* a face writes: an error of the first type on the ancilla of a face is copied to the data qubits of
  the remaining gates. So one fault can cause errors on several data qubits.

Errors may be inserted on data qubits and ancillas before every layer and at the end of the round
(`Errors`). `phen` is a set of faults of the phenomenological model with the same outcomes and the
same final error (`outcomes_phen`, `accum_phen`), and a fault there is caused by an insertion near
it (`phen_data`, `phen_outcome`).

The circuit is described by its action on Pauli frames, not on Hilbert space.
-/

open Finset Peeling UnionFind

namespace LocalDecoder.Sweep.Circuit

open Torus Memory Memory.Invariant

variable {L T : ℕ}

/-- The data qubits: the edges of the torus. -/
abbrev Qubit (L : ℕ) : Type := Site 2 L × Fin 2

/-- The step in the first direction. -/
abbrev e₀ (L : ℕ) : Site 2 L := Pi.single 0 1

/-- The step in the second direction. -/
abbrev e₁ (L : ℕ) : Site 2 L := Pi.single 1 1

/-- The qubit of a star in the layer `k`: north, west, east, south. -/
def starEdge (k : Fin 4) (x : Site 2 L) : Qubit L :=
  match k with
  | 0 => (x, 1)
  | 1 => (x - e₀ L, 0)
  | 2 => (x, 0)
  | 3 => (x - e₁ L, 1)

/-- The qubit of a face in the layer `k`: north, west, east, south. -/
def faceEdge (k : Fin 4) (y : Site 2 L) : Qubit L :=
  match k with
  | 0 => (y + e₁ L, 0)
  | 1 => (y, 1)
  | 2 => (y + e₀ L, 1)
  | 3 => (y, 0)

/-- **In every layer every data qubit takes part in exactly one gate.** -/
theorem layer_bijective (k : Fin 4) :
    Function.Bijective (Sum.elim (starEdge (L := L) k) (faceEdge k)) := by
  constructor
  · rintro (x | x) (y | y) h <;> fin_cases k <;> simp_all [starEdge, faceEdge]
  · rintro ⟨x, i⟩
    fin_cases k <;> fin_cases i
    · exact ⟨.inr (x - e₁ L), by simp [faceEdge]⟩
    · exact ⟨.inl x, rfl⟩
    · exact ⟨.inl (x + e₀ L), by simp [starEdge]⟩
    · exact ⟨.inr x, rfl⟩
    · exact ⟨.inl x, rfl⟩
    · exact ⟨.inr (x - e₀ L), by simp [faceEdge]⟩
    · exact ⟨.inr x, rfl⟩
    · exact ⟨.inl (x + e₁ L), by simp [starEdge]⟩

theorem starEdge_injective (k : Fin 4) : Function.Injective (starEdge (L := L) k) :=
  fun x y h => Sum.inl_injective ((layer_bijective k).1 (a₁ := .inl x) (a₂ := .inl y) h)

/-- The stars of a qubit are at its two ends. -/
theorem star_of_edge {k : Fin 4} {x : Site 2 L} {q : Qubit L} (h : starEdge k x = q) :
    x = q.1 ∨ x = q.1 + Pi.single q.2 1 := by
  subst h
  fin_cases k <;> simp [starEdge]

/-- The four edges of a star give the syndrome. -/
theorem relBd_star [NeZero L] (d : Qubit L → F2) (x : Site 2 L) :
    relBd ends noOpen d x = ∑ k, d (starEdge k x) := by
  rw [relBd_torus, Fin.sum_univ_two, Fin.sum_univ_four]
  change d (x, 0) + d (x - e₀ L, 0) + (d (x, 1) + d (x - e₁ L, 1)) =
    d (x, 1) + d (x - e₀ L, 0) + d (x, 0) + d (x - e₁ L, 1)
  ring

/-- **The inserted errors** of the first type, by round and step. The step `k < 4` is before the
layer `k`, the step `4` at the end of the round. -/
structure Errors (L : ℕ) where
  /-- on data qubits -/
  data : ℕ → ℕ → Qubit L → F2
  /-- on the ancillas of faces -/
  face : ℕ → ℕ → Site 2 L → F2
  /-- on the outcomes of stars: all errors on the ancilla of the star together -/
  star : ℕ → Site 2 L → F2

/-- The Pauli frame within a round. -/
structure Frame (L : ℕ) where
  /-- the errors on the data qubits -/
  d : Qubit L → F2
  /-- the errors copied to the ancillas of the stars -/
  r : Site 2 L → F2
  /-- the errors on the ancillas of the faces -/
  w : Site 2 L → F2

variable [NeZero L]

/-- **One layer of gates**, after the errors inserted before it. -/
def layer (E : Errors L) (s : ℕ) (k : Fin 4) (f : Frame L) : Frame L where
  d q := f.d q + E.data s k q + ∑ y, if faceEdge k y = q then f.w y + E.face s k y else 0
  r x := f.r x + (f.d (starEdge k x) + E.data s k (starEdge k x))
  w y := f.w y + E.face s k y

/-- The frame after the first `n` layers of the round `s`, from the errors `d` on the data. -/
def after (E : Errors L) (s : ℕ) (d : Qubit L → F2) : ℕ → Frame L
  | 0 => ⟨d, 0, 0⟩
  | n + 1 => if h : n < 4 then layer E s ⟨n, h⟩ (after E s d n) else after E s d n

/-- **The errors on the data** at the beginning of the round `s`. -/
def start (E : Errors L) : ℕ → Qubit L → F2
  | 0 => 0
  | s + 1 => fun q => (after E s (start E s) 4).d q + E.data s 4 q

/-- **The outcomes** of the stars. After `T` rounds there are no more faults, and the outcomes are
the syndrome of the error. -/
def circuitOutcome (E : Errors L) (T t : ℕ) (x : Site 2 L) : F2 :=
  if t < T then (after E t (start E t) 4).r x + E.star t x else relBd ends noOpen (start E T) x

/-- No error reaches the qubit `q` in the round `s`. -/
def Untouched (E : Errors L) (s : ℕ) (q : Qubit L) : Prop :=
  (∀ k ≤ 4, E.data s k q = 0) ∧ ∀ (k : Fin 4) y, faceEdge k y = q → ∀ j < 4, E.face s j y = 0

/-- An untouched qubit keeps its error. -/
theorem after_of_untouched {E : Errors L} {s : ℕ} {q : Qubit L} (h : Untouched E s q)
    (d : Qubit L → F2) (n : ℕ) (hn : n ≤ 4) : (after E s d n).d q = d q ∧
      ∀ (k : Fin 4) y, faceEdge k y = q → (after E s d n).w y = 0 := by
  induction n with
  | zero => exact ⟨rfl, fun _ _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih (by omega)
    have hn' : n < 4 := by omega
    have e : after E s d (n + 1) = layer E s ⟨n, hn'⟩ (after E s d n) := dite_eq_left hn'
    rw [e]
    constructor
    · change (after E s d n).d q + E.data s n q + _ = _
      rw [h1, h.1 n (by omega), add_zero, sum_eq_zero fun y _ => ?_, add_zero]
      split_ifs with hy
      · rw [h2 _ y hy, h.2 _ y hy n hn', add_zero]
      · rfl
    · intro k y hy
      change (after E s d n).w y + E.face s n y = 0
      rw [h2 k y hy, h.2 k y hy n hn', add_zero]

theorem start_of_untouched {E : Errors L} {s : ℕ} {q : Qubit L} (h : Untouched E s q) :
    start E (s + 1) q = start E s q := by
  change (after E s (start E s) 4).d q + E.data s 4 q = _
  rw [(after_of_untouched h _ 4 le_rfl).1, h.1 4 le_rfl, add_zero]

/-- A star with untouched qubits reads the syndrome. -/
theorem read_of_untouched {E : Errors L} {s : ℕ} {x : Site 2 L}
    (h : ∀ k, Untouched E s (starEdge k x)) (d : Qubit L → F2) :
    (after E s d 4).r x = relBd ends noOpen d x := by
  have key : ∀ (n : ℕ) (hn : n < 4), (after E s d (n + 1)).r x =
      (after E s d n).r x + d (starEdge ⟨n, hn⟩ x) := by
    intro n hn
    have e : after E s d (n + 1) = layer E s ⟨n, hn⟩ (after E s d n) := dite_eq_left hn
    rw [e]
    change (after E s d n).r x + ((after E s d n).d (starEdge ⟨n, hn⟩ x) +
      E.data s n (starEdge ⟨n, hn⟩ x)) = _
    rw [(after_of_untouched (h ⟨n, hn⟩) d n (by omega)).1, (h ⟨n, hn⟩).1 n (by omega), add_zero]
  rw [relBd_star, Fin.sum_univ_four, key 3 (by norm_num), key 2 (by norm_num),
    key 1 (by norm_num), key 0 (by norm_num)]
  change 0 + _ + _ + _ + _ = _
  rw [zero_add]
  rfl

/-! ### The equivalent faults of the phenomenological model -/

/-- **The equivalent faults**: the errors of a round are data errors before the next round, and an
outcome is wrong if it is not the syndrome at the beginning of its round. -/
def phen (E : Errors L) (T : ℕ) : Fault 2 L T → F2
  | .inl (q, s) => if (s : ℕ) = 0 then 0 else start E s q + start E (s - 1) q
  | .inr (x, s) => (after E s (start E s) 4).r x + E.star s x + relBd ends noOpen (start E s) x

/-- The errors on the data are the same. -/
theorem accum_phen (E : Errors L) (T s : ℕ) : accum (phen E T) s = start E (min s T) := by
  have key : ∀ n, ∑ t ∈ range (n + 1), errAt (phen E T) t = start E (min n T) := by
    intro n
    induction n with
    | zero =>
      rw [zero_add, sum_range_one, Nat.zero_min]
      funext q
      unfold errAt
      rw [dite_eq_left (Nat.succ_pos T)]
      have h1 : dataErr (phen E T) ⟨0, Nat.succ_pos T⟩ q = 0 := by
        simp [dataErr, phen]
      exact h1
    | succ n ih =>
      rw [sum_range_succ, ih]
      funext q
      unfold errAt
      by_cases hn : n + 1 < T + 1
      · rw [dite_eq_left hn, min_eq_left (by omega), min_eq_left (by omega)]
        have h1 : dataErr (phen E T) ⟨n + 1, hn⟩ q = start E (n + 1) q + start E n q := by
          unfold dataErr phen
          exact (ite_eq_right (Nat.succ_ne_zero n)).trans rfl
        rw [Pi.add_apply, h1]
        have := F2.add_self (start E n q)
        linear_combination this
      · rw [dite_eq_right hn, min_eq_right (by omega), min_eq_right (by omega), add_zero]
  rw [accum_eq_sum, key]

/-- **The outcomes are the same.** -/
theorem outcomes_phen (E : Errors L) (T : ℕ) :
    outcomes (phen E T) = circuitOutcome E T := by
  funext t x
  unfold outcomes circuitOutcome
  rw [accum_phen]
  by_cases ht : t < T
  · rw [dite_eq_left ht, ite_eq_left ht, min_eq_left ht.le]
    change _ + ((after E t (start E t) 4).r x + E.star t x + relBd ends noOpen (start E t) x) = _
    have := F2.add_self (relBd ends noOpen (start E t) x)
    linear_combination this
  · rw [dite_eq_right ht, ite_eq_right ht, min_eq_right (by omega), add_zero]

omit [NeZero L] in
/-- An inserted error on a qubit or on a face of it. -/
theorem exists_of_touched {E : Errors L} {s : ℕ} {q : Qubit L} (h : ¬ Untouched E s q) :
    (∃ k ≤ 4, E.data s k q = 1) ∨
      ∃ (k : Fin 4) (y : Site 2 L), faceEdge k y = q ∧ ∃ j < 4, E.face s j y = 1 := by
  unfold Untouched at h
  rw [not_and_or] at h
  rcases h with h | h
  · push Not at h
    obtain ⟨k, hk, h⟩ := h
    exact Or.inl ⟨k, hk, F2.ne_zero_iff_eq_one.1 h⟩
  · push Not at h
    obtain ⟨k, y, hy, j, hj, h⟩ := h
    exact Or.inr ⟨k, y, hy, j, hj, F2.ne_zero_iff_eq_one.1 h⟩

/-- **The causes of an equivalent data error.** -/
theorem phen_data {E : Errors L} {q : Qubit L} {s : Fin (T + 1)}
    (h : phen E T (.inl (q, s)) = 1) : ∃ s', s' + 1 = (s : ℕ) ∧ ¬ Untouched E s' q := by
  have h01 : ¬ (0 : F2) = 1 := by decide
  change (if (s : ℕ) = 0 then 0 else _) = 1 at h
  split_ifs at h with h0
  · exact absurd h h01
  · refine ⟨s - 1, by omega, fun hu => ?_⟩
    have h1 := start_of_untouched hu
    rw [show (s : ℕ) - 1 + 1 = s by omega] at h1
    rw [h1, F2.add_self] at h
    exact h01 h

/-- **The causes of an equivalent wrong outcome.** -/
theorem phen_outcome {E : Errors L} {x : Site 2 L} {s : Fin T}
    (h : phen E T (.inr (x, s)) = 1) :
    E.star s x = 1 ∨ ∃ k, ¬ Untouched E s (starEdge k x) := by
  by_contra hno
  push Not at hno
  obtain ⟨h1, h2⟩ := hno
  change (after E s (start E s) 4).r x + E.star s x + relBd ends noOpen (start E s) x = 1 at h
  rw [read_of_untouched h2, (F2.eq_zero_or_eq_one _).resolve_right h1, add_zero, F2.add_self] at h
  exact absurd h (by decide)

end LocalDecoder.Sweep.Circuit
