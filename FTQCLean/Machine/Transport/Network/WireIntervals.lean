/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Network.WireScore

/-!
# The actual number of quantum wires

Count intervals between consecutive interactions on one site,
including data input and output as interactions. The total for a full
run is twice the number of CZs plus twice the number of data qubits
minus the number of distinct sites involved. For an interior window
one can use the contacts in the prefix and suffix as its boundaries.
-/

open Finset Real

namespace AtomArray.Transport

variable {A δ B : Type} [Fintype A] [DecidableEq A] [Fintype δ] [DecidableEq δ]
  {params : Params} {c : Conf A} {l σ r : List (Op A)} {ν : PhaseNoise A}
  {tr : Trace (Machine params A)} {M : B → Pauli δ} {C : StabCode δ}
  {T₂ η b K m : ℝ} {τ : Op A → ℕ} {g f : δ ↪ A} {a : A → F2}
  {s : List F2 → Outside f → B → F2} {F : List F2 → Outside f → Pauli δ}

private theorem touched_count (X : Finset A) (σ : List (Op A)) :
    X.card ≤ (touched coupled X σ).card ∧
      (touched coupled X σ).card ≤ X.card + countEvents coupled σ := by
  induction σ with
  | nil => simp [countEvents]
  | cons o σ ih =>
    have h := card_union_le (coupled o) (touched coupled X σ)
    rw [touched_cons, show countEvents coupled (o :: σ) =
      (coupled o).card + countEvents coupled σ by simp [countEvents]]
    exact ⟨ih.1.trans (card_le_card subset_union_right), by omega⟩

/-- Number of quantum intervals meeting a window between the indicated cuts. -/
def wireIntervals (g f : δ ↪ A) (l σ r : List (Op A)) : ℕ :=
  (touched coupled (univ.map g) l).card + (touched coupled (univ.map f) r).card +
    2 * (σ.map czCount).sum -
    (touched coupled (univ.map g) (l ++ σ) ∪ touched coupled (univ.map f) r).card

omit [DecidableEq δ] in
theorem wireIntervals_add (hr : Schedule.run (Machine params A) c (l ++ σ ++ r) = some tr)
    (g f : δ ↪ A) : wireIntervals g f l σ r +
      (touched coupled (univ.map g) (l ++ σ) ∪ touched coupled (univ.map f) r).card =
    (touched coupled (univ.map g) l).card + (touched coupled (univ.map f) r).card +
      2 * (σ.map czCount).sum := by
  rw [wireIntervals, Nat.sub_add_cancel]
  apply le_trans (card_union_le _ _)
  rw [touched_append, ← count_coupled hr]
  have h := (touched_count (touched coupled (univ.map g) l) σ).2
  omega

omit [DecidableEq δ] in
theorem wireIntervals_le (g f : δ ↪ A) (l σ r : List (Op A)) :
    wireIntervals g f l σ r ≤
      min (touched coupled (univ.map g) l).card (touched coupled (univ.map f) r).card +
        2 * (σ.map czCount).sum := by
  rw [wireIntervals, touched_append]
  generalize touched coupled (univ.map g) l = X
  generalize touched coupled (univ.map f) r = Y
  have h₁ : X.card ≤ (touched coupled X σ ∪ Y).card :=
    (touched_count X σ).1.trans (card_le_card subset_union_left)
  have h₂ : Y.card ≤ (touched coupled X σ ∪ Y).card := card_le_card subset_union_right
  omega

omit [DecidableEq δ] in
theorem full_intervals (g f : δ ↪ A) (σ : List (Op A)) :
    wireIntervals g f [] σ [] =
      2 * Fintype.card δ + 2 * (σ.map czCount).sum -
        (touched coupled (univ.map g) σ ∪ univ.map f).card := by
  simp only [wireIntervals, touched_nil, card_map, card_univ, List.nil_append, two_mul]

/-- **Joint storage and gate constraint.** The maximum count of active
wires can be replaced by any upper bound `N`, e.g. the hardware size.
The additive interval term always uses the actual endpoints. -/
theorem PhaseNoise.DephasesFor.wire_budget (hν : ν.DephasesFor T₂ τ) (hT : 0 < T₂)
    (hr : Schedule.run (Machine params A) c (l ++ σ ++ r) = some tr)
    (hM : C.IsGeneratedBy M) (hb : 1 ≤ b) (hb' : b ≤ 2) (hη : 0 < η)
    (hs : η ≤ ν.average params c (l ++ σ ++ r) (wordScore M g f a s F))
    {N : ℕ} (hN : ∀ u v, l ++ σ ++ r = u ++ v → (activeWires g f u v).card ≤ N)
    (hm : 0 ≤ m)
    (hcap : ∀ x : ℝ, 0 ≤ x → x * log (1 + (b - 1) * exp (-x)) ≤ K + x * m) :
    ((σ.map τ).sum : ℝ) * (C.numLogical * log b + log η - N * m) ≤
      wireIntervals g f l σ r * (T₂ * K) := by
  let w (t : ℕ) := log (1 + (b - 1) * exp (-(t / T₂))) - m
  have hw (t : ℕ) : t * w t ≤ T₂ * K := by
    have ht := mul_le_mul_of_nonneg_left (hcap (t / T₂) (by positivity)) hT.le
    have he : T₂ * (t / T₂) = t := mul_div_cancel₀ _ hT.ne'
    rw [mul_add, ← mul_assoc, he, ← mul_assoc, he] at ht
    unfold w
    linarith only [ht]
  have h := active_budget coupled τ w hw (univ.map g) (univ.map f) l σ r
    (D := C.numLogical * log b + log η - N * m) (by
      intro u v he
      rw [he] at hs
      simp only [w, sum_sub_distrib, sum_const, nsmul_eq_mul]
      exact sub_le_sub (hν.wire_log hT hM hb hb' hη hs)
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hN u v he)) hm))
  rw [count_coupled hr, ← Nat.cast_add, ← Nat.cast_add, ← wireIntervals_add hr g f,
    Nat.cast_add, add_mul] at h
  exact le_of_add_le_add_right h

end AtomArray.Transport
