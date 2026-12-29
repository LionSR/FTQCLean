/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.WireNetwork
import FTQCLean.Machine.Transport.Time

/-!
# Distance between consecutive interactions

The checker bounds the Euclidean length of the contacts. A separate
motion hypothesis bounds the sum of the displacements between contacts.
Any superadditive travel envelope works, including a bound on speed and
the quadratic envelope of rest-to-rest acceleration-limited motion.
-/

open Finset

namespace AtomArray.Transport

variable {A : Type} [Fintype A] [DecidableEq A] {params : Params} {c : Conf A}
  {σ : List (Op A)} {o : Op A} {u : ℕ} {H : ℕ → ℕ} {τ : Op A → ℕ}

/-- A uniform bound on Manhattan length obtained from the squared
gate radius without first rounding a Euclidean radius. -/
def contactLength (params : Params) : ℕ := Nat.sqrt (2 * params.rGate2.toNat)

private theorem gate_length {p q : Point} (h : distSq p q ≤ params.rGate2) :
    length (p, q) ≤ contactLength params := by
  let x := p.1 - q.1
  let y := p.2 - q.2
  have he : x ^ 2 + y ^ 2 ≤ (params.rGate2.toNat : ℤ) := h.trans (by omega)
  have hh : (x.natAbs + y.natAbs : ℤ) ^ 2 ≤ 2 * (params.rGate2.toNat : ℤ) := by
    nlinarith only [sq_nonneg ((x.natAbs : ℤ) - y.natAbs), Int.natAbs_sq x, Int.natAbs_sq y, he]
  apply Nat.le_sqrt.mpr
  rw [← sq]
  change (x.natAbs + y.natAbs) ^ 2 ≤ _
  exact_mod_cast hh

theorem contacts_length (hv : (Machine params A).valid c o = true)
    {e : Link} (he : e ∈ contacts c.pos o) : length e ≤ contactLength params := by
  cases o with
  | rydberg ps =>
    simp only [Machine, validRydbergB, Bool.and_eq_true, List.all_eq_true,
      decide_eq_true_eq] at hv
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
    exact gate_length (hv.1.2 p hp).2
  | _ => simp [contacts] at he

private theorem one_step (hm : MoveLimit u H c o) (i : A) :
    u * length (c.pos i, Conf.pos ((Machine params A).next c o) i) ≤ H (moving o) := by
  cases o with
  | move q t =>
    have he : length (c.pos i, q i) ≤ 2 * span (c.pos i, q i) := by
      simp only [length, span]
      omega
    refine (Nat.mul_le_mul_left u he).trans ?_
    rw [← mul_assoc, mul_comm u]
    exact hm i
  | _ => change u * length (c.pos i, c.pos i) ≤ _; simp [length]

private theorem envelope_mono (hH : ∀ a b, H a + H b ≤ H (a + b)) : Monotone H := by
  intro a b h
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  exact (Nat.le_add_right _ _).trans (hH a d)

/-- Charge the whole trajectory to its endpoint displacement. This
includes single-site gates and readouts between the two contacts. -/
theorem MovesWithin.next_contact (hm : MovesWithin params c σ u H)
    (hH : ∀ a b, H a + H b ≤ H (a + b)) (hτ : ∀ o, moving o ≤ τ o) (i : A) :
    u * length (c.pos i, nextContact params c σ i) ≤ H (remaining coupled τ σ i) := by
  induction σ generalizing c with
  | nil => simp [nextContact, length]
  | cons o r ih =>
    let d : Conf A := (Machine params A).next c o
    let q := nextContact params d r
    rw [nextContact, remaining_cons, carry, Pi.add_apply]
    by_cases hi : i ∈ coupled o
    · simp [hi, length]
    simp only [hi, ↓reduceIte]
    have ht : length (c.pos i, q i) ≤ length (c.pos i, d.pos i) + length (d.pos i, q i) := by
      simp only [length]
      omega
    have hp : MoveLimit u H c o := hm ⟨0, by simp⟩
    have hr : MovesWithin params d r u H := fun j => hm j.succ
    refine (Nat.mul_le_mul_left u ht).trans ?_
    rw [mul_add]
    exact (Nat.add_le_add ((one_step hp i).trans (envelope_mono hH (hτ o)))
      (ih hr)).trans (hH _ _)

/-- A CZ leaves the positions unchanged, and the exposure of its
outgoing segment includes any noise charged to the CZ itself. -/
theorem MovesWithin.segment (hm : MovesWithin params c (o :: σ) u H)
    (hH : ∀ a b, H a + H b ≤ H (a + b)) (hτ : ∀ o, moving o ≤ τ o)
    {i : A} (hi : i ∈ coupled o) :
    let d : Conf A := (Machine params A).next c o
    u * length (c.pos i, nextContact params d σ i) ≤ H (τ o + remaining coupled τ σ i) := by
  intro d
  have he : d.pos i = c.pos i := by
    cases o <;> first | rfl | simp [coupled] at hi
  have hr : MovesWithin params d σ u H := fun j => hm j.succ
  rw [← he]
  exact (hr.next_contact hH hτ i).trans (envelope_mono hH (Nat.le_add_left _ _))

end AtomArray.Transport
