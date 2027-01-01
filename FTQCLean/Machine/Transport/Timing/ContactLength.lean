/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Network.NetworkLaw
import FTQCLean.Machine.Transport.Timing.Time

/-!
# Distance between consecutive interactions

The checker bounds the Euclidean length of the contacts. A separate
motion hypothesis bounds the sum of the displacements between contacts.
Any superadditive travel envelope works, including a bound on speed and
the quadratic envelope of rest-to-rest acceleration-limited motion.
-/

open Finset Real

namespace AtomArray.Transport

variable {A : Type} [Fintype A] [DecidableEq A] {params : Params} {c : Conf A}
  {σ : List (Op A)} {o : Op A} {u : ℕ} {H : ℕ → ℕ} {τ : Op A → ℕ} {T₂ : ℝ}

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

theorem MoveLimit.step_length (hm : MoveLimit u H c o) (i : A) :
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

namespace PhaseNoise.SiteLaw

/-- Only a site whose position changes must incur dephasing. -/
def OnMovers (κ : SiteLaw A) (T₂ : ℝ) : Prop :=
  ∀ (c : Conf A) (p : A → Point) (t : ℕ) (i : A), p i ≠ c.pos i →
    κ.keep c (.move p t) i ≤ exp (-(t / T₂))

/-- An optimistic model with perfect stationary memory. -/
noncomputable def movingOnly (A : Type) [Fintype A] [DecidableEq A] {T₂ : ℝ}
    (hT : 0 < T₂) : SiteLaw A where
  keep c o i := match o with
    | .move p t => if p i = c.pos i then 1 else exp (-(t / T₂))
    | _ => 1
  nonneg c o i := by cases o <;> first | exact zero_le_one | split <;> positivity
  le_one c o i := by
    cases o with
    | move p t =>
      change (if p i = c.pos i then 1 else exp (-(t / T₂))) ≤ 1
      split
      · exact le_rfl
      exact exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    | _ => exact le_rfl

theorem movingOnly_exposes (hT : 0 < T₂) : (movingOnly A hT).OnMovers T₂ := by
  intro c p t i hi
  simp [movingOnly, hi]

theorem uniform_exposes (hT : 0 < T₂) (hτ : ∀ o, moving o ≤ τ o) :
    (uniform A hT τ).OnMovers T₂ := by
  intro c p t i _
  exact exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (hτ (.move p t))) hT.le))

end PhaseNoise.SiteLaw

open PhaseNoise

variable {κ : SiteLaw A}

/-- Charge time only on steps moving this particular site. The same
time bounds the displacement and the chance of keeping the link. -/
theorem MovesWithin.next_contact (hm : MovesWithin params c σ u H)
    (hH : ∀ a b, H a + H b ≤ H (a + b)) (hκ : κ.OnMovers T₂) (i : A) :
    ∃ t : ℕ, u * length (c.pos i, nextContact params c σ i) ≤ H t ∧
      κ.openTo params c σ i ≤ exp (-(t / T₂)) := by
  induction σ generalizing c with
  | nil => exact ⟨0, by simp [nextContact, length], by simp [SiteLaw.openTo]⟩
  | cons o r ih =>
    let d : Conf A := (Machine params A).next c o
    let q := nextContact params d r
    rw [nextContact, SiteLaw.openTo]
    by_cases hi : i ∈ coupled o
    · exact ⟨0, by simp [hi, length], by simp [hi]⟩
    simp only [hi, ↓reduceIte]
    have hr : MovesWithin params d r u H := fun j => hm j.succ
    obtain ⟨t, ht, hv⟩ := ih hr
    by_cases he : d.pos i = c.pos i
    · rw [he] at ht
      exact ⟨t, ht, (mul_le_of_le_one_left (κ.openTo_nonneg ..) (κ.le_one ..)).trans hv⟩
    have hs : κ.keep c o i ≤ exp (-(moving o / T₂)) := by
      cases o with
      | move p t => exact hκ c p t i he
      | _ => exact False.elim (he rfl)
    have hl : length (c.pos i, q i) ≤ length (c.pos i, d.pos i) + length (d.pos i, q i) := by
      simp only [length]
      omega
    have hp : MoveLimit u H c o := hm ⟨0, by simp⟩
    refine ⟨moving o + t, (Nat.mul_le_mul_left u hl).trans ?_, ?_⟩
    · rw [mul_add]
      exact (Nat.add_le_add (hp.step_length i) ht).trans (hH _ _)
    rw [Nat.cast_add, add_div, neg_add, exp_add]
    exact mul_le_mul hs hv (κ.openTo_nonneg ..) (exp_pos _).le

/-- A CZ leaves the positions unchanged. Its own phase faults
can only decrease the survival probability of an outgoing wire. -/
theorem MovesWithin.segment (hm : MovesWithin params c (o :: σ) u H)
    (hH : ∀ a b, H a + H b ≤ H (a + b)) (hκ : κ.OnMovers T₂)
    {i : A} (hi : i ∈ coupled o) :
    let d : Conf A := (Machine params A).next c o
    ∃ t : ℕ, u * length (c.pos i, nextContact params d σ i) ≤ H t ∧
      κ.survival params c o σ i ≤ exp (-(t / T₂)) := by
  intro d
  have he : d.pos i = c.pos i := by
    cases o <;> first | rfl | simp [coupled] at hi
  have hr : MovesWithin params d σ u H := fun j => hm j.succ
  obtain ⟨t, ht, hv⟩ := hr.next_contact hH hκ i
  rw [he] at ht
  exact ⟨t, ht, (mul_le_of_le_one_left (κ.openTo_nonneg ..) (κ.le_one ..)).trans hv⟩

end AtomArray.Transport
