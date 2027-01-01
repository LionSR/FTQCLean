/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Timing.ContactRank
import FTQCLean.Machine.Transport.Array.Data

/-!
# Schmidt rank on a pruned interaction network

Fix a trajectory, including all outcomes of local instruments. Carry a
virtual position for each atom. The position must agree with the next
contact only if the atom gets there before a rank-one intervention.
After a break the virtual position can change for free. This implements
the pruning rule for arbitrary pure trajectories, without Pauli labels.
-/

open Finset Matrix ManyBody AtomArray.Transport.MaskedLayer

namespace AtomArray.Transport

variable {A : Type} [Fintype A] [DecidableEq A]
  {params : Params} {c : Conf A} {σ : List (Op A)} {tr : Trace (Machine params A)}
  {R : List (MaskedLayer A)} {B : MaskedLayer A} {o : Op A}
  {r : ℕ} {ψ φ χ : (A → F2) → ℂ}

/-- A pure trajectory realizing the contacts and breaks of a physical
history. Only the flags and locations of contacts matter for its cost. -/
inductive Trajectory (r : ℕ) :
    ((A → F2) → ℂ) → List (Op A) → List (MaskedLayer A) → ((A → F2) → ℂ) → Prop where
  | done (ψ : (A → F2) → ℂ) : Trajectory r ψ [] [] ψ
  | step {ψ φ χ : (A → F2) → ℂ} {σ : List (Op A)} {R : List (MaskedLayer A)}
      {o : Op A} {B : MaskedLayer A}
      (h : Intervention r o B.mask ψ φ) (tail : Trajectory r φ σ R χ) :
      Trajectory r ψ (o :: σ) (B :: R) χ

private theorem change_cost {p p' : A → Point} (q : A → Point) (U : Finset Point)
    (hp : ∀ i, B.mask i = 0 → intactFuture R i → p i = p' i) :
    crossings (moveLinks p (intactEnd B R p q)) U =
      crossings (moveLinks p' (intactEnd B R p' q)) U := by
  classical
  rw [crossings, crossings, sum_moveLinks, sum_moveLinks]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : B.mask i = 0 ∧ intactFuture R i
  · simp [intactEnd, hi, hp i hi.1 hi.2]
  simp [intactEnd, hi, crosses]

private theorem advance_position (h : Intervention r o B.mask ψ φ) (hr : 1 ≤ r)
    (hv : (Machine params A).valid c o = true)
    (he : B.gates = (Machine params A).emit c o)
    {p p' : A → Point} (hp : ∀ i, intactFuture (B :: R) i → p i = p' i)
    (hc : ∀ i ∈ coupled o, p' i = c.pos i) (q : A → Point) :
    ∃ t : A → Point, (∀ i, intactFuture R i → t i = q i) ∧
      ∀ U, cutRank (sites t U) φ ≤
        2 ^ (r * crossings (contacts c.pos o ++ moveLinks p' (intactEnd B R p' q)) U) *
          cutRank (sites p U) ψ := by
  classical
  obtain ⟨χ, hstep, hsite⟩ := h
  have hw : ∀ i ∈ coupled o, p i = c.pos i := by
    intro i hi
    have he' : B.gates.interactions = coupled o :=
      (congrArg FlatCircuit.interactions he).trans (interactions_emit params c o)
    exact (hp i (.inl (he' ▸ hi))).trans (hc i hi)
  let s := fun i => if B.mask i = 0 then p i else q i
  refine ⟨intactEnd B R s q, fun i hi => ?_, fun U => ?_⟩
  · by_cases hj : B.mask i = 0 <;> simp [intactEnd, hi, hj, s]
  have h₁ := hstep p U
  rw [matchingPairs_links hv hw] at h₁
  have h₂ := hsite.relocate (p := p) (q := s) (fun i hi => by simp [s, hi]) U
  have h₃ := Acts.move s (intactEnd B R s q) U φ
  rw [one_mulVec, change_cost (p' := p') q U (by
    intro i hi hj
    simpa [s, hi] using hp i (.inr ⟨hi, hj⟩))] at h₃
  rw [crossings_append, Nat.mul_add, Nat.add_comm, pow_add, Nat.mul_assoc]
  apply h₃.trans
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left _ hr))
    (h₂.trans h₁)

/-- **Surviving-link cut bound** on one trajectory, with arbitrary
initial entanglement charged at the first interaction of each wire. -/
theorem Trajectory.rank_le (h : Trajectory r ψ σ R φ) (hr : 1 ≤ r)
    (ht : Schedule.run (Machine params A) c σ = some tr)
    (ha : Aligned params c σ R) {p : A → Point}
    (hp : ∀ i, intactFuture R i → p i = nextContact params c σ i) (U : Finset Point) :
    cutRank (sites (Conf.pos tr.finalConf) U) φ ≤
      2 ^ (r * crossings (wireNetwork params c σ R) U) * cutRank (sites p U) ψ := by
  induction h generalizing c tr p with
  | done ψ =>
    simp only [Schedule.run, Option.some.injEq] at ht
    subst tr
    have he : p = c.pos := funext fun i => hp i trivial
    simp [he, wireNetwork, crossings]
  | @step ψ φ χ σ R o B hstep _ ih =>
    obtain ⟨hv, tr', ht', rfl⟩ := Schedule.run_cons_eq_some ht
    replace ha := List.cons.inj ha
    let q := nextContact params ((Machine params A).next c o) σ
    have hc : ∀ i ∈ coupled o, nextContact params c (o :: σ) i = c.pos i := by
      intro i hi
      simp [nextContact, hi]
    obtain ⟨t, ht₁, ht₂⟩ := advance_position hstep hr hv ha.1 hp hc q
    rw [wireNetwork, crossings_append, Nat.mul_add, pow_add,
      Nat.mul_comm (2 ^ _) (2 ^ _), Nat.mul_assoc]
    exact (ih ht' ha.2 ht₁).trans (Nat.mul_le_mul_left _ (ht₂ U))

variable {δ : Type} [Fintype δ] [DecidableEq δ] {β : ℕ}
  {f : δ ↪ A} {z : (δ → F2) → ℂ}

/-- Conditional data output, including an arbitrary local correction
and renormalization. A seed of budget `β` may already have Schmidt rank
`2 ^ β` at every cut. Projecting the other atoms includes all the pure
branches in a refinement of discard. -/
def Delivered (r β : ℕ) (σ : List (Op A)) (R : List (MaskedLayer A))
    (f : δ ↪ A) (z : (δ → F2) → ℂ) : Prop :=
  ∃ ψ φ a, (∀ (p : A → Point) U, cutRank (sites p U) ψ ≤ 2 ^ β) ∧
    Trajectory r ψ σ R φ ∧ SiteStep 0 (postselect f a φ) z

omit [Fintype δ] in
/-- No seed budget is needed for an arbitrary product input. -/
theorem Trajectory.deliver (v : A → F2 → ℂ)
    (h : Trajectory r (QuantumCircuit.productVector v) σ R φ)
    (f : δ ↪ A) (a : A → F2) (hz : SiteStep 0 (postselect f a φ) z) :
    Delivered r 0 σ R f z :=
  ⟨_, _, a, fun p U => pays_product p v U, h, hz⟩

theorem Delivered.rank_le (h : Delivered r β σ R f z) (hr : 1 ≤ r)
    (ht : Schedule.run (Machine params A) c σ = some tr)
    (ha : Aligned params c σ R) (U : Finset Point) :
    cutRank (sites (Conf.pos tr.finalConf ∘ f) U) z ≤
      2 ^ (β + r * crossings (wireNetwork params c σ R) U) := by
  obtain ⟨ψ, φ, a, hψ, hc, hz⟩ := h
  refine (hz.contracts _).trans ((cutRank_postselect _ f a φ U).trans ?_)
  rw [Nat.add_comm, pow_add]
  exact (hc.rank_le hr ht ha (p := nextContact params c σ) (fun _ _ => rfl) U).trans
    (Nat.mul_le_mul_left _ (hψ _ _))

end AtomArray.Transport
