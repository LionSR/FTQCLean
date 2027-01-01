/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Rail.Stock

/-!
# Recycling partners during simultaneous syndrome extraction

Data keep the same partner throughout. Each arm has a separate partner
in each stage. Each flag (including a reference used as a flag) has
one partner for the output-side comparison and a second partner for
all its other activity. For the seven-permutation construction the
total including primaries is two atoms per data qubit and 31 per arm.
This count is independent of the column weights and routing time.
-/

open Finset Matrix Equiv ConstantOverheadCSS PermutationCat PermutationCat.Syndrome

namespace AtomArray.Transport.Rail

noncomputable section

open Cat Cat.Cells Cat.Contacts
open Cat.Perturbations (charge Cut)

variable {J K V Q U : Type} {s : ℕ}

/-- The dormant partners stay in the same physical array. -/
abbrev Stock (Q U : Type) (s : ℕ) := Q ⊕ (Fin (s + 3) × U) ⊕ (Bool × Cat.Record U s)

abbrev Array (Q U : Type) (s : ℕ) := (Q ⊕ W U s) ⊕ Stock Q U s

theorem count [Fintype Q] [Fintype U] :
    Fintype.card (Array Q U s) =
      2 * Fintype.card Q + (4 * s + 7) * Fintype.card U := by
  simp only [Array, Stock, W, Wire, Cat.Record, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_bool, Fintype.card_fin]
  ring

/-- The comparison where a record bit meets its arm. -/
def written : Cat.Record U s → Fin (s + 1)
  | .inl _ => Fin.last s
  | .inr (k,_) => k.castSucc

def base : Cat.Record U s → U := Sum.elim id Prod.snd

def useFlag (c : Cut s) (r : Cat.Record U s) := decide (c = some (written r))

/-- Assign the second rail using only the current stage. -/
def allocate (t : Fin (s + 3)) : Q ⊕ W U s ↪ Stock Q U s where
  toFun
    | .inl q => .inl q
    | .inr (.inl i) => .inr (.inl (t, i))
    | .inr (.inr r) => .inr (.inr (useFlag (cut t) r, r))
  inj' := by
    rintro (q | i | r) (q' | i' | r') <;> simp_all

/-- The primary in the same group as a given partner. -/
def primaryOf : Stock Q U s → Q ⊕ W U s
  | .inl q => .inl q
  | .inr (.inl (_, i)) => .inr (.inl i)
  | .inr (.inr (_, r)) => .inr (.inr r)

theorem primaryOf_allocate (t : Fin (s + 3)) (w : Q ⊕ W U s) :
    primaryOf (allocate t w) = w := by rcases w with _ | _ | _ <;> rfl

/-- Distinct fixed storage positions within the group. -/
def level : Stock Q U s → Fin (s + 3)
  | .inl _ => 0
  | .inr (.inl (t,_)) => t
  | .inr (.inr (b,_)) => if b then 1 else 0

theorem fixed_layout :
    Function.Injective (fun w : Stock Q U s => (primaryOf w, level w)) := by
  rintro (q | ⟨t,i⟩ | ⟨b,r⟩) (q' | ⟨t',i'⟩ | ⟨b',r'⟩)
  all_goals try cases b
  all_goals try cases b'
  all_goals simp [primaryOf, level, and_comm]

private theorem label_flag (p : Fin (s + 1) → Perm U) (c : Cut s) (r : Cat.Record U s) :
    charge c (owner p c (.inr r)) =
      if useFlag c r then Sum.inr (written r, base r) else .inl (base r) := by
  cases c with
  | none => rcases r with _ | ⟨_,_⟩ <;> rfl
  | some j =>
    by_cases h : j = written r
    · subst j
      rcases r with _ | ⟨_,_⟩ <;> simp [useFlag, written, owner, charge, base]
    · rcases r with _ | ⟨_,_⟩ <;> simp [written] at h <;>
        simp [useFlag, written, owner, charge, base, h]

variable [Fintype J] [Fintype K] [Fintype Q] [Fintype V]
  [DecidableEq J] [DecidableEq K] [DecidableEq Q] [DecidableEq V]
  {C : CSSCode Q} (D : Quantum.Design C J K V (s + 1))
  (G : Finset (Loc (Tips J K V) (s + 1))) (ok : Q → Prop)

theorem data_paid (t : Fin (s + 3)) (q : Q) :
    .inl q ∈ marked D G ok t ↔ ¬ ok q := by
  cases t using Fin.lastCases <;> simp [marked, covered, mem_damaged]

theorem flag_paid (t : Fin (s + 3)) (r : Cat.Record (Tips J K V) s) :
    .inr (.inr r) ∈ marked D G ok t ↔
      (if useFlag (cut t) r then Sum.inr (written r, base r) else .inl (base r)) ∈ G := by
  cases t using Fin.lastCases with
  | cast t =>
    simp only [marked, Fin.snoc_castSucc, inr_mem_disjSum, inside, mem_filter, mem_univ,
      true_and, cut, label_flag]
  | last =>
    simp [marked, covered, rest, idle, inside, cut, label_flag]

/-- One fault never introduces an unpaid future interaction via
a reused partner. This holds for the whole set of simultaneous faults. -/
theorem compatible : Compatible allocate (marked D G ok) := by
  intro t u i j he hi
  have hij : i = j := by simpa only [primaryOf_allocate] using congrArg primaryOf he
  subst j
  rcases i with q | v | r
  · exact (data_paid D G ok u q).mpr ((data_paid D G ok t q).mp hi)
  · change Sum.inr (.inl (t, v)) = (Sum.inr (.inl (u, v)) : Stock Q (Tips J K V) s) at he
    have h : t = u := by simpa using he
    exact h ▸ hi
  · change Sum.inr (.inr (useFlag (cut t) r, r)) =
      (Sum.inr (.inr (useFlag (cut u) r, r)) : Stock Q (Tips J K V) s) at he
    have h : useFlag (cut t) r = useFlag (cut u) r := by simpa using he
    rw [flag_paid D G ok t r, h] at hi
    exact (flag_paid D G ok u r).mpr hi

theorem damaged_subset (t : Fin (s + 3)) :
    marked D G ok t ⊆ (damaged ok).disjSum univ := by
  rintro (q | w) h
  · exact inl_mem_disjSum.mpr ((mem_damaged _ _).mpr ((data_paid D G ok t q).mp h))
  · exact inr_mem_disjSum.mpr (mem_univ _)

omit [Fintype Q] [DecidableEq Q] in
/-- Every physical partner has a charge, including while it is
waiting for its first use. -/
theorem used (b : Stock Q U s) :
    ∃ (t : Fin (s + 3)) (i : Q ⊕ W U s), allocate t i = b := by
  rcases b with q | ⟨t,v⟩ | ⟨b,r⟩
  · exact ⟨0, .inl q, rfl⟩
  · exact ⟨t, .inr (.inl v), rfl⟩
  · let c : Cut s := if b then some (written r) else none
    obtain ⟨j,hj⟩ := (finSuccEquiv (s + 1)).surjective c
    refine ⟨j.castSucc, .inr (.inr r), ?_⟩
    change (Sum.inr (.inr (useFlag (cut j.castSucc) r, r)) : Stock Q U s) = _
    rw [cut, Fin.snoc_castSucc, hj]
    cases b <;> simp [useFlag, c]

end

end AtomArray.Transport.Rail
