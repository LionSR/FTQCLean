/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Seam.Stitch

/-!
# Restricting a charged circuit to actual labels
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Seam

variable {c : Code Q S} {P : Book G S m} {p : J → Bool}

def retain (p z : J → Bool) (j : J) : Bool := p j && z j

def child (p : J → Bool) (j : J × Fin m) : Bool := p j.1

theorem retain_on {j : J} (hp : p j) (a : Record J m) :
    retain (child p) a ∘ Prod.mk j = a ∘ Prod.mk j := by
  funext t
  simp [retain, child, hp]

theorem retain_off {j : J} (hp : p j = false) (a : Record J m) :
    retain (child p) a ∘ Prod.mk j = fun _ => false := by
  funext t
  simp [retain, child, hp]

variable [DecidableEq J]

structure Watch (P : Book G S m) (c : Code Q S) (ℓ w : ℕ) (u : Net G J A B)
    (p : J → Bool) (f : A → Rule J m 1) where
  out : B → Rule J m 1
  marks : J → Rule J m w
  charge : ∀ a, 2 * paid (flags marks a) (u.events.filter p).toFinset + heat out a ≤
    strikes a (u.events.filter p).toFinset + heat f a
  fits : ∀ (a : Record J m) (z : J → Bool), (∀ j ∈ u.events.filter p, z j = (marks j).run a) →
    {e : Fit c (level ℓ f a) (level ℓ out a) (u.path (retain p z))
      (grouping ((P.grow u).path (retain (child p) a))) //
      (∀ j, z j = false) → ∀ i, e.output i = false}

def Watch.full {u : Net G J A B} {f : A → Rule J m 1}
    (t : Watch P c ℓ w u (fun _ => true) f) : Trace P c ℓ w u f where
  out := t.out
  marks := t.marks
  charge a := by simpa using t.charge a
  fits a z hz := by
    have h := t.fits a z (by simpa using hz)
    have hz' : retain (fun _ => true) z = z := by funext j; simp [retain]
    have ha : retain (child (fun _ => true)) a = a := by funext j; simp [retain, child]
    rw [hz', ha] at h
    exact h

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
