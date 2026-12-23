/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Seam.Decision

/-!
# A cost inequality on all paths with simultaneous operator certificates
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Seam

variable {W : Target.SetUp Q} {c : Code Q S}

variable [DecidableEq J]

structure Trace (P : Book G S m) (c : Code Q S) (ℓ w : ℕ) (u : Net G J A B)
    (f : A → Rule J m 1) where
  out : B → Rule J m 1
  marks : J → Rule J m w
  charge : ∀ a,
    2 * paid (flags marks a) u.events.toFinset + heat out a ≤ strikes a u.events.toFinset + heat f a
  fits : ∀ (a : Record J m) (z : J → Bool), (∀ j ∈ u.events, z j = (marks j).run a) →
    {e : Fit c (level ℓ f a) (level ℓ out a) (u.path z) (grouping ((P.grow u).path a)) //
      (∀ j, z j = false) → ∀ i, e.output i = false}

def Bounded (G : Alphabet Q) (w : ℕ) := ∀ g, Fintype.card (G.input g) + 1 ≤ w

theorem finite_width [Finite G.Symbol] : ∃ w, Bounded G w := by
  let _ := Fintype.ofFinite G.Symbol
  let p := fun g => Fintype.card (G.input g) + 1
  exact ⟨univ.sup p, fun g => le_sup (f := p) (mem_univ g)⟩

variable {P : Book G S m}

def atom (x : Q) (hl : 1 < ℓ) (hp : Holds P c ℓ) (hw : Bounded G w)
    (j : J) (g : G.Symbol) (f : G.input g → Rule J m 1) :
    Trace P c ℓ w (.gate j g) f := by
  let p := fun a => (hp g a).choose
  have he (a) : Legal c ℓ (alphabetSpace G g) (P.recipe g) a (p a) := (hp g a).choose_spec
  let out := fun i => Rule.fromSlot j (fun a => (p a).sends i)
  let d := decision j p f (hw g)
  refine ⟨out, fun _ => d, ?_, ?_⟩
  · intro a
    simp only [Net.events, List.toFinset_cons, List.toFinset_nil, insert_empty_eq, paid,
      strikes, sum_singleton]
    exact ((p (slot a j)).charge (heat f a)).trans
      (Nat.add_le_add_right (he (slot a j)).1 _)
  intro a z hz
  rw [Book.grow, Net.path_index, Net.path, hz j (List.mem_singleton_self _)]
  by_cases h : d.run a = true
  · rw [ite_eq_left h]
    refine ⟨Fit.bad c _ _ x _, fun hc _ => ?_⟩
    have he := (hz j (List.mem_singleton_self j)).trans h
    exact False.elim (Bool.false_ne_true ((hc j).symm.trans he))
  rw [ite_eq_right h]
  obtain ⟨hn, ht⟩ := Signal.accept (s := p (slot a j)) (a := a) (f := f) hl
    (Bool.eq_false_iff.mpr h)
  exact ⟨Fit.good ht ((he _).2 hn), fun _ _ => rfl⟩

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
