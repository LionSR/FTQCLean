/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Read.Install

/-!
# The local boundary obligation for a repeated input

The same reserved slots used for outputs can be used before the
first working period. Incoming discrepancies and new loader faults
are charged to one address mask. The incoming word can be any word
agreeing with the supplied data on every unmarked coordinate.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F H K S : Ports} {G : Alphabet Q} {J O : Type}

variable {m k r : ℕ} {P : Book G S m} {c : Coding Q S}
def LinearWrites (c : Coding Q S) : Prop :=
  c.cut.write 0 ∧
  (∀ E F, c.cut.write E → c.cut.write F → c.cut.write (E + F)) ∧
  ∀ (a : ℂ) E, c.cut.write E → c.cut.write (a • E)

namespace Reader

def Emits (c : Coding Q S) (x : Wire S Q) (a : Q) (T : Act Q S S) : Prop :=
  ∃ E : Mat (words S Q) Q, c.cut.write E ∧ ∀ y, T y x = E y a

def Writes (L : Reader G S m) (c : Coding Q S) (k : ℕ) : Prop :=
  ∀ h, tally h ≤ k → ∀ T ∈ L.body.path h, ∀ (x : Wire S Q) (a : Q),
    Off (h ∘ L.last) x (fun _ => a) → Emits c x a T

def Supplies (c : Coding Q S) (k : ℕ) (u : Script G S S) : Prop :=
  ∀ (n : ℕ) (s : Finset S), s.card + n ≤ k → ∀ T, Branch u n T →
    ∀ (x : Wire S Q) (a : Q), (∀ i ∉ s, x i = a) → Emits c x a T

theorem writes_of_supplies (L : Reader G S m) (hc : LinearWrites c)
    (h : Supplies c k L.body.forget) : L.Writes c k := by
  intro b hb T ht x a hx
  rw [Net.path_eq_span_histories _ _ L.once] at ht
  refine Submodule.span_induction (p := fun M _ => Emits c x a M) ?_ ?_ ?_ ?_ ht
  · rintro _ ⟨d, i, rfl⟩
    have hn := (L.shared b).trans hb
    refine h (L.body.fired b) (L.damaged b) (by omega) _ (L.body.run_branch b d i) x a ?_
    intro j hj
    exact hx j (by simpa [damaged] using hj)
  · exact ⟨0, hc.1, fun _ => rfl⟩
  · rintro M N _ _ ⟨E, he, hm⟩ ⟨F, hf, hn⟩
    refine ⟨E + F, hc.2.1 _ _ he hf, ?_⟩
    intro y
    exact congrArg₂ (· + ·) (hm y) (hn y)
  · rintro z M _ ⟨E, he, hm⟩
    refine ⟨z • E, hc.2.2 _ _ he, ?_⟩
    intro y
    exact congrArg (z • ·) (hm y)

end Reader

end

end FTQCLean.AharonovBenOr.LevelReduction
