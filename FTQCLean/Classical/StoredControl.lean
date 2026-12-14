/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Data.Bool.Basic

/-!
# Single corruption of independently stored control records

A corrupted *stored copy* is distinct from a fault before copying,
which may alter all copies. Two unlabelled copies cannot identify an
arbitrary single corruption, but three can. The voter is ideal.
-/

namespace FTQCLean.Classical.StoredControl

variable {A : Type}

/-- Majority vote, with arbitrary choice on three distinct inputs. -/
def vote [DecidableEq A] (a b c : A) : A := if a = b then a else c

/-- Two agreeing inputs at any pair of positions determine the result. -/
theorem vote_of_two [DecidableEq A] (a b c expected : A)
    (h : (a = expected ∧ b = expected) ∨ (a = expected ∧ c = expected) ∨
      (b = expected ∧ c = expected)) :
    vote a b c = expected := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [vote]

/-- An adversary may change either copy. The tuple `(a,b)` can then be
obtained from either truth. No decoder can identify both truths if the
underlying type is nontrivial. -/
theorem two_copies_require_subsingleton (decode : A × A → A)
    (h : ∀ trueValue badValue : A,
      decode (badValue, trueValue) = trueValue ∧
        decode (trueValue, badValue) = trueValue) :
    Subsingleton A :=
  ⟨fun a b => ((h a b).2).symm.trans (h b a).1⟩

/-- Voting after a shared overwrite cannot recover the former value. -/
theorem vote_after_shared_overwrite [DecidableEq A] (wrong : A) :
    vote wrong wrong wrong = wrong := by
  simp [vote]

end FTQCLean.Classical.StoredControl
