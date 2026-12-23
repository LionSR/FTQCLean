/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Read.Step
import FTQCLean.FT.AharonovBenOr.Network.Circuit.Expansion

/-!
# Every level of decoding on the same physical record

The ordinary computation and the decoder use disjoint subtrees
of the one address ledger. No independence is imposed on them.
The second report here is a recursive classical vote.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F H K S : Ports} {G : Alphabet Q} {J O : Type}

variable {m k r : ℕ} {P : Book G S m} {c : Coding Q S}
open SupportedChannel

variable {α : A → Bool} {β : B → Bool} {δ : C → Bool}
    {U : Space Q B A} {V : Space (words S Q) B A}

instance grid_nonempty [Nonempty B] [Nonempty S] : Nonempty (grid B S).Carrier :=
  inferInstanceAs (Nonempty (B × S))

def Reader.ballot (R : Reader G S m) :
    (r : ℕ) → (B : Ports) → Wire (region S r B) Q → Wire B Q
  | 0, _ => id
  | r + 1, B => voted R.vote ∘ R.ballot r (grid B S)

namespace Terminal

variable [Nonempty S] {R : Reader G S m}

def compile (P : Book G S m) (R : Reader G S m) :
    (r : ℕ) → {J : Type} → {B : Ports} → [Nonempty B] → Terminal G J B →
      Terminal G (sites m r J) (region S r B)
  | 0, _, _, _, v => v
  | r + 1, _, _, _, v => compile P R r (v.expand P R)

variable [Nonempty B] [DecidableEq O]

theorem Records.recursive (l : P.LocalRule c.cut k) (hc : c.Margin) (hr : R.Correct c k)
    {v : Terminal G J B} {u : Net G J A B} {a : J → Labels m r} {f g : Wire B Q → O}
    (hu : v.Records u (fun j => Labels.bad k (a j)) f g) :
    (v.compile P R r).Records (P.compile r u) (flatten m r a)
      (f ∘ c.outcome r B) (g ∘ R.ballot r B) := by
  induction r generalizing J A B with
  | zero => exact hu
  | succ r ih =>
    have h' := Records.more (h := fun j => Labels.bad k (descendants a j)) l hc hr hu
    exact ih (a := descendants a) h'

theorem sparse (l : P.LocalRule c.cut k) (hc : c.Margin) (hr : R.Correct c k)
    (u : Net G J A B) (e : B ↪ J) (f : Wire B Q → O)
    {a : J → Labels m r} (ha : ∀ j, Labels.Sparse k (a j)) :
    ((Terminal.mk (G := G) none e).compile P R r).Records (P.compile r u)
      (flatten m r a) (f ∘ c.outcome r B) (f ∘ R.ballot r B) :=
  Records.recursive (a := a) l hc hr (initial _ _ _ ha)

end Terminal

end

end FTQCLean.AharonovBenOr.LevelReduction
