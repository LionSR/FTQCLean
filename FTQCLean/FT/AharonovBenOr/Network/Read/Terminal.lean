/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Read.Slots

/-!
# Compiling the physical end of a computation

At level zero one measures the outputs of the source directly.
Substitution grows each existing operation and appends one decoder
per terminal symbol. A terminal name is a placeholder for a future
decoder and never appears as a hardware fault location.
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

structure Terminal (G : Alphabet Q) (J : Type) (B : Ports) where
  body : Option (Net G J B B)
  marks : B ↪ J

variable {R : Reader G S m}

namespace Terminal

variable (v : Terminal G J B)

def finish (u : Net G J A B) : Net G J A B :=
  match v.body with
  | none => u
  | some t => u.thenDo t

def emerge (h : J → Bool) (U : Space Q B A) : Space Q B A :=
  match v.body with
  | none => U
  | some t => serial (t.path h) U

def expand (P : Book G S m) (R : Reader G S m) [Nonempty B] :
    Terminal G (J × Fin m) (grid B S) where
  body := some (match v.body with
    | none => (R.panel v.marks).net
    | some t => (P.grow t).thenDo (R.panel v.marks).net)
  marks := R.below v.marks

theorem finish_expand (P : Book G S m) (R : Reader G S m) [Nonempty B]
    (u : Net G J A B) :
    (v.expand P R).finish (P.grow u) =
      match v.body with
      | none => (P.grow u).thenDo (R.panel v.marks).net
      | some t => (P.grow u).thenDo ((P.grow t).thenDo (R.panel v.marks).net) := by
  cases v with | mk body _ => cases body <;> rfl

variable [DecidableEq O]

structure Records (u : Net G J A B) (h : J → Bool)
    (f g : Wire B Q → O) : Prop where
  ready : Stable (u.path h) f ∨ ∀ j, h j = false
  report : ∀ z x, Populated (v.emerge h (selected f z (u.path h))) x →
    ∀ y, Off (h ∘ v.marks) x y → g y = z

theorem initial (u : Net G J A B) (e : B ↪ J) (f : Wire B Q → O)
    {h : J → Bool} (hh : ∀ j, h j = false) :
    (Terminal.mk (G := G) none e).Records u h f f := by
  refine ⟨Or.inr hh, ?_⟩
  intro z x hx y hy
  rw [← show x = y from funext fun i => hy i (hh _)]
  change Populated (selected f z (u.path h)) x at hx
  obtain ⟨_, ⟨M, _, rfl⟩, a, ha⟩ := hx
  change (test f z * M) x a ≠ 0 at ha
  by_contra hn
  simp [test, Matrix.diagonal_mul, hn] at ha

end Terminal

end

end FTQCLean.AharonovBenOr.LevelReduction
