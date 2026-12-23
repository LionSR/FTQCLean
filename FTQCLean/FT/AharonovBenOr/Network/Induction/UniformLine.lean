/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Induction.Stripe

/-!
# One symbol per physical site, allowing irreversible channels

A destructive discard uses a whole line of one-letter discard
vertices. The address set is computed from the circuit syntax.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {A B C D E F Q X Y Z : Ports}

variable {G : Alphabet Q} {m : ℕ} {S : Ports}

def vertexColumn (g : G.Symbol) (j : one ↪ Fin m) :
    Stage G m one (G.input g) (G.output g) :=
  .wires (.gate (j ()) g) (loneColumn _) (loneColumn _)

theorem vertex_tick (g : G.Symbol) (j : one ↪ Fin m) :
    Tick j (vertexColumn g j) where
  once := List.nodup_singleton _
  used x := by
    rw [vertexColumn, Net.events, Net.events, List.mem_singleton]
    exact ⟨fun hx => ⟨(), hx.symm⟩, fun ⟨_, hi⟩ => hi.symm⟩
  timed := trivial
  ticks := rfl
  space := by
    rw [vertexColumn, Net.space, Net.space]
    change _ = Fintype.card Unit * _
    rw [Fintype.card_unit, one_mul]

def symbolStripe (g : G.Symbol) : (n : ℕ) → (stripe n ↪ Fin m) →
    Stage G m (stripe n) (G.input g) (G.output g)
  | 0, j => vertexColumn g j
  | n + 1, j => joinColumns (symbolStripe g n (leftSlots j)) (vertexColumn g (rightSlots j))

theorem symbolStripe_tick (g : G.Symbol) (n : ℕ) (j : stripe n ↪ Fin m) :
    Tick j (symbolStripe g n j) := by
  induction n with
  | zero => exact vertex_tick g j
  | succ n ih => exact Tick.join (S := stripe n) (T := one) j (ih _) (vertex_tick _ _)

variable [Nonempty S]

def lineOf (g : G.Symbol) (j : S ↪ Fin m) : Stage G m S (G.input g) (G.output g) :=
  let e := stripeOrder S
  rewireColumns e (symbolStripe g _ (e.symm.toEmbedding.trans j))

theorem line_tick (g : G.Symbol) (j : S ↪ Fin m) : Tick j (lineOf g j) := by
  let e := stripeOrder S
  exact (symbolStripe_tick g _ (e.symm.toEmbedding.trans j)).rewire e j
    (fun i => congrArg j (e.symm_apply_apply i))

end

end FTQCLean.AharonovBenOr.LevelReduction
