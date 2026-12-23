/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Hardware.Dimension.Fault
import FTQCLean.FT.AharonovBenOr.Network.Basis.Sparse

/-!
# Transport through the pure completion of a mixed circuit

Only the compressed comparison is asserted to have Kraus operators in
the smaller path. The actual large-alphabet evolution may leak, and
the protected mixed circuit is never assumed to be pure.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F S : Ports} {G H K : Alphabet Q} {J O : Type}
    {s t w d m k r b : ℕ} {μ η ε δ q : ℝ}
variable {T X : Ports}

variable (a : Adapter Q T)

theorem Extension.guard {i : A → C} {o : B → D} {u : Net G J A B} {v : Net G J C D}
    (h : Extension i o u v) : Extension i o (u.guard a) (v.guard a) := by
  induction h with
  | same => exact Extension.same _
  | sink h => exact Extension.sink h
  | thenDo _ _ e f => exact e.thenDo f
  | both _ _ e f => exact e.both f
  | attach _ w e => exact e.attach (w.guard a)
  | wires _ j k l m x y e => exact e.wires j k l m x y
  | reroute _ j k x y e => exact e.reroute j k x y

theorem Link.compress {o : B → C} {L : Device T A B} {R : Device T A C}
    (h : Link id o L R) : Link id o (a.compress L) (a.compress R) := by
  intro M
  rw [a.compress_pull, a.compress_pull, a.unpack_expose, h, expose_id, expose_id]

namespace Entrance

variable {P : Book G S m} {L : Reader G S m} {D : Companion G}
    [Nonempty S] [Nonempty A] {e : A ↪ J}
    {u : Net G J A B} {v : Net G J A C} {o : B → C} {p : J → Labels m r}

theorem lifted_guard (h : Shadow D id o u v) (hp : P.Aligned D)
    (d : Hardware (G.guard a) (sites m r J)) :
    Lifted P L r e v o p
      (a.compress (((compile P L r e u).guard a).run (flatten m r p) d)) := by
  let b := flatten m r p
  let w := compile P L r e v
  have hm := ((compile_shadow h hp e L r).extension.guard a).run b d
  refine ⟨_, cross_pull _ (a.compress_path w b d), ?_⟩
  exact fun M => (hm.compress a M).trans (expose_id _)

end Entrance

end

end FTQCLean.AharonovBenOr.LevelReduction
