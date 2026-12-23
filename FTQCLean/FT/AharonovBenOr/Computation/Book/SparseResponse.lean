/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Book.LevelReduction

/-!
# Sparse physical responses with untouched reference systems
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q ρ : ℕ}

open scoped ComplexOrder

variable {P : Book G S m} {c : Code Q S} {v : Script H S S}
variable {a : J → Labels m r} {u : Net G J A B}
    {L : Pull Q (region S r A) (region S r B)}

theorem Corrects.compress (hc : Corrects c q v) (hk : ρ ≤ q)
    (hp : P.LocalRule (cut c ρ) k) (x : Q) (ha : ∀ j, Labels.Sparse k (a j))
    (hl : L ∈ (P.compile r u).response (flatten m r a)) :
    (repeatedEncode c r A).adjoint.map.comp (L.comp (repeatedRead c v r B).adjoint.map) ∈
      LevelReduction.cross (u.path (fun _ => false)) := by
  refine cross_enclose _ _ ?_ ((Net.response_le _ _) hl)
  intro M hm i j
  have he : (fun y => Labels.bad k (a y)) = (fun _ => false) := funext ha
  exact he ▸ hc.recursive hk hp x r u a M hm i j

theorem Corrects.pure (hc : Corrects c q v) (hk : ρ ≤ q)
    (hp : P.LocalRule (cut c ρ) k) (x : Q) (hu : u.Simple)
    (ha : ∀ j, Labels.Sparse k (a j))
    (hl : L ∈ (P.compile r u).response (flatten m r a)) :
    ∃ z : ℂ, (repeatedEncode c r A).adjoint.map.comp
      (L.comp (repeatedRead c v r B).adjoint.map) = z • u.ideal.adjoint.map :=
  cross_pure u.ideal u.ideal_tp x u.ideal_mem (u.simple_thin hu)
    (hc.compress hk hp x ha hl)

theorem encode_trace (c : Code Q S) (r : ℕ)
    (M : Act Q (region S r start) (region S r start)) :
    ((repeatedEncode c r start).adjoint.map M).trace = M.trace := by
  have he := (repeatedEncode c r start).trace_map_mul 1 M
  rwa [repeated_closed, Matrix.one_mul, Matrix.one_mul, eq_comm] at he

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
