/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Book.ReplacedMap

/-!
# Full channel agreement through discard for arbitrary encoded inputs
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q ρ : ℕ}

open scoped ComplexOrder

variable {P : Book G S m} {c : Code Q S} {v : Script H S S}
    {u : Net G J A B} {a : J → Labels m r} {D : Companion G}

theorem visible_trace {o : B → F} {K : Device Q A B} {L : Device Q A F}
    (h : Link id o K L) (M : Act Q A A) (N : Act Q B B) :
    (L.map M * expose o N).trace = (K.map M * N).trace := by
  rw [L.trace_map_mul, K.trace_map_mul, h, expose_id]

theorem visible_channel {o : B → F} {K T : Device Q A B} {L R : Device Q A F}
    (h : Link id o K L) (e : Link id o T R) (he : L.map = R.map) : K.map = T.map := by
  apply LinearMap.ext
  intro M
  ext i j
  have hx := visible_trace h M (Matrix.single j i 1)
  rw [he, visible_trace e, Matrix.trace_mul_single, Matrix.trace_mul_single] at hx
  simpa using hx.symm

theorem Corrects.replaced_channel [Nonempty Q] (hc : Corrects c q v)
    (hr : RecoveryRange c v) (hk : ρ ≤ q) (hp : P.LocalRule (cut c ρ) k)
    (hu : Completed D u) (ha : ∀ j, Labels.Sparse k (a j))
    (d : Hardware G (sites m r J)) :
    (decodedRun c v P u a d).map = u.ideal.map := by
  obtain ⟨_, o, w, hw, e⟩ := hu
  have he : Link id o u.ideal w.ideal := e.extension.run _ _
  exact visible_channel (hr.run_link e.extension (visible_injection e) P a d)
    he (hc.simple_run hr hk hp hw ha d)

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
