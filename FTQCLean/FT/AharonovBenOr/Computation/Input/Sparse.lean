/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Input.Probability
import FTQCLean.FT.AharonovBenOr.Network.Basis.Sparse
import FTQCLean.FT.AharonovBenOr.Computation.Response.QuantumJoint

/-!
# Sparse joint noise and sparse masked replacements through the same terminal
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q radius : ℕ}

open scoped ComplexOrder

open Entrance

variable {P : Book G S m} {c : Code Q S} {v : Script H S S}
    {e : A ↪ J} {L R : Reader G S m} {x : Wire A Q} {β : A → Bool}

open SupportedChannel

variable [Nonempty Q] [Nonempty S] [Nonempty A] [Nonempty B] [Finite O] [DecidableEq O]
    {D : Companion G} {u : Net G J A B} {a : J → Labels m r}

theorem Corrects.loaded_joint
    (hc : Corrects c q v) (hr : RecoveryRange c v) (hk : radius + 1 ≤ q)
    (hp : P.LocalRule (cut c radius) k) (hl : Loads L c k radius) (hd : Consistent R c k radius)
    (hp' : P.Aligned D) (hu : Completed D u) (e : A ↪ J) (o : B ↪ J)
    (x : Wire A Q) (f : Wire B Q → O) (ha : ∀ j, Labels.Sparse k (a j)) :
    let t := (Terminal.root G o).compile P R r
    let b := compile P L r e u
    ∀ (ht : (t.finish b).Timed) (d : (t.timeline b ht).Noise (flatten m r a)),
      born (f ∘ R.ballot r B) (((t.timeline b ht).operate (flatten m r a) d).map
        (density (repetition S r x))) = expected u x f := by
  intro t b ht d
  obtain ⟨K, T, hK, hT, hK', hT', he⟩ := t.factor b ht _ d
  have hv := sparse_observation hc hr hk hp hd u o f ha
  have hb := compile_prefixed P L r e u (flatten m r a)
  obtain ⟨_, _, _, hw, hs⟩ := hu
  rw [he]
  refine hc.loaded_output hr (by omega : radius ≤ q) hp hl hw hs ha hK
    (lifted_joint hs hp' hK') f _ (fun z => ?_) x
  rw [pull_comp]
  exact hv.before_loader hT' (pull_one _ hT) hb (b.response_le _ hK') z

theorem Corrects.loaded_replaced
    (hc : Corrects c q v) (hr : RecoveryRange c v) (hk : radius + 1 ≤ q)
    (hp : P.LocalRule (cut c radius) k) (hl : Loads L c k radius) (hd : Consistent R c k radius)
    (hp' : P.Aligned D) (hu : Completed D u) (e : A ↪ J) (o : B ↪ J)
    (x : Wire A Q) (f : Wire B Q → O) (ha : ∀ j, Labels.Sparse k (a j))
    (d : Hardware G (sites m r J)) :
    let t := (Terminal.root G o).compile P R r
    let b := compile P L r e u
    born (f ∘ R.ballot r B) (((t.finish b).run (flatten m r a) d).map
      (density (repetition S r x))) = expected u x f := by
  intro t b
  have hv := sparse_observation hc hr hk hp hd u o f ha
  have hb := compile_prefixed P L r e u (flatten m r a)
  obtain ⟨_, _, _, hw, hs⟩ := hu
  exact hc.loaded_output hr (by omega : radius ≤ q) hp hl hw hs ha (b.run_tp _ d)
    (lifted_local hs hp' d) f _ (hv.prior hb d) x

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
