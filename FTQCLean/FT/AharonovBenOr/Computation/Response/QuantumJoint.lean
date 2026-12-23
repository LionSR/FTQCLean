/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Response.QuantumResponse
import FTQCLean.FT.AharonovBenOr.Computation.Book.RepeatedLink

/-!
# Good joint fault paths with physical voting through every level
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q ρ : ℕ}

open scoped ComplexOrder

open SupportedChannel

variable {P : Book G S m} {c : Code Q S} {v : Script H S S} {R : Reader G S m}
    {u : Net G J A B} {w : Terminal G J B} {D : O → Act Q B B} {g : Wire B Q → O}

variable [Nonempty S] [Finite O] [DecidableEq O] {C : Companion G}

theorem Corrects.sparse_joint [Nonempty Q] [Nonempty B]
    (hc : Corrects c q v) (hr : RecoveryRange c v) (hk : ρ + 1 ≤ q)
    (hp : P.LocalRule (cut c ρ) k) (hd : Consistent R c k ρ)
    (hc' : P.Aligned C) {u : Net G J start B} (hu : Completed C u)
    (e : B ↪ J) (f : Wire B Q → O)
    {a : J → Labels m r} (ha : ∀ j, Labels.Sparse k (a j)) :
    let w := (Terminal.root G e).compile P R r
    let b := P.compile r u
    ∀ (ht : (w.finish b).Timed) (d : (w.timeline b ht).Noise (flatten m r a)),
      born (f ∘ R.ballot r B) (((w.timeline b ht).operate (flatten m r a) d).map 1) =
        u.expected f := by
  intro w b ht d
  obtain ⟨K, T, hK, hT, hK', hT', he⟩ := w.timeline_cut b ht _ d
  have hw := sparse_observation hc hr hk hp hd u e f ha
  funext z
  rw [he, born, Net.expected, born, trace_dual, trace_dual, pull_comp,
    hw.pull_complete hT' (pull_one _ hT) (b.response_le _ hK'),
    hc.mixed_mass hr (by omega : ρ ≤ q) hp hc' hu ha hK',
    pull_one _ hK, region_identity, one_mul]

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
