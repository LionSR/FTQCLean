/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Response.QuantumRead

/-!
# Repeated contraction of physical readers at every depth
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

variable [Nonempty S]

theorem Observes.recursive [Nonempty Q] [Nonempty B]
    (hc : Corrects c q v) (hr : RecoveryRange c v) (hk : ρ + 1 ≤ q)
    (hp : P.LocalRule (cut c ρ) k) (hd : Consistent R c k ρ)
    {a : J → Labels m r} (hu : Observes w u (fun j => Labels.bad k (a j)) D g) :
    Observes (w.compile P R r) (P.compile r u) (flatten m r a)
      (fun z => (repeatedRead c v r B).adjoint.map (D z)) (g ∘ R.ballot r B) := by
  induction r generalizing J A B with
  | zero =>
    have he : (fun z => (repeatedRead c v 0 B).adjoint.map (D z)) = D := by
      funext z
      change (KrausFamily.single (1 : Act Q B B)).adjoint.map (D z) = _
      simp only [KrausFamily.map_apply, KrausFamily.adjoint, KrausFamily.single,
        Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one, Fintype.sum_unique]
    rw [he]
    exact hu
  | succ r ih =>
    have ht := Observes.step (a := fun j => Labels.bad k (descendants a j)) hc hr hk hp hd hu
    have he (z : O) : (repeatedRead c v (r + 1) B).adjoint.map (D z) =
        (repeatedRead c v r (grid B S)).adjoint.map
          ((compareBlocks c v B).adjoint.map (D z)) :=
      pull_comp (repeatedRead c v r (grid B S)) (compareBlocks c v B) _
    rw [funext he]
    exact ih (a := descendants a) ht

theorem sparse_observation [DecidableEq O] [Nonempty Q] [Nonempty B]
    (hc : Corrects c q v) (hr : RecoveryRange c v) (hk : ρ + 1 ≤ q)
    (hp : P.LocalRule (cut c ρ) k) (hd : Consistent R c k ρ)
    (u : Net G J A B) (e : B ↪ J) (f : Wire B Q → O)
    {a : J → Labels m r} (ha : ∀ j, Labels.Sparse k (a j)) :
    Observes ((Terminal.root G e).compile P R r) (P.compile r u) (flatten m r a)
      (fun z => (repeatedRead c v r B).adjoint.map (test f z)) (f ∘ R.ballot r B) :=
  Observes.recursive (a := a) hc hr hk hp hd (initial_test _ _ _ ha)

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
