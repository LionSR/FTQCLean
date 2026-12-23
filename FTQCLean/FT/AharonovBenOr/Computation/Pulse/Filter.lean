/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Pulse.Stability

/-!
# Filtering the physical core while retaining the outgoing radii
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Seam

open PhysicalClock SupportedChannel

variable {W : Target.SetUp Q} {c : Code Q S} {v : Script H S S}
    {P : Book G S m} {R : Reader G S m}

variable {a : A → ℕ} {b : B → ℕ} {U : Space Q B A}
    {V : Space (words S Q) B A} {Y : Space Q (grid B S) (grid A S)} {D : Act Q B B}

theorem filter_terms [Nonempty Q] (hc : Corrects c q v) (hr : RecoveryRange c v)
    (hk : k ≤ q) (hb : ∀ i, b i ≤ k)
    (e : Fit c a b U V) (hd : CommutesOn U e.output D)
    {M : Act (words S Q) B A} (hm : M ∈ V) :
    (groupedRead c v B).adjoint.map D * M ∈
      across c a b e.input e.output (filtered D U) := by
  let T := across c a b e.input e.output (filtered D U)
  let E := (groupedRead c v B).adjoint.map D
  refine Submodule.span_induction (p := fun (N : Act (words S Q) B A) _ => E * N ∈ T)
    ?_ ?_ ?_ ?_ (e.inside hm)
  · rintro _ ⟨L, R, G, hl, hv, hg, rfl⟩
    unfold E
    rw [← Matrix.mul_assoc, hc.intertwines hr hk (hv.relax hb) hg hd]
    exact factor hl hv (filtered_mem _ hg)
  · rw [Matrix.mul_zero]
    exact T.zero_mem
  · intro x y _ _ hx hy
    rw [Matrix.mul_add]
    exact T.add_mem hx hy
  intro z x _ hx
  rw [Matrix.mul_smul]
  exact T.smul_mem z hx

def filter_fit [Nonempty Q] (hc : Corrects c q v) (hr : RecoveryRange c v)
    (hk : k ≤ q) (hb : ∀ i, b i ≤ k)
    (e : Fit c a b U (grouping Y)) (hd : CommutesOn U e.output D) :
    Fit c a b (filtered D U)
      (grouping (filtered ((compareBlocks c v B).adjoint.map D) Y)) where
  input := e.input
  output := e.output
  before := filtered_right e.before D
  after := filtered_left e.after hd
  inside := by
    rintro _ ⟨_, ⟨M, hm, rfl⟩, rfl⟩
    change blocks ((compareBlocks c v B).adjoint.map D * M) ∈ _
    rw [blocks_mul, grouped_pull]
    exact filter_terms hc hr hk hb e hd (blocks_mem hm)

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
