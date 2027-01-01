/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Factory.Source.Leaf

/-!
# A grown source and its physical fault budget

The encoder and the four fault embeddings at each stage are fixed
before sampling. A fault in the encoder permits any initial patch.
All other failures are defined by the four minimum-weight decoders,
prior to sampling any measurement records.
-/

open Finset Matrix SurfaceComputation PatchRegister SurfaceUniversal
open ComposableFT (clusterBound)

namespace LatticeSurgery.Seam.Parallel.Register.Factory

open Logical


open SurfaceGrowth SurfaceDelivery

variable {Ω Loc : Type} [DecidableEq Loc] {path : Ω → Finset Loc}
  {K m r : ℕ} {p N₀ : ℝ}

structure Source (path : Ω → Finset Loc) (N₀ : ℝ) (K : ℕ) where
  encoder : Finset Loc
  size : (#encoder : ℝ) ≤ N₀
  damaged : Ω → PatchWord 1 → ℂ
  lines : Ω → Expansion.History K
  emb : (i : Fin K) → StageEmb Loc i.val
  fits : ∀ i ω, ((lines ω i).x₁.map (emb i).eX₁ ⊆ path ω) ∧
    ((lines ω i).z₁.map (emb i).eZ₁ ⊆ path ω) ∧
    ((lines ω i).x₂.map (emb i).eX₂ ⊆ path ω) ∧
    ((lines ω i).z₂.map (emb i).eZ₂ ⊆ path ω)

namespace Source

variable (s : Source path N₀ K)

noncomputable def region : Finset Loc :=
  s.encoder ∪ univ.biUnion fun i => (s.emb i).region

def Hit (ω : Ω) : Prop := ∃ l ∈ s.encoder, l ∈ path ω

def Bad (ω : Ω) : Prop := s.Hit ω ∨ ∃ i, (s.lines ω i).Bad

open scoped Classical in
noncomputable def sample (ω : Ω) : Draw (Patch (K + 1)) :=
  Expansion.leaf (s.lines ω) (if s.Hit ω then s.damaged ω else magicPatch 1)

omit [DecidableEq Loc] in
theorem delivers {ω : Ω} (ok : ¬ s.Bad ω) : (s.sample ω).Ensures Patch.Perfect := by
  simp only [Bad, not_or, not_exists] at ok
  rw [sample, ite_eq_right ok.1]
  exact Expansion.leaf_correct _ ok.2

private theorem stage_budget (hp : 0 ≤ p) (hr : 2 * Real.exp 1 * 20 * Real.sqrt p ≤ 1 / 4)
    (i : Fin K) :
    Witnessed path (fun _ => p) (s.emb i).region (fun ω => (s.lines ω i).Bad)
      (clusterBound (Stage.vol (i + 1) (i + 2) (i + 1)) 20 (i + 1 + 1) p) := by
  let F := Expansion.stage (fun ω => s.lines ω i) (fun _ => 0)
  exact F.witnessed (s.emb i).eX₁ (s.emb i).eZ₁ (s.emb i).eX₂ (s.emb i).eZ₂ hp
    (by linarith) (fun ω => (s.fits i ω).1) (fun ω => (s.fits i ω).2.1)
    (fun ω => (s.fits i ω).2.2.1) (fun ω => (s.fits i ω).2.2.2)

/-- The full growth budget, including any fault of the distance-two encoder. -/
theorem witnessed (hp : 0 ≤ p) (hr : 2 * Real.exp 1 * 20 * Real.sqrt p ≤ 1 / 4) :
    Witnessed path (fun _ => p) s.region s.Bad (injWeight N₀ p) := by
  have h1 : Witnessed path (fun _ => p) s.encoder s.Hit (∑ _ ∈ s.encoder, p) :=
    Witnessed.ofAnyFault s.encoder fun _ h => h
  have h2 := Witnessed.biUnion (path := path) (ρ := fun _ => p) (fun _ => hp) univ
    (R := fun i : Fin K => (s.emb i).region) (E := fun i ω => (s.lines ω i).Bad)
    (b := fun i => clusterBound (Stage.vol (i + 1) (i + 2) (i + 1)) 20 (i + 1 + 1) p)
    fun i _ => s.stage_budget hp hr i
  refine (h1.or (fun _ => hp) h2).mono subset_rfl ?_ ?_
  · intro ω h
    rcases h with he | ⟨i, hi⟩
    · exact Or.inl he
    · exact Or.inr ⟨i, mem_univ i, hi⟩
  · rw [sum_const, nsmul_eq_mul]
    have ha := ComposableFT.sum_clusterBound_le K (N₀ := N₀) 20 (by norm_num)
      (fun k => (Stage.vol (k + 1) (k + 2) (k + 1) : ℝ)) (fun k => k + 1 + 1) hp
      (by norm_num : (0 : ℝ) ≤ 384) (by exact_mod_cast hr) (fun _ _ => by positivity)
      (fun k _ => vol_linear k) (fun _ _ => le_rfl)
    rw [Fin.sum_univ_eq_sum_range
      (fun k => clusterBound (Stage.vol (k + 1) (k + 2) (k + 1)) 20 (k + 1 + 1) p)]
    push_cast at ha
    exact (add_le_add_left (mul_le_mul_of_nonneg_right s.size hp) _).trans ha

end Source

end LatticeSurgery.Seam.Parallel.Register.Factory
