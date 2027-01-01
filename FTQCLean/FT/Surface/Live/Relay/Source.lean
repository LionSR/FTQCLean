/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Live.Relay.Strokes

/-!
# A physical witness for the live raw source

The same four minimum-weight decoders can be used in the proof,
adding the inherited and destructive-terminal errors at the two
ends of each strip. Both error types share their data addresses.
The comparison source is only used to count bad histories. The
actual ket and private tape are given by the live growth circuit.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Relay

open Logical Bell

open Sweep.Latency.Concurrent.Live (q rate small)
open SurfaceDelivery (injWeight)
open SurfaceGrowth Layout
open Memory.Extraction (Stamp leafPlan LeafDraw GrowthDraw)
open Expansion.Lines (addZeros addPluses)

namespace Ledger.Growth

theorem along {P Q X V : Type} [Fintype P] [Fintype X] {T : ℕ}
    {f : FrameDem.Fault P X T → F2} {e : FrameDem.Fault P X T ↪ V} {S : Finset V}
    (g : Q ↪ P) (a : Q → F2) (b : P → F2) (old : (F2.support f).map e ⊆ S)
    (start : ∀ u, a u ≠ 0 → e (.inl (0, g u)) ∈ S)
    (stop : ∀ u, b u ≠ 0 → e (.inl (Fin.last (T + 1), u)) ∈ S) :
    (F2.support (edges f (Strip.extendWord g a) b)).map e ⊆ S := by
  apply fits_map
  intro l hl
  rcases edges_support _ _ _ l (F2.mem_support.mp hl) with h|⟨u, rfl, h⟩|⟨u, rfl, h⟩
  · exact old (mem_map_of_mem e (F2.mem_support.mpr h))
  · obtain ⟨v, rfl, hv⟩ := Strip.extend_has g a h
    exact start v hv
  · exact stop u h

variable {Ω : Type} {K : ℕ}
  (path : Ω → Finset (SeedSpace K)) (mk : Ω → SeedSpace K → Stamp)

noncomputable def plain := (labels mk).leaf (original path) (leafPlan K) (.refl _)

theorem plain_eq (ω : Ω) (i : Fin K) :
    (plain path mk).lines ω i = GrowthDraw.lines (stages path mk ω i).scans :=
  (labels mk).stage_eq (original path) (leafPlan K) (.refl _)
    (Memory.Extraction.Plan.Part.refl _) ω i

abbrev emb (i : Fin K) := stageEmb (B := 24) i (.refl _)

noncomputable def source : Source (effective path) 25 K where
  encoder := univ.map (left (Fin 25) _)
  size := by simp
  damaged ω := Raw.Idle.run (leaf path mk ω).raw
  lines ω := Stages.lines (stages path mk ω)
  emb := emb
  fits i ω := by
    have h := (plain path mk).fits i ω
    rw [plain_eq] at h
    let s := stages path mk ω i
    let a := Stages.frame (stages path mk ω) i.val i.isLt.le
    exact ⟨along (addZeros i.val) a.1 s.left.arrive.1 (h.1.trans (sub path mk ω))
        (fun _ t => start_first path mk ω i (Or.inl t))
        (fun _ t => end_first path mk ω i (Or.inl t)),
      along (addZeros i.val) a.2 s.left.arrive.2 (h.2.1.trans (sub path mk ω))
        (fun _ t => start_first path mk ω i (Or.inr t))
        (fun _ t => end_first path mk ω i (Or.inr t)),
      along (addPluses i.val) s.left.release.1 s.right.arrive.1 (h.2.2.1.trans (sub path mk ω))
        (fun _ t => start_second path mk ω i (Or.inl t))
        (fun _ t => end_second path mk ω i (Or.inl t)),
      along (addPluses i.val) s.left.release.2 s.right.arrive.2 (h.2.2.2.trans (sub path mk ω))
        (fun _ t => start_second path mk ω i (Or.inr t))
        (fun _ t => end_second path mk ω i (Or.inr t))⟩

theorem raw_hit (ω : Ω) (h : (leaf path mk ω).raw ≠ 0) : (source path mk).Hit ω := by
  by_contra miss
  apply h
  funext a
  apply (labels mk).stamp_zero (original path) (leafPlan K)
  intro hit
  exact miss ⟨_, mem_map_of_mem (left (Fin 25) _) (mem_univ (Raw.Idle.index a)),
    sub path mk ω hit⟩

theorem bound {ρ : SeedSpace K → ℝ} (hρ : ∀ l, 0 ≤ ρ l) (hp : ∀ l, ρ l ≤ rate) :
    Witnessed path ρ univ (fun ω => (leaf path mk ω).Bad) (injWeight 25 q) := by
  have hq : 0 ≤ q := by unfold q; positivity
  have w := (source path mk).witnessed hq (below (by norm_num) hq small).2.1
  refine ((relation K).transfer path hρ hq (by unfold q; norm_num) ?_
    (fun _ => subset_rfl) w).mono subset_rfl ?_ le_rfl
  · intro l
    rw [pulse_count]
    apply (hp l).trans
    change q ^ 17 / 434 ≤ q ^ 17 / ((357 + 4 * 11 : ℕ) : ℝ)
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by norm_num)
  · intro ω h
    exact h.imp (raw_hit path mk ω) id

end Ledger.Growth

end LatticeSurgery.Seam.Parallel.Register.Factory.Relay
