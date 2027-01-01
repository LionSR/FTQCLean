/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Factory.Distillation.Parity
import FTQCLean.FT.Surface.Factory.Distillation.Consume

/-!
# Fifteen physical phase injections

Each occurrence has its own reserved addresses for computing the parity,
consuming its child and undoing the parity. The factors can depend on
the entire private transcript. Their supports are contained in the set
of imperfect children, independently of that transcript.
-/

open Finset Matrix SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory

open Logical

variable {m : ℕ}

abbrev SegmentAddr := MoveAddr ⊕ Fin 8 ⊕ MoveAddr
abbrev DataAddr := QRM15Point × SegmentAddr

noncomputable def segment (D : SegmentAddr → Cycle m) (u : QRM15Point) (p : Patch m) :
    Run 6 m Unit :=
  (compute (fun j => D (.inl j)) u).thenDo <|
    (consume (fun j => D (.inr (.inl j))) (0 : Fin 5) p).thenDo <|
      compute (fun j => D (.inr (.inr j))) u

noncomputable def contribution (u : QRM15Point) (f : F2 → ℂ) (z : Word) : ℂ :=
  let t := query u (z 0) (tail z)
  tPhase ^ t.val * f t

theorem uncompute (u : QRM15Point) (f : F2 → ℂ) (ψ : Wave) :
    alter (mask u) (damp 0 (fun t => tPhase ^ t.val * f t) (alter (mask u) ψ)) =
      fun z => contribution u f z * ψ z := by
  funext z
  rw [alter, damp, alter, move_self, contribution]
  simp only [move, mask, join_head, query, ← add_assoc, add_comm (z 0) 1]

theorem segment_tracks {D : SegmentAddr → Cycle m} (ok : ∀ j, (D j).Good)
    (u : QRM15Point) (p : Patch m) (ψ : Wave) :
    (segment D u p).Tracks (encode m ψ) (fun _ v =>
      ∃ f : F2 → ℂ, (p.Perfect → f = 1) ∧ v = encode m (fun z => contribution u f z * ψ z)) := by
  refine (compute_lands (D := fun j => D (.inl j)) (fun j => ok (.inl j)) u ψ).then_tracks ?_
  refine Process.Tracks.bind (consume_tracks (D := fun j => D (.inr (.inl j)))
    (fun j => ok (.inr (.inl j))) _ p _) ?_
  rintro _ _ ⟨f, hf, rfl⟩
  refine (compute_lands (D := fun j => D (.inr (.inr j)))
    (fun j => ok (.inr (.inr j))) u _).tracks ?_
  exact fun _ => ⟨f, hf, by rw [uncompute]⟩

abbrev Children (m : ℕ) := QRM15Point → Patch m

noncomputable def accumulate (D : DataAddr → Cycle m) (p : Children m) :
    List QRM15Point → Run 6 m Unit
  | [] => Process.ret _ ()
  | u :: l => (accumulate D p l).thenDo (segment (fun j => D (u, j)) u (p u))

noncomputable def product (S : Finset QRM15Point) (f : Factors) (ψ : Wave) : Wave :=
  fun z => (∏ u ∈ S, contribution u (f u) z) * ψ z

def Supported (p : Children m) (f : Factors) : Prop := ∀ u, (p u).Perfect → f u = 1

private theorem prod_insert_update (S : Finset QRM15Point) (f : Factors) (ψ : Wave)
    (u : QRM15Point) (g : F2 → ℂ) (h : u ∉ S) :
    product (insert u S) (Function.update f u g) ψ =
      fun z => contribution u g z * product S f ψ z := by
  funext z
  rw [product, Finset.prod_insert h, Function.update_self, product, mul_assoc]
  congr 2
  refine prod_congr rfl fun i hi => ?_
  rw [Function.update_of_ne (ne_of_mem_of_not_mem hi h)]

theorem accumulate_tracks {D : DataAddr → Cycle m} (ok : ∀ j, (D j).Good)
    (p : Children m) (l : List QRM15Point) (hl : l.Nodup) (ψ : Wave) :
    (accumulate D p l).Tracks (encode m ψ) (fun _ v =>
      ∃ f : Factors, Supported p f ∧ v = encode m (product l.toFinset f ψ)) := by
  induction l with
  | nil =>
    rw [accumulate]
    refine (Process.lands_ret _ _).tracks fun _ => ⟨1, fun _ _ => rfl, ?_⟩
    congr 1
    funext z
    simp [product]
  | cons u l ih =>
    obtain ⟨hu, hn⟩ := List.nodup_cons.mp hl
    rw [accumulate, Process.thenDo]
    refine (ih hn).bind ?_
    rintro _ _ ⟨f, hf, rfl⟩
    intro r
    obtain ⟨v, a, ⟨g, hg, he⟩, ha⟩ := segment_tracks
      (D := fun j => D (u, j)) (fun j => ok (u, j)) u (p u) (product l.toFinset f ψ) r
    refine ⟨v, a, ⟨Function.update f u g, ?_, ?_⟩, ha⟩
    · intro i hi
      by_cases h : i = u
      · subst i
        exact (Function.update_self ..).trans (hg hi)
      · exact (Function.update_of_ne h ..).trans (hf i hi)
    · rw [List.toFinset_cons, prod_insert_update _ _ _ _ _ (by simpa using hu), he]

noncomputable def phases (D : DataAddr → Cycle m) (p : Children m) : Run 6 m Unit :=
  accumulate D p univ.toList

theorem phases_tracks {D : DataAddr → Cycle m} (ok : ∀ j, (D j).Good)
    (p : Children m) (ψ : Wave) :
    (phases D p).Tracks (encode m ψ) (fun _ v =>
      ∃ f : Factors, Supported p f ∧
        v = encode m (fun z => amplitude f (z 0) (tail z) * ψ z)) := by
  have h := accumulate_tracks ok p univ.toList (Finset.nodup_toList _) ψ
  rw [Finset.toList_toFinset] at h
  exact h

end LatticeSurgery.Seam.Parallel.Register.Factory
