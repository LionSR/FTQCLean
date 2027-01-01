/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Factory.Distillation.Coordinates

/-!
# The fifteen actual parity bits and their logical factors

Read one decoded ZZ outcome from the private tape of each injection.
The proof keeps that exact bit through the parity computation, phase
injection and uncomputation, then multiplies all fifteen factors.
It does not choose a fitting teleportation outcome from the output.

-/

open Finset Matrix SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory

open Logical

namespace Protocol

open QRM15 SurfaceDelivery DistillationHilbert GateTeleportation

variable {m : ℕ}

noncomputable def segmentBit (D : SegmentAddr → Cycle m) (u : QRM15Point) (p : Patch m)
    (r : (segment D u p).Tape) : F2 :=
  consumeBit (fun j => D (.inr (.inl j))) (0 : Fin 5) p r.2.1

theorem segment_run {D : SegmentAddr → Cycle m} (ok : ∀ j, (D j).Good)
    (u : QRM15Point) (p : Children m) (ψ : Wave) (r : (segment D u (p u)).Tape) :
    ∃ a : ℂ, (segment D u (p u)).run (encode m ψ) r =
      a • encode m (fun z => contribution u
        (fun t => factors p u (segmentBit D u (p u) r + t)) z * ψ z) := by
  let b := segmentBit D u (p u) r
  let g := fun t => factors p u (b + t)
  obtain ⟨s, hs⟩ := compute_lands (D := fun j => D (.inl j))
    (fun j => ok (.inl j)) u ψ r.1
  obtain ⟨c, hc⟩ := consume_record (D := fun j => D (.inr (.inl j)))
    (fun j => ok (.inr (.inl j))) (0 : Fin 5) (p u) (alter (mask u) ψ)
    _ _ (factorization p u) r.2.1
  obtain ⟨d, hd⟩ := compute_lands (D := fun j => D (.inr (.inr j)))
    (fun j => ok (.inr (.inr j))) u
    (damp 0 (fun t => tPhase ^ t.val * g t) (alter (mask u) ψ)) r.2.2
  rw [uncompute] at hd
  refine ⟨s * (c * d), ?_⟩
  unfold segment Process.thenDo at r ⊢
  rw [Process.run_bind, hs, Process.run_smul, Process.run_bind, hc, Process.run_smul]
  rw [mul_smul, mul_smul]
  exact congrArg (fun w => s • c • w) hd

noncomputable def bits (D : DataAddr → Cycle m) (p : Children m) :
    (l : List QRM15Point) → (accumulate D p l).Tape → Word15
  | [], _ => 0
  | u :: l, r => Function.update (bits D p l r.1) u
      (segmentBit (fun j => D (u, j)) u (p u) r.2)

theorem translated_insert (u : QRM15Point) (S : Finset QRM15Point) (hu : u ∉ S)
    (f : Factors) (b : Word15) (d : F2) (ψ : Wave) :
    product (insert u S) (translated f (Function.update b u d)) ψ =
      fun z => contribution u (fun t => f u (d + t)) z * product S (translated f b) ψ z := by
  funext z
  rw [product, prod_insert hu, product, mul_assoc]
  have eq : translated f (Function.update b u d) u = fun t => f u (d + t) := by
    funext t
    rw [translated, Function.update_self]
  rw [eq]
  congr 2
  refine prod_congr rfl fun v hv => ?_
  congr 1
  funext t
  rw [translated, Function.update_of_ne (ne_of_mem_of_not_mem hv hu), translated]

theorem accumulate_run {D : DataAddr → Cycle m} (ok : ∀ j, (D j).Good)
    (p : Children m) (l : List QRM15Point) (hl : l.Nodup) (ψ : Wave) (r : (accumulate D p l).Tape) :
    ∃ c : ℂ, (accumulate D p l).run (encode m ψ) r =
      c • encode m (product l.toFinset (translated (factors p) (bits D p l r)) ψ) := by
  induction l with
  | nil =>
    have he (f : Factors) : product ∅ f ψ = ψ := by funext z; simp [product]
    simp only [List.toFinset_nil, he]
    exact Process.lands_ret () _ r
  | cons u l ih =>
    obtain ⟨hu, hn⟩ := List.nodup_cons.mp hl
    obtain ⟨a, ha⟩ := ih hn r.1
    obtain ⟨c, hc⟩ := segment_run (D := fun j => D (u, j))
      (fun j => ok (u, j)) u p
      (product l.toFinset (translated (factors p) (bits D p l r.1)) ψ) r.2
    refine ⟨a * c, ?_⟩
    simp only [accumulate, Process.thenDo, bits] at r ⊢
    rw [Process.run_bind, ha, Process.run_smul, hc, List.toFinset_cons,
      translated_insert _ _ (by simpa using hu), mul_smul]

noncomputable def reports (D : Addr → Device m) (p : Children m) (r : (round D p).Tape) :=
  bits (fun j a => D (.inl (.inl j, a))) p univ.toList r.1

theorem round_run {D : Addr → Device m} (ok : ∀ j, ¬ (D j).Bad)
    (p : Children m) (r : (round D p).Tape) :
    ∃ c : ℂ, (round D p).run (encode m prep) r =
      c • encode m (checked (post (translated (factors p) (reports D p r))) univ
        ((round D p).value r)) := by
  let E := fun j a => D (.inl (.inl j, a))
  have h := accumulate_run (D := E) (fun j a => ok (.inl (.inl j, a))) p
    univ.toList (Finset.nodup_toList _) prep r.1
  rw [Finset.toList_toFinset] at h
  obtain ⟨c, hc⟩ := h
  obtain ⟨a, ha⟩ := probes_branch (D := fun j a => D (.inl (.inr j, a)))
    (fun j a => ok (.inl (.inr j, a))) univ.toList (Finset.nodup_toList _)
    (post (translated (factors p) (reports D p r))) r.2
  rw [Finset.toList_toFinset] at ha
  refine ⟨c * a, ?_⟩
  unfold round Process.thenDo phases at r ⊢
  rw [Process.run_bind, hc, Process.run_smul, mul_smul]
  exact congrArg (c • ·) ha

end Protocol

end LatticeSurgery.Seam.Parallel.Register.Factory
