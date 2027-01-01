/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Trellis.Controller.Support
import FTQCLean.FT.Surface.Trellis.Controller.Layout

/-!
# Fixing the entire controller before the seed space

One symbol per physical gate specifies a joint stamp on a fault.
The compiler exposes no such symbol to the classical decoder. All
addresses, encodings and transitions are the same for every seed
space and for every source program. Even on a faulty branch, the
actual shared-bank execution has the correct marked circuit law.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Streaming

namespace Compiled

open Buffered.Compiled (Pattern events marks encode events_encode marks_encode)

variable {K r n k : ℕ} {Ω Δ Y : Type} [DecidableEq Y]

private theorem transfer_square (f : Ω → Δ) (ω : Ω) (m : ℕ) (u : Kind)
    (q : Δ → Finset (u.prepare m).Event)
    (l : Δ → (u.prepare m).Event → Stamp) :
    Job.onlineSquare m u q l (f ω) = Job.onlineSquare m u (q ∘ f) (l ∘ f) ω := by
  rcases u with ⟨_|_⟩|_ <;> rfl

theorem transfer_sample (f : Ω → Δ) (ω : Ω)
    (q : Δ → Finset (Location K r n k)) (l : FaultLabels Δ K r n k)
    (x : Logical.Bits n) :
    sample q l x (f ω) = sample (q ∘ f) (l ∘ f) x ω := by
  have aux : regular q l (f ω) = regular (q ∘ f) (l ∘ f) ω := by
    funext j
    rcases j with ⟨a, y⟩|⟨c, i, p, _|_⟩
    · unfold regular
      rw [Job.onlineJob, Job.onlineJob]
      exact transfer_square f ω _ _ _ _
    · rfl
    · rfl
  unfold sample source
  rw [aux]
  rfl

/-- Changing the seed description preserves the physical law on each draw. -/
theorem natural (f : Ω → Δ) (ω : Ω)
    (q : Δ → Finset (Timed.Space K r n k)) (l : Timed.Marks Δ K r n k)
    (x : Logical.Bits n) (hk : 0 < k) (P : Logical.Circuit n Y k) :
    simulate q l x hk P (f ω) = simulate (q ∘ f) (l ∘ f) x hk P ω := by
  unfold simulate
  unfold physical
  rw [transfer_sample f ω]
  rfl

noncomputable def machine (K r n k : ℕ) (x : Logical.Bits n) :=
  install (Ω := Pattern (Timed.Space K r n k)) (K := K) (r := r) (k := k)
    events marks ((Timed.Pad.choose n).bits x)

noncomputable def run (x : Logical.Bits n) (hk : 0 < k) (P : Logical.Circuit n Y k)
    (z : Pattern (Timed.Space K r n k)) :=
  (machine K r n k x).run (Timed.Pad.fits n) hk ((Timed.Pad.choose n).source P) z

variable (path : Ω → Finset (Timed.Space K r n k)) (M : Timed.Marks Ω K r n k)
    (x : Logical.Bits n) (hk : 0 < k) (P : Logical.Circuit n Y k)

theorem agrees (ω : Ω) : run x hk P (encode (path ω) (M ω)) = simulate path M x hk P ω := by
  let f : Ω → Pattern (Timed.Space K r n k) := fun ψ => encode (path ψ) (M ψ)
  unfold run
  rw [Machine.output]
  refine (natural (K := K) (r := r) f ω events marks x hk P).trans ?_
  have eq : events ∘ f = path := funext fun _ => events_encode _ _
  rw [eq]
  unfold simulate
  refine same_physical _ _ _ ?_ _ _ _ _ _
  exact fun ψ i hi => marks_encode (path ψ) (M ψ) i hi

/-- No label outside the realized support and no information in a
seed beyond the marked occurrences can affect this draw. -/
theorem same_draw (q : Δ → Finset (Timed.Space K r n k)) (N : Timed.Marks Δ K r n k)
    (ω : Ω) (δ : Δ) (s : path ω = q δ) (h : ∀ i ∈ path ω, M ω i = N δ i) :
    simulate path M x hk P ω = simulate q N x hk P δ := by
  rw [← agrees path M x hk P ω, ← agrees q N x hk P δ]
  apply congrArg
  funext i
  rw [← s]
  by_cases hit : i ∈ path ω
  · simp [Buffered.Compiled.encode, hit, h i hit]
  simp [Buffered.Compiled.encode, hit]

noncomputable def law [Fintype Ω] (μ : Ω → ℝ) (y : Y) :=
  ∑ ω, μ ω * run x hk P (encode (path ω) (M ω)) y

theorem agrees_law [Fintype Ω] (μ : Ω → ℝ) :
    law path M x hk P μ = layoutLaw path M x hk P μ := by
  rw [forget]
  funext y
  simp only [law, outputLaw, agrees path M x hk P]

end Compiled

end Streaming

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
