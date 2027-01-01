/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Window.Controller.Marked
import FTQCLean.FT.Surface.Window.Controller.Realized

/-!
# One preparation network for all physical fault laws

Represent a physical draw by a single optional stamp per gate.
The program gets the same preparation drivers for all seed spaces,
path maps, labels and distributions. Drivers see the current reports
through their ports. The pattern supplies the physical noise.

First commute seed substitution with all three physical draws and
with the remaining execution. Then erase unused labels by the support
lemma. Thus even a bad draw has exactly the original conditional output
law. In particular two presentations of the same marked occurrences
are indistinguishable, before taking any averages.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Buffered

namespace Compiled

/-- One symbol per physical gate occurrence. Both output marks of a
joint fault belong to the same symbol. Explicit identity faults remain
distinct from a healthy occurrence. -/
abbrev Pattern (I : Type) := I → Option Stamp

variable {I : Type}

def events [Fintype I] (z : Pattern I) : Finset I := univ.filter fun i => (z i).isSome

def marks (z : Pattern I) (i : I) := (z i).getD (0 : Stamp)

def encode [DecidableEq I] (S : Finset I) (l : I → Stamp) : Pattern I :=
  fun i => if i ∈ S then some (l i) else none

theorem events_encode [Fintype I] [DecidableEq I] (S : Finset I) (l : I → Stamp) :
    events (encode S l) = S := by
  ext i
  by_cases h : i ∈ S <;> simp [events, encode, h]

theorem marks_encode [DecidableEq I] (S : Finset I) (l : I → Stamp) (i : I) (hi : i ∈ S) :
    marks (encode S l) i = l i := by
  simp [marks, encode, hi]

theorem round_trip [Fintype I] [DecidableEq I] (z : Pattern I) :
    encode (events z) (marks z) = z := by
  funext i
  cases h : z i <;> simp [encode, events, marks, h]

variable {K r n k : ℕ} {Ω Δ Y : Type} [DecidableEq Y]

private theorem transfer_square (f : Ω → Δ) (ω : Ω) (m : ℕ) (u : Kind)
    (q : Δ → Finset (u.prepare m).Event)
    (l : Δ → (u.prepare m).Event → Stamp) :
    Job.squareDraw m u q l (f ω) = Job.squareDraw m u (q ∘ f) (l ∘ f) ω := by
  rcases u with ⟨_|_⟩|_ <;> rfl

theorem transfer_sample (f : Ω → Δ) (ω : Ω)
    (q : Δ → Finset (Location K r n k)) (l : FaultLabels Δ K r n k)
    (x : Logical.Bits n) :
    Buffered.sample q l x (f ω) = Buffered.sample (q ∘ f) (l ∘ f) x ω := by
  have aux : Buffered.regular q l (f ω) = Buffered.regular (q ∘ f) (l ∘ f) ω := by
    funext j
    rcases j with ⟨a, y⟩|⟨c, i, p, _|_⟩
    · unfold Buffered.regular
      rw [Job.perform, Job.perform]
      exact transfer_square f ω _ _ _ _
    · rfl
    · rfl
  unfold Buffered.sample Buffered.source
  rw [aux]
  rfl

/-- Changing the seed description preserves the physical law on each draw. -/
theorem natural (f : Ω → Δ) (ω : Ω)
    (q : Δ → Finset (Timed.Space K r n k)) (l : Timed.Marks Δ K r n k)
    (x : Logical.Bits n) (hk : 0 < k) (P : Logical.Circuit n Y k) :
    Buffered.simulate q l x hk P (f ω) = Buffered.simulate (q ∘ f) (l ∘ f) x hk P ω := by
  unfold Buffered.simulate
  rw [Buffered.physical_eq, Buffered.physical_eq]
  unfold Buffered.evaluate Buffered.batch
  rw [transfer_sample f ω]
  rfl

/-- Choose the preparation network for the entire alphabet, before
any seed space, path map, fault labels, probabilities or program.
Static choices such as register embeddings remain noncomputable. -/
noncomputable def drivers (K r n k : ℕ) (x : Logical.Bits n) :=
  (Feedback.running (Ω := Pattern (Timed.Space K r n k)) (K := K) (r := r) (k := k)
    events marks ((Timed.Pad.choose n).bits x)).choose

theorem running (K r n k : ℕ) (x : Logical.Bits n) :
    Feedback.Running events marks ((Timed.Pad.choose n).bits x) (drivers K r n k x) :=
  (Feedback.running (Ω := Pattern (Timed.Space K r n k)) (K := K) (r := r) (k := k)
    events marks ((Timed.Pad.choose n).bits x)).choose_spec

noncomputable def run (x : Logical.Bits n) (hk : 0 < k) (P : Logical.Circuit n Y k)
    (z : Pattern (Timed.Space K r n k)) :=
  Feedback.run events marks ((Timed.Pad.choose n).bits x) (drivers K r n k x) z
    (Timed.Pad.fits n) hk ((Timed.Pad.choose n).source P)

variable (path : Ω → Finset (Timed.Space K r n k)) (M : Timed.Marks Ω K r n k)
    (x : Logical.Bits n) (hk : 0 < k) (P : Logical.Circuit n Y k)

theorem agrees (ω : Ω) : run x hk P (encode (path ω) (M ω)) = simulate path M x hk P ω := by
  let f : Ω → Pattern (Timed.Space K r n k) := fun ψ => encode (path ψ) (M ψ)
  unfold run
  rw [(running K r n k x).output]
  refine (natural (K := K) (r := r) f ω events marks x hk P).trans ?_
  have eq : events ∘ f = path := funext fun _ => events_encode _ _
  rw [eq]
  unfold Buffered.simulate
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
  · simp [encode, hit, h i hit]
  simp [encode, hit]

noncomputable def law [Fintype Ω] (μ : Ω → ℝ) (y : Y) :=
  ∑ ω, μ ω * run x hk P (encode (path ω) (M ω)) y

theorem agrees_law [Fintype Ω] (μ : Ω → ℝ) :
    law path M x hk P μ = layoutLaw path M x hk P μ := by
  rw [forget]
  funext y
  simp only [law, outputLaw, agrees path M x hk P]

end Compiled

end Buffered

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
