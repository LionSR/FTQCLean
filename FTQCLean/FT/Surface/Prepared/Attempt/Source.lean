/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Prepared.Attempt.Growth
import FTQCLean.FT.Surface.Prepared.Port

/-!
# The source actually executed at a raw leaf

The raw encoder and growth scans see the unchanged physical marks.
Only the four stabilizer supplies per growth stage have their own
additional tapes. The leaf and frame witnesses still use the same
statically assigned source number.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

open Scanned.Wiring (Used Admitted)
open Bell (Contact Pulse)

namespace Route

variable {K : ℕ} {Ω A B : Type} [Fintype A] [Fintype B]
    (path : Ω → Finset (Space K A B)) (L : Ω → Space K A B → Stamp)

open Scanned.Wiring (original reduced)
open Relay.Ledger (ends)
open Relay.Ledger.Growth (First Second)
open Bell (Allowed packMask)

variable [DecidableEq B]

open Relay.Ledger (seedPath seedPort seedMarks factoryLeaf)
open Memory.Extraction (LeafDraw)

noncomputable def leafLabels (b : B) (ω : Ω) (x : Relay.Ledger.SeedSpace K) :=
  stamps path L ω (.inl (seedPort b x))

noncomputable def encoder (ω : Ω) (b : B) :=
  Relay.Ledger.Growth.seed (seedPath (original (base path)) b) (leafLabels path L b) ω

noncomputable def stage (ω : Ω) (v : Inputs K A B) (b : B) (i : Fin K) : Stage i.val :=
  let f := native path L ω (.inr (b, i))
  ⟨LeafDraw.increase (encoder path L ω b) i,
    ⟨Bell.packet (f ∘ Relay.Ledger.Growth.first i), v (Job.strip b i true false),
      v (Job.strip b i false false)⟩,
    ⟨Bell.packet (f ∘ Relay.Ledger.Growth.second i), v (Job.strip b i true true),
      v (Job.strip b i false true)⟩⟩

noncomputable def leaf (ω : Ω) (v : Inputs K A B) (b : B) : Leaf K :=
  ⟨LeafDraw.raw (encoder path L ω b), stage path L ω v b⟩

noncomputable def test (ω : Ω) (b : B) :=
  factoryLeaf (history path L) (comparison path L) ω b

omit [DecidableEq B] in
theorem same_encoder (ω : Ω) (b : B) :
    Relay.Ledger.Growth.seed (seedPath (original (mixed path L)) b)
      (seedMarks (comparison path L) b) ω = encoder path L ω b := by
  have h : Bell.firstPath (seedPath (original (mixed path L)) b) =
      Bell.firstPath (seedPath (original (base path)) b) := by
    funext t
    ext e
    simp only [Bell.firstPath, mem_toLeft, seedPath, Relay.Ledger.mem_restrict]
    exact ordinary path L t (.inr (b, e))
  unfold encoder Relay.Ledger.Growth.seed Relay.Ledger.Growth.original
  erw [h]
  rfl

theorem test_eq (ω : Ω) (b : B) :
    test path L ω b =
      ⟨LeafDraw.raw (encoder path L ω b), fun i =>
        ⟨LeafDraw.increase (encoder path L ω b) i,
          Bell.packet (marked path L ω (.inr (b, i)) ∘ Relay.Ledger.Growth.first i),
          Bell.packet (marked path L ω (.inr (b, i)) ∘ Relay.Ledger.Growth.second i)⟩⟩ := by
  rw [test, history, comparison, Scanned.Wiring.leaf_eq]
  unfold factoryLeaf Relay.Ledger.Growth.leaf Relay.Ledger.Growth.stages
  simp only [Relay.Ledger.stroke_eq]
  rw [← same_encoder path L ω b]
  rfl

variable {path L} {ω : Ω} {v : Inputs K A B}

theorem leaf_match (h : Lands path L ω v) (b : B) :
    (leaf path L ω v b).Compatible (test path L ω b) := by
  rw [test_eq]
  refine ⟨rfl, fun i => ⟨rfl, ?_, ?_⟩⟩
  · exact ⟨_, _, h (Job.strip b i true false), h (Job.strip b i false false),
      (wide path L ω b i).packet⟩
  exact ⟨_, _, h (Job.strip b i true true), h (Job.strip b i false true),
    (tall path L ω b i).packet⟩

end Route

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
