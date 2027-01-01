/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Live.Relay.Delivery

/-!
# A finite live factory on disjoint instruction and leaf addresses

Every node executes three candidates, each with fifteen children.
The node addresses include all active and hold ports. With port
failures covered globally, the only remaining events below a node
are supported on its raw encoders and growth circuits.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Relay

open Logical Bell

namespace Tree

def Ports : ℕ → Type
  | 0 => Empty
  | r + 1 => Retry × (Addr ⊕ QRM15Point × Ports r)

def Seeds : ℕ → Type
  | 0 => Unit
  | r + 1 => Retry × QRM15Point × Seeds r

noncomputable instance portsFinite (r : ℕ) : Fintype (Ports r) := by
  induction r with
  | zero => exact inferInstanceAs (Fintype Empty)
  | succ r ih => exact inferInstanceAs (Fintype (Retry × (Addr ⊕ QRM15Point × Ports r)))

noncomputable instance seedsFinite (r : ℕ) : Fintype (Seeds r) := by
  induction r with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ r ih => exact inferInstanceAs (Fintype (Retry × QRM15Point × Seeds r))

noncomputable instance portsDec (r : ℕ) : DecidableEq (Ports r) := Classical.decEq _
noncomputable instance seedsDec (r : ℕ) : DecidableEq (Seeds r) := Classical.decEq _

def slot (r : ℕ) (c : Retry) : Addr ↪ Ports (r + 1) :=
  (Layout.left _ (QRM15Point × Ports r)).trans (Layout.fix c)

def branch (r : ℕ) (c : Retry) (i : QRM15Point) : Ports r ↪ Ports (r + 1) :=
  ((Layout.fix i).trans (Layout.right Addr _)).trans (Layout.fix c)

def child (r : ℕ) (c : Retry) (i : QRM15Point) : Seeds r ↪ Seeds (r + 1) :=
  (Layout.fix i).trans (Layout.fix c)

theorem separate {r : ℕ} {c d : Retry} {i j : QRM15Point} {x y : Seeds r}
    (e : child r c i x = child r d j y) : c = d ∧ i = j := by
  change (c, i, x) = (d, j, y) at e
  exact ⟨(Prod.mk.inj e).1, (Prod.mk.inj (Prod.mk.inj e).2).1⟩

variable {K r : ℕ} {R : Type}

/-- The physical kernel includes every rejected tape. -/
noncomputable def sample : (r : ℕ) → (Ports r → Row (K + 1)) → (Seeds r → Leaf K) →
    Draw (Packet (K + 1))
  | 0, _, F => (F ()).draw
  | r + 1, H, F => retry (fun c => H ∘ slot r c)
    (fun c i => sample r (H ∘ branch r c i) (F ∘ child r c i))

/-- The port hypothesis is handled separately on a single global
event. A bad raw leaf can be completely arbitrary. -/
def Bad : (r : ℕ) → (Seeds r → Leaf K) → Prop
  | 0, F => (F ()).Bad
  | r + 1, F => Unsafe (fun _ => False) (fun c i => Bad r (F ∘ child r c i))

theorem good (D : R → EndDraw (K + 1)) (H : Ports r → Row (K + 1)) (F : Seeds r → Leaf K)
    (all : ∀ j, (H j).Valid D)
    (frames : ∀ j, Allowed D (Stages.outputFrame (F j).path))
    (ok : ¬ Bad r F) : (sample r H F).Ensures (Packet.Good D) := by
  induction r with
  | zero => exact Leaf.good _ ok (frames ())
  | succ r ih =>
    rw [Bad] at ok
    rw [sample]
    exact retry_good ok (fun c _ j => all _) fun c i =>
      ih _ _ (fun j => all _) (fun j => frames _)

end Tree

end LatticeSurgery.Seam.Parallel.Register.Factory.Relay
