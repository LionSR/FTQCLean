/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Live.Scanned.Trial

/-!
# Actual deliveries retain an admissible boundary frame

Being a good packet is invariant under the private phase. This
proof makes the live invariant available on the actual tape, even
when that packet is provably outside the code.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Scanned

open Logical
open Memory.Extraction (Stamp)
open Relay.Ledger (PortEvent DeviceSpace)
open Bell (Contact Origin)
open Sweep.Latency.Concurrent.Live (q small)
open Relay (Packet)

theorem SamePacket.good {m : ℕ} {R : Type} {D : R → Bell.EndDraw m}
    {p q : Packet m} (h : SamePacket p q) (ok : Packet.Good D q) : Packet.Good D p := by
  obtain ⟨a, ha, z, hz⟩ := ok.ray
  obtain ⟨c, hc, e⟩ := h
  have ne : c ≠ 0 := by
    intro e
    simp [e] at hc
  have he : p.ket = (c⁻¹ * z) • Bell.pa a *ᵥ Target.ket m .t := by
    rw [← smul_smul, ← hz, e, inv_smul_smul₀ ne]
  have live : p.ket ≠ 0 := fun h => zero_ne_one
    (((mass_eq_zero_iff _).mpr h).symm.trans p.unit)
  have self : Packet.pack p.ket = p := by
    have hn : normalized p.ket = p.ket := p.supply_t
    apply (show Function.Injective (Packet.ket (m := m)) from by
      rintro ⟨v, hv⟩ ⟨w, hw⟩ e
      change v = w at e
      subst w
      rfl)
    exact hn
  exact self ▸ Packet.good live ha he

theorem Coupled.ensures {A : Type} {F G : Draw A} {R : A → A → Prop}
    {P Q : A → Prop} (w : Coupled R F G) (h : G.Ensures Q)
    (k : ∀ x y, R x y → Q y → P x) : F.Ensures P := by
  obtain ⟨e, he⟩ := w
  intro t ht
  exact k _ _ (he t).2 (h (e t) ((he t).1 ▸ ht))

variable {Ω : Type} {K r n k : ℕ} (path : Ω → Finset (Location K r n k))
    (L : FaultLabels Ω K r n k)

noncomputable def ends := Relay.ends (comparePath path) (compareLabels path L)

theorem root_good {ω : Ω} (ok : ¬ Bad path L ω) (j : Fin (8 * k)) :
    (root path L ω j).Ensures (Packet.Good (ends path L ω)) :=
  (root_same path L ω j).ensures (Relay.root_good _ _ ok j) fun _ _ h g => h.good g

theorem all_good {ω : Ω} (ok : ¬ Bad path L ω) :
    (roots path L ω).Ensures (fun v => ∀ j, Packet.Good (ends path L ω) (v j)) :=
  Draw.ensures_all (P := fun _ => Packet.Good _) (root_good path L ok)

end LatticeSurgery.Seam.Parallel.Register.Factory.Scanned
