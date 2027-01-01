/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Live.Relay.Packet

/-!
# Waiting without a storage veto

Each child spends its original, strictly positive waiting time paired
with a zero companion. A good child retains the intended ray up to
an admissible frame. Every other child reaches some encoded ray up
to the release frame of its last ordinary wait. This suffices for
the two-error guarantee of the 15-to-1 protocol.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Relay

open Logical Bell

open Memory.Extraction (DeviceDraw)

namespace Storage

variable {m k : ℕ} {R : Type}

noncomputable def initial (p : Packet m) : Early.Word m → ℂ :=
  tensorSum (Target.ket m .zero) p.ket

theorem initial_unit (p : Packet m) : mass (initial p) = 1 := by
  apply Complex.ofReal_injective
  rw [mass_complex, initial, star_tensorSum_dotProduct, ← mass_complex, ← mass_complex,
    Target.norm, p.unit, Complex.ofReal_one, mul_one]

noncomputable def tick (s : Row m) : Hold.PairRun m :=
  ⟨MemTape m m, fun _ => (), memory (DeviceDraw.memory s.base) s.last, memory_tp _ _⟩

noncomputable def waitFor : (k : ℕ) → (Fin k → Row m) → Hold.PairRun m
  | 0, _ => Process.ret _ ()
  | k + 1, s => (waitFor k fun i => s i.castSucc).thenDo (tick (s (Fin.last k)))

noncomputable def batch (s : Fin k → Row m) : Batch (Early.Word m) m :=
  (waitFor k s).thenDo (Hold.discardZero m)

noncomputable def release (s : Fin k → Row m) (p : Packet m) : Draw (Packet m) :=
  (batch s).draw (initial p) (initial_unit p) fun r => Packet.pack ((batch s).run (initial p) r)

variable {D : R → EndDraw m} {s : Fin k → Row m} {p : Packet m}

def Carried (D : R → EndDraw m) (ψ : Early.Word m → ℂ) : Prop :=
  ∃ a b, Allowed D a ∧ Allowed D b ∧
    ∃ c : ℂ, ψ = c • pa (packMask a b) *ᵥ Hold.initial (pristine m)

theorem initial_carried (good : Packet.Good D p) : Carried D (initial p) := by
  obtain ⟨a, ha, c, hc⟩ := good.ray
  refine ⟨0, a, allowed_zero D, ha, c, ?_⟩
  rw [initial, hc, tensorSum_smul_right, Hold.initial, pa_tensor, pa_zero, Matrix.one_mulVec]
  rfl

theorem tick_carried {u : Row m} (h : u.Valid D) {ψ : Early.Word m → ℂ}
    (good : Carried D ψ) (r : (tick u).Tape) : Carried D ((tick u).run ψ r) := by
  obtain ⟨a, b, ha, hb, c, rfl⟩ := good
  let f := DeviceDraw.memory u.base
  have clear : ¬ (account f (packMask a b) u.last.arrive).Fails :=
    (not_or.mp (not_or.mp (h.safe.pair ha hb)).2).1
  obtain ⟨v, hv⟩ := memory_scale f u.last (packMask a b) r
  obtain ⟨w, hw⟩ := Hold.idle_lands (pristine m) clear (memView r)
  change (account f (packMask a b) u.last.arrive).step.op (memView r) *ᵥ _ = _ at hw
  refine ⟨_, _, h.leave false, h.leave true, c * (v * w), ?_⟩
  change memory f u.last r *ᵥ _ = _
  rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hv, Matrix.smul_mulVec,
    ← Matrix.mulVec_mulVec, hw, Matrix.mulVec_smul, pack_side, mul_smul, mul_smul]

theorem keep (ok : ∀ j, (s j).Valid D) (good : Packet.Good D p)
    (r : (waitFor k s).Tape) : Carried D ((waitFor k s).run (initial p) r) := by
  induction k with
  | zero =>
    simp only [waitFor, Process.ret, Process.run, Matrix.one_mulVec]
    exact initial_carried good
  | succ k ih =>
    simp only [waitFor, Process.thenDo] at r ⊢
    rw [Process.run_bind]
    exact tick_carried (ok _) (ih (s := fun j => s j.castSucc) (fun j => ok _) r.1) r.2

theorem good_branch (ok : ∀ j, (s j).Valid D) (good : Packet.Good D p)
    (r : (batch s).Tape) (live : (batch s).run (initial p) r ≠ 0) :
    Packet.Good D (Packet.pack ((batch s).run (initial p) r)) := by
  simp only [batch, Process.thenDo] at r live ⊢
  obtain ⟨a, b, _, hb, c, h⟩ := keep ok good r.1
  refine Packet.good live hb (c := c * (pa a *ᵥ Target.ket m .zero) r.2) ?_
  rw [Process.run_bind, h, Process.run_smul, mul_smul]
  exact congrArg (c • ·)
    (take_tensor (packMask a b) (Target.ket m .zero) (Target.ket m .t) r.2)

theorem admitted (pos : 0 < k) (ok : ∀ j, (s j).Valid D)
    (p : Packet m) (r : (batch s).Tape) :
    ∃ a, Allowed D a ∧ ∃ φ ∈ (surfaceCode m).toStabCode.codeSpace,
      (batch s).run (initial p) r = pa a *ᵥ φ := by
  cases k with
  | zero => omega
  | succ k =>
    simp only [batch, waitFor, Process.thenDo] at r ⊢
    rw [Process.run_bind, Process.run_bind]
    let u := s (Fin.last k)
    obtain ⟨φ, he, h⟩ := memory_range (DeviceDraw.memory u.base) u.last r.1.2
      ((waitFor k fun j => s j.castSucc).run (initial p) r.1.1)
    refine ⟨_, (ok (Fin.last k)).leave true, ?_⟩
    change ∃ v ∈ _, (Hold.discardZero m).run
      (memory (DeviceDraw.memory u.base) u.last r.1.2 *ᵥ _) r.2 = _
    rw [h]
    exact take_mem u.last.release he r.2

theorem ready (pos : 0 < k) (ok : ∀ j, (s j).Valid D) {P : Prop}
    (hp : P → Packet.Good D p) :
    (release s p).Ensures (Packet.Ready D P) := by
  refine Process.ensures_draw _ _ _ _ _ fun r live => ?_
  by_cases e : P
  · obtain ⟨q, hq, perfect⟩ := good_branch ok (hp e) r live
    exact ⟨q, hq, fun _ => perfect trivial⟩
  · obtain ⟨a, ha, φ, hφ, h⟩ := admitted pos ok p r
    exact Packet.ready live ha hφ h (fun x => (e x).elim)

noncomputable def prepare (D : Addr → Row m) (C : QRM15Point → Draw (Packet m))
    (u : QRM15Point) : Draw (Packet m) :=
  (C u).bind (release fun i => D (Hold.address u i))

theorem prepare_ready {F : Addr → Row m} (ok : ∀ j, (F j).Valid D)
    {C : QRM15Point → Draw (Packet m)} {P : Prop} (u : QRM15Point)
    (child : P → (C u).Ensures (Packet.Good D)) :
    (prepare F C u).Ensures (Packet.Ready D P) := by
  have h : (C u).Ensures (fun q => P → Packet.Good D q) := fun t ht x => child x t ht
  exact h.bind (fun _ e => ready (lt_of_lt_of_le (by decide) (Hold.delay_bounds u).1)
    (fun i => ok (Hold.address u i)) e)

end Storage

end LatticeSurgery.Seam.Parallel.Register.Factory.Relay
