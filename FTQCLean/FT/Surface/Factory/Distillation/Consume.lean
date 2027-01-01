/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Factory.Distillation.Cycle

/-!
# Consuming one physical child

The read and the smooth merge precede the feedback from the existing
T gadget. We retain each fine record. Even for an arbitrary encoded
child the data evolve by T times a diagonal factor, which is trivial
for a perfect child.
-/

open Finset Matrix SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory

open Logical Register.Gadget

variable {n m : ℕ}

def afterZZ (i : Fin n) (b : F2) : Gadget (n + 1) 6 :=
  .step (.gate .had 0 i.succ (Fin.succ_ne_zero i).symm) fun _ =>
  .step (.read 0 (if b = 0 then .zero else .y)) fun u =>
  if b = 0 then
    .step (.gate (controlled u .z) i.succ 0 (Fin.succ_ne_zero i)) fun _ => .halt
  else
    teleport (Fin.succ_ne_zero i).symm (fun _ => .zero) fun v w =>
      .step (.gate (controlled (u + w + v) .z) i.succ 0 (Fin.succ_ne_zero i)) fun _ => .halt

theorem afterZZ_free (i : Fin n) (b : F2) : Device.Free (afterZZ i b) := by
  by_cases h : b = 0 <;> simp [afterZZ, Device.Free, Device.Clifford, teleport, h]

theorem afterZZ_lands (i : Fin n) (b : F2) (z : PatchWord m) (ψ : Logical.State n) :
    (afterZZ i b).Lands
      ((zz i).ideal m b *ᵥ (Readout.ideal 0 (Target.ket m .t) z *ᵥ encode m ψ))
      (encode m ((Logical.Gate.phase i).apply ψ)) := by
  rw [← Logical.Gate.logical_apply]
  have h := inject_lands (Fin.succ_ne_zero i).symm (encode_mem m ψ) (encode_clean m ψ)
  change (Gadget.step (.read 0 .t) (fun _ => .step (.merge (zz i)) (afterZZ i))).Lands
    (encode m ψ) (Gadget.phase i.succ m *ᵥ encode m ψ) at h
  rw [Gadget.Lands] at h
  specialize h z
  rw [Gadget.Lands] at h
  exact h b

/-- The replacement is the child, with no postselection on the measured word. -/
noncomputable def loadChild (d : Device m) (p : Patch m) (n : ℕ) : Run (n + 1) m Unit :=
  ⟨PatchWord m, fun _ => (), Readout.actual 0 p.ket (F2.indicator d.flips),
    Readout.tp_actual 0 p.unit _⟩

noncomputable def consume (D : Bank m 8) (i : Fin n) (p : Patch m) : Run (n + 1) m Unit :=
  ((D 0).sweep (n + 1)).thenDo <| (loadChild (D 0 0) p n).thenDo <|
    ((D 1).act (.merge (zz i))).bind fun b =>
      Cycle.execute (afterZZ i b) (fun j => D j.succ.succ)

def WithFactor (i : Fin n) (p : Patch m) (ψ : Logical.State n)
    (_ : Unit) (v : SurfReg (n + 1) m → ℂ) : Prop :=
  ∃ f : F2 → ℂ, (p.Perfect → f = 1) ∧ v =
    encode m (damp i (fun t => tPhase ^ t.val * f t) ψ)

/-- The injected factor uses the decoded bit of this very ZZ merge. -/
noncomputable def consumeBit (D : Bank m 8) (i : Fin n) (p : Patch m)
    (r : (consume D i p).Tape) : F2 := Record.bit (m := m) (T := m) r.2.2.1.2

set_option maxHeartbeats 800000 in
-- The nested process now carries the spatial parity and both streaming frame selectors.
/-- Keep the exact diagonal factor for a specified child, including
an encoded-zero replacement on failed preparations. -/
theorem consume_record {D : Bank m 8} (ok : Clear D) (i : Fin n) (p : Patch m)
    (ψ : Logical.State n) (c : ℂ) (f : F2 → ℂ) (hf : p.ket = c • disturbed m f) :
    ∀ r, ∃ w : ℂ, (consume D i p).run (encode m ψ) r =
      w • encode m (damp i (fun t => tPhase ^ t.val * f (consumeBit D i p r + t)) ψ) := by
  unfold consume Process.thenDo
  intro R
  let y : PatchWord m := R.2.1
  let r : Record m m := R.2.2.1.2
  let q := R.2.2.2
  let b := Record.bit r
  let z := y + F2.indicator (D 0 0).flips
  let v := Readout.ideal 0 p.ket z *ᵥ encode m ψ
  let ψ' := damp i (fun t => f (b + t)) ψ
  let χ := (zz i).ideal m b *ᵥ (Readout.ideal 0 (Target.ket m .t) z *ᵥ encode m ψ')
  have hχ : χ ∈ surfRegCode (n + 1) m := (zz i).maps _ <|
    Readout.maps _ (Target.mem _ _) _ (encode_mem _ _)
  let tail := Cycle.execute (afterZZ i b) (fun j => D j.succ.succ)
  have land : tail.Lands χ (encode m ((Logical.Gate.phase i).apply ψ')) :=
    Cycle.executes _ (fun j => ok j.succ.succ) (afterZZ_free i b) hχ (afterZZ_lands i b z ψ')
  have hr : ¬ (D 1 0).merge.Fails := fun h => ok 1 0 (Or.inl h)
  obtain ⟨a, ha⟩ := ((zz i).resolves (D 1 0).merge hr).branch r
  have hv : v ∈ surfRegCode (n + 1) m := Readout.maps _ p.encoded _ (encode_mem _ _)
  have hx : (zz i).actual (D 1 0).merge r *ᵥ v = (a * c) • χ := by
    rw [ha _ hv, mul_smul]
    congr 1
    unfold v
    rw [hf, Readout.ideal_smul, Matrix.smul_mulVec, Matrix.mulVec_smul, merge_factor]
  have hy : (loadChild (D 0 0) p n).run (encode m ψ) y = v := by
    let e := F2.indicator (D 0 0).flips
    change Readout.actual 0 p.ket e y *ᵥ _ = _
    have h : z + e = y := by change y + e + e = y; rw [add_assoc, F2.vec_add_self, add_zero]
    rw [← h, Readout.actual_eq]
  obtain ⟨s, hs⟩ := Cycle.sweep_lands (ok 0) (encode_mem m ψ) R.1
  obtain ⟨t, ht⟩ := Cycle.sweep_lands (ok 1) hv R.2.2.1.1
  obtain ⟨w, hw⟩ := land.smul (s * (t * (a * c))) q
  refine ⟨w, ?_⟩
  rw [Process.run_bind, Process.run_bind, Process.run_bind, hs, Process.run_smul, hy]
  change tail.run (((D 1).act (.merge (zz i))).run (s • v) R.2.2.1) q = _
  rw [Process.run_smul]
  unfold Cycle.act Process.thenDo
  rw [Process.run_bind, ht, Process.run_smul]
  change tail.run (s • t • ((zz i).actual (D 1 0).merge r *ᵥ v)) q = _
  rw [hx, smul_smul, smul_smul, mul_assoc, hw]
  unfold ψ'
  rw [damp_phase]
  rfl

theorem consume_branch {D : Bank m 8} (ok : Clear D) (i : Fin n) (p : Patch m)
    (ψ : Logical.State n) (c : ℂ) (f : F2 → ℂ) (hf : p.ket = c • disturbed m f) :
    ∀ r, ∃ (w : ℂ) (b : F2), (consume D i p).run (encode m ψ) r =
      w • encode m (damp i (fun t => tPhase ^ t.val * f (b + t)) ψ) := by
  intro r
  obtain ⟨w, hw⟩ := consume_record ok i p ψ c f hf r
  exact ⟨w, consumeBit D i p r, hw⟩

theorem consume_tracks {D : Bank m 8} (ok : Clear D) (i : Fin n) (p : Patch m)
    (ψ : Logical.State n) :
    (consume D i p).Tracks (encode m ψ) (WithFactor i p ψ) := by
  obtain ⟨c, f, hf, good⟩ := p.factors
  intro r
  obtain ⟨w, b, hw⟩ := consume_branch ok i p ψ c f hf r
  exact ⟨_, w, ⟨fun t => f (b + t), fun h => by funext t; simp [good h], rfl⟩, hw⟩

end LatticeSurgery.Seam.Parallel.Register.Factory
