/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Live.Relay.Branch

/-!
# A live instruction in the factory

Use two physical instruments resolving the same ideal sector. The
comparison instrument is allowed to use a different private tape.
Its record is used to invoke the existing factory algebra. It never
selects a physical event or changes a Born weight.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Relay

open Logical Bell

open Memory.Extraction (DeviceDraw)
open Memory.Extraction.DeviceDraw (device)

variable {m n : ℕ} {R : Type} {D : R → EndDraw m} {s : Row m}

section Sectors

variable {I J B : Type} [Fintype I] [Fintype J] [Fintype B] [DecidableEq B]

theorem match_sector {K : I → RegOp n m} {V : J → RegOp n m} {P : B → RegOp n m}
    {l : I → B} {q : J → B}
    (left : Resolves (surfRegCode n m) K P l) (right : Resolves (surfRegCode n m) V P q)
    {ψ : SurfReg n m → ℂ} (enc : ψ ∈ surfRegCode n m)
    (b : Frame n m) (r : I) {χ : SurfReg n m → ℂ} (nz : χ ≠ 0)
    (e : χ = b.op *ᵥ (K r *ᵥ ψ)) :
    ∃ t, l r = q t ∧ V t *ᵥ ψ ∈ surfRegCode n m ∧
      ∃ c : ℂ, χ = c • b.op *ᵥ (V t *ᵥ ψ) := by
  obtain ⟨x, hx⟩ := left.branch r
  rw [hx ψ enc, Matrix.mulVec_smul] at e
  have ne : P (l r) *ᵥ ψ ≠ 0 := by
    intro h
    exact nz (by rw [e, h, Matrix.mulVec_zero, smul_zero])
  obtain ⟨t, ht, he, y, hy⟩ := lift_sector right enc _ ne
  exact ⟨t, ht.symm, he, x * y, by rw [e, hy, Matrix.mulVec_smul, smul_smul]⟩

end Sectors

theorem match_gate (h : s.Valid D) (g : Memory.Gate) {i j : Fin n} (ne : i ≠ j)
    {a : Frame n m} (ha : Live D a) {ψ : SurfReg n m → ℂ} (enc : ψ ∈ surfRegCode n m)
    (r : MemTape m m)
    (nz : gate g i j (DeviceDraw.memory s.base) s.last r *ᵥ (a.op *ᵥ ψ) ≠ 0) :
    ∃ t, s.compare.memory.applyGate g i j t *ᵥ ψ ∈ surfRegCode n m ∧
      ∃ c : ℂ, gate g i j (DeviceDraw.memory s.base) s.last r *ᵥ (a.op *ᵥ ψ) =
        c • (a.place i j s.last.release).op *ᵥ (s.compare.memory.applyGate g i j t *ᵥ ψ) := by
  let b := a.place i j s.last.release
  let f := DeviceDraw.memory s.base
  have left := gate_resolves g ne f s.last a (h.safe.gate ha g ne)
  have right := s.compare.memory.resolves ne (not_or.mp (not_or.mp h.clear).2).1
  have eq : gate g i j f s.last r *ᵥ (a.op *ᵥ ψ) =
      b.op *ᵥ (compareGate g i j f s.last a r *ᵥ (g.ideal i m *ᵥ ψ)) := by
    rw [reframe a b (gate g i j f s.last), compareGate,
      Matrix.mulVec_mulVec ψ _ (g.ideal i m), Matrix.mul_assoc, g.isometry, Matrix.mul_one]
  obtain ⟨t, _, ht, c, hc⟩ := match_sector left right (g.maps i enc) b r nz eq
  refine ⟨t, ?_, c, ?_⟩
  · rwa [Memory.Fault.applyGate, ← Matrix.mulVec_mulVec]
  · rwa [Memory.Fault.applyGate, ← Matrix.mulVec_mulVec]

theorem match_read (h : s.Valid D) (i : Fin n) {out : PatchWord m → ℂ}
    (encoded : out ∈ (surfaceCode m).toStabCode.codeSpace)
    {a : Frame n m} (ha : Live D a) {ψ : SurfReg n m → ℂ} (enc : ψ ∈ surfRegCode n m)
    (b : Single m) (y : PatchWord m)
    (nz : Readout.actual i (pa b *ᵥ out) (readMask s.base) y *ᵥ (a.op *ᵥ ψ) ≠ 0) :
    ∃ t, Readout.decoded y = Readout.decoded t ∧
      Readout.actual i out (F2.indicator s.compare.flips) t *ᵥ ψ ∈ surfRegCode n m ∧
      ∃ c : ℂ, Readout.actual i (pa b *ᵥ out) (readMask s.base) y *ᵥ (a.op *ᵥ ψ) =
        c • (a.set i b).op *ᵥ
          (Readout.actual i out (F2.indicator s.compare.flips) t *ᵥ ψ) := by
  let e := observed (readMask s.base) (a i)
  let v := F2.indicator s.compare.flips
  obtain ⟨z, rfl⟩ := (Equiv.addRight e).surjective y
  change Readout.actual i _ _ (z + e) *ᵥ _ ≠ 0 at nz
  rw [Matrix.mulVec_mulVec, read_with, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
    Readout.actual_eq] at nz
  have hz : z ∈ (surfaceCode m).C_Z.dual := by
    by_contra no
    exact nz (by rw [Readout.off_support _ _ no enc, Matrix.mulVec_zero, smul_zero])
  have right : ¬ Readout.Fails v := (not_or.mp (not_or.mp h.clear).2).2
  refine ⟨z + v, (Readout.decoded_eq (h.safe.read ha i) hz).trans
    (Readout.decoded_eq right hz).symm, ?_, readPhase (readMask s.base) (z + e) (a i), ?_⟩
  · rw [Readout.actual_eq]
    exact Readout.maps i encoded _ enc
  · change Readout.actual i _ _ (z + e) *ᵥ _ = _
    rw [Matrix.mulVec_mulVec, read_with, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
      Readout.actual_eq, Readout.actual_eq]

noncomputable def command (s : Row m) (a : Act n) : Run n m F2 :=
  liftInstrument (Bell.actual s.base s.last (resetZero m) a)

theorem supply_mem (dst : Target) :
    Target.supply (resetZero m).ket dst ∈ (surfaceCode m).toStabCode.codeSpace := by
  cases dst with
  | zero | plus | y => exact Target.mem _ _
  | t =>
    change normalized (Target.ket m .zero) ∈ _
    unfold normalized
    split
    · exact Target.mem _ _
    · exact Submodule.smul_mem _ _ (Target.mem _ _)

theorem command_follows (h : s.Valid D) (act : Act n) :
    Follows D (command s act) (s.compare.act act) := by
  intro a ha ψ enc r nz
  cases act with
  | merge g =>
    change MergeTape m m at r
    let f := (device s.base).merge
    have left := surgery_resolves g f s.last a (h.safe.merge ha g)
    have right := g.resolves s.compare.merge (not_or.mp h.clear).1
    change surgery g f s.last r *ᵥ (a.op *ᵥ ψ) ≠ 0 at nz
    obtain ⟨t, ht, he, hc⟩ := match_sector left right enc (leave g a s.last) r nz
      (reframe a (leave g a s.last) _ r ψ)
    exact ⟨t, ht, he, _, h.live ha g.i g.j g.rough, hc⟩
  | gate g i j ne =>
    change MemTape m m at r
    obtain ⟨t, he, hc⟩ := match_gate h g ne ha enc r nz
    exact ⟨t, rfl, he, _, h.live ha i j false, hc⟩
  | read i dst =>
    change PatchWord m at r
    let out := Target.supply (resetZero m).ket dst
    have k : pa (0 : Single m) *ᵥ out = out := by rw [pa_zero, Matrix.one_mulVec]
    have hn : Readout.actual i (pa 0 *ᵥ out) (readMask s.base) r *ᵥ (a.op *ᵥ ψ) ≠ 0 := by
      rw [k]
      exact nz
    obtain ⟨t, ht, he, c, hc⟩ := match_read h i (supply_mem dst) ha enc 0 r hn
    rw [k] at hc
    exact ⟨t, ht, he, _, ha.clear i, c, hc⟩

/-- This load is a physical replacement, with no test on the supplied
packet and no postselection on the old word. -/
noncomputable def load (s : Row m) (p : Packet m) (n : ℕ) : Run (n + 1) m Unit :=
  ⟨PatchWord m, fun _ => (), Readout.actual 0 p.ket (readMask s.base),
    Readout.tp_actual 0 p.unit _⟩

theorem load_follows (h : s.Valid D) {p : Packet m} {q : Patch m} (hp : p.Carries D q)
    (n : ℕ) : Follows D (load s p n) (loadChild s.compare q n) := by
  obtain ⟨b, hb, he⟩ := hp
  intro a ha ψ enc r nz
  change PatchWord m at r
  have hn : Readout.actual 0 (pa b *ᵥ q.ket) (readMask s.base) r *ᵥ (a.op *ᵥ ψ) ≠ 0 := by
    rw [← he]
    exact nz
  obtain ⟨t, _, ht, c, hc⟩ := match_read h 0 q.encoded ha enc b r hn
  rw [← he] at hc
  exact ⟨t, rfl, ht, _, live_set ha 0 hb, c, hc⟩

end LatticeSurgery.Seam.Parallel.Register.Factory.Relay
