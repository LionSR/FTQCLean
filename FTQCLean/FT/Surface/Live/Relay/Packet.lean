/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Live.Relay.Range

/-!
# Physical supplies without a terminal code test

A packet is only a normalized ket. The operational interface has
no code membership field or privileged access to error information.
The comparison with an encoded patch, possibly a bad logical state,
is a proposition used by the soundness proof.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Relay

open Logical Bell

open Memory.Extraction (DeviceDraw)

variable {m n : ℕ} {R : Type}

/-- The physical state carried to the next register, including on bad seeds. -/
structure Packet (m : ℕ) where
  ket : PatchWord m → ℂ
  unit : mass ket = 1

namespace Packet

noncomputable def pack (v : PatchWord m → ℂ) : Packet m :=
  ⟨normalized v, normalized_mass v⟩

noncomputable def zero (m : ℕ) : Packet m := ⟨Target.ket m .zero, Target.norm m .zero⟩

def Carries (D : R → EndDraw m) (p : Packet m) (q : Patch m) : Prop :=
  ∃ a, Allowed D a ∧ p.ket = pa a *ᵥ q.ket

def Ready (D : R → EndDraw m) (P : Prop) (p : Packet m) : Prop :=
  ∃ q, p.Carries D q ∧ (P → q.Perfect)

def Good (D : R → EndDraw m) (p : Packet m) : Prop := Ready D True p

theorem pa_mass (b : Single m) (v : PatchWord m → ℂ) : mass (pa b *ᵥ v) = mass v := by
  apply Complex.ofReal_injective
  rw [mass_complex, mass_complex, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec, pa_iso, Matrix.one_mulVec]

variable {D : R → EndDraw m} {P : Prop} {a : Single m} {v φ : PatchWord m → ℂ}

theorem ready (live : v ≠ 0) (ok : Allowed D a)
    (enc : φ ∈ (surfaceCode m).toStabCode.codeSpace)
    (h : v = pa a *ᵥ φ) (good : P → Magic φ) : Ready D P (pack v) := by
  let b := (Real.sqrt (mass v) : ℂ)⁻¹
  have he : (pack v).ket = pa a *ᵥ (b • φ) := by
    change normalized v = _
    rw [normalized, ite_eq_right live, Matrix.mulVec_smul]
    exact congrArg (b • ·) h
  have unit : mass (b • φ) = 1 := by
    rw [← pa_mass a, ← he, (pack v).unit]
  refine ⟨⟨b • φ, Submodule.smul_mem _ _ enc, unit⟩, ⟨a, ok, he⟩, ?_⟩
  intro hp
  obtain ⟨c, hc⟩ := good hp
  exact ⟨b * c, by change b • φ = _; rw [hc, smul_smul]⟩

theorem good (live : v ≠ 0) (ok : Allowed D a) {c : ℂ}
    (h : v = c • pa a *ᵥ Target.ket m .t) : Good D (pack v) := by
  have t : Magic (c • Target.ket m .t) := ⟨_, rfl⟩
  exact ready live ok t.mem (by rw [Matrix.mulVec_smul, h]) (fun _ => t)

theorem Good.ray {p : Packet m} (h : Good D p) :
    ∃ a, Allowed D a ∧ ∃ c : ℂ, p.ket = c • pa a *ᵥ Target.ket m .t := by
  obtain ⟨q, ⟨a, ha, he⟩, perfect⟩ := h
  obtain ⟨c, hc⟩ := perfect trivial
  exact ⟨a, ha, c, by rw [he, hc, Matrix.mulVec_smul]⟩

end Packet

/-- A physical instruction and its Bell pulses. Unused alternatives
are reserved too. Neither component depends on any measured value. -/
structure Row (m : ℕ) where
  base : DeviceDraw m
  last : EndDraw m

namespace Row

def Valid (D : R → EndDraw m) (s : Row m) : Prop :=
  Bell.Safe D s.base s.last ∧ ∃ i, D i = s.last

noncomputable def compare (s : Row m) : Device m := adjusted s.base s.last 0 0

variable {D : R → EndDraw m} {s : Row m}

theorem Valid.safe (h : s.Valid D) : Bell.Safe D s.base s.last := h.1

theorem Valid.clear (h : s.Valid D) : ¬ s.compare.Bad :=
  h.safe.pair (allowed_zero D) (allowed_zero D)

theorem Valid.leave (h : s.Valid D) (side' : Bool) : Allowed D (side s.last.release side') := by
  obtain ⟨r, e⟩ := h.2
  exact ⟨some (r, side', false), by rw [← e]; rfl⟩

theorem Valid.live (h : s.Valid D) {a : Frame n m} (ha : Live D a) (i j : Fin n) (b : Bool) :
    Live D (a.place i j (rotateBoth b s.last.release)) := by
  obtain ⟨r, e⟩ := h.2
  rw [← e]
  exact ha.release _ _ _ _

end Row

/-!
## Dropping the companion of a waiting child

The measured left patch can be entangled with the right one. After
moving its residual into the slice coefficients, the remaining vector
is a sum of encoded slices, with the right residual still in place.
-/

theorem pack_op (a b : Single m) :
    pa (packMask a b) = onL (pa a) * onR (pa b) := by
  have t : Bell.raw (packMask a b) = GenPauli.tensor (Bell.raw a, Bell.raw b) := by
    ext1 <;> simp [Bell.raw, packMask]
  rw [pa_raw, pa_raw, pa_raw, t, toMatrix_tensor]

theorem pa_tensor (a b : Single m) (u v : PatchWord m → ℂ) :
    pa (packMask a b) *ᵥ tensorSum u v = tensorSum (pa a *ᵥ u) (pa b *ᵥ v) := by
  have t : Bell.raw (packMask a b) = blockPauli (Bell.raw a) (Bell.raw b) := by
    ext1 <;> simp [Bell.raw, packMask, blockPauli]
  rw [pa_raw, pa_raw, pa_raw, t, toMatrix_blockPauli_mulVec_tensorSum]

theorem take_right (b : Sheet m) (φ : Early.Word m → ℂ) (y : PatchWord m) :
    (Hold.discardZero m).run (pa b *ᵥ φ) y =
      pa (side b true) *ᵥ ∑ w, pa (side b false) y w • rslice φ w := by
  have k : (Hold.discardZero m).run (pa b *ᵥ φ) y = rslice (pa b *ᵥ φ) y := by
    funext x
    exact select_apply (Hold.split m) y _ x
  have eq := pack_op (side b false) (side b true)
  rw [pack_side] at eq
  rw [k, eq, ← Matrix.mulVec_mulVec, rslice_onL, Matrix.mulVec_sum]
  simp only [rslice_onR, Matrix.mulVec_smul]

theorem take_mem (b : Sheet m) {φ : Early.Word m → ℂ} (enc : φ ∈ (incoming m).codeSpace)
    (y : PatchWord m) :
    ∃ v ∈ (surfaceCode m).toStabCode.codeSpace,
      (Hold.discardZero m).run (pa b *ᵥ φ) y = pa (side b true) *ᵥ v := by
  rw [take_right]
  exact ⟨_, Submodule.sum_mem _ (fun w _ =>
    Submodule.smul_mem _ _ ((mem_sumBlock_iff.mp enc).2 w)), rfl⟩

theorem take_tensor (b : Sheet m) (u v : PatchWord m → ℂ) (y : PatchWord m) :
    (Hold.discardZero m).run (pa b *ᵥ tensorSum u v) y =
      (pa (side b false) *ᵥ u) y • pa (side b true) *ᵥ v := by
  have eq := pa_tensor (side b false) (side b true) u v
  rw [pack_side] at eq
  rw [eq]
  funext x
  exact select_apply (Hold.split m) y _ x

end LatticeSurgery.Seam.Parallel.Register.Factory.Relay
