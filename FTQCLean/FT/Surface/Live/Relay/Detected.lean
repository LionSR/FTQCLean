/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Live.Relay.Selection

/-!
# Detecting a residual on the packet that leaves an attempt

A nonzero X syndrome on the target of the last standby sweep
forces its support off the code. This is independent of the state
of the other five patches, the decoded checks, and whether the
candidate is accepted. We use only physical operations on the
surviving patch and the range of the actual two-patch circuit.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Relay

open Logical Bell

namespace Corner

open Memory.Extraction (DeviceDraw)
open Bell.LastPulse (corner_seen)
open Sweep.Latency.Concurrent.Live (q rate small)

variable {m : ℕ} {v : PatchWord m → ℂ} {ψ : SurfReg 6 m → ℂ}

def OffCode (v : PatchWord m → ℂ) : Prop := ∀ y ∈ (surfaceCode m).C_Z.dual, v y = 0

def Marked (ψ : SurfReg 6 m → ℂ) : Prop :=
  ∀ x, getP target x ∈ (surfaceCode m).C_Z.dual → ψ x = 0

theorem OffCode.outside (h : OffCode v) (live : v ≠ 0) :
    v ∉ (surfaceCode m).toStabCode.codeSpace := by
  intro enc
  apply live
  funext y
  by_cases hy : y ∈ (surfaceCode m).C_Z.dual
  · exact h y hy
  · exact CSSCode.apply_eq_zero_of_mem_codeSpace _ enc hy

theorem OffCode.pack (h : OffCode v) (live : v ≠ 0) : OffCode (Packet.pack v).ket := by
  intro y hy
  simp [Packet.pack, normalized, live, h y hy]

theorem displaced (a : Single m) (seen : (readProblem m).H *ᵥ a.1 ≠ 0)
    (enc : v ∈ (surfaceCode m).toStabCode.codeSpace) : OffCode (pa a *ᵥ v) := by
  intro y hy
  apply sum_eq_zero
  intro x _
  change pa a y x * v x = 0
  by_cases hx : x ∈ (surfaceCode m).C_Z.dual
  · have hn : y ≠ x + a.1 := by
      intro eq
      apply seen
      have hw := (mem_surfaceCode_C_Z_dual_iff _).mp hy
      rwa [eq, Matrix.mulVec_add, (mem_surfaceCode_C_Z_dual_iff _).mp hx, zero_add] at hw
    rw [pa_apply, ite_eq_right hn, zero_mul]
  · rw [CSSCode.apply_eq_zero_of_mem_codeSpace _ enc hx, mul_zero]

theorem marked_pair (u : Row m) (r : MemTape m m) (ψ : SurfReg 6 m → ℂ)
    (seen : (readProblem m).H *ᵥ (side u.last.release true).1 ≠ 0) :
    Marked (recover 0 target (DeviceDraw.memory u.base) u.last r *ᵥ ψ) := by
  intro x hx
  rw [recover, lift_mulVec (by decide : (0 : Fin 6) ≠ target)]
  obtain ⟨φ, enc, h⟩ := memory_range (DeviceDraw.memory u.base) u.last r
    (slice 0 target x ψ)
  obtain ⟨v, hv, e⟩ := take_mem u.last.release enc (getP 0 x)
  have z := displaced _ seen hv (getP target x) hx
  rw [← e] at z
  have eq : Hold.split m (getP 0 x, getP target x) = pick 0 target x := by
    funext q
    cases q <;> rfl
  rw [h, ← eq]
  exact (select_apply (Hold.split m) _ _ _).symm.trans z

theorem Marked.spectator (h : Marked ψ) {i : Fin 6} (ne : i ≠ target)
    (M : QubitOp (SurfaceQubit m)) : Marked (onPatch i M *ᵥ ψ) := by
  intro x hx
  rw [onPatch_mulVec]
  exact sum_eq_zero fun w _ => mul_eq_zero_of_right _ (h _ (by
    rw [getP_setP_ne (Ne.symm ne)]
    exact hx))

theorem Marked.pair (h : Marked ψ) {i j : Fin 6} (ne : i ≠ j)
    (hi : target ≠ i) (hj : target ≠ j) (M : QubitOp (Patches m)) :
    Marked (PatchRegister.lift i j M *ᵥ ψ) := by
  intro x hx
  rw [lift_mulVec ne]
  apply sum_eq_zero
  intro v _
  apply mul_eq_zero_of_right
  exact h _ (by rw [getP_glue hi hj]; exact hx)

theorem Marked.drop (h : Marked ψ) (r : Spectators m) :
    OffCode ((discard m).run ψ r) := by
  intro y hy
  have e := select_apply (regroup m) r ψ y
  exact e.trans (h _ (by change getP target (setP target r.val y) ∈ _; rw [getP_setP]; exact hy))

end Corner

end LatticeSurgery.Seam.Parallel.Register.Factory.Relay
