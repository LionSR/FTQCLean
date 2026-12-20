/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SurfaceFactoryProcess
import FTQCLean.FT.SurfaceFactoryInjection

/-!
# Running Clifford subroutines inside a factory

A device reserves one register instruction. Its built-in supply for
T is zero. The only T inputs used in the round are supplied explicitly
by the fifteen child processes. The guard on a compiled subroutine
excludes a request for a fresh T at every possible feedback outcome.
-/

open Finset Matrix SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory

open Logical

variable {n m l : ℕ}

/-- Private fault data available at one instruction of a factory. -/
structure Device (m : ℕ) where
  merge : Faults m m
  memory : Memory.Fault m m
  flips : Finset (SurfaceQubit m)

namespace Device

def site (d : Device m) (p : Patch m) : Site m := ⟨d.merge, d.memory, d.flips, p.ket⟩

noncomputable def plain (d : Device m) : Site m := d.site (resetZero m)

def Bad (d : Device m) : Prop :=
  d.merge.Fails ∨ d.memory.Fails ∨ Readout.Fails (F2.indicator d.flips)

def Clifford : Act n → Prop
  | .read _ dst => dst ≠ .t
  | _ => True

noncomputable def act (d : Device m) (a : Act n) : Run n m F2 :=
  liftInstrument (a.actual d.plain)

theorem actual_read (i : Fin n) {φ : PatchWord m → ℂ} {e : PatchWord m}
    (ok : ¬ Readout.Fails e) (y : PatchWord m)
    {ψ : SurfReg n m → ℂ} (enc : ψ ∈ surfRegCode n m) :
    Readout.actual i φ e y *ᵥ ψ = Readout.ideal i φ (Readout.decoded y • surfaceXLog m) *ᵥ ψ ∨
      Readout.actual i φ e y *ᵥ ψ = 0 := by
  obtain ⟨z, rfl⟩ := (Equiv.addRight e).surjective y
  change Readout.actual i φ e (z + e) *ᵥ ψ =
    Readout.ideal i φ (Readout.decoded (z + e) • surfaceXLog m) *ᵥ ψ ∨
    Readout.actual i φ e (z + e) *ᵥ ψ = 0
  rw [Readout.actual_eq]
  by_cases hz : z ∈ (surfaceCode m).C_Z.dual
  · left
    rw [Readout.decoded_eq ok hz, Readout.ideal_representative enc _ _ hz]
  · exact Or.inr (Readout.off_support i φ hz enc)

/-- Simulate a single physical instruction on the code. -/
theorem branch {d : Device m} (ok : ¬ d.Bad) (a : Act n) (free : Clifford a)
    {ψ : SurfReg n m → ℂ} (enc : ψ ∈ surfRegCode n m) (r : (d.act a).Tape) :
    (d.act a).run ψ r = 0 ∨ ∃ (q : (a.ideal m).Record) (c : ℂ),
      (d.act a).value r = (a.ideal m).bit q ∧
        (d.act a).run ψ r = c • ((a.ideal m).op q *ᵥ ψ) := by
  simp only [Bad, not_or] at ok
  cases a with
  | merge g =>
    obtain ⟨c, hc⟩ := (g.resolves d.merge ok.1).branch r
    exact Or.inr ⟨Record.bit r, c, rfl, hc _ enc⟩
  | gate g i j h =>
    change Memory.Tape m m at r
    obtain ⟨c, hc⟩ := (d.memory.resolves h ok.2.1).branch r
    refine Or.inr ⟨(), c, rfl, ?_⟩
    change d.memory.applyGate g i j r *ᵥ ψ = c • (g.ideal i m *ᵥ ψ)
    rw [Memory.Fault.applyGate, ← Matrix.mulVec_mulVec, hc _ (g.maps i enc), Matrix.one_mulVec]
  | read i dst =>
    change PatchWord m at r
    have hs : Target.supply d.plain.supply dst = Target.ket m dst := by
      cases dst with
      | zero | plus | y => rfl
      | t => exact (free rfl).elim
    let e := F2.indicator d.flips
    change Readout.actual i (Target.supply d.plain.supply dst) e r *ᵥ ψ = 0 ∨ _
    have h := actual_read (φ := Target.ket m dst) i ok.2.2 r enc
    rcases h with hr | hr
    · let z := Readout.decoded r • surfaceXLog m
      refine Or.inr ⟨z, 1, ?_, ?_⟩
      · change Readout.decoded r = Readout.rawBit z
        rw [Readout.rawBit, dotProduct_comm, smul_dotProduct,
          surfaceXLog_dotProduct_surfaceZLogRight, smul_eq_mul, mul_one]
      · change Readout.actual i (Target.supply d.plain.supply dst) e r *ᵥ ψ =
          (1 : ℂ) • (Readout.ideal i (Target.ket m dst) z *ᵥ ψ)
        rw [hs, one_smul]
        exact hr
    · left
      rw [hs]
      exact hr

def Free : {l : ℕ} → Gadget n l → Prop
  | _, .halt => True
  | _, .step a next => Clifford a ∧ ∀ b, Free (next b)

noncomputable def execute : {l : ℕ} → Gadget n l → (Fin l → Device m) → Run n m Unit
  | _, .halt, _ => Process.ret _ ()
  | _, .step a next, D => ((D 0).act a).bind fun b => execute (next b) (fun i => D i.succ)

theorem executes {G : Gadget n l} (D : Fin l → Device m) (ok : ∀ i, ¬ (D i).Bad)
    (free : Free G) {ψ φ : SurfReg n m → ℂ} (enc : ψ ∈ surfRegCode n m)
    (lands : G.Lands ψ φ) : (execute G D).Lands ψ φ := by
  induction G generalizing ψ with
  | halt =>
    rw [Gadget.Lands] at lands
    obtain ⟨c, rfl⟩ := lands
    rw [execute]
    exact (Process.lands_ret () _).smul _
  | step a next ih =>
    rw [Free] at free
    rw [Gadget.Lands] at lands
    rw [execute]
    intro r
    rw [Process.run_bind]
    rcases branch (ok 0) a free.1 enc r.1 with hz | ⟨q, c, hq, hc⟩
    · refine ⟨0, ?_⟩
      rw [hz, Process.run, Matrix.mulVec_zero, zero_smul]
    · have ih' := ih ((a.ideal m).bit q) (fun i => D i.succ) (fun i => ok i.succ)
        (free.2 _) (a.ideal_preserves m q ψ enc) (lands q)
      have H : (execute (next (((D 0).act a).value r.1)) (fun i => D i.succ)).Lands
          ((a.ideal m).op q *ᵥ ψ) φ := by rw [hq]; exact ih'
      rw [hc]
      exact H.smul c r.2

end Device

abbrev Bank (m l : ℕ) := Fin l → Device m

def Clear (D : Bank m l) : Prop := ∀ i, ¬ (D i).Bad

variable {D : Bank m 8}

noncomputable def cnot (D : Bank m 8) (c i : Fin n) (h : c ≠ i) : Run (n + 1) m Unit :=
  Device.execute (Logical.Gate.cnot c i h).gadget D

theorem cnot_lands (ok : Clear D) (c i : Fin n) (h : c ≠ i) (ψ : Logical.State n) :
    (cnot D c i h).Lands (encode m ψ) (encode m ((Logical.Gate.cnot c i h).apply ψ)) := by
  rw [← Logical.Gate.logical_apply]
  refine Device.executes _ ok ?_ (encode_mem m ψ) (Logical.Gate.gadget_lands _ _ _)
  simp [Logical.Gate.gadget, Gadget.cnot, Device.Free, Device.Clifford]

noncomputable def had (D : Bank m 8) (i : Fin n) : Run (n + 1) m Unit :=
  Device.execute (Logical.Gate.had i).gadget D

theorem had_lands (ok : Clear D) (i : Fin n) (ψ : Logical.State n) :
    (had D i).Lands (encode m ψ) (encode m ((Logical.Gate.had i).apply ψ)) := by
  rw [← Logical.Gate.logical_apply]
  refine Device.executes _ ok ?_ (encode_mem m ψ) (Logical.Gate.gadget_lands _ _ _)
  simp [Logical.Gate.gadget, Device.Free, Device.Clifford]

noncomputable def flip (d : Device m) (i : Fin n) : Run (n + 1) m F2 :=
  d.act (.gate .x i.succ 0 (Fin.succ_ne_zero i))

noncomputable def flipState (i : Fin n) : Logical.State n → Logical.State n :=
  linear fun x => ket (Function.update x i (x i + 1))

theorem flip_state (i : Fin n) (m : ℕ) (ψ : Logical.State n) :
    Memory.Gate.x.ideal i.succ m *ᵥ encode m ψ = encode m (flipState i ψ) := by
  change SurfaceCNOT.XL i.succ *ᵥ encode m ψ = _
  rw [encode_sum, flipState, linear, encode, Matrix.mulVec_sum, Matrix.mulVec_sum]
  simp only [Matrix.mulVec_smul, Logical.Gate.x_basis]
  simp only [← encode_ket, encode]

theorem flip_lands {d : Device m} (ok : ¬ d.Bad) (i : Fin n) (ψ : Logical.State n) :
    (flip d i).Lands (encode m ψ) (encode m (flipState i ψ)) := by
  rw [← flip_state]
  intro r
  rcases Device.branch ok (.gate .x i.succ 0 (Fin.succ_ne_zero i)) trivial
      (encode_mem m ψ) r with hz | ⟨_, c, _, hc⟩
  · exact ⟨0, hz.trans (zero_smul ..).symm⟩
  · exact ⟨c, hc⟩

noncomputable def measure (d : Device m) (i : Fin n) : Run (n + 1) m F2 :=
  d.act (.read i.succ .zero)

theorem measure_branch {d : Device m} (ok : ¬ d.Bad) (i : Fin n) (ψ : Logical.State n)
    (r : (measure d i).Tape) :
    ∃ c : ℂ, (measure d i).run (encode m ψ) r =
      c • encode m (Logical.read i ((measure d i).value r) ψ) := by
  unfold measure at *
  rcases Device.branch ok (.read i.succ .zero) (by simp [Device.Clifford])
      (encode_mem m ψ) r with hz | ⟨z, c, hq, hc⟩
  · exact ⟨0, hz.trans (zero_smul ..).symm⟩
  · change PatchWord m at z
    change _ = Readout.rawBit z at hq
    change _ = c • (Readout.ideal i.succ (Target.ket m .zero) z *ᵥ _) at hc
    rw [hq, hc, Logical.read_apply, smul_smul]
    exact ⟨_, rfl⟩

end LatticeSurgery.Seam.Parallel.Register.Factory
