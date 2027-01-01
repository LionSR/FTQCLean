/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Factory.Device

/-!
# Noisy memory inside a distillation candidate

Each active instruction has four separate physical ports. Port zero
performs the instruction. First, ports one through three each run a
noisy memory step on a different pair of the six patches. Every patch
participates exactly once, including the work patch. The smaller
two-patch injection test uses just the first pair. A shorter feedback
branch still executes all remaining sweeps. All syndrome reports
are part of the private record.

This specifies noise between operations of the candidate circuit.
Noisy storage of the waiting children is added separately in
`SurfaceFactoryWait` before the completed candidate is selected.

-/

open Finset Matrix SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory

open Logical

variable {n m l : ℕ}

abbrev Cycle (m : ℕ) := Fin 4 → Device m

namespace Cycle

def Good (D : Cycle m) : Prop := ∀ i, ¬ (D i).Bad

def left (n : ℕ) (i : Fin 3) (h : 2 * i.val + 1 < n) : Fin n := ⟨2 * i.val, by omega⟩

def right (n : ℕ) (i : Fin 3) (h : 2 * i.val + 1 < n) : Fin n := ⟨2 * i.val + 1, h⟩

theorem distinct (n : ℕ) (i : Fin 3) (h : 2 * i.val + 1 < n) :
    left n i h ≠ right n i h := by
  intro e
  have := congrArg Fin.val e
  simp [left, right] at this

/-- The memory ports partition all five data patches and the work patch. -/
theorem covers (q : Fin 6) :
    ∃! i : Fin 3, ∃ h : 2 * i.val + 1 < 6, left 6 i h = q ∨ right 6 i h = q := by
  refine ⟨⟨q.val / 2, by omega⟩, ⟨by omega, ?_⟩, ?_⟩
  · simp only [left, right, Fin.ext_iff]
    omega
  · rintro i ⟨h, hi⟩
    simp only [left, right, Fin.ext_iff] at hi ⊢
    omega

noncomputable def pair (D : Cycle m) (n : ℕ) (i : Fin 3) : Run n m Unit :=
  if h : 2 * i.val + 1 < n then
    let f := (D i.succ).memory
    ⟨Memory.Tape m m, fun _ => (), f.recover (left n i h) (right n i h),
      lift_tp (distinct n i h) f.tp⟩
  else Process.ret _ ()

theorem pair_lands {D : Cycle m} (ok : D.Good) (i : Fin 3)
    {ψ : SurfReg n m → ℂ} (enc : ψ ∈ surfRegCode n m) :
    (D.pair n i).Lands ψ ψ := by
  rw [pair]
  split_ifs with h
  · intro r
    have clear : ¬ (D i.succ).memory.Fails := fun he => ok i.succ (Or.inr (Or.inl he))
    obtain ⟨a, law⟩ := ((D i.succ).memory.resolves (distinct n i h) clear).branch r
    exact ⟨a, (law _ enc).trans (by rw [Matrix.one_mulVec])⟩
  · exact Process.lands_ret () _

noncomputable def sweep (D : Cycle m) (n : ℕ) : Run n m Unit :=
  (D.pair n 0).thenDo ((D.pair n 1).thenDo (D.pair n 2))

theorem sweep_lands {D : Cycle m} (ok : D.Good)
    {ψ : SurfReg n m → ℂ} (enc : ψ ∈ surfRegCode n m) :
    (D.sweep n).Lands ψ ψ :=
  (pair_lands ok 0 enc).comp ((pair_lands ok 1 enc).comp (pair_lands ok 2 enc))

noncomputable def act (D : Cycle m) (a : Act n) : Run n m F2 :=
  (D.sweep n).thenDo ((D 0).act a)

theorem branch {D : Cycle m} (ok : D.Good) (a : Act n) (free : Device.Clifford a)
    {ψ : SurfReg n m → ℂ} (enc : ψ ∈ surfRegCode n m) (r : (D.act a).Tape) :
    (D.act a).run ψ r = 0 ∨ ∃ (q : (a.ideal m).Record) (c : ℂ),
      (D.act a).value r = (a.ideal m).bit q ∧
        (D.act a).run ψ r = c • ((a.ideal m).op q *ᵥ ψ) := by
  unfold act Process.thenDo at *
  obtain ⟨b, hb⟩ := sweep_lands ok enc r.1
  rw [Process.run_bind, hb, Process.run_smul]
  rcases Device.branch (ok 0) a free enc r.2 with h | ⟨q, c, hq, hc⟩
  · exact Or.inl (by rw [h, smul_zero])
  · exact Or.inr ⟨q, b * c, hq, by rw [hc, mul_smul]⟩

/-- A padded slot still performs its full noisy sweep on live data. -/
noncomputable def padding (n : ℕ) : (l : ℕ) → (Fin l → Cycle m) → Run n m Unit
  | 0, _ => Process.ret _ ()
  | l + 1, D => ((D 0).sweep n).thenDo (padding n l fun i => D i.succ)

theorem padding_lands {D : Fin l → Cycle m} (ok : ∀ i, (D i).Good)
    {ψ : SurfReg n m → ℂ} (enc : ψ ∈ surfRegCode n m) :
    (padding n l D).Lands ψ ψ := by
  induction l with
  | zero => exact Process.lands_ret () _
  | succ l ih =>
    rw [padding]
    exact (sweep_lands (ok 0) enc).comp (ih (D := fun i => D i.succ) (fun i => ok i.succ))

noncomputable def execute : {l : ℕ} → Gadget n l → (Fin l → Cycle m) → Run n m Unit
  | l, .halt, D => padding n l D
  | _, .step a next, D => ((D 0).act a).bind fun b => execute (next b) (fun i => D i.succ)

theorem executes {G : Gadget n l} (D : Fin l → Cycle m) (ok : ∀ i, (D i).Good)
    (free : Device.Free G) {ψ φ : SurfReg n m → ℂ} (enc : ψ ∈ surfRegCode n m)
    (lands : G.Lands ψ φ) : (execute G D).Lands ψ φ := by
  induction G generalizing ψ with
  | halt =>
    rw [Gadget.Lands] at lands
    obtain ⟨c, rfl⟩ := lands
    rw [execute]
    intro r
    obtain ⟨a, ha⟩ := padding_lands ok enc r
    exact ⟨a * c, by rw [ha, mul_smul]⟩
  | step a next ih =>
    rw [Device.Free] at free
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

end Cycle

abbrev Bank (m l : ℕ) := Fin l → Cycle m

def Clear (D : Bank m l) : Prop := ∀ i, (D i).Good

variable {D : Bank m 8}

noncomputable def cnot (D : Bank m 8) (c i : Fin n) (h : c ≠ i) : Run (n + 1) m Unit :=
  Cycle.execute (Logical.Gate.cnot c i h).gadget D

theorem cnot_lands (ok : Clear D) (c i : Fin n) (h : c ≠ i) (ψ : Logical.State n) :
    (cnot D c i h).Lands (encode m ψ) (encode m ((Logical.Gate.cnot c i h).apply ψ)) := by
  rw [← Logical.Gate.logical_apply]
  refine Cycle.executes _ ok ?_ (encode_mem m ψ) (Logical.Gate.gadget_lands _ _ _)
  simp [Logical.Gate.gadget, Gadget.cnot, Device.Free, Device.Clifford]

noncomputable def had (D : Bank m 8) (i : Fin n) : Run (n + 1) m Unit :=
  Cycle.execute (Logical.Gate.had i).gadget D

theorem had_lands (ok : Clear D) (i : Fin n) (ψ : Logical.State n) :
    (had D i).Lands (encode m ψ) (encode m ((Logical.Gate.had i).apply ψ)) := by
  rw [← Logical.Gate.logical_apply]
  refine Cycle.executes _ ok ?_ (encode_mem m ψ) (Logical.Gate.gadget_lands _ _ _)
  simp [Logical.Gate.gadget, Device.Free, Device.Clifford]

noncomputable def flip (d : Cycle m) (i : Fin n) : Run (n + 1) m F2 :=
  d.act (.gate .x i.succ 0 (Fin.succ_ne_zero i))

noncomputable def flipState (i : Fin n) : Logical.State n → Logical.State n :=
  linear fun x => ket (Function.update x i (x i + 1))

theorem flip_state (i : Fin n) (m : ℕ) (ψ : Logical.State n) :
    Memory.Gate.x.ideal i.succ m *ᵥ encode m ψ = encode m (flipState i ψ) := by
  change SurfaceCNOT.XL i.succ *ᵥ encode m ψ = _
  rw [encode_sum, flipState, linear, encode, Matrix.mulVec_sum, Matrix.mulVec_sum]
  simp only [Matrix.mulVec_smul, Logical.Gate.x_basis]
  simp only [← encode_ket, encode]

theorem flip_lands {d : Cycle m} (ok : d.Good) (i : Fin n) (ψ : Logical.State n) :
    (flip d i).Lands (encode m ψ) (encode m (flipState i ψ)) := by
  rw [← flip_state]
  intro r
  rcases Cycle.branch ok (.gate .x i.succ 0 (Fin.succ_ne_zero i)) trivial
      (encode_mem m ψ) r with hz | ⟨_, c, _, hc⟩
  · exact ⟨0, hz.trans (zero_smul ..).symm⟩
  · exact ⟨c, hc⟩

noncomputable def measure (d : Cycle m) (i : Fin n) : Run (n + 1) m F2 :=
  d.act (.read i.succ .zero)

theorem measure_branch {d : Cycle m} (ok : d.Good) (i : Fin n) (ψ : Logical.State n)
    (r : (measure d i).Tape) :
    ∃ c : ℂ, (measure d i).run (encode m ψ) r =
      c • encode m (Logical.read i ((measure d i).value r) ψ) := by
  unfold measure at *
  rcases Cycle.branch ok (.read i.succ .zero) (by simp [Device.Clifford])
      (encode_mem m ψ) r with hz | ⟨z, c, hq, hc⟩
  · exact ⟨0, hz.trans (zero_smul ..).symm⟩
  · change PatchWord m at z
    change _ = Readout.rawBit z at hq
    change _ = c • (Readout.ideal i.succ (Target.ket m .zero) z *ᵥ _) at hc
    rw [hq, hc, Logical.read_apply, smul_smul]
    exact ⟨_, rfl⟩

end LatticeSurgery.Seam.Parallel.Register.Factory
