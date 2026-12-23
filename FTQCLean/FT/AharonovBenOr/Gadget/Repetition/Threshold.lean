/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Repetition.Network
import FTQCLean.FT.AharonovBenOr.Foundation.SupportedReadout
import FTQCLean.FT.AharonovBenOr.Foundation.PhysicalAccuracy

/-!
# An unconditional stochastic threshold for the repetition sector

For an arbitrary finite network of bounded-arity basis gates, the compiled
circuit loads the classical instance, executes every gate including idles,
and reads all physical output sites. Correlated marks and a side record
can select arbitrary local CPTP replacements. The output is the actual
Born measurement, averaged without postselection.

This proves a restricted version of the SIAM §§7.5–7.7 argument. In
particular, the source's general quantum polynomial-code claim would
also have to protect interference between different computational paths.
-/

open Matrix Finset
open scoped ComplexOrder

namespace FTQCLean.AharonovBenOr.Repetition

noncomputable section

open SupportedChannel PhysicalClock

/-- One root per loading bank, gate (including idle), and readout bit. -/
abbrev Root (n m t : ℕ) := Fin n ⊕ (Fin t × Fin n) ⊕ Port n m

/-- This padded clock bounds the physical volume. Unused addresses have
no operation, and arbitrary extra marks there cannot improve the bound. -/
abbrev Clock (n m t r : ℕ) := Root n m t × Address (width m) r

def roots (n m t : ℕ) : ℕ := n + (t * n + n * m)

theorem card_root (n m t : ℕ) : Fintype.card (Root n m t) = roots n m t := by
  simp [Root, Port, roots]

theorem card_address (m r : ℕ) : Fintype.card (Address m r) = m ^ r := by
  induction r with
  | zero => exact Fintype.card_unit
  | succ r ih =>
    change Fintype.card (Fin m × Address m r) = _
    rw [Fintype.card_prod, Fintype.card_fin, ih, pow_succ']

theorem card_clock (n m t r : ℕ) :
    Fintype.card (Clock n m t r) = roots n m t * width m ^ r := by
  rw [Fintype.card_prod, card_root, card_address]

structure Plant (n m t r : ℕ) where
  start : Hardware n m r
  body : Fin t → Hardware n m r
  stop : Port n m → Detectors m r

def idlePlant (n m t r : ℕ) : Plant n m t r :=
  ⟨fun _ _ => quiet, fun _ _ _ => quiet, fun _ _ => cleanDetector⟩

variable {n m t r k : ℕ}

def flags (F : Finset (Clock n m t r)) (i : Root n m t) : Labels (width m) r :=
  Address.faultLabels (slot _ _ i) F

def Trajectory (p : Program n m t) (z : Data n m) (F : Finset (Clock n m t r))
    (x y : State n m r) : Prop :=
  ∃ u v, LayerRun (load z) (fun i => flags F (.inl i)) x u ∧
    Steps p (fun a i => flags F (.inr (.inl (a, i)))) u v ∧
    ∀ ij, Read (flags F (.inr (.inr ij))) (v ij) (y ij)

/-- Physical channel at one draw. Its only parameters are the program,
its classical instance, the marks and the individual leaf devices. -/
def simulate (p : Program n m t) (z : Data n m) (F : Finset (Clock n m t r))
    (d : Plant n m t r) : SupportedChannel (Trajectory p z F) := by
  let A := layer (load z) (fun i => flags F (.inl i)) d.start
  let B := execute p (fun a i => flags F (.inr (.inl (a, i)))) d.body
  let C := parallel fun ij => detector m r (flags F (.inr (.inr ij))) (d.stop ij)
  refine (A.thenDo (B.thenDo C)).weaken ?_
  rintro x y ⟨u, hu, v, hv, hy⟩
  exact ⟨u, v, hu, hv, hy⟩

/-- All input, body, and measurement flags are read from the same
physical fault set. -/
theorem sparse_roots (F : Finset (Clock n m t r)) :
    classify k F = ∅ ↔ ∀ i, Labels.Sparse k (flags F i) := by
  simp [classify, flags, Labels.Sparse, eq_empty_iff_forall_notMem]

theorem Trajectory.decoded {p : Program n m t} {z : Data n m} {F : Finset (Clock n m t r)}
    {x y : State n m r} (h : Trajectory p z F x y) (hm : 4 * k < m)
    (hf : classify k F = ∅) : decode y = computeProgram p z := by
  obtain ⟨u, v, hu, hv, hy⟩ := h
  have ha := (sparse_roots _).mp hf
  exact decode_read hm hy (fun ij => ha (.inr (.inr ij)))
    (hv.near hm (fun a i => ha (.inr (.inl (a, i)))) (loaded hu hm (fun i => ha (.inl i))))

/-- On a good physical history the entire residual reference is retained
in the correct classical outcome. No purity hypothesis is needed. -/
theorem simulate_cq {E : Type} [Fintype E] [DecidableEq E] (hm : 4 * k < m)
    (p : Program n m t) (z : Data n m) (F : Finset (Clock n m t r))
    (d : Plant n m t r) (hf : classify k F = ∅)
    (ρ : Matrix (State n m r × E) (State n m r × E) ℂ) :
    cq decode (((simulate p z F d).channel.tensorRight E).map ρ) =
      cq (fun _ => computeProgram p z) ρ :=
  (simulate p z F d).cq_map _ _ (fun _ _ h => h.decoded hm hf) ρ

/-- Deterministic ideal output distribution of the classical instance. -/
def point (z : Data n m) (o : Data n m) : ℝ := if z = o then 1 else 0

theorem point_dist (z : Data n m) : IsProbDist (point z) := by
  constructor
  · intro o
    unfold point
    split <;> norm_num
  · simp [point]

def observed (p : Program n m t) (z : Data n m) (F : Finset (Clock n m t r))
    (d : Plant n m t r) (ρ : Matrix (State n m r) (State n m r) ℂ) : Data n m → ℝ :=
  born decode ((simulate p z F d).channel.map ρ)

theorem observed_good (hm : 4 * k < m) (p : Program n m t) (z : Data n m)
    {F : Finset (Clock n m t r)} (d : Plant n m t r) (hf : classify k F = ∅)
    {ρ : Matrix (State n m r) (State n m r) ℂ} (ht : ρ.trace.re = 1) :
    observed p z F d ρ = point (computeProgram p z) := by
  rw [observed, (simulate p z F d).born_map (fun _ => computeProgram p z) decode
    (fun _ _ h => h.decoded hm hf)]
  funext o
  by_cases ho : computeProgram p z = o
  · simpa [born, mass, point, ho, trace, Matrix.diag] using ht
  · simp [born, mass, point, ho]

variable {Ω : Type} [Fintype Ω]

abbrev Record (n m t r : ℕ) (Ω : Type) := Finset (Clock n m t r) × Ω

def output (p : Program n m t) (z : Data n m) (law : FaultRecordLaw (Clock n m t r) Ω)
    (d : Record n m t r Ω → Plant n m t r)
    (ρ : Record n m t r Ω → Matrix (State n m r) (State n m r) ℂ) : Data n m → ℝ :=
  mix law fun x => observed p z x.1 (d x) (ρ x)

theorem output_dist (p : Program n m t) (z : Data n m) (law : FaultRecordLaw (Clock n m t r) Ω)
    (d : Record n m t r Ω → Plant n m t r)
    (ρ : Record n m t r Ω → Matrix (State n m r) (State n m r) ℂ)
    (hρ : ∀ x, (ρ x).PosSemidef) (ht : ∀ x, (ρ x).trace.re = 1) :
    IsProbDist (output p z law d ρ) :=
  mix_isProbDist law _ fun x => (simulate p z x.1 (d x)).output_dist decode (hρ x) (ht x)

/-- Nonasymptotic probability bound, without a correctness assumption on
*any* rectangle and without conditioning on a successful preparation. -/
theorem accuracy (hm : 4 * k < m) (p : Program n m t) (z : Data n m)
    (law : FaultRecordLaw (Clock n m t r) Ω) {q : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (hr : ∀ a, law.rates a ≤ q) (d : Record n m t r Ω → Plant n m t r)
    (ρ : Record n m t r Ω → Matrix (State n m r) (State n m r) ℂ)
    (hρ : ∀ x, (ρ x).PosSemidef) (ht : ∀ x, (ρ x).trace.re = 1) :
    statDist (output p z law d ρ) (point (computeProgram p z)) ≤
      roots n m t * bound (width m) k q r := by
  rw [← card_root]
  have hw : ReuseLE (some : Clock n m t r → Option _) 1 :=
    reuseLE_one _ fun _ _ _ hi hj => Option.some.inj (hi.trans hj.symm)
  refine mix_le law some k hw hq hq1 (by simpa only [pow_one] using hr) _
    (fun x => (simulate p z x.1 (d x)).output_dist decode (hρ x) (ht x)) (point_dist _) ?_
  intro x hx
  have he : pull some x.1 = x.1 := by ext a; simp [mem_pull]
  rw [coarse, he] at hx
  exact observed_good hm p z (d x) hx (ht x)

/-- Uniform positive threshold. The same compiled clock and circuit
skeleton work for all rates, joint laws, replacements and initial states.
The explicit clock size includes the preparation and detection layers. -/
theorem threshold (hk : 0 < k) (hm : 4 * k < m) (p : Program n m t) (z : Data n m)
    {ε : ℝ} (hε : 0 < ε) :
    let v := roots n m t
    let r := depth k v ε
    0 < cap (width m) k ∧
    (Fintype.card (Clock n m t r) : ℝ) ≤
      v * ((width m : ℝ) ^ 2 * logTarget v ε ^ Real.logb (k + 1 : ℝ) (width m)) ∧
    ∀ (Ω : Type) [Fintype Ω] (law : FaultRecordLaw (Clock n m t r) Ω),
      (∀ a, law.rates a ≤ cap (width m) k) →
      ∀ (d : Record n m t r Ω → Plant n m t r)
        (ρ : Record n m t r Ω → Matrix (State n m r) (State n m r) ℂ),
        (∀ x, (ρ x).PosSemidef) → (∀ x, (ρ x).trace.re = 1) →
        IsProbDist (output p z law d ρ) ∧
          statDist (output p z law d ρ) (point (computeProgram p z)) ≤ ε := by
  intro v r
  refine ⟨cap_pos _ _, ?_, ?_⟩
  · rw [card_clock]
    exact resource_at_depth v hk ε v _ (by rw [width_eq]; omega)
  · intro Ω inst law hr d ρ hρ ht
    exact ⟨output_dist p z law d ρ hρ ht,
      (accuracy hm p z law (cap_pos _ _).le (cap_le_one _ _) hr d ρ hρ ht).trans
        (bound_at_depth _ _ hk hε)⟩

end

end FTQCLean.AharonovBenOr.Repetition
