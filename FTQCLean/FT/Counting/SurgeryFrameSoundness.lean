/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.SmoothSeamGadget
import FTQCLean.FT.LatticeSurgery

/-!
# Soundness of lattice-surgery computations from the exact surgery identities

`SurfaceComputation.surface_threshold_clifford` (`FTQCLean.FT.Counting.SmoothSeamGadget`) bounds
the failure of a Clifford surface-code computation, but takes the statement "a run on which no
gadget fails computes the right answer" as the field `Computation.sound` of the computation.
This file derives that field for a concrete class of computations: **circuits of logical
operations on surface-code patches tracked in the Pauli frame** (Dennis–Kitaev–Landahl–Preskill,
arXiv:quant-ph/0110143, §6.3 and §8: errors of a gadget are logical Pauli operators that the
classical controller carries forward; Horsman et al., arXiv:1111.4022, §4: the surgery CNOT is a
Pauli-frame protocol).

* `SurgeryFrame.LogicalOp`: the logical operations: idle (memory rounds), preparation of `|0̄⟩`
  or `|+̄⟩`, destructive `Z̄` or `X̄` readout, and the surgery CNOT. `LogicalOp.act`: the ideal
  propagation of a logical Pauli frame `(x, z)` through the operation (a CNOT copies `x_c` into
  `x_t` and `z_t` into `z_c`; a preparation erases the frame of its patch); `LogicalOp.record`:
  the flip of a readout record by the incoming frame.
* `SurgeryFrame.Circuit`: **the class.** A finite sequence of gadgets, each performing one
  logical operation, with a region of locations and, in each run, a vector of *discrepancy bits*
  (decoded minus true logical bits of the gadget: the announced seam parities of merges, the frame
  bits of splits, the decoded readout bit, the logical class of a memory or preparation
  residual). A gadget injects into the frame an image of its discrepancy bits that vanishes at
  zero (`inject_zero`) and may flip its own record (`flip_zero`). A gadget *fails* when one of
  its discrepancy bits is nonzero; the run is *wrong* when some readout record is flipped or the
  final frame is nonzero.
* `Circuit.sound`, `Circuit.toComputation`: **the soundness field, derived**: a run with no failed
  gadget has zero frame throughout, hence no flipped record and a correct output.
* `surface_threshold_surgery_circuit`: **the threshold theorem for this class with no soundness
  hypothesis**: the conclusion of `surface_threshold_clifford` for every circuit whose gadgets
  are composite, seam gadgets, surgery CNOTs or witnessed, with failure events the discrepancy
  events.
* `surfaceCode_latticeSurgeryCNOT_decoded`: **the frame injection of the surgery CNOT, from the
  exact identity** `LatticeSurgery.surfaceCode_latticeSurgeryCNOT`. If the decoders announce the
  outcomes `m₁ + δ₁` (`Z̄_C Z̄_A`), `m₂ + δ₂` (`X̄_A X̄_T`) and `m₃ + δ₃` (`Z̄_A`) instead of the
  true `m₁, m₂, m₃`, the output is the ideal output (`CNOT` on control and target, ancilla in
  `|m₃⟩`, the same scalar) followed by the logical Pauli `Z̄_C^{δ₂} ⊗ 1 ⊗ X̄_T^{δ₁ + δ₃}`. This
  is the injection `cnotInject` on the merge and readout bits; at `δ = 0` it is the exact CNOT.
* `cnot_witnessed`: the failure event of a surgery CNOT with its ancilla preparation and readout
  (six discrepancy bits) is witnessed with weight `6 · uniformBound c Δ p d` when the four seam
  bits form an `IsSurgeryCNOT` gadget and the preparation and readout are witnessed with
  `uniformBound c Δ p d` each.

**Scope restriction (surgery frame):** the class is the Pauli-frame class: a gadget acts as its
ideal logical operation followed by a logical Pauli error determined by its discrepancy bits.
For the merges and the ancilla readout of the surgery CNOT this form is derived from the exact
identity (`surfaceCode_latticeSurgeryCNOT_decoded`); for memory rounds, preparations, readouts and
the split frame bits it is the definition of the class (the injection of a split bit is the
logical string named in `FTQCLean.FT.Counting.SeamSplitGadget`, `X̄` of the control for the smooth
split and `Z̄` of the target for the rough split; the injection of an ancilla preparation error
`Z̄_A` is that of a flipped `X̄_A X̄_T` outcome). Soundness does not depend on these choices: any
injection vanishing at zero gives it. Magic-state slots are not in the class. See
`docs/paper-gaps/dklp02_surgery_seams.tex`. The forms of memory, preparation and readout are
derived on any logical block in `FTQCLean.FT.Counting.SurgeryFrameGadgets`.
-/

open Finset

namespace SurfaceComputation.SurgeryFrame

/-! ### Logical operations and the Pauli frame -/

/-- **The logical Pauli frame** of `n` patches: the `X̄` part and the `Z̄` part (DKLP §6.3: the
classical record of the logical Pauli operators applied by failed recoveries). -/
abbrev Frame (n : ℕ) := (Fin n → F2) × (Fin n → F2)

/-- **The logical operations of a lattice-surgery computation** (DKLP §8; Horsman et al. §3–§4):
idle memory rounds, preparation of `|0̄⟩` or `|+̄⟩`, destructive `Z̄` or `X̄` readout and the
surgery CNOT from control `c` to target `t`. -/
inductive LogicalOp (n : ℕ)
  | idle
  | prepZ (q : Fin n)
  | prepX (q : Fin n)
  | readZ (q : Fin n)
  | readX (q : Fin n)
  | cnot (c t : Fin n)

namespace LogicalOp

variable {n : ℕ}

/-- The frame with the entries of patch `q` erased (DKLP §8.2: a fresh preparation removes the
logical error of the patch it replaces). -/
def erase (q : Fin n) (e : Frame n) : Frame n :=
  (Function.update e.1 q 0, Function.update e.2 q 0)

/-- **Ideal propagation of a logical Pauli frame through an operation** (DKLP §6.3; Horsman et
al. §4): a CNOT conjugates `X̄_c ↦ X̄_c X̄_t` and `Z̄_t ↦ Z̄_c Z̄_t`, a preparation erases the frame
of its patch, the other operations keep the frame. -/
def act : LogicalOp n → Frame n → Frame n
  | idle, e => e
  | prepZ q, e => erase q e
  | prepX q, e => erase q e
  | readZ _, e => e
  | readX _, e => e
  | cnot c t, e =>
    (Function.update e.1 t (e.1 t + e.1 c), Function.update e.2 c (e.2 c + e.2 t))

/-- The zero frame propagates to the zero frame (DKLP §6.3). -/
theorem act_zero (o : LogicalOp n) : o.act 0 = 0 := by
  cases o <;> ext <;> simp [act, erase]

/-- **The flip of a readout record by the incoming frame** (DKLP §8.1): a `Z̄` readout is flipped
by the `X̄` part at its patch, an `X̄` readout by the `Z̄` part; other operations record nothing. -/
def record : LogicalOp n → Frame n → F2
  | readZ q, e => e.1 q
  | readX q, e => e.2 q
  | _, _ => 0

/-- The zero frame flips no record (DKLP §8.1). -/
theorem record_zero (o : LogicalOp n) : o.record 0 = 0 := by
  cases o <;> rfl

end LogicalOp

/-! ### Circuits of gadgets -/

/-- **A lattice-surgery circuit in the Pauli-frame class** (DKLP §6.3 and §8; Horsman et al.
§4). `K` gadgets in time order on `n` logical patches; gadget `k` performs the logical operation
`op k` on the locations `region k`; in a run `ω` it has the discrepancy bits `bits k ω` (decoded
minus true logical bits), injects `inject k (bits k ω)` into the frame after its ideal action and
flips its own record by `flip k (bits k ω)`; both vanish when the bits do. -/
structure Circuit (n : ℕ) (Loc Ω : Type*) where
  /-- The number of gadgets. -/
  K : ℕ
  /-- The logical operation of each gadget. -/
  op : Fin K → LogicalOp n
  /-- The number of discrepancy bits of each gadget. -/
  width : Fin K → ℕ
  /-- The locations of each gadget. -/
  region : Fin K → Finset Loc
  /-- The discrepancy bits of each gadget in each run. -/
  bits : (k : Fin K) → Ω → Fin (width k) → F2
  /-- The logical Pauli error injected by the discrepancy bits. -/
  inject : (k : Fin K) → (Fin (width k) → F2) → Frame n
  /-- No discrepancy, no injected error. -/
  inject_zero : ∀ k, inject k 0 = 0
  /-- The flip of the gadget's own record by its discrepancy bits. -/
  flip : (k : Fin K) → (Fin (width k) → F2) → F2
  /-- No discrepancy, no flip. -/
  flip_zero : ∀ k, flip k 0 = 0

namespace Circuit

variable {n : ℕ} {Loc Ω : Type*} (C : Circuit n Loc Ω)

/-- **The frame before gadget `j`** in the run `ω` (DKLP §6.3): start from the zero frame, and
at each gadget propagate ideally and add the injected error. -/
def frame (ω : Ω) : ℕ → Frame n
  | 0 => 0
  | j + 1 =>
    if h : j < C.K then (C.op ⟨j, h⟩).act (frame ω j) + C.inject ⟨j, h⟩ (C.bits ⟨j, h⟩ ω)
    else frame ω j

/-- The flip of the record of gadget `k` in the run `ω` (DKLP §8.1). -/
def recordFlip (k : Fin C.K) (ω : Ω) : F2 :=
  (C.op k).record (C.frame ω k) + C.flip k (C.bits k ω)

/-- **The failure event of a gadget**: one of its discrepancy bits is nonzero (DKLP §5.2: the
decoder announces a wrong logical value). -/
def fails (k : Fin C.K) (ω : Ω) : Prop := C.bits k ω ≠ 0

/-- **A wrong run**: some readout record is flipped, or the final logical frame is nonzero
(DKLP §6.3). -/
def wrong (ω : Ω) : Prop := (∃ k, C.recordFlip k ω ≠ 0) ∨ C.frame ω C.K ≠ 0

/-- With no discrepancy at all, the frame stays zero (DKLP §6.3). -/
theorem frame_eq_zero {ω : Ω} (h : ∀ k, C.bits k ω = 0) : ∀ j, C.frame ω j = 0
  | 0 => rfl
  | j + 1 => by
    rw [frame]
    split_ifs with hj
    · rw [frame_eq_zero h j, LogicalOp.act_zero, h, C.inject_zero, add_zero]
    · exact frame_eq_zero h j

/-- **Soundness, derived** (DKLP §6.3; Horsman et al. §4): a wrong run has a failed gadget. -/
theorem sound (ω : Ω) (hw : C.wrong ω) : ∃ k, C.fails k ω := by
  by_contra hne
  push Not at hne
  have h : ∀ k, C.bits k ω = 0 := fun k => by simpa [fails] using hne k
  have hf := C.frame_eq_zero h
  rcases hw with ⟨k, hk⟩ | hk
  · apply hk
    rw [recordFlip, hf, LogicalOp.record_zero, h, C.flip_zero, add_zero]
  · exact hk (hf _)

/-- **The circuit as a computation of `FTQCLean.FT.SurfaceFactory`** with no magic slot and its
soundness field proved (`sound`) (Gottesman §17.3.5; DKLP §6.3). -/
def toComputation : Computation Loc Ω where
  G := C.K
  region := C.region
  fails := C.fails
  nT := 0
  slotRegion := fun j => j.elim0
  slot := fun j => j.elim0
  wrong := C.wrong
  sound := fun ω h => Or.inl (C.sound ω h)

end Circuit

/-! ### The threshold theorem for the class -/

open scoped Classical in
/-- **Threshold theorem for lattice-surgery circuits, with soundness derived** (Gottesman
§17.3.5 with DKLP §5.2–5.3, §6.3; Horsman et al. §3–§4). For `Δ ≥ 10`, `n ≥ 4`, `c ≥ 12` and
`2 e Δ √p < 1` there are constants `a, b` such that for every `N ≥ 1` and `0 < ε ≤ 1` there is a
distance `d ≥ 1`, `d ≤ a log (N / ε) + b`, such that every circuit `C` of the Pauli-frame class
on any number of patches, with at most `cG N` gadgets, each of which (with its discrepancy event
as failure event) is a composite of at most `n` basic gadgets, a seam gadget, a surgery CNOT or
witnessed with `uniformBound (n c) Δ p d`, is wrong with probability at most `ε`. No soundness
hypothesis and no factory hypothesis. -/
theorem surface_threshold_surgery_circuit {Δ n : ℕ} (hΔ : 10 ≤ Δ) (hn : 4 ≤ n) {c cG p : ℝ}
    (hc : 12 ≤ c) (hcG : 0 ≤ cG) (hp : 0 < p) (hr : 2 * Real.exp 1 * Δ * Real.sqrt p < 1) :
    ∃ a b : ℝ, ∀ (N : ℕ) (ε : ℝ), 1 ≤ N → 0 < ε → ε ≤ 1 →
      ∃ d : ℕ, 1 ≤ d ∧ (d : ℝ) ≤ a * Real.log (N / ε) + b ∧
        ∀ {Loc Ω : Type} [Fintype Loc] [DecidableEq Loc] [Fintype Ω] (path : Ω → Finset Loc)
          (μ : Ω → ℝ), (∀ ω, 0 ≤ μ ω) → IsLocalStochastic (pathLaw path μ) (fun _ => p) →
          ∀ {q : ℕ} (C : Circuit q Loc Ω), (C.K : ℝ) ≤ cG * N →
          (∀ k, IsGadgetComposite n path (C.region k) (C.fails k) d ∨
            IsSurgeryGadget path (C.region k) (C.fails k) d ∨
            IsSurgeryCNOT path (C.region k) (C.fails k) d ∨
            Witnessed path (fun _ => p) (C.region k) (C.fails k) (uniformBound (n * c) Δ p d)) →
          ∑ ω with C.wrong ω, μ ω ≤ ε := by
  obtain ⟨a, b, H⟩ := surface_threshold_clifford hΔ hn hc hcG hp hr
  refine ⟨a, b, fun N ε hN hε hε1 => ?_⟩
  obtain ⟨d, hd, hdl, hfail⟩ := H N ε hN hε hε1
  refine ⟨d, hd, hdl, ?_⟩
  intro Loc Ω _ _ _ path μ hμ noise q C hG hgad
  exact hfail path μ hμ noise C.toComputation hG rfl hgad

/-! ### The surgery CNOT -/

section CNOT

variable {n : ℕ}

/-- **The frame injection of the surgery CNOT with its ancilla** (Horsman et al. §4; derived for
the bits `0, 1, 2` in `surfaceCode_latticeSurgeryCNOT_decoded`). Bits: `0` the `Z̄_C Z̄_A`
merge, `1` the `X̄_A X̄_T` merge, `2` the `Z̄_A` readout of the ancilla, `3` the ancilla
preparation (`Z̄_A` on `|+̄⟩`, equivalent to a flipped bit `1`), `4` the smooth split (`X̄_C`), `5`
the rough split (`Z̄_T`). -/
def cnotInject (c t : Fin n) (δ : Fin 6 → F2) : Frame n :=
  (Pi.single t (δ 0 + δ 2) + Pi.single c (δ 4), Pi.single c (δ 1 + δ 3) + Pi.single t (δ 5))

/-- The surgery CNOT injects no error without discrepancy (Horsman et al. §4). -/
theorem cnotInject_zero (c t : Fin n) : cnotInject c t 0 = 0 := by
  ext <;> simp [cnotInject]

variable {Loc Ω : Type*} {path : Ω → Finset Loc}

/-- **The failure event of a surgery CNOT with ancilla preparation and readout is witnessed**
(DKLP §5.2–5.3 for each seam gadget; Horsman et al. §4). If the event of the seam bits `0, 1,
4, 5` is a surgery CNOT of distance `d` in `R`, and the ancilla readout (bit `2`) and preparation
(bit `3`) events are witnessed in `R` with `uniformBound c Δ p d`, the event "some bit is
nonzero" is witnessed in `R` with `6 · uniformBound c Δ p d` (`Δ ≥ 2`, `c ≥ 12`). -/
theorem cnot_witnessed {R : Finset Loc} {δ : Ω → Fin 6 → F2} {d Δ : ℕ}
    {c p : ℝ}
    (hseam : IsSurgeryCNOT path R (fun ω => δ ω 0 ≠ 0 ∨ δ ω 1 ≠ 0 ∨ δ ω 4 ≠ 0 ∨ δ ω 5 ≠ 0) d)
    (hread : Witnessed path (fun _ => p) R (fun ω => δ ω 2 ≠ 0) (uniformBound c Δ p d))
    (hprep : Witnessed path (fun _ => p) R (fun ω => δ ω 3 ≠ 0) (uniformBound c Δ p d))
    (hΔ : 2 ≤ Δ) (hc : 12 ≤ c) (hp : 0 ≤ p) (hr : 2 * Real.exp 1 * Δ * Real.sqrt p < 1) :
    Witnessed path (fun _ => p) R (fun ω => δ ω ≠ 0) (6 * uniformBound c Δ p d) := by
  classical
  have w := (hseam.witnessed hΔ hc hp hr).or (fun _ => hp) (hread.or (fun _ => hp) hprep)
  refine w.mono (by simp) (fun ω h => ?_) (by ring_nf; rfl)
  by_contra hno
  simp only [not_or, not_not] at hno
  obtain ⟨⟨h0, h1, h4, h5⟩, h2, h3⟩ := hno
  apply h
  funext i
  fin_cases i <;> simpa

end CNOT

/-! ### The frame injection of the surgery CNOT, from the exact identity -/

section Decoded

open LatticeSurgery Matrix

/-- A Pauli operator squaring to one has `P ^ (a + b).val = P ^ a.val * P ^ b.val` for bits
`a, b` (DKLP §6.3: Pauli frame bits add modulo two). -/
theorem pow_val_add {M : Type*} [Monoid M] {P : M} (hP : P * P = 1) (a b : F2) :
    P ^ (a + b).val = P ^ a.val * P ^ b.val := by
  fin_cases a <;> fin_cases b
  · change P ^ 0 = P ^ 0 * P ^ 0
    rw [pow_zero, one_mul]
  · change P ^ 1 = P ^ 0 * P ^ 1
    rw [pow_zero, one_mul]
  · change P ^ 1 = P ^ 1 * P ^ 0
    rw [pow_zero, mul_one]
  · change P ^ 0 = P ^ 1 * P ^ 1
    rw [pow_zero, pow_one, hP]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The decoded Pauli-frame correction of the surgery CNOT** (Horsman et al. §4): the
correction for the announced outcomes `m + δ` is the correction for the true outcomes `m`
followed by `Z̄_C^{δ₂} ⊗ 1 ⊗ X̄_T^{δ₁ + δ₃}`. -/
theorem cnotCorr_add (BC BT : LogicalBlock ι) (m₁ m₂ m₃ δ₁ δ₂ δ₃ : F2) :
    cnotCorr BC ι BT (m₁ + δ₁) (m₂ + δ₂) (m₃ + δ₃) =
      triBlockPauli (BC.logZ ^ δ₂.val) 1 (BT.logX ^ (δ₁ + δ₃).val) *
        cnotCorr BC ι BT m₁ m₂ m₃ := by
  have hZ : BC.logZ * BC.logZ = 1 :=
    GenPauli.isHermitian_iff_mul_self.mp BC.isHermitian_logZ
  have hX : BT.logX * BT.logX = 1 :=
    GenPauli.isHermitian_iff_mul_self.mp BT.isHermitian_logX
  have e1 : m₂ + δ₂ = δ₂ + m₂ := add_comm _ _
  have e2 : m₁ + δ₁ + (m₃ + δ₃) = (δ₁ + δ₃) + (m₁ + m₃) := by ring
  rw [cnotCorr, cnotCorr, e1, e2, pow_val_add hZ, pow_val_add hX, triBlockPauli, triBlockPauli,
    triBlockPauli, ← blockPauli_mul, ← blockPauli_mul, one_mul]

/-- **The surgery CNOT with decoded outcomes** (Horsman et al. §4; DKLP §6.3): if the decoders
announce `m₁ + δ₁`, `m₂ + δ₂`, `m₃ + δ₃` for the true outcomes `m₁` (`Z̄_C Z̄_A`), `m₂`
(`X̄_A X̄_T`) and `m₃` (`Z̄_A`), the output of the protocol on three `surfaceCode m` patches is the
exact output of `LatticeSurgery.surfaceCode_latticeSurgeryCNOT` (the logical CNOT, ancilla in
`|m₃⟩`) followed by the logical Pauli `Z̄_C^{δ₂} ⊗ 1 ⊗ X̄_T^{δ₁ + δ₃}`. At `δ = 0` the output is
the exact CNOT. -/
theorem surfaceCode_latticeSurgeryCNOT_decoded (m : ℕ) (m₁ m₂ m₃ δ₁ δ₂ δ₃ : F2)
    (c : F2 → F2 → ℂ) :
    let B := surfaceLogicalBlock m
    Pauli.toMatrix (cnotCorr B (SurfaceQubit m) B (m₁ + δ₁) (m₂ + δ₂) (m₃ + δ₃)) *ᵥ
        (Pauli.measProj (cnotZA (SurfaceQubit m) B (SurfaceQubit m)) m₃ *ᵥ
          (Pauli.measProj (cnotXX (SurfaceQubit m) B B) m₂ *ᵥ
            (Pauli.measProj (cnotZZ B B (SurfaceQubit m)) m₁ *ᵥ
              (∑ a : F2, ∑ b : F2, c a b • tensorTri (B.ket a) B.ketPlus (B.ket b))))) =
      Pauli.toMatrix (triBlockPauli (B.logZ ^ δ₂.val) 1 (B.logX ^ (δ₁ + δ₃).val)) *ᵥ
        ((((2 * Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (-1 : ℂ) ^ (m₂ * (m₁ + m₃)).val) •
          (∑ a : F2, ∑ b : F2, c a b • tensorTri (B.ket a) (B.ket m₃) (B.ket (b + a)))) := by
  intro B
  have h := surfaceCode_latticeSurgeryCNOT m m₁ m₂ m₃ c
  simp only at h
  rw [cnotCorr_add, map_mul, ← Matrix.mulVec_mulVec, h]

end Decoded

end SurfaceComputation.SurgeryFrame
