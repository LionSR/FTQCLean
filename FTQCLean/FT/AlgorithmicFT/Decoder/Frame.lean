/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AlgorithmicFT.Propagation

/-!
# Frame variables of a non-adaptive stabilizer circuit

Zhou et al., arXiv:2406.17653v2, SI §"Logical Qubit Initialization and Frame Variables" and
§"Interpreting Logical Measurement Results", describe the randomness of measurement-based logical
initialization by *frame variables* `g` (Pauli operators on the initialization boundary that act
trivially on the physical input state, after Gidney's Stim): the measurement record of a shot is a
reference record, plus the flips caused by the frame variables, plus the flips caused by the
faults `e`. We formalize this description as the *affine record model* `AFT.RecordModel`:

    record(g, e) = r₀ + R g + A e,

with the frame variables `g` uniformly distributed, the detectors `D` deterministic
(`D r₀ = 0` and `D R g = 0`), and the logical outputs `out` given as parities of the record. The
matrix `Λ = out · R` (`RecordModel.frameLogical`) records how frame variables flip logical
outputs (the matrix `Λ` of the SI).

## Main results

* `AFT.exists_mulVec_eq_iff`: over `F₂`, `u` lies in the range of `A` iff it is orthogonal to every
  `c` with `cᵀ A = 0`.
* `AFT.RecordModel.det_record`: the syndrome of a shot does not depend on the frame variables.
* `AFT.RecordModel.frameLaw_ideal_add`: adding a frame configuration `h` does not change the
  ideal output distribution.
* `AFT.RecordModel.frameLaw_correctedObs`, `AFT.RecordModel.frame_trivial`: **Zhou et al. SI Lemma
  *frame_trivial*.** For a fixed fault configuration `f = e ⊕ κ`, the distribution of the corrected
  logical observable `L_c = L(z) ⊕ F(κ) ⊕ F(λ)` does not depend on the frame repair `λ`; it is the
  ideal distribution when the fault configuration acts on the outputs as a frame image.
* `AFT.RecordModel.reliable`, `AFT.RecordModel.mem_reliable_iff_const`,
  `AFT.RecordModel.exists_frameLogical_iff`: the deterministic (reliable) output parities, and the
  characterization of frame images by them.

**Scope restriction (affine record model):** the outcome distribution of the circuit is taken in
its affine (Pauli-frame sampling) form `r₀ + R g + A e` with uniform `g`. For non-adaptive
stabilizer circuits started in a stabilizer state this form is derived from the stabilizer
simulation and the Born rule in `FTQCLean/FT/AlgorithmicFT/Decoder/StabRecord.lean`
(`AFT.FOp.StabLaw.recordModel`). The record models built by hand for transversal CNOT circuits
(`AFT.SectorCircuit.recordModel`) are identified with the derived one at the level of the decoding
problem (detectors, fault flips, outputs, frame logicals) in
`FTQCLean/FT/AlgorithmicFT/CNOT/Born.lean`, not as laws of the record. See
`docs/paper-gaps/zhou24_aft_frame_model.tex`.
-/

open Finset Matrix

namespace AFT

/-! ### Duality over `F₂` -/

section Duality

variable {m n : Type*} [Fintype m] [Fintype n]

/-- A linear functional on `m → F₂` is the dot product with its values on the unit vectors. -/
theorem linearMap_eq_dotProduct [DecidableEq m] (f : (m → F2) →ₗ[F2] F2) (v : m → F2) :
    f v = (fun i => f (Pi.single i 1)) ⬝ᵥ v := by
  classical
  rw [LinearMap.pi_apply_eq_sum_univ f v, dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_eq_mul, mul_comm]
  congr 2
  funext j
  by_cases h : i = j
  · subst h; simp
  · simp [h, Ne.symm h]

/-- **Duality over `F₂`.** A vector `u` is in the range of `A` if and only if `c ⬝ u = 0` for
every `c` with `cᵀ A = 0`. -/
theorem exists_mulVec_eq_iff (A : Matrix m n F2) (u : m → F2) :
    (∃ h, A *ᵥ h = u) ↔ ∀ c : m → F2, c ᵥ* A = 0 → c ⬝ᵥ u = 0 := by
  classical
  constructor
  · rintro ⟨h, rfl⟩ c hc
    rw [dotProduct_mulVec, hc, zero_dotProduct]
  · intro H
    by_contra hne
    have hu : u ∉ LinearMap.range A.mulVecLin := by
      rintro ⟨h, hh⟩
      exact hne ⟨h, hh⟩
    obtain ⟨f, hfu, hle⟩ := Submodule.exists_le_ker_of_notMem hu
    set c : m → F2 := fun i => f (Pi.single i 1)
    have hc : c ᵥ* A = 0 := by
      funext k
      have hk : f (A *ᵥ Pi.single k 1) = 0 :=
        hle ⟨Pi.single k 1, rfl⟩
      rw [linearMap_eq_dotProduct, dotProduct_mulVec, dotProduct_single, mul_one] at hk
      simpa [c] using hk
    exact hfu (by rw [linearMap_eq_dotProduct]; exact H c hc)

end Duality

/-! ### Uniform averages over frame variables -/

section FrameLaw

variable {G : Type*} [Fintype G] [DecidableEq G]

/-- The law of a function `X` of uniformly distributed frame variables `g : G → F₂`:
`frameLaw X a = Pr_g[X g = a]`. -/
noncomputable def frameLaw {α : Type*} [DecidableEq α] (X : (G → F2) → α) (a : α) : ℝ :=
  (∑ g : G → F2, if X g = a then (1 : ℝ) else 0) / Fintype.card (G → F2)

variable {α : Type*} [DecidableEq α]

theorem frameLaw_nonneg (X : (G → F2) → α) (a : α) : 0 ≤ frameLaw X a := by
  unfold frameLaw
  refine div_nonneg (sum_nonneg fun g _ => ?_) (Nat.cast_nonneg _)
  split_ifs <;> norm_num

theorem sum_frameLaw [Fintype α] (X : (G → F2) → α) : ∑ a, frameLaw X a = 1 := by
  unfold frameLaw
  rw [← Finset.sum_div, Finset.sum_comm]
  have hcard : (0 : ℝ) < Fintype.card (G → F2) := Nat.cast_pos.2 Fintype.card_pos
  rw [div_eq_one_iff_eq hcard.ne']
  simp

/-- Translating the frame variables does not change a law (`g ↦ g + h` is a bijection). -/
theorem frameLaw_comp_add (X : (G → F2) → α) (h : G → F2) :
    frameLaw (fun g => X (g + h)) = frameLaw X := by
  funext a
  unfold frameLaw
  congr 1
  exact Equiv.sum_comp (Equiv.addRight h) (fun g => if X g = a then (1 : ℝ) else 0)

/-- Adding a constant to an `F₂`-valued outcome shifts its law. -/
theorem frameLaw_add_const {β : Type*} [Fintype β] (X : (G → F2) → (β → F2)) (s : β → F2)
    (o : β → F2) : frameLaw (fun g => X g + s) o = frameLaw X (o + s) := by
  unfold frameLaw
  congr 1
  refine Finset.sum_congr rfl fun g _ => ?_
  have : X g + s = o ↔ X g = o + s := by
    constructor
    · intro h; rw [← h, add_assoc, F2.vec_add_self, add_zero]
    · intro h; rw [h, add_assoc, F2.vec_add_self, add_zero]
  simp only [this]

end FrameLaw

/-! ### The affine record model -/

/-- **The affine record model of a non-adaptive stabilizer circuit** (Zhou et al.,
arXiv:2406.17653v2, SI §"Logical Qubit Initialization and Frame Variables"): the record of a shot
with frame variables `g` and faults `e` is `ref + frame g + fault e`. The detectors `det` are
deterministic: they vanish on the reference record and on every frame configuration. The logical
outputs `out` are parities of the record. -/
structure RecordModel (Meas G Det Out ι : Type*) [Fintype Meas] [Fintype G] [Fintype ι] where
  /-- The reference record `r₀` (one noiseless shot). -/
  ref : Meas → F2
  /-- The flips of the record caused by the frame variables. -/
  frame : Matrix Meas G F2
  /-- The flips of the record caused by the fault mechanisms. -/
  fault : Matrix Meas ι F2
  /-- The detectors, as parities of the record. -/
  det : Matrix Det Meas F2
  /-- The logical outputs, as parities of the record. -/
  out : Matrix Out Meas F2
  /-- The detectors vanish on the reference record. -/
  det_ref : det *ᵥ ref = 0
  /-- The detectors are not flipped by frame variables. -/
  det_frame : ∀ g : G → F2, det *ᵥ (frame *ᵥ g) = 0

namespace RecordModel

variable {Meas G Det Out ι : Type*} [Fintype Meas] [Fintype G] [DecidableEq G]
  [Fintype Out] [Fintype ι] (M : RecordModel Meas G Det Out ι)

/-- The record of a shot with frame variables `g` and faults `e`. -/
def record (g : G → F2) (e : ι → F2) : Meas → F2 :=
  M.ref + M.frame *ᵥ g + M.fault *ᵥ e

/-- The matrix `Λ = out · frame`: how the frame variables flip the logical outputs (Zhou et al.,
arXiv:2406.17653v2, SI, the matrix `Λ`). -/
def frameLogical : Matrix Out G F2 :=
  M.out * M.frame

omit [DecidableEq G] [Fintype Out] in
/-- The syndrome of a shot does not depend on the frame variables. -/
theorem det_record (g : G → F2) (e : ι → F2) :
    M.det *ᵥ M.record g e = M.det *ᵥ (M.fault *ᵥ e) := by
  simp [record, mulVec_add, M.det_ref, M.det_frame]

omit [DecidableEq G] [Fintype Out] in
theorem out_record (g : G → F2) (e : ι → F2) :
    M.out *ᵥ M.record g e =
      M.out *ᵥ (M.ref + M.frame *ᵥ g) + M.out *ᵥ (M.fault *ᵥ e) := by
  simp [record, mulVec_add, add_assoc]

omit [DecidableEq G] [Fintype Out] in
theorem out_ref_frame_add (g h : G → F2) :
    M.out *ᵥ (M.ref + M.frame *ᵥ (g + h)) =
      M.out *ᵥ (M.ref + M.frame *ᵥ g) + M.frameLogical *ᵥ h := by
  simp [frameLogical, mulVec_add, mulVec_mulVec, add_assoc]

/-- The ideal (noiseless) output distribution: the law of the outputs of the reference record
flipped by uniformly random frame variables. -/
noncomputable def idealDist (o : Out → F2) : ℝ :=
  frameLaw (fun g => M.out *ᵥ (M.ref + M.frame *ᵥ g)) o

/-- **Frame variables do not change the output distribution.** Adding any frame configuration `h`
to the frame variables leaves the ideal output distribution unchanged (Zhou et al.,
arXiv:2406.17653v2, SI §"Interpreting Logical Measurement Results"). -/
theorem frameLaw_ideal_add (h : G → F2) :
    frameLaw (fun g => M.out *ᵥ (M.ref + M.frame *ᵥ (g + h))) = M.idealDist :=
  frameLaw_comp_add (fun g => M.out *ᵥ (M.ref + M.frame *ᵥ g)) h

/-- Adding a frame image `Λ h` to the outputs does not change the ideal distribution. -/
theorem frameLaw_ideal_add_frameLogical (h : G → F2) :
    frameLaw (fun g => M.out *ᵥ (M.ref + M.frame *ᵥ g) + M.frameLogical *ᵥ h) = M.idealDist := by
  simp_rw [← M.out_ref_frame_add]
  exact M.frameLaw_ideal_add h

/-- The corrected logical observable `L_c(z, κ, λ) = L(z) ⊕ F(κ) ⊕ F(λ)` of a record `z`, an
inferred recovery `κ` and a frame repair `λ` (Zhou et al., arXiv:2406.17653v2, SI, definition of
`L_c`). -/
def correctedObs (z : Meas → F2) (κ : ι → F2) (lam : G → F2) : Out → F2 :=
  M.out *ᵥ z + M.out *ᵥ (M.fault *ᵥ κ) + M.frameLogical *ᵥ lam

/-- The law of the corrected observable for fixed faults `e`, recovery `κ` and frame repair `λ`:
it is the ideal distribution shifted by the logical effect of the fault configuration
`f = e + κ`, whatever `λ` is. -/
theorem frameLaw_correctedObs (e κ : ι → F2) (lam : G → F2) (o : Out → F2) :
    frameLaw (fun g => M.correctedObs (M.record g e) κ lam) o =
      M.idealDist (o + M.out *ᵥ (M.fault *ᵥ (e + κ))) := by
  have hX : (fun g => M.correctedObs (M.record g e) κ lam) =
      fun g => M.out *ᵥ (M.ref + M.frame *ᵥ (g + lam)) + M.out *ᵥ (M.fault *ᵥ (e + κ)) := by
    funext g
    rw [correctedObs, out_record, out_ref_frame_add]
    simp only [mulVec_add]
    abel
  rw [hX, frameLaw_add_const, M.frameLaw_ideal_add lam]

/-- **Zhou et al., arXiv:2406.17653v2, SI Lemma *frame_trivial* (frame variables do not affect
the measurement distribution).** For a fixed fault configuration `f = e ⊕ κ`, the corrected
logical observable has the same distribution for every frame repair `λ`. -/
theorem frame_trivial (e κ : ι → F2) (lam lam' : G → F2) :
    frameLaw (fun g => M.correctedObs (M.record g e) κ lam) =
      frameLaw (fun g => M.correctedObs (M.record g e) κ lam') := by
  funext o
  rw [frameLaw_correctedObs, frameLaw_correctedObs]

/-- When the fault configuration `f = e ⊕ κ` acts on the logical outputs as a frame image `Λ h`,
the corrected logical observable has exactly the ideal distribution. -/
theorem frameLaw_correctedObs_eq_ideal (e κ : ι → F2) (lam : G → F2) {h : G → F2}
    (hf : M.out *ᵥ (M.fault *ᵥ (e + κ)) = M.frameLogical *ᵥ h) :
    frameLaw (fun g => M.correctedObs (M.record g e) κ lam) = M.idealDist := by
  funext o
  rw [frameLaw_correctedObs, hf]
  have := congrFun (M.frameLaw_ideal_add_frameLogical h) o
  rw [← this, frameLaw_add_const]
  rfl

/-! ### Reliable output parities -/

/-- The reliable (deterministic) output parities: the `c` with `cᵀ Λ = 0`. -/
def reliable : Submodule F2 (Out → F2) where
  carrier := {c | c ᵥ* M.frameLogical = 0}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at *
    rw [add_vecMul, ha, hb, add_zero]
  zero_mem' := by simp
  smul_mem' r c hc := by
    simp only [Set.mem_ofPred_eq] at *
    rw [smul_vecMul, hc, smul_zero]

omit [DecidableEq G] in
theorem mem_reliable {c : Out → F2} : c ∈ M.reliable ↔ c ᵥ* M.frameLogical = 0 :=
  Iff.rfl

omit [DecidableEq G] in
/-- A parity is reliable iff its value on the noiseless outputs does not depend on the frame
variables. -/
theorem mem_reliable_iff_const (c : Out → F2) :
    c ∈ M.reliable ↔ ∀ g : G → F2,
      c ⬝ᵥ (M.out *ᵥ (M.ref + M.frame *ᵥ g)) = c ⬝ᵥ (M.out *ᵥ M.ref) := by
  classical
  have key : ∀ g : G → F2, c ⬝ᵥ (M.out *ᵥ (M.ref + M.frame *ᵥ g)) =
      c ⬝ᵥ (M.out *ᵥ M.ref) + (c ᵥ* M.frameLogical) ⬝ᵥ g := by
    intro g
    rw [mulVec_add, dotProduct_add, mulVec_mulVec, ← dotProduct_mulVec]
    rfl
  rw [mem_reliable]
  constructor
  · intro hc g
    rw [key, hc, zero_dotProduct, add_zero]
  · intro H
    funext k
    have hk := H (Pi.single k 1)
    rw [key, dotProduct_single, mul_one] at hk
    simpa using hk

omit [DecidableEq G] in
/-- A vector of outputs is a frame image iff every reliable parity vanishes on it. -/
theorem exists_frameLogical_iff (u : Out → F2) :
    (∃ h, M.frameLogical *ᵥ h = u) ↔ ∀ c ∈ M.reliable, c ⬝ᵥ u = 0 :=
  exists_mulVec_eq_iff M.frameLogical u

end RecordModel

end AFT
