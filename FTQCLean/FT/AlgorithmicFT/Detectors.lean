/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AlgorithmicFT.LogicalRegions
import FTQCLean.FT.AlgorithmicFT.TypedRegions

/-!
# Detectors and logical outputs of a transversal circuit with syndrome extraction

For the physical circuit `L.withExtraction` of a transversal circuit `L` we define the detectors and
the logical outputs, and compute their noiseless law. There is one detector `(n, b, j)` for every
round `n`, block `b` and check `j`, and one output `(b, ℓ)` for every block `b` and logical qubit
`ℓ`. The output is the parity of the outcomes of the block `b` on the logical operator `G t ℓ`,
where `t` is the basis in which the block is measured.

## Main definitions

* `TimedCircuit.physicalBasis`: the bases in which the physical qubits are prepared.
* `TimedCircuit.detectorData`: the detectors and the outputs.

## Main statements

* `TimedCircuit.isRegion_detector`, `TimedCircuit.isRegion_output`: their regions.
* `TimedCircuit.eq_of_detectorRegion_ne_zero`: the regions of the detectors fix the input state.
* `TimedCircuit.eq_of_logicalRegion_ne_zero`: a reliable parity of the outputs restricts to a
  reliable parity of the logical circuit for each logical qubit.
-/

open Matrix Finset FlatCircuit QuantumCircuit

namespace TimedCircuit

variable {β ι K Λ : Type} [DecidableEq β] [DecidableEq K] [Fintype ι] [Fintype K]
  (L : TimedCircuit β) (pb mb : β → CheckBasis) (τ : K → CheckBasis) (H : Matrix K ι F2) {D : ℕ}
  (col : K → ι → Fin D) (G : CheckBasis → Matrix Λ ι F2)

/-- The basis in which a physical qubit is prepared. -/
def physicalBasis : L.PhysicalQubit ι K → CheckBasis
  | .inl (b, _) => pb b
  | .inr (_, _, j) => τ j

/-- The outcomes in the detector `(n, b, j)`. -/
def detectorMask (d : Fin L.N × β × K) : L.PhysicalQubit ι K → F2 :=
  L.regionMask (H d.2.2) (Pi.single d.2.2 1) (L.detectorX pb (τ d.2.2) d.1 d.2.1)
    (L.detectorY pb (τ d.2.2) d.1 d.2.1) (L.detectorMeas (τ d.2.2) d.1 d.2.1)

/-- The region of the detector `(n, b, j)`. -/
def detectorRegion (d : Fin L.N × β × K) (m : ℕ) : L.PhysicalQubit ι K → F2 :=
  L.region τ H col (τ d.2.2) (H d.2.2) (Pi.single d.2.2 1) (L.detectorX pb (τ d.2.2) d.1 d.2.1)
    (L.detectorY pb (τ d.2.2) d.1 d.2.1) (m / (2 * D + 2)) (m % (2 * D + 2))

/-- The parity of the outcomes of the measured blocks `v` on the vector `w`. -/
def blockMask (t : CheckBasis) (v : β → F2) (w : ι → F2) : L.PhysicalQubit ι K → F2 :=
  L.regionMask w 0 (L.logicalRegion t v) (fun n => L.logicalRegion t v (n + 1)) v

/-- The region of the parity of the outcomes of the measured blocks `v` on the vector `w`. -/
def blockRegion (t : CheckBasis) (v : β → F2) (w : ι → F2) (m : ℕ) : L.PhysicalQubit ι K → F2 :=
  L.region τ H col t w 0 (L.logicalRegion t v) (fun n => L.logicalRegion t v (n + 1))
    (m / (2 * D + 2)) (m % (2 * D + 2))

variable {L pb mb τ H col G}

omit [Fintype ι] [Fintype K] [DecidableEq K] in
theorem blockMask_inl (t : CheckBasis) (v : β → F2) (w : ι → F2) (b : β) (i : ι) :
    L.blockMask (K := K) t v w (.inl (b, i)) = v b * w i := rfl

omit [Fintype ι] [Fintype K] [DecidableEq K] in
theorem blockMask_inr (t : CheckBasis) (v : β → F2) (w : ι → F2) (q : Fin L.N × β × K) :
    L.blockMask (ι := ι) t v w (.inr q) = 0 := mul_zero _

variable [DecidableEq ι] [Fintype β]

/-- **The regions of the detectors** in the physical circuit. -/
theorem isRegion_detector (hcol : IsSchedule τ H col) (hL : L.IsTransversal pb mb)
    (d : Fin L.N × β × K) : (L.withExtraction τ H col hcol).IsRegion (fun _ _ => τ d.2.2)
      (L.detectorMask pb τ H d) (L.detectorRegion pb τ H col d) := by
  refine isRegion_withExtraction hcol hL.had_notMem (fun j hj => ?_) (.inl fun i => ?_)
    (isLogicalRegion_detector hL d.1.isLt d.2.1)
  · by_contra h
    exact hj (Pi.single_eq_of_ne (fun h' => h (by rw [h'])) _)
  · rw [sum_eq_single d.2.2 (fun j _ hj => by rw [Pi.single_eq_of_ne hj, zero_mul]) (by simp),
      Pi.single_eq_same, one_mul]

/-- **The regions of the parities of measured blocks** in the physical circuit. -/
theorem isRegion_block (hcol : IsSchedule τ H col) (hL : L.IsTransversal pb mb) {t : CheckBasis}
    {v : β → F2} (hv : ∀ b, v b ≠ 0 → mb b = t) (w : ι → F2) :
    (L.withExtraction τ H col hcol).IsRegion (fun _ _ => t) (L.blockMask t v w)
      (L.blockRegion τ H col t v w) :=
  isRegion_withExtraction hcol hL.had_notMem (fun _ hj => absurd rfl hj) (.inr fun _ _ => rfl)
    (isLogicalRegion_logicalRegion hL hv)

omit [DecidableEq ι] [Fintype β] in
/-- **The regions of the detectors at the start fix the input state.** -/
theorem eq_of_detectorRegion_ne_zero (hL : L.IsTransversal pb mb)
    (hcss : ∀ j j', τ j ≠ τ j' → H j ⬝ᵥ H j' = 0) (d : Fin L.N × β × K)
    (q : L.PhysicalQubit ι K) (h : L.detectorRegion pb τ H col d 0 q ≠ 0) :
    L.physicalBasis pb τ q = τ d.2.2 := by
  simp only [detectorRegion, Nat.zero_div, Nat.zero_mod] at h
  rcases q with ⟨b, i⟩ | ⟨k, b, j⟩
  · refine eq_of_detectorX_zero_ne_zero hL (n₀ := d.1) (b₀ := d.2.1) fun h0 => h ?_
    simp [region, h0]
  · by_contra hj
    refine h ?_
    have hj : τ j ≠ τ d.2.2 := hj
    have h1 : (∑ i, if 0 < (k : ℕ) ∨ 0 = (k : ℕ) ∧ 0 ≤ slot τ col j i then
        H j i * H d.2.2 i else 0) = 0 := by
      rw [← hcss j d.2.2 hj]
      exact sum_congr rfl fun i _ => ite_eq_left (by omega)
    simp only [region, hj, ite_false, h1, mul_zero, ite_self]

variable [Fintype Λ]

/-- **The detectors and the logical outputs** of the physical circuit. -/
noncomputable def detectorData (L : TimedCircuit β) (pb mb : β → CheckBasis) (τ : K → CheckBasis)
    (H : Matrix K ι F2) (col : K → ι → Fin D) (hcol : IsSchedule τ H col)
    (G : CheckBasis → Matrix Λ ι F2) :
    DetectorData (L.withExtraction τ H col hcol).flat (Fin L.N × β × K) (β × Λ) where
  det d := parityMask (L.detectorMask pb τ H d) (L.withExtraction τ H col hcol).flat
  obs o := parityMask (L.blockMask (mb o.1) (Pi.single o.1 1) (G (mb o.1) o.2))
    (L.withExtraction τ H col hcol).flat

/-- The regions of the logical outputs. -/
def outputRegion (L : TimedCircuit β) (mb : β → CheckBasis) (τ : K → CheckBasis)
    (H : Matrix K ι F2) (col : K → ι → Fin D) (G : CheckBasis → Matrix Λ ι F2) (o : β × Λ) :
    ℕ → L.PhysicalQubit ι K → F2 :=
  L.blockRegion τ H col (mb o.1) (Pi.single o.1 1) (G (mb o.1) o.2)

omit [Fintype Λ] in
theorem isRegion_output (hcol : IsSchedule τ H col) (hL : L.IsTransversal pb mb) (o : β × Λ) :
    (L.withExtraction τ H col hcol).IsRegion (fun _ _ => mb o.1)
      (L.blockMask (mb o.1) (Pi.single o.1 1) (G (mb o.1) o.2))
      (L.outputRegion mb τ H col G o) := by
  refine isRegion_block hcol hL (fun b hb => ?_) _
  by_contra h
  exact hb (Pi.single_eq_of_ne (fun h' => h (by rw [h'])) _)

/-- The parities of the outputs of one logical qubit. -/
theorem sum_smul_logicalRegion {t : CheckBasis} {a : β → F2} (ha : ∀ b, a b ≠ 0 → mb b = t) {n : ℕ}
    (hn : n ≤ L.N) :
    ∑ b, a b • L.logicalRegion (mb b) (Pi.single b 1) n = L.logicalRegion t a n := by
  have h1 : a = ∑ b, a b • (Pi.single b 1 : β → F2) := by
    funext c
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [h1, logicalRegion_sum a _ hn]
  refine sum_congr rfl fun b _ => ?_
  by_cases hb : a b = 0
  · rw [hb, zero_smul, zero_smul]
  · rw [ha b hb]

omit [DecidableEq K] [DecidableEq ι] in
/-- **Reliable parities of the outputs come from the logical circuit**: if the parity `a` of the
outputs is reliable of type `t`, then for each logical qubit `ℓ` the region of the parity `a (·, ℓ)`
in the logical circuit starts on blocks prepared in the basis `t`. -/
theorem eq_of_logicalRegion_ne_zero {t : CheckBasis} (hG : LinearIndependent F2 (G t))
    {a : β × Λ → F2}
    (ha : IsReliable (fun o => mb o.1) (L.outputRegion mb τ H col G) (L.physicalBasis pb τ) t a)
    (l : Λ) {b : β} (hb : L.logicalRegion t (fun b => a (b, l)) 0 b ≠ 0) : pb b = t := by
  by_contra hne
  refine hb ?_
  have h1 : ∑ l, L.logicalRegion t (fun b => a (b, l)) 0 b • G t l = 0 := by
    funext i
    have h2 : (∑ o, a o • L.outputRegion mb τ H col G o 0) (.inl (b, i)) = 0 := by
      by_contra h3
      exact hne (ha.2 (.inl (b, i)) h3)
    rw [Pi.zero_apply, ← h2, Fintype.sum_prod_type, sum_comm, Finset.sum_apply, Finset.sum_apply]
    refine sum_congr rfl fun l _ => ?_
    rw [← sum_smul_logicalRegion (mb := mb) (fun b hb => ha.1 (b, l) hb) (Nat.zero_le _),
      Pi.smul_apply, Finset.sum_apply, Finset.sum_apply, smul_eq_mul, sum_mul]
    refine sum_congr rfl fun c _ => ?_
    by_cases hc : a (c, l) = 0
    · simp [hc]
    · have hc' : mb c = t := ha.1 (c, l) hc
      simp [outputRegion, blockRegion, region, hc', mul_assoc]
  exact Fintype.linearIndependent_iff.1 hG _ h1 l

end TimedCircuit
