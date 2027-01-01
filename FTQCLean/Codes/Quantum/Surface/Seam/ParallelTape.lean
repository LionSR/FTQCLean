/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.Surface.Seam.ParallelHistory
import FTQCLean.Codes.Quantum.Surface.Seam.Cluster

/-!
# Physical tape consistency for simultaneous circuit faults

The first round attaches plus bridges and the last is followed by the actual
noisy destructive X split. A surviving incoming parity sector supplies a
compatible latent gauge for the effective data/report history of #58.
No terminal bulk or seam oracle is available to that decoder.
-/

open Finset Matrix
open LatticeSurgery.Seam.Noise (DataBits Rows ideal)
open LatticeSurgery.Seam.CircuitNoise (SplitFaults splitOperator)

namespace LatticeSurgery.Seam.Parallel

variable {m T : ℕ}

abbrev History (m T : ℕ) := Fin (T + 1) → List (Mark m)

/-- The data increment acts at the beginning of the effective slice;
hence its full syndrome must be removed from the current raw displacement. -/
noncomputable def effective (fs : History m T) : Time.History m T :=
  ⟨fun i => dataSum (fs i),fun i => curSum (fs i) + surfaceMergeHZ m *ᵥ dataSum (fs i),0⟩

noncomputable def through (fs : History m T) (o : Time.Tape m T) (i : Fin (T + 1)) :=
  Fin.induction (motive := fun _ => Matrix (DataBits m) (DataBits m) ℂ)
    (measured (fs 0) (o 0))
    (fun j A => measured (fs j.succ) (o j.succ) * A) i

noncomputable def protocol (fs : History m T) (o : Time.Tape m T) (h : SplitFaults m)
    (t : Fin m → F2) :=
  splitOperator h t * (through fs o (Fin.last T) * attach m)

private theorem before (fs : History m T) (o : Time.Tape m T) (i : Fin (T + 1))
    (x y : DataBits m) (hit : through fs o i y x ≠ 0) :
    y = x + Time.accumulated (effective fs) i ∧
      ∀ v ≤ i, o v = surfaceMergeHZ m *ᵥ (x + Time.accumulated (effective fs) v) +
        (effective fs).flip v := by
  induction i using Fin.induction generalizing y with
  | zero =>
    obtain ⟨hy,r⟩ := measured_support _ _ _ _ hit
    rw [Time.accumulated_zero]
    refine ⟨hy,?_⟩
    intro v hv
    obtain rfl := Fin.le_zero_iff.mp hv
    rw [Time.accumulated_zero,mulVec_add,r]
    change _ = (_ + surfaceMergeHZ m *ᵥ dataSum (fs 0)) + (_ + surfaceMergeHZ m *ᵥ dataSum (fs 0))
    abel_nf
    simp [two_smul,F2.vec_add_self]
  | succ i ih =>
    obtain ⟨u,last,prev⟩ := exists_middle hit
    obtain ⟨hy,r⟩ := measured_support _ _ _ _ last
    obtain ⟨hu,old⟩ := ih u prev
    rw [Time.accumulated_succ]
    refine ⟨by rw [hy,hu]; change (x + _) + dataSum _ = x + (dataSum _ + _); abel,?_⟩
    intro v hv
    by_cases eq : v = i.succ
    · subst v
      rw [Time.accumulated_succ,r,hu,mulVec_add,mulVec_add,mulVec_add]
      change _ = _ + (curSum _ + surfaceMergeHZ m *ᵥ dataSum _)
      change surfaceMergeHZ m *ᵥ x
        + surfaceMergeHZ m *ᵥ Time.accumulated (effective fs) i.castSucc +
        curSum (fs i.succ) = _ + (surfaceMergeHZ m *ᵥ dataSum _ + _) + _
      abel_nf
      simp [two_smul,F2.vec_add_self]
    · exact old v (Fin.le_castSucc_iff.mpr (lt_of_le_of_ne hv eq))

private theorem diagonal_at {V : Type} [Fintype V] [DecidableEq V] (d w : V → ℂ) (v : V) :
    (diagonal d *ᵥ w) v = d v * w v := by
  simp [mulVec,dotProduct,diagonal_apply,ite_mul]

private theorem basis_sector (x : DataBits m) (b : F2) {ψ : Early.Word m → ℂ}
    (enc : ψ ∈ (incoming m).codeSpace)
    (live : (attach m *ᵥ (Split.parityProj m b *ᵥ ψ)) x ≠ 0) :
    surfaceMergeHZ m *ᵥ x = Sum.elim (0 : Early.OldWord m) (syndrome x) ∧
      Time.bit (syndrome x) = b := by
  let φ := Split.parityProj m b *ᵥ ψ
  have eh := Split.projected_mem b enc
  have proj : (ideal (syndrome x) *ᵥ φ) x = (attach m *ᵥ φ) x := by
    rw [← Time.reread_attach,← Matrix.mulVec_mulVec,Noise.reread_eq,diagonal_at]
    simp
  have gauge := congrFun (observe_gauge (syndrome x) eh) x
  rw [serial_diag,diagonal_at] at gauge
  constructor
  · by_contra ne
    rw [ite_eq_right ne,zero_mul] at gauge
    exact live (proj ▸ gauge.symm)
  · have nz : φ (x ∘ Sum.inl) ≠ 0 := by
      intro z
      apply live
      change ∑ p, attach m x p * φ p = 0
      simp [attach,ite_mul,z]
    rw [Time.bit,record_parity]
    by_contra ne
    apply nz
    rw [show φ = Pauli.measProj (Pauli.ofZ (mask m)) b *ᵥ ψ by rw [← logical_ZZ],
      zproj,diagonal_at,ite_eq_right ne,zero_mul]

private theorem expected_eq (s : Rows m) (v : DataBits m) :
    Time.expected s v = Sum.elim (0 : Early.OldWord m) s + surfaceMergeHZ m *ᵥ v := by
  funext j
  cases j with
  | inl j =>
    change (Early.checks m).row j ⬝ᵥ (v ∘ Sum.inl) = 0 + Persistent.zMask (.inl j) ⬝ᵥ v
    rw [zero_add,Early.bulk_dot]
  | inr j => rfl

/-- A wrong nonzero branch of the actual split and scan has a compatible
raw tape in the phenomenological problem, with exactly the incoming sector
of the input column. Arbitrary finite simultaneous Pauli faults are allowed. -/
theorem physical_tape (fs : History m T) (o : Time.Tape m T) (h : SplitFaults m)
    (t : Fin m → F2) (b : F2) {ψ : Early.Word m → ℂ} (enc : ψ ∈ (incoming m).codeSpace)
    (hit : protocol fs o h t *ᵥ (Split.parityProj m b *ᵥ ψ) ≠ 0) :
    ∃ s : Rows m, Time.tape (effective fs) s = o ∧ Time.bit s = b := by
  classical
  let φ := Split.parityProj m b *ᵥ ψ
  have nz : through fs o (Fin.last T) *ᵥ (attach m *ᵥ φ) ≠ 0 := by
    intro z
    apply hit
    rw [protocol,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,z,Matrix.mulVec_zero]
  obtain ⟨y,hy⟩ : ∃ y, (through fs o (Fin.last T) *ᵥ (attach m *ᵥ φ)) y ≠ 0 := by
    by_contra! empty
    exact nz (funext empty)
  obtain ⟨x,hx,live⟩ : ∃ x, through fs o (Fin.last T) y x ≠ 0 ∧ (attach m *ᵥ φ) x ≠ 0 := by
    by_contra! none
    apply hy
    apply sum_eq_zero
    intro x _
    by_cases z : through fs o (Fin.last T) y x = 0
    · exact mul_eq_zero_of_left z _
    · exact mul_eq_zero_of_right _ (none x z)
  obtain ⟨old,parity⟩ := basis_sector _ b enc live
  refine ⟨syndrome x,?_,parity⟩
  funext i
  have raw := (before fs o (Fin.last T) x y hx).2 i (Fin.le_last _)
  rw [mulVec_add,old] at raw
  rw [raw,Time.tape,expected_eq]

end LatticeSurgery.Seam.Parallel
