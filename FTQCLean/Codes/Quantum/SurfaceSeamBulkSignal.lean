/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.SurfaceSeamBulkInstrument
import FTQCLean.Codes.Quantum.SurfaceSeamPersistent

/-!
# Distinguishing the facing-data fault with an inherited merged Z check

The additional readout is performed on the enlarged patch after the
initial merge or any number of ideal seam rereads, before splitting.
The old Z row adjacent to the facing data qubit exists for m > 0.
-/

open Finset Matrix
open LatticeSurgery.Seam.Noise

namespace LatticeSurgery.Seam.Persistent

variable {m : ℕ}

def incident (r : Row m) : OldZ m → F2
  | .inl (j,c) => if j=r ∧ c.val+1=m then 1 else 0
  | .inr _ => 0

theorem old_incidence (r : Row m) (j : OldZ m) :
    (surfaceMergeHZ m).row (.inl j) ⬝ᵥ dataBit r = incident r j := by
  rw [dataBit_single,dotProduct_single,mul_one]
  rcases j with ⟨i,c⟩|⟨i,c⟩
  · simp only [row_apply,surfaceMergeHZ,Matrix.of_apply,facing,hgpHZ_apply_inl,incident,
      openRepCheck,Fin.val_last]
    split_ifs <;> simp_all
    omega
  · rfl

abbrev zMask (j : SurfaceMergeZCheck m) := (surfaceMergeHZ m).row j

/-- An old check next to the faulty boundary qubit for every nonempty
patch interval. Both open ends are included. -/
def neighbor (r : Row (m + 1)) : OldZ (m + 1) := .inl (r,Fin.last m)

@[simp] theorem incident_neighbor (r : Row (m + 1)) : incident r (neighbor r) = 1 := by
  simp [incident,neighbor]

private theorem read_eigen {Q : Type} [Fintype Q] [DecidableEq Q] (u : Q → F2)
    (e b : F2) (ψ : (Q → F2) → ℂ)
    (fixed : Pauli.toMatrix (Pauli.ofZ u) *ᵥ ψ = (-1 : ℂ) ^ e.val • ψ) :
    Bulk.read u b *ᵥ ψ = if b=e then ψ else 0 := by
  rw [Bulk.read_eq,Pauli.measProj,Matrix.smul_mulVec,Matrix.add_mulVec,Matrix.one_mulVec]
  rcases F2.eq_zero_or_eq_one b with rfl|rfl <;> rcases F2.eq_zero_or_eq_one e with rfl|rfl <;>
    simp only [Pauli.signed_zero,Pauli.signed_one,Pauli.toMatrix_neg,Matrix.neg_mulVec,fixed,
      ZMod.val_zero,show (1 : F2).val = 1 from rfl,pow_zero,pow_one,one_smul,neg_one_smul,
      neg_neg,add_neg_cancel,smul_zero,ite_true,show (1 : F2) ≠ 0 by decide,
      show (0 : F2) ≠ 1 by decide,ite_false]
  all_goals funext x; simp [mul_add]; ring

theorem clean_read (s : Rows m) (j : SurfaceMergeZCheck m) (b : F2)
    {ψ : (Patches m → F2) → ℂ} (enc : ψ ∈ (incoming m).codeSpace) :
    Bulk.read (zMask j) b *ᵥ (ideal s *ᵥ ψ) =
      if b = j.elim (fun _ => 0) s then ideal s *ᵥ ψ else 0 := by
  apply read_eigen
  simpa only [ideal_record] using merged_Z ((recordEquiv m).symm s) enc j

/-- The full merged Z-sector readout. The old row signs contain the
incidence of the data fault. The seam row signs still equal the reports. -/
theorem faulty_read (r : Row m) (s : Rows m) (T : ℕ) (j : SurfaceMergeZCheck m) (b : F2)
    {ψ : (Patches m → F2) → ℂ} (enc : ψ ∈ (incoming m).codeSpace) :
    let φ := beforeSplit r (T := T) (fun _ => s) *ᵥ ψ
    Bulk.read (zMask j) b *ᵥ φ = if b = j.elim (incident r) s then φ else 0 := by
  dsimp only
  rw [before_constant,first_output,← Matrix.mulVec_mulVec,Bulk.read_eq,Matrix.mulVec_mulVec,
    projector_shift,← Matrix.mulVec_mulVec,← Bulk.read_eq,clean_read _ _ _ enc]
  cases j with
  | inl j =>
    change shift _ *ᵥ (if b + zMask (.inl j) ⬝ᵥ dataBit r = 0 then _ else _) = _
    rw [old_incidence]
    by_cases h : b = incident r j
    · simp [h,F2.add_self]
    · have ne : b + incident r j ≠ 0 := fun eq => h (CharTwo.add_eq_zero.mp eq)
      simp [h,ne]
  | inr j =>
    have bit := congrFun (syndrome_bit r) j
    change zMask (.inr j) ⬝ᵥ dataBit r = rowBit r j at bit
    change shift _ *ᵥ (if b + zMask (.inr j) ⬝ᵥ dataBit r = (s+rowBit r) j then _ else _) = _
    simp only [bit,Pi.add_apply,add_left_inj,Sum.elim_inr]
    by_cases h : b = s j <;> simp [h,Matrix.mulVec_mulVec]

/-- Read any ordered list of merged Z generators, resetting the target
between distinct checks. This defines the matrix at a specified word. -/
noncomputable def scan (js : List (SurfaceMergeZCheck m)) (word : SurfaceMergeZCheck m → F2) :=
  (js.map (fun j => Bulk.read (zMask j) (word j))).reverse.prod

theorem scan_eigen (js : List (SurfaceMergeZCheck m))
    (expected observed : SurfaceMergeZCheck m → F2)
    (φ : DataBits m → ℂ)
    (h : ∀ j b, Bulk.read (zMask j) b *ᵥ φ = if b = expected j then φ else 0) :
    scan js observed *ᵥ φ = if ∀ j ∈ js, observed j=expected j then φ else 0 := by
  classical
  induction js with
  | nil => simp [scan]
  | cons j js ih =>
    have eq : scan (j::js) observed = scan js observed * Bulk.read (zMask j) (observed j) := by
      simp [scan]
    rw [eq,← Matrix.mulVec_mulVec,h]
    by_cases same : observed j = expected j <;> simp [same,ih]

/-- On faulty encoded data, actually scanning all merged Z checks returns
this unique word and preserves the unnormalized surviving branch. -/
theorem full_Z_scan (r : Row m) (s : Rows m) (T : ℕ) (word : SurfaceMergeZCheck m → F2)
    {ψ : (Patches m → F2) → ℂ} (enc : ψ ∈ (incoming m).codeSpace) :
    let φ := beforeSplit r (T := T) (fun _ => s) *ᵥ ψ
    scan univ.toList word *ᵥ φ = if word = Sum.elim (incident r) s then φ else 0 := by
  dsimp only
  rw [scan_eigen _ (Sum.elim (incident r) s) _ _ (fun j b => faulty_read r s T j b enc)]
  simp [funext_iff]

/-- Each physical row circuit needs at most four serial two-site gates.
The bound concerns one row, not the depth of a parallel full-code schedule. -/
theorem controls_le_four (j : SurfaceMergeZCheck m) : (Bulk.supportOrder (zMask j)).length ≤ 4 := by
  have filt : univ.filter (fun q => zMask j q = 1) = univ.filter (fun q => zMask j q ≠ 0) := by
    ext q
    simp only [mem_filter,mem_univ,true_and]
    rcases F2.eq_zero_or_eq_one (zMask j q) with h|h <;> rw [h] <;> decide
  simpa only [Bulk.supportOrder,length_toList,filt,hammingNorm] using
    (show hammingNorm (zMask j) ≤ 4 from surfaceMerge_rowWeightLe_Z m j)

/-- The adjacent inherited row is the unique old Z bit that flips.
All other inherited row outcomes can be left unread for this comparison. -/
theorem unique_old_signal (r : Row (m + 1)) (j : OldZ (m + 1)) :
    incident r j = 1 ↔ j = neighbor r := by
  rcases j with ⟨i,c⟩|⟨i,c⟩
  · simp [incident,neighbor,Fin.ext_iff]
  · simp [incident,neighbor]

/-- At any constant odd seam record and bridge word, both compared branches
are nonzero. Before the bridge read, the same physical row returns opposite
bits with certainty and leaves the corresponding merged states unchanged. -/
theorem neighbor_distinguishes (r : Row (m + 1)) (s : Rows (m + 1)) (odd : ∑ j, s j = 1)
    (t : Fin (m + 1) → F2) (T : ℕ) :
    let j : SurfaceMergeZCheck (m + 1) := .inl (neighbor r)
    let bad := beforeSplit r (T := T) (fun _ => s) *ᵥ basis (m + 1) 0 0
    let good := ideal s *ᵥ basis (m + 1) 1 0
    history r (T := T) (fun _ => s) t *ᵥ basis (m + 1) 0 0 ≠ 0 ∧
    repeated 0 (T := T) (fun _ => s) t *ᵥ basis (m + 1) 1 0 ≠ 0 ∧
    ∀ i : (Bulk.instrument (zMask j)).Index,
      let K := ((Bulk.instrument (zMask j)).kraus QuantumCircuit.KrausGate.ev i).submatrix
        Bulk.label Bulk.label
      K *ᵥ bad = (if Bulk.outcome i = 1 then bad else 0) ∧
      K *ᵥ good = (if Bulk.outcome i = 0 then good else 0) := by
  dsimp only
  obtain ⟨bad,good⟩ := shared_record r s odd t T
  refine ⟨bad,good,fun i => ?_⟩
  rw [Bulk.instrument_branch]
  let b := Bulk.outcome i
  constructor
  · simpa only [Sum.elim_inl,incident_neighbor] using
      faulty_read r s T (.inl (neighbor r)) b (basis_encoded _ 0 0)
  · exact clean_read s (.inl (neighbor r)) b (basis_encoded _ 1 0)

/-- Decoder for the restricted promise of a clean round or one initial
facing X, followed by ideal operations. The input bits are the measured
seam word and the independently measured inherited Z word. -/
def incomingParity (s : Rows m) (old : OldZ m → F2) : F2 :=
  (∑ j, s j) + if ∃ j, old j = 1 then 1 else 0

/-- The same classical rule works for both experiments without knowing
the faulty row. The nonzero-branch hypotheses exclude impossible records. -/
theorem recover_under_promise (r : Row (m + 1)) (s : Rows (m + 1)) (t : Fin (m + 1) → F2)
    (T : ℕ) (a b : F2) :
    (repeated 0 (T := T) (fun _ => s) t *ᵥ basis _ a b ≠ 0 → incomingParity s 0 = a+b) ∧
    (history r (T := T) (fun _ => s) t *ᵥ basis _ a b ≠ 0 →
      incomingParity s (incident r) = a+b) := by
  constructor
  · intro nz
    have parity : a+b = ∑ j, s j := by
      by_contra h
      rw [constant_ideal,Matrix.smul_mulVec] at nz
      simp [Split.parityProj,basis,zzMerge_action_on_basis,h] at nz
    simp [incomingParity,parity]
  · intro nz
    have parity : a+b = (∑ j, s j)+1 := by
      by_contra h
      rw [history_eq,constant_ideal,Matrix.smul_mul,parity_shift,Matrix.smul_mulVec,
        ← Matrix.mulVec_mulVec] at nz
      simp [Split.parityProj,basis,zzMerge_action_on_basis,h] at nz
    have hit : ∃ j, incident r j = 1 := ⟨neighbor r,incident_neighbor r⟩
    rw [incomingParity,ite_eq_left hit,parity]

end LatticeSurgery.Seam.Persistent
