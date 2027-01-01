/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.Toric.PauliDecoding

/-!
# Toric star checks with repeated noisy measurements

Start with a known zero syndrome. In each of `T` rounds, new Z errors accumulate
on the data before the star checks are measured, and a readout flip toggles one
reported star. A final perfect measurement follows immediately, with no intervening
data fault. Thus there are `T + 2` records (including the reference) and
`T + 1` layers of detector vertices. Each readout flip is a temporal edge with
both endpoints present, including a flip in the last noisy round.
-/

namespace Toric.Spacetime

variable {L T : ℕ}

/-- The error locations of the spacetime lattice: a data error on an edge or a readout flip at a
site in one noisy round. -/
abbrev Location (L T : ℕ) := (Fin T × Edge L) ⊕ (Fin T × Site L)

/-- The rates of the phenomenological model: `p` for every data edge and `q` for every syndrome
bit. -/
abbrev phenomRate {L T : ℕ} (p q : ℝ) : Location L T → ℝ := Sum.elim (fun _ => p) fun _ => q

/-- Spatial edges are new data errors, and temporal edges are flipped readout bits. -/
structure History (L T : ℕ) where
  data : Fin T → Edge L → F2
  readout : Fin T → Site L → F2

/-- Parity sum of data edges over time, in the physical HGP qubit coordinates. -/
def project (f : History L T) : Edge L → F2 := ∑ t, f.data t

/-- Actual accumulated data at a record index, holding the data fixed for the closing readout. -/
def accumulated (f : History L T) : Fin (T + 2) → Edge L → F2 :=
  Fin.partialSum (Fin.snoc f.data 0)

/-- The raw star record, with the readout error padded by zero at both ends. -/
def record (f : History L T) (t : Fin (T + 2)) : Site L → F2 :=
  boundary (accumulated f t) + Fin.cons (α := fun _ => Site L → F2) 0 (Fin.snoc f.readout 0) t

/-- The raw record uses the actual Pauli commutation bits for the stars. -/
theorem record_eq_star_syndrome (hL : 2 ≤ L) (f : History L T) (t : Fin (T + 2)) (v : Site L) :
    record f t v = Pauli.syndrome (checks hL) (Pauli.ofZ (accumulated f t)) (.inl v) +
      Fin.cons (α := fun _ => Site L → F2) 0 (Fin.snoc f.readout 0) t v := by
  rw [syndrome_checks]
  rfl

@[simp] theorem record_initial (f : History L T) : record f 0 = 0 := by
  simp [record, accumulated]

@[simp] theorem record_final (f : History L T) :
    record f (Fin.last (T + 1)) = boundary (project f) := by
  simp only [record, Fin.cons_snoc_eq_snoc_cons, Fin.snoc_last, add_zero]
  congr 1
  unfold accumulated Fin.partialSum
  rw [List.take_of_length_le (by simp), Fin.sum_ofFn, Fin.sum_univ_castSucc]
  simp [project]

/-- Spatial endpoints plus outgoing and incoming temporal edges, at each detector vertex. -/
def chainBoundary (f : History L T) (t : Fin (T + 1)) : Site L → F2 :=
  boundary (Fin.snoc (α := fun _ => Edge L → F2) f.data 0 t) +
    Fin.snoc (α := fun _ => Site L → F2) f.readout 0 t +
    Fin.cons (α := fun _ => Site L → F2) 0 f.readout t

/-- Geometric incidence agrees with the parity difference of successive physical readouts. -/
theorem record_diff (f : History L T) (t : Fin (T + 1)) :
    record f t.succ + record f t.castSucc = chainBoundary f t := by
  simp only [record, accumulated, Fin.partialSum_succ, map_add, Fin.cons_succ,
    Fin.cons_snoc_eq_snoc_cons, Fin.snoc_castSucc, chainBoundary]
  rw [show ∀ a b c d : Site L → F2, a + b + c + (a + d) = b + c + d by
    intro a b c d
    calc
      _ = (a + a) + (b + c + d) := by abel
      _ = _ := by rw [F2.vec_add_self, zero_add]]

/-- Summing the incidence layers cancels every temporal edge twice and leaves the
ordinary toric boundary of the accumulated data. -/
theorem sum_chainBoundary (f : History L T) : ∑ t, chainBoundary f t = boundary (project f) := by
  simp only [chainBoundary, Finset.sum_add_distrib, ← map_sum, project]
  rw [Fin.sum_univ_castSucc (fun t => Fin.snoc (α := fun _ => Edge L → F2) f.data 0 t),
    Fin.sum_univ_castSucc (fun t => Fin.snoc (α := fun _ => Site L → F2) f.readout 0 t),
    Fin.sum_univ_succ (fun t => Fin.cons (α := fun _ => Site L → F2) 0 f.readout t)]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.cons_zero, Fin.cons_succ, add_zero, zero_add]
  rw [add_assoc, F2.vec_add_self, add_zero]

/-- A closed spacetime residual projects to a product of spatial plaquettes exactly
when its two spatial winding parities vanish. -/
theorem closed_bounds_iff (hL : 2 ≤ L) (cut : Site L) {f : History L T}
    (hf : chainBoundary f = 0) :
    (∃ a, faceBoundary a = project f) ↔ winding cut (project f) = 0 := by
  apply bounds_iff_winding_eq_zero hL cut
  rw [← sum_chainBoundary, hf]
  simp

/-- Recover all raw records from consecutive differences and the known initial record. -/
theorem integrate_detectors (f : History L T) : Fin.partialSum (chainBoundary f) = record f := by
  funext k
  induction k using Fin.inductionOn with
  | zero => simp
  | succ t ih =>
    rw [Fin.partialSum_succ, ih, ← record_diff]
    calc
      _ = record f t.succ + (record f t.castSucc + record f t.castSucc) := by abel
      _ = _ := by rw [F2.vec_add_self, add_zero]

/-- Once a data history is specified, its predicted physical star bits and the
integrated record uniquely determine the required readout flips in all noisy rounds. -/
def inferReadout (x : Fin T → Edge L → F2) (d : Fin (T + 1) → Site L → F2)
    (t : Fin T) : Site L → F2 :=
  Fin.partialSum d t.castSucc.succ + boundary (accumulated ⟨x, 0⟩ t.castSucc.succ)

/-- For a specified data history a detector record is attainable precisely when its
time sum agrees with the clean final star syndrome. The inferred flips give a witness. -/
theorem boundary_inferReadout_iff (x : Fin T → Edge L → F2) (d : Fin (T + 1) → Site L → F2) :
    chainBoundary ⟨x, inferReadout x d⟩ = d ↔ ∑ t, d t = boundary (∑ t, x t) := by
  let f : History L T := ⟨x, inferReadout x d⟩
  constructor
  · intro hd
    calc
      _ = ∑ t, chainBoundary f t := congrArg (fun z => ∑ t, z t) hd.symm
      _ = _ := sum_chainBoundary f
  · intro h
    have hr : record f = Fin.partialSum d := by
      funext k
      cases k using Fin.cases with
      | zero => simp
      | succ k =>
        cases k using Fin.lastCases with
        | last =>
          change record f (Fin.last (T + 1)) = _
          rw [record_final]
          unfold Fin.partialSum
          rw [List.take_of_length_le (by simp), Fin.sum_ofFn, h]
          rfl
        | cast t =>
          simp only [record, Fin.cons_succ, Fin.snoc_castSucc]
          change boundary (accumulated f _) + (Fin.partialSum d _ + boundary (accumulated f _)) = _
          rw [add_left_comm, F2.vec_add_self, add_zero]
    funext t
    change chainBoundary f t = _
    rw [← record_diff, hr, Fin.partialSum_succ, add_comm (Fin.partialSum d _), add_assoc,
      F2.vec_add_self, add_zero]

private theorem same_projected_boundary {f c : History L T}
    (h : chainBoundary f = chainBoundary c) :
    boundary (project f) = boundary (project c) := by rw [← sum_chainBoundary, h, sum_chainBoundary]

/-- Among corrections with the observed detector record, success up to a physical
Z stabilizer is equivalent to matching the two projected windings. -/
theorem recovery_iff (hL : 2 ≤ L) (cut : Site L) {f c : History L T}
    (h : chainBoundary f = chainBoundary c) :
    project f + project c ∈ (toricCode L hL).C_Z ↔
      winding cut (project f) = winding cut (project c) := by
  rw [correction_iff hL cut, and_iff_right (same_projected_boundary h)]

/-- Homogeneous integer costs per spatial data fault and per readout flip. -/
def cost (spatial temporal : ℕ) (f : History L T) : ℕ :=
  spatial * (∑ t, hammingNorm (f.data t)) + temporal * (∑ t, hammingNorm (f.readout t))

theorem weight_project_le (f : History L T) :
    hammingNorm (project f) ≤ ∑ t, hammingNorm (f.data t) := by
  suffices h : ∀ s : Finset (Fin T),
      hammingNorm (∑ t ∈ s, f.data t) ≤ ∑ t ∈ s, hammingNorm (f.data t)
    from h _
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert t s ht ih =>
    rw [Finset.sum_insert ht, Finset.sum_insert ht]
    exact (hammingNorm_add_le _ _).trans (Nat.add_le_add_left ih _)

/-- A nontrivial projected logical requires at least `L` spatial edges between the
fault and correction histories. Temporal edges may have a different cost. -/
theorem recovers_of_cost_sum_lt (hL : 2 ≤ L) {f c : History L T} {spatial temporal : ℕ}
    (hs : chainBoundary f = chainBoundary c)
    (hw : cost spatial temporal f + cost spatial temporal c < spatial * L) :
    project f + project c ∈ (toricCode L hL).C_Z := by
  have hb := same_projected_boundary hs
  have hd : (toricCode L hL).ZDistGE L := CSSCode.le_zDistance_iff.mp (by rw [zDistance_toricCode])
  apply hd
  · apply (mem_dual_xStabilizers_iff hL _).2
    rw [map_add, hb, F2.vec_add_self]
  · have bound (g : History L T) : spatial * hammingNorm (project g) ≤ cost spatial temporal g :=
      (Nat.mul_le_mul_left _ (weight_project_le g)).trans (Nat.le_add_right _ _)
    have hlt : spatial * (hammingNorm (project f) + hammingNorm (project c)) < spatial * L := by
      rw [Nat.mul_add]
      exact lt_of_le_of_lt (Nat.add_le_add (bound f) (bound c)) hw
    exact lt_of_le_of_lt (hammingNorm_add_le _ _) (Nat.lt_of_mul_lt_mul_left hlt)

end Toric.Spacetime
