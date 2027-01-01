/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.Steane.CNOT.Correction

/-!
# One-fault correctness of the scheduled two-block Steane CNOT rectangle

Both banks execute three EC rounds before and after the parallel data CNOT.
A path is ideal or carries an arbitrary local operator at one charged address.
Each of the four boundary transcripts is fixed independently of its amplitude.
-/

open Matrix Finset Steane713.Ancilla
open Steane713.Syndrome.Layout.ThreeRound (Address Circuit)
open Steane713.Syndrome.HadamardRect (Shift)
open QuantumCircuit (KrausGate)

namespace Steane713.Syndrome.CNOT

/-- Evaluate the two independent scheduled ECs on the slices of an entangled
amplitude array. Each factor is the resident three-round physical branch. -/
theorem Boundary.run_apply (b : Boundary) (c t : Circuit) (d : State) (s : Registers) :
    b.run c t d s =
      c.run b.control.first b.control.middle b.control.last
        (fun x => t.run b.target.first b.target.middle b.target.last
          (fun y => d (pack x y)) (fun i => s (true, i))) (fun i => s (false, i)) := by
  change b.control.branch c (fun x => b.target.branch t _ _) _ = _
  simp only [Layout.ThreeRound.Hadamard.Transcript.branch_apply]

/-- Each block has a separate set of 4,152 scheduled addresses at either boundary.
All fourteen live data wires participate in the intervening seven pair gates. -/
abbrev Site := (Bool × Address) ⊕ Wire ⊕ (Bool × Address)

def Site.Error : Site → Type
  | .inl (_, a) => a.2.2.Error
  | .inr (.inl _) => Matrix Cell Cell ℂ
  | .inr (.inr (_, a)) => a.2.2.Error

theorem location_count : Fintype.card Site = 16615 := by
  simp [Site, Fintype.card_sum, Fintype.card_prod, Layout.ThreeRound.location_count.1]

/-- Both banks run concurrently within each of the two EC boundaries. -/
abbrev Tick := (Layout.ThreeRound.Position × Axis × Fin 23) ⊕
  Unit ⊕ (Layout.ThreeRound.Position × Axis × Fin 23)

theorem tick_count : Fintype.card Tick = 277 := by
  simp [Tick, Fintype.card_sum, Fintype.card_prod,
    show Fintype.card Layout.ThreeRound.Position = 3 by decide,
    show Fintype.card Axis = 2 by decide]

theorem gate_pins : ∀ p : Bool × Wire, ∃! i : Wire, p ∈ ({(false, i), (true, i)} : Finset _) := by
  rintro ⟨b, j⟩
  refine ⟨j, ?_, ?_⟩
  · cases b <;> simp
  · intro i hi
    cases b <;> simpa [eq_comm] using hi

def tagPins (bank : Bool) : Multiset Layout.Pin →+ Multiset (Bool × Layout.Pin) where
  toFun s := s.map fun p => (bank, p)
  map_zero' := rfl
  map_add' _ _ := Multiset.map_add ..

/-- Within either parallel EC boundary, the tagged multiset of actual gates and
waits covers each live pin once, independently of the two resident factory selections. -/
theorem ec_clock_coverage (logs : Bool → Layout.ThreeRound.Position → Layout.Log)
    (k : Layout.ThreeRound.Position) (a : Axis) (n : Fin 23) :
    (∑ site : Bool × Address,
      let i := site.2
      let sel := Layout.ThreeRound.portAt (logs site.1) i.1 i.2.1
      if (i.1, i.2.1, i.2.2.clock sel) = (k, a, n.val)
      then tagPins site.1 (i.2.2.pins sel).val else 0) =
      tagPins true (Layout.live n.val).val + tagPins false (Layout.live n.val).val := by
  have one (bank : Bool) :=
    congrArg (tagPins bank) (Layout.ThreeRound.clock_coverage (logs bank) k a n)
  simp only [map_sum, apply_ite, map_zero] at one
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  exact congrArg₂ (· + ·) (one true) (one false)

inductive Path
  | ideal
  | fault (site : Site) (F : site.Error)

def Path.gate : Path → Gate
  | .fault (.inr (.inl i)) F => .fault i F
  | _ => .ideal

noncomputable def Path.leading : Path → Boundary → EndPair
  | .fault (.inl (t, a)) F, b => b.onSide t (.fault a.1 a.2.1 a.2.2 F)
  | _, b => b.ideal

noncomputable def Path.trailing : Path → Boundary → EndPair
  | .fault (.inr (.inr (t, a))) F, b => b.onSide t (.fault a.1 a.2.1 a.2.2 F)
  | _, b => b.ideal

noncomputable def Path.branch (p : Path) (r s : Boundary) : EndPair :=
  (p.trailing s).comp (p.gate.matrix.mulVecLin.comp (p.leading r))

theorem Path.branch_apply (p : Path) (r s : Boundary) (d : State) :
    p.branch r s d = p.trailing s (p.gate.matrix *ᵥ p.leading r d) := by
  rw [Path.branch, LinearMap.comp_apply, LinearMap.comp_apply, Matrix.mulVecLin_apply]

/-! Equations for the three components of each kind of path, stated separately so that `simp`
does not have to discharge the side conditions of the overlapping-pattern equation lemmas. -/

theorem Path.ideal_leading (r : Boundary) : Path.ideal.leading r = r.ideal := rfl
theorem Path.ideal_trailing (r : Boundary) : Path.ideal.trailing r = r.ideal := rfl
theorem Path.ideal_gate : Path.ideal.gate = .ideal := rfl

theorem Path.inl_leading (t : Bool) (a : Address) (F : Site.Error (.inl (t, a)))
    (r : Boundary) :
    (Path.fault (.inl (t, a)) F).leading r = r.onSide t (.fault a.1 a.2.1 a.2.2 F) := rfl
theorem Path.inl_trailing (t : Bool) (a : Address) (F : Site.Error (.inl (t, a)))
    (r : Boundary) : (Path.fault (.inl (t, a)) F).trailing r = r.ideal := rfl
theorem Path.inl_gate (t : Bool) (a : Address) (F : Site.Error (.inl (t, a))) :
    (Path.fault (.inl (t, a)) F).gate = .ideal := rfl

theorem Path.mid_leading (i : Wire) (F : Site.Error (.inr (.inl i))) (r : Boundary) :
    (Path.fault (.inr (.inl i)) F).leading r = r.ideal := rfl
theorem Path.mid_trailing (i : Wire) (F : Site.Error (.inr (.inl i))) (r : Boundary) :
    (Path.fault (.inr (.inl i)) F).trailing r = r.ideal := rfl
theorem Path.mid_gate (i : Wire) (F : Site.Error (.inr (.inl i))) :
    (Path.fault (.inr (.inl i)) F).gate = .fault i F := rfl

theorem Path.inr_leading (t : Bool) (a : Address) (F : Site.Error (.inr (.inr (t, a))))
    (r : Boundary) : (Path.fault (.inr (.inr (t, a))) F).leading r = r.ideal := rfl
theorem Path.inr_trailing (t : Bool) (a : Address) (F : Site.Error (.inr (.inr (t, a))))
    (r : Boundary) :
    (Path.fault (.inr (.inr (t, a))) F).trailing r = r.onSide t (.fault a.1 a.2.1 a.2.2 F) := rfl
theorem Path.inr_gate (t : Bool) (a : Address) (F : Site.Error (.inr (.inr (t, a)))) :
    (Path.fault (.inr (.inr (t, a))) F).gate = .ideal := rfl

theorem Path.kraus (p : Path) (r s : Boundary) (j : p.gate.circuit.Index) (d : State) :
    p.branch r s d = p.trailing s
      (reindex (p.gate.circuit.kraus KrausGate.ev j) *ᵥ p.leading r d) := by
  rw [p.gate.kraus_eq]
  rfl

/-- A fault in a leading EC can propagate to the other bank. Both ideal trailing
ECs remove it, with a common scalar for the entire two-qubit logical state. -/
theorem leading_scalar (r s : Boundary) (t : Bool) (c : Circuit) :
    ∃ k : ℂ, ∀ d ∈ Encoded, s.ideal (U *ᵥ r.onSide t c d) = k • (U *ᵥ d) := by
  obtain ⟨a, ha⟩ := r.side_expansion t c
  have term (e : Shift) : ∃ k : ℂ, ∀ d ∈ Encoded,
      s.ideal (U *ᵥ sideError t e d) = k • (U *ᵥ d) := by
    obtain ⟨P, Q, hp, hq, he⟩ := propagated_side t e
    obtain ⟨k, hk⟩ := s.correct_product (errorOp P Q) (Pauli.toMatrix P).mulVecLin
      (Pauli.toMatrix Q).mulVecLin (error_product P Q)
      (fun _ _ => act_mem hp _) (fun _ _ => act_mem hq _)
    exact ⟨k, fun d hd => (congrArg s.ideal (he d)).trans (hk _ (logical_encoded hd))⟩
  choose k hk using term
  refine ⟨∑ e, a e * k e, fun d hd => ?_⟩
  rw [ha d hd]
  simp only [mulVec_sum, mulVec_smul, map_sum, map_smul, hk _ _ hd, smul_smul, Finset.sum_smul]

/-- A faulty CNOT can damage one wire on each block simultaneously. Its sixteen
complex matrix entries are contracted by the two ideal trailing branches. -/
theorem coupling_scalar (r s : Boundary) (i : Wire) (F : Matrix Cell Cell ℂ) :
    ∃ k : ℂ, ∀ d ∈ Encoded,
      s.ideal ((Gate.fault i F).matrix *ᵥ r.ideal d) = k • (U *ᵥ d) := by
  obtain ⟨a, ha⟩ := r.clean_scalar
  obtain ⟨k, hk⟩ := s.correct_column i F
  refine ⟨a * k, fun d hd => ?_⟩
  rw [ha d hd, mulVec_smul, map_smul, Gate.fault_apply, hk _ (logical_encoded hd), smul_smul]

/-- A trailing fault leaves an input-independent coherent residual on its own
block. No ideal recovery or measurement is appended. -/
theorem trailing_expansion (r s : Boundary) (t : Bool) (c : Circuit) :
    ∃ a : Shift → ℂ, ∀ d ∈ Encoded, s.onSide t c (U *ᵥ r.ideal d) =
      ∑ e, a e • sideError t e (U *ᵥ d) := by
  obtain ⟨k, hk⟩ := r.clean_scalar
  obtain ⟨a, ha⟩ := s.side_expansion t c
  refine ⟨fun e => k * a e, fun d hd => ?_⟩
  rw [hk d hd, mulVec_smul, map_smul, ha _ (logical_encoded hd), Finset.smul_sum]
  simp only [smul_smul]

/-- On ideal hardware one incoming error per block can be corrected before the
CNOT, even for a coherent span and errors at different wire indices. -/
theorem ideal_corrects (r s : Boundary) {d v : State} (hd : d ∈ Encoded) (hv : v ∈ near d) :
    Path.ideal.branch r s v ∈ ℂ ∙ (U *ᵥ d) := by
  have hr := r.corrects hd hv
  rw [Submodule.mem_span_singleton] at hr
  obtain ⟨a, ha⟩ := hr
  obtain ⟨k, hk⟩ := s.clean_scalar
  refine Submodule.mem_span_singleton.mpr ⟨a * k, ?_⟩
  rw [Path.branch_apply, Path.ideal_leading, Path.ideal_trailing, Path.ideal_gate,
    Gate.matrix_ideal,
    ← ha, mulVec_smul, map_smul, hk _ (logical_encoded hd), smul_smul]

/-- For each entire physical transcript the same residual linear operator works
on every entangled encoded input. It maps every ket into its one-error-per-block
span. Zero-amplitude branches are included. -/
theorem replacement (p : Path) (r s : Boundary) :
    ∃ R : EndPair, (∀ v, R v ∈ near v) ∧
      ∀ d ∈ Encoded, p.branch r s d = R (U *ᵥ d) := by
  have scalar (f : Path) (h : ∃ k : ℂ, ∀ d ∈ Encoded, f.branch r s d = k • (U *ᵥ d)) :
      ∃ R : EndPair, (∀ v, R v ∈ near v) ∧ ∀ d ∈ Encoded, f.branch r s d = R (U *ᵥ d) := by
    obtain ⟨k, hk⟩ := h
    exact ⟨k • LinearMap.id, fun v => (near v).smul_mem _ (self_near v), hk⟩
  cases p with
  | ideal =>
    apply scalar
    have h := leading_scalar r s false .ideal
    simp only [Boundary.onSide, Bool.false_eq_true, ite_false] at h
    simpa only [Path.branch_apply, Path.ideal_leading, Path.ideal_trailing, Path.ideal_gate,
      Gate.matrix_ideal] using h
  | fault l F =>
    rcases l with ⟨t, a⟩ | i | ⟨t, a⟩
    · apply scalar
      simpa only [Path.branch_apply, Path.inl_leading, Path.inl_trailing, Path.inl_gate,
        Gate.matrix_ideal] using leading_scalar r s t (.fault a.1 a.2.1 a.2.2 F)
    · apply scalar
      simpa only [Path.branch_apply, Path.mid_leading, Path.mid_trailing, Path.mid_gate]
        using coupling_scalar r s i F
    · obtain ⟨c, hc⟩ := trailing_expansion r s t (.fault a.1 a.2.1 a.2.2 F)
      refine ⟨∑ e, c e • sideError t e, ?_, ?_⟩
      · intro v
        simp only [LinearMap.sum_apply, LinearMap.smul_apply]
        exact (near v).sum_mem fun e _ => (near v).smul_mem _ (side_near _ _ _)
      · intro d hd
        simpa only [Path.branch_apply, Path.inr_leading, Path.inr_trailing, Path.inr_gate,
          Gate.matrix_ideal, LinearMap.sum_apply, LinearMap.smul_apply] using hc d hd

end Steane713.Syndrome.CNOT
