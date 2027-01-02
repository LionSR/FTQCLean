import FTQCLean.FT.Counting.ToricCircuit.ReadoutMatching
import FTQCLean.FT.Counting.ToricCircuit.ReadoutThreshold
/-! # Destructive-readout detector, boundary, and Born regressions -/

open Toric Toric.Extraction DetectorCover DetectorGraph Destructive

private def reads {L T} (S : Finset (Edge L)) : History L T
  | .inl _ => none
  | .inr e => if e ∈ S then some () else none

/- No extraction ancilla or final idle exists at zero rounds. Every individual
read bit still contributes its own pair of terminal detectors. -/
#guard
  let hL : 2 ≤ 2 := by decide
  [.x,.z].all fun s => decide (∀ e : Edge 2,
    let A : History 2 0 := reads {e}
    (support A).card = 1 ∧ record s hL A = observed s 0 [] (Pi.single e 1) ∧
      record s hL A ≠ 0)

#guard
  let hL : 2 ≤ 2 := by decide
  decide (Fintype.card (Location 2 0) = 8 ∧
    record .x hL (reads (T := 0) ∅) = 0 ∧ record .z hL (reads (T := 0) ∅) = 0)

/- A length-two logical loop has exactly zero detectors. The parallel labels
are nevertheless distinct physical faults with nonzero logical shift. -/
#guard
  let x : Finset (Edge 2) := {.inl (0,0),.inl (0,1)}
  let z : Finset (Edge 2) := {.inl (0,0),.inl (1,0)}
  [(.x,x),(.z,z)].all fun (s,F) => decide (
    (support (reads (T := 0) F)).card = 2 ∧ record s (by decide) (reads (T := 0) F) = 0 ∧
    s.logicalLabel (0,0) (flipMask F) ≠ 0)

private def idle (e : Edge 2) (Q : Pauli Unit) : FaultAssignment 2 1 :=
  let i : ChargedLocation 2 1 := ⟨(0,.finalIdle e),rfl⟩
  Function.update (emptyAssignment 2 1) i (some ⟨.finalIdle e Q,rfl⟩)

private def withReads (F : FaultAssignment 2 1) (S : Finset (Edge 2)) : History 2 1
  | .inl i => F i
  | .inr e => if e ∈ S then some () else none

/- Coincident final-idle and read pulses cancel at the inferred check row.
They are charged separately under the local-stochastic input law. -/
#guard
  let e : Edge 2 := .inl (0,0)
  [(Sector.x,Pauli.X ()),(.z,Pauli.Z ())].all fun (s,Q) =>
    let A := withReads (idle e Q) {e}
    decide ((support A).card = 2 ∧ record s (by decide) A = 0 ∧
      record s (by decide) (embed (idle e Q)) = record s (by decide) (reads (T := 1) {e}))

/- A noisy ancilla read contributes at two consecutive times. The last
data read contributes at the second time only. The opposite family’s raw
readout is available to the apparatus but has no effect on this decoder. -/
#guard
  let u : Site 2 := (0,0)
  let e : Edge 2 := .inl (1,0)
  [.x,.z].all fun s =>
    let a := s.measuredCheck u
    let i : ChargedLocation 2 1 := ⟨(0,.read a),trivial⟩
    let F : FaultAssignment 2 1 := Function.update (emptyAssignment 2 1) i (some ⟨.read a 1,rfl⟩)
    let A := withReads F {e}
    let w : Edge 2 → F2 := Pi.single e 1
    decide (record s (by decide) A = observed s 1 [Pi.single a 1] w ∧
      record s (by decide) A (0,u) = 1 ∧
      record s (by decide) A (1,u) = 1 + s.checkBoundary w u)

/- Mixed two-output CNOT labels survive projection as one occupied slot. -/
#guard
  let a : Anc 2 := .inr (0,1)
  let i : ChargedLocation 2 1 := ⟨(0,.cnot .north a),trivial⟩
  let P : Pauli Bool := Pauli.X false * Pauli.Z true
  let F : FaultAssignment 2 1 := Function.update (emptyAssignment 2 1) i
    (some ⟨.cnot .north a P,rfl⟩)
  let A := withReads F {.inr (1,1)}
  [Sector.x,.z].all fun s => decide ((support (project s A)).card = 2 ∧
    record s (by decide) (project s A) = record s (by decide) A)

/- Use the full Born law with a nontrivial reference and no extraction rounds. -/
example (s : Sector) (Ψ : Matrix (Edge 2 → F2) (Fin 2) ℂ)
    (enc : ∀ j, Ψ.col j ∈ (toricCode 2 (by decide)).toStabCode.codeSpace)
    (normed : inputMass Ψ = 1) (F : Finset (Edge 2)) :
    (∑ rs : Raw 2 0, ∑ v, mass (reportedBra s ⟨[],F⟩ (List.ofFn rs) v) Ψ) = 1 :=
  (reported_total s (by decide) ⟨[],F⟩ rfl Ψ enc).trans normed

/- With no reads flipped, the sole zero-round, zero-cost fit has zero
failure mass for every encoded superposition and either logical basis. -/
example (s : Sector) (Ψ : Matrix (Edge 2 → F2) Unit ℂ)
    (enc : ∀ j, Ψ.col j ∈ (toricCode 2 (by decide)).toStabCode.codeSpace) :
    mismatch s (by decide) (0,0) (reads (T := 0) ∅) Ψ = 0 := by
  let A : History 2 0 := reads ∅
  let B := estimate s (by decide) (record s (by decide) A)
  obtain ⟨fit,least⟩ := estimate_spec s (by decide) A
  have zero : (support A).card = 0 := by decide
  have same : B = A := by
    have le : (support B).card ≤ (support A).card := least A rfl
    rw [zero] at le
    have hb : support B = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero le)
    funext i
    cases i with
    | inl i => exact Fin.elim0 i.val.1
    | inr e =>
      have no : Sum.inr e ∉ support B := by rw [hb]; simp
      cases eq : B (.inr e) <;> simp_all [support,A,reads]
  rw [mismatch_eq s _ _ _ _ enc]
  change (if _ = s.logicalLabel _ ((physical B).effective s) then _ else _) = _
  rw [same,ite_eq_left rfl]
