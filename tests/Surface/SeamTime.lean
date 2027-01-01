import FTQCLean.Codes.Quantum.Surface.Seam.TimeTail
open Finset Matrix LatticeSurgery LatticeSurgery.Seam LatticeSurgery.Seam.Noise
open LatticeSurgery.Seam.Time

/- One live bridge X, then one patch X and a flipped final inherited report. -/
private def mixed : History 1 2 :=
  ⟨![0,Pi.single (.inr 0) 1,Pi.single (.inl (Persistent.facing 0)) 1],
    ![0,0,Pi.single (.inl (.inl (0,0))) 1],0⟩

#guard mixed.cost == 3
#guard
  let o := tape mixed 0
  decide (o 0 = 0 ∧ (o 1 ∘ Sum.inr) = ![1,1] ∧ (o 2 ∘ Sum.inr) = ![0,1] ∧
    (o 2 ∘ Sum.inl) = 0)

#guard decide (∀ s : Rows 1, seed mixed (tape mixed s) = s)

/- Both extreme mechanisms at d = R = 2. A complete horizontal string
and a report flip in every slice each match a clean opposite-parity record. -/
private def spacePair : History 1 1 :=
  ⟨![Sum.elim (Sum.elim (surfaceXLog 1) 0) 0,0],0,0⟩
private def timePair : History 1 1 := ⟨0,fun _ => Pi.single (.inr 0) 1,0⟩
#guard decide (spacePair.cost = 2 ∧ tape spacePair 0 = tape (quiet 1 1) ![1,0])
#guard decide (timePair.cost = 2 ∧ tape timePair ![1,0] = tape (quiet 1 1) 0)
#guard [distance 0 4,distance 4 0,distance 3 1,distance 1 3] == [1,1,2,2]

/- A real patch fault at slice 1 and a wrong report at the last slice.
The three-round terminal suffix is stationary on the two patches. -/
private def late : History 4 4 :=
  ⟨Pi.single 1 (Pi.single (.inl (Persistent.facing 2)) 1),
    Pi.single 4 (Pi.single (.inl (Persistent.neighbor 2)) 1),0⟩

private theorem lateStationary : Stationary late 2 := by unfold Stationary; decide

#guard decide (late.cost = 2 ∧ 2 * late.cost < distance 4 4 ∧
  (tape late 0 4) (.inl (Persistent.neighbor 2)) = 0 ∧
  Early.oldWord (patch (lastData late)) (Persistent.neighbor 2) = 1)

example (s : Rows 4) : decode (tape late s) = bit s := decode_tape _ _ (by decide)

example (s : Rows 4) : terminalWord (tape late s) 2 = Early.oldWord (patch (lastData late)) :=
  terminalWord_correct late s 2 lateStationary (by decide)

/- Nonzero opposite logical branches share even a negative bridge word. -/
example : finished timePair (tape (quiet 1 1) 0) ![1] *ᵥ basis 1 1 0 ≠ 0 ∧
    finished (quiet 1 1) (tape (quiet 1 1) 0) ![1] *ᵥ basis 1 0 0 ≠ 0 := by
  constructor
  · rw [basis_support]
    have eq : tape (quiet 1 1) 0 = tape timePair ![1,0] := by decide
    rw [eq,seed_tape]
    decide
  · rw [basis_support,seed_tape]
    decide

/- The well-sampled suffix restores both logical/reference columns despite
its bad terminal inherited report. -/
private noncomputable def joint : Matrix (Early.Word 4) F2 ℂ := fun x j => basis 4 j 0 x
example (s : Rows 4) (t : Fin 4 → F2) :
    repaired late (tape late s) t 2 * joint =
      Split.scalar (s + syndrome (lastData late)) t • (Split.parityProj 4 (bit s) * joint) := by
  have enc (j : F2) : joint.col j ∈ (incoming 4).codeSpace := Persistent.basis_encoded 4 j 0
  rw [repaired_reference joint enc late _ t 2 lateStationary rfl (by decide) (by decide),
    seed_tape,ite_eq_left rfl,decode_tape _ _ (by decide)]


/- A charged terminal X is inside the d=R=3 parity radius. The decoded
label is still zero, while the output has no positive-ZZ component. -/
example (t : Fin 2 → F2) :
    let h := {quiet 2 2 with terminal := Persistent.patchBit (0 : Row 2)}
    let o := tape (quiet 2 2) 0
    decode o = 0 ∧ finished h o t *ᵥ basis 2 0 0 ≠ 0 ∧
      Split.parityProj 2 0 *ᵥ (finished h o t *ᵥ basis 2 0 0) = 0 := by
  obtain ⟨_,_,branches⟩ := final_obstruction (0 : Row 2) 2
  obtain ⟨_,bad,_,orth⟩ := branches t
  exact ⟨by rw [decode_tape _ _ (by decide)]; simp [Time.bit],bad,orth⟩
