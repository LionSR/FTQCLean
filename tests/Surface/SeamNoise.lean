import FTQCLean.Codes.Quantum.Surface.Seam.ReadNoise
open Finset Matrix LatticeSurgery LatticeSurgery.Seam LatticeSurgery.Seam.Noise

/- A bridge X from |+⟩ preparation has both endpoints in the target frame.
The same X after its upper CNOT has only the subsequent endpoint. -/
#guard
  let X : Pauli Unit := Pauli.ofX 1
  let p : Fault 2 := .prepareBridge 1 X
  let q : Fault 2 := .gate (.inr (.inr (.inl 1))) (Pauli.ofX (Pi.single true 1))
  decide ((collect [p]).flip = ![0,1,1] ∧ (collect [q]).flip = ![0,0,1] ∧
    (collect [p]).outputPauli.x = Pi.single (.inr 1) 1)

private def both : Pauli Bool := ⟨1,1,2⟩

/- Both outputs carry Y. The earlier left control is also faulty, while
the target Z reaches only the still-incident controls. Check both open
ends and the middle row, where the number of bridge contacts differs. -/
#guard decide (∀ r : Row 2,
  let f : Fault 2 := .gate (.inl r) both
  let z : DataBits 2 := fun q => match q with
    | .inl (.inl (.inl (i,c))) => if i=r ∧ c=2 then 1 else 0
    | .inl (.inr (.inl (i,c))) => if i=r ∧ c=0 then 1 else 0
    | .inr j => if j.castSucc=r ∨ j.succ=r then 1 else 0
    | _ => 0
  (collect [f]).outputPauli.z = z ∧ (collect [f]).flip = Pi.single r 1 ∧
    (collect [f]).outputPauli.x = Pi.single (Seam.control (.inl r)) 1)

/- A final read-stage data idle can change the patch and still leave all
seam reports unchanged. An added report flip affects only that register. -/
#guard
  let q : Data 1 := Seam.control (.inl 0)
  let h := collect [Fault.waitRead q (Pauli.ofX 1),.report 1]
  decide (h.flip = ![0,1] ∧ h.outputPauli.x = Pi.single q 1)

/- Alternate faulty rounds across rows. No round has a wholly clean word. -/
#guard
  let e : Fin 3 → Rows 2 := ![![1,0,0],![0,1,0],![0,0,1]]
  decide (∀ s : Rows 2, vote (reports e s) = s)

#guard
  let e : Fin 3 → Rows 1 := ![![1,0],![1,0],![0,0]]
  vote (reports e ![0,1]) = ![1,1]

/- A terminal ancilla X precedes an actual Z read while a classical report
flip follows it. Both give the same displaced bra for a pure X. -/
example (m : ℕ) (e s : Rows m) :
    readK s * Pauli.toMatrix (Pauli.ofX (Sum.elim e (0 : DataBits m))) = readK (s+e) := by
  have zeroParts : Sum.elim (0 : Rows m) (0 : DataBits m) = 0 := by funext w; cases w <;> rfl
  simpa [GenPauli.ofX,F2.sign,zeroParts] using terminal_target_pauli (Pauli.ofX e) s

example (m : ℕ) : WrongReport m 1 ∧ ¬ WrongReport m 0 := by
  refine ⟨(raw_measurement_distance m).1,fun h => ?_⟩
  have := (raw_measurement_distance m).2 h
  omega

/- Changing a noiseless reread after projection is an impossible branch,
including at the degenerate seam of two bare patch qubits. -/
example (t : Fin 0 → F2) :
    repeated (m := 0) (T := 1) 0 ![![0],![1]] t = 0 := by
  rw [repeated_eq,ite_eq_right]
  decide

/- Y immediately before the final target read and a subsequent report
flip cancel in the observed bit, but retain a nontrivial amplitude. -/
example :
    let f : ReadFault 0 := ⟨⟨![1],![1],1⟩,![1]⟩
    f.bra 0 = Complex.I • readK 0 := by
  dsimp only
  rw [ReadFault.bra_eq]
  have cancel : (⟨⟨![1],![1],1⟩,![1]⟩ : ReadFault 0).flip = 0 := by decide
  simp [ReadFault.amplitude,cancel,F2.sign,show (1 : ZMod 4).val = 1 from rfl]

/- The two-outcome split channel with a spectator qubit is unchanged by
the rowwise majority decoder under the stated deterministic fault budget. -/
open scoped Kronecker in
example (f : Fin 3 → ReadFault 1) (h : GoodReads (fun i => (f i).flip)) (b : F2)
    (ρ : Matrix ((Patches 1 → F2) × F2) ((Patches 1 → F2) × F2) ℂ) :
    let M := fun (A : Matrix (Patches 1 → F2) (Patches 1 → F2) ℂ) =>
      (A ⊗ₖ (1 : Matrix F2 F2 ℂ)) * ρ * (A ⊗ₖ (1 : Matrix F2 F2 ℂ))ᴴ
    (∑ v : Transcript 1 2 with ∑ r, vote v.1 r = b, M (measured f v.1 v.2)) =
      M (Split.parityProj 1 b) := measured_channel f h b ρ
