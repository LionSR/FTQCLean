import FTQCLean.Codes.Quantum.Surface.Seam.SplitChannel
open Finset Matrix LatticeSurgery LatticeSurgery.Seam LatticeSurgery.Seam.Split

/- With no bridges the two single-qubit patches need no frame. The far
end of a nonempty open seam is free to take the total read parity. -/
#guard decide (∀ t : Fin 0 → F2, frameMask t = 0)
#guard decide (prefixParity (![1,0,1] : Fin 3 → F2) = ![0,1,1,0] ∧
  prefixParity (![0,0,1] : Fin 3 → F2) = ![0,0,0,1])

/- Check both facing columns, including their endpoints, against an
independent integer prefix count, and check every dual qubit. -/
#guard [0,1,2,3].all fun m => decide (∀ t : Fin m → F2,
  let before (r : Row m) : F2 := ↑((univ.filter (fun i : Fin m => i.val < r.val ∧ t i = 1)).card)
  ∀ q : Patches m, frameMask t q = match q with
    | .inl (.inl (r,c)) => if c.val = m then before r else 0
    | .inr (.inl (r,c)) => if c.val = 0 then before r else 0
    | _ => 0)

/- A middle bridge flips the two incident old boundary X generators,
including at the upper end if it is the last bridge. -/
#guard decide (∀ r : SurfaceMergeXCheck 3,
  let hits := r = .inl (1,3) ∨ r = .inr (1,0) ∨ r = .inl (2,3) ∨ r = .inr (2,0)
  frameMask ![0,1,1] ⬝ᵥ ((surfaceMergeHX 3).row r ∘ Sum.inl) = if hits then 1 else 0)

/- Check the phase of the physical Hadamard bra on a bridge in |1⟩. -/
example : readOp ((wordEquiv 1).symm ![1]) 0 (Sum.elim 0 ![1]) = -plusAmp := by
  have copy : (0 : Patches 1 → F2) = (Sum.elim 0 ![1] : Data 1 → F2) ∘ Sum.inl := by decide
  rw [readOp_apply,ite_eq_left copy,pow_one]
  have ht : word ((wordEquiv 1).symm ![1]) ⬝ᵥ ((Sum.elim 0 ![1] : Data 1 → F2) ∘ Sum.inr) = 1 :=
    by decide
  rw [ht]
  simp [F2.sign,show (1 : F2).val = 1 from rfl]

/- The even seam word 11 and bridge outcome 1 produce a negative
amplitude after feedback. -/
example :
    let j := (recordsEquiv 1).symm (![1,1],![1])
    protocolBranch j = (-(2 : ℂ)⁻¹) • parityProj 1 0 := by
  dsimp only
  let j := (recordsEquiv 1).symm (![1,1],![1])
  have hj := (recordsEquiv 1).apply_symm_apply (![1,1],![1])
  have hs : seamBits j = ![1,1] := congrArg Prod.fst hj
  have ht : bridgeBits j = ![1] := congrArg Prod.snd hj
  change protocolBranch j = _
  rw [protocol_branch,hs,ht]
  have a : prefixParity (![1] : Fin 1 → F2) ⬝ᵥ ![1,1] = 1 := by decide
  have b : ∑ r : Row 1, (![1,1] : Row 1 → F2) r = 0 := by decide
  simp [Split.scalar,globalSign,a,b,F2.sign,show (1 : F2).val = 1 from rfl]

/- The parity projector acts on the existing logical computational basis. -/
example (m : ℕ) (j : (protocol m).Index) (a b : F2) :
    let ψ := tensorSum ((surfaceLogicalBlock m).ket a) ((surfaceLogicalBlockLeft m).ket b)
    protocolBranch j *ᵥ ψ = if a+b = ∑ r, seamBits j r then
      scalar (seamBits j) (bridgeBits j) • ψ else 0 := by
  dsimp only
  rw [protocol_branch,Matrix.smul_mulVec]
  dsimp only [parityProj]
  rw [zzMerge_action_on_basis]
  split <;> simp

/- All physical records, including zero-probability branches, enter the
unnormalized channel on the patches and a reference qubit. -/
open scoped Kronecker in
example (b : F2) (ρ : Matrix ((Patches 0 → F2) × F2) ((Patches 0 → F2) × F2) ℂ) :
    (∑ j : (protocol 0).Index with ∑ r, seamBits j r = b,
      (protocolBranch j ⊗ₖ (1 : Matrix F2 F2 ℂ)) * ρ * (protocolBranch j ⊗ₖ (1 : Matrix F2 F2 ℂ))ᴴ)
      = (parityProj 0 b ⊗ₖ (1 : Matrix F2 F2 ℂ)) * ρ * (parityProj 0 b ⊗ₖ (1 : Matrix F2 F2 ℂ))ᴴ :=
  parity_channel b ρ
