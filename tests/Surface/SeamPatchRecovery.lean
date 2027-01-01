import FTQCLean.Codes.Quantum.Surface.Seam.PatchChannel
open Matrix Finset LatticeSurgery LatticeSurgery.Seam LatticeSurgery.Seam.Noise
open LatticeSurgery.Seam.Early

private def left {m : ℕ} (r c : Fin (m + 1)) : Word m := Pi.single (.inl (.inl (r,c))) 1
private def right {m : ℕ} (r c : Fin (m + 1)) : Word m := Pi.single (.inr (.inl (r,c))) 1
private def dualLeft {m : ℕ} (i j : Fin m) : Word m := Pi.single (.inl (.inr (i,j))) 1

/- Bare patches have no old rows. A full horizontal logical is invisible. -/
#guard hammingNorm (left (m := 0) 0 0) == 1 &&
  decide (oldWord (left (m := 0) 0 0) = 0 ∧ mask 0 ⬝ᵥ left 0 0 = 1)

/- At distance two the strict inequality matters: these two single faults
give the same inherited word but different seam parity shifts. -/
#guard
  let e := left (m := 1) 0 0
  let c := left (m := 1) 0 1
  decide (oldWord e = oldWord c ∧ mask 1 ⬝ᵥ e ≠ mask 1 ⬝ᵥ c)

/- Test every single qubit, including the dual cells in both patches. -/
#guard decide (∀ q : Patches 2, oldWord (Pi.single q 1) ≠ 0)

/- Two faults on opposite facing columns flip two seam rows. Each old
patch sees its own signal, and the logical parity shifts cancel. -/
#guard
  let e := left (m := 4) 1 4 + right (m := 4) 3 0
  decide (hammingNorm e = 2 ∧ oldWord e (.inl (1,3)) = 1 ∧ oldWord e (.inr (3,0)) = 1 ∧
    mask 4 ⬝ᵥ e = 0)

/- At distance five, distinct weight-two explanations differ by an X row. -/
private def a : Word 4 := left 0 1 + left 1 1
private def b : Word 4 := dualLeft 0 0 + dualLeft 0 1
#guard decide (a ≠ b ∧ hammingNorm a = 2 ∧ hammingNorm b = 2 ∧ oldWord a = oldWord b)

set_option maxRecDepth 8192 in
example : Pauli.ofX (b + a) ∈ incoming 4 ∧ mask 4 ⬝ᵥ b = mask 4 ⬝ᵥ a :=
  bounded_residual a b (by decide) (by decide) (by decide)

/- Every reread counts; inconsistent seam or bulk transcripts vanish. -/
example (s u : Rows 4) (t : Fin 4 → F2) (ne : u ≠ s) :
    recovered a s [s,u] (oldWord a) t *ᵥ basis 4 0 1 = 0 := by
  rw [recovered_apply _ _ _ _ _ (by decide) (Persistent.basis_encoded _ _ _)]
  simp [ne]

example (s : Rows 4) (t : Fin 4 → F2) (w : OldWord 4) (bad : w ≠ oldWord a) :
    recovered a s [s] w t *ᵥ basis 4 0 1 = 0 := by
  rw [recovered_apply _ _ _ _ _ (by decide) (Persistent.basis_encoded _ _ _)]
  simp [bad]

/- Keep both logical/reference amplitudes in one physical branch. -/
private noncomputable def joint : Matrix (Word 2) F2 ℂ := fun x j => basis 2 j 0 x

example (s : Rows 2) (t : Fin 2 → F2) :
    let e := left (m := 2) 1 2
    recovered e s [s,s] (oldWord e) t * joint =
      Split.scalar s t • (Split.parityProj 2 (parity s (correction (oldWord e))) * joint) := by
  dsimp only
  have enc (j : F2) : joint.col j ∈ (incoming 2).codeSpace := Persistent.basis_encoded 2 j 0
  rw [recovered_reference joint enc _ _ _ _ _ (by decide)]
  simp

/- A wrong inherited row has zero joint Born mass even with an arbitrary
spectator and otherwise consistent seam/bridge reports. -/
example (ρ : Matrix (Word 2 × Fin 2) (Word 2 × Fin 2) ℂ) (hh : ρ.IsHermitian) (hc : Encoded ρ)
    (s : Rows 2) (t : Fin 2 → F2) :
    outputDensity (left (m := 2) 1 2) s [s,s] 0 t ρ = 0 := by
  rw [outputDensity_eq _ _ _ _ _ _ hh hc (by decide),ite_eq_right]
  intro good
  exact (by decide : (0 : OldWord 2) ≠ oldWord (left 1 2)) good.2
