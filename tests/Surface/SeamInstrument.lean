import FTQCLean.Codes.Quantum.Surface.Seam.Effects
import FTQCLean.Codes.Quantum.Surface.Seam.Merge
open Finset Matrix LatticeSurgery LatticeSurgery.Seam

private def phases := [Phase.left,.right,.upper,.lower]

/- m = 0 measures two bare patch qubits with one target and no bridge.
At larger m the two shorter layers omit exactly the open ends. -/
#guard [0,1,2,3,4].all fun m =>
  phases.map (fun d => (active (m := m) d).card) == [m+1,m+1,m,m]

#guard [0,1,2,3].all fun m => phases.all fun d =>
  decide (∀ l ∈ active (m := m) d, ∀ k ∈ active d, l = k ∨ Disjoint (cell l) (cell k))

/- Probe all data columns against the static merged matrix with a
nonzero initial target, so replacing an XOR by an overwrite is detected. -/
#guard [0,1,2].all fun m => decide (∀ q : Data m,
  let a : Row m → F2 := fun r => if r = 0 then 1 else 0
  let y : Data m → F2 := Pi.single q 1
  let out := phases.foldl (fun w d => step d w) (Sum.elim a y)
  out ∘ Sum.inr = y ∧ ∀ r, out (.inl r) = a r + surfaceMergeHZ m (.inr r) q)

/- One bridge contributes to two adjacent rows. Only the two facing
vertices contribute from the patches; the opposite boundary is silent. -/
#guard
  let g : Data 2 → F2 := Pi.single (.inr 0) 1
  let left : Data 2 → F2 := Pi.single (.inl (.inl (.inl (1,2)))) 1
  let right : Data 2 → F2 := Pi.single (.inl (.inr (.inl (1,0)))) 1
  let far : Data 2 → F2 := Pi.single (.inl (.inl (.inl (1,0)))) 1
  decide (syndrome g = ![1,1,0] ∧ syndrome left = ![0,1,0] ∧
    syndrome (left+right) = 0 ∧ syndrome far = 0)

/- Exhaust all eight bridges and sixteen fine records on each of the
sixteen possible boundary parity patterns of a four-row seam. -/
#guard decide (∀ a : Row 3 → F2,
  let x : Patches 3 → F2 := fun q => match q with
    | .inl (.inl (r,c)) => if c = Fin.last 3 then a r else 0
    | _ => 0
  ∀ s : Row 3 → F2,
    ((univ : Finset (Fin 3 → F2)).filter (fun g => syndrome (Sum.elim x g) = s)).card =
      if ∑ r, s r = ∑ r, a r then 1 else 0)

/- With a single bridge the two distinct even records have different
postmeasurement supports. Recording parity alone cannot specify a branch. -/
example :
    let y : Data 1 → F2 := 0
    let x : Patches 1 → F2 := 0
    branch ((recordEquiv 1).symm 0) y x = plusAmp ∧
      branch ((recordEquiv 1).symm ![1,1]) y x = 0 := by
  dsimp only
  have bits (s : Row 1 → F2) : record ((recordEquiv 1).symm s) = s :=
    (recordEquiv 1).apply_symm_apply s
  rw [branch_apply,branch_apply,bits,bits]
  have yes : syndrome (0 : Data 1 → F2) = 0 ∧ (0 : Data 1 → F2) ∘ Sum.inl = 0 := by decide
  have no : ¬(syndrome (0 : Data 1 → F2) = ![1,1] ∧ (0 : Data 1 → F2) ∘ Sum.inl = 0) := by decide
  rw [ite_eq_left yes,ite_eq_right no,pow_one]
  exact ⟨rfl,rfl⟩

/- Use the existing encoded logical basis, summing the physical effects
for the requested parity before applying them to the input. -/
example (m : ℕ) (a b c : F2) :
    let ψ := tensorSum ((surfaceLogicalBlock m).ket a) ((surfaceLogicalBlockLeft m).ket b)
    (∑ p : (Seam.round m).Index with ∑ i, record p i = c, (branch p)ᴴ * branch p) *ᵥ ψ =
      if a+b=c then ψ else 0 := by
  rw [parity_effect]
  exact zzMerge_action_on_basis _ _ _ _ _

/- The prepared bridge extends the formerly independent X stabilizers on
both sides. Both boundary rows fix this same fine-record branch. -/
example (p : (Seam.round 2).Index) {ψ : (Patches 2 → F2) → ℂ} (h : ψ ∈ (incoming 2).codeSpace) :
    ∀ r ∈ [Sum.inl (0,Fin.last 2),Sum.inr (0,0)],
      Pauli.toMatrix (Pauli.ofX ((surfaceMergeHX 2).row r)) *ᵥ (branch p *ᵥ ψ) =
        branch p *ᵥ ψ :=
  fun r _ => merged_X p h r
