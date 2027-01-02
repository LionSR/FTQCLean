import FTQCLean.Codes.Quantum.Surface.Seam.BulkSignal
open Finset Matrix LatticeSurgery LatticeSurgery.Seam LatticeSurgery.Seam.Noise
open LatticeSurgery.Seam.Persistent

/- The fault is charged at the physical patch wait, before the first
left CNOT. It displaces exactly one target and remains on that data site. -/
#guard [0,1,2,3].all fun m => decide (∀ r : Row m,
  (noise r).flip = Pi.single r 1 ∧ (noise r).outputPauli.x = Pi.single (.inl (facing r)) 1)

/- Check every inherited row on an open seam at several sizes. -/
#guard [1,2,3].all fun m => decide (∀ r : Row m, ∀ j : OldZ m,
  incident r j = (surfaceMergeHZ m).row (.inl j) (.inl (facing r)))

#guard decide (∀ r : Row 3,
  ((univ : Finset (OldZ 3)).filter (fun j => incident r j = 1)) = {neighbor r})

/- Two bare patches have no inherited Z row. -/
#guard (univ : Finset (OldZ 0)).card == 0

private def constantRecord (s : Rows 1) (t : Fin 1 → F2) (T : ℕ) : Transcript 1 T :=
  (fun _ => s,t)

/- Opposite admitted inputs have a common positive-mass transcript,
including a negative bridge-X outcome, after four seam extractions. -/
example : let v := constantRecord ![0,1] ![1] 3
    history (1 : Row 1) v.1 v.2 *ᵥ basis 1 0 0 ≠ 0 ∧
    repeated 0 v.1 v.2 *ᵥ basis 1 1 0 ≠ 0 := by
  exact shared_record 1 ![0,1] (by decide) ![1] 3

/- Also compare zero-probability histories, using different row words. -/
example (r : Row 1) (t : Fin 1 → F2) :
    history r (T := 1) ![![1,0],![0,1]] t = 0 := by
  rw [history_eq,repeated_eq,ite_eq_right (by decide),Matrix.zero_mul]

/- The generic circuit can measure an empty row. Only zero survives. -/
example (b : F2) (i : (Bulk.instrument (0 : Fin 2 → F2)).Index) (h : Bulk.outcome i = b) :
    ((Bulk.instrument (0 : Fin 2 → F2)).kraus QuantumCircuit.KrausGate.ev i).submatrix
      Bulk.label Bulk.label = if b=0 then 1 else 0 := by
  rw [Bulk.instrument_branch,h,Bulk.read_eq,zproj]
  ext x y
  by_cases z : b=0 <;> by_cases eq : x=y <;> simp [z,eq,eq_comm,Matrix.one_apply]

/- Both native outcome branches exist and are unique, even at a corner. -/
example (r : Row 2) : Fintype.card (Bulk.instrument (zMask (.inl (neighbor r)))).Index = 2 := by
  rw [Fintype.card_congr (Bulk.outcomeEquiv _)]
  decide

/- Three CNOTs for the end row, four for the middle row. -/
#guard
  let n (r : Row 2) := ((univ : Finset (Data 2)).filter
    (fun q => zMask (.inl (neighbor r)) q = 1)).card
  [n 0,n 1,n 2] == [3,4,3]

/- A complete old word locates the hot boundary row. The same odd seam
parity is interpreted differently according to the independently read bit. -/
#guard
  let s : Rows 2 := ![0,1,0]
  decide (incomingParity s 0 = 1 ∧ ∀ r : Row 2, incomingParity s (incident r) = 0)
