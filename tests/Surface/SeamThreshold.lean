import FTQCLean.FT.Counting.LatticeSurgery.SurfaceSeamThreshold
/-! Executable boundary checks for the open-seam detector matrix. -/

open Finset Matrix LatticeSurgery LatticeSurgery.Seam LatticeSurgery.Seam.Noise
open LatticeSurgery.Seam.Time LatticeSurgery.Seam.Time.Detector

private abbrev mergeSeamCheck (r : Fin 2) : SurfaceMergeZCheck 1 := .inr r
private abbrev old : SurfaceMergeZCheck 1 := .inl (.inl (0,0))
private def signature (x : Slot 1 2) := F2.support ((H 1 2).col x)

/- Initial gauge, a real live bridge between neighboring seamCheck rows, and
the last read. The outgoing data increment is a charged silent column. -/
#guard decide (signature (.inl (.inl (0,.inr 0))) = ∅)
#guard decide (signature (.inl (.inl (1,.inr 0))) = {(1,mergeSeamCheck 0),(1,mergeSeamCheck 1)})
#guard decide (signature (.inl (.inr (0,mergeSeamCheck 0))) = {(1,mergeSeamCheck 0)})
#guard decide (signature (.inl (.inr (0,old))) = {(0,old),(1,old)})
#guard decide (signature (.inl (.inr (2,mergeSeamCheck 0))) = {(2,mergeSeamCheck 0)})
#guard decide (signature (.inr (Persistent.facing 0)) = ∅)
#guard decide (L 1 2 () (.inl (.inr (0,mergeSeamCheck 0))) = 1 ∧ L 1 2 () (.inl (.inl (0,.inr 0))) = 0)

private def bridgeAndReport : History 1 2 :=
  ⟨![0,Pi.single (.inr 0) 1,0],![0,0,Pi.single (mergeSeamCheck 1) 1],0⟩

#guard ([![0,0],![0,1],![1,0],![1,1]] : List (Rows 1)).all fun s =>
  decide (F2.support (differences (tape bridgeAndReport s)) = {(1,mergeSeamCheck 0),(1,mergeSeamCheck 1),(2,mergeSeamCheck 1)})

#guard decide (Fintype.card (Slot 1 2) = 61 ∧ Fintype.card (Slot 0 0) = 5)

example (m T : ℕ) (o : Tape m T) :
    (correction o).cost = (estimate o).1.cost := (correction_spec o).2

example (alg : Selection) (h : History 1 2) (good : ¬ Bad alg h) (o : Tape 1 2)
    (t : Fin 1 → F2) (a b : F2) (live : finished h o t *ᵥ basis 1 a b ≠ 0) :
    alg.label o = a + b := by
  by_contra wrong
  exact good ((bad_iff_branch alg h).2 ⟨o,t,a,b,live,wrong⟩)
