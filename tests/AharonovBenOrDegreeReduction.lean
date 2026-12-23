import FTQCLean.FT.AharonovBenOr.Gadget.Syndrome.CoherentDegreeReduction
import FTQCLean.FT.AharonovBenOr.Gadget.Syndrome.OpeningFaults

open FTQCLean.AharonovBenOr

-- A single wrong column can perturb every target row.
example (δ : ℚ) (h : δ ≠ 0) :
    ∀ i : Fin 3,
      rowAdd (fun _ : Unit => (1 : ℚ)) (fun _ j => if j = () then δ else 0)
        (fun _ => 0) i ≠ 0 := by
  intro i
  have he := rowAdd_column_no_coordinate_survives
    (J := Fin 3) (fun _ : Unit => (1 : ℚ)) (fun _ _ => 0)
    (fun _ => 0) () δ (by simpa using h) i
  simpa [rowAdd] using he

-- The row-local case cannot affect a different row.
example (c : Unit → ℚ) (rows : Fin 2 → Unit → ℚ) (t : Fin 2 → ℚ) (δ : ℚ) :
    rowAdd c (fun u j => rows u j + if u = 0 ∧ j = () then δ else 0) t 1 =
      rowAdd c rows t 1 := by
  have h := rowAdd_entry_delta c rows t 0 () δ 1
  simpa using h
