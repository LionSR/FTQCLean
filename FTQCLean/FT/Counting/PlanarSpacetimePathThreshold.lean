/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.RelativeCyclePeierls

/-!
# Threshold of minimum-weight decoding of the planar code with explicit constants

Dennis–Kitaev–Landahl–Preskill, arXiv:quant-ph/0110143, §3.2 and §5.3: the planar code of
distance `L` has `L² + (L - 1)²` qubits. For the phase errors, the checks are the sites of an
`(L - 1) × L` array; the two *rough* boundaries (columns `0` and `L` here) carry no checks, so
an error chain may end there. The logical error is a chain joining the two rough boundaries,
detected by the parity of the errors on the links of the first column.

The phenomenological spacetime graph (`PlanarSpacetime.ends`) has `T` noisy rounds followed by a
perfect one. A horizontal link of round `t` joins the columns `i` and `i + 1` of row `j`, a
vertical one joins the rows `j` and `j + 1` of an interior column, and a readout flip joins one
interior site in consecutive layers. Boundary vertices (columns `0` and `L`) carry no checks.

Minimum-weight decoding matches defects to each other or to the rough boundaries. Its residual
is closed relative to the boundary, and contains a relative polygon (a closed polygon or a path
between boundary vertices) that crosses the first column an odd number of times whenever the
decoder fails; such a polygon crosses every column, so it has at least `L` links
(`card_le_of_cut_parity`). With the count of non-backtracking walks (degree six),
`prob_logicalFailure_le` gives

`P_fail ≤ (2/5) T (L² + (L - 1)² + L (L - 1)) (10 √m) ^ L / (1 - 10 √m)`,

the threshold `10 √m < 1` of the toric code (`p, q < 0.0101`) with a different prefactor, as
stated in DKLP §5.3 ("the boundary has no effect" on the exponential rate).

**Scope restriction (decoding graph defined directly):** the decoding graph and the syndrome are
defined here from the geometry of DKLP Fig. 4 (sites, links and rough boundaries), not derived
from the hypergraph-product presentation `Planar.planarCode`; the decoder is any minimum-cost
decoder for this graph. Documented in `docs/paper-gaps/dklp02_time_boundary.tex`. The
identification with `planarCode` and the logical failure on that code are proved in
`FTQCLean.FT.Counting.PlanarSpacetimeCode` (`PlanarSpacetime.prob_logicalFailure_le_planarCode`).
-/

open Finset LabelledCycles
open scoped symmDiff

namespace PlanarSpacetime

variable {L T : ℕ}

/-- Fault locations: horizontal data links `(t, i, j)` between columns `i` and `i + 1` of row
`j`; vertical data links `(t, i, j)` in the interior column `i + 1` between rows `j` and `j + 1`;
readout flips `(t, i, j)` at the interior site of column `i + 1` and row `j`. -/
abbrev Loc (L T : ℕ) :=
  (Fin T × Fin L × Fin L) ⊕ (Fin T × Fin (L - 1) × Fin (L - 1)) ⊕ (Fin T × Fin (L - 1) × Fin L)

/-- Vertices: (layer, column, row); the columns `0` and `L` are the rough boundaries. -/
abbrev Vtx (L T : ℕ) := Fin (T + 1) × Fin (L + 1) × Fin L

/-- The two vertices joined by a fault location. -/
def ends : Loc L T → Vtx L T × Vtx L T
  | .inl (t, i, j) => ((t.castSucc, i.castSucc, j), (t.castSucc, i.succ, j))
  | .inr (.inl (t, i, j)) => ((t.castSucc, ⟨i + 1, by omega⟩, ⟨j, by omega⟩),
      (t.castSucc, ⟨i + 1, by omega⟩, ⟨j + 1, by omega⟩))
  | .inr (.inr (t, i, j)) => ((t.castSucc, ⟨i + 1, by omega⟩, j), (t.succ, ⟨i + 1, by omega⟩, j))

/-- The rough boundaries. -/
def bd (x : Vtx L T) : Prop := x.2.1.val = 0 ∨ x.2.1.val = L

/-- The column of a vertex. -/
def col (x : Vtx L T) : ℕ := x.2.1.val

theorem ends_ne (i : Loc L T) : (ends i).1 ≠ (ends i).2 := by
  rcases i with ⟨t, i, j⟩ | ⟨t, i, j⟩ | ⟨t, i, j⟩ <;> intro h <;>
    simp [ends, Prod.ext_iff, Fin.ext_iff] at h

/-- The type of a link: horizontal, vertical, or temporal. -/
def linkType : Loc L T → Fin 3
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr _) => 2

theorem fst_inj (x y : Loc L T) (hty : linkType x = linkType y)
    (h : (ends x).1 = (ends y).1) : x = y := by
  rcases x with ⟨t, i, j⟩ | ⟨t, i, j⟩ | ⟨t, i, j⟩ <;>
    rcases y with ⟨t', i', j'⟩ | ⟨t', i', j'⟩ | ⟨t', i', j'⟩
  all_goals first
    | (simp [linkType] at hty; done)
    | (simp [ends, Prod.ext_iff, Fin.ext_iff] at h; simp [Fin.ext_iff]; omega)

theorem snd_inj (x y : Loc L T) (hty : linkType x = linkType y)
    (h : (ends x).2 = (ends y).2) : x = y := by
  rcases x with ⟨t, i, j⟩ | ⟨t, i, j⟩ | ⟨t, i, j⟩ <;>
    rcases y with ⟨t', i', j'⟩ | ⟨t', i', j'⟩ | ⟨t', i', j'⟩
  all_goals first
    | (simp [linkType] at hty; done)
    | (simp [ends, Prod.ext_iff, Fin.ext_iff] at h; simp [Fin.ext_iff]; omega)

theorem degreeIn_le_six (x : Vtx L T) : degreeIn ends (univ : Finset (Loc L T)) x ≤ 6 :=
  degreeIn_le_of_type ends univ linkType fst_inj snd_inj x

theorem col_adj (i : Loc L T) :
    col (ends i).1 ≤ col (ends i).2 + 1 ∧ col (ends i).2 ≤ col (ends i).1 + 1 := by
  rcases i with ⟨t, i, j⟩ | ⟨t, i, j⟩ | ⟨t, i, j⟩
  · simp only [col, ends, Fin.val_castSucc, Fin.val_succ]; omega
  · simp [col, ends]
  · simp [col, ends]

/-- **Distance.** A relatively closed set of links crossing the first column an odd number of
times has at least `L` links. -/
theorem card_le_of_crossing {S : Finset (Loc L T)} (closed : IsRelClosed ends bd S)
    (odd : crossing ends col 0 S ≠ 0) : L ≤ S.card :=
  card_le_of_cut_parity ends bd col col_adj (fun x h0 hL hb => by
    simp only [col] at h0 hL
    rcases hb with hb | hb <;> omega) closed odd

/-- The cost of a link: `h` per data error, `v` per readout flip. -/
def linkCost (h v : ℕ) : Loc L T → ℕ := Sum.elim (fun _ => h) (Sum.elim (fun _ => h) fun _ => v)

/-- The rates of the links: `p` per data error, `q` per readout flip. -/
def linkRate (p q : ℝ) : Loc L T → ℝ := Sum.elim (fun _ => p) (Sum.elim (fun _ => p) fun _ => q)

theorem card_loc : Fintype.card (Loc L T) = T * (L ^ 2 + (L - 1) ^ 2 + L * (L - 1)) := by
  simp [Loc, Fintype.card_sum, Fintype.card_prod]
  ring

/-- **Threshold of the planar code** (DKLP §5.3 with the relative chains of §3.2). Let `dec` be
any decoder that returns, for each fault set `F`, a set with the same syndrome (closed relative
to the rough boundaries) and minimum cost. For local stochastic noise with rates `p` (data) and
`q` (readout), costs matched to the log-odds, and `10 √m < 1`, `m = max(p (1 - p), q (1 - q))`,
the residual crosses the first column an odd number of times (a logical error) with probability
at most `(2/5) T (L² + (L - 1)² + L (L - 1)) (10 √m) ^ L / (1 - 10 √m)`. -/
theorem prob_logicalFailure_le {w : Finset (Loc L T) → ℝ} {p q : ℝ}
    (noise : IsLocalStochastic w (linkRate p q)) (hL : 1 ≤ L) (h v : ℕ) {b : ℝ}
    (hb : 1 ≤ b) (oh : p * b ^ (2 * h) = 1 - p) (ov : q * b ^ (2 * v) = 1 - q)
    (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hr : 10 * Real.sqrt (max (p * (1 - p)) (q * (1 - q))) < 1)
    (dec : Finset (Loc L T) → Finset (Loc L T)) (hsyn : ∀ F, IsRelClosed ends bd (F ∆ dec F))
    (hmin : ∀ F G, IsRelClosed ends bd (F ∆ G) →
      labelCost (linkCost h v) (dec F) ≤ labelCost (linkCost h v) G) :
    ∑ F with crossing ends col 0 (F ∆ dec F) ≠ 0, w F ≤
      2 * (T * (L ^ 2 + (L - 1) ^ 2 + L * (L - 1)) : ℕ) / 5 *
        (10 * Real.sqrt (max (p * (1 - p)) (q * (1 - q)))) ^ L /
        (1 - 10 * Real.sqrt (max (p * (1 - p)) (q * (1 - q)))) := by
  set s := Real.sqrt (max (p * (1 - p)) (q * (1 - q)))
  have h10 : ((5 : ℕ) : ℝ) * (2 * s) = 10 * s := by push_cast; ring
  have factor (i : Loc L T) : (1 - linkRate p q i) / b ^ linkCost h v i +
      linkRate p q i * b ^ linkCost h v i ≤ 2 * s := by
    rcases i with _ | _ | _
    · exact (momentFactor_le_of_odds hp le_rfl hb oh).trans
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_max_left _ _)) zero_le_two)
    · exact (momentFactor_le_of_odds hp le_rfl hb oh).trans
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_max_left _ _)) zero_le_two)
    · exact (momentFactor_le_of_odds hq le_rfl hb ov).trans
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_max_right _ _)) zero_le_two)
  have bound := sum_logical_le_of_minCost ends ends_ne bd (D := 5) (by norm_num)
    degreeIn_le_six (linkCost h v) noise hb (by positivity) factor (by rw [h10]; exact hr)
    dec hsyn hmin (crossing ends col 0) (fun _ _ hAB => crossing_union ends col 0 hAB) hL
    (fun S closed odd => card_le_of_crossing closed odd)
  rw [h10, card_loc] at bound
  exact bound

end PlanarSpacetime
