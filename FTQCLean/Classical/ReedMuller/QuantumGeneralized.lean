/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.ReedMuller.GeneralizedDual
import FTQCLean.Stabilizer.Qudit.EvenField

/-!
# Quantum generalized Reed–Muller codes

Let `K = GF(q)` and `r* = m (q - 1) - r - 1`. If `r* ≤ r`, the generalized Reed–Muller code
`RM_q(r, m)` contains its dual `RM_q(r*, m)` (`GRM.dual_code`, `GRM.code_mono`), and the CSS
construction over `GF(q)` gives a stabilizer code

  `[[q^m, k, ≥ (q - b) q^{m - a - 1}]]_q`,   `k + q^m = 2 dim RM_q(r, m)`,

where `r = a (q - 1) + b`, `0 ≤ b < q - 1` (`GRM.exists_fieldStabCode`,
`GRM.exists_evenFieldStabCode`). Equivalently `k = dim RM_q(r, m) - dim RM_q(r*, m)`.
For `q = 2` these are the quantum Reed–Muller codes `[[2^m, k, 2^{m-r}]]` with
`r ≥ (m - 1)/2`; for `m = 1` they are quantum Reed–Solomon codes.

## References

* A. Steane, *Quantum Reed–Muller codes*, IEEE Trans. Inf. Theory 45 (1999).
* P. K. Sarvepalli and A. Klappenecker, *Nonbinary quantum Reed–Muller codes*, Proc. ISIT (2005).
-/

open Finset MvPolynomial Module

namespace GRM

variable {K : Type} [Field K] [Fintype K]

theorem code_mono {m r r' : ℕ} (h : r ≤ r') : code K m r ≤ code K m r' := by
  refine Submodule.map_mono (inf_le_inf_left _ fun p hp => ?_)
  rw [mem_restrictTotalDegree] at hp ⊢
  exact hp.trans h

/-- `RM_q(r, m)` contains its dual when `m (q - 1) ≤ 2 r + 1`. -/
theorem dual_code_le {m r : ℕ} (h : m * (Fintype.card K - 1) ≤ 2 * r + 1) :
    LinearCode.dual (code K m r) ≤ code K m r := by
  rcases lt_or_ge r (m * (Fintype.card K - 1)) with hr | hr
  · rw [dual_code (s := m * (Fintype.card K - 1) - r - 1) (by omega)]
    exact code_mono (by omega)
  · -- `RM_q(r, m)` is everything
    intro x _
    have htop : code K m r = ⊤ := by
      refine Submodule.eq_top_of_finrank_eq ?_
      rw [finrank_code, expsLE_eq_exps hr, card_exps, finrank_fintype_fun_eq_card,
        Fintype.card_fun, Fintype.card_fin]
    rw [htop]
    exact Submodule.mem_top

variable [DecidableEq K]

/-- The distance condition for the CSS code of `RM_q(r, m)` with itself. -/
theorem dist_le_of_mem_not_mem {m r : ℕ} {x : (Fin m → K) → K} (hx : x ∈ code K m r)
    (hx' : x ∉ LinearCode.dual (code K m r)) : dist (Fintype.card K) r m ≤ hammingNorm x :=
  dist_le_hammingNorm_of_mem hx fun h => hx' (h ▸ (LinearCode.dual (code K m r)).zero_mem)

/-- **Quantum generalized Reed–Muller codes over `GF(q)`, `q = p^e`** (via
`FieldStabCode.ofCSS`): for `m (q - 1) ≤ 2 r + 1`, a `[[q^m, k, ≥ dist q r m]]_q` code with
`k + q^m = 2 dim RM_q(r, m)`. -/
theorem exists_fieldStabCode {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K] {m r : ℕ}
    (h : m * (Fintype.card K - 1) ≤ 2 * r + 1) :
    ∃ (S : FieldStabCode p K (Fin m → K)) (hS : S.IsTrue),
      S.numLogicalF hS + Fintype.card K ^ m = 2 * #(expsLE (Fintype.card K) m r) ∧
        S.DistGE (dist (Fintype.card K) r m) := by
  have hle := dual_code_le (K := K) h
  refine ⟨FieldStabCode.ofCSS (p := p) hle, FieldStabCode.isTrue_ofCSS hle, ?_, ?_⟩
  · have := FieldStabCode.numLogicalF_ofCSS_add (p := p) hle
    rw [Fintype.card_fun, Fintype.card_fin, finrank_code] at this
    omega
  · exact FieldStabCode.distGE_ofCSS hle (fun x hx hx' => dist_le_of_mem_not_mem hx hx')
      (fun x hx hx' => dist_le_of_mem_not_mem hx hx')

/-- **Quantum generalized Reed–Muller codes over `GF(2^e)`**. -/
theorem exists_evenFieldStabCode [Algebra (ZMod 2) K] {m r : ℕ}
    (h : m * (Fintype.card K - 1) ≤ 2 * r + 1) :
    ∃ (S : EvenFieldStabCode K (Fin m → K)) (hS : S.IsTrue),
      S.numLogicalF hS + Fintype.card K ^ m = 2 * #(expsLE (Fintype.card K) m r) ∧
        S.DistGE (dist (Fintype.card K) r m) := by
  have hle := dual_code_le (K := K) h
  refine ⟨EvenFieldStabCode.ofCSS hle, EvenFieldStabCode.isTrue_ofCSS hle, ?_, ?_⟩
  · have := EvenFieldStabCode.numLogicalF_ofCSS_add hle
    rw [Fintype.card_fun, Fintype.card_fin, finrank_code] at this
    omega
  · exact EvenFieldStabCode.distGE_ofCSS hle (fun x hx hx' => dist_le_of_mem_not_mem hx hx')
      (fun x hx hx' => dist_le_of_mem_not_mem hx hx')

end GRM
