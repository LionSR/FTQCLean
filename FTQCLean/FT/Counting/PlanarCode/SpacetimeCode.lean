/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.PlanarCode.SpacetimePathThreshold
import FTQCLean.Codes.Quantum.Surface.Planar
import FTQCLean.ForMathlib.Coding.Hamming

/-!
# The planar spacetime graph is the decoding graph of `planarCode`

Dennis–Kitaev–Landahl–Preskill, arXiv:quant-ph/0110143, §3.2 and §5.3. The phenomenological
spacetime graph `PlanarSpacetime.ends` of distance `L = m + 1` is derived here from the
hypergraph-product code `planarCode m m` of the library (smooth top and bottom, rough left and
right boundaries, `[[2 L² - 2 L + 1, 1, L]]`).

* The data links of one round are the qubits of `planarCode m m` (`dataVec`): the horizontal
  link between the columns `i` and `i + 1` of row `j` is the qubit `inr (i, j)`, the vertical
  link of the interior column `i + 1` between the rows `j` and `j + 1` is the qubit `inl (i, j)`.
  The interior sites `(i + 1, j)` are the `Z`-checks (faces) `(i, j)`.
* `sum_marks_eq_syndrome`: **the syndrome map is the relative boundary.** For every set of links,
  the sum over the layers of its parities at the interior site of the face `f` is the `Z`-syndrome
  `HZ *ᵥ proj S` of its projection onto one round (`proj`, the net data error), at `f`.
  Readout flips cancel in pairs. In particular a relatively closed set projects into
  `ker HZ = C_Z.dual` (`hz_proj_eq_zero`).
* `prob_logicalFailure_le_planarCode`: **the planar threshold on the library's code.** For any
  decoder returning a set with the same syndrome and minimum cost, the net residual
  `proj (F ∆ dec F)` is a nontrivial logical operator (it lies outside the `X`-stabilizer space
  `C_X` of `planarCode m m`) with probability at most
  `(2/5) T (L² + (L - 1)² + L (L - 1)) (10 √m) ^ L / (1 - 10 √m)`.

The witness uses the additive invariant `S ↦ proj S mod C_X` (in the quotient
`(qubits → F2) ⧸ C_X`): a residual outside `C_X` contains a relatively closed relative polygon
whose projection lies outside `C_X`, and that projection has weight at least the `X`-distance
`m + 1 = L` of `planarCode m m` (`xDistance_planarCode`). This removes the scope
restriction of `PlanarSpacetime.prob_logicalFailure_le`, whose logical event was the crossing
parity of the first column of a directly defined graph.
-/

open Finset LabelledCycles Matrix
open scoped symmDiff

namespace PlanarSpacetime

variable {m T : ℕ}

/-- The qubits of `planarCode m m`: vertical edges `inl (i, j)`, horizontal edges `inr (i, j)`. -/
abbrev Qubit (m : ℕ) := (Fin m × Fin m) ⊕ (Fin (m + 1) × Fin (m + 1))

/-- The `Z`-checks (faces) of `planarCode m m`. -/
abbrev Face (m : ℕ) := Fin m × Fin (m + 1)

/-- The `Z`-check matrix of `planarCode m m`. -/
abbrev checkZ (m : ℕ) : Matrix (Face m) (Qubit m) F2 :=
  hgpHZ (openRepCheck m)ᵀ (openRepCheck m)ᵀ

/-- The qubit of a data link; readout flips carry no qubit. -/
def dataVec : Loc (m + 1) T → Qubit m → F2
  | .inl (_, i, j) => Pi.single (.inr (i, j)) 1
  | .inr (.inl (_, i, j)) => Pi.single (.inl (i, j)) 1
  | .inr (.inr _) => 0

/-- The projection of a set of links onto one round: the net data error. -/
def proj (S : Finset (Loc (m + 1) T)) : Qubit m → F2 := ∑ i ∈ S, dataVec i

/-- The interior site of the face `(a, b)` in layer `k`. -/
def faceVtx (k : Fin (T + 1)) (f : Face m) : Vtx (m + 1) T :=
  (k, ⟨f.1.val + 1, by omega⟩, f.2)

/-- One link: the sum over the layers of its marks at a face is its `Z`-syndrome there. -/
theorem sum_edgeMark_eq (l : Loc (m + 1) T) (f : Face m) :
    ∑ k, edgeMark ends l (faceVtx k f) = (checkZ m *ᵥ dataVec l) f := by
  obtain ⟨a, b⟩ := f
  rcases l with ⟨t, i, j⟩ | ⟨t, i, j⟩ | ⟨t, i, j⟩
  · simp only [dataVec, mulVec_single_one, col_apply, checkZ, hgpHZ_apply_inr, transpose_apply,
      openRepCheck, of_apply]
    simp only [edgeMark, EndpointPairing.mark, ends, faceVtx, Pi.add_apply, Pi.single_apply,
      Prod.ext_iff, sum_add_distrib]
    simp only [ite_and, sum_ite_eq', mem_univ, ↓reduceIte]
    by_cases hb : b = j
    · subst hb
      simp only [↓reduceIte, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
      split_ifs <;> first | rfl | (exfalso; omega)
    · simp [hb]
  · simp only [dataVec, mulVec_single_one, col_apply, checkZ, hgpHZ_apply_inl, transpose_apply,
      openRepCheck, of_apply]
    simp only [edgeMark, EndpointPairing.mark, ends, faceVtx, Pi.add_apply, Pi.single_apply,
      Prod.ext_iff, sum_add_distrib]
    simp only [ite_and, sum_ite_eq', mem_univ, ↓reduceIte]
    simp only [Fin.ext_iff]
    split_ifs <;> first | rfl | (exfalso; omega)
  · simp only [dataVec, mulVec_zero, Pi.zero_apply]
    simp only [edgeMark, EndpointPairing.mark, ends, faceVtx, Pi.add_apply, Pi.single_apply,
      Prod.ext_iff, sum_add_distrib]
    simp only [ite_and, sum_ite_eq', mem_univ, ↓reduceIte]
    split_ifs <;> rfl

/-- **The syndrome map is the relative boundary.** Summed over the layers, the parities of a set
of links at the interior site of a face are the `Z`-syndrome of its projection. -/
theorem sum_marks_eq_syndrome (S : Finset (Loc (m + 1) T)) (f : Face m) :
    ∑ k, marks ends S (faceVtx k f) = (checkZ m *ᵥ proj S) f := by
  simp only [marks, Finset.sum_apply, proj, mulVec_sum]
  rw [sum_comm]
  exact sum_congr rfl fun l _ => sum_edgeMark_eq l f

/-- A relatively closed set of links projects into `ker HZ`. -/
theorem hz_proj_eq_zero {S : Finset (Loc (m + 1) T)} (closed : IsRelClosed ends bd S) :
    checkZ m *ᵥ proj S = 0 := by
  funext f
  rw [← sum_marks_eq_syndrome]
  refine sum_eq_zero fun k _ => closed _ ?_
  simp only [bd, faceVtx]
  omega

theorem proj_union {A B : Finset (Loc (m + 1) T)} (h : Disjoint A B) :
    proj (A ∪ B) = proj A + proj B :=
  sum_union h

/-- The net data error has weight at most the number of links. -/
theorem hammingNorm_proj_le (S : Finset (Loc (m + 1) T)) : hammingNorm (proj S) ≤ S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [proj]
  | insert a S ha ih =>
    rw [proj, sum_insert ha, card_insert_of_notMem ha]
    refine (hammingNorm_add_le _ _).trans (by
      have : hammingNorm (dataVec a) ≤ 1 := by
        rcases a with _ | _ | _
        · exact (hammingNorm_single _ one_ne_zero).le
        · exact (hammingNorm_single _ one_ne_zero).le
        · simp [dataVec]
      have : hammingNorm (∑ i ∈ S, dataVec i) ≤ S.card := ih
      omega)

/-- **Distance on the library's code.** A relatively closed set of links whose projection is not
an `X`-stabilizer of `planarCode m m` has at least `m + 1` links. -/
theorem card_le_of_notMem_C_X {S : Finset (Loc (m + 1) T)} (closed : IsRelClosed ends bd S)
    (h : proj S ∉ (planarCode m m).C_X) : m + 1 ≤ S.card := by
  have hd : (planarCode m m).XDistGE (m + 1) :=
    CSSCode.le_xDistance_iff.mp (by rw [xDistance_planarCode])
  by_contra hlt
  push Not at hlt
  refine h (hd _ ?_ ((hammingNorm_proj_le S).trans_lt hlt))
  rw [planarCode, CSSCode.hgp, CSSCode.ofCheck_C_Z, LinearCode.dual_ofGenerator,
    LinearCode.mem_ofCheck]
  exact hz_proj_eq_zero closed

open scoped Classical in
/-- **Threshold of the planar code, on `planarCode`** (DKLP §3.2 and §5.3). Let `dec` be
any decoder that returns, for each fault set `F`, a set with the same syndrome (relatively closed
residual) and minimum cost. For local stochastic noise with rates `p` (data) and `q` (readout),
costs matched to the log-odds, and `10 √m' < 1`, `m' = max(p (1 - p), q (1 - q))`, the net
residual is a nontrivial logical operator of `planarCode m m` (outside its `X`-stabilizers) with
probability at most `(2/5) T (L² + (L - 1)² + L (L - 1)) (10 √m') ^ L / (1 - 10 √m')`,
`L = m + 1`. -/
theorem prob_logicalFailure_le_planarCode {w : Finset (Loc (m + 1) T) → ℝ} {p q : ℝ}
    (noise : IsLocalStochastic w (linkRate p q)) (h v : ℕ) {b : ℝ}
    (hb : 1 ≤ b) (oh : p * b ^ (2 * h) = 1 - p) (ov : q * b ^ (2 * v) = 1 - q)
    (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hr : 10 * Real.sqrt (max (p * (1 - p)) (q * (1 - q))) < 1)
    (dec : Finset (Loc (m + 1) T) → Finset (Loc (m + 1) T))
    (hsyn : ∀ F, IsRelClosed ends bd (F ∆ dec F))
    (hmin : ∀ F G, IsRelClosed ends bd (F ∆ G) →
      labelCost (linkCost h v) (dec F) ≤ labelCost (linkCost h v) G) :
    ∑ F with proj (F ∆ dec F) ∉ (planarCode m m).C_X, w F ≤
      2 * (T * ((m + 1) ^ 2 + (m + 1 - 1) ^ 2 + (m + 1) * (m + 1 - 1)) : ℕ) / 5 *
        (10 * Real.sqrt (max (p * (1 - p)) (q * (1 - q)))) ^ (m + 1) /
        (1 - 10 * Real.sqrt (max (p * (1 - p)) (q * (1 - q)))) := by
  classical
  set s := Real.sqrt (max (p * (1 - p)) (q * (1 - q)))
  have h10 : ((5 : ℕ) : ℝ) * (2 * s) = 10 * s := by push_cast; ring
  have factor (i : Loc (m + 1) T) : (1 - linkRate p q i) / b ^ linkCost h v i +
      linkRate p q i * b ^ linkCost h v i ≤ 2 * s := by
    rcases i with _ | _ | _
    · exact (momentFactor_le_of_odds hp le_rfl hb oh).trans
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_max_left _ _)) zero_le_two)
    · exact (momentFactor_le_of_odds hp le_rfl hb oh).trans
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_max_left _ _)) zero_le_two)
    · exact (momentFactor_le_of_odds hq le_rfl hb ov).trans
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_max_right _ _)) zero_le_two)
  let C_X := (planarCode m m).C_X
  let φ : Finset (Loc (m + 1) T) → (Qubit m → F2) ⧸ C_X := fun S => Submodule.Quotient.mk (proj S)
  have hφ (A B : Finset (Loc (m + 1) T)) (hAB : Disjoint A B) : φ (A ∪ B) = φ A + φ B := by
    simp only [φ, proj_union hAB, Submodule.Quotient.mk_add]
  have bound := sum_le_of_minCost ends ends_ne bd (D := 5) (by norm_num) degreeIn_le_six
    (linkCost h v) noise hb (by positivity) factor (by rw [h10]; exact hr) dec hsyn hmin
    (fun F => proj (F ∆ dec F) ∉ C_X) (ℓ := m + 1) (by omega) (fun F bad => by
      have hF : φ (F ∆ dec F) ≠ 0 := by
        simpa only [φ, ne_eq, Submodule.Quotient.mk_eq_zero] using bad
      obtain ⟨C, sub, closed, walk, hC⟩ := exists_relPolygon_of_additive ends bd φ hφ _
        (fun i _ => ends_ne i) (hsyn F) hF
      have hC' : proj C ∉ C_X := by
        simpa only [φ, ne_eq, Submodule.Quotient.mk_eq_zero] using hC
      exact ⟨C, sub, closed, walk, card_le_of_notMem_C_X closed hC'⟩)
  rw [h10, card_loc] at bound
  exact bound

end PlanarSpacetime
