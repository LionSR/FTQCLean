/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.BivariateBicycle
import FTQCLean.Codes.Quantum.MagicFactories

/-!
# Transversal diagonal gates on abelian two-block codes

Fu, Zheng, Li and Liu (arXiv:2507.16797, Theorem 39) prove that hypergraph-product codes with
`d ≥ 3` have only Clifford logical gates implementable by transversal gates. Hopkin, Albert and
Williamson (arXiv:2605.19298v1, Section "Transversal gates") conjecture the same for all abelian
two-block group-algebra codes ("Any A2BGA code has transversal gates restricted to the Clifford
group"); the library refutes that conjecture with an even-weight `[[30, 2, 3]]` code on `ℤ₁₅`
(`not_A2BGATransversalCliffordConjecture` in `FTQCLean.Codes.Quantum.TwoBlockTransversalT`, blocks
of weight `8`, transversal `T` on one block). This file gives a partial converse for odd weights,
restricted to transversal diagonal gates. It treats the additive abelian two-block codes
`CSSCode.abelianTwoBlock a b` (which include the bivariate bicycle codes) and the transversal
diagonal gates `D_e = ⊗_q diag(1, ω^{e_q})`, `ω = e^{iπ/4}`, `e : G ⊕ G → ℤ/8` (any pattern of
`T`, `T†`, `S`, `S†`, `Z` and identities; `diagGate e`, with `diagGate_eq_piKron`).

If `a` and `b` have odd weight and `D_e` maps the code space into itself, then
`D_e |u + C_X⟩ = ω^{f(u)} |u + C_X⟩` with `f(u) = ∑_q e_q u_q`, and

* `4 f(u) = 0` and `4 f(u ∧ v) = 0` in `ℤ/8` for all `u, v ∈ C_Z^⊥` (`four_mul_wt_eq_zero`,
  `four_mul_wt_mul_eq_zero`): the logical phases are fourth roots of unity, so `D_e` acts as a
  logical diagonal gate with phases in `{±1, ±i}`; no logical `T` arises;
* if moreover `|a| ≡ |b| (mod 4)` (for instance three-term polynomials, as in all weight-6
  bivariate bicycle codes), `2 f(u) = 0` (`two_mul_wt_eq_zero`): the logical phases are `±1`,
  so `D_e` acts as a logical diagonal `±1` gate (a product of logical `Z`, `CZ`, `CCZ`, …;
  no logical `T`, `S` or controlled-`S`).

The proof: `(a, b)` reversed is a row of `H_X`, the translates of a row are rows, and the sum of all
translates of that row is the all-ones vector when `|a|` and `|b|` are odd; summing the conditions
`2 f(u ∧ s) = 0` (from `D_e` preserving the code) over the translates `s` gives the claims.

## Not proved here

Logical `CCZ`-type actions are not excluded in general (a computer scan of weight-6 bivariate
bicycle codes with `ℓ m ≤ 24` found that `e` must be even there). Non-diagonal transversal gates
and gates outside the third level of the Clifford hierarchy are not treated.
-/

open Matrix Finset

namespace TwoBlockDiagonalGates

variable {ι : Type*} [Fintype ι]

/-- The weighted count `f(x) = ∑_q e_q x_q ∈ ℤ/8`. -/
def wt (e : ι → ZMod 8) (x : ι → F2) : ZMod 8 := ∑ q, e q * ((x q).val : ZMod 8)

theorem val_add (x y : F2) :
    (((x + y).val : ℕ) : ZMod 8) = (x.val : ZMod 8) + y.val - 2 * ((x * y).val : ZMod 8) := by
  rcases F2.eq_zero_or_eq_one x with rfl | rfl <;> rcases F2.eq_zero_or_eq_one y with rfl | rfl <;>
    decide

/-- `f(x + y) = f(x) + f(y) - 2 f(x ∧ y)`. -/
theorem wt_add (e : ι → ZMod 8) (x y : ι → F2) :
    wt e (x + y) = wt e x + wt e y - 2 * wt e (x * y) := by
  simp only [wt, Pi.add_apply, Pi.mul_apply, val_add, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  ring

theorem wt_zero (e : ι → ZMod 8) : wt e 0 = 0 := by
  simp [wt, show (0 : F2).val = 0 from rfl]

variable [DecidableEq ι]

/-- The transversal diagonal gate `⊗_q diag(1, ω^{e_q})`, as its diagonal. -/
noncomputable def diagGate (e : ι → ZMod 8) : Matrix (ι → F2) (ι → F2) ℂ :=
  Matrix.diagonal fun x => phase8 (wt e x)

omit [DecidableEq ι] in
/-- `diagGate e` is the tensor product of the single-qubit gates `diag(1, ω^{e_q})`. -/
theorem diagGate_eq_piKron (e : ι → ZMod 8) :
    diagGate e = Matrix.piKron fun q =>
      (Matrix.diagonal fun b : F2 => phase8 (e q * (b.val : ZMod 8))) := by
  ext t s
  rw [Matrix.piKron_apply, diagGate, Matrix.diagonal_apply]
  by_cases hts : t = s
  · subst hts
    simp only [↓reduceIte, Matrix.diagonal_apply_eq, wt]
    exact phase8_sum _ _
  · simp only [hts, ↓reduceIte]
    obtain ⟨q, hq⟩ : ∃ q, t q ≠ s q := by
      by_contra h
      push Not at h
      exact hts (funext h)
    exact (Finset.prod_eq_zero (Finset.mem_univ q) (by simp [hq])).symm

theorem phase8_injective : Function.Injective phase8 := by
  intro x y h
  simp only [phase8] at h
  rw [Complex.exp_eq_exp_iff_exists_int] at h
  obtain ⟨n, hn⟩ := h
  have hx := x.val_lt
  have hy := y.val_lt
  have h' : (((x.val : ℂ) - y.val - 8 * n) * ((Real.pi : ℂ) / 4)) * Complex.I = 0 := by
    linear_combination hn
  have hpi : ((Real.pi : ℂ) / 4) ≠ 0 := by
    have := Real.pi_pos
    exact div_ne_zero (Complex.ofReal_ne_zero.2 this.ne') (by norm_num)
  rcases mul_eq_zero.1 h' with h1 | h1
  · rcases mul_eq_zero.1 h1 with h2 | h2
    · have h3 : ((x.val : ℤ) - y.val - 8 * n : ℤ) = 0 := by exact_mod_cast h2
      have : x.val = y.val := by omega
      exact ZMod.val_injective _ this
    · exact absurd h2 hpi
  · exact absurd h1 Complex.I_ne_zero

/-! ### Code-space preservation -/

theorem ofX_mulVec_apply (s : ι → F2) (ψ : (ι → F2) → ℂ) (t : ι → F2) :
    (Pauli.toMatrix (Pauli.ofX s) *ᵥ ψ) t = ψ (t - s) := by
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single (t - s)]
  · rw [Pauli.toMatrix_apply, GenPauli.ofX_x, GenPauli.ofX_z, GenPauli.ofX_phase, sub_add_cancel,
      ite_eq_left rfl, zero_dotProduct]
    simp [show (0 : ZMod 4).val = 0 from rfl, show (0 : F2).val = 0 from rfl]
  · intro r _ hr
    rw [Pauli.toMatrix_apply, GenPauli.ofX_x, ite_eq_right, zero_mul]
    intro htr
    exact hr (eq_sub_of_add_eq htr.symm)
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- If `D_e` maps the coset state `|u + C_X⟩` into the code space, then `f` is constant on
`u + C_X`. -/
theorem wt_add_eq {Q : CSSCode ι} {e : ι → ZMod 8} {u : ι → F2}
    (hD : diagGate e *ᵥ Q.cosetState u ∈ Q.toStabCode.codeSpace) {s : ι → F2}
    (hs : s ∈ Q.C_X) : wt e (u + s) = wt e u := by
  have h := congrFun (hD _ (CSSCode.ofX_mem_toStabCode hs)) (u + s)
  rw [ofX_mulVec_apply, add_sub_cancel_right] at h
  simp only [diagGate, Matrix.mulVec_diagonal, CSSCode.cosetState, sub_self, Q.C_X.zero_mem,
    ↓reduceIte, add_sub_cancel_left, hs, mul_one] at h
  exact phase8_injective h.symm

theorem diagGate_mulVec_cosetState {Q : CSSCode ι} {e : ι → ZMod 8} {u : ι → F2}
    (hD : diagGate e *ᵥ Q.cosetState u ∈ Q.toStabCode.codeSpace) :
    diagGate e *ᵥ Q.cosetState u = phase8 (wt e u) • Q.cosetState u := by
  funext t
  simp only [diagGate, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul, CSSCode.cosetState]
  split_ifs with ht
  · have := wt_add_eq hD ht
    rw [show u + (t - u) = t by abel] at this
    rw [this]
  · simp

omit [Fintype ι] [DecidableEq ι] in
theorem F2_mul_self (x : ι → F2) : x * x = x := by
  funext q
  rcases F2.eq_zero_or_eq_one (x q) with h | h <;> simp [h]

/-- From the code-space condition: `2 f(u ∧ s) = 0` and `4 f(u ∧ v ∧ s) = 0`. -/
theorem two_mul_wt_mul {Q : CSSCode ι} {e : ι → ZMod 8}
    (hD : ∀ u ∈ Q.C_Z.dual, diagGate e *ᵥ Q.cosetState u ∈ Q.toStabCode.codeSpace)
    {u s : ι → F2} (hu : u ∈ Q.C_Z.dual) (hs : s ∈ Q.C_X) : 2 * wt e (u * s) = 0 := by
  have h1 := wt_add_eq (hD u hu) hs
  have h0 := wt_add_eq (hD 0 (Submodule.zero_mem _)) hs
  rw [zero_add, wt_zero] at h0
  rw [wt_add, h0] at h1
  linear_combination -h1

theorem four_mul_wt_mul_mul {Q : CSSCode ι} {e : ι → ZMod 8}
    (hD : ∀ u ∈ Q.C_Z.dual, diagGate e *ᵥ Q.cosetState u ∈ Q.toStabCode.codeSpace)
    {u v s : ι → F2} (hu : u ∈ Q.C_Z.dual) (hv : v ∈ Q.C_Z.dual) (hs : s ∈ Q.C_X) :
    4 * wt e (u * v * s) = 0 := by
  have h := two_mul_wt_mul hD (Submodule.add_mem _ hu hv) hs
  rw [add_mul, wt_add, show u * s * (v * s) = u * v * s by
    rw [mul_mul_mul_comm, F2_mul_self]] at h
  have hu' := two_mul_wt_mul hD hu hs
  have hv' := two_mul_wt_mul hD hv hs
  linear_combination -h + hu' + hv'

/-! ### Abelian two-block codes -/

section TwoBlock

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Translation on both blocks. -/
def trS (h : G) (x : G ⊕ G → F2) : G ⊕ G → F2 := fun p => x (Sum.map (· + h) (· + h) p)

omit [Fintype G] in
theorem trS_row (a b : G → F2) (h g : G) : trS h ((circTwoBlockHX a b).row g) =
    (circTwoBlockHX a b).row (g - h) := by
  funext p
  rcases p with k | k <;> simp [trS, circTwoBlockHX, twoBlockMatrixHX, Matrix.row,
      sub_add_eq_sub_sub,
    sub_right_comm]

theorem trS_mem {a b : G → F2} {s : G ⊕ G → F2}
    (hs : s ∈ (CSSCode.abelianTwoBlock a b).C_X) (h : G) :
    trS h s ∈ (CSSCode.abelianTwoBlock a b).C_X := by
  change s ∈ Submodule.span F2 (Set.range (circTwoBlockHX a b).row) at hs
  change trS h s ∈ Submodule.span F2 (Set.range (circTwoBlockHX a b).row)
  induction hs using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g, rfl⟩ := hx
    rw [trS_row]
    exact Submodule.subset_span ⟨g - h, rfl⟩
  | zero => exact Submodule.zero_mem _
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul c x _ hx => exact Submodule.smul_mem _ c hx

theorem row_mem (a b : G → F2) (g : G) :
    (circTwoBlockHX a b).row g ∈ (CSSCode.abelianTwoBlock a b).C_X :=
  Submodule.subset_span ⟨g, rfl⟩

theorem val_mul (x y : F2) : (((x * y).val : ℕ) : ZMod 8) = (x.val : ZMod 8) * y.val := by
  rcases F2.eq_zero_or_eq_one x with rfl | rfl <;> rcases F2.eq_zero_or_eq_one y with rfl | rfl <;>
    decide

/-- The number of translates of row `0` that cover a coordinate. -/
def cnt (a b : G → F2) : G ⊕ G → ZMod 8 :=
  Sum.elim (fun _ => ∑ g, ((a g).val : ZMod 8)) (fun _ => ∑ g, ((b g).val : ZMod 8))

theorem sum_trS_val (a b : G → F2) (p : G ⊕ G) :
    ∑ h : G, (((trS h ((circTwoBlockHX a b).row 0)) p).val : ZMod 8) = cnt a b p := by
  rcases p with k | k
  · simp only [trS, circTwoBlockHX, twoBlockMatrixHX, Matrix.row, Matrix.of_apply, Sum.map_inl,
      Sum.elim_inl,
      circMatrix_apply, cnt]
    exact Fintype.sum_equiv (Equiv.subLeft (0 - k)) _ _ fun h => by
      simp [sub_add_eq_sub_sub]
  · simp only [trS, circTwoBlockHX, twoBlockMatrixHX, Matrix.row, Matrix.of_apply, Sum.map_inr,
      Sum.elim_inr,
      circMatrix_apply, cnt]
    exact Fintype.sum_equiv (Equiv.subLeft (0 - k)) _ _ fun h => by
      simp [sub_add_eq_sub_sub]

theorem sum_wt_trS (a b : G → F2) (e : G ⊕ G → ZMod 8) (w : G ⊕ G → F2) :
    ∑ h : G, wt e (w * trS h ((circTwoBlockHX a b).row 0)) = ∑ q, e q * (w q).val * cnt a b q := by
  simp only [wt, Pi.mul_apply, val_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← sum_trS_val a b q, Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  ring

theorem four_mul_odd {n : ℕ} (hn : Odd n) : (4 : ZMod 8) * n = 4 := by
  obtain ⟨m, rfl⟩ := hn
  push_cast
  ring_nf
  rw [show (8 : ZMod 8) = 0 from rfl]
  ring

/-- **Odd blocks: `4 f(u ∧ v) = 0`** for all `u, v ∈ C_Z^⊥`. -/
theorem four_mul_wt_mul_eq_zero [DecidableEq G] {a b : G → F2} (ha : Odd (∑ g, (a g).val))
    (hb : Odd (∑ g, (b g).val)) {e : G ⊕ G → ZMod 8}
    (hD : ∀ u ∈ (CSSCode.abelianTwoBlock a b).C_Z.dual,
      diagGate e *ᵥ (CSSCode.abelianTwoBlock a b).cosetState u ∈
        (CSSCode.abelianTwoBlock a b).toStabCode.codeSpace)
    {u v : G ⊕ G → F2} (hu : u ∈ (CSSCode.abelianTwoBlock a b).C_Z.dual)
    (hv : v ∈ (CSSCode.abelianTwoBlock a b).C_Z.dual) : 4 * wt e (u * v) = 0 := by
  have hsum : ∑ h : G, 4 * wt e (u * v * trS h ((circTwoBlockHX a b).row 0)) = 0 :=
    Finset.sum_eq_zero fun h _ => four_mul_wt_mul_mul hD hu hv (trS_mem (row_mem a b 0) h)
  rw [← Finset.mul_sum, sum_wt_trS, Finset.mul_sum] at hsum
  have hc : ∀ q, (4 : ZMod 8) * cnt a b q = 4 := by
    intro q
    rcases q with k | k
    · simp only [cnt, Sum.elim_inl]
      have := four_mul_odd ha
      push_cast at this
      exact this
    · simp only [cnt, Sum.elim_inr]
      have := four_mul_odd hb
      push_cast at this
      exact this
  rw [wt, Finset.mul_sum]
  rw [← hsum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [show (4 : ZMod 8) * (e q * ((u * v) q).val * cnt a b q) =
    e q * ((u * v) q).val * (4 * cnt a b q) by ring, hc q]
  ring

/-- **Odd blocks: `4 f(u) = 0`** for all `u ∈ C_Z^⊥`: the logical phases of `D_e` are fourth
roots of unity. -/
theorem four_mul_wt_eq_zero [DecidableEq G] {a b : G → F2} (ha : Odd (∑ g, (a g).val))
    (hb : Odd (∑ g, (b g).val)) {e : G ⊕ G → ZMod 8}
    (hD : ∀ u ∈ (CSSCode.abelianTwoBlock a b).C_Z.dual,
      diagGate e *ᵥ (CSSCode.abelianTwoBlock a b).cosetState u ∈
        (CSSCode.abelianTwoBlock a b).toStabCode.codeSpace)
    {u : G ⊕ G → F2} (hu : u ∈ (CSSCode.abelianTwoBlock a b).C_Z.dual) : 4 * wt e u = 0 := by
  have := four_mul_wt_mul_eq_zero ha hb hD hu hu
  rwa [F2_mul_self] at this

omit [AddCommGroup G] in
theorem two_mul_cnt {a b : G → F2}
    (hab : (∑ g, (a g).val) % 4 = (∑ g, (b g).val) % 4) (q : G ⊕ G) :
    (2 : ZMod 8) * cnt a b q = 2 * ((∑ g, (a g).val : ℕ) : ZMod 8) := by
  rcases q with k | k
  · simp [cnt]
  · simp only [cnt, Sum.elim_inr]
    push_cast
    rw [← Nat.cast_sum, ← Nat.cast_sum]
    have h : ∀ x y : ℕ, x % 4 = y % 4 → (2 : ZMod 8) * y = 2 * x := by
      intro x y hxy
      have : (2 * y : ℕ) % 8 = (2 * x) % 8 := by omega
      exact_mod_cast (ZMod.natCast_eq_natCast_iff' _ _ 8).2 this
    exact h _ _ hab

/-- **Odd blocks with `|a| ≡ |b| (mod 4)`: `2 f(u) = 0`** for all `u ∈ C_Z^⊥`: the logical
phases of `D_e` are `±1`. -/
theorem two_mul_wt_eq_zero [DecidableEq G] {a b : G → F2} (ha : Odd (∑ g, (a g).val))
    (hab : (∑ g, (a g).val) % 4 = (∑ g, (b g).val) % 4) {e : G ⊕ G → ZMod 8}
    (hD : ∀ u ∈ (CSSCode.abelianTwoBlock a b).C_Z.dual,
      diagGate e *ᵥ (CSSCode.abelianTwoBlock a b).cosetState u ∈
        (CSSCode.abelianTwoBlock a b).toStabCode.codeSpace)
    {u : G ⊕ G → F2} (hu : u ∈ (CSSCode.abelianTwoBlock a b).C_Z.dual) : 2 * wt e u = 0 := by
  set N : ZMod 8 := ((∑ g, (a g).val : ℕ) : ZMod 8) with hN
  have hsum : ∑ h : G, 2 * wt e (u * trS h ((circTwoBlockHX a b).row 0)) = 0 :=
    Finset.sum_eq_zero fun h _ => two_mul_wt_mul hD hu (trS_mem (row_mem a b 0) h)
  rw [← Finset.mul_sum, sum_wt_trS, Finset.mul_sum] at hsum
  have h2 : 2 * N * wt e u = 0 := by
    rw [wt, Finset.mul_sum, ← hsum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [show (2 : ZMod 8) * (e q * (u q).val * cnt a b q) =
      e q * (u q).val * (2 * cnt a b q) by ring, two_mul_cnt hab q, ← hN]
    ring
  have hN2 : N * N = 1 := by
    obtain ⟨m, hm⟩ := ha
    rw [hN, hm]
    push_cast
    exact (by decide : ∀ x : ZMod 8, (2 * x + 1) * (2 * x + 1) = 1) _
  calc 2 * wt e u = N * N * (2 * wt e u) := by rw [hN2, one_mul]
    _ = N * (2 * N * wt e u) := by ring
    _ = 0 := by rw [h2, mul_zero]

/-- **The logical action of `D_e`**: on every coset state `|u + C_X⟩`, `u ∈ C_Z^⊥`, the gate acts
by `ω^{f(u)}` with `f(u) ∈ {0, 4}`, i.e. by `±1`. -/
theorem diagGate_mulVec_cosetState_pm_one [DecidableEq G] {a b : G → F2} (ha : Odd (∑ g, (a g).val))
    (hab : (∑ g, (a g).val) % 4 = (∑ g, (b g).val) % 4) {e : G ⊕ G → ZMod 8}
    (hD : ∀ u ∈ (CSSCode.abelianTwoBlock a b).C_Z.dual,
      diagGate e *ᵥ (CSSCode.abelianTwoBlock a b).cosetState u ∈
        (CSSCode.abelianTwoBlock a b).toStabCode.codeSpace)
    {u : G ⊕ G → F2} (hu : u ∈ (CSSCode.abelianTwoBlock a b).C_Z.dual) :
    diagGate e *ᵥ (CSSCode.abelianTwoBlock a b).cosetState u =
        phase8 (wt e u) • (CSSCode.abelianTwoBlock a b).cosetState u ∧
      (wt e u = 0 ∨ wt e u = 4) := by
  refine ⟨diagGate_mulVec_cosetState (hD u hu), ?_⟩
  have h := two_mul_wt_eq_zero ha hab hD hu
  generalize wt e u = z at h ⊢
  revert z
  decide

/-! ### Bivariate bicycle codes -/

theorem sum_val_bbPoly (ℓ m : ℕ) [NeZero ℓ] [NeZero m] (S : Finset (ZMod ℓ × ZMod m)) :
    ∑ g, (bbPoly ℓ m S g).val = S.card := by
  classical
  simp only [bbPoly, finsetIndicator]
  rw [Finset.card_eq_sum_ones, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ S),
    Finset.filter_mem_eq_inter, Finset.univ_inter]
  have h1 : ∀ g ∈ Finset.univ.filter (· ∉ S), (if g ∈ S then (1 : F2) else 0).val = 0 :=
    fun g hg => by simp [(Finset.mem_filter.1 hg).2]
  rw [Finset.sum_congr rfl h1, Finset.sum_const_zero, add_zero]
  exact Finset.sum_congr rfl fun g hg => by simp only [hg, ↓reduceIte]; rfl

/-- **Transversal diagonal gates on bivariate bicycle codes**: if `|A|` is odd and
`|A| ≡ |B| (mod 4)` (for instance the weight-6 codes of Bravyi et al., `|A| = |B| = 3`), every
transversal gate `⊗_q diag(1, ω^{e_q})` that maps the code space into itself acts on every coset
state by `±1`. In particular no such gate implements a logical `T`, `S` or controlled-`S`. -/
theorem bivariateBicycle_diagGate_pm_one (ℓ m : ℕ) [NeZero ℓ] [NeZero m]
    {A B : Finset (ZMod ℓ × ZMod m)} (hA : Odd A.card) (hAB : A.card % 4 = B.card % 4)
    {e : (ZMod ℓ × ZMod m) ⊕ (ZMod ℓ × ZMod m) → ZMod 8}
    (hD : ∀ u ∈ (CSSCode.bivariateBicycle ℓ m A B).C_Z.dual,
      diagGate e *ᵥ (CSSCode.bivariateBicycle ℓ m A B).cosetState u ∈
        (CSSCode.bivariateBicycle ℓ m A B).toStabCode.codeSpace)
    {u : (ZMod ℓ × ZMod m) ⊕ (ZMod ℓ × ZMod m) → F2}
    (hu : u ∈ (CSSCode.bivariateBicycle ℓ m A B).C_Z.dual) :
    diagGate e *ᵥ (CSSCode.bivariateBicycle ℓ m A B).cosetState u =
        phase8 (wt e u) • (CSSCode.bivariateBicycle ℓ m A B).cosetState u ∧
      (wt e u = 0 ∨ wt e u = 4) :=
  diagGate_mulVec_cosetState_pm_one (by rwa [sum_val_bbPoly])
    (by rwa [sum_val_bbPoly, sum_val_bbPoly]) hD hu

end TwoBlock

end TwoBlockDiagonalGates
