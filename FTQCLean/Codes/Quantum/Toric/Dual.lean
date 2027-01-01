/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.Toric.Matching

/-!
# Dual-lattice matching for toric X errors

The HGP factor swap identifies a physical plaquette with a vertex in the transposed
coordinate grid. It acts on each of the two physical edge blocks and interchanges the
roles of the X and Z checks. An X error can therefore be decoded by the same matching
routine, with both the measurements and the correction translated to physical labels.

Gottesman, *Surviving as a Quantum Computer in a Classical World*, §17.1, Definition 17.2,
and §17.2, pp. 335–336.
-/

open Matrix

namespace Toric

variable {L : ℕ}

/-- The half-cell translation `Toric.dualChain` is the relabelling of the qubits by `dualPerm`. -/
def dualPerm (L : ℕ) : Edge L ≃ Edge L := hgpSwapEquiv (Fin L) (Fin L) (Fin L) (Fin L)

/-- Relabel a physical chain into the opposite lattice using the HGP factor swap. -/
def dualChain (e : Edge L → F2) : Edge L → F2 :=
  e ∘ hgpSwapEquiv (Fin L) (Fin L) (Fin L) (Fin L)

@[simp] theorem dualChain_dualChain (e : Edge L → F2) : dualChain (dualChain e) = e := by
  funext q
  cases q <;> rfl

@[simp] theorem hammingNorm_dualChain (e : Edge L → F2) :
    hammingNorm (dualChain e) = hammingNorm e := hammingNorm_comp_equiv _ _

/-- The mod-two boundary of an X error, indexed by the *physical* plaquettes. -/
def plaquetteBoundary (e : Edge L → F2) (p : Site L) : F2 :=
  boundary (dualChain e) p.swap

/-- Each measured plaquette sees its four incident X-error bits in the original HGP indices. -/
theorem plaquetteBoundary_apply (e : Edge L → F2) (i j : Fin L) :
    plaquetteBoundary e (i, j) = e (.inl (i, j)) + e (.inl (i, finRotate L j)) +
      (e (.inr (i, j)) + e (.inr ((finRotate L).symm i, j))) := rfl

/-- Relabelling the syndrome includes its location, even for a nonzero syndrome. -/
theorem zChecks_mulVec_eq_plaquetteBoundary (hL : 2 ≤ L) (e : Edge L → F2) :
    hgpHZ (ringRepCheck L hL) (ringRepCheck L hL) *ᵥ e = plaquetteBoundary e := by
  rw [hgpHZ_eq_submatrix_hgpHX, Matrix.submatrix_mulVec_equiv, checks_mulVec_eq_boundary]
  rfl

/-- A combination of physical star checks is a plaquette filling in the opposite grid. -/
theorem vecMul_xChecks_eq_dualFaceBoundary (hL : 2 ≤ L) (a : Site L → F2) :
    a ᵥ* hgpHX (ringRepCheck L hL) (ringRepCheck L hL) =
      dualChain (faceBoundary (a ∘ Prod.swap)) := by
  rw [hgpHX_eq_submatrix_hgpHZ]
  change a ᵥ* (hgpHZ _ _).submatrix (Equiv.prodComm (Fin L) (Fin L)) _ = _
  rw [Matrix.submatrix_vecMul_equiv, vecMul_checks_eq_faceBoundary]
  rfl

/-- The same edge involution transports the physical X stabilizer space to the Z space. -/
theorem mem_xStabilizers_iff_dual (hL : 2 ≤ L) (e : Edge L → F2) :
    e ∈ (toricCode L hL).C_X ↔ dualChain e ∈ (toricCode L hL).C_Z := by
  change e ∈ LinearCode.ofGenerator _ ↔ _
  rw [LinearCode.mem_ofGenerator, mem_zStabilizers_iff]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a ∘ Prod.swap, by rw [vecMul_xChecks_eq_dualFaceBoundary, dualChain_dualChain]⟩
  · rintro ⟨a, ha⟩
    refine ⟨a ∘ Prod.swap, ?_⟩
    rw [vecMul_xChecks_eq_dualFaceBoundary]
    exact (congrArg dualChain ha).trans (dualChain_dualChain e)

/-- The two winding parities of a physical X chain, expressed at dual cuts. -/
def dualWinding (cut : Site L) (e : Edge L → F2) : F2 × F2 :=
  winding cut.swap (dualChain e)

/-- Intersecting an X chain with a primal logical Z loop reads its dual winding bits.
The dot product is the binary X/Z commutation sign. -/
theorem dotProduct_loops (cut : Site L) (e : Edge L → F2) (w : F2 × F2) :
    e ⬝ᵥ loops cut w = (dualWinding cut e).1 * w.1 + (dualWinding cut e).2 * w.2 := by
  simp only [dotProduct, Fintype.sum_sum_type]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type_right]
  simp [loops, dualWinding, winding, dualChain, hgpSwapEquiv, mul_ite, Finset.sum_mul]

/-- A pair of dual fundamental strings on the physical qubits. -/
def dualLoops (base : Site L) (w : F2 × F2) : Edge L → F2 :=
  dualChain (loops base.swap w)

/-- Moving either representative does not change the logical intersection matrix. -/
theorem dualLoops_dotProduct_loops (a b : Site L) (x z : F2 × F2) :
    dualLoops a x ⬝ᵥ loops b z = x.1 * z.1 + x.2 * z.2 := by
  simp only [dotProduct_loops, dualWinding, dualLoops, dualChain_dualChain, winding_loops]

/-- Matching the plaquette record closes the residual. The two dual winding bits
decide whether that residual is a physical X stabilizer. -/
theorem xCorrection_iff (hL : 2 ≤ L) (cut : Site L) (e c : Edge L → F2) :
    e + c ∈ (toricCode L hL).C_X ↔
      plaquetteBoundary e = plaquetteBoundary c ∧ dualWinding cut e = dualWinding cut c := by
  rw [mem_xStabilizers_iff_dual]
  change dualChain e + dualChain c ∈ _ ↔ _
  rw [correction_iff hL cut.swap]
  apply and_congr_left
  intro _
  exact ⟨fun h => congrArg (· ∘ Prod.swap) h, fun h => congrArg (· ∘ Prod.swap) h⟩

/-- Decode the measured physical plaquettes and return a chain on the original qubits. -/
def decodeXMatching (s : Site L → F2) : Option (Edge L → F2) :=
  (decodeMatching (s ∘ Prod.swap)).map dualChain

private theorem sum_swap (s : Site L → F2) : ∑ v, (s ∘ Prod.swap) v = ∑ v, s v :=
  Equiv.sum_comp (Equiv.prodComm (Fin L) (Fin L)) s

/-- A plaquette record is rejected exactly when its total parity is odd. -/
theorem decodeXMatching_eq_none_iff (hL : 2 ≤ L) (s : Site L → F2) :
    decodeXMatching s = none ↔ ∑ v, s v ≠ 0 := by
  simp only [decodeXMatching, Option.map_eq_none_iff, decodeMatching_eq_none_iff hL, sum_swap]

/-- Every even plaquette record has a globally minimum-weight X correction in physical labels. -/
theorem decodeXMatching_even (hL : 2 ≤ L) {s : Site L → F2} (hs : ∑ v, s v = 0) :
    ∃ c, decodeXMatching s = some c ∧ plaquetteBoundary c = s ∧
      ∀ e, plaquetteBoundary e = s → hammingNorm c ≤ hammingNorm e := by
  obtain ⟨d, hd, hb, hmin⟩ := decodeMatching_even hL ((sum_swap s).trans hs)
  refine ⟨dualChain d, by simp [decodeXMatching, hd], ?_, ?_⟩
  · funext p
    simp only [plaquetteBoundary, dualChain_dualChain]
    exact congrFun hb p.swap
  · intro e he
    simpa only [hammingNorm_dualChain] using hmin (dualChain e) (congrArg (· ∘ Prod.swap) he)

/-- Below half the period the residual X chain is a sum of physical star checks. -/
theorem decodeXMatching_corrects (hL : 2 ≤ L) (e : Edge L → F2) (hw : 2 * hammingNorm e < L) :
    ∃ c, decodeXMatching (plaquetteBoundary e) = some c ∧ e + c ∈ (toricCode L hL).C_X := by
  obtain ⟨d, hd, hr⟩ := decodeMatching_corrects hL (dualChain e) (by simpa using hw)
  refine ⟨dualChain d, ?_, ?_⟩
  · change (decodeMatching (boundary (dualChain e))).map dualChain = _
    simp [hd]
  · rw [mem_xStabilizers_iff_dual]
    change dualChain e + dualChain (dualChain d) ∈ _
    rwa [dualChain_dualChain]

end Toric
