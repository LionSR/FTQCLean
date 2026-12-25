/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.DHLV.Expansion
import FTQCLean.Classical.RobustTestability

/-!
# A decoder for the DHLV complex from a co-decoder of the dual complex

This file proves Theorem `thm:co-expansion-implies-expansion2` (Co-Decoder → Decoder) of Dinur,
Hsieh, Lin and Vidick (arXiv:2206.07750, §`sec:decoder`, subsection Decoder). The complex
`X(H_A, H_B)` of `DHLV.code` has the boundary maps `∂₂ c₂ = c₂ ᵥ* faceMat HA HB` and
`∂₁ c₁ = vertMat HA HB *ᵥ c₁`. The dual complex `X(K_A, K_B)`, with `ker H_A` spanned by the rows
of `K_A` and `ker H_B` by the rows of `K_B`, has the coboundary maps `δ⁰ c⁰ = c⁰ ᵥ* vertMat KA KB`
and `δ¹ c¹ = faceMat KA KB *ᵥ c¹`.

A *co-decoder* up to `T` takes `δ¹ c¹` and returns a cochain in `c¹ + im δ⁰`, for every `c¹` on
at most `T` edges. `DHLV.decoder` turns a co-decoder `codec` into a decoder of `X(H_A, H_B)`: it
takes `∂₁ c₁` and returns a chain in `c₁ + im ∂₂`. The construction follows Steps 1–6 of the
source.

1. At each vertex, a local pair of least weight with the given boundary (`DHLV.sLoc`).
2. On each edge, the sum of the two local pairs at its ends (`DHLV.t1H`, `DHLV.t1V`).
3. On each edge, a preimage of that sum, zero where the sum is zero (`DHLV.u2H`, `DHLV.u2V`).
4. The sum of these preimages around each face (`DHLV.syn`) is `δ¹ ĉ¹` for a cochain `ĉ¹` of the
   dual complex; the co-decoder is applied to it.
5. and 6. The output of the co-decoder corrects the preimages, and the chain is read off at the
   vertices of the copies `V₀₀`, `V₁₀` and `V₀₁` (`DHLV.decOut`).

**Correctness** (`DHLV.decoder_correct`). If `(ker H_A, ker H_B)` is `d₂`-robust, `|A|, |B| ≤ Δ`
and `(6 + 4Δ / d₂) ‖c₁‖_E ≤ T`, then `decoder (∂₁ c₁) + c₁ ∈ im ∂₂`. The constant `6 + 4Δ/d₂`
is the source's.

The source ends the construction at Step 6 and does not prove that its output is in
`c₁ + im ∂₂`. The proof here supplies this step: the output plus `c₁` is the boundary of the
array of faces read from the corrected local arrays at the vertices of `V₀₀`
(`DHLV.decOut_add`).

The running time is not formalized. The decoder makes one call of `codec`; every other value is
computed from a bounded neighbourhood of an edge or a vertex, by a search over local arrays.

## References

* I. Dinur, M.-H. Hsieh, T.-C. Lin and T. Vidick, *Good quantum LDPC codes with linear time
  decoders*, arXiv:2206.07750, Theorem `thm:co-expansion-implies-expansion2`,
  Lemma `lem:robust-testability`.
-/

open Finset Matrix

namespace DHLV

variable {G : Type*} [Group G] [DecidableEq G] {A B : GenFamily G} {ma mb : ℕ} [Fintype G]

/-! ### The construction -/

/-- A local pair at a vertex: the values on the horizontal edges, as a column array, and on the
vertical edges, as a row array. -/
abbrev LocPair (A B : GenFamily G) (ma mb : ℕ) := (Fin ma × B → F2) × (A × Fin mb → F2)

/-- The boundary of the local complex at a vertex. -/
def locBd (HA : Matrix (Fin ma) A F2) (HB : Matrix (Fin mb) B F2) (p : LocPair A B ma mb) :
    Fin ma × Fin mb → F2 :=
  TensorComplex.right HB.mulVecLin p.1 + TensorComplex.left HA.mulVecLin p.2

/-- The weight of a local pair: the number of edges at the vertex where it does not vanish. -/
def locWt (p : LocPair A B ma mb) : ℕ :=
  (LinearCode.colSupp p.1).card + (LinearCode.rowSupp p.2).card

/-- **Step 1.** A local pair of least weight whose boundary is `z` at `v`. -/
noncomputable def sLoc (HA : Matrix (Fin ma) A F2) (HB : Matrix (Fin mb) B F2)
    (z : VCheck G ma mb → F2) (v : Vx G) : LocPair A B ma mb := by
  classical
  exact if h : ∃ p, locBd HA HB p = fun q => z (v, q.1, q.2) then
    Function.argminOn locWt {p | locBd HA HB p = fun q => z (v, q.1, q.2)} h else 0

/-- **Step 2.** The sum of the local pairs at the two ends of a horizontal edge. -/
def t1H (s : Vx G → LocPair A B ma mb) (e : Bool × G × B) : Fin ma → F2 :=
  fun i => (s (e.1, false, e.2.1)).1 (i, e.2.2) + (s (e.1, true, e.2.1 * e.2.2)).1 (i, e.2.2)

/-- **Step 2.** The sum of the local pairs at the two ends of a vertical edge. -/
def t1V (s : Vx G → LocPair A B ma mb) (e : Bool × G × A) : Fin mb → F2 :=
  fun j => (s (false, e.1, e.2.1)).2 (e.2.2, j) + (s (true, e.1, e.2.2 * e.2.1)).2 (e.2.2, j)

/-- **Step 3.** A preimage under `H_A` of the sum on a horizontal edge, zero where the sum is. -/
noncomputable def u2H (HA : Matrix (Fin ma) A F2) (s : Vx G → LocPair A B ma mb)
    (e : Bool × G × B) : A → F2 := by
  classical
  exact if h : t1H s e ≠ 0 ∧ ∃ u, HA *ᵥ u = t1H s e then h.2.choose else 0

/-- **Step 3.** A preimage under `H_B` of the sum on a vertical edge, zero where the sum is. -/
noncomputable def u2V (HB : Matrix (Fin mb) B F2) (s : Vx G → LocPair A B ma mb)
    (e : Bool × G × A) : B → F2 := by
  classical
  exact if h : t1V s e ≠ 0 ∧ ∃ u, HB *ᵥ u = t1V s e then h.2.choose else 0

/-- **Step 4.** The sum of the preimages on the four edges of each face. -/
def syn (uH : Bool × G × B → A → F2) (uV : Bool × G × A → B → F2) : Face G A B → F2 :=
  fun f => uH (false, f.1, f.2.2) f.2.1 + uH (true, (f.2.1 : G) * f.1, f.2.2) f.2.1 +
    uV (false, f.1, f.2.1) f.2.2 + uV (true, f.1 * f.2.2, f.2.1) f.2.2

/-- **Step 6.** The chain read off from the local pairs at the vertices of `V₀₀`, `V₁₀` and
`V₀₁`, corrected on the edges at `V₁₁` by the arrays `τH`, `τV` on the edges at `V₀₀`. -/
def decOut (HA : Matrix (Fin ma) A F2) (HB : Matrix (Fin mb) B F2)
    (s : Vx G → LocPair A B ma mb) (τH : Bool × G × B → A → F2)
    (τV : Bool × G × A → B → F2) : Qubit G A B ma mb → F2
  | Sum.inl (false, h, b, i) => (s (false, false, h)).1 (i, b)
  | Sum.inl (true, h, b, i) =>
      (s (true, false, h)).1 (i, b) + ∑ a : A, HA i a * τV (false, (a : G)⁻¹ * h, a) b
  | Sum.inr (false, h, a, j) => (s (false, false, h)).2 (a, j)
  | Sum.inr (true, h, a, j) =>
      (s (false, true, h)).2 (a, j) + ∑ b : B, HB j b * τH (false, h * (b : G)⁻¹, b) a

/-- **The decoder** built from a co-decoder `codec` of the dual complex (Steps 1–6 of the proof of
Theorem `thm:co-expansion-implies-expansion2`). -/
noncomputable def decoder {ka kb : ℕ} (HA : Matrix (Fin ma) A F2) (HB : Matrix (Fin mb) B F2)
    (KA : Matrix (Fin ka) A F2) (KB : Matrix (Fin kb) B F2)
    (codec : (Face G A B → F2) → Qubit G A B ka kb → F2) (z : VCheck G ma mb → F2) :
    Qubit G A B ma mb → F2 :=
  let s := sLoc HA HB z
  let c1 := codec (syn (u2H HA s) (u2V HB s))
  decOut HA HB s (fun e => u2H HA s e + (fun i => c1 (Sum.inl (e.1, e.2.1, e.2.2, i))) ᵥ* KA)
    (fun e => u2V HB s e + (fun j => c1 (Sum.inr (e.1, e.2.1, e.2.2, j))) ᵥ* KB)

/-! ### Correctness of the read-off -/

/-- **Step 6 is correct.** If the arrays `τH`, `τV` are the sums of corrected local arrays at
the ends of the edges, and the local arrays have boundary `s + c₁` near each vertex, then the
read-off chain plus `c₁` is the boundary of the array of faces read at `V₀₀`. -/
theorem decOut_add {ka kb : ℕ} {HA : Matrix (Fin ma) A F2} {HB : Matrix (Fin mb) B F2}
    {KA : Matrix (Fin ka) A F2} {KB : Matrix (Fin kb) B F2} (hKA : HA * KAᵀ = 0)
    (hKB : HB * KBᵀ = 0) {x : Qubit G A B ma mb → F2} {s : Vx G → LocPair A B ma mb}
    {ρ : Vx G → A × B → F2}
    (hρA : ∀ v, TensorComplex.left HA.mulVecLin (ρ v) = (s v).1 + horiz x v)
    (hρB : ∀ v, TensorComplex.right HB.mulVecLin (ρ v) = (s v).2 + vert x v)
    (c0 : VCheck G ka kb → F2) {τH : Bool × G × B → A → F2} {τV : Bool × G × A → B → F2}
    (hτH : ∀ r h b a, τH (r, h, b) a =
      corr KA KB ρ c0 (r, false, h) (a, b) + corr KA KB ρ c0 (r, true, h * b) (a, b))
    (hτV : ∀ c h a b, τV (c, h, a) b =
      corr KA KB ρ c0 (false, c, h) (a, b) + corr KA KB ρ c0 (true, c, a * h) (a, b)) :
    decOut HA HB s τH τV + x = faceArr KA KB ρ c0 ᵥ* faceMat HA HB := by
  funext q
  rcases q with ⟨r, h, b, i⟩ | ⟨c, h, a, j⟩
  · rw [vecMul_faceMat_inl]
    simp only [faceArr]
    cases r
    · have e1 := congrFun (hρA (false, false, h)) (i, b)
      rw [← sum_HA_corr KB hKA ρ c0] at e1
      simp only [Pi.add_apply, decOut, vInv, Bool.cond_false]
      rw [e1]
      simp only [Pi.add_apply, horiz, hInv, Bool.cond_false]
    · have e1 := congrFun (hρA (true, false, h)) (i, b)
      rw [← sum_HA_corr KB hKA ρ c0] at e1
      simp only [Pi.add_apply, decOut, vInv, Bool.cond_true, hτV, mul_add,
        Finset.sum_add_distrib, mul_inv_cancel_left]
      rw [e1]
      simp only [Pi.add_apply, horiz, hInv, Bool.cond_false]
      generalize (s (true, false, h)).1 (i, b) = p
      generalize x (Sum.inl (true, h, b, i)) = t
      generalize ∑ a : A, HA i a * corr KA KB ρ c0 (false, false, (a : G)⁻¹ * h) (a, b) = R
      revert p t R; decide
  · rw [vecMul_faceMat_inr]
    simp only [faceArr]
    cases c
    · have e1 := congrFun (hρB (false, false, h)) (a, j)
      rw [← sum_HB_corr KA hKB ρ c0] at e1
      simp only [Pi.add_apply, decOut, hInv, Bool.cond_false]
      rw [e1]
      simp only [Pi.add_apply, vert, vInv, Bool.cond_false]
    · have e1 := congrFun (hρB (false, true, h)) (a, j)
      rw [← sum_HB_corr KA hKB ρ c0] at e1
      simp only [Pi.add_apply, decOut, hInv, Bool.cond_true, hτH, mul_add,
        Finset.sum_add_distrib, inv_mul_cancel_right]
      rw [e1]
      simp only [Pi.add_apply, vert, vInv, Bool.cond_false]
      generalize (s (false, true, h)).2 (a, j) = p
      generalize x (Sum.inr (true, h, a, j)) = t
      generalize ∑ b : B, HB j b * corr KA KB ρ c0 (false, false, h * (b : G)⁻¹) (a, b) = R
      revert p t R; decide

/-! ### The steps -/

theorem locBd_horiz_vert (HA : Matrix (Fin ma) A F2) (HB : Matrix (Fin mb) B F2)
    (x : Qubit G A B ma mb → F2) (v : Vx G) :
    locBd HA HB (horiz x v, vert x v) = fun q => (vertMat HA HB *ᵥ x) (v, q.1, q.2) := by
  funext ⟨i, j⟩
  rw [vertMat_mulVec_apply]
  rfl

/-- **Step 1.** The local pair has the boundary of `x` at the vertex, and weighs at most as much
as `x` near the vertex. -/
theorem sLoc_spec (HA : Matrix (Fin ma) A F2) (HB : Matrix (Fin mb) B F2)
    (x : Qubit G A B ma mb → F2) (v : Vx G) :
    locBd HA HB (sLoc HA HB (vertMat HA HB *ᵥ x) v) =
        (fun q => (vertMat HA HB *ᵥ x) (v, q.1, q.2)) ∧
      locWt (sLoc HA HB (vertMat HA HB *ᵥ x) v) ≤ locWt (horiz x v, vert x v) := by
  classical
  have hm : (horiz x v, vert x v) ∈
      {p | locBd HA HB p = fun q => (vertMat HA HB *ᵥ x) (v, q.1, q.2)} :=
    locBd_horiz_vert HA HB x v
  unfold sLoc
  split_ifs with hh
  · exact ⟨Function.argminOn_mem locWt
      {p | locBd HA HB p = fun q => (vertMat HA HB *ᵥ x) (v, q.1, q.2)} hh,
      Function.argminOn_le locWt _ hm⟩
  · exact absurd ⟨_, hm⟩ hh

omit [DecidableEq G] [Fintype G] in
/-- **Step 2.** On a horizontal edge, `H_A` maps the sum of the local arrays at the ends to the
sum of the local pairs. -/
theorem mulVec_tH_eq {HA : Matrix (Fin ma) A F2} {x : Qubit G A B ma mb → F2}
    {s : Vx G → LocPair A B ma mb} {ρ : Vx G → A × B → F2}
    (hρA : ∀ v, TensorComplex.left HA.mulVecLin (ρ v) = (s v).1 + horiz x v)
    (e : Bool × G × B) : HA *ᵥ tH ρ e = t1H s e := by
  obtain ⟨r, h, b⟩ := e
  funext i
  have h0 := congrFun (hρA (r, false, h)) (i, b)
  have h1 := congrFun (hρA (r, true, h * b)) (i, b)
  simp only [TensorComplex.left_apply, Matrix.mulVecLin_apply, Pi.add_apply, horiz] at h0 h1
  have e : tH ρ (r, h, b) =
      (fun a => ρ (r, false, h) (a, b)) + fun a => ρ (r, true, h * b) (a, b) := rfl
  rw [e, mulVec_add, Pi.add_apply, h0, h1, hInv_mul]
  simp only [t1H, hInv, Bool.cond_false]
  generalize (s (r, false, h)).1 (i, b) = p
  generalize (s (r, true, h * b)).1 (i, b) = q
  generalize x (Sum.inl (r, h, b, i)) = t
  revert p q t; decide

omit [DecidableEq G] [Fintype G] in
/-- **Step 2.** On a vertical edge, `H_B` maps the sum of the local arrays at the ends to the
sum of the local pairs. -/
theorem mulVec_tV_eq {HB : Matrix (Fin mb) B F2} {x : Qubit G A B ma mb → F2}
    {s : Vx G → LocPair A B ma mb} {ρ : Vx G → A × B → F2}
    (hρB : ∀ v, TensorComplex.right HB.mulVecLin (ρ v) = (s v).2 + vert x v)
    (e : Bool × G × A) : HB *ᵥ tV ρ e = t1V s e := by
  obtain ⟨c, h, a⟩ := e
  funext j
  have h0 := congrFun (hρB (false, c, h)) (a, j)
  have h1 := congrFun (hρB (true, c, a * h)) (a, j)
  simp only [TensorComplex.right_apply, Matrix.mulVecLin_apply, Pi.add_apply, vert] at h0 h1
  have e : tV ρ (c, h, a) =
      (fun b => ρ (false, c, h) (a, b)) + fun b => ρ (true, c, a * h) (a, b) := rfl
  rw [e, mulVec_add, Pi.add_apply, h0, h1, vInv_mul]
  simp only [t1V, vInv, Bool.cond_false]
  generalize (s (false, c, h)).2 (a, j) = p
  generalize (s (true, c, a * h)).2 (a, j) = q
  generalize x (Sum.inr (c, h, a, j)) = t
  revert p q t; decide

omit [DecidableEq G] [Fintype G] in
/-- **Step 3.** The preimage on a horizontal edge. -/
theorem u2H_spec {HA : Matrix (Fin ma) A F2} {s : Vx G → LocPair A B ma mb} {e : Bool × G × B}
    (hex : ∃ u, HA *ᵥ u = t1H s e) :
    HA *ᵥ u2H HA s e = t1H s e ∧ (t1H s e = 0 → u2H HA s e = 0) := by
  classical
  unfold u2H
  split_ifs with hh
  · exact ⟨hh.2.choose_spec, fun h => absurd h hh.1⟩
  · have h0 : t1H s e = 0 := by
      by_contra h
      exact hh ⟨h, hex⟩
    simp [h0]

omit [DecidableEq G] [Fintype G] in
/-- **Step 3.** The preimage on a vertical edge. -/
theorem u2V_spec {HB : Matrix (Fin mb) B F2} {s : Vx G → LocPair A B ma mb} {e : Bool × G × A}
    (hex : ∃ u, HB *ᵥ u = t1V s e) :
    HB *ᵥ u2V HB s e = t1V s e ∧ (t1V s e = 0 → u2V HB s e = 0) := by
  classical
  unfold u2V
  split_ifs with hh
  · exact ⟨hh.2.choose_spec, fun h => absurd h hh.1⟩
  · have h0 : t1V s e = 0 := by
      by_contra h
      exact hh ⟨h, hex⟩
    simp [h0]

/-- **Step 4.** The sum of the preimages around the faces is the coboundary of the cochain of
the dual complex whose images are the sums of the local arrays plus the preimages. -/
theorem faceMat_mulVec_dualCochain_syn {ka kb : ℕ} (KA : Matrix (Fin ka) A F2)
    (KB : Matrix (Fin kb) B F2) (ρ : Vx G → A × B → F2) {uH : Bool × G × B → A → F2}
    {uV : Bool × G × A → B → F2} {yH : Bool × G × B → Fin ka → F2}
    {yV : Bool × G × A → Fin kb → F2} (hyH : ∀ e, yH e ᵥ* KA = tH ρ e + uH e)
    (hyV : ∀ e, yV e ᵥ* KB = tV ρ e + uV e) :
    faceMat KA KB *ᵥ dualCochain yH yV = syn uH uV := by
  funext ⟨g, a, b⟩
  simp only [mulVec_apply', Fintype.sum_sum_type, Fintype.sum_prod_type, faceMat_inl,
    faceMat_inr, dualCochain, Sum.elim_inl, Sum.elim_inr, ite_mul, zero_mul, ite_and,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    mem_univ, ite_true, sum_mul_eq_vecMul, hyH, hyV, Fintype.sum_bool, Pi.add_apply]
  simp only [tH, tV, syn, vEnd, hEnd, Bool.cond_true, Bool.cond_false, mul_assoc]
  generalize ρ (false, false, g) (a, b) = p
  generalize ρ (false, true, g * b) (a, b) = q
  generalize ρ (true, false, a * g) (a, b) = r
  generalize ρ (true, true, a * (g * b)) (a, b) = t
  generalize uH (false, g, b) a = u1
  generalize uH (true, a * g, b) a = u2
  generalize uV (false, g, a) b = u3
  generalize uV (true, g * b, a) b = u4
  revert p q r t u1 u2 u3 u4; decide

end DHLV
