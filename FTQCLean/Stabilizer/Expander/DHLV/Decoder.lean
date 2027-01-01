/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Expander.DHLV.Expansion
import FTQCLean.Classical.TensorCodes.RobustTestability
import FTQCLean.Classical.LDPC.SmallSetFlip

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
(`DHLV.decOut_add`). See `docs/paper-gaps/dhlv_decoder_robust.tex`.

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

omit [Group G] [DecidableEq G] [Fintype G] in
theorem locWt_add_le (p q : LocPair A B ma mb) :
    locWt (p.1 + q.1, p.2 + q.2) ≤ locWt p + locWt q := by
  unfold locWt
  dsimp only
  have h1 := (card_le_card (LinearCode.colSupp_add_subset p.1 q.1)).trans (card_union_le _ _)
  have h2 := (card_le_card (LinearCode.rowSupp_add_subset p.2 q.2)).trans (card_union_le _ _)
  omega

omit [Group G] [DecidableEq G] [Fintype G] in
theorem fintype_card_A : Fintype.card A = A.card := by rw [← Finset.card_univ, card_univ_A]

omit [Group G] [DecidableEq G] [Fintype G] in
theorem fintype_card_B : Fintype.card B = B.card := by rw [← Finset.card_univ, card_univ_B]

/-- **Step 1, the local arrays** (with Lemma `lem:robust-testability`). At each vertex the local
pair plus `x` is a local cycle, hence the boundary of a local array of faces, which can be taken
of weight at most `(1 + Δ / d₂)` times that of the local cycle. -/
theorem exists_locArr {HA : Matrix (Fin ma) A F2} {HB : Matrix (Fin mb) B F2}
    (sA : Function.Surjective HA.mulVecLin) (sB : Function.Surjective HB.mulVecLin)
    {d₂ Δ : ℝ} (hd₂ : 0 < d₂) (hΔA : (A.card : ℝ) ≤ Δ) (hΔB : (B.card : ℝ) ≤ Δ)
    (hrob : ∀ t ∈ LinearCode.dualTensor (LinearMap.ker HA.mulVecLin) (LinearMap.ker HB.mulVecLin),
      ∃ u ∈ LinearCode.productCode (LinearMap.ker HA.mulVecLin) ⊤,
        ∃ w ∈ LinearCode.productCode ⊤ (LinearMap.ker HB.mulVecLin), t = u + w ∧
          d₂ * ((LinearCode.colSupp u).card + (LinearCode.rowSupp w).card) ≤ hammingNorm t)
    (x : Qubit G A B ma mb → F2) (v : Vx G) :
    ∃ r : A × B → F2,
      TensorComplex.left HA.mulVecLin r = (sLoc HA HB (vertMat HA HB *ᵥ x) v).1 + horiz x v ∧
      TensorComplex.right HB.mulVecLin r = (sLoc HA HB (vertMat HA HB *ᵥ x) v).2 + vert x v ∧
      ((LinearCode.colSupp r).card + (LinearCode.rowSupp r).card : ℝ) ≤
        (1 + Δ / d₂) *
          (locWt (sLoc HA HB (vertMat HA HB *ᵥ x) v) + locWt (horiz x v, vert x v)) := by
  set p := sLoc HA HB (vertMat HA HB *ᵥ x) v
  have hp := (sLoc_spec HA HB x v).1.trans (locBd_horiz_vert HA HB x v).symm
  have hbd : TensorComplex.left HA.mulVecLin (p.2 + vert x v) =
      TensorComplex.right HB.mulVecLin (p.1 + horiz x v) := by
    funext q
    have h := congrFun hp q
    simp only [locBd, Pi.add_apply] at h
    simp only [map_add, Pi.add_apply]
    exact (f2_eq_of_add h).symm
  obtain ⟨c, hc1, hc2⟩ := TensorComplex.exists_preimage sA sB hbd
  have hA' : (Fintype.card A : ℝ) ≤ Δ := by rwa [fintype_card_A]
  have hB' : (Fintype.card B : ℝ) ≤ Δ := by rwa [fintype_card_B]
  obtain ⟨r, hr1, hr2, hr3⟩ := LinearCode.exists_preimage_le hd₂ hA' hB' hrob c
  refine ⟨r, hr1.trans hc2, hr2.trans hc1, hr3.trans ?_⟩
  rw [hc2, hc1]
  have h := locWt_add_le p (horiz x v, vert x v)
  have h' : ((LinearCode.colSupp (p.1 + horiz x v)).card +
      (LinearCode.rowSupp (p.2 + vert x v)).card : ℝ) ≤ locWt p + locWt (horiz x v, vert x v) := by
    exact_mod_cast h
  have h0 : (0 : ℝ) ≤ 1 + Δ / d₂ := by
    have : (0 : ℝ) ≤ Δ := le_trans (Nat.cast_nonneg _) hΔA
    positivity
  exact mul_le_mul_of_nonneg_left h' h0

/-! ### Counting edges -/

/-- The edges at `v` in the columns `S` and the rows `R` of a local array or pair. -/
def locEdges (v : Vx G) (S : Finset B) (R : Finset A) : Finset (Edge G A B) :=
  S.image (fun b : B => Sum.inl (v.1, hInv v.2.1 v.2.2 b, b)) ∪
    R.image (fun a : A => Sum.inr (v.2.1, vInv v.1 v.2.2 a, a))

omit [Fintype G] in
theorem card_locEdges_le (v : Vx G) (S : Finset B) (R : Finset A) :
    (locEdges v S R).card ≤ S.card + R.card :=
  (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)

omit [Fintype G] in
theorem card_locEdges (v : Vx G) (S : Finset B) (R : Finset A) :
    (locEdges v S R).card = S.card + R.card := by
  have i1 : Function.Injective
      (fun b : B => (Sum.inl (v.1, hInv v.2.1 v.2.2 b, b) : Edge G A B)) := fun b b' h => by
    simp only [Sum.inl.injEq, Prod.mk.injEq] at h
    exact h.2.2
  have i2 : Function.Injective
      (fun a : A => (Sum.inr (v.2.1, vInv v.1 v.2.2 a, a) : Edge G A B)) := fun a a' h => by
    simp only [Sum.inr.injEq, Prod.mk.injEq] at h
    exact h.2.2
  have hd : Disjoint (S.image fun b : B => (Sum.inl (v.1, hInv v.2.1 v.2.2 b, b) : Edge G A B))
      (R.image fun a : A => (Sum.inr (v.2.1, vInv v.1 v.2.2 a, a) : Edge G A B)) := by
    rw [disjoint_left]
    intro E h1 h2
    simp only [mem_image] at h1 h2
    obtain ⟨b, -, rfl⟩ := h1
    obtain ⟨a, -, h⟩ := h2
    exact Sum.inr_ne_inl h
  rw [locEdges, card_union_of_disjoint hd, card_image_of_injective _ i1,
    card_image_of_injective _ i2]

omit [Fintype G] in
theorem mem_edgeEnds_of_mem_locEdges {v : Vx G} {S : Finset B} {R : Finset A} {E : Edge G A B}
    (h : E ∈ locEdges v S R) : v ∈ edgeEnds E := by
  obtain ⟨r, c, g⟩ := v
  simp only [locEdges, mem_union, mem_image] at h
  rcases h with ⟨b, -, rfl⟩ | ⟨a, -, rfl⟩ <;> cases r <;> cases c <;>
    simp [edgeEnds, hInv, vInv]

theorem locEdges_subset_edgeSupp (x : Qubit G A B ma mb → F2) (v : Vx G) :
    locEdges v (LinearCode.colSupp (horiz x v)) (LinearCode.rowSupp (vert x v)) ⊆ edgeSupp x := by
  intro E hE
  simp only [locEdges, mem_union, mem_image] at hE
  rcases hE with ⟨b, hb, rfl⟩ | ⟨a, ha, rfl⟩
  · simp only [LinearCode.colSupp, mem_filter, mem_univ, true_and] at hb
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hb
    exact mem_edgeSupp (p := Sum.inl (v.1, hInv v.2.1 v.2.2 b, b, i)) hi
  · simp only [LinearCode.rowSupp, mem_filter, mem_univ, true_and] at ha
    obtain ⟨j, hj⟩ := Function.ne_iff.1 ha
    exact mem_edgeSupp (p := Sum.inr (v.2.1, vInv v.1 v.2.2 a, a, j)) hj

/-- The weights of `x` near the vertices sum to at most twice the number of edges of `x`. -/
theorem sum_locWt_le (x : Qubit G A B ma mb → F2) :
    ∑ v, locWt (horiz x v, vert x v) ≤ 2 * (edgeSupp x).card := by
  classical
  have h1 : ∀ v, locWt (horiz x v, vert x v) ≤
      ((edgeSupp x).filter fun E => v ∈ edgeEnds E).card := fun v => by
    rw [locWt, ← card_locEdges]
    refine card_le_card fun E hE => mem_filter.2 ⟨locEdges_subset_edgeSupp x v hE, ?_⟩
    exact mem_edgeEnds_of_mem_locEdges hE
  refine (sum_le_sum fun v _ => h1 v).trans ?_
  simp only [card_filter]
  rw [Finset.sum_comm, mul_comm, ← smul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun E _ => ?_
  rw [Finset.sum_boole]
  simpa using card_edgeEnds_le E

omit [Group G] [DecidableEq G] [Fintype G] in
theorem mem_colSupp_of_ne {ι : Type*} [Fintype ι] {X : ι × B → F2} {i : ι} {b : B}
    (h : X (i, b) ≠ 0) : b ∈ LinearCode.colSupp X := by
  simp only [LinearCode.colSupp, mem_filter, mem_univ, true_and]
  exact fun h0 => h (congrFun h0 i)

omit [Group G] [DecidableEq G] [Fintype G] in
theorem mem_rowSupp_of_ne {κ : Type*} [Fintype κ] {X : A × κ → F2} {a : A} {j : κ}
    (h : X (a, j) ≠ 0) : a ∈ LinearCode.rowSupp X := by
  simp only [LinearCode.rowSupp, mem_filter, mem_univ, true_and]
  exact fun h0 => h (congrFun h0 j)

omit [Group G] [DecidableEq G] [Fintype G] in
theorem ne_or_ne_of_add_ne {p q : F2} (h : p + q ≠ 0) : p ≠ 0 ∨ q ≠ 0 := by
  by_contra h'
  simp only [not_or, not_not] at h'
  exact h (by rw [h'.1, h'.2, add_zero])

/-- **Step 4, the support.** The cochain of the dual complex is nonzero only on edges where a
local array or a local pair at an end does not vanish. -/
theorem edgeSupp_dualCochain_subset {ka kb : ℕ} {ρ : Vx G → A × B → F2}
    {s : Vx G → LocPair A B ma mb} {uH : Bool × G × B → A → F2} {uV : Bool × G × A → B → F2}
    {yH : Bool × G × B → Fin ka → F2} {yV : Bool × G × A → Fin kb → F2}
    (hyH0 : ∀ e, tH ρ e + uH e = 0 → yH e = 0) (hyV0 : ∀ e, tV ρ e + uV e = 0 → yV e = 0)
    (huH0 : ∀ e, t1H s e = 0 → uH e = 0) (huV0 : ∀ e, t1V s e = 0 → uV e = 0) :
    edgeSupp (dualCochain yH yV) ⊆
      univ.biUnion (fun v => locEdges v (LinearCode.colSupp (ρ v)) (LinearCode.rowSupp (ρ v))) ∪
        univ.biUnion
          (fun v => locEdges v (LinearCode.colSupp (s v).1) (LinearCode.rowSupp (s v).2)) := by
  intro E hE
  obtain ⟨p, hp, rfl⟩ := mem_image.1 hE
  have hp := (mem_filter.1 hp).2
  rcases p with ⟨r, h, b, k⟩ | ⟨c, h, a, k⟩
  · have hy : yH (r, h, b) ≠ 0 := fun h0 => hp (by simp [dualCochain, h0])
    have hne : tH ρ (r, h, b) + uH (r, h, b) ≠ 0 := fun h0 => hy (hyH0 _ h0)
    by_cases ht : tH ρ (r, h, b) = 0
    · rw [ht, zero_add] at hne
      have h1 : t1H s (r, h, b) ≠ 0 := fun h0 => hne (huH0 _ h0)
      obtain ⟨i, hi⟩ := Function.ne_iff.1 h1
      refine mem_union_right _ (mem_biUnion.2 ?_)
      rcases ne_or_ne_of_add_ne hi with h2 | h2
      · exact ⟨(r, false, h), mem_univ _, mem_union_left _
          (mem_image.2 ⟨b, mem_colSupp_of_ne h2, by simp [edgeOf, hInv]⟩)⟩
      · exact ⟨(r, true, h * b), mem_univ _, mem_union_left _
          (mem_image.2 ⟨b, mem_colSupp_of_ne h2, by simp [edgeOf, hInv]⟩)⟩
    · obtain ⟨a, ha⟩ := Function.ne_iff.1 ht
      refine mem_union_left _ (mem_biUnion.2 ?_)
      rcases ne_or_ne_of_add_ne ha with h2 | h2
      · exact ⟨(r, false, h), mem_univ _, mem_union_left _
          (mem_image.2 ⟨b, mem_colSupp_of_ne h2, by simp [edgeOf, hInv]⟩)⟩
      · exact ⟨(r, true, h * b), mem_univ _, mem_union_left _
          (mem_image.2 ⟨b, mem_colSupp_of_ne h2, by simp [edgeOf, hInv]⟩)⟩
  · have hy : yV (c, h, a) ≠ 0 := fun h0 => hp (by simp [dualCochain, h0])
    have hne : tV ρ (c, h, a) + uV (c, h, a) ≠ 0 := fun h0 => hy (hyV0 _ h0)
    by_cases ht : tV ρ (c, h, a) = 0
    · rw [ht, zero_add] at hne
      have h1 : t1V s (c, h, a) ≠ 0 := fun h0 => hne (huV0 _ h0)
      obtain ⟨j, hj⟩ := Function.ne_iff.1 h1
      refine mem_union_right _ (mem_biUnion.2 ?_)
      rcases ne_or_ne_of_add_ne hj with h2 | h2
      · exact ⟨(false, c, h), mem_univ _, mem_union_right _
          (mem_image.2 ⟨a, mem_rowSupp_of_ne h2, by simp [edgeOf, vInv]⟩)⟩
      · exact ⟨(true, c, a * h), mem_univ _, mem_union_right _
          (mem_image.2 ⟨a, mem_rowSupp_of_ne h2, by simp [edgeOf, vInv]⟩)⟩
    · obtain ⟨b, hb⟩ := Function.ne_iff.1 ht
      refine mem_union_left _ (mem_biUnion.2 ?_)
      rcases ne_or_ne_of_add_ne hb with h2 | h2
      · exact ⟨(false, c, h), mem_univ _, mem_union_right _
          (mem_image.2 ⟨a, mem_rowSupp_of_ne h2, by simp [edgeOf, vInv]⟩)⟩
      · exact ⟨(true, c, a * h), mem_univ _, mem_union_right _
          (mem_image.2 ⟨a, mem_rowSupp_of_ne h2, by simp [edgeOf, vInv]⟩)⟩

/-! ### The theorem -/

/-- **Co-Decoder → Decoder** (Dinur, Hsieh, Lin and Vidick, Theorem
`thm:co-expansion-implies-expansion2`). Let `ker H_A` and `ker H_B` be spanned by the rows of
`K_A` and `K_B`, let `(ker H_A, ker H_B)` be `d₂`-robust, and let `|A|, |B| ≤ Δ`. If `codec` is a
co-decoder of the dual complex up to `T` edges (it maps `δ¹ c¹` into `c¹ + im δ⁰` whenever
`‖c¹‖_E ≤ T`), then `DHLV.decoder` maps `∂₁ c₁` into `c₁ + im ∂₂` whenever
`(6 + 4Δ / d₂) ‖c₁‖_E ≤ T`.

The source states the robustness for the pair `(C_A^⊥, C_B^⊥)` of its codes; its proof
(Lemma `lem:robust-testability`) uses it for the kernels of the maps `H_A`, `H_B` of the complex,
which is the hypothesis here (`docs/paper-gaps/dhlv_decoder_robust.tex`). -/
theorem decoder_correct {ka kb : ℕ} {HA : Matrix (Fin ma) A F2} {HB : Matrix (Fin mb) B F2}
    {KA : Matrix (Fin ka) A F2} {KB : Matrix (Fin kb) B F2}
    (hA : LinearIndependent F2 HA.row) (hB : LinearIndependent F2 HB.row)
    (hKA : HA * KAᵀ = 0) (hKB : HB * KBᵀ = 0)
    (hkerA : ∀ y : A → F2, HA *ᵥ y = 0 → ∃ z, z ᵥ* KA = y)
    (hkerB : ∀ y : B → F2, HB *ᵥ y = 0 → ∃ z, z ᵥ* KB = y)
    {d₂ Δ : ℝ} (hd₂ : 0 < d₂) (hΔA : (A.card : ℝ) ≤ Δ) (hΔB : (B.card : ℝ) ≤ Δ)
    (hrob : ∀ t ∈ LinearCode.dualTensor (LinearMap.ker HA.mulVecLin) (LinearMap.ker HB.mulVecLin),
      ∃ u ∈ LinearCode.productCode (LinearMap.ker HA.mulVecLin) ⊤,
        ∃ w ∈ LinearCode.productCode ⊤ (LinearMap.ker HB.mulVecLin), t = u + w ∧
          d₂ * ((LinearCode.colSupp u).card + (LinearCode.rowSupp w).card) ≤ hammingNorm t)
    {codec : (Face G A B → F2) → Qubit G A B ka kb → F2} {T : ℝ}
    (hcodec : ∀ c : Qubit G A B ka kb → F2, ((edgeSupp c).card : ℝ) ≤ T →
      ∃ c0 : VCheck G ka kb → F2, codec (faceMat KA KB *ᵥ c) = c + c0 ᵥ* vertMat KA KB)
    {x : Qubit G A B ma mb → F2} (hx : (6 + 4 * Δ / d₂) * (edgeSupp x).card ≤ T) :
    ∃ c2 : Face G A B → F2,
      decoder HA HB KA KB codec (vertMat HA HB *ᵥ x) + x = c2 ᵥ* faceMat HA HB := by
  have sA : Function.Surjective HA.mulVecLin := fun y => by
    simpa using hA.mulVec_surjective y
  have sB : Function.Surjective HB.mulVecLin := fun y => by
    simpa using hB.mulVec_surjective y
  set s := sLoc HA HB (vertMat HA HB *ᵥ x) with hs
  choose ρ hρA hρB hρW using exists_locArr sA sB hd₂ hΔA hΔB hrob x
  simp only [← hs] at hρA hρB hρW
  have hsW0 : ∀ v, locWt (s v) ≤ locWt (horiz x v, vert x v) := fun v => (sLoc_spec HA HB x v).2
  clear_value s
  have huH : ∀ e, HA *ᵥ u2H HA s e = t1H s e ∧ (t1H s e = 0 → u2H HA s e = 0) := fun e =>
    u2H_spec ⟨_, mulVec_tH_eq hρA e⟩
  have huV : ∀ e, HB *ᵥ u2V HB s e = t1V s e ∧ (t1V s e = 0 → u2V HB s e = 0) := fun e =>
    u2V_spec ⟨_, mulVec_tV_eq hρB e⟩
  have exA : ∀ e, ∃ y, y ᵥ* KA = tH ρ e + u2H HA s e ∧ (tH ρ e + u2H HA s e = 0 → y = 0) :=
    fun e => by
      by_cases h0 : tH ρ e + u2H HA s e = 0
      · exact ⟨0, by rw [zero_vecMul, h0], fun _ => rfl⟩
      · obtain ⟨y, hy⟩ := hkerA (tH ρ e + u2H HA s e) (by
          rw [mulVec_add, mulVec_tH_eq hρA e, (huH e).1]
          funext i
          rw [Pi.add_apply, Pi.zero_apply]
          exact CharTwo.add_self_eq_zero _)
        exact ⟨y, hy, fun h => absurd h h0⟩
  have exB : ∀ e, ∃ y, y ᵥ* KB = tV ρ e + u2V HB s e ∧ (tV ρ e + u2V HB s e = 0 → y = 0) :=
    fun e => by
      by_cases h0 : tV ρ e + u2V HB s e = 0
      · exact ⟨0, by rw [zero_vecMul, h0], fun _ => rfl⟩
      · obtain ⟨y, hy⟩ := hkerB (tV ρ e + u2V HB s e) (by
          rw [mulVec_add, mulVec_tV_eq hρB e, (huV e).1]
          funext j
          rw [Pi.add_apply, Pi.zero_apply]
          exact CharTwo.add_self_eq_zero _)
        exact ⟨y, hy, fun h => absurd h h0⟩
  choose yH hyH hyH0 using exA
  choose yV hyV hyV0 using exB
  have hsyn := faceMat_mulVec_dualCochain_syn KA KB ρ hyH hyV
  -- the weight of the cochain of the dual complex
  have hsub := edgeSupp_dualCochain_subset hyH0 hyV0 (fun e => (huH e).2) (fun e => (huV e).2)
  have hcard : (edgeSupp (dualCochain yH yV)).card ≤
      ∑ v, ((LinearCode.colSupp (ρ v)).card + (LinearCode.rowSupp (ρ v)).card) +
        ∑ v, locWt (s v) :=
    (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add
      (card_biUnion_le.trans (sum_le_sum fun v _ => card_locEdges_le _ _ _))
      (card_biUnion_le.trans (sum_le_sum fun v _ => card_locEdges_le _ _ _))))
  have hcard' : ((edgeSupp (dualCochain yH yV)).card : ℝ) ≤
      ∑ v, (((LinearCode.colSupp (ρ v)).card + (LinearCode.rowSupp (ρ v)).card : ℕ) : ℝ) +
        ∑ v, (locWt (s v) : ℝ) := by
    exact_mod_cast hcard
  have hsW : ∑ v, (locWt (s v) : ℝ) ≤ ∑ v, (locWt (horiz x v, vert x v) : ℝ) := by
    have := sum_le_sum fun v (_ : v ∈ (univ : Finset (Vx G))) => hsW0 v
    exact_mod_cast this
  have hWx : ∑ v, (locWt (horiz x v, vert x v) : ℝ) ≤ 2 * (edgeSupp x).card := by
    exact_mod_cast sum_locWt_le x
  have hρs : ∑ v, (((LinearCode.colSupp (ρ v)).card + (LinearCode.rowSupp (ρ v)).card : ℕ) : ℝ) ≤
      (1 + Δ / d₂) * (∑ v, (locWt (s v) : ℝ) + ∑ v, (locWt (horiz x v, vert x v) : ℝ)) := by
    rw [← sum_add_distrib, mul_sum]
    refine sum_le_sum fun v _ => ?_
    push_cast
    exact hρW v
  have hk : 0 ≤ Δ / d₂ := div_nonneg (le_trans (Nat.cast_nonneg _) hΔA) hd₂.le
  set S := ∑ v, (locWt (s v) : ℝ)
  set W := ∑ v, (locWt (horiz x v, vert x v) : ℝ)
  set k := Δ / d₂
  have h4 : 4 * Δ / d₂ = 4 * k := by rw [mul_div_assoc]
  have hSW : (1 + k) * (S + W) ≤ (1 + k) * (4 * (edgeSupp x).card) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hW : ((edgeSupp (dualCochain yH yV)).card : ℝ) ≤ T := by
    rw [h4] at hx
    nlinarith
  obtain ⟨c0, hc0⟩ := hcodec _ hW
  rw [hsyn] at hc0
  refine ⟨faceArr KA KB ρ c0, ?_⟩
  simp only [decoder]
  rw [← hs, hc0]
  refine decOut_add hKA hKB hρA hρB c0 (fun r h b a => ?_) (fun c h a b => ?_)
  · have e : (fun i => dualCochain yH yV (Sum.inl (r, h, b, i)) +
        (c0 ᵥ* vertMat KA KB) (Sum.inl (r, h, b, i))) =
        yH (r, h, b) + fun i => (c0 ᵥ* vertMat KA KB) (Sum.inl (r, h, b, i)) := rfl
    simp only [Pi.add_apply]
    rw [e, add_vecMul, Pi.add_apply, hyH, vecMul_coboundary_inl]
    simp only [corr, tH, Pi.add_apply]
    generalize u2H HA s (r, h, b) a = p
    generalize ρ (r, false, h) (a, b) = q
    generalize ρ (r, true, h * b) (a, b) = q'
    generalize wLoc KA KB c0 (r, false, h) (a, b) = w
    generalize wLoc KA KB c0 (r, true, h * b) (a, b) = w'
    revert p q q' w w'; decide
  · have e : (fun j => dualCochain yH yV (Sum.inr (c, h, a, j)) +
        (c0 ᵥ* vertMat KA KB) (Sum.inr (c, h, a, j))) =
        yV (c, h, a) + fun j => (c0 ᵥ* vertMat KA KB) (Sum.inr (c, h, a, j)) := rfl
    simp only [Pi.add_apply]
    rw [e, add_vecMul, Pi.add_apply, hyV, vecMul_coboundary_inr]
    simp only [corr, tV, Pi.add_apply]
    generalize u2V HB s (c, h, a) b = p
    generalize ρ (false, c, h) (a, b) = q
    generalize ρ (true, c, a * h) (a, b) = q'
    generalize wLoc KA KB c0 (false, c, h) (a, b) = w
    generalize wLoc KA KB c0 (true, c, a * h) (a, b) = w'
    revert p q q' w w'; decide

/-! ### With the small-set-flip co-decoder -/

omit [Group G] in
/-- A cochain weighs at most `max k l` times its number of edges. -/
theorem hammingNorm_le_mul_edgeSupp {k l : ℕ} (c : Qubit G A B k l → F2) :
    hammingNorm c ≤ max k l * (edgeSupp c).card := by
  classical
  refine card_le_mul_card_image _ _ fun E _ => ?_
  rcases E with ⟨s, h, b⟩ | ⟨s, h, a⟩
  · refine (card_le_card (t := univ.image fun i : Fin k => (Sum.inl (s, h, b, i) :
        Qubit G A B k l)) ?_).trans (card_image_le.trans (by simp))
    intro p hp
    simp only [mem_filter] at hp
    rcases p with ⟨s', h', b', i⟩ | ⟨s', h', a', j⟩
    · simp only [edgeOf, Sum.inl.injEq, Prod.mk.injEq] at hp
      obtain ⟨-, rfl, rfl, rfl⟩ := hp
      exact mem_image.2 ⟨i, mem_univ _, rfl⟩
    · simp [edgeOf] at hp
  · refine (card_le_card (t := univ.image fun j : Fin l => (Sum.inr (s, h, a, j) :
        Qubit G A B k l)) ?_).trans (card_image_le.trans (by simp))
    intro p hp
    simp only [mem_filter] at hp
    rcases p with ⟨s', h', b', i⟩ | ⟨s', h', a', j⟩
    · simp [edgeOf] at hp
    · simp only [edgeOf, Sum.inr.injEq, Prod.mk.injEq] at hp
      obtain ⟨-, rfl, rfl, rfl⟩ := hp
      exact mem_image.2 ⟨j, mem_univ _, rfl⟩

/-- The co-decoder given by a run of the small-set-flip decoder for the face checks of the dual
complex: the correction of a stopped state reachable from the syndrome. -/
noncomputable def ssfCodec {ka kb : ℕ} {ι : Type*} [Finite ι] (KA : Matrix (Fin ka) A F2)
    (KB : Matrix (Fin kb) B F2) (S : ι → Finset (Qubit G A B ka kb)) (σ : Face G A B → F2) :
    Qubit G A B ka kb → F2 :=
  (SmallSetFlip.exists_terminal (faceMat KA KB) S (σ, 0)).choose.2

/-- **Co-Decoder → Decoder with the small-set-flip co-decoder.** If every stopped run of the
small-set-flip decoder for the face checks of the dual complex corrects every cochain `c` with
`|c| ≤ T'` up to a coboundary, then the decoder built from it corrects every chain `x` with
`max k_a k_b (6 + 4Δ / d₂) ‖x‖_E ≤ T'`. The other hypotheses are those of
`DHLV.decoder_correct`. The factor `max k_a k_b` converts the radius of `DHLV.decoder_correct`,
counted in edges, to the weight in bits of the small-set-flip decoder: an edge carries at most
`max k_a k_b` bits (`DHLV.hammingNorm_le_mul_edgeSupp`). -/
theorem decoder_correct_ssf {ka kb : ℕ} {ι : Type*} [Finite ι] {HA : Matrix (Fin ma) A F2}
    {HB : Matrix (Fin mb) B F2} {KA : Matrix (Fin ka) A F2} {KB : Matrix (Fin kb) B F2}
    (hA : LinearIndependent F2 HA.row) (hB : LinearIndependent F2 HB.row)
    (hKA : HA * KAᵀ = 0) (hKB : HB * KBᵀ = 0)
    (hkerA : ∀ y : A → F2, HA *ᵥ y = 0 → ∃ z, z ᵥ* KA = y)
    (hkerB : ∀ y : B → F2, HB *ᵥ y = 0 → ∃ z, z ᵥ* KB = y)
    {d₂ Δ : ℝ} (hd₂ : 0 < d₂) (hΔA : (A.card : ℝ) ≤ Δ) (hΔB : (B.card : ℝ) ≤ Δ)
    (hrob : ∀ t ∈ LinearCode.dualTensor (LinearMap.ker HA.mulVecLin) (LinearMap.ker HB.mulVecLin),
      ∃ u ∈ LinearCode.productCode (LinearMap.ker HA.mulVecLin) ⊤,
        ∃ w ∈ LinearCode.productCode ⊤ (LinearMap.ker HB.mulVecLin), t = u + w ∧
          d₂ * ((LinearCode.colSupp u).card + (LinearCode.rowSupp w).card) ≤ hammingNorm t)
    {S : ι → Finset (Qubit G A B ka kb)} {T' : ℝ}
    (hssf : ∀ c : Qubit G A B ka kb → F2, (hammingNorm c : ℝ) ≤ T' →
      ∀ s, Relation.ReflTransGen (SmallSetFlip.Step (faceMat KA KB) S) (faceMat KA KB *ᵥ c, 0) s →
        SmallSetFlip.Terminal (faceMat KA KB) S s →
          c + s.2 ∈ LinearCode.ofGenerator (vertMat KA KB))
    {x : Qubit G A B ma mb → F2}
    (hx : (max ka kb : ℝ) * ((6 + 4 * Δ / d₂) * (edgeSupp x).card) ≤ T') :
    ∃ c2 : Face G A B → F2,
      decoder HA HB KA KB (ssfCodec KA KB S) (vertMat HA HB *ᵥ x) + x = c2 ᵥ* faceMat HA HB := by
  refine decoder_correct hA hB hKA hKB hkerA hkerB hd₂ hΔA hΔB hrob (T := (6 + 4 * Δ / d₂) *
    (edgeSupp x).card) (fun c hc => ?_) le_rfl
  set t := SmallSetFlip.exists_terminal (faceMat KA KB) S (faceMat KA KB *ᵥ c, 0)
  have hw : (hammingNorm c : ℝ) ≤ T' := by
    have h1 : (hammingNorm c : ℝ) ≤ ((max ka kb : ℕ) : ℝ) * (edgeSupp c).card := by
      exact_mod_cast hammingNorm_le_mul_edgeSupp c
    have h2 : ((max ka kb : ℕ) : ℝ) * (edgeSupp c).card ≤
        ((max ka kb : ℕ) : ℝ) * ((6 + 4 * Δ / d₂) * (edgeSupp x).card) :=
      mul_le_mul_of_nonneg_left hc (by positivity)
    rw [Nat.cast_max] at h1 h2
    linarith
  have hmem := hssf c hw _ t.choose_spec.1 t.choose_spec.2
  obtain ⟨c0, hc0⟩ := LinearCode.mem_ofGenerator.1 hmem
  refine ⟨c0, ?_⟩
  change t.choose.2 = c + c0 ᵥ* vertMat KA KB
  rw [hc0, ← add_assoc]
  funext q
  rw [Pi.add_apply, Pi.add_apply, CharTwo.add_self_eq_zero, zero_add]

end DHLV
