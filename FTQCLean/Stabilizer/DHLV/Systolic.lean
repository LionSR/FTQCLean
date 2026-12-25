/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.DHLV.Complex
import FTQCLean.ForMathlib.LinearAlgebra.TensorComplexExact

/-!
# Systolic distance from the co-systolic distance of the dual complex

Let `X = X(C_A, C_B)` be the complex of Dinur, Hsieh, Lin and Vidick (arXiv:2206.07750,
Section 4.1) with `C_A = ker H_A`, `C_B = ker H_B`, and `X^⊥ = X(C_A^⊥, C_B^⊥)` the complex of
matrices `K_A`, `K_B` whose rows span `C_A`, `C_B`. The first statement of Theorem
`thm:co-expansion-implies-expansion` says that the co-systolic distance of `X^⊥` gives the
systolic distance of `X`, that is the `X`-distance of the code of `X`
(`DHLV.xDistGE_code_of_zDistGE_dual`; `DHLV.mem_ofGenerator_of_edgeSupp` counts edges). We prove
it with a weaker constant; the second statement is in `FTQCLean.Stabilizer.DHLV.Expansion`.

The proof follows the source. Let `x` be a cycle of `X`.

1. At each vertex `v`, `x` near `v` is a cycle of the local complex
   `K^{A × B} → K^{A × m_b} ⊕ K^{m_a × B} → K^{m_a × m_b}` (`DHLV.vertMat_mulVec_apply`).
   This complex is exact, so `x` near `v` is the boundary of a local array `σ_v` of faces
   (`DHLV.exists_local`). We take `σ_v = 0` where `x` vanishes near `v`.
2. On each edge the two local arrays at its ends differ by a word of `C_A` or `C_B`
   (`DHLV.mulVec_tH`, `DHLV.mulVec_tV`). Its coordinates in the rows of `K_A`, `K_B` form a
   cocycle of `X^⊥` (`DHLV.faceMat_mulVec_dualCochain`), of weight at most
   `2 (|B| k_a + |A| k_b)` times that of `x` (`DHLV.hammingNorm_le_of_isNear`), and on at most
   `2 (|A| + |B|)` times as many edges (`DHLV.card_edgeSupp_le_of_isNear`).
3. If this cocycle is a coboundary `δ⁰ c⁰`, then `c⁰` gives tensor codewords `w_v` at the
   vertices, and the arrays `σ_v + w_v` agree on every face (`DHLV.tH_eq_wLoc`,
   `DHLV.tV_eq_wLoc`). Their common value is an array of faces whose boundary is `x`
   (`DHLV.mem_ofGenerator_of_dual`). Steps 1 to 3 are `DHLV.exists_dual_of_cycle`.

The source chooses the local arrays so that they vanish on every edge where `x` vanishes, and
gets the weight bound `‖t₂‖ ≤ ‖c₁‖`. That choice is not possible in general; see
`docs/paper-gaps/dhlv_systolic_step1.tex`.
-/

open Finset Matrix

namespace DHLV

variable {G : Type*} [Group G] [DecidableEq G] {A B : GenFamily G} {ma mb : ℕ}

/-! ### Local coordinates at a vertex -/

/-- The other end of a horizontal edge: `hEnd c (hInv c h b) b = h`. -/
def hInv (c : Bool) (h b : G) : G := cond c (h * b⁻¹) h

/-- The other end of a vertical edge: `vEnd r (vInv r h a) a = h`. -/
def vInv (r : Bool) (h a : G) : G := cond r (a⁻¹ * h) h

omit [DecidableEq G] in
@[simp] theorem hEnd_hInv (c : Bool) (h b : G) : hEnd c (hInv c h b) b = h := by
  cases c <;> simp [hEnd, hInv]

omit [DecidableEq G] in
@[simp] theorem vEnd_vInv (r : Bool) (h a : G) : vEnd r (vInv r h a) a = h := by
  cases r <;> simp [vEnd, vInv]

omit [DecidableEq G] in
theorem hEnd_eq_iff {c : Bool} {h h' b : G} : hEnd c h' b = h ↔ h' = hInv c h b := by
  cases c <;> simp [hEnd, hInv, eq_mul_inv_iff_mul_eq]

omit [DecidableEq G] in
theorem vEnd_eq_iff {r : Bool} {h h' a : G} : vEnd r h' a = h ↔ h' = vInv r h a := by
  cases r <;> simp [vEnd, vInv, eq_inv_mul_iff_mul_eq]

/-- The vertices: `(r, c, h)` is `h` in the copy `V_{rc}`. -/
abbrev Vx (G : Type*) := Bool × Bool × G

/-- The horizontal edges at `v`, as a column array: `(i, b) ↦ x (r, hInv c h b, b, i)`. -/
def horiz (x : Qubit G A B ma mb → F2) (v : Vx G) : Fin ma × B → F2 :=
  fun p => x (Sum.inl (v.1, hInv v.2.1 v.2.2 p.2, p.2, p.1))

/-- The vertical edges at `v`, as a row array: `(a, j) ↦ x (c, vInv r h a, a, j)`. -/
def vert (x : Qubit G A B ma mb → F2) (v : Vx G) : A × Fin mb → F2 :=
  fun p => x (Sum.inr (v.2.1, vInv v.1 v.2.2 p.1, p.1, p.2))

omit [Group G] [DecidableEq G] in
theorem mulVec_apply' {ι κ : Type*} [Fintype κ] (M : Matrix ι κ F2) (v : κ → F2) (i : ι) :
    (M *ᵥ v) i = ∑ k, M i k * v k := rfl

theorem vertMat_inl (HA : Matrix (Fin ma) A F2) (HB : Matrix (Fin mb) B F2) (r c : Bool)
    (h : G) (i : Fin ma) (j : Fin mb) (s : Bool) (h' : G) (b : B) (i' : Fin ma) :
    vertMat HA HB ((r, c, h), i, j) (Sum.inl (s, h', b, i')) =
      if s = r ∧ hEnd c h' b = h ∧ i' = i then HB j b else 0 := rfl

theorem vertMat_inr (HA : Matrix (Fin ma) A F2) (HB : Matrix (Fin mb) B F2) (r c : Bool)
    (h : G) (i : Fin ma) (j : Fin mb) (s : Bool) (h' : G) (a : A) (j' : Fin mb) :
    vertMat HA HB ((r, c, h), i, j) (Sum.inr (s, h', a, j')) =
      if s = c ∧ vEnd r h' a = h ∧ j' = j then HA i a else 0 := rfl

variable [Fintype G]

/-- The vertex checks at `v` are the boundary of the local complex. -/
theorem vertMat_mulVec_apply (HA : Matrix (Fin ma) A F2) (HB : Matrix (Fin mb) B F2)
    (x : Qubit G A B ma mb → F2) (v : Vx G) (i : Fin ma) (j : Fin mb) :
    (vertMat HA HB *ᵥ x) (v, i, j) =
      TensorComplex.right HB.mulVecLin (horiz x v) (i, j) +
        TensorComplex.left HA.mulVecLin (vert x v) (i, j) := by
  obtain ⟨r, c, h⟩ := v
  simp only [mulVec_apply', Fintype.sum_sum_type, Fintype.sum_prod_type, vertMat_inl,
    vertMat_inr, TensorComplex.right_apply, TensorComplex.left_apply, Matrix.mulVecLin_apply, horiz,
    vert]
  congr 1
  · simp only [ite_mul, zero_mul, ite_and, hEnd_eq_iff]
    simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', mem_univ,
      ite_true]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', mem_univ, ite_true]
  · simp only [ite_mul, zero_mul, ite_and, vEnd_eq_iff]
    simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', mem_univ,
      ite_true]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', mem_univ, ite_true]

omit [Group G] [DecidableEq G] [Fintype G] in
theorem f2_add_eq_zero_iff {a b : F2} : a + b = 0 ↔ a = b := by
  constructor
  · intro h
    calc a = a + (b + b) := by rw [CharTwo.add_self_eq_zero, add_zero]
      _ = (a + b) + b := by rw [add_assoc]
      _ = b := by rw [h, zero_add]
  · rintro rfl
    exact CharTwo.add_self_eq_zero a

/-- **Local exactness at a vertex.** If `x` is a cycle, each vertex has a local array of faces
whose boundary is `x` near the vertex, and which is zero where `x` vanishes near the vertex. -/
theorem exists_local {HA : Matrix (Fin ma) A F2} {HB : Matrix (Fin mb) B F2}
    (hA : Function.Surjective HA.mulVecLin) (hB : Function.Surjective HB.mulVecLin)
    {x : Qubit G A B ma mb → F2} (hx : vertMat HA HB *ᵥ x = 0) (v : Vx G) :
    ∃ s : A × B → F2, TensorComplex.right HB.mulVecLin s = vert x v ∧
      TensorComplex.left HA.mulVecLin s = horiz x v ∧
        (vert x v = 0 → horiz x v = 0 → s = 0) := by
  by_cases h0 : vert x v = 0 ∧ horiz x v = 0
  · exact ⟨0, by rw [map_zero, h0.1], by rw [map_zero, h0.2], fun _ _ => rfl⟩
  have h : TensorComplex.left HA.mulVecLin (vert x v) =
      TensorComplex.right HB.mulVecLin (horiz x v) := by
    funext ⟨i, j⟩
    have := congrFun hx (v, i, j)
    rw [vertMat_mulVec_apply, Pi.zero_apply, add_comm, f2_add_eq_zero_iff] at this
    exact this
  obtain ⟨c, hc1, hc2⟩ := TensorComplex.exists_preimage hA hB h
  exact ⟨c, hc1, hc2, fun h1 h2 => absurd ⟨h1, h2⟩ h0⟩

/-! ### The differences along the edges -/

/-- The difference of the local arrays at the two ends of a horizontal edge `(s, h, b)`. -/
def tH (σ : Vx G → A × B → F2) (e : Bool × G × B) : A → F2 :=
  fun a => σ (e.1, false, e.2.1) (a, e.2.2) + σ (e.1, true, e.2.1 * e.2.2) (a, e.2.2)

/-- The difference of the local arrays at the two ends of a vertical edge `(s, h, a)`. -/
def tV (σ : Vx G → A × B → F2) (e : Bool × G × A) : B → F2 :=
  fun b => σ (false, e.1, e.2.1) (e.2.2, b) + σ (true, e.1, e.2.2 * e.2.1) (e.2.2, b)

omit [DecidableEq G] [Fintype G] in
@[simp] theorem hInv_mul (h b : G) : hInv true (h * b) b = h := by simp [hInv]

omit [DecidableEq G] [Fintype G] in
@[simp] theorem vInv_mul (h a : G) : vInv true (a * h) a = h := by simp [vInv]

omit [DecidableEq G] [Fintype G] in
theorem mulVec_tH {HA : Matrix (Fin ma) A F2} {x : Qubit G A B ma mb → F2}
    {σ : Vx G → A × B → F2}
    (hσ : ∀ v, TensorComplex.left HA.mulVecLin (σ v) = horiz x v) (e : Bool × G × B) :
    HA *ᵥ tH σ e = 0 := by
  obtain ⟨s, h, b⟩ := e
  funext i
  have h0 := congrFun (hσ (s, false, h)) (i, b)
  have h1 := congrFun (hσ (s, true, h * b)) (i, b)
  simp only [TensorComplex.left_apply, Matrix.mulVecLin_apply, horiz] at h0 h1
  have e : tH σ (s, h, b) =
      (fun a => σ (s, false, h) (a, b)) + fun a => σ (s, true, h * b) (a, b) := rfl
  rw [e, mulVec_add, Pi.add_apply, h0, h1, Pi.zero_apply, hInv_mul]
  exact CharTwo.add_self_eq_zero _

omit [DecidableEq G] [Fintype G] in
theorem mulVec_tV {HB : Matrix (Fin mb) B F2} {x : Qubit G A B ma mb → F2}
    {σ : Vx G → A × B → F2}
    (hσ : ∀ v, TensorComplex.right HB.mulVecLin (σ v) = vert x v) (e : Bool × G × A) :
    HB *ᵥ tV σ e = 0 := by
  obtain ⟨s, h, a⟩ := e
  funext j
  have h0 := congrFun (hσ (false, s, h)) (a, j)
  have h1 := congrFun (hσ (true, s, a * h)) (a, j)
  simp only [TensorComplex.right_apply, Matrix.mulVecLin_apply, vert] at h0 h1
  have e : tV σ (s, h, a) =
      (fun b => σ (false, s, h) (a, b)) + fun b => σ (true, s, a * h) (a, b) := rfl
  rw [e, mulVec_add, Pi.add_apply, h0, h1, Pi.zero_apply, vInv_mul]
  exact CharTwo.add_self_eq_zero _

/-! ### The cochain of the dual complex -/

/-- The cochain of the dual complex: the coordinates of the differences in the dual codes. -/
def dualCochain {ka kb : ℕ} (yH : Bool × G × B → Fin ka → F2)
    (yV : Bool × G × A → Fin kb → F2) :
    Qubit G A B ka kb → F2 :=
  Sum.elim (fun e => yH (e.1, e.2.1, e.2.2.1) e.2.2.2) (fun e => yV (e.1, e.2.1, e.2.2.1) e.2.2.2)

omit [Fintype G] in
theorem faceMat_inl {k l : ℕ} (KA : Matrix (Fin k) A F2) (KB : Matrix (Fin l) B F2) (g : G)
    (a : A) (b : B) (s : Bool) (h : G) (b' : B) (i : Fin k) :
    faceMat KA KB (g, a, b) (Sum.inl (s, h, b', i)) =
      if vEnd s g a = h ∧ b' = b then KA i a else 0 := rfl

omit [Fintype G] in
theorem faceMat_inr {k l : ℕ} (KA : Matrix (Fin k) A F2) (KB : Matrix (Fin l) B F2) (g : G)
    (a : A) (b : B) (s : Bool) (h : G) (a' : A) (j : Fin l) :
    faceMat KA KB (g, a, b) (Sum.inr (s, h, a', j)) =
      if hEnd s g b = h ∧ a' = a then KB j b else 0 := rfl

omit [Group G] [DecidableEq G] [Fintype G] in
theorem sum_mul_eq_vecMul {ι κ : Type*} [Fintype ι] (K : Matrix ι κ F2) (y : ι → F2)
    (a : κ) :
    ∑ i, K i a * y i = (y ᵥ* K) a := by
  simp only [vecMul, dotProduct, mul_comm]

omit [Group G] [DecidableEq G] [Fintype G] in
/-- A word of `ker H` is a combination of the rows of `K`; for the word `0` one can take the
combination `0`. -/
theorem exists_vecMul_eq {ι κ : Type*} [Fintype κ] {H : Matrix ι A F2} {K : Matrix κ A F2}
    (hker : ∀ y : A → F2, H *ᵥ y = 0 → ∃ z, z ᵥ* K = y) {y : A → F2} (hy : H *ᵥ y = 0) :
    ∃ z, z ᵥ* K = y ∧ (y = 0 → z = 0) := by
  by_cases h0 : y = 0
  · exact ⟨0, by rw [zero_vecMul, h0], fun _ => rfl⟩
  · obtain ⟨z, hz⟩ := hker y hy
    exact ⟨z, hz, fun h => absurd h h0⟩

/-- A face check of the dual complex sums the images of the cochain on the four edges. -/
theorem faceMat_mulVec_dualCochain_apply {ka kb : ℕ} (KA : Matrix (Fin ka) A F2)
    (KB : Matrix (Fin kb) B F2) (yH : Bool × G × B → Fin ka → F2) (yV : Bool × G × A → Fin kb → F2)
    (g : G) (a : A) (b : B) :
    (faceMat KA KB *ᵥ dualCochain yH yV) (g, a, b) =
      (yH (true, a * g, b) ᵥ* KA) a + (yH (false, g, b) ᵥ* KA) a +
        ((yV (true, g * b, a) ᵥ* KB) b + (yV (false, g, a) ᵥ* KB) b) := by
  simp only [mulVec_apply', Fintype.sum_sum_type, Fintype.sum_prod_type, faceMat_inl,
    faceMat_inr, dualCochain, Sum.elim_inl, Sum.elim_inr, ite_mul, zero_mul, ite_and,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    mem_univ, ite_true, sum_mul_eq_vecMul, Fintype.sum_bool]
  simp only [vEnd, hEnd, Bool.cond_true, Bool.cond_false]

/-- The face checks of the dual complex sum the differences around the face. -/
theorem faceMat_mulVec_dualCochain {ka kb : ℕ} (KA : Matrix (Fin ka) A F2)
    (KB : Matrix (Fin kb) B F2) (σ : Vx G → A × B → F2)
    {yH : Bool × G × B → Fin ka → F2}
    {yV : Bool × G × A → Fin kb → F2} (hyH : ∀ e, yH e ᵥ* KA = tH σ e)
    (hyV : ∀ e, yV e ᵥ* KB = tV σ e) : faceMat KA KB *ᵥ dualCochain yH yV = 0 := by
  funext ⟨g, a, b⟩
  rw [faceMat_mulVec_dualCochain_apply, hyH, hyH, hyV, hyV, Pi.zero_apply]
  simp only [tH, tV, mul_assoc]
  generalize σ (false, false, g) (a, b) = p
  generalize σ (false, true, g * b) (a, b) = q
  generalize σ (true, false, a * g) (a, b) = r
  generalize σ (true, true, a * (g * b)) (a, b) = t
  revert p q r t
  decide

/-! ### The corrections -/

/-- The local array of tensor codewords given by a cochain `c⁰` of the dual complex at `v`. -/
def wLoc {ka kb : ℕ} (KA : Matrix (Fin ka) A F2) (KB : Matrix (Fin kb) B F2)
    (c0 : VCheck G ka kb → F2) (v : Vx G) : A × B → F2 :=
  fun p => ∑ i, ∑ j, c0 (v, i, j) * KA i p.1 * KB j p.2

omit [Group G] [DecidableEq G] [Fintype G] in
theorem vecMul_apply' {ι κ : Type*} [Fintype ι] (M : Matrix ι κ F2) (v : ι → F2) (k : κ) :
    (v ᵥ* M) k = ∑ i, v i * M i k := rfl

/-- On a horizontal edge, a coboundary of the dual complex is the sum of the tensor codewords
at the two ends. -/
theorem vecMul_coboundary_inl {ka kb : ℕ} (KA : Matrix (Fin ka) A F2) (KB : Matrix (Fin kb) B F2)
    (c0 : VCheck G ka kb → F2) (s : Bool) (h : G) (b : B) (a : A) :
    ((fun i => (c0 ᵥ* vertMat KA KB) (Sum.inl (s, h, b, i))) ᵥ* KA) a =
      wLoc KA KB c0 (s, false, h) (a, b) + wLoc KA KB c0 (s, true, h * b) (a, b) := by
  have hy : ∀ i, (c0 ᵥ* vertMat KA KB) (Sum.inl (s, h, b, i)) =
      ∑ c : Bool, ∑ j, c0 ((s, c, hEnd c h b), i, j) * KB j b := by
    intro i
    rw [vecMul_apply']
    simp only [Fintype.sum_prod_type, vertMat_inl, mul_ite, mul_zero, ite_and,
      Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
      mem_univ, ite_true]
  rw [vecMul_apply']
  simp only [hy, wLoc, Fintype.sum_bool, hEnd, Bool.cond_true, Bool.cond_false, Finset.sum_mul,
    Finset.sum_add_distrib, add_mul]
  rw [add_comm]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_ <;> ring

/-- On a vertical edge, a coboundary of the dual complex is the sum of the tensor codewords at
the two ends. -/
theorem vecMul_coboundary_inr {ka kb : ℕ} (KA : Matrix (Fin ka) A F2) (KB : Matrix (Fin kb) B F2)
    (c0 : VCheck G ka kb → F2) (s : Bool) (h : G) (a : A) (b : B) :
    ((fun j => (c0 ᵥ* vertMat KA KB) (Sum.inr (s, h, a, j))) ᵥ* KB) b =
      wLoc KA KB c0 (false, s, h) (a, b) + wLoc KA KB c0 (true, s, a * h) (a, b) := by
  have hy : ∀ j, (c0 ᵥ* vertMat KA KB) (Sum.inr (s, h, a, j)) =
      ∑ r : Bool, ∑ i, c0 ((r, s, vEnd r h a), i, j) * KA i a := by
    intro j
    rw [vecMul_apply']
    simp only [Fintype.sum_prod_type, vertMat_inr, mul_ite, mul_zero, ite_and,
      Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
      mem_univ, ite_true]
  rw [vecMul_apply']
  simp only [hy, wLoc, Fintype.sum_bool, vEnd, Bool.cond_true, Bool.cond_false, Finset.sum_mul,
    Finset.sum_add_distrib, add_mul]
  rw [add_comm, Finset.sum_comm, Finset.sum_comm (f := fun x i => c0 ((true, s, ↑a * h), i, x) *
    KA i a * KB x b)]

/-- On a horizontal edge, the difference is the sum of the corrections at the two ends. -/
theorem tH_eq_wLoc {ka kb : ℕ} {KA : Matrix (Fin ka) A F2} {KB : Matrix (Fin kb) B F2}
    {σ : Vx G → A × B → F2} {yH : Bool × G × B → Fin ka → F2}
    {yV : Bool × G × A → Fin kb → F2} (hyH : ∀ e, yH e ᵥ* KA = tH σ e)
    {c0 : VCheck G ka kb → F2} (hc0 : c0 ᵥ* vertMat KA KB = dualCochain yH yV) (s : Bool)
    (h : G) (b : B) (a : A) :
    tH σ (s, h, b) a =
      wLoc KA KB c0 (s, false, h) (a, b) + wLoc KA KB c0 (s, true, h * b) (a, b) := by
  rw [← vecMul_coboundary_inl, hc0, ← hyH]
  rfl

/-- On a vertical edge, the difference is the sum of the corrections at the two ends. -/
theorem tV_eq_wLoc {ka kb : ℕ} {KA : Matrix (Fin ka) A F2} {KB : Matrix (Fin kb) B F2}
    {σ : Vx G → A × B → F2} {yH : Bool × G × B → Fin ka → F2}
    {yV : Bool × G × A → Fin kb → F2} (hyV : ∀ e, yV e ᵥ* KB = tV σ e)
    {c0 : VCheck G ka kb → F2} (hc0 : c0 ᵥ* vertMat KA KB = dualCochain yH yV) (s : Bool)
    (h : G) (a : A) (b : B) :
    tV σ (s, h, a) b =
      wLoc KA KB c0 (false, s, h) (a, b) + wLoc KA KB c0 (true, s, a * h) (a, b) := by
  rw [← vecMul_coboundary_inr, hc0, ← hyV]
  rfl

omit [Group G] [DecidableEq G] [Fintype G] in
theorem sum_HA_wLoc {ka kb : ℕ} {HA : Matrix (Fin ma) A F2} {KA : Matrix (Fin ka) A F2}
    (KB : Matrix (Fin kb) B F2) (hKA : HA * KAᵀ = 0) (c0 : VCheck G ka kb → F2) (v : Vx G)
    (i : Fin ma) (b : B) : ∑ a, wLoc KA KB c0 v (a, b) * HA i a = 0 := by
  simp only [wLoc, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i' _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  have h := congrFun (congrFun hKA i) i'
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply] at h
  calc ∑ a, c0 (v, i', j) * KA i' a * KB j b * HA i a
      = c0 (v, i', j) * KB j b * ∑ a, HA i a * KA i' a := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
    _ = 0 := by rw [h, mul_zero]

omit [Group G] [DecidableEq G] [Fintype G] in
theorem sum_HB_wLoc {ka kb : ℕ} {HB : Matrix (Fin mb) B F2} (KA : Matrix (Fin ka) A F2)
    {KB : Matrix (Fin kb) B F2} (hKB : HB * KBᵀ = 0) (c0 : VCheck G ka kb → F2) (v : Vx G)
    (a : A) (j : Fin mb) : ∑ b, wLoc KA KB c0 v (a, b) * HB j b = 0 := by
  simp only [wLoc, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j' _ => ?_
  have h := congrFun (congrFun hKB j) j'
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply] at h
  calc ∑ b, c0 (v, i, j') * KA i a * KB j' b * HB j b
      = c0 (v, i, j') * KA i a * ∑ b, HB j b * KB j' b := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
    _ = 0 := by rw [h, mul_zero]

omit [Group G] [DecidableEq G] [Fintype G] in
theorem f2_eq_of_add {p q r t : F2} (h : p + q = r + t) : p + r = q + t := by
  revert p q r t; decide

/-- **The corrected local arrays agree**: the faces get one value, whose boundary is `x`. -/
theorem mem_ofGenerator_of_dual {ka kb : ℕ} {HA : Matrix (Fin ma) A F2}
    {HB : Matrix (Fin mb) B F2} {KA : Matrix (Fin ka) A F2} {KB : Matrix (Fin kb) B F2}
    (hKA : HA * KAᵀ = 0) (hKB : HB * KBᵀ = 0) {x : Qubit G A B ma mb → F2}
    {σ : Vx G → A × B → F2}
    (hσA : ∀ v, TensorComplex.left HA.mulVecLin (σ v) = horiz x v)
    (hσB : ∀ v, TensorComplex.right HB.mulVecLin (σ v) = vert x v)
    {yH : Bool × G × B → Fin ka → F2} {yV : Bool × G × A → Fin kb → F2}
    (hyH : ∀ e, yH e ᵥ* KA = tH σ e) (hyV : ∀ e, yV e ᵥ* KB = tV σ e)
    {c0 : VCheck G ka kb → F2} (hc0 : c0 ᵥ* vertMat KA KB = dualCochain yH yV) :
    x ∈ LinearCode.ofGenerator (faceMat HA HB) := by
  set u : Vx G → A × B → F2 := fun v p => σ v p + wLoc KA KB c0 v p with hu
  have uH : ∀ s h b a, u (s, false, h) (a, b) = u (s, true, h * b) (a, b) := fun s h b a =>
    f2_eq_of_add (tH_eq_wLoc hyH hc0 s h b a)
  have uV : ∀ s h a b, u (false, s, h) (a, b) = u (true, s, a * h) (a, b) := fun s h a b =>
    f2_eq_of_add (tV_eq_wLoc hyV hc0 s h a b)
  rw [LinearCode.mem_ofGenerator]
  refine ⟨fun f => u (false, false, f.1) (f.2.1, f.2.2), funext fun q => ?_⟩
  rcases q with ⟨s, h, b, i⟩ | ⟨s, h, a, j⟩
  · have hc : ∀ a : A, u (false, false, vInv s h a) (a, b) = u (s, false, h) (a, b) := by
      intro a
      cases s
      · rfl
      · rw [uV false (vInv true h a) a b]
        simp [vInv]
    rw [vecMul_apply']
    simp only [Fintype.sum_prod_type, faceMat_inl, mul_ite, mul_zero, ite_and, vEnd_eq_iff]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
      mem_univ, ite_true, hc]
    simp only [hu, add_mul, Finset.sum_add_distrib, sum_HA_wLoc KB hKA, add_zero]
    have := congrFun (hσA (s, false, h)) (i, b)
    simp only [TensorComplex.left_apply, Matrix.mulVecLin_apply, mulVec_apply', horiz] at this
    simp only [mul_comm _ (HA i _)]
    exact this
  · have hc : ∀ b : B, u (false, false, hInv s h b) (a, b) = u (false, s, h) (a, b) := by
      intro b
      cases s
      · rfl
      · rw [uH false (hInv true h b) b a]
        simp [hInv]
    rw [vecMul_apply']
    simp only [Fintype.sum_prod_type, faceMat_inr, mul_ite, mul_zero, ite_and, hEnd_eq_iff]
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext a'; rw [Finset.sum_comm]
    simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
      mem_univ, ite_true, hc]
    simp only [hu, add_mul, Finset.sum_add_distrib, sum_HB_wLoc KA hKB, add_zero]
    have := congrFun (hσB (false, s, h)) (a, j)
    simp only [TensorComplex.right_apply, Matrix.mulVecLin_apply, mulVec_apply', vert] at this
    simp only [mul_comm _ (HB j _)]
    exact this

/-! ### The weight of the dual cochain -/

/-- The two ends of the edge of a bit. -/
def ends {k l : ℕ} : Qubit G A B k l → Finset (Vx G)
  | Sum.inl (s, h, b, _) => {(s, false, h), (s, true, h * b)}
  | Sum.inr (s, h, a, _) => {(false, s, h), (true, s, a * h)}

/-- The bits on the edges at a vertex. -/
def bitsAt (k l : ℕ) (v : Vx G) : Finset (Qubit G A B k l) :=
  (univ : Finset (B × Fin k)).image (fun p => Sum.inl (v.1, hInv v.2.1 v.2.2 p.1, p.1, p.2)) ∪
    (univ : Finset (A × Fin l)).image (fun p => Sum.inr (v.2.1, vInv v.1 v.2.2 p.1, p.1, p.2))

omit [Fintype G] in
theorem card_ends_le {k l : ℕ} (q : Qubit G A B k l) : (ends q).card ≤ 2 := by
  rcases q with ⟨s, h, b, i⟩ | ⟨s, h, a, j⟩ <;> exact card_le_two

omit [Fintype G] in
theorem card_bitsAt_le (k l : ℕ) (v : Vx G) :
    (bitsAt (A := A) (B := B) k l v).card ≤ B.card * k + A.card * l := by
  refine (card_union_le _ _).trans (Nat.add_le_add ?_ ?_) <;>
  refine card_image_le.trans (le_of_eq ?_) <;>
  simp [GenFamily.card]

omit [Fintype G] in
/-- A vertex where the local array is nonzero is an end of a nonzero bit of `x`. -/
theorem exists_bit_of_ne {x : Qubit G A B ma mb → F2} {σ : Vx G → A × B → F2}
    (hσ0 : ∀ v, vert x v = 0 → horiz x v = 0 → σ v = 0) {v : Vx G} (hv : σ v ≠ 0) :
    ∃ q, x q ≠ 0 ∧ v ∈ ends q := by
  obtain ⟨r, c, h⟩ := v
  by_cases h1 : vert x (r, c, h) = 0
  · have h2 : horiz x (r, c, h) ≠ 0 := fun h2 => hv (hσ0 _ h1 h2)
    obtain ⟨⟨i, b⟩, hib⟩ := Function.ne_iff.1 h2
    refine ⟨_, hib, ?_⟩
    cases c <;> simp [ends, hInv]
  · obtain ⟨⟨a, j⟩, haj⟩ := Function.ne_iff.1 h1
    refine ⟨_, haj, ?_⟩
    cases r <;> simp [ends, vInv]

/-- Every nonzero bit of `c` lies on an edge at an end of a nonzero bit of `x`. -/
def IsNear {k l : ℕ} (x : Qubit G A B ma mb → F2) (c : Qubit G A B k l → F2) : Prop :=
  ∀ p, c p ≠ 0 → ∃ q, x q ≠ 0 ∧ ∃ v ∈ ends q, p ∈ bitsAt k l v

omit [Fintype G] in
/-- **The dual cochain is supported near `x`.** -/
theorem isNear_dualCochain {ka kb : ℕ} {x : Qubit G A B ma mb → F2}
    {σH σV : Vx G → A × B → F2} (hσH0 : ∀ v, vert x v = 0 → horiz x v = 0 → σH v = 0)
    (hσV0 : ∀ v, vert x v = 0 → horiz x v = 0 → σV v = 0)
    {yH : Bool × G × B → Fin ka → F2} {yV : Bool × G × A → Fin kb → F2}
    (hyH0 : ∀ e, tH σH e = 0 → yH e = 0) (hyV0 : ∀ e, tV σV e = 0 → yV e = 0) :
    IsNear x (dualCochain yH yV) := by
  classical
  intro p hp
  rcases p with ⟨s, h, b, i⟩ | ⟨s, h, a, j⟩
  · have hy : yH (s, h, b) ≠ 0 := fun h0 => hp (by simp [dualCochain, h0])
    have ht : tH σH (s, h, b) ≠ 0 := fun h0 => hy (hyH0 _ h0)
    obtain ⟨a, ha⟩ := Function.ne_iff.1 ht
    have hv : σH (s, false, h) ≠ 0 ∨ σH (s, true, h * b) ≠ 0 := by
      by_contra hc
      simp only [not_or, not_not] at hc
      exact ha (by
        rw [show tH σH (s, h, b) a = σH (s, false, h) (a, b) + σH (s, true, h * b) (a, b) from
          rfl,
          hc.1, hc.2]
        simp)
    rcases hv with hv | hv
    · obtain ⟨q, hq, hvq⟩ := exists_bit_of_ne hσH0 hv
      exact ⟨q, hq, _, hvq,
        mem_union_left _ (mem_image.2 ⟨(b, i), mem_univ _, by simp [hInv]⟩)⟩
    · obtain ⟨q, hq, hvq⟩ := exists_bit_of_ne hσH0 hv
      exact ⟨q, hq, _, hvq, mem_union_left _ (mem_image.2 ⟨(b, i), mem_univ _, by simp⟩)⟩
  · have hy : yV (s, h, a) ≠ 0 := fun h0 => hp (by simp [dualCochain, h0])
    have ht : tV σV (s, h, a) ≠ 0 := fun h0 => hy (hyV0 _ h0)
    obtain ⟨b, hb⟩ := Function.ne_iff.1 ht
    have hv : σV (false, s, h) ≠ 0 ∨ σV (true, s, a * h) ≠ 0 := by
      by_contra hc
      simp only [not_or, not_not] at hc
      exact hb (by
        rw [show tV σV (s, h, a) b = σV (false, s, h) (a, b) + σV (true, s, a * h) (a, b) from
          rfl,
          hc.1, hc.2]
        simp)
    rcases hv with hv | hv
    · obtain ⟨q, hq, hvq⟩ := exists_bit_of_ne hσV0 hv
      exact ⟨q, hq, _, hvq,
        mem_union_right _ (mem_image.2 ⟨(a, j), mem_univ _, by simp [vInv]⟩)⟩
    · obtain ⟨q, hq, hvq⟩ := exists_bit_of_ne hσV0 hv
      exact ⟨q, hq, _, hvq, mem_union_right _ (mem_image.2 ⟨(a, j), mem_univ _, by simp⟩)⟩

omit [Fintype G] in
/-- A cochain near `x` has weight at most `2 (|B| k + |A| l)` times that of `x`. -/
theorem hammingNorm_le_of_isNear {k l : ℕ} {x : Qubit G A B ma mb → F2}
    {c : Qubit G A B k l → F2} (hc : IsNear x c) [Fintype G] :
    hammingNorm c ≤ 2 * (B.card * k + A.card * l) * hammingNorm x := by
  classical
  have hsub : (univ.filter fun p => c p ≠ 0) ⊆
      (univ.filter fun q => x q ≠ 0).biUnion fun q => (ends q).biUnion (bitsAt k l) := by
    intro p hp
    simp only [mem_filter, mem_univ, true_and] at hp
    obtain ⟨q, hq, v, hv, hp⟩ := hc p hp
    simp only [mem_biUnion, mem_filter, mem_univ, true_and]
    exact ⟨q, hq, v, hv, hp⟩
  have hq : ∀ q : Qubit G A B ma mb,
      ((ends q).biUnion (bitsAt (A := A) (B := B) k l)).card ≤
        2 * (B.card * k + A.card * l) := fun q =>
    card_biUnion_le.trans ((sum_le_card_nsmul _ _ _ fun v _ => card_bitsAt_le k l v).trans
      (by rw [smul_eq_mul]; exact Nat.mul_le_mul_right _ (card_ends_le q)))
  calc hammingNorm c
      = (univ.filter fun p => c p ≠ 0).card := rfl
    _ ≤ _ := card_le_card hsub
    _ ≤ ∑ q ∈ univ.filter fun q => x q ≠ 0, ((ends q).biUnion (bitsAt k l)).card :=
        card_biUnion_le
    _ ≤ (univ.filter fun q => x q ≠ 0).card * (2 * (B.card * k + A.card * l)) := by
        rw [← smul_eq_mul]; exact sum_le_card_nsmul _ _ _ fun q _ => hq q
    _ = 2 * (B.card * k + A.card * l) * hammingNorm x := by rw [mul_comm]; rfl

/-! ### Systolic distance -/

/-- **The reduction to the dual complex.** Every cycle `x` of the complex of `H_A`, `H_B` gives
a cocycle `c` of the complex of `K_A`, `K_B` near `x`, and `x` is a boundary when `c` is a
coboundary. -/
theorem exists_dual_of_cycle {ka kb : ℕ} {HA : Matrix (Fin ma) A F2}
    {HB : Matrix (Fin mb) B F2} {KA : Matrix (Fin ka) A F2} {KB : Matrix (Fin kb) B F2}
    (hA : LinearIndependent F2 HA.row) (hB : LinearIndependent F2 HB.row)
    (hKA : HA * KAᵀ = 0) (hKB : HB * KBᵀ = 0)
    (hkerA : ∀ y : A → F2, HA *ᵥ y = 0 → ∃ z, z ᵥ* KA = y)
    (hkerB : ∀ y : B → F2, HB *ᵥ y = 0 → ∃ z, z ᵥ* KB = y)
    {x : Qubit G A B ma mb → F2} (hx : vertMat HA HB *ᵥ x = 0) :
    ∃ c : Qubit G A B ka kb → F2, faceMat KA KB *ᵥ c = 0 ∧ IsNear x c ∧
      (c ∈ LinearCode.ofGenerator (vertMat KA KB) →
        x ∈ LinearCode.ofGenerator (faceMat HA HB)) := by
  have sA : Function.Surjective HA.mulVecLin := fun y => by
    simpa using hA.mulVec_surjective y
  have sB : Function.Surjective HB.mulVecLin := fun y => by
    simpa using hB.mulVec_surjective y
  choose σ hσB hσA hσ0 using exists_local sA sB hx
  choose yH hyH hyH0 using fun e' => exists_vecMul_eq hkerA (mulVec_tH hσA e')
  choose yV hyV hyV0 using fun e' => exists_vecMul_eq hkerB (mulVec_tV hσB e')
  refine ⟨dualCochain yH yV, faceMat_mulVec_dualCochain KA KB σ hyH hyV,
    isNear_dualCochain hσ0 hσ0 hyH0 hyV0, fun hc => ?_⟩
  obtain ⟨c0, hc0⟩ := LinearCode.mem_ofGenerator.1 hc
  exact mem_ofGenerator_of_dual hKA hKB hσA hσB hyH hyV hc0

/-- **Systolic distance from the co-systolic distance of the dual complex**, with a weaker
constant than the first statement of Theorem `thm:co-expansion-implies-expansion` of Dinur,
Hsieh, Lin and Vidick (arXiv:2206.07750).

Let `C_A = ker H_A` and `C_B = ker H_B` with `H_A`, `H_B` of full row rank, and let the rows of
`K_A`, `K_B` span `C_A`, `C_B`. Then `X(C_A^⊥, C_B^⊥)` is the complex of `K_A`, `K_B`. If its
code has `Z`-distance at least `d`, the code of `H_A`, `H_B` has `X`-distance at least `e`
whenever `2 (|B| k_a + |A| k_b) e ≤ d`. Here `ZDistGE` and `XDistGE` count bits, and `k_a`,
`k_b` are the numbers of rows of `K_A`, `K_B`. `DHLV.mem_ofGenerator_of_edgeSupp` counts edges.

The source states the distance `η / (2 Δ (m_a + m_b))` for the same `η` in both complexes. Its
proof chooses local preimages that vanish on every edge where the cycle vanishes, which is not
possible in general (`docs/paper-gaps/dhlv_systolic_step1.tex`). Here the local preimages vanish
only at vertices where the cycle vanishes, which costs the factor `2 (|B| k_a + |A| k_b)`. -/
theorem xDistGE_code_of_zDistGE_dual {ka kb : ℕ} {HA : Matrix (Fin ma) A F2}
    {HB : Matrix (Fin mb) B F2} {KA : Matrix (Fin ka) A F2} {KB : Matrix (Fin kb) B F2}
    (hA : LinearIndependent F2 HA.row) (hB : LinearIndependent F2 HB.row)
    (hKA : HA * KAᵀ = 0) (hKB : HB * KBᵀ = 0)
    (hkerA : ∀ y : A → F2, HA *ᵥ y = 0 → ∃ z, z ᵥ* KA = y)
    (hkerB : ∀ y : B → F2, HB *ᵥ y = 0 → ∃ z, z ᵥ* KB = y) {d e : ℕ}
    (hd : (code KA KB).ZDistGE d) (he : 2 * (B.card * ka + A.card * kb) * e ≤ d) :
    (code HA HB).XDistGE e := by
  rw [code, CSSCode.xDistGE_ofCheck_iff]
  intro x hx hxe
  obtain ⟨c, hcoc, hnear, hc⟩ := exists_dual_of_cycle hA hB hKA hKB hkerA hkerB hx
  have hw := hammingNorm_le_of_isNear hnear
  refine hc ?_
  by_cases h0 : c = 0
  · rw [h0]; exact zero_mem _
  · have hpos : 0 < hammingNorm c := hammingNorm_pos_iff.2 h0
    have hlt : hammingNorm c < d := by
      have hM : 0 < 2 * (B.card * ka + A.card * kb) := by
        refine Nat.pos_of_ne_zero fun h0 => ?_
        rw [h0, zero_mul] at hw
        omega
      calc hammingNorm c
          ≤ 2 * (B.card * ka + A.card * kb) * hammingNorm x := hw
        _ < 2 * (B.card * ka + A.card * kb) * e := Nat.mul_lt_mul_of_pos_left hxe hM
        _ ≤ d := he
    rw [code, CSSCode.zDistGE_ofCheck_iff] at hd
    exact hd _ hcoc hlt

/-! ### Counting edges -/

/-- The edges: horizontal edges `(s, h, b)` and vertical edges `(s, h, a)`. -/
abbrev Edge (G : Type*) (A B : GenFamily G) := (Bool × G × B) ⊕ (Bool × G × A)

/-- The edge of a bit. -/
def edgeOf {k l : ℕ} : Qubit G A B k l → Edge G A B
  | Sum.inl (s, h, b, _) => Sum.inl (s, h, b)
  | Sum.inr (s, h, a, _) => Sum.inr (s, h, a)

/-- The two ends of an edge. -/
def edgeEnds : Edge G A B → Finset (Vx G)
  | Sum.inl (s, h, b) => {(s, false, h), (s, true, h * b)}
  | Sum.inr (s, h, a) => {(false, s, h), (true, s, a * h)}

/-- The edges at a vertex. -/
def edgesAt (v : Vx G) : Finset (Edge G A B) :=
  (univ : Finset B).image (fun b : B => Sum.inl (v.1, hInv v.2.1 v.2.2 b, b)) ∪
    (univ : Finset A).image (fun a : A => Sum.inr (v.2.1, vInv v.1 v.2.2 a, a))

/-- The edges on which a chain does not vanish. -/
def edgeSupp {k l : ℕ} (z : Qubit G A B k l → F2) : Finset (Edge G A B) :=
  (univ.filter fun p => z p ≠ 0).image edgeOf

omit [Fintype G] in
theorem ends_eq_edgeEnds {k l : ℕ} (q : Qubit G A B k l) : ends q = edgeEnds (edgeOf q) := by
  rcases q with ⟨s, h, b, i⟩ | ⟨s, h, a, j⟩ <;> rfl

omit [Fintype G] in
theorem edgeOf_mem_edgesAt {k l : ℕ} {v : Vx G} {p : Qubit G A B k l}
    (hp : p ∈ bitsAt k l v) : edgeOf p ∈ edgesAt v := by
  simp only [bitsAt, mem_union, mem_image, mem_univ, true_and] at hp
  rcases hp with ⟨⟨b, i⟩, rfl⟩ | ⟨⟨a, j⟩, rfl⟩
  · exact mem_union_left _ (mem_image.2 ⟨b, mem_univ _, rfl⟩)
  · exact mem_union_right _ (mem_image.2 ⟨a, mem_univ _, rfl⟩)

omit [Fintype G] in
theorem card_edgeEnds_le (E : Edge G A B) : (edgeEnds E).card ≤ 2 := by
  rcases E with ⟨s, h, b⟩ | ⟨s, h, a⟩ <;> exact card_le_two

omit [Fintype G] in
theorem card_edgesAt_le (v : Vx G) : (edgesAt (A := A) (B := B) v).card ≤ B.card + A.card := by
  refine (card_union_le _ _).trans (Nat.add_le_add ?_ ?_) <;>
  refine card_image_le.trans (le_of_eq ?_) <;>
  simp [GenFamily.card]

/-- A cochain near `x` is nonzero on at most `2 (|A| + |B|)` times as many edges as `x`. -/
theorem card_edgeSupp_le_of_isNear {k l : ℕ} {x : Qubit G A B ma mb → F2}
    {c : Qubit G A B k l → F2} (hc : IsNear x c) :
    (edgeSupp c).card ≤ 2 * (B.card + A.card) * (edgeSupp x).card := by
  have hsub : edgeSupp c ⊆ (edgeSupp x).biUnion fun E => (edgeEnds E).biUnion edgesAt := by
    intro E hE
    simp only [edgeSupp, mem_image, mem_filter, mem_univ, true_and] at hE
    obtain ⟨p, hp, rfl⟩ := hE
    obtain ⟨q, hq, v, hv, hpv⟩ := hc p hp
    rw [ends_eq_edgeEnds] at hv
    exact mem_biUnion.2 ⟨edgeOf q, mem_image.2 ⟨q, by simpa using hq, rfl⟩,
      mem_biUnion.2 ⟨v, hv, edgeOf_mem_edgesAt hpv⟩⟩
  calc (edgeSupp c).card
      ≤ _ := card_le_card hsub
    _ ≤ ∑ E ∈ edgeSupp x, ((edgeEnds E).biUnion (edgesAt (A := A) (B := B))).card :=
        card_biUnion_le
    _ ≤ (edgeSupp x).card * (2 * (B.card + A.card)) := by
        rw [← smul_eq_mul]
        refine sum_le_card_nsmul _ _ _ fun E _ => card_biUnion_le.trans ?_
        refine (sum_le_card_nsmul _ _ _ fun v _ => card_edgesAt_le v).trans ?_
        rw [smul_eq_mul]
        exact Nat.mul_le_mul_right _ (card_edgeEnds_le E)
    _ = 2 * (B.card + A.card) * (edgeSupp x).card := mul_comm _ _

/-- **Systolic distance from the co-systolic distance of the dual complex, counting edges.**
If every cocycle of the complex of `K_A`, `K_B` on fewer than `D` edges is a coboundary, every
cycle `x` of the complex of `H_A`, `H_B` with `2 (|A| + |B|) ‖x‖_E < D` is a boundary. For
`|A| = |B| = Δ` the factor is `4Δ`; the source has `1` here (Step 2 of the proof of Theorem
`thm:co-expansion-implies-expansion` of arXiv:2206.07750, `‖t₂‖_E ≤ ‖c₁‖_E`), which is not
justified (`docs/paper-gaps/dhlv_systolic_step1.tex`). -/
theorem mem_ofGenerator_of_edgeSupp {ka kb : ℕ} {HA : Matrix (Fin ma) A F2}
    {HB : Matrix (Fin mb) B F2} {KA : Matrix (Fin ka) A F2} {KB : Matrix (Fin kb) B F2}
    (hA : LinearIndependent F2 HA.row) (hB : LinearIndependent F2 HB.row)
    (hKA : HA * KAᵀ = 0) (hKB : HB * KBᵀ = 0)
    (hkerA : ∀ y : A → F2, HA *ᵥ y = 0 → ∃ z, z ᵥ* KA = y)
    (hkerB : ∀ y : B → F2, HB *ᵥ y = 0 → ∃ z, z ᵥ* KB = y) {D : ℝ}
    (hd : ∀ z : Qubit G A B ka kb → F2, faceMat KA KB *ᵥ z = 0 → ((edgeSupp z).card : ℝ) < D →
      z ∈ LinearCode.ofGenerator (vertMat KA KB))
    {x : Qubit G A B ma mb → F2} (hx : vertMat HA HB *ᵥ x = 0)
    (hxD : ((2 * (B.card + A.card) * (edgeSupp x).card : ℕ) : ℝ) < D) :
    x ∈ LinearCode.ofGenerator (faceMat HA HB) := by
  obtain ⟨c, hcoc, hnear, hc⟩ := exists_dual_of_cycle hA hB hKA hKB hkerA hkerB hx
  exact hc (hd c hcoc (lt_of_le_of_lt (by exact_mod_cast card_edgeSupp_le_of_isNear hnear) hxD))

end DHLV
