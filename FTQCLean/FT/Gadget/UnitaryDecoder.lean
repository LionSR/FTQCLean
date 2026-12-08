/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Gadget.Conditions
import FTQCLean.FT.Threshold.StarCorrect
import FTQCLean.FT.PauliMeasurement

/-!
# From the ideal decoder to the unitary decoder

The ideal decoder of a stabilizer code is a channel: it changes to logical and syndrome
coordinates and discards the syndrome. The *unitary decoder* keeps the syndrome: it is the
change of coordinates itself, the adjoint of `StabCode.Frame.embed`, which maps the generators
of the stabilizer to `Z` on the syndrome qubits. A rectangle is correct for the unitary decoder
if, in these coordinates and on inputs whose syndrome is that of an error of weight at most `r`,
it acts as the ideal gate `U` on the logical qubits tensored with some operator `E` on the
syndrome and the environment: this is `starCorrect` of the threshold layer.

The notes prove that correctness for the ideal decoder implies correctness for the unitary
decoder by Uhlmann's theorem: the two purifications of the decoded output differ by an operator
on the syndrome and the environment. We prove the operator statement directly. If an operator
`W` on `L × R` satisfies `Tr_{R'} (W ρ W†) = U Tr_R (ρ) U†` with `U` an isometry, for the
operators `ρ = (ψ ⊗ a)(φ ⊗ a)†` with `a` in a subspace `S`, then `W (ψ ⊗ a) = U ψ ⊗ A a` for one
operator `A` and all `ψ` and `a ∈ S` (`FT.exists_mulVec_tensorState_eq_of_traceRight`). The
proof is a Gram-matrix argument (`FT.eq_smul_of_star_dotProduct_eq`): vectors whose Gram matrix
has rank one are multiples of one vector.

For a stabilizer code, taking for `S` the syndromes of the errors of weight at most `r` and for
`R'` the syndromes and the records of the gadget, which play the role of the environment, this
gives the statement of the notes: correctness with respect to the non-unitary decoder implies
correctness with respect to the unitary decoder (`FT.decodedGadget_mem_starCorrect`).

Source: R. Trivedi, NAT3045 lecture notes (2026), Part 3, §1.3 (the unitary decoder, and
"correctness w.r.t. non-unitary decoder implies correctness w.r.t. unitary decoder").

## Main definitions

* `FT.traceRight`: the partial trace over the second factor.
* `FT.decodedGadget`: a Kraus family in logical and syndrome coordinates, with the records as
  environment.

## Main statements

* `FT.eq_smul_of_star_dotProduct_eq`: the Gram-matrix lemma.
* `FT.exists_mulVec_tensorState_eq_of_traceRight`: the operator form of the Uhlmann step.
* `FT.mem_starCorrect_of_traceRight`: the same as correctness in the sense of `starCorrect`.
* `FT.decodedGadget_mem_starCorrect`: correctness for the ideal decoder of a stabilizer code
  implies correctness for the unitary decoder.
-/

open Matrix
open scoped Kronecker ComplexOrder

namespace FT

/-! ### The Gram-matrix lemma -/

/-- Vectors whose Gram matrix is `n g g†` are multiples `m j = g j • w` of one vector: if
`⟨m k, m j⟩ = n g j conj (g k)` for all `j, k` and `∑ c j g j = 1`, then `w = ∑ c k • m k` works.
This is the finite-dimensional core of Uhlmann's theorem used in Trivedi, NAT3045 (2026),
Part 3, §1.3. -/
theorem eq_smul_of_star_dotProduct_eq {J R : Type*} [Fintype J] [Fintype R] (m : J → R → ℂ)
    (g c : J → ℂ) (n : ℂ) (h : ∀ j k, star (m k) ⬝ᵥ m j = n * (g j * star (g k)))
    (hc : ∑ j, c j * g j = 1) (j : J) : m j = g j • ∑ k, c k • m k := by
  set w := ∑ k, c k • m k with hw
  have h1 : star (m j) ⬝ᵥ w = n * star (g j) := by
    rw [hw, dotProduct_sum]
    simp only [dotProduct_smul, h, smul_eq_mul]
    calc ∑ k, c k * (n * (g k * star (g j))) = n * star (g j) * ∑ k, c k * g k := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = n * star (g j) := by rw [hc, mul_one]
  have hsw : star w = ∑ k, star (c k) • star (m k) := by
    rw [hw, star_sum]; simp [star_smul]
  have h2 : star w ⬝ᵥ m j = n * g j := by
    rw [hsw, sum_dotProduct]
    simp only [smul_dotProduct, h, smul_eq_mul]
    have hc' : ∑ k, star (c k) * star (g k) = 1 := by
      rw [← star_one ℂ, ← hc, star_sum]; simp [mul_comm]
    calc ∑ k, star (c k) * (n * (g j * star (g k)))
        = n * g j * ∑ k, star (c k) * star (g k) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = n * g j := by rw [hc', mul_one]
  have h3 : star w ⬝ᵥ w = n := by
    rw [hsw, sum_dotProduct]
    simp only [smul_dotProduct, smul_eq_mul]
    have : ∀ k, star (m k) ⬝ᵥ w = n * star (g k) := fun k => by
      rw [hw, dotProduct_sum]
      simp only [dotProduct_smul, h, smul_eq_mul]
      calc ∑ l, c l * (n * (g l * star (g k))) = n * star (g k) * ∑ l, c l * g l := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        _ = n * star (g k) := by rw [hc, mul_one]
    simp only [this]
    have hc' : ∑ k, star (c k) * star (g k) = 1 := by
      rw [← star_one ℂ, ← hc, star_sum]; simp [mul_comm]
    calc ∑ k, star (c k) * (n * star (g k)) = n * ∑ k, star (c k) * star (g k) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = n := by rw [hc', mul_one]
  have h0 : star (m j - g j • w) ⬝ᵥ (m j - g j • w) = 0 := by
    rw [star_sub, star_smul, sub_dotProduct, dotProduct_sub, dotProduct_sub, smul_dotProduct,
      dotProduct_smul, smul_dotProduct, dotProduct_smul, h, h1, h2, h3]
    simp only [smul_eq_mul, RCLike.star_def]
    ring
  exact sub_eq_zero.mp (dotProduct_star_self_eq_zero.mp h0)

/-! ### The partial trace and the operator form of the Uhlmann step -/

section Uhlmann

variable {L L' R R' : Type*} [Fintype L] [Fintype L'] [Fintype R] [Fintype R']

/-- The partial trace `Tr_R` over the second factor of `L × R`. -/
def traceRight (M : Matrix (L × R) (L × R) ℂ) : Matrix L L ℂ :=
  Matrix.of fun x y => ∑ r, M (x, r) (y, r)

omit [Fintype L] in
theorem traceRight_vecMulVec_tensorState (ψ φ : L → ℂ) (a : R → ℂ) :
    traceRight (vecMulVec (tensorState ψ a) (star (tensorState φ a))) =
      (∑ r, a r * star (a r)) • vecMulVec ψ (star φ) := by
  ext x y
  simp only [traceRight, of_apply, vecMulVec_apply, tensorState, Pi.star_apply, star_mul',
    Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- **The operator form of the Uhlmann step** (Trivedi, NAT3045 (2026), Part 3, §1.3). Let `U`
be an isometry and `S` a subspace of the second factor. If the operator `W` satisfies
`Tr_{R'} (W ρ W†) = U Tr_R (ρ) U†` for the operators `ρ = (ψ ⊗ a)(φ ⊗ a)†` with `a ∈ S`, then
there is an operator `A` with `W (ψ ⊗ a) = U ψ ⊗ A a` for all `ψ` and all `a ∈ S`. -/
theorem exists_mulVec_tensorState_eq_of_traceRight [DecidableEq L] {G : Matrix L' L ℂ}
    (hG : Gᴴ * G = 1) {W : Matrix (L' × R') (L × R) ℂ} {S : Submodule ℂ (R → ℂ)}
    (h : ∀ ψ φ : L → ℂ, ∀ a ∈ S,
      traceRight (vecMulVec (W *ᵥ tensorState ψ a) (star (W *ᵥ tensorState φ a))) =
        G * traceRight (vecMulVec (tensorState ψ a) (star (tensorState φ a))) * Gᴴ) :
    ∃ A : Matrix R' R ℂ, ∀ ψ : L → ℂ, ∀ a ∈ S,
      W *ᵥ tensorState ψ a = tensorState (G *ᵥ ψ) (A *ᵥ a) := by
  rcases isEmpty_or_nonempty L with hL | ⟨⟨i₀⟩⟩
  · refine ⟨0, fun ψ a _ => ?_⟩
    have h1 : tensorState ψ a = 0 := funext fun p => (IsEmpty.false p.1).elim
    have h2 : G *ᵥ ψ = 0 := funext fun x => by simp [mulVec, dotProduct]
    rw [h1, mulVec_zero, h2]
    funext p
    simp [tensorState]
  let e : L → ℂ := Pi.single i₀ 1
  let A : Matrix R' R ℂ := Matrix.of fun r' r => ∑ x, star (G x i₀) * W (x, r') (i₀, r)
  refine ⟨A, fun ψ a ha => ?_⟩
  have hgram : ∀ (u v : L → ℂ) (x y : L'), ∑ r', (W *ᵥ tensorState u a) (x, r') *
      star ((W *ᵥ tensorState v a) (y, r')) =
        (∑ r, a r * star (a r)) * ((G *ᵥ u) x * star ((G *ᵥ v) y)) := by
    intro u v x y
    have h1 := congrFun (congrFun (h u v a ha) x) y
    rw [traceRight_vecMulVec_tensorState, Matrix.mul_smul, Matrix.smul_mul, mul_vecMulVec,
      vecMulVec_mul, ← star_mulVec] at h1
    simpa [traceRight, vecMulVec_apply] using h1
  have hGe : ∀ x, (G *ᵥ e) x = G x i₀ := fun x => by
    simp [e]
  let m : L' ⊕ L' → R' → ℂ := fun j r' =>
    Sum.elim (fun x => (W *ᵥ tensorState ψ a) (x, r')) (fun x => (W *ᵥ tensorState e a) (x, r')) j
  let g : L' ⊕ L' → ℂ := Sum.elim (G *ᵥ ψ) (G *ᵥ e)
  let c : L' ⊕ L' → ℂ := Sum.elim 0 fun x => star (G x i₀)
  have hm : ∀ j k, star (m k) ⬝ᵥ m j = (∑ r, a r * star (a r)) * (g j * star (g k)) := by
    have hc : ∀ (u v : L → ℂ) (x y : L'), star (fun r' => (W *ᵥ tensorState v a) (y, r')) ⬝ᵥ
        (fun r' => (W *ᵥ tensorState u a) (x, r')) =
          (∑ r, a r * star (a r)) * ((G *ᵥ u) x * star ((G *ᵥ v) y)) := by
      intro u v x y
      rw [← hgram u v x y, dotProduct]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rintro (x | x) (y | y) <;> exact hc _ _ x y
  have hsum : ∑ j, c j * g j = 1 := by
    have h1 := congrFun (congrFun hG i₀) i₀
    simp only [mul_apply, conjTranspose_apply, one_apply_eq] at h1
    simpa [c, g, Fintype.sum_sum_type, hGe] using h1
  have hw : ∑ k, c k • m k = A *ᵥ a := by
    funext r'
    simp only [RCLike.star_def, mulVec, dotProduct, tensorState, Fintype.sum_prod_type,
      Pi.single_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_irrel,
      Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Fintype.sum_sum_type, Sum.elim_inl, Pi.zero_apply,
      Finset.mul_sum, Sum.elim_inr, zero_add, of_apply, Finset.sum_mul, mul_assoc, c, m, e, A]
    rw [Finset.sum_comm]
  funext ⟨x, r'⟩
  have h1 := congrFun (eq_smul_of_star_dotProduct_eq m g c _ hm hsum (Sum.inl x)) r'
  rw [hw] at h1
  simpa [m, g, tensorState] using h1

/-- The operator form of the Uhlmann step as correctness in the sense of `starCorrect`: under
the hypothesis of `exists_mulVec_tensorState_eq_of_traceRight`, if the filter `P` maps into `S`,
then `W (1 ⊗ P) = U ⊗ A'` for some operator `A'` on the rest (Trivedi, NAT3045 (2026), Part 3,
§1.3, correctness with respect to the unitary decoder). -/
theorem mem_starCorrect_of_traceRight [DecidableEq L] {G : Matrix L' L ℂ}
    (hG : Gᴴ * G = 1) {W : Matrix (L' × R') (L × R) ℂ} {S : Submodule ℂ (R → ℂ)}
    {P : Matrix R R ℂ} (hP : ∀ b, P *ᵥ b ∈ S)
    (h : ∀ ψ φ : L → ℂ, ∀ a ∈ S,
      traceRight (vecMulVec (W *ᵥ tensorState ψ a) (star (W *ᵥ tensorState φ a))) =
        G * traceRight (vecMulVec (tensorState ψ a) (star (tensorState φ a))) * Gᴴ) :
    W ∈ starCorrect P G := by
  classical
  obtain ⟨A, hA⟩ := exists_mulVec_tensorState_eq_of_traceRight hG h
  refine ⟨A * P, ?_⟩
  ext ⟨y, r'⟩ ⟨i, r⟩
  have h1 := congrFun (hA (Pi.single i 1) (P *ᵥ Pi.single r 1) (hP _)) (y, r')
  have h2 : (W * ((1 : Matrix L L ℂ) ⊗ₖ P)) (y, r') (i, r) =
      (W *ᵥ tensorState (Pi.single i 1) (P *ᵥ Pi.single r 1)) (y, r') := by
    simp [mul_apply, mulVec, dotProduct, tensorState, Fintype.sum_prod_type, one_apply,
      Pi.single_apply]
  rw [h2, h1]
  simp only [tensorState, mulVec_single_one]
  rfl

end Uhlmann

/-! ### The unitary decoder of a stabilizer code -/

section Decoded

variable {X Y Λ Λ' K K' B : Type*} [Fintype X] [Fintype Y] [Fintype Λ] [Fintype Λ']
  [Fintype K] [Fintype K'] [Fintype B]

/-- A Kraus family `W` in the coordinates of unitary decoders: `Uout W_c Uin`, with the record
`c` of the gadget joined to the syndrome of the output as the environment (Trivedi, NAT3045
(2026), Part 3, §1.3: the faulty gadget as an incorrect unitary with an environment). -/
def decodedGadget (Uout : Matrix (Λ' × K') Y ℂ) (Uin : Matrix X (Λ × K) ℂ)
    (W : B → Matrix Y X ℂ) : Matrix (Λ' × (K' × B)) (Λ × K) ℂ :=
  Matrix.of fun p q => (Uout * W p.2.2 * Uin) (p.1, p.2.1) q

omit [Fintype Λ'] in
/-- The ideal decoder whose Kraus operators are the blocks of rows of a unitary decoder, after
the Kraus family `W`, is the partial trace of the decoded gadget. -/
theorem decodeOut_submatrix (Uout : Matrix (Λ' × K') Y ℂ) (Uin : Matrix X (Λ × K) ℂ)
    (W : B → Matrix Y X ℂ) (t t' : Λ × K → ℂ) :
    decodeOut (fun k => Uout.submatrix (fun y => (y, k)) id) W (Uin *ᵥ t) (Uin *ᵥ t') =
      traceRight (vecMulVec (decodedGadget Uout Uin W *ᵥ t)
        (star (decodedGadget Uout Uin W *ᵥ t'))) := by
  have hv : ∀ k c (s : Λ × K → ℂ) y,
      (Uout.submatrix (fun y => (y, k)) id *ᵥ (W c *ᵥ (Uin *ᵥ s))) y =
        (decodedGadget Uout Uin W *ᵥ s) (y, (k, c)) := by
    intro k c s y
    rw [mulVec_mulVec, mulVec_mulVec]
    rfl
  ext y₁ y₂
  simp only [decodeOut, traceRight, of_apply, Matrix.sum_apply, vecMulVec_apply, Pi.star_apply,
    hv, Fintype.sum_prod_type]

/-- The ideal decoder of a unitary decoder `Ud` with `Ud Uin = 1`, on inputs `Uin t`, is the
partial trace over the syndrome. -/
theorem decodeOut_submatrix_idK [DecidableEq X] [DecidableEq Λ] [DecidableEq K]
    (Ud : Matrix (Λ × K) X ℂ) (Uin : Matrix X (Λ × K) ℂ) (h : Ud * Uin = 1) (t t' : Λ × K → ℂ) :
    decodeOut (fun k => Ud.submatrix (fun y => (y, k)) id) (idK X) (Uin *ᵥ t) (Uin *ᵥ t') =
      traceRight (vecMulVec t (star t')) := by
  have hv : ∀ k (s : Λ × K → ℂ) y, ((Ud.submatrix (fun y => (y, k)) id * Uin) *ᵥ s) y =
      s (y, k) := by
    intro k s y
    have := congrFun (congrArg (· *ᵥ s) h) (y, k)
    rw [one_mulVec] at this
    exact this
  ext y₁ y₂
  simp [decodeOut_idK, traceRight, Matrix.sum_apply, vecMulVec_apply, hv]

end Decoded

section Stabilizer

open StabCode Pauli

variable {ι ι' lam lam' κ κ' B : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι']
  [DecidableEq ι'] [Fintype lam] [DecidableEq lam] [Fintype lam'] [DecidableEq lam'] [Fintype κ]
  [DecidableEq κ] [Fintype κ'] [DecidableEq κ'] [Fintype B] {S : StabCode ι} {S' : StabCode ι'}

/-- **Correctness for the ideal decoder implies correctness for the unitary decoder**
(Trivedi, NAT3045 (2026), Part 3, §1.3). Let `W` be the Kraus family of a gadget from a block of
the stabilizer code `S` to a block of `S'`, and `U` the ideal logical gate, an isometry. If on
the inputs with at most `r` errors decoding the output with the ideal decoder equals decoding
the input and applying `U`, then in the coordinates of the unitary decoders, with the records of
the gadget as environment, the gadget acts as `U` on the logical qubits tensored with an
operator `E` on the syndrome and the environment, on the inputs whose syndrome is that of an
error of weight at most `r`. -/
theorem decodedGadget_mem_starCorrect (F : S.Frame lam κ) (z : F.toLogicalFrame.ZeroState)
    (F' : S'.Frame lam' κ') (z' : F'.toLogicalFrame.ZeroState)
    {U : Matrix (lam' → F2) (lam → F2) ℂ} (hU : Uᴴ * U = 1) {W : B → Matrix (ι' → F2) (ι → F2) ℂ}
    {r : ℕ} (h : ∀ u ∈ S.errorSpace r, ∀ v ∈ S.errorSpace r,
      decodeOut (F'.decodeKraus z') W u v = U * decodeOut (F.decodeKraus z) (idK _) u v * Uᴴ) :
    decodedGadget (F'.embed z')ᴴ (F.embed z) W ∈ starCorrect (syndromeFilter F.gen r) U := by
  set P := syndromeFilter F.gen r
  have hdec : ∀ (G : S.Frame lam κ) (y : G.toLogicalFrame.ZeroState),
      G.decodeKraus y = fun s => ((G.embed y)ᴴ).submatrix (fun x => (x, s)) id :=
    fun G y => funext fun s => G.decodeKraus_eq_submatrix y s
  have hdec' : F'.decodeKraus z' = fun s => ((F'.embed z')ᴴ).submatrix (fun x => (x, s)) id :=
    funext fun s => F'.decodeKraus_eq_submatrix z' s
  have hmem : ∀ (ψ : (lam → F2) → ℂ) (b : (κ → F2) → ℂ),
      F.embed z *ᵥ tensorState ψ (P *ᵥ b) ∈ S.errorSpace r := by
    intro ψ b
    have hproj := F.projMatrix_errorSpace z r
    have h1 : F.embed z * ((1 : Matrix (lam → F2) (lam → F2) ℂ) ⊗ₖ P) =
        (S.errorSpace r).projMatrix * F.embed z := by
      rw [hproj, Matrix.mul_assoc, Matrix.mul_assoc, F.conjTranspose_embed_mul_embed z,
        Matrix.mul_one]
    have h2 : tensorState ψ (P *ᵥ b) =
        ((1 : Matrix (lam → F2) (lam → F2) ℂ) ⊗ₖ P) *ᵥ tensorState ψ b := by
      rw [kronecker_mulVec_tensorState, one_mulVec]
    rw [h2, mulVec_mulVec, h1, ← mulVec_mulVec]
    exact (S.errorSpace r).projMatrix_mulVec_mem _
  refine mem_starCorrect_of_traceRight hU (S := LinearMap.range P.mulVecLin)
    (fun b => ⟨b, rfl⟩) fun ψ φ a ha => ?_
  obtain ⟨b, rfl⟩ := ha
  have := h _ (hmem ψ b) _ (hmem φ b)
  rw [hdec', hdec F z, decodeOut_submatrix, decodeOut_submatrix_idK _ _
    (F.conjTranspose_embed_mul_embed z)] at this
  exact this

end Stabilizer

end FT
