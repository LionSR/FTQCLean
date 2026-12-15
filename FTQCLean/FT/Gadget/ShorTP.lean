/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Gadget.VerifiedPrep

/-!
# Trace preservation of Shor error correction, and fault-tolerant preparation

The Kraus families of the Shor error-correction gadget (`FT.ShorEC.gadget`) with Pauli faults are
trace preserving: `∑_c W_cᴴ W_c = 1`, that is `∑_c ‖W_c v‖² = ‖v‖²` for every input `v`. The
fault-free round with outcomes `s` acts as the orthogonal projector onto the syndrome space of
`s` (`FT.ShorEC.synProj_eq_projMatrix`), and these projectors sum to the identity
(`FT.ShorEC.sum_synProj`) since the syndrome spaces are orthogonal and span the whole space. A
Pauli fault in a round shifts the outcomes and applies a Pauli operator, which is unitary, and
the correction is a Pauli operator; summing over the outcomes of the rounds from the last one
gives the identity (`FT.sum_conjTranspose_mul_prod_ofFn`).

With this, the preparation of an encoded state by Shor error correction for the combined
stabilizer (`FT.ShorPrep.gadget`) satisfies the full condition `FT.IsFTPrep 1`
(`FT.ShorPrep.isFTPrep`): the weight `∑_c ‖W_c‖²` of `FT.ShorPrep.decodeOut_eq_smul` is one.

Source: R. Trivedi, NAT3045 lecture notes (2026), Part 3, §2.2 (the Shor gadget) and §2.3
(preparation of `|0_L⟩` by measuring `{G₁, …, G_{n−1}, Z_L}`); D. Gottesman, *Surviving as a
Quantum Computer in a Classical World*, Section 12.2 and Theorem 13.1.

## Main statements

* `FT.ShorEC.synProj_eq_projMatrix`, `FT.ShorEC.sum_synProj`: the rounds are the orthogonal
  projectors onto the syndrome spaces, and these sum to the identity.
* `FT.ShorEC.sum_conjTranspose_mul_self`: the Kraus families of the Shor gadget are trace
  preserving.
* `FT.ShorPrep.sum_conjTranspose_mul_self`: so are those of the preparation gadget.
* `FT.ShorPrep.isFTPrep`: preparation by Shor error correction satisfies `IsFTPrep 1`.
-/

open Finset Pauli Matrix
open scoped ComplexOrder

namespace FT

/-- **Trace preservation of an ordered product of instruments.** If every family `f j` of
operators indexed by `T` is trace preserving, `∑_a (f j a)ᴴ f j a = 1`, so is the family of the
ordered products `f 0 (c 0) ⋯ f (n - 1) (c (n - 1))` indexed by `c : Fin n → T`. -/
theorem sum_conjTranspose_mul_prod_ofFn {T m : Type*} [Fintype T] [Fintype m] [DecidableEq m] :
    ∀ (n : ℕ) (f : Fin n → T → Matrix m m ℂ), (∀ j, ∑ a, (f j a)ᴴ * f j a = 1) →
      ∑ c : Fin n → T, ((List.ofFn fun j ↦ f j (c j)).prod)ᴴ *
        (List.ofFn fun j ↦ f j (c j)).prod = 1
  | 0, f, _ => by simp
  | n + 1, f, hf => by
    rw [← (Fin.consEquiv fun _ ↦ T).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    simp only [Fin.consEquiv_apply, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, List.prod_cons,
      conjTranspose_mul]
    have h := sum_conjTranspose_mul_prod_ofFn n (fun j ↦ f j.succ) fun j ↦ hf j.succ
    rw [← h]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    simp only [← Matrix.mul_assoc]
    rw [← Finset.sum_mul]
    simp only [Matrix.mul_assoc _ (f 0 _)ᴴ]
    rw [← Finset.mul_sum, hf 0, Matrix.mul_one]

namespace ShorEC

variable {ι lam κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype lam] [DecidableEq lam]
  [Fintype κ] [DecidableEq κ] {S : StabCode ι} (F : S.Frame lam κ)

omit [DecidableEq lam] [Fintype κ] [DecidableEq κ] in
/-- The state `w` is a sum of states of definite syndromes. -/
theorem mem_iSup_syndromeSpace [Finite κ] (w : (ι → F2) → ℂ) : w ∈ ⨆ s, syndromeSpace F.gen s := by
  have hgen := F.isBasis.isGeneratedBy
  rw [iSup_syndromeSpace hgen.isHermitian hgen.commute]
  exact Submodule.mem_top

omit [DecidableEq lam] [DecidableEq κ] in
/-- **A fault-free round is the orthogonal projector onto a syndrome space** (Trivedi, NAT3045
(2026), Part 3, §2.2): the product of the projectors `½ (1 + (−1)^{s k} g_k)` is the projector
onto the states of syndrome `s`. -/
theorem synProj_eq_projMatrix (s : κ → F2) :
    synProj F s = (syndromeSpace F.gen s).projMatrix := by
  have hH := F.isBasis.isGeneratedBy.isHermitian
  refine ext_iff_mulVec.mpr fun w ↦ ?_
  refine Submodule.iSup_induction _ (motive := fun w ↦ synProj F s *ᵥ w =
    (syndromeSpace F.gen s).projMatrix *ᵥ w) (mem_iSup_syndromeSpace F w) ?_ (by simp) ?_
  · intro s' w hw
    rw [synProj_mulVec_of_mem F hw]
    split_ifs with hss
    · subst hss
      exact (Submodule.projMatrix_mulVec_of_mem _ hw).symm
    · set p := (syndromeSpace F.gen s).projMatrix *ᵥ w with hp
      have hpm : p ∈ syndromeSpace F.gen s := Submodule.projMatrix_mulVec_mem _ w
      have h0 : star p ⬝ᵥ p = 0 := by
        conv_lhs => rw [hp]
        rw [Submodule.star_dotProduct_projMatrix_mulVec _ hpm]
        exact star_dotProduct_eq_zero_of_mem_syndromeSpace hH hss hpm hw
      exact (dotProduct_star_self_eq_zero.mp h0).symm
  · intro x y hx hy
    rw [mulVec_add, mulVec_add, hx, hy]

omit [DecidableEq lam] in
/-- **The rounds sum to the identity** (Trivedi, NAT3045 (2026), Part 3, §2.2): the syndrome
spaces span the whole space. -/
theorem sum_synProj : ∑ s, synProj F s = 1 := by
  refine ext_iff_mulVec.mpr fun w ↦ ?_
  rw [one_mulVec]
  refine Submodule.iSup_induction _ (motive := fun w ↦ (∑ s, synProj F s) *ᵥ w = w)
    (mem_iSup_syndromeSpace F w) ?_ (by simp) ?_
  · intro s' w hw
    rw [sum_mulVec]
    simp only [synProj_mulVec_of_mem F hw]
    simp
  · intro x y hx hy
    rw [mulVec_add, hx, hy]

omit [DecidableEq lam] in
/-- A round, with its outcomes shifted by `d`, is a trace-preserving family. -/
theorem sum_conjTranspose_synProj_mul_self (d : κ → F2) :
    ∑ s, (synProj F (s + d))ᴴ * synProj F (s + d) = 1 := by
  rw [show (fun s ↦ (synProj F (s + d))ᴴ * synProj F (s + d)) =
      (fun s ↦ synProj F s) ∘ (Equiv.addRight d) by
    funext s
    simp [synProj_eq_projMatrix]]
  exact (Equiv.sum_comp (Equiv.addRight d) (synProj F)).trans (sum_synProj F)

omit [Fintype ι] in
/-- A Pauli operator is unitary. -/
theorem conjTranspose_toMatrix_mul_self [Fintype ι] (P : Pauli ι) :
    (toMatrix P)ᴴ * toMatrix P = 1 := by
  rw [conjTranspose_toMatrix, ← map_mul, inv_mul_cancel, map_one]

omit [DecidableEq lam] in
/-- **The Shor gadget is trace preserving** (Trivedi, NAT3045 (2026), Part 3, §2.2). Every Kraus
family realized by the Shor error-correction gadget with Pauli faults satisfies
`∑_c W_cᴴ W_c = 1`: the gadget is a quantum channel. -/
theorem sum_conjTranspose_mul_self {σ : Unit → ℕ} {W : Op ι κ} (hW : W ∈ gadget F σ) :
    ∑ c, (W c)ᴴ * W c = 1 := by
  obtain ⟨Φ, P, δ, -, -, -, -, rfl⟩ := exists_locOp_of_mem F hW
  let f : Fin 4 → (κ → F2) → Matrix (ι → F2) (ι → F2) ℂ := fun j a ↦
    toMatrix (P (some j.rev)) * synProj F (a + δ j.rev)
  have hf : ∀ j, ∑ a, (f j a)ᴴ * f j a = 1 := fun j ↦ by
    simp only [f, conjTranspose_mul, Matrix.mul_assoc]
    simp only [← Matrix.mul_assoc (toMatrix _)ᴴ, conjTranspose_toMatrix_mul_self,
      Matrix.one_mul]
    exact sum_conjTranspose_synProj_mul_self F _
  have key := sum_conjTranspose_mul_prod_ofFn 4 f hf
  rw [← key]
  refine Fintype.sum_bijective (fun c ↦ c ∘ Fin.rev)
    (Function.Involutive.bijective fun c ↦ by funext j; simp) _ _ fun c ↦ ?_
  rw [evalML_apply]
  simp only [locOp, corrOp, roundOp, f, List.ofFn_succ, List.ofFn_zero, List.prod_cons,
    List.prod_nil, Function.comp_apply, Matrix.mul_one]
  simp only [conjTranspose_mul, Matrix.mul_assoc]
  simp only [← Matrix.mul_assoc (toMatrix (P none))ᴴ, conjTranspose_toMatrix_mul_self,
    Matrix.one_mul]
  simp only [← Matrix.mul_assoc (toMatrix (F.dec (recSyn c)))ᴴ, conjTranspose_toMatrix_mul_self,
    Matrix.one_mul]
  rfl

end ShorEC

namespace ShorPrep

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {lam κ lam' κ' : Type*} [Fintype lam]
  [DecidableEq lam] [Fintype κ] [DecidableEq κ] [Fintype lam'] [DecidableEq lam'] [Fintype κ']
  [DecidableEq κ'] {S S' : StabCode ι} (F' : S'.Frame lam' κ')

omit [DecidableEq lam'] in
/-- **The preparation gadget is trace preserving** (Trivedi, NAT3045 (2026), Part 3, §2.3): its
Kraus families, from the one-dimensional input space, satisfy `∑_c W_cᴴ W_c = 1`. -/
theorem sum_conjTranspose_mul_self {s : ℕ} {W : ShorEC.Record κ' → Matrix (ι → F2) Unit ℂ}
    (hW : W ∈ gadget F' s) : ∑ c, (W c)ᴴ * W c = 1 := by
  obtain ⟨W', hW', v, hv, rfl⟩ := hW
  set A : Matrix (ι → F2) Unit ℂ := Matrix.of fun x _ ↦ v x
  have h : ∀ c, (W' c * A)ᴴ * (W' c * A) = Aᴴ * ((W' c)ᴴ * W' c) * A := fun c ↦ by
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  simp_rw [h]
  rw [← Matrix.sum_mul, ← Matrix.mul_sum, ShorEC.sum_conjTranspose_mul_self F' hW',
    Matrix.mul_one]
  ext ⟨⟩ ⟨⟩
  simpa [A, Matrix.mul_apply, dotProduct, mul_comm] using hv

omit [DecidableEq lam'] in
/-- The total weight `∑_c ‖W_c‖²` of the Kraus operators of the preparation gadget is one. -/
theorem sum_star_dotProduct_eq_one {s : ℕ} {W : ShorEC.Record κ' → Matrix (ι → F2) Unit ℂ}
    (hW : W ∈ gadget F' s) :
    ∑ c, star (W c *ᵥ fun _ ↦ 1) ⬝ᵥ (W c *ᵥ fun _ ↦ 1) = 1 := by
  calc ∑ c, star (W c *ᵥ fun _ ↦ 1) ⬝ᵥ (W c *ᵥ fun _ ↦ 1)
      = (∑ c, (W c)ᴴ * W c) () () := by
        simp [Matrix.sum_apply, Matrix.mul_apply, dotProduct, mulVec, mul_comm]
    _ = 1 := by rw [sum_conjTranspose_mul_self F' hW]; rfl

variable (F : S.Frame lam κ) (z : F.toLogicalFrame.ZeroState)

omit [DecidableEq lam'] in
/-- **Preparation by Shor error correction is fault tolerant** (Trivedi, NAT3045 (2026), Part 3,
§1.2, conditions (1) and (2) for preparation, and §2.3; Gottesman, Theorem 13.1). Let the
combined stabilizer `S'` contain the stabilizer `S` of the code and have as code space the line
of the encoded `|0̄⟩`. For a code of distance at least three with a table of least weight, Shor
error correction for `S'` applied to any normalized input prepares `|0̄⟩` fault tolerantly for
one fault. -/
theorem isFTPrep (hSS' : S ≤ S') (hmin : F.IsMinWeight) (hd : S.DistGE 3)
    (h0 : S'.codeSpace = ℂ ∙ (F.encoderMatrix z *ᵥ Pi.single 0 1)) :
    IsFTPrep 1 (F.codeReg z) (Pi.single 0 1) (gadget F') where
  prop s hs W hW c := by
    rw [StabCode.Frame.codeReg_err]
    exact prop F' hSS' hs hW c
  correct s hs W hW := by
    rw [StabCode.Frame.codeReg_dec, decodeOut_eq_smul F' F z hmin hd h0 hs hW,
      sum_star_dotProduct_eq_one F' hW, one_smul]

end ShorPrep

end FT
