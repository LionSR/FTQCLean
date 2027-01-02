/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Transversal.CSSGates
import FTQCLean.Stabilizer.TopologicalCodes.ColorCode
import FTQCLean.Codes.Quantum.Transversal.ReedMuller
import FTQCLean.Stabilizer.Decoding.ClusterSearch
import FTQCLean.Stabilizer.GroupAlgebra.BivariateBicycle
import FTQCLean.Cert.BitPrimitives

/-!
# The quadratic-residue `[[47, 1, 11]]` code

The binary quadratic-residue code of length `47` is a `[47, 24, 11]` cyclic code; its even-weight
subcode `C`, a `[47, 23, 12]` code spanned by the cyclic shifts of `1 + ∑_{r ∈ Q} x^r` (`Q` the
nonzero squares mod `47`), is doubly even, and `C^⊥ = C ⊕ ⟨1⟩`. The self-dual CSS code `css` of
`C` is the `[[47, 1, 11]]` code of Jain et al. (arXiv:2408.12752, Table II), with transversal
`H` and `S` (`isSelfDual`, `isDoublyEven`, `numLogical`, `distance`).

**Proof of the distance.** `G = [I | P]` generates `C`, and so does `G' = [P | I]` (with the
identity on the last `23` coordinates; `G' = M G`). A logical operator outside the stabilizer is
`1 + c` with `c ∈ C`, of weight `47 - wt(c) ≡ 3 (mod 4)`; below `11` it has weight `3` or `7`.
Then its last `24` or its first `24` coordinates have weight at most `4`, and it is determined by
them through `P`. The search `search` (all `y ∈ F₂^{24}` of weight at most `4`) shows that
`wt(y) + wt(P y)` is never `3` or `7`.
-/

open Matrix Finset

namespace QR47

/-- The rows of `P`, as bit masks. -/
def pMask : List ℕ :=
  [1684051, 3368102, 6736204, 13472408, 8558435, 1875093, 3750186, 7500372, 15000744, 13662979,
    12141653, 7027449, 14054898, 11884983, 7536957, 15073914, 14005927, 11722525, 8129641,
    16259282, 15303671, 13284797, 9230633]

/-- `P`, a `23 × 24` binary matrix. -/
def P : Matrix (Fin 23) (Fin 24) F2 :=
  Matrix.of fun i j => if (pMask.getD i 0).testBit j then 1 else 0

/-- The generator matrix `[I | P]`. -/
def G : Matrix (Fin 23) (Fin (23 + 24)) F2 :=
  Matrix.of fun i q => Fin.addCases (fun a => if a = i then 1 else 0) (fun b => P i b) q

/-- The generator matrix `[P | I]`. -/
def G' : Matrix (Fin 23) (Fin (24 + 23)) F2 :=
  Matrix.of fun i q => Fin.addCases (fun b => P i b) (fun a => if a = i then 1 else 0) q

/-- The rows of `M`, as bit masks. -/
def mMask : List ℕ :=
  [1684051, 3368102, 6736204, 5083800, 169827, 1875093, 3750186, 7500372, 6612136, 5274371,
    3753045, 7027449, 5666290, 3496375, 7536957, 6685306, 5617319, 3333917, 8129641, 7870674,
    6915063, 4896189, 842025]

/-- `M` with `G' = M G`. -/
def M : Matrix (Fin 23) (Fin 23) F2 :=
  Matrix.of fun i j => if (mMask.getD i 0).testBit j then 1 else 0

theorem G'_eq : G' = M * G := by decide +kernel

theorem G_mul_G_transpose : G * Gᵀ = 0 := by decide +kernel

theorem four_dvd_row (i : Fin 23) : 4 ∣ hammingNorm (G.row i) := by
  revert i
  decide +kernel

/-! ### The search -/

/-- The columns of `P`, as bit masks. -/
def colMask : List ℕ :=
  [7826993, 1684051, 3368102, 6736204, 3865769, 7731538, 1875093, 3750186, 7500372, 1280665,
    2561330, 5122660, 7027449, 2169795, 4339590, 7536957, 1141835, 2283670, 4567340, 8129641,
    1013475, 2026950, 4053900, 8107800]

theorem colMask_length : colMask.length = 24 := rfl

theorem colMask_get (j : Fin colMask.length) :
    colMask.get j = (SyndromePacking.bitmask 23).enc (P.col (finCongr colMask_length j)) := by
  revert j
  decide +kernel

/-- A step of the search: add a column to the syndrome and count it. -/
def step (s : ℕ × ℕ) (a : F2) (c : ℕ) : ℕ × ℕ :=
  ((SyndromePacking.bitmask 23).add s.1 ((SyndromePacking.bitmask 23).smul a c), s.2 + 1)

/-- The test at a leaf: the weight `wt(y) + wt(P y)` is neither `3` nor `7`. -/
def ok (s : ℕ × ℕ) : Bool :=
  let w := s.2 + hammingNorm ((maskVec s.1 : Fin 23 → F2))
  w != 3 && w != 7

theorem lowWeightState_step : ∀ (cols : List ℕ) (s : ℕ) (k : ℕ) (x : Fin cols.length → F2),
    lowWeightState step cols (s, k) x =
      (lowWeightState (fun s a c => (SyndromePacking.bitmask 23).add s
        ((SyndromePacking.bitmask 23).smul a c)) cols s x, k + hammingNorm x)
  | [], s, k, x => by
    simp [lowWeightState, hammingNorm]
  | c :: cs, s, k, x => by
    have ih := lowWeightState_step cs
    have hw := hammingNorm_fin_succ x
    simp only [lowWeightState]
    by_cases h0 : x 0 = 0
    · simp only [h0, ↓reduceIte] at hw ⊢
      rw [ih, hw, zero_add]
    · simp only [h0, ↓reduceIte] at hw ⊢
      rw [step, ih, hw]
      congr 1
      ring

/-- `ok`, with the weight of the syndrome counted on its mask. -/
def okPop (s : ℕ × ℕ) : Bool :=
  let w := s.2 + FTQCLean.Cert.popcountNat 23 s.1
  w != 3 && w != 7

theorem ok_eq_okPop : ok = okPop := by
  funext s
  simp only [ok, okPop, FTQCLean.Cert.popcountNat_eq_hammingNorm]
  rfl

/-- **The search**, over the words of weight at most `4` on the `24` columns of `P`. -/
theorem search : lowWeightCheck step ok [1] colMask 4 (0, 0) true = true := by
  rw [ok_eq_okPop]
  decide +kernel

theorem maskVec_enc (v : Fin 23 → F2) :
    (maskVec ((SyndromePacking.bitmask 23).enc v) : Fin 23 → F2) = v := by
  funext i
  have h := SyndromePacking.testBit_bitmask_sum v i
  simp only [i.is_lt, ↓reduceDIte, Fin.eta] at h
  unfold maskVec
  change (if (∑ j : Fin 23, (v j).val * 2 ^ (j : ℕ)).testBit i = true then 1 else 0) = v i
  rw [h]
  generalize v i = a
  revert a
  decide

/-- **`wt(y) + wt(P y)` is neither `3` nor `7`** for `wt(y) ≤ 4`. -/
theorem weight_ne (y : Fin 24 → F2) (hy : hammingNorm y ≤ 4) :
    hammingNorm y + hammingNorm (P *ᵥ y) ≠ 3 ∧ hammingNorm y + hammingNorm (P *ᵥ y) ≠ 7 := by
  have h := (lowWeightCheck_eq_true_iff' step ok (nz := [1]) (by decide) colMask 4 (0, 0)
    true).1 search (y ∘ finCongr colMask_length) (Or.inl rfl)
    (by rw [hammingNorm_comp_equiv]; exact hy)
  have e := LinearCode.lowWeightState_enc (SyndromePacking.bitmask 23) colMask
    (fun j => P.col (finCongr colMask_length j)) colMask_get 0 (y ∘ finCongr colMask_length)
  have e0 : (SyndromePacking.bitmask 23).enc 0 = 0 := by simp [SyndromePacking.bitmask]
  rw [e0] at e
  rw [lowWeightState_step, e] at h
  have hsum : (0 : Fin 23 → F2) + ∑ i, (y ∘ finCongr colMask_length) i •
      P.col (finCongr colMask_length i) = P *ᵥ y := by
    rw [zero_add]
    refine (Equiv.sum_comp (finCongr colMask_length) fun j => y j • P.col j).trans ?_
    funext i
    simp [Matrix.mulVec, dotProduct, Matrix.col, mul_comm]
  rw [hsum] at h
  simp only [ok, maskVec_enc, zero_add, hammingNorm_comp_equiv, Bool.and_eq_true, bne_iff_ne,
    ne_eq] at h
  exact h

/-! ### The code -/

/-- The self-dual CSS code of the doubly-even `[47, 23, 12]` code generated by `G`. -/
def css : CSSCode (Fin (23 + 24)) := CSSCode.ofCheck G G G_mul_G_transpose

theorem css_C_X : css.C_X = LinearCode.ofGenerator G := rfl
theorem css_C_Z : css.C_Z = LinearCode.ofGenerator G := rfl

theorem isSelfDual : css.IsSelfDual := rfl

theorem isDoublyEven : css.IsDoublyEven := by
  intro x hx
  exact four_dvd_hammingNorm_of_span (S := Set.range G.row) isSelfDual.isWeaklySelfDual_C_X
    (by rintro _ ⟨i, rfl⟩; exact four_dvd_row i) x hx

/-- A right inverse of `G`. -/
def R : Matrix (Fin (23 + 24)) (Fin 23) F2 :=
  Matrix.of fun q j => if q = Fin.castAdd 24 j then 1 else 0

theorem G_mul_R : G * R = 1 := by decide +kernel

theorem finrank_C : Module.finrank F2 (LinearCode.ofGenerator G) = 23 := by
  rw [LinearCode.finrank_ofGenerator_of_mul_eq_one G_mul_R, Fintype.card_fin]

/-- **The code encodes one qubit.** -/
theorem numLogical : css.toStabCode.numLogical = 1 := by
  have h := css.numLogical_toStabCode_add
  rw [css_C_X, css_C_Z, finrank_C, Fintype.card_fin] at h
  omega

theorem one_mem_dual : (1 : Fin (23 + 24) → F2) ∈ css.C_Z.dual := by
  rw [css_C_Z, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck]
  decide +kernel

theorem hammingNorm_one : hammingNorm (1 : Fin (23 + 24) → F2) = 47 := by decide

theorem one_notMem : (1 : Fin (23 + 24) → F2) ∉ css.C_X := by
  intro h
  have := isDoublyEven _ h
  rw [hammingNorm_one] at this
  omega

/-- The `X`-logical candidates are the stabilizers and their complements. -/
theorem C_Z_dual_eq : css.C_Z.dual = css.C_X ⊔ Submodule.span F2 {(1 : Fin (23 + 24) → F2)} := by
  have h1ne : (1 : Fin (23 + 24) → F2) ≠ 0 := fun h0 => one_notMem (h0 ▸ css.C_X.zero_mem)
  have hle : css.C_X ⊔ Submodule.span F2 {(1 : Fin (23 + 24) → F2)} ≤ css.C_Z.dual :=
    sup_le css.orth ((Submodule.span_singleton_le_iff_mem _ _).2 one_mem_dual)
  have hinf : css.C_X ⊓ Submodule.span F2 {(1 : Fin (23 + 24) → F2)} = ⊥ := by
    refine eq_bot_iff.2 fun v hv => ?_
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hv.2
    rcases F2.eq_zero_or_eq_one c with rfl | rfl
    · simp
    · rw [one_smul] at hv
      exact absurd hv.1 one_notMem
  have hd := LinearCode.finrank_dual_add_finrank css.C_Z
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq css.C_X
    (Submodule.span F2 {(1 : Fin (23 + 24) → F2)})
  rw [hinf, finrank_bot, add_zero, finrank_span_singleton h1ne] at hsup
  rw [css_C_Z, finrank_C, Fintype.card_fin] at hd
  rw [css_C_X, finrank_C] at hsup
  have hfr : Module.finrank F2 ↥(css.C_X ⊔ Submodule.span F2 {(1 : Fin (23 + 24) → F2)}) =
      Module.finrank F2 css.C_Z.dual := by
    rw [css_C_X, hsup]
    rw [css_C_Z]
    omega
  exact (Submodule.eq_of_le_of_finrank_eq hle hfr).symm

/-- The weight splits over the first `23` and the last `24` coordinates. -/
theorem hammingNorm_split (x : Fin (23 + 24) → F2) :
    hammingNorm x = hammingNorm (fun i : Fin 23 => x (Fin.castAdd 24 i)) +
      hammingNorm (fun j : Fin 24 => x (Fin.natAdd 23 j)) := by
  simp only [hammingNorm, Finset.card_filter]
  rw [Fin.sum_univ_add]

/-- The weight splits over the first `24` and the last `23` coordinates. -/
theorem hammingNorm_split' (x : Fin (24 + 23) → F2) :
    hammingNorm x = hammingNorm (fun j : Fin 24 => x (Fin.castAdd 23 j)) +
      hammingNorm (fun i : Fin 23 => x (Fin.natAdd 24 i)) := by
  simp only [hammingNorm, Finset.card_filter]
  rw [Fin.sum_univ_add]

/-- The first `24` coordinates weigh at most one more than the first `23`. -/
theorem hammingNorm_first_le (x : Fin (23 + 24) → F2) :
    hammingNorm (fun j : Fin 24 => x (Fin.castAdd 23 j)) ≤
      hammingNorm (fun i : Fin 23 => x (Fin.castAdd 24 i)) + 1 := by
  simp only [hammingNorm, Finset.card_filter]
  rw [Fin.sum_univ_castSucc]
  refine Nat.add_le_add (le_of_eq rfl) ?_
  split_ifs <;> omega

/-- A vector of `ker G` is determined by its last `24` coordinates. -/
theorem castAdd_eq_of_mulVec_eq_zero {x : Fin (23 + 24) → F2} (hx : G *ᵥ x = 0) :
    (fun i : Fin 23 => x (Fin.castAdd 24 i)) = P *ᵥ fun j : Fin 24 => x (Fin.natAdd 23 j) := by
  funext i
  have h := congrFun hx i
  simp only [G, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_add, Fin.addCases_left,
    Fin.addCases_right, Pi.zero_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte] at h
  have h' := eq_neg_of_add_eq_zero_left h
  rw [ZMod.neg_eq_self_mod_two] at h'
  simpa [Matrix.mulVec, dotProduct] using h'

/-- A vector of `ker G'` is determined by its first `24` coordinates. -/
theorem natAdd_eq_of_mulVec_eq_zero {x : Fin (24 + 23) → F2} (hx : G' *ᵥ x = 0) :
    (fun i : Fin 23 => x (Fin.natAdd 24 i)) = P *ᵥ fun j : Fin 24 => x (Fin.castAdd 23 j) := by
  funext i
  have h := congrFun hx i
  simp only [G', Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_add, Fin.addCases_left,
    Fin.addCases_right, Pi.zero_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte] at h
  have h' := eq_neg_of_add_eq_zero_right h
  rw [ZMod.neg_eq_self_mod_two] at h'
  simpa [Matrix.mulVec, dotProduct] using h'

/-- **Every `X`-logical operator outside the stabilizer has weight at least `11`.** -/
theorem xDistGE : css.XDistGE 11 := by
  intro x hx hlt
  have hker : G *ᵥ x = 0 := by
    have := hx
    rwa [css_C_Z, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck] at this
  have hker' : G' *ᵥ x = 0 := by
    rw [G'_eq, ← Matrix.mulVec_mulVec, hker, Matrix.mulVec_zero]
  rw [C_Z_dual_eq, Submodule.mem_sup] at hx
  obtain ⟨y, hy, z, hz, rfl⟩ := hx
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
  rcases F2.eq_zero_or_eq_one c with rfl | rfl
  · simpa using hy
  · exfalso
    rw [one_smul] at hlt hker hker'
    have hw := hammingNorm_one_add_add_hammingNorm y
    rw [Fintype.card_fin, add_comm (1 : Fin (23 + 24) → F2)] at hw
    obtain ⟨m, hm⟩ := isDoublyEven y hy
    have hA := hammingNorm_split (y + 1)
    have hB := hammingNorm_split' (y + 1)
    have hov := hammingNorm_first_le (y + 1)
    have eA := congrArg hammingNorm (castAdd_eq_of_mulVec_eq_zero hker)
    have eB := congrArg hammingNorm (natAdd_eq_of_mulVec_eq_zero hker')
    by_cases h4 : hammingNorm (fun j : Fin 24 => (y + 1) (Fin.natAdd 23 j)) ≤ 4
    · have hne := weight_ne _ h4
      omega
    · have h4' : hammingNorm (fun j : Fin 24 => (y + 1) (Fin.castAdd 23 j)) ≤ 4 := by omega
      have hne := weight_ne _ h4'
      omega

/-- A weight-`11` `X`-logical operator: the complement of a stabilizer of weight `36`. -/
def logicalX : Fin (23 + 24) → F2 := fun q => if (2200105158662 : ℕ).testBit q then 1 else 0

theorem logicalX_mem_dual : logicalX ∈ css.C_X.dual := by
  rw [css_C_X, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck]
  decide +kernel

theorem hammingNorm_logicalX : hammingNorm logicalX = 11 := by decide +kernel

/-- **The distance is `11`.** -/
theorem distance : css.toStabCode.distance = 11 := by
  rw [isSelfDual.distance_toStabCode]
  refine le_antisymm ?_ (CSSCode.le_xDistance_iff.2 xDistGE)
  have hle := CSSCode.xDistance_le_of_anticomm G_mul_G_transpose (x := logicalX) (z := 1)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [hammingNorm_logicalX] at hle
  exact hle

/-- Transversal `H` preserves the code space. -/
theorem transversalH_codeSpace :
    css.toStabCode.codeSpace.map (Clifford.transversalH (Fin (23 + 24))).mulVecLin =
      css.toStabCode.codeSpace :=
  isSelfDual.map_codeSpace_transversalH

/-- Transversal `S` preserves the code space. -/
theorem transversalS_codeSpace :
    css.toStabCode.codeSpace.map (Clifford.transversalS (Fin (23 + 24))).mulVecLin =
      css.toStabCode.codeSpace :=
  isSelfDual.map_codeSpace_transversalS isDoublyEven

end QR47
