/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SurfaceSplitWitness

/-!
# The `Z̄ Z̄` merge with its split as a fully witnessed `Step`, and noisy memory with `X` and `Z`

`FTQCLean.FT.SurfaceSplitWitness` gives the decoding problem of the split of the smooth
(`Z̄ Z̄`) lattice-surgery merge (`SurfaceComputation.splitProblem`: `Z` faults on the merged
patch, flips of the merged `X`-check reports, observable `X̄_merged`) and its cluster witness,
but the Hilbert-space model of the merge (`LatticeSurgery.Seam`) carried `X` faults only, so the
split was not part of a `SurfaceComputation.Step`. This file adds `Z` faults to that model.

## Main results

* `ZFrame.xMeas`: the projective measurement of a family of commuting `X` checks, as a character
  sum of `X` shifts; `ZFrame.xMeas_zph`: on a `Z`-error `Z^a` of a state fixed by the checks it
  keeps the branch exactly when the reported outcome is the syndrome `H a`.
* `LatticeSurgery.Seam.Time.throughZ_apply`, `finishedZ_apply`: **`Z` faults commute to the
  end of the noisy merge.** The rounds with data `Z` errors and noisy merged `X`-check
  measurements (`throughZ`), and the bridge readout and frame (`finishedZ`), act on an encoded
  input as a scalar times `Z^{residual}` times the `X`-only merge with the bridge outcomes
  shifted by the bridge `Z` errors; the scalar vanishes unless every `X` report is the record
  of the `Z` fault history.
* `LatticeSurgery.Seam.Time.zph_parityProj`: a residual `Z` error with zero patch `X` syndrome
  that commutes with `X̄ X̄` acts as a scalar on the image of the parity projector (it is a
  stabilizer times possibly `Z̄ Z̄`); `CSSCode.mem_C_Z_of_numLogical_one` is the code-theoretic
  step.
* `SurfaceComputation.mergeSplitStep`: **the merge with its split as a `Step`**: `X` and `Z`
  faults, noisy seam and `X`-check reports, bridge readout, final perfect `X` readout of the two
  patches, the `X` frame from the merge decoder and the `Z` frame from the split decoder
  `decZ`. Its ideal operation is the `Z̄ Z̄` parity projector for the decoded outcome; it fails
  when the merge announces a wrong parity, the `X` frame decoder fails or the split decoder
  leaves a logical residual (`SplitFails`). `mergeSplit_law` is its law.
* `SurfaceComputation.witnessed_mergeSplitStep`, `witnessed_mergeSplitStep_uniform`: it is
  witnessed, with weight the sum of the three cluster bounds, and `uniformBound c Δ p d` at
  `m = T = d - 1` for `Δ ≥ 10`, `c ≥ 36`, for cluster-halving (e.g. minimum-weight) decoders.
* `SurfaceComputation.memoryStepXZ`, `witnessed_memoryStepXZ(_uniform)`: noisy memory of two
  patches with data `X` and `Z` errors and noisy `Z`- and `X`-check reports, decoded by two
  spacetime decoders, as a witnessed `Step` (the `Z` decoding problem `memZProblem` has
  distance `m + 1` by `capZ_protects` and degree `≤ 10`).

## Model and restrictions

Phenomenological noise: Pauli `X` and `Z` data errors before each round and flips of each
reported check bit; check measurements are ideal projective measurements; the final readout of
the patches is perfect. `X` and `Z` faults are decoded independently (no `Y` correlations are
used, which is sound for a witness). The rough (`X̄ X̄`) merge with its split, the patch
rotation, unequal-size merges and circuit-level noise inside the rounds are not treated here.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World*, 2026 draft,
§17.3.3 ("Lattice Merging", "Lattice Splitting"), §17.3.5.
-/

open Finset Matrix
open ComposableFT (clusterBound)
open Toric.Extraction (bitSign sign_add)
open LatticeSurgery.Seam.Persistent (shift)

/-! ### `Z` phases, `X` shifts and a projective measurement of commuting `X` checks -/

namespace ZFrame

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The matrix of the `Z`-type Pauli operator `Z^z`: `|x⟩ ↦ (-1)^{z · x} |x⟩`. -/
noncomputable abbrev zph (z : ι → F2) : Matrix (ι → F2) (ι → F2) ℂ := Pauli.toMatrix (Pauli.ofZ z)

theorem zph_eq (z : ι → F2) : zph z = diagonal fun x => bitSign (z ⬝ᵥ x) := by
  ext x y
  by_cases h : x = y <;> simp [Pauli.toMatrix_apply, bitSign, h]

theorem zph_add (a b : ι → F2) : zph (a + b) = zph a * zph b := by
  rw [zph, GenPauli.ofZ_add, map_mul]

@[simp] theorem zph_zero : zph (0 : ι → F2) = 1 := by
  rw [zph, show (Pauli.ofZ (0 : ι → F2)) = 1 from by ext1 <;> rfl, map_one]

theorem zph_mul_comm (a b : ι → F2) : zph a * zph b = zph b * zph a := by
  rw [← zph_add, ← zph_add, add_comm]

theorem sign_sq (a : F2) : bitSign a * bitSign a = 1 := by
  rw [← sign_add, CharTwo.add_self_eq_zero]
  simp [bitSign]

/-- Moving an `X` shift past a `Z` phase costs the sign of their overlap. -/
theorem shift_mul_zph (u z : ι → F2) :
    shift u * zph z = bitSign (z ⬝ᵥ u) • (zph z * shift u) := by
  ext y x
  simp only [zph_eq, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul,
    shift, Pauli.toMatrix_apply, GenPauli.ofX_x, GenPauli.ofX_z, GenPauli.ofX_phase]
  by_cases h : y = x + u
  · subst h
    simp only [ite_true, zero_dotProduct, ZMod.val_zero, pow_zero, mul_one]
    rw [dotProduct_add, sign_add]
    rw [one_mul, mul_comm (bitSign (z ⬝ᵥ x)), ← mul_assoc, sign_sq, one_mul]
  · simp [h]

theorem shift_zph_mulVec (u z : ι → F2) (φ : (ι → F2) → ℂ) :
    shift u *ᵥ (zph z *ᵥ φ) = bitSign (z ⬝ᵥ u) • (zph z *ᵥ (shift u *ᵥ φ)) := by
  rw [Matrix.mulVec_mulVec, shift_mul_zph, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec]

theorem zph_mulVec_comm (a b : ι → F2) (φ : (ι → F2) → ℂ) :
    zph a *ᵥ (zph b *ᵥ φ) = zph b *ᵥ (zph a *ᵥ φ) := by
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, zph_mul_comm]

@[simp] theorem shift_zero' : shift (0 : ι → F2) = 1 := by
  rw [shift, show (Pauli.ofX (0 : ι → F2)) = 1 from by ext1 <;> rfl, map_one]

/-- The character sum `∑_g (-1)^{w · g} = 2^{|κ|} [w = 0]`. -/
theorem sum_bitSign_dot {κ : Type} [Fintype κ] [DecidableEq κ] (w : κ → F2) :
    ∑ g : κ → F2, bitSign (w ⬝ᵥ g) = if w = 0 then (2 : ℂ) ^ Fintype.card κ else 0 := by
  classical
  have he : ∑ g : κ → F2, bitSign (w ⬝ᵥ g) =
      ∏ v, ∑ b : F2, (-1 : ℂ) ^ ((w v).val * b.val) := by
    rw [Fintype.prod_sum]
    exact sum_congr rfl fun g _ => (Toric.Extraction.prod_character w g).symm
  rw [he]
  have single (i : F2) : ∑ b : F2, (-1 : ℂ) ^ (i.val * b.val) = if i = 0 then 2 else 0 := by
    rw [show ∀ f : F2 → ℂ, ∑ b, f b = f 0 + f 1 from fun f => Fin.sum_univ_two f]
    rcases F2.eq_zero_or_eq_one i with rfl | rfl <;>
      norm_num [show (0 : F2).val = 0 from rfl, show (1 : F2).val = 1 from rfl]
  simp_rw [single]
  by_cases h : w = 0
  · simp [h]
  · obtain ⟨v, hv⟩ := Function.ne_iff.mp h
    rw [ite_eq_right h]
    exact prod_eq_zero (mem_univ v) (ite_eq_right hv)

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- **The projective measurement of commuting `X` checks** `H` (rows of `H`) with outcome
`r`: the Lüders projector `∏_c (1 + (-1)^{r_c} X^{H_c}) / 2`, written as the average over the
products of checks `X^{Hᵀ g}`, each weighted by the character `(-1)^{r · g}`. -/
noncomputable def xMeas (H : Matrix κ ι F2) (r : κ → F2) : Matrix (ι → F2) (ι → F2) ℂ :=
  ((2 : ℂ)⁻¹ ^ Fintype.card κ) • ∑ g : κ → F2, bitSign (r ⬝ᵥ g) • shift (Hᵀ *ᵥ g)

/-- **The `X`-check measurement is complete**: its projectors sum to the identity. -/
theorem sum_xMeas (H : Matrix κ ι F2) : ∑ r, xMeas H r = 1 := by
  simp only [xMeas, ← Finset.smul_sum]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, dotProduct_comm _ _]
  have : ∀ g : κ → F2, (∑ r : κ → F2, bitSign (g ⬝ᵥ r)) • shift (Hᵀ *ᵥ g) =
      if g = 0 then (2 : ℂ) ^ Fintype.card κ • (1 : Matrix (ι → F2) (ι → F2) ℂ) else 0 := by
    intro g
    rw [sum_bitSign_dot]
    split_ifs with hg
    · subst hg
      simp
    · simp
  simp_rw [this]
  rw [Finset.sum_ite_eq']
  simp [smul_smul]

/-- **The `X`-check measurement on an eigenvector.** If every product of checks `X^{Hᵀ g}`
acts on `Φ` as the sign `(-1)^{a · g}`, the measurement keeps `Φ` exactly on the outcome
`a` and annihilates it on every other outcome. -/
theorem xMeas_eigen (H : Matrix κ ι F2) (r a : κ → F2) {Φ : (ι → F2) → ℂ}
    (hΦ : ∀ g, shift (Hᵀ *ᵥ g) *ᵥ Φ = bitSign (a ⬝ᵥ g) • Φ) :
    xMeas H r *ᵥ Φ = if r = a then Φ else 0 := by
  have hsum : (∑ g : κ → F2, bitSign (r ⬝ᵥ g) • shift (Hᵀ *ᵥ g)) *ᵥ Φ =
      (∑ g : κ → F2, bitSign ((r + a) ⬝ᵥ g)) • Φ := by
    rw [Matrix.sum_mulVec, Finset.sum_smul]
    refine sum_congr rfl fun g _ => ?_
    rw [Matrix.smul_mulVec, hΦ, smul_smul, add_dotProduct, sign_add]
  rw [xMeas, Matrix.smul_mulVec, hsum, sum_bitSign_dot, smul_smul]
  by_cases h : r = a
  · subst h
    simp [F2.vec_add_self]
  · rw [ite_eq_right (fun h' => h (by
      rw [← add_zero r, ← h', ← add_assoc, F2.vec_add_self, zero_add])), ite_eq_right h]
    simp

/-- **The `X`-check measurement after a `Z` error.** If `Φ` is stabilized by every product of
checks, then on `Z^a Φ` the measurement has the outcome `H a` (the syndrome of `a`). -/
theorem xMeas_zph (H : Matrix κ ι F2) (r : κ → F2) (a : ι → F2) {Φ : (ι → F2) → ℂ}
    (hΦ : ∀ g, shift (Hᵀ *ᵥ g) *ᵥ Φ = Φ) :
    xMeas H r *ᵥ (zph a *ᵥ Φ) = if r = H *ᵥ a then zph a *ᵥ Φ else 0 :=
  xMeas_eigen H r (H *ᵥ a) fun g => by
    rw [shift_zph_mulVec, hΦ, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

end ZFrame

/-! ### A `Z`-type operator without `X` syndrome and without `X̄` overlap is a stabilizer -/

namespace CSSCode

variable {ι : Type*} [Fintype ι]

/-- **One logical qubit leaves no room for a second `Z`-type logical class.** In a CSS code with
one logical qubit, given logical operators `xb` (`X`-type) and `zb` (`Z`-type) overlapping oddly,
a `Z`-type operator commuting with the `X` checks and with `xb` is a `Z` stabilizer. -/
theorem mem_C_Z_of_numLogical_one (C : CSSCode ι) (hk : C.toStabCode.numLogical = 1)
    {xb zb : ι → F2} (hxb : xb ∈ C.C_Z.dual) (hzb : zb ∈ C.C_X.dual) (hcross : xb ⬝ᵥ zb = 1)
    {z : ι → F2} (hz : z ∈ C.C_X.dual) (h0 : xb ⬝ᵥ z = 0) : z ∈ C.C_Z := by
  set K := C.C_X.dual ⊓ LinearCode.dual (Submodule.span F2 {xb}) with hK
  have hle : C.C_Z ≤ K := by
    intro y hy
    refine ⟨C.C_Z_le_C_X_dual hy, LinearCode.mem_dual.2 fun x hx => ?_⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
    rw [smul_dotProduct, dotProduct_comm, LinearCode.mem_dual.1 hxb y hy, smul_zero]
  have hlt : K < C.C_X.dual := by
    refine lt_of_le_of_ne inf_le_left fun h => ?_
    have hzK : zb ∈ K := h ▸ hzb
    have := LinearCode.mem_dual.1 hzK.2 xb (Submodule.mem_span_singleton_self xb)
    rw [hcross] at this
    exact one_ne_zero this
  have h1 := C.numLogical_toStabCode_add
  have h2 := LinearCode.finrank_dual_add_finrank C.C_X
  have h3 := Submodule.finrank_lt_finrank_of_lt hlt
  have heq : C.C_Z = K := Submodule.eq_of_le_of_finrank_le hle (by omega)
  rw [heq]
  refine ⟨hz, LinearCode.mem_dual.2 fun x hx => ?_⟩
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
  rw [smul_dotProduct, h0, smul_zero]

end CSSCode

namespace LatticeSurgery.Seam.Time

open ZFrame SurfaceComputation LatticeSurgery.Seam.Noise

variable {m T : ℕ}

/-! ### Stabilizers of the incoming patches and of the merged state -/

/-- The `X` checks of the two patches restricted from the merged ones. -/
theorem mergePatchHX_row (r : SurfaceMergeXCheck m) :
    (mergePatchHX m).row r = (surfaceMergeHX m).row r ∘ Sum.inl := rfl

/-- Every product of the `X` checks of the two patches is a stabilizer of the incoming code. -/
theorem ofX_mergePatchHX_mem (g : SurfaceMergeXCheck m → F2) :
    Pauli.ofX ((mergePatchHX m)ᵀ *ᵥ g) ∈ incoming m := by
  classical
  rw [Matrix.mulVec_transpose, Matrix.vecMul_eq_sum]
  induction (univ : Finset (SurfaceMergeXCheck m)) using Finset.induction_on with
  | empty => simp
  | insert c s hc ih =>
    rw [sum_insert hc, GenPauli.ofX_add]
    refine mul_mem ?_ ih
    rcases F2.eq_zero_or_eq_one (g c) with h | h
    · rw [h, zero_smul]
      simp
    · rw [h, one_smul]
      exact restrict_x c

/-- Code states of the incoming patches are fixed by every product of patch `X` checks. -/
theorem patch_stab {ψ : Early.Word m → ℂ} (hψ : ψ ∈ (incoming m).codeSpace)
    (g : SurfaceMergeXCheck m → F2) : shift ((mergePatchHX m)ᵀ *ᵥ g) *ᵥ ψ = ψ :=
  StabCode.mem_codeSpace.mp hψ _ (ofX_mergePatchHX_mem g)

/-- A product of merged `X` checks has no seam syndrome. -/
theorem syndrome_mergeHX (g : SurfaceMergeXCheck m → F2) :
    syndrome ((surfaceMergeHX m)ᵀ *ᵥ g) = 0 := by
  funext r
  change (surfaceMergeHZ m).row (.inr r) ⬝ᵥ ((surfaceMergeHX m)ᵀ *ᵥ g) = 0
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  have : surfaceMergeHX m *ᵥ (surfaceMergeHZ m).row (.inr r) = 0 := by
    funext c
    have h := congrFun (Split.syndrome_X_zero c) r
    change (surfaceMergeHZ m).row (.inr r) ⬝ᵥ (surfaceMergeHX m).row c = 0 at h
    rw [dotProduct_comm] at h
    exact h
  rw [this, zero_dotProduct]

theorem patch_mergeHX (g : SurfaceMergeXCheck m → F2) :
    patch ((surfaceMergeHX m)ᵀ *ᵥ g) = (mergePatchHX m)ᵀ *ᵥ g := rfl

theorem shift_mul_shift {ι : Type} [Fintype ι] [DecidableEq ι] (a b : ι → F2) :
    shift a * shift b = shift (a + b) := by
  rw [shift, shift, shift, ← map_mul, ← GenPauli.ofX_add]

theorem shift_comm_mulVec {ι : Type} [Fintype ι] [DecidableEq ι] (a b : ι → F2)
    (φ : (ι → F2) → ℂ) : shift a *ᵥ (shift b *ᵥ φ) = shift b *ᵥ (shift a *ᵥ φ) := by
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, shift_mul_shift, shift_mul_shift, add_comm]

/-- A product of `X` checks acts on a branch of their measurement as the sign of its outcome. -/
theorem _root_.ZFrame.shift_row_mul_xMeas {ι : Type} [Fintype ι] [DecidableEq ι] {κ : Type}
    [Fintype κ] [DecidableEq κ] (H : Matrix κ ι F2) (r g : κ → F2) :
    shift (Hᵀ *ᵥ g) * xMeas H r = bitSign (r ⬝ᵥ g) • xMeas H r := by
  have ht : ∑ h : κ → F2, bitSign (r ⬝ᵥ h) • shift (Hᵀ *ᵥ (g + h)) =
      bitSign (r ⬝ᵥ g) • ∑ h : κ → F2, bitSign (r ⬝ᵥ h) • shift (Hᵀ *ᵥ h) := by
    rw [Finset.smul_sum]
    exact Fintype.sum_equiv (Equiv.addLeft g) _ _ fun h => by
      simp only [Equiv.coe_addLeft, smul_smul, dotProduct_add, Toric.Extraction.sign_add]
      rw [← mul_assoc, ZFrame.sign_sq, one_mul]
  simp only [xMeas, Matrix.mul_smul, Finset.mul_sum, LatticeSurgery.Seam.Time.shift_mul_shift,
    ← Matrix.mulVec_add, ht, smul_comm (bitSign (r ⬝ᵥ g))]

/-- An `X` shift commutes with the measurement of commuting `X` checks. -/
theorem _root_.ZFrame.xMeas_mul_shift {ι : Type} [Fintype ι] [DecidableEq ι] {κ : Type}
    [Fintype κ] [DecidableEq κ] (H : Matrix κ ι F2) (r : κ → F2) (u : ι → F2) :
    xMeas H r * shift u = shift u * xMeas H r := by
  simp only [xMeas, Matrix.smul_mul, Matrix.mul_smul, Finset.sum_mul, Finset.mul_sum,
    LatticeSurgery.Seam.Time.shift_mul_shift, add_comm u]

/-- **The merged state is fixed by every product of merged `X` checks**: the bridges start in
`|+⟩`, the seam measurements commute with the merged `X` checks, and their restriction to the
patches is a product of patch `X` checks (Fig. 17.20). -/
theorem through_stab (h : History m T) (o : Tape m T) (i : Fin (T + 1))
    {ψ : Early.Word m → ℂ} (hψ : ψ ∈ (incoming m).codeSpace) (g : SurfaceMergeXCheck m → F2) :
    shift ((surfaceMergeHX m)ᵀ *ᵥ g) *ᵥ (through h o i *ᵥ ψ) = through h o i *ᵥ ψ := by
  rw [through_apply h o i hψ]
  split_ifs
  · rw [state, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, shift_ideal, syndrome_mergeHX, add_zero,
      Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      shift_comm_mulVec, patch_mergeHX, patch_stab hψ]
  · simp

/-! ### The seam and inherited measurements are diagonal -/

theorem list_prod_diag {ι : Type} [Fintype ι] [DecidableEq ι] :
    ∀ l : List (Matrix ι ι ℂ), (∀ A ∈ l, ∃ f, A = diagonal f) → ∃ f, l.prod = diagonal f
  | [], _ => ⟨1, by simp⟩
  | A :: l, h => by
    obtain ⟨f, hf⟩ := h A List.mem_cons_self
    obtain ⟨g, hg⟩ := list_prod_diag l fun B hB => h B (List.mem_cons_of_mem _ hB)
    exact ⟨(f * g : ι → ℂ), by rw [List.prod_cons, hf, hg, diagonal_mul_diagonal]; rfl⟩

theorem observe_diag (z : Rec m) : ∃ f, observe z = diagonal f := by
  obtain ⟨f, hf⟩ : ∃ f, Early.scanRows univ.toList (z ∘ Sum.inl) = diagonal f := by
    apply list_prod_diag
    intro A hA
    rw [List.mem_reverse, List.mem_map] at hA
    obtain ⟨j, -, rfl⟩ := hA
    rw [Early.rowBranch_eq, Bulk.read_eq, zproj]
    exact ⟨_, rfl⟩
  refine ⟨f * fun x => if syndrome x = z ∘ Sum.inr then (1 : ℂ) else 0, ?_⟩
  rw [observe, hf, Noise.reread_eq, diagonal_mul_diagonal]
  rfl

theorem observe_zph (z : Rec m) (a : DataBits m) : observe z * zph a = zph a * observe z := by
  obtain ⟨f, hf⟩ := observe_diag z
  rw [hf, zph_eq, diagonal_mul_diagonal, diagonal_mul_diagonal]
  congr 1
  funext x
  exact mul_comm _ _

theorem observe_zph_mulVec (z : Rec m) (a : DataBits m) (φ : DataBits m → ℂ) :
    observe z *ᵥ (zph a *ᵥ φ) = zph a *ᵥ (observe z *ᵥ φ) := by
  rw [Matrix.mulVec_mulVec, observe_zph, ← Matrix.mulVec_mulVec]

/-! ### The noisy merge with `Z` faults and noisy `X`-check rounds -/

/-- **The merged rounds with `Z` faults.** Round `j` of the merge: the data `X` error
`h.data j`, the data `Z` error `data z j` (on patches and bridges), the measurement of the
inherited and seam `Z` checks (true outcome `o j + h.flip j`) and the projective measurement of
the merged `X` checks, whose outcome is reported as `xo j` (true outcome `xo j + flip z j`).
The `Z` faults are the merged-site and report slots of `SurfaceComputation.SplitSlot`. -/
noncomputable def throughZ (h : History m T) (z : SplitSlot m T → F2) (o : Tape m T)
    (xo : Fin (T + 1) → SurfaceMergeXCheck m → F2) (i : Fin (T + 1)) :
    Matrix (DataBits m) (Early.Word m) ℂ :=
  Fin.induction (motive := fun _ => Matrix (DataBits m) (Early.Word m) ℂ)
    (xMeas (surfaceMergeHX m) (xo 0 + FrameDem.flip z 0) * (observe (o 0 + h.flip 0) *
      (zph (FrameDem.data z 0) * (shift (h.data 0) * attach m))))
    (fun j A => xMeas (surfaceMergeHX m) (xo j.succ + FrameDem.flip z j.succ) *
      (observe (o j.succ + h.flip j.succ) *
        (zph (FrameDem.data z j.succ.castSucc) * (shift (h.data j.succ) * A)))) i

/-- The `X`-check record of the merge is consistent with the `Z` faults through round `i`: every
reported outcome is the syndrome of the accumulated `Z` error plus its report flip. -/
def XConsistent (z : SplitSlot m T → F2) (xo : Fin (T + 1) → SurfaceMergeXCheck m → F2)
    (i : Fin (T + 1)) : Prop :=
  ∀ j ≤ i, xo j = surfaceMergeHX m *ᵥ FrameDem.acc z j.castSucc + FrameDem.flip z j

theorem xMeas_through (h : History m T) (o : Tape m T) (i : Fin (T + 1)) (r)
    (a : DataBits m) {ψ : Early.Word m → ℂ} (hψ : ψ ∈ (incoming m).codeSpace) :
    xMeas (surfaceMergeHX m) r *ᵥ (zph a *ᵥ (through h o i *ᵥ ψ)) =
      if r = surfaceMergeHX m *ᵥ a then zph a *ᵥ (through h o i *ᵥ ψ) else 0 :=
  xMeas_zph _ r a fun g => through_stab h o i hψ g

theorem add_eq_iff_eq_add {α : Type*} (u v w : α → F2) : u + v = w ↔ u = w + v := by
  constructor <;> intro h
  · rw [← h, add_assoc, F2.vec_add_self, add_zero]
  · rw [h, add_assoc, F2.vec_add_self, add_zero]

/-- **`Z` faults commute to the end of the merge.** For every fault history, `Z` fault
pattern, transcripts `o` and `xo` and round `i` there is a scalar `c` such that on every encoded
input the branch with `Z` faults is `c` times `Z^{acc}` applied to the `X`-only branch
`through h o i`, where `acc` is the accumulated `Z` error; `c` vanishes unless the `X`-check
record is consistent with the `Z` faults. -/
theorem throughZ_apply (h : History m T) (z : SplitSlot m T → F2) (o : Tape m T)
    (xo : Fin (T + 1) → SurfaceMergeXCheck m → F2) (i : Fin (T + 1)) :
    ∃ c : ℂ, (c ≠ 0 → XConsistent z xo i) ∧ ∀ ψ ∈ (incoming m).codeSpace,
      throughZ h z o xo i *ᵥ ψ = c • (zph (FrameDem.acc z i.castSucc) *ᵥ (through h o i *ᵥ ψ)) := by
  induction i using Fin.induction with
  | zero =>
    refine ⟨if xo 0 + FrameDem.flip z 0 = surfaceMergeHX m *ᵥ FrameDem.acc z 0 then 1 else 0,
      fun hc j hj => ?_, fun ψ hψ => ?_⟩
    · have hj0 : j = 0 := le_antisymm hj (Fin.zero_le _)
      subst hj0
      by_contra hne
      refine hc (ite_eq_right fun heq => hne ?_)
      exact (add_eq_iff_eq_add _ _ _).mp heq
    · change (xMeas _ _ * (observe _ * (zph _ * (shift _ * attach m)))) *ᵥ ψ = _
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        observe_zph_mulVec, Matrix.mulVec_mulVec (M := observe _)]
      change xMeas _ _ *ᵥ (zph _ *ᵥ (through h o 0 *ᵥ ψ)) = _
      rw [show (0 : Fin (T + 1)).castSucc = 0 from rfl, FrameDem.acc_zero,
        xMeas_through _ _ _ _ _ hψ]
      split_ifs <;> simp
  | succ j ih =>
    obtain ⟨c, hc, hψc⟩ := ih
    have ha' : FrameDem.acc z j.succ.castSucc =
        FrameDem.data z j.succ.castSucc + FrameDem.acc z j.castSucc.castSucc := by
      rw [FrameDem.acc_pred z j.succ.castSucc (by simp)]
      congr 2
    refine ⟨if xo j.succ + FrameDem.flip z j.succ = surfaceMergeHX m *ᵥ
        FrameDem.acc z j.succ.castSucc then
        c * bitSign (FrameDem.acc z j.castSucc.castSucc ⬝ᵥ h.data j.succ) else 0,
      fun hne k hk => ?_, fun ψ hψ => ?_⟩
    · by_cases hcond : xo j.succ + FrameDem.flip z j.succ =
          surfaceMergeHX m *ᵥ FrameDem.acc z j.succ.castSucc
      · rw [ite_eq_left hcond] at hne
        rcases lt_or_eq_of_le hk with hk | rfl
        · exact hc (left_ne_zero_of_mul hne) k (Fin.le_castSucc_iff.mpr hk)
        · exact (add_eq_iff_eq_add _ _ _).mp hcond
      · exact absurd (ite_eq_right hcond) hne
    · have e1 : throughZ h z o xo j.succ *ᵥ ψ =
          xMeas (surfaceMergeHX m) (xo j.succ + FrameDem.flip z j.succ) *ᵥ
            (observe (o j.succ + h.flip j.succ) *ᵥ (zph (FrameDem.data z j.succ.castSucc) *ᵥ
              (shift (h.data j.succ) *ᵥ (throughZ h z o xo j.castSucc *ᵥ ψ)))) := by
        simp only [Matrix.mulVec_mulVec]
        rfl
      have e2 : through h o j.succ *ᵥ ψ = observe (o j.succ + h.flip j.succ) *ᵥ
          (shift (h.data j.succ) *ᵥ (through h o j.castSucc *ᵥ ψ)) := by
        simp only [Matrix.mulVec_mulVec]
        rfl
      rw [e1, hψc ψ hψ]
      simp only [Matrix.mulVec_smul]
      rw [shift_zph_mulVec]
      simp only [Matrix.mulVec_smul]
      rw [Matrix.mulVec_mulVec (M := zph _) (N := zph _), ← zph_add, ← ha', observe_zph_mulVec,
        ← e2, xMeas_through _ _ _ _ _ hψ]
      split_ifs <;> simp [smul_smul]

/-! ### The bridge readout and the recorded frame with `Z` faults -/

theorem prefixParity_add (t u : Fin m → F2) :
    Split.prefixParity (t + u) = Split.prefixParity t + Split.prefixParity u := by
  funext r
  simp [Split.prefixParity, sum_add_distrib]

/-- The recorded frame is linear in the bridge outcomes. -/
theorem frameMask_add (t u : Fin m → F2) :
    Split.frameMask (t + u) = Split.frameMask t + Split.frameMask u := by
  rw [Split.frame_geometry, Split.frame_geometry, Split.frame_geometry, prefixParity_add]
  funext q
  rcases q with (q | q) | (q | q) <;> simp only [Sum.elim_inl, Sum.elim_inr, Pi.add_apply] <;>
    (try split_ifs) <;> simp

theorem frame_toMatrix (t : Fin m → F2) :
    Pauli.toMatrix (Split.frame t) = zph (Split.frameMask t) := rfl

/-- **A `Z` error before the bridge readout.** Its bridge part flips the read outcomes, its patch
part survives as a `Z` error on the outgoing patches. -/
theorem bridgeRead_zph (t : Fin m → F2) (F : DataBits m) :
    bridgeRead t * zph F = zph (F ∘ Sum.inl) * bridgeRead (t + F ∘ Sum.inr) := by
  ext x y
  rw [Matrix.mul_apply, Matrix.mul_apply, zph_eq, zph_eq]
  simp only [diagonal_apply, mul_ite, mul_zero, ite_mul, zero_mul, sum_ite_eq, sum_ite_eq',
    mem_univ, ite_true]
  simp only [Noise.bridgeRead]
  have hw (u : Fin m → F2) : Split.word ((Split.wordEquiv m).symm u) = u :=
    (Split.wordEquiv m).apply_symm_apply u
  rw [Split.readOp_apply, Split.readOp_apply, hw, hw]
  change _ = bitSign ((F ∘ Sum.inl) ⬝ᵥ x) * _
  split_ifs with hx
  · subst hx
    have hdot : F ⬝ᵥ y = (F ∘ Sum.inl) ⬝ᵥ (y ∘ Sum.inl) + (F ∘ Sum.inr) ⬝ᵥ (y ∘ Sum.inr) := by
      simp [dotProduct, Fintype.sum_sum_type]
    rw [hdot, add_dotProduct, sign_add, sign_add]
    ring
  · simp

/-- **The merge-and-split with `X` and `Z` faults.** After the `T + 1` rounds of `throughZ`, the
data `Z` error `data z (T + 1)` (on the bridges: errors of the bridge `X` readout; on the
patches: errors after the split), the bridge readout with reported outcomes `t`, the recorded
frame of `t` (Fig. 17.22) and the final `X` error `h.terminal`. -/
noncomputable def finishedZ (h : History m T) (z : SplitSlot m T → F2) (o : Tape m T)
    (xo : Fin (T + 1) → SurfaceMergeXCheck m → F2) (t : Fin m → F2) :
    Matrix (Early.Word m) (Early.Word m) ℂ :=
  shift h.terminal * (Pauli.toMatrix (Split.frame t) * (bridgeRead t *
    (zph (FrameDem.data z (Fin.last (T + 1))) * throughZ h z o xo (Fin.last T))))

theorem acc_last_eq (z : SplitSlot m T → F2) :
    FrameDem.final z =
      FrameDem.data z (Fin.last (T + 1)) + FrameDem.acc z (Fin.last T).castSucc := by
  rw [← FrameDem.acc_last, FrameDem.acc_pred z _ (by simp)]
  rfl

/-- **The split with `Z` faults is the `X`-only split followed by the residual `Z` error.** For
every fault history and `Z` fault pattern there is a scalar `c`, nonzero only if the `X`-check
record is consistent with the `Z` faults, such that on every encoded input the merge-and-split
with reported bridge outcomes `t` is `c` times the `Z` error `splitResidual (final z)` applied to
the `X`-only merge-and-split with the true bridge outcomes `t + (final z)|bridges`. -/
theorem finishedZ_apply (h : History m T) (z : SplitSlot m T → F2) (o : Tape m T)
    (xo : Fin (T + 1) → SurfaceMergeXCheck m → F2) (t : Fin m → F2) :
    ∃ c : ℂ, (c ≠ 0 → XConsistent z xo (Fin.last T)) ∧ ∀ ψ ∈ (incoming m).codeSpace,
      finishedZ h z o xo t *ᵥ ψ = c • (zph (splitResidual (FrameDem.final z)) *ᵥ
        (finished h o (t + FrameDem.final z ∘ Sum.inr) *ᵥ ψ)) := by
  obtain ⟨c, hc, hψc⟩ := throughZ_apply h z o xo (Fin.last T)
  set F := FrameDem.final z
  set R := splitResidual F
  refine ⟨c * bitSign (R ⬝ᵥ h.terminal), fun hne => hc (left_ne_zero_of_mul hne),
    fun ψ hψ => ?_⟩
  have hF : zph (FrameDem.data z (Fin.last (T + 1))) * zph (FrameDem.acc z (Fin.last T).castSucc) =
      zph F := by rw [← zph_add, ← acc_last_eq]
  have hframe : zph (Split.frameMask t) * zph (F ∘ Sum.inl) =
      zph R * zph (Split.frameMask (t + F ∘ Sum.inr)) := by
    rw [← zph_add, ← zph_add, frameMask_add]
    congr 1
    change _ = (F ∘ Sum.inl + Split.frameMask (F ∘ Sum.inr)) + _
    funext q
    simp only [Pi.add_apply]
    have := CharTwo.add_self_eq_zero (Split.frameMask (F ∘ Sum.inr) q)
    calc Split.frameMask t q + (F ∘ Sum.inl) q
        = (Split.frameMask t q + Split.frameMask (F ∘ Sum.inr) q +
            Split.frameMask (F ∘ Sum.inr) q) + (F ∘ Sum.inl) q := by
          rw [add_assoc _ _ (Split.frameMask _ q), this, add_zero]
      _ = _ := by ring
  rw [finishedZ, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, hψc ψ hψ]
  simp only [Matrix.mulVec_smul]
  rw [Matrix.mulVec_mulVec (M := zph _) (N := zph _), hF, Matrix.mulVec_mulVec (M := bridgeRead t),
    bridgeRead_zph, ← Matrix.mulVec_mulVec, frame_toMatrix, Matrix.mulVec_mulVec (M := zph _),
    hframe, ← Matrix.mulVec_mulVec, ← frame_toMatrix, shift_zph_mulVec, smul_smul, finished,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]

/-! ### A `Z` residual commuting with the patch `X` checks and with `X̄_L X̄_R` -/

/-- `Z̄_L Z̄_R` acts on the image of the parity projector `P_b` as the sign `(-1)^b`. -/
theorem zph_mask_mul_parityProj (b : F2) :
    zph (mask m) * Split.parityProj m b = bitSign b • Split.parityProj m b := by
  have hsq : zph (mask m) * zph (mask m) = 1 := by rw [← zph_add, F2.vec_add_self, zph_zero]
  rw [Split.parityProj, logical_ZZ, Pauli.measProj]
  rcases F2.eq_zero_or_eq_one b with rfl | rfl
  · rw [Pauli.signed_zero, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, hsq]
    simp [bitSign, add_comm]
  · rw [Pauli.signed_one, Pauli.toMatrix_neg, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one,
      Matrix.mul_neg, hsq]
    simp only [bitSign, show (1 : F2).val = 1 from rfl, pow_one, neg_smul, one_smul, smul_add,
      smul_neg]
    abel

theorem mergePatchHX_row_inl (r : Fin m × Fin (m + 1)) :
    (mergePatchHX m).row (.inl r) =
      Sum.elim ((hgpHX (openRepCheck m) (openRepCheck m)).row r) 0 := by
  funext q
  rcases r with ⟨i, c⟩
  rcases q with q | q <;> rfl

theorem mergePatchHX_row_inr (r : Fin m × Fin (m + 1)) :
    (mergePatchHX m).row (.inr r) =
      Sum.elim (0 : SurfaceQubit m → F2) ((hgpHX (openRepCheck m) (openRepCheck m)).row r) := by
  funext q
  rcases r with ⟨i, c⟩
  rcases q with q | q <;> rfl

theorem mem_dual_C_X_iff (y : SurfaceQubit m → F2) :
    y ∈ (surfaceCode m).C_X.dual ↔ hgpHX (openRepCheck m) (openRepCheck m) *ᵥ y = 0 := by
  rw [surfaceCode, CSSCode.hgp, CSSCode.ofCheck_C_X, LinearCode.dual_ofGenerator,
    LinearCode.mem_ofCheck]

/-- The halves of a `Z` operator without patch `X` syndrome commute with the `X` checks of their
patch. -/
theorem halves_mem_dual {z : Early.Word m} (hX : mergePatchHX m *ᵥ z = 0) :
    z ∘ Sum.inl ∈ (surfaceCode m).C_X.dual ∧ z ∘ Sum.inr ∈ (surfaceCode m).C_X.dual := by
  rw [mem_dual_C_X_iff, mem_dual_C_X_iff]
  constructor
  · funext r
    have h := congrFun hX (.inl r)
    rw [Matrix.mulVec] at h
    dsimp only at h
    rw [← Matrix.row_apply' (mergePatchHX m), mergePatchHX_row_inl] at h
    simpa [dotProduct, Fintype.sum_sum_type, Matrix.mulVec] using h
  · funext r
    have h := congrFun hX (.inr r)
    rw [Matrix.mulVec] at h
    dsimp only at h
    rw [← Matrix.row_apply' (mergePatchHX m), mergePatchHX_row_inr] at h
    simpa [dotProduct, Fintype.sum_sum_type, Matrix.mulVec] using h

/-- **A `Z` residual that commutes with every patch `X` check and with `X̄_L X̄_R` acts as a
scalar on the image of the parity projector** (on encoded inputs): it is a `Z` stabilizer of the
two patches, possibly times `Z̄_L Z̄_R`, whose eigenvalue the parity projector fixes. -/
theorem zph_parityProj {z : Early.Word m} (hX : mergePatchHX m *ᵥ z = 0)
    (hL : z ⬝ᵥ Sum.elim (surfaceXLog m) (surfaceXLog m) = 0) (b : F2) :
    ∃ κ : ℂ, ∀ ψ ∈ (incoming m).codeSpace,
      zph z *ᵥ (Split.parityProj m b *ᵥ ψ) = κ • (Split.parityProj m b *ᵥ ψ) := by
  obtain ⟨hzL, hzR⟩ := halves_mem_dual hX
  set a := surfaceXLog m ⬝ᵥ (z ∘ Sum.inl)
  have haR : surfaceXLog m ⬝ᵥ (z ∘ Sum.inr) = a := by
    have h : (z ∘ Sum.inl) ⬝ᵥ surfaceXLog m + (z ∘ Sum.inr) ⬝ᵥ surfaceXLog m = 0 := by
      simpa [dotProduct, Fintype.sum_sum_type] using hL
    rw [dotProduct_comm, show a = (z ∘ Sum.inl) ⬝ᵥ surfaceXLog m from dotProduct_comm _ _]
    exact (CharTwo.add_eq_zero.mp h).symm
  have hk := numLogical_surfaceCode m
  have hcL : z ∘ Sum.inl + a • surfaceZLogRight m ∈ (surfaceCode m).C_Z :=
    CSSCode.mem_C_Z_of_numLogical_one _ hk (surfaceXLog_mem_dual_C_Z m)
      (surfaceZLogRight_mem_dual_C_X m) (surfaceXLog_dotProduct_surfaceZLogRight m)
      (add_mem hzL (Submodule.smul_mem _ a (surfaceZLogRight_mem_dual_C_X m)))
      (by rw [dotProduct_add, dotProduct_smul, surfaceXLog_dotProduct_surfaceZLogRight,
        smul_eq_mul, mul_one, CharTwo.add_self_eq_zero])
  have hcR : z ∘ Sum.inr + a • surfaceZLogLeft m ∈ (surfaceCode m).C_Z :=
    CSSCode.mem_C_Z_of_numLogical_one _ hk (surfaceXLog_mem_dual_C_Z m)
      (surfaceZLogLeft_mem_dual_C_X m) (surfaceXLog_dotProduct_surfaceZLogLeft m)
      (add_mem hzR (Submodule.smul_mem _ a (surfaceZLogLeft_mem_dual_C_X m)))
      (by rw [dotProduct_add, dotProduct_smul, surfaceXLog_dotProduct_surfaceZLogLeft,
        smul_eq_mul, mul_one, haR, CharTwo.add_self_eq_zero])
  have hstab : Pauli.ofZ (z + a • mask m) ∈ incoming m := by
    refine StabCode.mem_sumBlock.mpr ⟨_, CSSCode.ofZ_mem_toStabCode hcL, _,
      CSSCode.ofZ_mem_toStabCode hcR, ?_⟩
    ext1
    · funext q; cases q <;> rfl
    · funext q; cases q <;> rfl
    · rfl
  have hsplit : zph z = zph (z + a • mask m) * zph (a • mask m) := by
    rw [← zph_add, add_assoc, F2.vec_add_self, add_zero]
  refine ⟨if a = 0 then 1 else bitSign b, fun ψ hψ => ?_⟩
  have hφ := Split.projected_mem b hψ
  rw [hsplit, ← Matrix.mulVec_mulVec]
  rcases F2.eq_zero_or_eq_one a with ha | ha
  · rw [ha, zero_smul, zph_zero, Matrix.one_mulVec, ite_eq_left rfl, one_smul, add_zero]
    exact StabCode.mem_codeSpace.mp hφ _ (by simpa [ha] using hstab)
  · rw [ha, one_smul, Matrix.mulVec_mulVec (M := zph (mask m)), zph_mask_mul_parityProj,
      Matrix.smul_mulVec, Matrix.mulVec_smul, ite_eq_right one_ne_zero]
    refine congrArg _ ?_
    exact StabCode.mem_codeSpace.mp hφ _ (by simpa [ha] using hstab)

end LatticeSurgery.Seam.Time

/-! ### The fault-tolerant merge-and-split with `X` and `Z` faults as a `Step` -/

namespace SurfaceComputation

open LatticeSurgery LatticeSurgery.Seam LatticeSurgery.Seam.Noise LatticeSurgery.Seam.Time
  LatticeSurgery.Seam.Time.Detector ZFrame

variable {m T : ℕ}

/-- **The perfect `X` readout of the two outgoing patches** with outcome `w` (one bit per merged
`X` check, restricted to the patches). -/
noncomputable def xSynProj (w : SurfaceMergeXCheck m → F2) :
    Matrix (Early.Word m) (Early.Word m) ℂ :=
  xMeas (mergePatchHX m) w

theorem xSynProj_zph (w : SurfaceMergeXCheck m → F2) (R : Early.Word m) {φ : Early.Word m → ℂ}
    (hφ : φ ∈ (incoming m).codeSpace) :
    xSynProj w *ᵥ (zph R *ᵥ φ) = if w = mergePatchHX m *ᵥ R then zph R *ᵥ φ else 0 :=
  xMeas_zph _ w R fun g => patch_stab hφ g

/-- The record of the merged `X` checks as seen by the `Z`-frame decoder: the `T + 1` noisy
rounds `xo`, then the perfect `X` readout `w` of the outgoing patches. -/
def zRecord (xo : Fin (T + 1) → SurfaceMergeXCheck m → F2) (w : SurfaceMergeXCheck m → F2) :
    Fin (T + 2) → SurfaceMergeXCheck m → F2 :=
  fun i => if h : i.val < T + 1 then xo ⟨i.val, h⟩ else w

/-- The detectors of the `Z` frame computed from the record. -/
def zDetect (xo : Fin (T + 1) → SurfaceMergeXCheck m → F2) (w : SurfaceMergeXCheck m → F2) :
    Fin (T + 2) × SurfaceMergeXCheck m → F2 :=
  FrameDem.detect T (zRecord xo w)

/-- **The `Z`-frame decoder sees only the record.** On every `X`-check record consistent with
the `Z` faults `z` and the true final outcome, the detectors computed from the record are the
detectors of `z` in `splitProblem`. -/
theorem zDetect_eq {z : SplitSlot m T → F2} {xo : Fin (T + 1) → SurfaceMergeXCheck m → F2}
    (hx : XConsistent z xo (Fin.last T)) :
    zDetect xo (surfaceMergeHX m *ᵥ FrameDem.final z) = (splitProblem m T).H *ᵥ z := by
  rw [zDetect, show (splitProblem m T).H = FrameDem.detMat (surfaceMergeHX m) T from rfl,
    ← FrameDem.detect_record]
  congr 1
  funext i c
  unfold zRecord FrameDem.record
  split_ifs with hi
  · rw [hx ⟨i.val, hi⟩ (Fin.le_last _)]
    simp [FrameDem.flipE, hi]
  · have hi' : i = Fin.last (T + 1) := Fin.ext (by simp; omega)
    subst hi'
    rw [FrameDem.acc_last]
    simp [FrameDem.flipE]

theorem splitResidual_add (g g' : SurfaceMergeQubit m → F2) :
    splitResidual (g + g') = splitResidual g + splitResidual g' := by
  unfold splitResidual
  rw [show (g + g') ∘ Sum.inr = g ∘ Sum.inr + g' ∘ Sum.inr from rfl, frameMask_add]
  funext q
  simp only [Pi.add_apply, Function.comp_apply]
  ring

/-- The `Z` correction computed from the record: the residual frame of the decoder's estimate. -/
noncomputable def zCorrection (decZ : Decoder (splitProblem m T))
    (xo : Fin (T + 1) → SurfaceMergeXCheck m → F2) (w : SurfaceMergeXCheck m → F2) :
    Early.Word m :=
  splitResidual (FrameDem.final (decZ.decode (zDetect xo w)))

/-- **The Kraus operator of the spacetime `Z`-frame decoder**: the perfect `X` readout `w` of the
outgoing patches, then the `Z` correction computed from the whole record. -/
noncomputable def zFrameKraus (decZ : Decoder (splitProblem m T))
    (xo : Fin (T + 1) → SurfaceMergeXCheck m → F2) (w : SurfaceMergeXCheck m → F2) :
    Matrix (Early.Word m) (Early.Word m) ℂ :=
  zph (zCorrection decZ xo w) * xSynProj w

/-- **The failure event of the `Z`-frame decoder** on the `Z` fault pattern `z`. -/
def SplitFails (decZ : Decoder (splitProblem m T)) (z : SplitSlot m T → F2) : Prop :=
  (splitProblem m T).L *ᵥ (z + decZ.decode ((splitProblem m T).H *ᵥ z)) ≠ 0

/-- **The `Z`-frame decoder on a branch of the split.** If the consistent decoder does not fail on
`z` and the `X`-check record is consistent with `z`, then, on the state left by the merge (the
`Z` residual `splitResidual (final z)` on the image of the parity projector of an encoded input),
the decoder returns a scalar multiple of the projected input, uniformly over inputs. -/
theorem zFrameKraus_apply {decZ : Decoder (splitProblem m T)} (hZ : decZ.IsConsistent)
    {z : SplitSlot m T → F2} (good : ¬ SplitFails decZ z)
    {xo : Fin (T + 1) → SurfaceMergeXCheck m → F2} (hx : XConsistent z xo (Fin.last T))
    (w : SurfaceMergeXCheck m → F2) (b : F2) :
    ∃ κ : ℂ, ∀ ψ ∈ (incoming m).codeSpace,
      zFrameKraus decZ xo w *ᵥ (zph (splitResidual (FrameDem.final z)) *ᵥ
        (Split.parityProj m b *ᵥ ψ)) = κ • (Split.parityProj m b *ᵥ ψ) := by
  set R := splitResidual (FrameDem.final z)
  by_cases hw : w = mergePatchHX m *ᵥ R
  · have hw' : w = surfaceMergeHX m *ᵥ FrameDem.final z := by
      rw [hw, mergePatchHX_splitResidual]
    set e := z + decZ.decode ((splitProblem m T).H *ᵥ z)
    have hres := split_residual hZ z
    have hL : (splitProblem m T).L *ᵥ e = 0 := not_not.mp good
    have hcorr : zCorrection decZ xo w + R = splitResidual (FrameDem.final e) := by
      rw [zCorrection, hw', zDetect_eq hx, ← splitResidual_add, ← FrameDem.final_add, add_comm]
    obtain ⟨κ, hκ⟩ := zph_parityProj hres.1 (hres.2.mp hL) b
    refine ⟨κ, fun ψ hψ => ?_⟩
    rw [zFrameKraus, ← Matrix.mulVec_mulVec, xSynProj_zph _ _ (Split.projected_mem b hψ),
      ite_eq_left hw, Matrix.mulVec_mulVec, ← zph_add, hcorr]
    exact hκ ψ hψ
  · refine ⟨0, fun ψ hψ => ?_⟩
    rw [zFrameKraus, ← Matrix.mulVec_mulVec, xSynProj_zph _ _ (Split.projected_mem b hψ),
      ite_eq_right hw, Matrix.mulVec_zero, zero_smul]

/-- The `X`-frame decoder commutes with a `Z` error up to a sign. -/
theorem frameKraus_zph (dec : Decoder (outProblem m T)) (o : Tape m T) (w : Early.OldWord m)
    (R : Early.Word m) (v : Early.Word m → ℂ) :
    frameKraus dec o w *ᵥ (zph R *ᵥ v) =
      bitSign (R ⬝ᵥ frameCorrection dec o w) • (zph R *ᵥ (frameKraus dec o w *ᵥ v)) := by
  have hdiag : synProj w * zph R = zph R * synProj w := by
    rw [synProj, zph_eq, diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1
    funext x
    exact mul_comm _ _
  rw [frameKraus, ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec (M := synProj w), hdiag,
    ← Matrix.mulVec_mulVec, shift_zph_mulVec, ← Matrix.mulVec_mulVec]

/-- **The outgoing-state law of the merge-and-split with `X` and `Z` faults.** If the decoded
parity cannot be wrong, the `X`-frame decoder does not fail on the `X` faults `f` and the
consistent `Z`-frame decoder does not fail on the `Z` faults `z`, then on every transcript (seam
and inherited reports `o`, merged `X` reports `xo`, bridge outcomes `t`, final syndromes `w`,
`wx`) the whole branch acts on the code space as a scalar multiple of the projector onto the
**decoded** eigenvalue of `Z̄_L Z̄_R`, with **no outgoing frame of either type**. -/
theorem mergeSplit_law (alg : Selection) (dec : Decoder (outProblem m T))
    {decZ : Decoder (splitProblem m T)} (hZ : decZ.IsConsistent) {f : Slot m T → F2}
    {z : SplitSlot m T → F2} (hgood : ¬ Bad alg (history f)) (hframe : ¬ FrameFails dec f)
    (hsplit : ¬ SplitFails decZ z) (o : Tape m T) (xo : Fin (T + 1) → SurfaceMergeXCheck m → F2)
    (t : Fin m → F2) (w : Early.OldWord m) (wx : SurfaceMergeXCheck m → F2) :
    ∃ κ : ℂ, ∀ ψ ∈ (incoming m).codeSpace,
      (zFrameKraus decZ xo wx * (frameKraus dec o w * finishedZ (history f) z o xo t)) *ᵥ ψ =
        κ • (Split.parityProj m (alg.label o) *ᵥ ψ) := by
  obtain ⟨c, hc, hψc⟩ := finishedZ_apply (history f) z o xo t
  by_cases hc0 : c = 0
  · refine ⟨0, fun ψ hψ => ?_⟩
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hψc ψ hψ, hc0]
    simp
  have hx := hc hc0
  by_cases hfit : o = tape (history f) (seed (history f) o)
  swap
  · refine ⟨0, fun ψ hψ => ?_⟩
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hψc ψ hψ,
      good_branch alg _ hgood o _ hψ, ite_eq_right hfit]
    simp
  obtain ⟨κz, hκz⟩ := zFrameKraus_apply hZ hsplit hx wx (alg.label o)
  refine ⟨c * Split.scalar (seed (history f) o + syndrome (lastData (history f)))
      (t + FrameDem.final z ∘ Sum.inr) *
      bitSign (splitResidual (FrameDem.final z) ⬝ᵥ frameCorrection dec o w) *
      (if Early.oldWord (outgoing (history f)) = w then 1 else 0) * κz, fun ψ hψ => ?_⟩
  have key := frameKraus_shift dec hframe (seed (history f) o) w
    (Split.projected_mem (alg.label o) hψ)
  rw [← hfit] at key
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hψc ψ hψ,
    good_branch alg _ hgood o _ hψ, ite_eq_left hfit]
  simp only [Matrix.mulVec_smul]
  rw [frameKraus_zph, key]
  simp only [Matrix.mulVec_smul]
  rw [hκz ψ hψ]
  simp only [smul_smul]
  congr 1
  ring

variable {Ω : Type*}

/-- **The fault-tolerant `Z̄ Z̄` merge-and-split with `X` and `Z` faults**, as a `Step`: the
noisy merge with `X` faults at the slots `loc ω` (`LatticeSurgery.Seam.Time.History`) and `Z`
faults at the slots `zloc ω` (`SplitSlot`: data `Z` errors on the merged sites before every
round, after the last round and on the bridges before their readout, and flips of the merged
`X` reports), the noisy measurement of the merged `X` checks in every round (reports `xo ω`),
the split (bridge outcomes `t ω`) with its recorded frame, the perfect `Z` readout (`w ω`) with
the spacetime `X`-frame decoder `dec`, and the perfect `X` readout (`wx ω`) with the spacetime
`Z`-frame decoder `decZ`. Ideal operation: the projector onto the decoded eigenvalue of
`Z̄_L Z̄_R`. It fails when the parity can be decoded wrongly or either frame decoder fails. -/
noncomputable def mergeSplitStep (alg : Selection) (dec : Decoder (outProblem m T))
    (decZ : Decoder (splitProblem m T)) (hZ : decZ.IsConsistent)
    (loc : Ω → Finset (Slot m T)) (zloc : Ω → Finset (SplitSlot m T)) (o : Ω → Tape m T)
    (xo : Ω → Fin (T + 1) → SurfaceMergeXCheck m → F2) (t : Ω → Fin m → F2)
    (w : Ω → Early.OldWord m) (wx : Ω → SurfaceMergeXCheck m → F2) :
    Step Ω (Early.Word m) (incoming m).codeSpace where
  op ω := zFrameKraus decZ (xo ω) (wx ω) * (frameKraus dec (o ω) (w ω) *
    finishedZ (mergeHistory loc ω) (F2.indicator (zloc ω)) (o ω) (xo ω) (t ω))
  ideal ω := Split.parityProj m (alg.label (o ω))
  fails ω := mergeZZFails alg loc ω ∨ FrameFails dec (F2.indicator (loc ω)) ∨
    SplitFails decZ (F2.indicator (zloc ω))
  needs _ := True
  law ω hf _ := by
    simp only [not_or] at hf
    exact mergeSplit_law alg dec hZ ((mergeZZFails_iff_bad alg loc ω).not.mp hf.1) hf.2.1 hf.2.2
      (o ω) (xo ω) (t ω) (w ω) (wx ω)
  maps _ ψ hψ := Split.projected_mem _ hψ

variable {Loc : Type*} {path : Ω → Finset Loc}

/-- **The merge-and-split with `X` and `Z` faults is witnessed**: the parity, the outgoing `X`
frame and the outgoing `Z` frame, with weight
`clusterBound V 10 (distance m T) p + clusterBound V 10 (m + 1) p + clusterBound V' 10 (m + 1) p`,
`V = |Slot m T|`, `V' = |SplitSlot m T|`, on the union of the two families of locations. -/
theorem witnessed_mergeSplitStep (alg : Selection)
    (dec : Decoder (outProblem m T)) (hdec : dec.IsClusterHalving)
    (decZ : Decoder (splitProblem m T)) (hdecZ : decZ.IsClusterHalving)
    (emb : Slot m T ↪ Loc) (embZ : SplitSlot m T ↪ Loc) [DecidableEq Loc]
    {p : ℝ} (hp : 0 ≤ p) (hr : 2 * Real.exp 1 * 10 * Real.sqrt p < 1)
    (loc : Ω → Finset (Slot m T)) (hloc : ∀ ω, (loc ω).map emb ⊆ path ω)
    (zloc : Ω → Finset (SplitSlot m T)) (hzloc : ∀ ω, (zloc ω).map embZ ⊆ path ω)
    (o : Ω → Tape m T) (xo : Ω → Fin (T + 1) → SurfaceMergeXCheck m → F2) (t : Ω → Fin m → F2)
    (w : Ω → Early.OldWord m) (wx : Ω → SurfaceMergeXCheck m → F2) :
    Witnessed path (fun _ => p) (univ.map emb ∪ univ.map embZ)
      (mergeSplitStep alg dec decZ hdecZ.1 loc zloc o xo t w wx).fails
      (clusterBound (Fintype.card (Slot m T)) 10 (LatticeSurgery.Seam.Time.distance m T) p +
        clusterBound (Fintype.card (Slot m T)) 10 (m + 1) p +
        clusterBound (Fintype.card (SplitSlot m T)) 10 (m + 1) p) := by
  classical
  have hX := witnessed_mergeStepFT alg dec hdec emb hp hr loc hloc o t w
  have hZw := witnessed_split decZ hdecZ embZ hp hr zloc hzloc
  refine (hX.or (fun _ => hp) hZw).mono subset_rfl (fun ω h => ?_) le_rfl
  rcases h with h | h | h
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr h)
  · exact Or.inr h

/-- **The merge-and-split at distance `d` has the uniform bound** (`m = T = d - 1`, `Δ ≥ 10`,
`c ≥ 36`). -/
theorem witnessed_mergeSplitStep_uniform (alg : Selection) {d : ℕ} (hd : 1 ≤ d)
    (dec : Decoder (outProblem (d - 1) (d - 1))) (hdec : dec.IsClusterHalving)
    (decZ : Decoder (splitProblem (d - 1) (d - 1))) (hdecZ : decZ.IsClusterHalving)
    (emb : Slot (d - 1) (d - 1) ↪ Loc) (embZ : SplitSlot (d - 1) (d - 1) ↪ Loc) [DecidableEq Loc]
    {Δ : ℕ} (hΔ : 10 ≤ Δ) {c : ℝ} (hc : 36 ≤ c) {p : ℝ} (hp : 0 ≤ p)
    (hr : 2 * Real.exp 1 * Δ * Real.sqrt p < 1)
    (loc : Ω → Finset (Slot (d - 1) (d - 1))) (hloc : ∀ ω, (loc ω).map emb ⊆ path ω)
    (zloc : Ω → Finset (SplitSlot (d - 1) (d - 1))) (hzloc : ∀ ω, (zloc ω).map embZ ⊆ path ω)
    (o : Ω → Tape (d - 1) (d - 1)) (xo : Ω → Fin (d - 1 + 1) → SurfaceMergeXCheck (d - 1) → F2)
    (t : Ω → Fin (d - 1) → F2) (w : Ω → Early.OldWord (d - 1))
    (wx : Ω → SurfaceMergeXCheck (d - 1) → F2) :
    Witnessed path (fun _ => p) (univ.map emb ∪ univ.map embZ)
      (mergeSplitStep alg dec decZ hdecZ.1 loc zloc o xo t w wx).fails
      (uniformBound c Δ p d) := by
  classical
  have hX := witnessed_mergeStepFT_uniform (path := path) alg hd dec hdec emb hΔ le_rfl hp hr
    loc hloc o t w
  have hZw := witnessed_split_uniform (path := path) hd decZ hdecZ embZ hΔ le_rfl hp hr zloc hzloc
  refine (hX.or (fun _ => hp) hZw).mono subset_rfl (fun ω h => ?_) ?_
  · rcases h with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  · rw [uniformBound_add]
    exact uniformBound_mono (by linarith) hr

end SurfaceComputation

/-! ### Noisy memory with `X` and `Z` faults as a `Step` -/

namespace SurfaceComputation

open LatticeSurgery LatticeSurgery.Seam LatticeSurgery.Seam.Noise LatticeSurgery.Seam.Time
  LatticeSurgery.Seam.Time.Detector ZFrame

variable {m T : ℕ}

/-- Every `X` check of the two patches has weight at most `4`. -/
theorem mergePatchHX_rowWeightLe (m : ℕ) : (mergePatchHX m).RowWeightLe 4 := by
  intro k
  rcases k with k | k
  · rw [mergePatchHX_row_inl, hammingNorm_sum_elim, hammingNorm_zero, add_zero]
    exact rowWeightLe_hgpHX_openRepCheck m k
  · rw [mergePatchHX_row_inr, hammingNorm_sum_elim, hammingNorm_zero, zero_add]
    exact rowWeightLe_hgpHX_openRepCheck m k

/-- Every qubit of the two patches lies in at most `2` of their `X` checks. -/
theorem mergePatchHX_colWeightLe (m : ℕ) : (mergePatchHX m).ColWeightLe 2 := by
  intro q
  rcases q with q | q
  · have : (mergePatchHX m).col (.inl q) =
        Sum.elim ((hgpHX (openRepCheck m) (openRepCheck m)).col q) 0 := by
      funext k
      rcases k with k | k
      · exact congrFun (mergePatchHX_row_inl k) (.inl q)
      · exact congrFun (mergePatchHX_row_inr k) (.inl q)
    rw [this, hammingNorm_sum_elim, hammingNorm_zero, add_zero]
    exact colWeightLe_hgpHX_openRepCheck m q
  · have : (mergePatchHX m).col (.inr q) =
        Sum.elim (0 : Fin m × Fin (m + 1) → F2)
          ((hgpHX (openRepCheck m) (openRepCheck m)).col q) := by
      funext k
      rcases k with k | k
      · exact congrFun (mergePatchHX_row_inl k) (.inr q)
      · exact congrFun (mergePatchHX_row_inr k) (.inr q)
    rw [this, hammingNorm_sum_elim, hammingNorm_zero, zero_add]
    exact colWeightLe_hgpHX_openRepCheck m q

/-- The `Z`-type observables of the two patches: their product vanishes exactly on `Z`
stabilizers of both patches. -/
noncomputable def capLZ (m : ℕ) :
    Matrix (Fin (Module.finrank F2 (surfaceCode m).C_Z.dual) ⊕
      Fin (Module.finrank F2 (surfaceCode m).C_Z.dual)) (Patches m) F2 :=
  Matrix.fromBlocks (surfaceCode m).zLogicalMatrix 0 0 (surfaceCode m).zLogicalMatrix

theorem capLZ_mulVec_eq_zero_iff (x : Early.Word m) :
    capLZ m *ᵥ x = 0 ↔ x ∘ Sum.inl ∈ (surfaceCode m).C_Z ∧ x ∘ Sum.inr ∈ (surfaceCode m).C_Z := by
  rw [← CSSCode.zLogicalMatrix_mulVec_eq_zero_iff, ← CSSCode.zLogicalMatrix_mulVec_eq_zero_iff]
  have e : capLZ m *ᵥ x = Sum.elim ((surfaceCode m).zLogicalMatrix *ᵥ (x ∘ Sum.inl))
      ((surfaceCode m).zLogicalMatrix *ᵥ (x ∘ Sum.inr)) := by
    funext j
    rcases j with j | j <;>
      simp [capLZ, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks]
  rw [e]
  constructor
  · intro h
    exact ⟨funext fun j => congrFun h (.inl j), funext fun j => congrFun h (.inr j)⟩
  · rintro ⟨h1, h2⟩
    funext j
    rcases j with j | j
    · exact congrFun h1 j
    · exact congrFun h2 j

theorem ofZ_mem_incoming {x : Early.Word m} (h1 : x ∘ Sum.inl ∈ (surfaceCode m).C_Z)
    (h2 : x ∘ Sum.inr ∈ (surfaceCode m).C_Z) : Pauli.ofZ x ∈ incoming m := by
  refine StabCode.mem_sumBlock.mpr ⟨_, CSSCode.ofZ_mem_toStabCode h1, _,
    CSSCode.ofZ_mem_toStabCode h2, ?_⟩
  ext1
  · funext q; cases q <;> rfl
  · funext q; cases q <;> rfl
  · rfl

/-- The patch `X` checks protect the `Z`-type logical classes of the two patches to distance
`m + 1`. -/
theorem capZ_protects (m : ℕ) : FrameDem.Protects (mergePatchHX m) (capLZ m) (m + 1) := by
  intro v hv hw
  obtain ⟨hL, hR⟩ := halves_mem_dual hv
  have hd : (surfaceCode m).ZDistGE (m + 1) :=
    CSSCode.le_zDistance_iff.mp (by rw [zDistance_surfaceCode])
  have hsplit : hammingNorm v = hammingNorm (v ∘ Sum.inl) + hammingNorm (v ∘ Sum.inr) := by
    simp [hammingNorm, Finset.card_filter, Fintype.sum_sum_type]
  rw [capLZ_mulVec_eq_zero_iff]
  exact ⟨hd _ hL (by omega), hd _ hR (by omega)⟩

/-- The `Z` fault locations of noisy memory: `Z` errors on the patch qubits before every round
and after the last one, and flips of the `X`-check reports. -/
abbrev MemZSlot (m T : ℕ) := FrameDem.Fault (Patches m) (SurfaceMergeXCheck m) T

/-- **The decoding problem of the `Z` frame of noisy memory.** -/
noncomputable abbrev memZProblem (m T : ℕ) := FrameDem.problem (mergePatchHX m) (capLZ m) T

theorem memZProblem_distGE (m T : ℕ) : (memZProblem m T).DistGE (m + 1) :=
  FrameDem.distGE (capZ_protects m)

theorem memZProblem_degree_le (m T : ℕ) (f : MemZSlot m T) :
    ((memZProblem m T).adjGraph.neighborFinset f).card ≤ 10 := by
  simpa using FrameDem.degree_le (Lo := capLZ m) (T := T) (mergePatchHX_rowWeightLe m)
    (mergePatchHX_colWeightLe m) f

theorem synProj_zph (w : Early.OldWord m) (R : Early.Word m) :
    synProj w * zph R = zph R * synProj w := by
  rw [synProj, zph_eq, diagonal_mul_diagonal, diagonal_mul_diagonal]
  congr 1
  funext x
  exact mul_comm _ _

/-- The rounds of noisy memory with `X` and `Z` faults: in round `i` the data `X` error, the
data `Z` error, the measurement of the inherited `Z` checks (reported `o i`) and of the patch
`X` checks (reported `xo i`, true outcome `xo i + flip z i`). -/
noncomputable def memRoundsXZ (f : MemSlot m T → F2) (z : MemZSlot m T → F2)
    (o : Fin (T + 1) → Early.OldWord m) (xo : Fin (T + 1) → SurfaceMergeXCheck m → F2) :
    Fin (T + 1) → Matrix (Early.Word m) (Early.Word m) ℂ :=
  fun i => Fin.induction (motive := fun _ => Matrix (Early.Word m) (Early.Word m) ℂ)
    (xSynProj (xo 0 + FrameDem.flip z 0) * (synProj (o 0 + FrameDem.flip f 0) *
      (zph (FrameDem.data z 0) * shift (FrameDem.data f 0))))
    (fun j M => xSynProj (xo j.succ + FrameDem.flip z j.succ) *
      (synProj (o j.succ + FrameDem.flip f j.succ) * (zph (FrameDem.data z j.succ.castSucc) *
        (shift (FrameDem.data f j.succ.castSucc) * M)))) i

/-- The patch `X`-check record is consistent with the `Z` faults through round `i`. -/
def XConsistentP (z : MemZSlot m T → F2) (xo : Fin (T + 1) → SurfaceMergeXCheck m → F2)
    (i : Fin (T + 1)) : Prop :=
  ∀ j ≤ i, xo j = mergePatchHX m *ᵥ FrameDem.acc z j.castSucc + FrameDem.flip z j

theorem memRounds_stab (f : MemSlot m T → F2) (o : Fin (T + 1) → Early.OldWord m)
    (i : Fin (T + 1)) {ψ : Early.Word m → ℂ} (hψ : ψ ∈ (incoming m).codeSpace)
    (g : SurfaceMergeXCheck m → F2) :
    shift ((mergePatchHX m)ᵀ *ᵥ g) *ᵥ (memRounds f o i *ᵥ ψ) = memRounds f o i *ᵥ ψ := by
  rw [memRounds_apply f o hψ i, Matrix.mulVec_smul, shift_comm_mulVec, patch_stab hψ]

theorem xSynProj_memRounds (f : MemSlot m T → F2) (o : Fin (T + 1) → Early.OldWord m)
    (i : Fin (T + 1)) (r : SurfaceMergeXCheck m → F2) (a : Early.Word m) {ψ : Early.Word m → ℂ}
    (hψ : ψ ∈ (incoming m).codeSpace) :
    xSynProj r *ᵥ (zph a *ᵥ (memRounds f o i *ᵥ ψ)) =
      if r = mergePatchHX m *ᵥ a then zph a *ᵥ (memRounds f o i *ᵥ ψ) else 0 :=
  xMeas_zph _ r a fun g => memRounds_stab f o i hψ g

/-- **`Z` faults commute to the end of noisy memory.** -/
theorem memRoundsXZ_apply (f : MemSlot m T → F2) (z : MemZSlot m T → F2)
    (o : Fin (T + 1) → Early.OldWord m) (xo : Fin (T + 1) → SurfaceMergeXCheck m → F2)
    (i : Fin (T + 1)) :
    ∃ c : ℂ, (c ≠ 0 → XConsistentP z xo i) ∧ ∀ ψ ∈ (incoming m).codeSpace,
      memRoundsXZ f z o xo i *ᵥ ψ =
        c • (zph (FrameDem.acc z i.castSucc) *ᵥ (memRounds f o i *ᵥ ψ)) := by
  induction i using Fin.induction with
  | zero =>
    refine ⟨if xo 0 + FrameDem.flip z 0 = mergePatchHX m *ᵥ FrameDem.acc z 0 then 1 else 0,
      fun hc j hj => ?_, fun ψ hψ => ?_⟩
    · have hj0 : j = 0 := le_antisymm hj (Fin.zero_le _)
      subst hj0
      by_contra hne
      refine hc (ite_eq_right fun heq => hne ?_)
      exact (add_eq_iff_eq_add _ _ _).mp heq
    · have e : memRoundsXZ f z o xo 0 *ᵥ ψ = xSynProj (xo 0 + FrameDem.flip z 0) *ᵥ
          (zph (FrameDem.data z 0) *ᵥ (memRounds f o 0 *ᵥ ψ)) := by
        simp only [memRoundsXZ, memRounds, Fin.induction_zero, ← Matrix.mulVec_mulVec]
        rw [Matrix.mulVec_mulVec (M := synProj _), synProj_zph, ← Matrix.mulVec_mulVec]
      rw [e, show (0 : Fin (T + 1)).castSucc = 0 from rfl, FrameDem.acc_zero,
        xSynProj_memRounds _ _ _ _ _ hψ]
      split_ifs <;> simp
  | succ j ih =>
    obtain ⟨c, hc, hψc⟩ := ih
    have ha' : FrameDem.acc z j.succ.castSucc =
        FrameDem.data z j.succ.castSucc + FrameDem.acc z j.castSucc.castSucc := by
      rw [FrameDem.acc_pred z j.succ.castSucc (by simp)]
      congr 2
    refine ⟨if xo j.succ + FrameDem.flip z j.succ = mergePatchHX m *ᵥ
        FrameDem.acc z j.succ.castSucc then
        c * bitSign (FrameDem.acc z j.castSucc.castSucc ⬝ᵥ FrameDem.data f j.succ.castSucc)
        else 0, fun hne k hk => ?_, fun ψ hψ => ?_⟩
    · by_cases hcond : xo j.succ + FrameDem.flip z j.succ =
          mergePatchHX m *ᵥ FrameDem.acc z j.succ.castSucc
      · rw [ite_eq_left hcond] at hne
        rcases lt_or_eq_of_le hk with hk | rfl
        · exact hc (left_ne_zero_of_mul hne) k (Fin.le_castSucc_iff.mpr hk)
        · exact (add_eq_iff_eq_add _ _ _).mp hcond
      · exact absurd (ite_eq_right hcond) hne
    · have e1 : memRoundsXZ f z o xo j.succ *ᵥ ψ =
          xSynProj (xo j.succ + FrameDem.flip z j.succ) *ᵥ
            (synProj (o j.succ + FrameDem.flip f j.succ) *ᵥ
              (zph (FrameDem.data z j.succ.castSucc) *ᵥ (shift (FrameDem.data f j.succ.castSucc) *ᵥ
                (memRoundsXZ f z o xo j.castSucc *ᵥ ψ)))) := by
        simp only [memRoundsXZ, Fin.induction_succ, Matrix.mulVec_mulVec]
      have e2 : memRounds f o j.succ *ᵥ ψ = synProj (o j.succ + FrameDem.flip f j.succ) *ᵥ
          (shift (FrameDem.data f j.succ.castSucc) *ᵥ (memRounds f o j.castSucc *ᵥ ψ)) := by
        simp only [memRounds, Fin.induction_succ, Matrix.mulVec_mulVec]
      rw [e1, hψc ψ hψ]
      simp only [Matrix.mulVec_smul]
      rw [shift_zph_mulVec]
      simp only [Matrix.mulVec_smul]
      rw [Matrix.mulVec_mulVec (M := zph _) (N := zph _), ← zph_add, ← ha',
        Matrix.mulVec_mulVec (M := synProj _), synProj_zph, ← Matrix.mulVec_mulVec, ← e2,
        xSynProj_memRounds _ _ _ _ _ hψ]
      split_ifs <;> simp [smul_smul]

theorem zMemDetect_eq {z : MemZSlot m T → F2} {xo : Fin (T + 1) → SurfaceMergeXCheck m → F2}
    (hx : XConsistentP z xo (Fin.last T)) :
    zDetect xo (mergePatchHX m *ᵥ FrameDem.final z) = (memZProblem m T).H *ᵥ z := by
  rw [zDetect, show (memZProblem m T).H = FrameDem.detMat (mergePatchHX m) T from rfl,
    ← FrameDem.detect_record]
  congr 1
  funext i c
  unfold zRecord FrameDem.record
  split_ifs with hi
  · rw [hx ⟨i.val, hi⟩ (Fin.le_last _)]
    simp [FrameDem.flipE, hi]
  · have hi' : i = Fin.last (T + 1) := Fin.ext (by simp; omega)
    subst hi'
    rw [FrameDem.acc_last]
    simp [FrameDem.flipE]

/-- **The `Z`-frame decoder of noisy memory**: the perfect `X` readout `w` of the two patches,
then the `Z` frame of the decoder's estimate computed from the whole `X`-check record. -/
noncomputable def zMemKraus (decZ : Decoder (memZProblem m T))
    (xo : Fin (T + 1) → SurfaceMergeXCheck m → F2) (w : SurfaceMergeXCheck m → F2) :
    Matrix (Early.Word m) (Early.Word m) ℂ :=
  zph (FrameDem.final (decZ.decode (zDetect xo w))) * xSynProj w

/-- The failure event of the `Z`-frame decoder of noisy memory. -/
def MemZFails (decZ : Decoder (memZProblem m T)) (z : MemZSlot m T → F2) : Prop :=
  (memZProblem m T).L *ᵥ (z + decZ.decode ((memZProblem m T).H *ᵥ z)) ≠ 0

theorem memKraus_zph (dec : Decoder (memProblem m T)) (o : Fin (T + 1) → Early.OldWord m)
    (w : Early.OldWord m) (R : Early.Word m) (v : Early.Word m → ℂ) :
    memKraus dec o w *ᵥ (zph R *ᵥ v) =
      bitSign (R ⬝ᵥ FrameDem.final (dec.decode (FrameDem.detect T (memRecord o w)))) •
        (zph R *ᵥ (memKraus dec o w *ᵥ v)) := by
  rw [memKraus, ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec (M := synProj w), synProj_zph,
    ← Matrix.mulVec_mulVec, shift_zph_mulVec, ← Matrix.mulVec_mulVec]

theorem zMemKraus_apply (decZ : Decoder (memZProblem m T)) {z : MemZSlot m T → F2}
    (good : ¬ MemZFails decZ z) {xo : Fin (T + 1) → SurfaceMergeXCheck m → F2}
    (hx : XConsistentP z xo (Fin.last T)) (w : SurfaceMergeXCheck m → F2)
    {ψ : Early.Word m → ℂ} (hψ : ψ ∈ (incoming m).codeSpace) :
    zMemKraus decZ xo w *ᵥ (zph (FrameDem.final z) *ᵥ ψ) =
      (if w = mergePatchHX m *ᵥ FrameDem.final z then (1 : ℂ) else 0) • ψ := by
  rw [zMemKraus, ← Matrix.mulVec_mulVec, xSynProj, xMeas_zph _ _ _ fun g => patch_stab hψ g]
  split_ifs with hw
  · rw [one_smul, Matrix.mulVec_mulVec, ← zph_add, hw, zMemDetect_eq hx]
    have hL : capLZ m *ᵥ (FrameDem.final (decZ.decode ((memZProblem m T).H *ᵥ z)) +
        FrameDem.final z) = 0 := by
      have h := not_not.mp good
      rw [FrameDem.obs_residual, FrameDem.final_add] at h
      rwa [add_comm (FrameDem.final z)] at h
    rw [capLZ_mulVec_eq_zero_iff] at hL
    exact StabCode.mem_codeSpace.mp hψ _ (ofZ_mem_incoming hL.1 hL.2)
  · simp

variable {Ω : Type*}

/-- **Noisy memory with `X` and `Z` faults**, as a `Step`: `T + 1` rounds of data `X` and `Z`
errors (faulty slots `loc ω`, `zloc ω`) and noisy measurements of the inherited `Z` checks
(reports `o ω`) and of the `X` checks (reports `xo ω`) of the two patches, data errors after the
last round, the perfect readouts (`w ω`, `wx ω`) and the corrections of the two spacetime
decoders `dec`, `decZ`. Ideal operation: the identity. -/
noncomputable def memoryStepXZ (dec : Decoder (memProblem m T)) (decZ : Decoder (memZProblem m T))
    (loc : Ω → Finset (MemSlot m T)) (zloc : Ω → Finset (MemZSlot m T))
    (o : Ω → Fin (T + 1) → Early.OldWord m) (xo : Ω → Fin (T + 1) → SurfaceMergeXCheck m → F2)
    (w : Ω → Early.OldWord m) (wx : Ω → SurfaceMergeXCheck m → F2) :
    Step Ω (Early.Word m) (incoming m).codeSpace where
  op ω := zMemKraus decZ (xo ω) (wx ω) * (memKraus dec (o ω) (w ω) *
    (shift (FrameDem.data (F2.indicator (loc ω)) (Fin.last (T + 1))) *
      (zph (FrameDem.data (F2.indicator (zloc ω)) (Fin.last (T + 1))) *
        memRoundsXZ (F2.indicator (loc ω)) (F2.indicator (zloc ω)) (o ω) (xo ω) (Fin.last T))))
  ideal _ := 1
  fails ω := MemFails dec (F2.indicator (loc ω)) ∨ MemZFails decZ (F2.indicator (zloc ω))
  needs _ := True
  law ω hf _ := by
    simp only [not_or] at hf
    set f := F2.indicator (loc ω)
    set z := F2.indicator (zloc ω)
    obtain ⟨κX, hκX⟩ := (memoryStepFT dec loc o w).law ω hf.1 trivial
    obtain ⟨c, hc, hψc⟩ := memRoundsXZ_apply f z (o ω) (xo ω) (Fin.last T)
    by_cases hc0 : c = 0
    · refine ⟨0, fun ψ hψ => ?_⟩
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec, hψc ψ hψ, hc0]
      simp
    have hx := hc hc0
    have hlast : FrameDem.data z (Fin.last (T + 1)) + FrameDem.acc z (Fin.last T).castSucc =
        FrameDem.final z := by
      rw [← FrameDem.acc_last, FrameDem.acc_pred z (Fin.last (T + 1)) (by simp)]
      congr 2
    refine ⟨c * bitSign (FrameDem.final z ⬝ᵥ FrameDem.data f (Fin.last (T + 1))) *
      bitSign (FrameDem.final z ⬝ᵥ
        FrameDem.final (dec.decode (FrameDem.detect T (memRecord (o ω) (w ω))))) * κX *
      (if wx ω = mergePatchHX m *ᵥ FrameDem.final z then (1 : ℂ) else 0), fun ψ hψ => ?_⟩
    have hX := hκX ψ hψ
    change (memKraus dec (o ω) (w ω) * (shift (FrameDem.data f (Fin.last (T + 1))) *
      memRounds f (o ω) (Fin.last T))) *ᵥ ψ = κX • ((1 : Matrix _ _ ℂ) *ᵥ ψ) at hX
    rw [Matrix.one_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at hX
    rw [Matrix.one_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hψc ψ hψ]
    simp only [Matrix.mulVec_smul]
    rw [Matrix.mulVec_mulVec (M := zph _) (N := zph _), ← zph_add, hlast, shift_zph_mulVec]
    simp only [Matrix.mulVec_smul]
    rw [memKraus_zph, hX]
    simp only [Matrix.mulVec_smul]
    rw [zMemKraus_apply decZ hf.2 hx (wx ω) hψ]
    simp only [smul_smul]
    congr 1
    ring
  maps _ ψ hψ := by simpa using hψ

variable {Loc : Type*} {path : Ω → Finset Loc}

/-- **Noisy memory with `X` and `Z` faults is witnessed** with weight
`clusterBound |MemSlot m T| 10 (m + 1) p + clusterBound |MemZSlot m T| 10 (m + 1) p`. -/
theorem witnessed_memoryStepXZ (dec : Decoder (memProblem m T)) (hdec : dec.IsClusterHalving)
    (decZ : Decoder (memZProblem m T)) (hdecZ : decZ.IsClusterHalving)
    (emb : MemSlot m T ↪ Loc) (embZ : MemZSlot m T ↪ Loc) [DecidableEq Loc]
    {p : ℝ} (hp : 0 ≤ p) (hr : 2 * Real.exp 1 * 10 * Real.sqrt p < 1)
    (loc : Ω → Finset (MemSlot m T)) (hloc : ∀ ω, (loc ω).map emb ⊆ path ω)
    (zloc : Ω → Finset (MemZSlot m T)) (hzloc : ∀ ω, (zloc ω).map embZ ⊆ path ω)
    (o : Ω → Fin (T + 1) → Early.OldWord m) (xo : Ω → Fin (T + 1) → SurfaceMergeXCheck m → F2)
    (w : Ω → Early.OldWord m) (wx : Ω → SurfaceMergeXCheck m → F2) :
    Witnessed path (fun _ => p) (univ.map emb ∪ univ.map embZ)
      (memoryStepXZ dec decZ loc zloc o xo w wx).fails
      (clusterBound (Fintype.card (MemSlot m T)) 10 (m + 1) p +
        clusterBound (Fintype.card (MemZSlot m T)) 10 (m + 1) p) := by
  classical
  have hX := witnessed_memoryStepFT dec hdec emb hp hr loc hloc o w
  have hZw : Witnessed path (fun _ => p) (univ.map embZ)
      (fun ω => MemZFails decZ (F2.indicator (zloc ω)))
      (clusterBound (Fintype.card (MemZSlot m T)) 10 (m + 1) p) :=
    witnessed_decoder (memZProblem m T) hdecZ (memZProblem_degree_le m T) (by norm_num)
      (memZProblem_distGE m T) (by omega) embZ hp (by exact_mod_cast hr) zloc hzloc
  exact (hX.or (fun _ => hp) hZw).mono subset_rfl (fun ω h => h) le_rfl

theorem card_memSlot_le (d : ℕ) (hd : 1 ≤ d) :
    (Fintype.card (MemSlot (d - 1) (d - 1)) : ℝ) ≤ 10 * (d : ℝ) ^ 3 := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  simp only [add_tsub_cancel_right, MemSlot, FrameDem.Fault, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_fin, Patches, SurfaceQubit, OldZ]
  push_cast
  nlinarith [sq_nonneg (k : ℝ), mul_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k) (sq_nonneg (k : ℝ))]

theorem card_memZSlot_le (d : ℕ) (hd : 1 ≤ d) :
    (Fintype.card (MemZSlot (d - 1) (d - 1)) : ℝ) ≤ 10 * (d : ℝ) ^ 3 := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  simp only [add_tsub_cancel_right, MemZSlot, FrameDem.Fault, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_fin, Patches, SurfaceQubit, SurfaceMergeXCheck]
  push_cast
  nlinarith [sq_nonneg (k : ℝ), mul_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k) (sq_nonneg (k : ℝ))]

/-- **Noisy memory at distance `d` has the uniform bound** (`m = T = d - 1`, `Δ ≥ 10`,
`c ≥ 20`). -/
theorem witnessed_memoryStepXZ_uniform {d : ℕ} (hd : 1 ≤ d)
    (dec : Decoder (memProblem (d - 1) (d - 1))) (hdec : dec.IsClusterHalving)
    (decZ : Decoder (memZProblem (d - 1) (d - 1))) (hdecZ : decZ.IsClusterHalving)
    (emb : MemSlot (d - 1) (d - 1) ↪ Loc) (embZ : MemZSlot (d - 1) (d - 1) ↪ Loc)
    [DecidableEq Loc] {Δ : ℕ} (hΔ : 10 ≤ Δ) {c : ℝ} (hc : 20 ≤ c) {p : ℝ} (hp : 0 ≤ p)
    (hr : 2 * Real.exp 1 * Δ * Real.sqrt p < 1)
    (loc : Ω → Finset (MemSlot (d - 1) (d - 1))) (hloc : ∀ ω, (loc ω).map emb ⊆ path ω)
    (zloc : Ω → Finset (MemZSlot (d - 1) (d - 1))) (hzloc : ∀ ω, (zloc ω).map embZ ⊆ path ω)
    (o : Ω → Fin (d - 1 + 1) → Early.OldWord (d - 1))
    (xo : Ω → Fin (d - 1 + 1) → SurfaceMergeXCheck (d - 1) → F2)
    (w : Ω → Early.OldWord (d - 1)) (wx : Ω → SurfaceMergeXCheck (d - 1) → F2) :
    Witnessed path (fun _ => p) (univ.map emb ∪ univ.map embZ)
      (memoryStepXZ dec decZ loc zloc o xo w wx).fails (uniformBound c Δ p d) := by
  have h := witnessed_memoryStepXZ (path := path) dec hdec decZ hdecZ emb embZ hp
    (rate_le_of_le hΔ hr) loc hloc zloc hzloc o xo w wx
  refine h.mono subset_rfl (fun _ h => h) ?_
  rw [ComposableFT.clusterBound_add]
  exact clusterBound_le_uniform (by positivity)
    (by linarith [card_memSlot_le d hd, card_memZSlot_le d hd,
      mul_le_mul_of_nonneg_right hc (pow_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d) 3)])
    (by norm_num) hΔ hd (by omega) hp hr

end SurfaceComputation
