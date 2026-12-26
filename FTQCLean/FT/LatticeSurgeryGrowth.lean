/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Clifford.Matrix.LogicalMeasurement
import FTQCLean.FT.LatticeSurgeryInjection
import FTQCLean.FT.LatticeSurgeryMulti
import FTQCLean.Stabilizer.InterleavedConcatenation
import FTQCLean.FT.LogicalClifford
import FTQCLean.FT.LatticeSurgeryMultiStrip

/-!
# Growing an injected planar patch on the physical qubits

Horsman, Fowler, Devitt and Van Meter, *Surface code quantum computing by lattice surgery*
(arXiv:1111.4022, §4.2, Fig. 7(d)–(e), line 289 of `Planar.tex`) grow an injected patch to a
larger distance: "Additional physical qubits are prepared in `|0⟩`, …, and then merged into the
original logical qubit to give a distance-4 logical qubit in state `α|0⟩_L + β|1⟩_L`".

**Corrected (false-source):** the printed growth is false when the patch is grown past the ends
of its logical `X̄` strings. With every new qubit in `|0⟩`, the product of the new face checks is
`Z̄` of the small patch times `Z` on the new column (`prod_newFaces`), and `Z` on the new column
is a logical `Z̄` of the grown patch that fixes the input; so every outcome branch is fixed by
`Z̄` of the grown patch (`growZero_logZ_fixed`), and for the input `|+̄⟩` (`α = β`) some branch
occurs with nonzero amplitude and is not a Pauli-frame image of `|+̄⟩`
(`growZero_ketPlus_not_frame`). The corrected growth prepares the new qubits past the `X̄` ends in
`|+⟩` (the growth adds no qubit past the `Z̄` ends here); then every outcome branch is the grown
logical state `α|0̄⟩ + β|1̄⟩` up to a Pauli frame `X(w)` chosen by the outcomes
(`surfaceGrow_frame`), for any `α`, `β`. The generic statement is code deformation of a CSS code
by qubits in `|+⟩` (`deform_frame`). Past the ends of the `Z̄` strings the printed state `|0⟩` is
correct: every outcome branch is the grown logical state up to a frame `Z(w)` (`rowGrow_frame`),
the planar instance of code deformation by qubits in `|0⟩` (`deform_frame_zero`), which is
obtained from `deform_frame` for the dual code by transversal Hadamard. Growth in both directions,
Fig. 7(d), is the composition of the two (`surfaceGrowBoth_frame`). Documented in
`docs/paper-gaps/hfdv12_injection_growth.tex`.

The patches are the rectangular planar codes `rectCode a b = HGP(H_a, H_b)` of the open
repetition checks, with `a + 1` rows and `b + 1` columns of data qubits, `X̄` along the top row
and `Z̄` along a column. The column growth adds a column on the right, where the `X̄` rows end
(`surfaceCode m` to `rectCode m (m + 1)`); the row growth adds a row at the bottom, where the
`Z̄` columns end (`rectCode a b` to `rectCode (a + 1) b`). The source draws the patch transposed,
with `X̄` along a column. Faults are not modelled.

## Main declarations

* `PatchGrowth.commute_synProj`, `PatchGrowth.synProj_fixed`: a Pauli operator commuting with
  every measured check commutes with each outcome projector, so it fixes every branch of an input
  it fixes.
* `PatchGrowth.coeff_eq_zero_of_logZ_fixed`: a state fixed by `Z̄` is a Pauli-frame image of
  `|+̄⟩` only if it is zero.
* `PatchGrowth.deform_frame`: **code deformation.** Measuring the checks of a CSS code with one
  logical qubit on `α|W⟩ + β|x + W⟩`, where `W` contains `C_X` and is orthogonal to `Z̄`,
  gives `c X(w) (α|0̄⟩ + β|1̄⟩)` in every branch.
* `PatchGrowth.newFaces_sum`, `PatchGrowth.prod_newFaces`: the operator identity
  `∏ (new faces) = Z(old right column) Z(new column)`.
* `PatchGrowth.growZero_logZ_fixed`, `PatchGrowth.growZero_ketPlus_not_frame`: the counterexample
  to the printed growth.
* `PatchGrowth.surfaceGrow_frame`: the corrected growth past the `X̄` ends.
* `PatchGrowth.deform_frame_zero`: code deformation by qubits in `|0⟩`, by Hadamard duality.
* `PatchGrowth.zeroExt`, `PatchGrowth.zeroExt_cosetW`: padding a state by `|0⟩`.
* `PatchGrowth.rowGrow_frame`: growth past the `Z̄` ends, with new qubits in `|0⟩`.
* `PatchGrowth.surfaceGrowBoth_frame`: growth in both directions, by a column in `|+⟩` and then
  a row in `|0⟩`.
-/

open Finset Matrix

namespace PatchGrowth

open LatticeSurgery CSSCode PlanarInjection

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Measuring checks that commute with a fixed operator -/

omit [Fintype ι] [DecidableEq ι] in
theorem vec_sub_eq_add (a b : ι → F2) : a - b = a + b := by
  funext i
  simp [sub_eq_add_neg]

/-- A matrix commuting with a Pauli operator commutes with both of its outcome projectors. -/
theorem measProj_commute {A : Matrix (ι → F2) (ι → F2) ℂ} {P : Pauli ι}
    (h : Commute A (Pauli.toMatrix P)) (b : F2) : Commute A (Pauli.measProj P b) := by
  rcases F2.eq_zero_or_eq_one b with rfl | rfl
  · rw [AncillaMeas.measProj_zero_eq]
    exact ((Commute.one_right A).add_right h).smul_right _
  · rw [AncillaMeas.measProj_one_eq]
    exact ((Commute.one_right A).sub_right h).smul_right _

/-- A matrix commuting with every measured check commutes with every outcome projector. -/
theorem commute_synProj {A : Matrix (ι → F2) (ι → F2) ℂ} {r : ℕ} {M : Fin r → Pauli ι}
    (h : ∀ j, Commute A (Pauli.toMatrix (M j))) (s : Fin r → F2) :
    Commute A (AncillaMeas.synProj M s) := by
  refine Commute.list_prod_right _ _ fun B hB => ?_
  obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hB
  exact measProj_commute (h j) (s j)

/-- **A fixed operator stays fixed in every branch.** If `A` commutes with every measured check
and fixes `ψ`, then it fixes every outcome branch of `ψ`. -/
theorem synProj_fixed {A : Matrix (ι → F2) (ι → F2) ℂ} {r : ℕ} {M : Fin r → Pauli ι}
    (h : ∀ j, Commute A (Pauli.toMatrix (M j))) (s : Fin r → F2) {ψ : (ι → F2) → ℂ}
    (hψ : A *ᵥ ψ = ψ) : A *ᵥ (AncillaMeas.synProj M s *ᵥ ψ) = AncillaMeas.synProj M s *ᵥ ψ := by
  rw [Matrix.mulVec_mulVec, (commute_synProj h s).eq, ← Matrix.mulVec_mulVec, hψ]

/-- The outcome projectors of a measurement sum to the identity. -/
theorem sum_synProj' {r : ℕ} (M : Fin r → Pauli ι) : ∑ s, AncillaMeas.synProj M s = 1 := by
  rw [← Finset.sum_fiberwise Finset.univ (fun s : Fin r → F2 => ∑ j, s j),
    show (Finset.univ : Finset F2) = {0, 1} from rfl, Finset.sum_pair (by decide)]
  simp only [LatticeSurgery.sum_synProj_eq_measProj]
  exact AncillaMeas.measProj_zero_add_measProj_one _

/-- Measuring two families of checks on a nonzero state leaves a nonzero branch. -/
theorem exists_twoRound_branch_ne_zero {r r' : ℕ} (M : Fin r → Pauli ι) (N : Fin r' → Pauli ι)
    {ψ : (ι → F2) → ℂ} (hψ : ψ ≠ 0) :
    ∃ s t, AncillaMeas.synProj M s *ᵥ (AncillaMeas.synProj N t *ᵥ ψ) ≠ 0 := by
  by_contra hcon
  push Not at hcon
  apply hψ
  have e : ∑ s, ∑ t, AncillaMeas.synProj M s *ᵥ (AncillaMeas.synProj N t *ᵥ ψ) = ψ := by
    simp only [← Matrix.mulVec_sum, ← Matrix.sum_mulVec, sum_synProj', Matrix.one_mulVec]
  rw [← e]
  exact Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun t _ => hcon s t

/-- `Z(b)` and `X(a)` commute when `b · a = 0`. -/
theorem commute_toMatrix_ofZ_ofX {a b : ι → F2} (h : b ⬝ᵥ a = 0) :
    Commute (Pauli.toMatrix (Pauli.ofZ b)) (Pauli.toMatrix (Pauli.ofX a)) := by
  refine Pauli.toMatrix_mul_eq_iff.2 ?_
  rw [GenPauli.toSymp_ofZ, GenPauli.toSymp_ofX, Symp.form_mk, h]
  simp

/-- `Z` operators commute. -/
theorem commute_toMatrix_ofZ_ofZ (b b' : ι → F2) :
    Commute (Pauli.toMatrix (Pauli.ofZ b)) (Pauli.toMatrix (Pauli.ofZ b')) := by
  rw [Commute, SemiconjBy, ← map_mul, ← map_mul, ← GenPauli.ofZ_add, ← GenPauli.ofZ_add,
    add_comm]

/-! ### States fixed by `Z̄` are not frames of `|+̄⟩` -/

/-- **A `Z̄`-eigenstate is no Pauli frame of `|+̄⟩`.** If `Z̄ Φ = Φ` and `Φ = c P |+̄⟩` for a
Pauli operator `P`, then `c = 0`: `P` commutes or anticommutes with `Z̄`, so
`Z̄ P |+̄⟩ = ±P |-̄⟩`, which is orthogonal to `P |+̄⟩`. -/
theorem coeff_eq_zero_of_logZ_fixed (B : LogicalBlock ι) {Φ : (ι → F2) → ℂ}
    (hΦ : Pauli.toMatrix B.logZ *ᵥ Φ = Φ) (P : Pauli ι) (c : ℂ)
    (h : Φ = c • (Pauli.toMatrix P *ᵥ B.ketPlus)) : c = 0 := by
  subst h
  have hu : star (Pauli.toMatrix P) * Pauli.toMatrix P = 1 :=
    Unitary.star_mul_self_of_mem (Pauli.toMatrix_mem_unitaryGroup P)
  obtain ⟨ε, hZP⟩ : ∃ ε : ℂ, Pauli.toMatrix B.logZ * Pauli.toMatrix P =
      ε • (Pauli.toMatrix P * Pauli.toMatrix B.logZ) := by
    rcases F2.eq_zero_or_eq_one (Symp.form B.logZ.toSymp P.toSymp) with e | e
    · exact ⟨1, by rw [one_smul]; exact Pauli.toMatrix_mul_eq_iff.2 e⟩
    · exact ⟨-1, by rw [neg_one_smul]; exact Pauli.toMatrix_mul_eq_neg_iff.2 e⟩
  have hZ : Pauli.toMatrix B.logZ *ᵥ (Pauli.toMatrix P *ᵥ B.ketPlus) =
      ε • (Pauli.toMatrix P *ᵥ B.ketX 1) := by
    rw [Matrix.mulVec_mulVec, hZP, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
      LogicalBlock.ketPlus, LogicalBlock.logZ_mulVec_ketX, zero_add]
  rw [Matrix.mulVec_smul, hZ] at hΦ
  have h2 := congrArg (fun v => star B.ketPlus ⬝ᵥ (star (Pauli.toMatrix P) *ᵥ v)) hΦ
  simp only [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hu, Matrix.one_mulVec, dotProduct_smul,
    LogicalBlock.ketPlus, LogicalBlock.star_ketX_dotProduct, smul_eq_mul] at h2
  simpa using h2.symm

/-! ### Code deformation by qubits in `|+⟩` -/

section Deformation

variable {r r' : ℕ} (h : Fin r → ι → F2) (hz : Fin r' → ι → F2) {C : CSSCode ι}

open Classical in
/-- The unnormalized state `|u + W⟩`, the uniform superposition over a coset of `W`. -/
noncomputable def cosetW (W : Submodule F2 (ι → F2)) (u : ι → F2) : (ι → F2) → ℂ :=
  fun y => if y + u ∈ W then 1 else 0

/-- `Z` checks are diagonal: measuring them keeps the basis states of the outcome syndrome. -/
theorem synProj_ofZ_mulVec (s : Fin r' → F2) (φ : (ι → F2) → ℂ) :
    AncillaMeas.synProj (fun k => Pauli.ofZ (hz k)) s *ᵥ φ =
      fun y => if (fun k => hz k ⬝ᵥ y) = s then φ y else 0 := by
  have hφ : φ = ∑ v, φ v • PlanarInjection.basisVec v := by
    funext y
    simp [PlanarInjection.basisVec, Finset.sum_apply]
  have hmem : ∀ v, PlanarInjection.basisVec v ∈
      Pauli.syndromeSpace (fun k => Pauli.ofZ (hz k)) (fun k => hz k ⬝ᵥ v) :=
    fun v k => toMatrix_ofZ_mulVec_basisVec _ _
  conv_lhs => rw [hφ, Matrix.mulVec_sum]
  simp only [Matrix.mulVec_smul, AncillaMeas.synProj_mulVec_of_mem_syndromeSpace (hmem _)]
  funext y
  rw [Finset.sum_apply, Finset.sum_eq_single y]
  · by_cases hy : (fun k => hz k ⬝ᵥ y) = s
    · simp [hy, PlanarInjection.basisVec]
    · simp [Ne.symm hy, hy]
  · intro v _ hv
    split_ifs <;> simp [PlanarInjection.basisVec, Ne.symm hv]
  · simp

omit [DecidableEq ι] in
theorem mem_dual_C_Z_iff_checks (hCZ : C.C_Z = LinearCode.ofGenerator (Matrix.of hz)) (v : ι → F2) :
    v ∈ C.C_Z.dual ↔ ∀ k, hz k ⬝ᵥ v = 0 := by
  rw [hCZ, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck, funext_iff]
  rfl

/-- Measuring the `X` checks on a coset state gives the outcome `0` and no other. -/
theorem synProj_ofX_mulVec_cosetState (hC : C.C_X = LinearCode.ofGenerator (Matrix.of h))
    (s : Fin r → F2) (u : ι → F2) :
    AncillaMeas.synProj (fun j => Pauli.ofX (h j)) s *ᵥ C.cosetState u =
      if s = 0 then C.cosetState u else 0 := by
  refine AncillaMeas.synProj_mulVec_of_mem_syndromeSpace (fun j => ?_) s
  rw [C.toMatrix_ofX_mulVec_cosetState, Pi.zero_apply, show (0 : F2).val = 0 from rfl, pow_zero,
    one_smul]
  refine cosetState_eq_of_sub_mem ?_
  rw [add_sub_cancel_left, hC]
  exact LinearCode.row_mem_ofGenerator _ j

variable (hC : C.C_X = LinearCode.ofGenerator (Matrix.of h))
  (hCZ : C.C_Z = LinearCode.ofGenerator (Matrix.of hz)) (W : Submodule F2 (ι → F2))
  (hW : ∀ j, h j ∈ W) (x zl : ι → F2) (hx : x ∈ C.C_Z.dual) (hzl : zl ∈ C.C_X.dual)
  (hdot : x ⬝ᵥ zl = 1) (hzW : ∀ w ∈ W, zl ⬝ᵥ w = 0) (hk : C.toStabCode.numLogical = 1)

include hx hzl hdot hk in
omit [DecidableEq ι] in
/-- With one logical qubit, an element of `C_Z^⊥` orthogonal to `Z̄` is in `C_X`. -/
theorem mem_C_X_of_dotProduct_eq_zero {v : ι → F2} (hv : v ∈ C.C_Z.dual) (h0 : zl ⬝ᵥ v = 0) :
    v ∈ C.C_X := by
  have hle : C.C_X ≤ C.C_Z.dual := C.orth
  have hxnot : x ∉ C.C_X := fun hxC => by
    have hxz : x ⬝ᵥ zl = 0 := LinearCode.mem_dual.1 hzl x hxC
    rw [hdot] at hxz
    exact one_ne_zero hxz
  have hfin : Module.finrank F2 C.C_Z.dual = Module.finrank F2 C.C_X + 1 := by
    have hnl := C.numLogical_toStabCode_add
    have hdu := LinearCode.finrank_dual_add_finrank C.C_Z
    omega
  have hsp : C.C_X ⊔ (F2 ∙ x) = C.C_Z.dual := by
    apply Submodule.eq_of_le_of_finrank_eq
    · exact sup_le hle ((Submodule.span_singleton_le_iff_mem x _).2 hx)
    · have hinf : C.C_X ⊓ (F2 ∙ x) = ⊥ := by
        rw [eq_bot_iff]
        intro u ⟨huX, huS⟩
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 huS
        rcases F2.eq_zero_or_eq_one c with rfl | rfl
        · simp
        · rw [one_smul] at huX; exact absurd huX hxnot
      have hsup := Submodule.finrank_sup_add_finrank_inf_eq C.C_X (F2 ∙ x)
      have hxne : x ≠ 0 := fun h => by subst h; simp at hdot
      rw [hinf, finrank_bot, add_zero, finrank_span_singleton hxne] at hsup
      omega
  rw [← hsp, Submodule.mem_sup] at hv
  obtain ⟨w, hwX, u, huS, rfl⟩ := hv
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 huS
  have hzw : zl ⬝ᵥ w = 0 := by rw [dotProduct_comm]; exact LinearCode.mem_dual.1 hzl w hwX
  rw [dotProduct_add, hzw, zero_add, dotProduct_smul, smul_eq_mul, dotProduct_comm, hdot,
    mul_one] at h0
  rw [h0, zero_smul, add_zero]
  exact hwX

include hC hW in
omit [DecidableEq ι] in
theorem C_X_le (y : ι → F2) (hy : y ∈ C.C_X) : y ∈ W := by
  obtain ⟨κ, rfl⟩ := (mem_C_X_iff h hC y).1 hy
  exact W.sum_mem fun j _ => W.smul_mem _ (hW j)

include hC hCZ hW hx hzl hdot hzW hk in
/-- **Measuring the `Z` checks on `|u + W⟩`.** If `w₀ ∈ W` has the outcome as its syndrome, the
branch is the coset state `|w₀ + u + C_X⟩`. -/
theorem synProj_ofZ_mulVec_cosetW (sZ : Fin r' → F2) {w₀ : ι → F2} (hw₀ : w₀ ∈ W)
    (hs : (fun k => hz k ⬝ᵥ w₀) = sZ) {u : ι → F2} (hu : u ∈ C.C_Z.dual) :
    AncillaMeas.synProj (fun k => Pauli.ofZ (hz k)) sZ *ᵥ cosetW W u = C.cosetState (w₀ + u) := by
  have hdu := (mem_dual_C_Z_iff_checks hz hCZ u).1 hu
  rw [synProj_ofZ_mulVec]
  funext y
  simp only [cosetW, CSSCode.cosetState]
  have hsub : y - (w₀ + u) = (y + u) + w₀ := by
    rw [vec_sub_eq_add]; abel
  rw [hsub]
  by_cases hyu : y + u + w₀ ∈ C.C_X
  · have hdual := C.orth hyu
    have hk' := (mem_dual_C_Z_iff_checks hz hCZ _).1 hdual
    have hsy : (fun k => hz k ⬝ᵥ y) = sZ := by
      rw [← hs]
      funext k
      have := hk' k
      rw [dotProduct_add, dotProduct_add, hdu k, add_zero] at this
      exact sub_eq_zero.1 (by rw [sub_eq_add_neg, F2.neg_eq]; exact this)
    have hmem : y + u ∈ W := by
      have := W.add_mem (C_X_le h hC W hW _ hyu) hw₀
      rwa [add_assoc, F2.vec_add_self, add_zero] at this
    simp [hsy, hmem, hyu]
  · simp only [hyu, ↓reduceIte]
    split_ifs with hsy hmem
    · exfalso
      refine hyu (mem_C_X_of_dotProduct_eq_zero x zl hx hzl hdot hk ?_ ?_)
      · rw [mem_dual_C_Z_iff_checks hz hCZ]
        intro k
        have e : hz k ⬝ᵥ y = hz k ⬝ᵥ w₀ := congrFun (hsy.trans hs.symm) k
        rw [dotProduct_add, dotProduct_add, hdu k, add_zero, e, F2.add_self]
      · exact hzW _ (W.add_mem hmem hw₀)
    · rfl
    · rfl

include hCZ in
/-- If no element of `W` has syndrome `s_Z`, the outcome `s_Z` never occurs on `|u + W⟩`. -/
theorem synProj_ofZ_mulVec_cosetW_eq_zero (sZ : Fin r' → F2)
    (hno : ∀ w ∈ W, (fun k => hz k ⬝ᵥ w) ≠ sZ) {u : ι → F2} (hu : u ∈ C.C_Z.dual) :
    AncillaMeas.synProj (fun k => Pauli.ofZ (hz k)) sZ *ᵥ cosetW W u = 0 := by
  have hdu := (mem_dual_C_Z_iff_checks hz hCZ u).1 hu
  rw [synProj_ofZ_mulVec]
  funext y
  simp only [cosetW, Pi.zero_apply]
  split_ifs with hsy hmem
  · refine absurd ?_ (hno _ hmem)
    rw [← hsy]
    funext k
    rw [dotProduct_add, hdu k, add_zero]
  · rfl
  · rfl

include hC hCZ hW hx hzl hdot hzW hk in
/-- **Code deformation by qubits in `|+⟩`** (Horsman et al., arXiv:1111.4022, §4.2,
Fig. 7(d)–(e), corrected). Let `C` be a CSS code with one logical qubit, `X̄ = X(x)`,
`Z̄ = Z(zl)`, generators `h` of `C_X` and `hz` of `C_Z`, and let `W` be a subspace containing the
`h_j` and orthogonal to `zl`. Measuring the `Z` checks and then the `X` checks on
`α|W⟩ + β|x + W⟩` gives, in every branch, `c X(w) (α|0̄⟩ + β|1̄⟩)` for a frame `w` and a scalar
`c`: the logical state is preserved up to a Pauli frame chosen by the outcomes. -/
theorem deform_frame (α β : ℂ) (sX : Fin r → F2) (sZ : Fin r' → F2) :
    ∃ (w : ι → F2) (c : ℂ),
      AncillaMeas.synProj (fun j => Pauli.ofX (h j)) sX *ᵥ
          (AncillaMeas.synProj (fun k => Pauli.ofZ (hz k)) sZ *ᵥ
            (α • cosetW W 0 + β • cosetW W x)) =
        c • (Pauli.toMatrix (Pauli.ofX w) *ᵥ
          (α • (LogicalBlock.ofCSS C x zl hx hzl hdot).ket 0 +
            β • (LogicalBlock.ofCSS C x zl hx hzl hdot).ket 1)) := by
  by_cases hex : ∃ w ∈ W, (fun k => hz k ⬝ᵥ w) = sZ
  · obtain ⟨w₀, hw₀, hs⟩ := hex
    have e0 := synProj_ofZ_mulVec_cosetW h hz hC hCZ W hW x zl hx hzl hdot hzW hk sZ hw₀ hs
      C.C_Z.dual.zero_mem
    have e1 := synProj_ofZ_mulVec_cosetW h hz hC hCZ W hW x zl hx hzl hdot hzW hk sZ hw₀ hs hx
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, e0, e1, Matrix.mulVec_add,
      Matrix.mulVec_smul, Matrix.mulVec_smul,
      synProj_ofX_mulVec_cosetState h hC, synProj_ofX_mulVec_cosetState h hC]
    refine ⟨w₀, if sX = 0 then ((Real.sqrt (Nat.card C.C_X) : ℝ) : ℂ) else 0, ?_⟩
    split_ifs with h0
    · have hN : ((Real.sqrt (Nat.card C.C_X) : ℝ) : ℂ) ≠ 0 := by
        have : (0 : ℝ) < Nat.card C.C_X :=
          Nat.cast_pos.2 (Nat.card_pos_iff.2 ⟨⟨0, C.C_X.zero_mem⟩, inferInstance⟩)
        exact_mod_cast (Real.sqrt_pos.2 this).ne'
      rw [LogicalBlock.ofCSS_ket_one, LogicalBlock.ket_zero]
      change _ = _ • (_ *ᵥ (α • (((Real.sqrt (Nat.card C.C_X) : ℝ) : ℂ)⁻¹ • C.cosetState 0) + _))
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, C.toMatrix_ofX_mulVec_cosetState,
        smul_add, smul_smul]
      rw [add_zero, zero_add, add_comm x w₀]
      congr 2 <;> field_simp
    · simp
  · push Not at hex
    refine ⟨0, 0, ?_⟩
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      synProj_ofZ_mulVec_cosetW_eq_zero hz hCZ W sZ hex C.C_Z.dual.zero_mem,
      synProj_ofZ_mulVec_cosetW_eq_zero hz hCZ W sZ hex hx]
    simp

end Deformation

/-! ### Moving an `X` frame through a measurement -/

/-- `X` operators commute. -/
theorem commute_toMatrix_ofX_ofX (a a' : ι → F2) :
    Commute (Pauli.toMatrix (Pauli.ofX a)) (Pauli.toMatrix (Pauli.ofX a')) := by
  rw [Commute, SemiconjBy, ← map_mul, ← map_mul, ← GenPauli.ofX_add, ← GenPauli.ofX_add,
    add_comm]

/-- **An `X` frame flips the outcome of a `Z` measurement** (Gottesman, p. 98):
`Π^{Z(c)}_b X(v) = X(v) Π^{Z(c)}_{b + c·v}`. -/
theorem measProj_ofZ_mul_ofX (c v : ι → F2) (b : F2) :
    Pauli.measProj (Pauli.ofZ c) b * Pauli.toMatrix (Pauli.ofX v) =
      Pauli.toMatrix (Pauli.ofX v) * Pauli.measProj (Pauli.ofZ c) (b + c ⬝ᵥ v) := by
  rcases F2.eq_zero_or_eq_one (c ⬝ᵥ v) with e | e
  · rw [e, add_zero]
    exact (measProj_commute (commute_toMatrix_ofZ_ofX e).symm b).eq.symm
  · rw [e]
    refine (Pauli.toMatrix_mul_measProj_add_one (fun hc => ?_) b).symm
    have := Pauli.commute_iff.1 hc
    rw [GenPauli.toSymp_ofX, GenPauli.toSymp_ofZ, Symp.form_mk, zero_dotProduct, zero_sub,
      dotProduct_comm, e] at this
    exact absurd this (by decide)

/-- An `X` frame passes through the measurement of `Z` checks, shifting the outcomes by its
syndrome. -/
theorem synProj_ofZ_mul_ofX {r : ℕ} (c : Fin r → ι → F2) (s : Fin r → F2) (v : ι → F2) :
    AncillaMeas.synProj (fun k => Pauli.ofZ (c k)) s * Pauli.toMatrix (Pauli.ofX v) =
      Pauli.toMatrix (Pauli.ofX v) *
        AncillaMeas.synProj (fun k => Pauli.ofZ (c k)) (s + fun k => c k ⬝ᵥ v) := by
  induction r with
  | zero => simp [AncillaMeas.synProj]
  | succ r ih =>
    have hZ : ∀ t : Fin (r + 1) → F2, AncillaMeas.synProj (fun k => Pauli.ofZ (c k)) t =
        Pauli.measProj (Pauli.ofZ (c 0)) (t 0) *
          AncillaMeas.synProj (fun k => Pauli.ofZ (c k.succ)) (fun k => t k.succ) := fun t => by
      simp [AncillaMeas.synProj, List.ofFn_succ]
    rw [hZ, hZ, Matrix.mul_assoc, ih (fun k => c k.succ) (fun k => s k.succ), ← Matrix.mul_assoc,
      measProj_ofZ_mul_ofX, Matrix.mul_assoc]
    rfl

/-- **An `X` frame passes through the measurement of both check families.** Measuring `X`
checks and then `Z` checks on `X(v) ψ` gives `X(v)` applied to the branch of `ψ` whose `Z`
outcomes are shifted by the syndrome of `v`. -/
theorem twoRound_ofX_mulVec {r r' : ℕ} (h : Fin r → ι → F2) (hz : Fin r' → ι → F2)
    (sX : Fin r → F2) (sZ : Fin r' → F2) (v : ι → F2) (ψ : (ι → F2) → ℂ) :
    AncillaMeas.synProj (fun k => Pauli.ofZ (hz k)) sZ *ᵥ
        (AncillaMeas.synProj (fun j => Pauli.ofX (h j)) sX *ᵥ
          (Pauli.toMatrix (Pauli.ofX v) *ᵥ ψ)) =
      Pauli.toMatrix (Pauli.ofX v) *ᵥ
        (AncillaMeas.synProj (fun k => Pauli.ofZ (hz k)) (sZ + fun k => hz k ⬝ᵥ v) *ᵥ
          (AncillaMeas.synProj (fun j => Pauli.ofX (h j)) sX *ᵥ ψ)) := by
  rw [Matrix.mulVec_mulVec ψ,
    (commute_synProj (fun j => commute_toMatrix_ofX_ofX v (h j)) sX).eq.symm,
    ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec (_ *ᵥ ψ), synProj_ofZ_mul_ofX,
    ← Matrix.mulVec_mulVec]

/-! ### Hadamard duality: code deformation by qubits in `|0⟩` -/

/-- Transversal Hadamard is an involution. -/
theorem transversalH_mul_self : Clifford.transversalH ι * Clifford.transversalH ι = 1 := by
  have hs : (Clifford.transversalH ι)ᴴ = Clifford.transversalH ι := by
    ext s t
    rw [Matrix.conjTranspose_apply, Clifford.transversalH_apply', Clifford.transversalH_apply',
      dotProduct_comm]
    simp [star_pow, star_mul']
  have h := Unitary.star_mul_self_of_mem (Clifford.transversalH_mem_unitaryGroup (ι := ι))
  rwa [Matrix.star_eq_conjTranspose, hs] at h

/-- `H^{⊗n} Π^{Z} = Π^{X} H^{⊗n}` for syndrome projectors with the same supports. -/
theorem transversalH_mul_synProj_ofZ {r : ℕ} (c : Fin r → ι → F2) (t : Fin r → F2) :
    Clifford.transversalH ι * AncillaMeas.synProj (fun j => Pauli.ofZ (c j)) t =
      AncillaMeas.synProj (fun j => Pauli.ofX (c j)) t * Clifford.transversalH ι := by
  calc _ = Clifford.transversalH ι * (AncillaMeas.synProj (fun j => Pauli.ofZ (c j)) t *
        Clifford.transversalH ι) * Clifford.transversalH ι := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, transversalH_mul_self, Matrix.mul_one]
    _ = _ := by
        rw [synProj_ofZ_mul_transversalH, ← Matrix.mul_assoc, transversalH_mul_self,
          Matrix.one_mul]

open Classical in
/-- **Hadamard transform of a coset state** (Gottesman, eqs. (5.8)–(5.11)):
`H^{⊗n} |u + W⟩ = 2^{-n/2} |W| ∑_{y ∈ W⊥} (-1)^{u · y} |y⟩`. -/
theorem transversalH_mulVec_cosetW (W : Submodule F2 (ι → F2)) (u : ι → F2) :
    Clifford.transversalH ι *ᵥ cosetW W u =
      (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ Fintype.card ι * Nat.card W) •
        fun y => if y ∈ LinearCode.dual W then (-1 : ℂ) ^ (u ⬝ᵥ y).val else 0 := by
  let D : CSSCode ι := ⟨W, ⊥, fun _ _ => LinearCode.mem_dual.2 fun y hy => by
    rw [(Submodule.mem_bot F2).1 hy, zero_dotProduct]⟩
  have e : cosetW W u = D.cosetState u := by
    funext y
    simp only [cosetW, CSSCode.cosetState, vec_sub_eq_add]
    rfl
  rw [e]
  exact D.transversalH_mulVec_cosetState u

omit [DecidableEq ι] in
open Classical in
/-- Splitting a subspace `V ∋ x` by the functional `y ↦ zl · y` with `zl · x = 1`:
`(α + β) |V⟩ + (α - β) Z(zl) |V⟩ = 2 (α |U⟩ + β |x + U⟩)` for the kernel `U`. -/
theorem split_sgn (V U : Submodule F2 (ι → F2)) {x zl : ι → F2} (hxV : x ∈ V)
    (hdot : zl ⬝ᵥ x = 1) (hU : ∀ y, y ∈ U ↔ y ∈ V ∧ zl ⬝ᵥ y = 0) (α β : ℂ) :
    (α + β) • (fun y => if y ∈ V then (-1 : ℂ) ^ ((0 : ι → F2) ⬝ᵥ y).val else 0) +
        (α - β) • (fun y => if y ∈ V then (-1 : ℂ) ^ (zl ⬝ᵥ y).val else 0) =
      (2 : ℂ) • (α • cosetW U 0 + β • cosetW U x) := by
  funext y
  simp only [Pi.add_apply, Pi.smul_apply, cosetW, add_zero, zero_dotProduct, smul_eq_mul]
  by_cases hyV : y ∈ V
  · have hxy : y + x ∈ U ↔ zl ⬝ᵥ y = 1 := by
      rw [hU, dotProduct_add, hdot]
      refine ⟨fun h => ?_, fun h => ⟨V.add_mem hyV hxV, by rw [h, F2.add_self]⟩⟩
      have := h.2
      rcases F2.eq_zero_or_eq_one (zl ⬝ᵥ y) with e | e
      · rw [e, zero_add] at this; exact absurd this one_ne_zero
      · exact e
    rcases F2.eq_zero_or_eq_one (zl ⬝ᵥ y) with e | e
    · have hy : y ∈ U := (hU y).2 ⟨hyV, e⟩
      have hy' : y + x ∉ U := fun h => by rw [hxy.1 h] at e; exact one_ne_zero e
      simp [hyV, hy, hy', e, show (0 : F2).val = 0 from rfl]
      ring
    · have hy : y ∉ U := fun h => by rw [((hU y).1 h).2] at e; exact zero_ne_one e
      simp [hyV, hy, hxy.2 e, e, show (0 : F2).val = 0 from rfl,
        show (1 : F2).val = 1 from rfl]
      ring
  · have hy : y ∉ U := fun h => hyV ((hU y).1 h).1
    have hy' : y + x ∉ U := fun h => hyV (by
      have := V.add_mem ((hU _).1 h).1 hxV
      rwa [add_assoc, F2.vec_add_self, add_zero] at this)
    simp [hyV, hy, hy']


open Classical in
theorem cosetState_eq_cosetW (C : CSSCode ι) (u : ι → F2) : C.cosetState u = cosetW C.C_X u :=
  funext fun y => if_congr (by rw [vec_sub_eq_add]) rfl rfl

/-- `α|0̄⟩ + β|1̄⟩` of a CSS block is `|C_X|^{-1/2} (α|C_X⟩ + β|x + C_X⟩)`. -/
theorem ofCSS_ket_add (C : CSSCode ι) (x zl : ι → F2) (hx : x ∈ C.C_Z.dual)
    (hzl : zl ∈ C.C_X.dual) (hdot : x ⬝ᵥ zl = 1) (α β : ℂ) :
    α • (LogicalBlock.ofCSS C x zl hx hzl hdot).ket 0 +
        β • (LogicalBlock.ofCSS C x zl hx hzl hdot).ket 1 =
      ((Real.sqrt (Nat.card C.C_X) : ℝ) : ℂ)⁻¹ • (α • cosetW C.C_X 0 + β • cosetW C.C_X x) := by
  rw [LogicalBlock.ofCSS_ket_one, LogicalBlock.ket_zero]
  change α • (((Real.sqrt (Nat.card C.C_X) : ℝ) : ℂ)⁻¹ • C.cosetState 0) + _ = _
  rw [smul_comm α, smul_comm β, smul_add, ← cosetState_eq_cosetW, ← cosetState_eq_cosetW]

section DeformationZero

variable {r r' : ℕ} (h : Fin r → ι → F2) (hz : Fin r' → ι → F2) {C : CSSCode ι}
  (hC : C.C_X = LinearCode.ofGenerator (Matrix.of h))
  (hCZ : C.C_Z = LinearCode.ofGenerator (Matrix.of hz)) (x zl : ι → F2) (hx : x ∈ C.C_Z.dual)
  (hzl : zl ∈ C.C_X.dual) (hdot : x ⬝ᵥ zl = 1) (hk : C.toStabCode.numLogical = 1)

include hC hCZ hk in
/-- **Code deformation by qubits in `|0⟩`**, the Hadamard dual of `deform_frame`. For a CSS code
with one logical qubit, `X̄ = X(x)` and `Z̄ = Z(zl)`, and a subspace `U` of `C_Z^⊥` orthogonal to
`Z̄`, measuring the `X` checks and then the `Z` checks on `α|U⟩ + β|x + U⟩` gives
`c Z(w) (α|0̄⟩ + β|1̄⟩)` in every branch. The proof applies `deform_frame` to the dual code
`C.dual` and conjugates by transversal Hadamard. -/
theorem deform_frame_zero (U : Submodule F2 (ι → F2)) (hU : U ≤ C.C_Z.dual)
    (hzU : ∀ u ∈ U, zl ⬝ᵥ u = 0) (α β : ℂ) (sX : Fin r → F2) (sZ : Fin r' → F2) :
    ∃ (w : ι → F2) (c : ℂ),
      AncillaMeas.synProj (fun k => Pauli.ofZ (hz k)) sZ *ᵥ
          (AncillaMeas.synProj (fun j => Pauli.ofX (h j)) sX *ᵥ
            (α • cosetW U 0 + β • cosetW U x)) =
        c • (Pauli.toMatrix (Pauli.ofZ w) *ᵥ
          (α • (LogicalBlock.ofCSS C x zl hx hzl hdot).ket 0 +
            β • (LogicalBlock.ofCSS C x zl hx hzl hdot).ket 1)) := by
  classical
  set V : Submodule F2 (ι → F2) := U ⊔ Submodule.span F2 {x} with hVdef
  have hxV : x ∈ V := Submodule.mem_sup_right (Submodule.mem_span_singleton_self x)
  have hVZ : V ≤ C.C_Z.dual := sup_le hU ((Submodule.span_singleton_le_iff_mem _ _).2 hx)
  have hzx : zl ⬝ᵥ x = 1 := by rw [dotProduct_comm]; exact hdot
  have hUV : ∀ y, y ∈ U ↔ y ∈ V ∧ zl ⬝ᵥ y = 0 := by
    intro y
    refine ⟨fun hy => ⟨Submodule.mem_sup_left hy, hzU y hy⟩, fun ⟨hy, h0⟩ => ?_⟩
    obtain ⟨u, hu, s, hs, rfl⟩ := Submodule.mem_sup.1 hy
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hs
    rw [dotProduct_add, hzU u hu, zero_add, dotProduct_smul, hzx, smul_eq_mul, mul_one] at h0
    rw [h0, zero_smul, add_zero]
    exact hu
  have hCX : ∀ y, y ∈ C.C_X ↔ y ∈ C.C_Z.dual ∧ zl ⬝ᵥ y = 0 := by
    intro y
    refine ⟨fun hy => ⟨C.orth hy, ?_⟩, fun ⟨hy, h0⟩ =>
      mem_C_X_of_dotProduct_eq_zero x zl hx hzl hdot hk hy h0⟩
    rw [dotProduct_comm]
    exact LinearCode.mem_dual.1 hzl y hy
  have hW : ∀ k, hz k ∈ LinearCode.dual V := fun k => LinearCode.mem_dual.2 fun v hv => by
    rw [dotProduct_comm]
    exact LinearCode.mem_dual.1 (hVZ hv) _ (hCZ ▸ LinearCode.row_mem_ofGenerator _ k)
  have hzW : ∀ w ∈ LinearCode.dual V, x ⬝ᵥ w = 0 := fun w hw => LinearCode.mem_dual.1 hw x hxV
  obtain ⟨w, c, hwc⟩ := deform_frame (C := C.dual) hz h hCZ hC (LinearCode.dual V) hW zl x
    (show zl ∈ C.dual.C_Z.dual from hzl) (show x ∈ C.dual.C_X.dual from hx) hzx hzW
    (by rw [numLogical_dual]; exact hk) (α + β) (α - β) sZ sX
  have hH := congrArg (Clifford.transversalH ι *ᵥ ·) hwc
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← synProj_ofZ_mul_transversalH,
    Matrix.mul_assoc, transversalH_mul_synProj_ofZ, ← Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, Matrix.mulVec_add,
    Matrix.mulVec_smul, Matrix.mulVec_smul, transversalH_mulVec_cosetW,
    transversalH_mulVec_cosetW, LinearCode.dual_dual, smul_comm (α + β), smul_comm (α - β),
    ← smul_add, split_sgn V U hxV hzx hUV] at hH
  have hR : ∀ v, Clifford.transversalH ι *ᵥ (Pauli.toMatrix (Pauli.ofX w) *ᵥ v) =
      Pauli.toMatrix (Pauli.ofZ w) *ᵥ (Clifford.transversalH ι *ᵥ v) := fun v => by
    rw [Matrix.mulVec_mulVec, transversalH_mul_ofX, ← Matrix.mulVec_mulVec]
  have hψ : Clifford.transversalH ι *ᵥ
      ((α + β) • cosetW C.dual.C_X 0 + (α - β) • cosetW C.dual.C_X zl) =
      (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ Fintype.card ι * Nat.card C.dual.C_X) •
        (2 : ℂ) • (α • cosetW C.C_X 0 + β • cosetW C.C_X x) := by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, ← cosetState_eq_cosetW,
      ← cosetState_eq_cosetW, transversalH_mulVec_cosetState, transversalH_mulVec_cosetState,
      smul_comm (α + β), smul_comm (α - β), ← smul_add,
      split_sgn C.dual.C_X.dual C.C_X hx hzx hCX]
  rw [Matrix.mulVec_smul (Clifford.transversalH ι), hR, ofCSS_ket_add,
    Matrix.mulVec_smul (Clifford.transversalH ι), hψ] at hH
  set K : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ Fintype.card ι * Nat.card (LinearCode.dual V)
  have hK : K * 2 ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ (inv_ne_zero ?_)) ?_) two_ne_zero
    · exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'
    · exact Nat.cast_ne_zero.2 Nat.card_pos.ne'
  refine ⟨w, (K * 2)⁻¹ * c * ((Real.sqrt (Nat.card C.dual.C_X) : ℝ) : ℂ)⁻¹ *
    (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ Fintype.card ι * Nat.card C.dual.C_X) * 2 *
    ((Real.sqrt (Nat.card C.C_X) : ℝ) : ℂ), ?_⟩
  rw [ofCSS_ket_add, ← smul_right_inj hK]
  simp only [Matrix.mulVec_smul, smul_smul] at hH ⊢
  rw [hH]
  congr 1
  have hN : ((Real.sqrt (Nat.card C.C_X) : ℝ) : ℂ) ≠ 0 := by
    have : (0 : ℝ) < Nat.card C.C_X := Nat.cast_pos.2 Nat.card_pos
    exact_mod_cast (Real.sqrt_pos.2 this).ne'
  have hK0 : K ≠ 0 := left_ne_zero_of_mul hK
  field_simp

end DeformationZero

/-! ### New qubits in `|0⟩` -/

section Padding

variable {κ : Type*} [Fintype κ] [DecidableEq κ] (e : κ → ι)

/-- The configurations vanishing off `e(κ)`, the new qubits. -/
def zeroOff : Submodule F2 (ι → F2) where
  carrier := {y | ∀ q, q ∉ Set.range e → y q = 0}
  add_mem' hy hy' q hq := by simp [hy q hq, hy' q hq]
  zero_mem' _ _ := rfl
  smul_mem' a y hy q hq := by simp [hy q hq]

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem mem_zeroOff {y : ι → F2} : y ∈ zeroOff e ↔ ∀ q, q ∉ Set.range e → y q = 0 := Iff.rfl

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem add_mem_zeroOff_iff {y u : ι → F2} (hu : u ∈ zeroOff e) :
    y + u ∈ zeroOff e ↔ y ∈ zeroOff e :=
  ⟨fun h => by simpa [add_assoc, F2.vec_add_self] using (zeroOff e).add_mem h hu,
    fun h => (zeroOff e).add_mem h hu⟩

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
/-- The extension of `v` by `0` vanishes off `e(κ)`. -/
theorem extend_mem_zeroOff (v : κ → F2) : Function.extend e v 0 ∈ zeroOff e := fun _ hq =>
  Function.extend_apply' _ _ _ fun ⟨k, hk⟩ => hq ⟨k, hk⟩

open Classical in
/-- The state `ψ` on the qubits `e(κ)` and `|0⟩` on every other qubit. -/
noncomputable def zeroExt (ψ : (κ → F2) → ℂ) : (ι → F2) → ℂ := fun y =>
  if y ∈ zeroOff e then ψ (y ∘ e) else 0

omit [DecidableEq ι] [DecidableEq κ] in
/-- On configurations vanishing off `e(κ)`, a dot product is read off on `κ`. -/
theorem dotProduct_eq_comp (he : Function.Injective e) {y : ι → F2} (hy : y ∈ zeroOff e)
    (z : ι → F2) : z ⬝ᵥ y = (z ∘ e) ⬝ᵥ (y ∘ e) :=
  (Fintype.sum_of_injective e he _ (fun q => z q * y q)
    (fun q hq => by simp [show y q = 0 from hy q hq]) fun _ => rfl).symm

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem zeroExt_add (ψ φ : (κ → F2) → ℂ) : zeroExt e (ψ + φ) = zeroExt e ψ + zeroExt e φ := by
  funext y
  simp only [zeroExt, Pi.add_apply]
  split_ifs <;> simp

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem zeroExt_smul (c : ℂ) (ψ : (κ → F2) → ℂ) : zeroExt e (c • ψ) = c • zeroExt e ψ := by
  funext y
  simp only [zeroExt, Pi.smul_apply]
  split_ifs <;> simp

omit [Fintype κ] [DecidableEq κ] in
/-- `Z(z)` with `z` supported on the new qubits fixes every state padded by `|0⟩`. -/
theorem toMatrix_ofZ_mulVec_zeroExt {z : ι → F2} (hz : ∀ k, z (e k) = 0) (ψ : (κ → F2) → ℂ) :
    Pauli.toMatrix (Pauli.ofZ z) *ᵥ zeroExt e ψ = zeroExt e ψ := by
  rw [Pauli.toMatrix_ofZ_mulVec]
  funext y
  simp only [zeroExt]
  split_ifs with hy
  · rw [show z ⬝ᵥ y = 0 from Finset.sum_eq_zero fun q _ => ?_,
      show (0 : F2).val = 0 from rfl, pow_zero, one_mul]
    by_cases hq : q ∈ Set.range e
    · obtain ⟨k, rfl⟩ := hq
      rw [hz k, zero_mul]
    · rw [hy q hq, mul_zero]
  · rw [mul_zero]

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
/-- Padding a nonzero state by `|0⟩` gives a nonzero state. -/
theorem zeroExt_ne_zero (he : Function.Injective e) {ψ : (κ → F2) → ℂ} (hψ : ψ ≠ 0) :
    zeroExt e ψ ≠ 0 := by
  obtain ⟨v, hv⟩ := Function.ne_iff.1 hψ
  refine Function.ne_iff.2 ⟨Function.extend e v 0, ?_⟩
  have hcomp : Function.extend e v 0 ∘ e = v := funext fun k => he.extend_apply v 0 k
  simp only [zeroExt, Pi.zero_apply, extend_mem_zeroOff, ↓reduceIte, hcomp]
  exact hv

/-- **An `X` frame on the old qubits passes to the padded state:**
`(X(v) ψ) ⊗ |0⟩ = X(v ⊕ 0) (ψ ⊗ |0⟩)`. -/
theorem zeroExt_ofX_mulVec (he : Function.Injective e) (v : κ → F2) (ψ : (κ → F2) → ℂ) :
    zeroExt e (Pauli.toMatrix (Pauli.ofX v) *ᵥ ψ) =
      Pauli.toMatrix (Pauli.ofX (Function.extend e v 0)) *ᵥ zeroExt e ψ := by
  rw [Pauli.toMatrix_ofX_mulVec, Pauli.toMatrix_ofX_mulVec]
  funext y
  have hcomp : (y + Function.extend e v 0) ∘ e = y ∘ e + v :=
    funext fun k => by simp [he.extend_apply v 0 k]
  simp only [zeroExt, hcomp]
  by_cases hy : y ∈ zeroOff e
  · have h' := (add_mem_zeroOff_iff e (extend_mem_zeroOff e v)).2 hy
    simp only [hy, h', ↓reduceIte]
  · have h' := mt (add_mem_zeroOff_iff e (extend_mem_zeroOff e v)).1 hy
    simp only [hy, h', ↓reduceIte]

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
open Classical in
/-- Padding the coset state `|u + D⟩` by `|0⟩` gives the coset state of the configurations
vanishing on the new qubits and restricting to `D`. -/
theorem zeroExt_cosetW (D : Submodule F2 (κ → F2)) {u : κ → F2} {u' : ι → F2}
    (hu' : u' ∈ zeroOff e) (hu : u' ∘ e = u) :
    zeroExt e (cosetW D u) = cosetW (D.comap (LinearMap.funLeft F2 F2 e) ⊓ zeroOff e) u' := by
  funext y
  have hcomp : (y + u') ∘ e = y ∘ e + u := by rw [← hu]; rfl
  simp only [zeroExt, cosetW, Submodule.mem_inf, Submodule.mem_comap,
    add_mem_zeroOff_iff e hu']
  by_cases hy : y ∈ zeroOff e
  · simp only [hy, and_true, ↓reduceIte]
    exact if_congr (by rw [show LinearMap.funLeft F2 F2 e (y + u') = (y + u') ∘ e from rfl,
      hcomp]) rfl rfl
  · simp [hy]

end Padding

/-! ### Rectangular planar patches -/

section Rect

variable (a b : ℕ)

/-- The qubits of the rectangular planar patch: data qubits `(r, c)` in `a + 1` rows and `b + 1`
columns, dual qubits `(i, j)` in `a` rows and `b` columns. -/
abbrev RectQubit : Type :=
  (Fin (a + 1) × Fin (b + 1)) ⊕ (Fin a × Fin b)

/-- The rectangular planar patch `HGP(H_a, H_b)` of two open repetition checks, with `X̄` along
the rows and `Z̄` along the columns (`Planar.patch_book`). -/
def rectCode : CSSCode (RectQubit a b) :=
  CSSCode.hgp (openRepCheck a) (openRepCheck b)

/-- The `X` checks of the rectangular patch, indexed by `Fin`. -/
noncomputable def rectXChecks : Fin (Fintype.card (Fin a × Fin (b + 1))) → RectQubit a b → F2 :=
  fun j => hgpHX (openRepCheck a) (openRepCheck b) ((Fintype.equivFin _).symm j)

/-- The `Z` checks of the rectangular patch, indexed by `Fin`. -/
noncomputable def rectZChecks : Fin (Fintype.card (Fin (a + 1) × Fin b)) → RectQubit a b → F2 :=
  fun k => hgpHZ (openRepCheck a) (openRepCheck b) ((Fintype.equivFin _).symm k)

theorem rectCode_C_X_eq :
    (rectCode a b).C_X = LinearCode.ofGenerator (Matrix.of (rectXChecks a b)) := by
  rw [rectCode, CSSCode.hgp, CSSCode.ofCheck_C_X, LinearCode.ofGenerator,
    LinearCode.ofGenerator]
  congr 1
  exact ((Fintype.equivFin _).symm.surjective.range_comp _).symm

theorem rectCode_C_Z_eq :
    (rectCode a b).C_Z = LinearCode.ofGenerator (Matrix.of (rectZChecks a b)) := by
  rw [rectCode, CSSCode.hgp, CSSCode.ofCheck_C_Z, LinearCode.ofGenerator,
    LinearCode.ofGenerator]
  congr 1
  exact ((Fintype.equivFin _).symm.surjective.range_comp _).symm

/-- The rectangular patch encodes one logical qubit. -/
theorem numLogical_rectCode : (rectCode a b).toStabCode.numLogical = 1 := by
  rw [rectCode, CSSCode.numLogical_hgp, finrank_ofCheck_openRepCheck,
    finrank_ofCheck_openRepCheck, finrank_ofCheck_openRepCheck_transpose]
  simp

/-- The data qubits of column `c`. -/
def gCol (c : Fin (b + 1)) : RectQubit a b → F2 :=
  Sum.elim (fun p => if p.2 = c then 1 else 0) 0

/-- The data qubits of row `r`. -/
def gRow (r : Fin (a + 1)) : RectQubit a b → F2 :=
  Sum.elim (fun p => if p.1 = r then 1 else 0) 0

theorem gCol_dotProduct (c : Fin (b + 1)) (v : RectQubit a b → F2) :
    gCol a b c ⬝ᵥ v = ∑ r, v (.inl (r, c)) := by
  simp [gCol, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type]

/-- Every data column is a logical `Z̄`. -/
theorem gCol_mem_dual_C_X (c₀ : Fin (b + 1)) : gCol a b c₀ ∈ (rectCode a b).C_X.dual := by
  rw [rectCode, CSSCode.hgp, CSSCode.ofCheck_C_X, LinearCode.dual_ofGenerator,
    LinearCode.mem_ofCheck]
  funext ⟨i, c⟩
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
    hgpHX_apply_inl, gCol, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero,
    Finset.sum_const_zero, add_zero]
  have hswap : ∀ r : Fin (a + 1),
      ∑ c' : Fin (b + 1), (if c = c' then openRepCheck a i r else 0) *
        (if c' = c₀ then (1 : F2) else 0) =
      if c = c₀ then openRepCheck a i r else 0 := fun r => by
    rw [Finset.sum_eq_single c]
    · by_cases hc : c = c₀ <;> simp [hc]
    · intro c' _ hc'; simp [Ne.symm hc']
    · intro h; exact absurd (Finset.mem_univ c) h
  simp_rw [hswap]
  by_cases hc : c = c₀
  · simp only [hc, ↓reduceIte]
    have := openRepCheck_mulVec_apply a (fun _ => 1) i
    simp only [Matrix.mulVec, dotProduct, mul_one] at this
    rw [this, F2.add_self]
  · simp [hc]

/-- Every data row is a logical `X̄`. -/
theorem gRow_mem_dual_C_Z (r₀ : Fin (a + 1)) : gRow a b r₀ ∈ (rectCode a b).C_Z.dual := by
  rw [rectCode, CSSCode.hgp, CSSCode.ofCheck_C_Z, LinearCode.dual_ofGenerator,
    LinearCode.mem_ofCheck]
  funext ⟨r', j⟩
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
    hgpHZ_apply_inl, gRow, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero,
    Finset.sum_const_zero, add_zero]
  rw [Finset.sum_eq_single r']
  · by_cases h : r' = r₀
    · simp only [h, ite_true, mul_one]
      have := openRepCheck_mulVec_apply b (fun _ => 1) j
      simp only [Matrix.mulVec, dotProduct, mul_one] at this
      rw [this, F2.add_self]
    · simp [h]
  · intro r'' _ hr''; exact Finset.sum_eq_zero fun c _ => by simp [Ne.symm hr'']
  · simp

theorem gRow_dotProduct_gCol (r₀ : Fin (a + 1)) (c₀ : Fin (b + 1)) :
    gRow a b r₀ ⬝ᵥ gCol a b c₀ = 1 := by
  rw [dotProduct_comm, gCol_dotProduct, Finset.sum_eq_single r₀]
  · simp [gRow]
  · intro r _ hr; simp [gRow, hr]
  · simp

/-- The rectangular patch with `X̄` along the top row and `Z̄` along column `c₀`. -/
noncomputable def rectBlock (c₀ : Fin (b + 1)) : LogicalBlock (RectQubit a b) :=
  LogicalBlock.ofCSS (rectCode a b) (gRow a b 0) (gCol a b c₀) (gRow_mem_dual_C_Z a b 0)
    (gCol_mem_dual_C_X a b c₀) (gRow_dotProduct_gCol a b 0 c₀)

end Rect

/-! ### The planar patch grown by one column -/

section Planar

variable (m : ℕ)

/-- The qubits of the planar patch grown by one column: data qubits `(r, c)` with `m + 2`
columns and dual qubits `(i, j)` with `m + 1` columns. -/
abbrev GrownQubit : Type := RectQubit m (m + 1)

/-- The small patch sits in the left `m + 1` columns of the grown patch. -/
def emb : SurfaceQubit m → GrownQubit m :=
  Sum.map (fun p => (p.1, p.2.castSucc)) (fun p => (p.1, p.2.castSucc))

/-- The new column of data qubits. -/
abbrev newCol : GrownQubit m → F2 := gCol m (m + 1) (Fin.last (m + 1))

/-! #### The operator identity -/

/-- The face checks along the new column, `(r, m)` for every row gap `r`. -/
def newFace (r : Fin (m + 1)) : GrownQubit m → F2 :=
  hgpHZ (openRepCheck m) (openRepCheck (m + 1)) (r, Fin.last m)

/-- **The new faces multiply to `Z̄` of the small patch times `Z` on the new column**, as bit
strings: their sum is the old right column plus the new column (the dual qubits cancel in
pairs). -/
theorem newFaces_sum :
    ∑ r, newFace m r = gCol m (m + 1) (Fin.last m).castSucc + newCol m := by
  funext q
  rcases q with ⟨r', c⟩ | ⟨i, j⟩
  · simp only [newFace, Finset.sum_apply, hgpHZ_apply_inl, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, Pi.add_apply, gCol, Sum.elim_inl]
    simp only [openRepCheck, Matrix.of_apply, Fin.ext_iff, Fin.val_castSucc, Fin.val_last]
    have hc := c.isLt
    by_cases h1 : c.val = m
    · simp [h1]
    · by_cases h2 : c.val = m + 1
      · simp [h2]
      · simp [h1, h2]
  · simp only [newFace, Finset.sum_apply, hgpHZ_apply_inr, Pi.add_apply, gCol, Sum.elim_inr,
      Pi.zero_apply, add_zero]
    split_ifs
    · have := openRepCheck_mulVec_apply m (fun _ => 1) i
      simp only [Matrix.mulVec, dotProduct, mul_one] at this
      rw [this, F2.add_self]
    · simp

omit [DecidableEq ι] in
/-- `Z` of a sum of bit strings is the ordered product of the `Z` operators. -/
theorem ofZ_sum {n : ℕ} (f : Fin n → ι → F2) :
    (Pauli.ofZ (∑ i, f i) : Pauli ι) = (List.ofFn fun i => Pauli.ofZ (f i)).prod := by
  induction n with
  | zero => simp
  | succ n ih => rw [Fin.sum_univ_succ, List.ofFn_succ, List.prod_cons, GenPauli.ofZ_add, ih]

/-- **The operator identity** (Horsman et al., arXiv:1111.4022, Fig. 7(d)–(e), corrected): the
product of the new face checks is `Z` on the old right column (the logical `Z̄` of the small
patch, carried into the grown patch) times `Z` on the new column. -/
theorem prod_newFaces :
    (List.ofFn fun r => (Pauli.ofZ (newFace m r) : Pauli (GrownQubit m))).prod =
      Pauli.ofZ (gCol m (m + 1) (Fin.last m).castSucc) * Pauli.ofZ (newCol m) := by
  rw [← ofZ_sum, newFaces_sum, GenPauli.ofZ_add]

/-- The old right column of the grown patch is the logical `Z̄` of the small patch on the
embedded qubits, and vanishes on the new qubits. -/
theorem gCol_castSucc_comp_emb (c : Fin (m + 1)) :
    gCol m (m + 1) c.castSucc ∘ emb m =
      Sum.elim (fun p : Fin (m + 1) × Fin (m + 1) => if p.2 = c then (1 : F2) else 0) 0 := by
  funext q
  rcases q with ⟨r, c'⟩ | ⟨i, j⟩ <;> simp [gCol, emb, Fin.castSucc_inj]

/-! #### The printed growth: new qubits in `|0⟩` -/

theorem emb_injective : Function.Injective (emb m) := by
  refine Sum.map_injective.2 ⟨?_, ?_⟩ <;>
  · intro p q h
    simp only [Prod.mk.injEq, Fin.castSucc_inj] at h
    exact Prod.ext h.1 h.2

/-- The new column vanishes on the small patch. -/
theorem newCol_emb (q : SurfaceQubit m) : newCol m (emb m q) = 0 := by
  rcases q with ⟨r, c⟩ | ⟨i, j⟩ <;> simp [gCol, emb, Fin.castSucc_ne_last]

theorem commute_newCol_rectXChecks (j : Fin (Fintype.card (Fin m × Fin (m + 1 + 1)))) :
    Commute (Pauli.toMatrix (Pauli.ofZ (newCol m)))
      (Pauli.toMatrix (Pauli.ofX (rectXChecks m (m + 1) j))) :=
  commute_toMatrix_ofZ_ofX (LinearCode.mem_dual.1 (gCol_mem_dual_C_X m (m + 1) _) _
    (rectCode_C_X_eq m (m + 1) ▸ LinearCode.row_mem_ofGenerator _ j) |>.symm.trans
      (dotProduct_comm _ _)
    |>.symm)

/-- **Every branch of the printed growth is fixed by `Z̄` of the grown patch** (Horsman et al.,
arXiv:1111.4022, Fig. 7(d)–(e), refuted). With the small patch in any state `ψ` and every new
qubit in `|0⟩`, every outcome `(s_X, s_Z)` of the checks of the grown patch leaves a state fixed
by `Z` on the new column, a logical `Z̄` of the grown patch: the growth measures `Z̄`. -/
theorem growZero_logZ_fixed (ψ : (SurfaceQubit m → F2) → ℂ)
    (sX : Fin (Fintype.card (Fin m × Fin (m + 1 + 1))) → F2)
    (sZ : Fin (Fintype.card (Fin (m + 1) × Fin (m + 1))) → F2) :
    Pauli.toMatrix (rectBlock m (m + 1) (Fin.last (m + 1))).logZ *ᵥ
        (AncillaMeas.synProj (fun j => Pauli.ofX (rectXChecks m (m + 1) j)) sX *ᵥ
          (AncillaMeas.synProj (fun k => Pauli.ofZ (rectZChecks m (m + 1) k)) sZ *ᵥ
            zeroExt (emb m) ψ)) =
      AncillaMeas.synProj (fun j => Pauli.ofX (rectXChecks m (m + 1) j)) sX *ᵥ
        (AncillaMeas.synProj (fun k => Pauli.ofZ (rectZChecks m (m + 1) k)) sZ *ᵥ
          zeroExt (emb m) ψ) :=
  synProj_fixed (commute_newCol_rectXChecks m) sX
    (synProj_fixed (fun _ => commute_toMatrix_ofZ_ofZ _ _) sZ
      (toMatrix_ofZ_mulVec_zeroExt (emb m) (newCol_emb m) ψ))

/-- **The printed growth is false** (Horsman et al., arXiv:1111.4022, §4.2, Fig. 7(d)–(e), line 289
of `Planar.tex`: "Additional physical qubits are prepared in `|0⟩` … to give a distance-4 logical
qubit in state `α|0⟩_L + β|1⟩_L`"). Take the small patch in
`|+̄⟩` (`α = β`) and every new qubit in `|0⟩`. Some outcome of the checks of the grown patch occurs
with nonzero amplitude, and its branch is not `c P |+̄⟩` for any Pauli frame `P` and scalar `c`:
the logical state is not preserved. -/
theorem growZero_ketPlus_not_frame (B : LogicalBlock (SurfaceQubit m)) :
    ∃ sX sZ,
      AncillaMeas.synProj (fun j => Pauli.ofX (rectXChecks m (m + 1) j)) sX *ᵥ
          (AncillaMeas.synProj (fun k => Pauli.ofZ (rectZChecks m (m + 1) k)) sZ *ᵥ
            zeroExt (emb m) B.ketPlus) ≠ 0 ∧
        ∀ (P : Pauli (GrownQubit m)) (c : ℂ),
          AncillaMeas.synProj (fun j => Pauli.ofX (rectXChecks m (m + 1) j)) sX *ᵥ
              (AncillaMeas.synProj (fun k => Pauli.ofZ (rectZChecks m (m + 1) k)) sZ *ᵥ
                zeroExt (emb m) B.ketPlus) ≠
            c • (Pauli.toMatrix P *ᵥ (rectBlock m (m + 1) (Fin.last (m + 1))).ketPlus) := by
  have hne : B.ketPlus ≠ 0 := fun h0 => by
    have := B.star_ketX_dotProduct 0 0
    simp [LogicalBlock.ketPlus] at h0
    simp [h0] at this
  obtain ⟨sX, sZ, hs⟩ :=
    exists_twoRound_branch_ne_zero _ _ (zeroExt_ne_zero (emb m) (emb_injective m) hne)
  refine ⟨sX, sZ, hs, fun P c heq => hs ?_⟩
  have hc := coeff_eq_zero_of_logZ_fixed _ (growZero_logZ_fixed m B.ketPlus sX sZ) P c heq
  rw [heq, hc, zero_smul]

/-! #### The corrected growth: new qubits in `|+⟩` -/

/-- The input of the corrected growth, unnormalized: the state `ψ` of the small patch and `|+⟩`
on every new qubit. -/
def plusPad (ψ : (SurfaceQubit m → F2) → ℂ) : (GrownQubit m → F2) → ℂ := fun y =>
  ψ (y ∘ emb m)

/-- The configurations of the grown patch whose restriction to the small patch is in `C_X`. -/
def extW : Submodule F2 (GrownQubit m → F2) :=
  (surfaceCode m).C_X.comap (LinearMap.funLeft F2 F2 (emb m))

theorem mem_extW (y : GrownQubit m → F2) : y ∈ extW m ↔ y ∘ emb m ∈ (surfaceCode m).C_X :=
  Iff.rfl

/-- The `X` checks of the grown patch restrict to `X` checks of the small patch (or to `0` on the
new column). -/
theorem rectXChecks_mem_extW (j : Fin (Fintype.card (Fin m × Fin (m + 1 + 1)))) :
    rectXChecks m (m + 1) j ∈ extW m := by
  rw [mem_extW, rectXChecks]
  obtain ⟨i, c⟩ := (Fintype.equivFin (Fin m × Fin (m + 1 + 1))).symm j
  induction c using Fin.lastCases with
  | last =>
    convert (surfaceCode m).C_X.zero_mem
    funext q
    rcases q with ⟨r, c'⟩ | ⟨i', j'⟩
    · simp only [emb, Function.comp_apply, Sum.map_inl, hgpHX_apply_inl, Pi.zero_apply]
      rw [ite_eq_right_iff]
      intro h
      exact absurd h.symm (Fin.castSucc_ne_last _)
    · simp only [emb, Function.comp_apply, Sum.map_inr, hgpHX_apply_inr, Pi.zero_apply]
      split_ifs
      · simp only [openRepCheck, Matrix.of_apply, Fin.val_castSucc, Fin.val_last]
        have := j'.isLt
        rw [ite_eq_right_iff]
        intro h
        omega
      · rfl
  | cast c =>
    have e : hgpHX (openRepCheck m) (openRepCheck (m + 1)) (i, c.castSucc) ∘ emb m =
        hgpHX (openRepCheck m) (openRepCheck m) (i, c) := by
      funext q
      rcases q with ⟨r, c'⟩ | ⟨i', j'⟩
      · simp [emb, Fin.castSucc_inj]
      · simp only [emb, Function.comp_apply, Sum.map_inr, hgpHX_apply_inr]
        split_ifs
        · simp [openRepCheck]
        · rfl
    rw [e, surfaceCode, CSSCode.hgp, CSSCode.ofCheck_C_X]
    exact LinearCode.row_mem_ofGenerator _ _

theorem gRow_comp_emb : gRow m (m + 1) 0 ∘ emb m = xRow m 0 := by
  funext q
  rcases q with ⟨r, c⟩ | ⟨i, j⟩ <;> simp [gRow, xRow, emb]

theorem gCol_zero_dotProduct_eq_zero (w : GrownQubit m → F2) (hw : w ∈ extW m) :
    gCol m (m + 1) 0 ⬝ᵥ w = 0 := by
  have h := LinearCode.mem_dual.1 (surfaceZLogLeft_mem_dual_C_X m) _ hw
  rw [gCol_dotProduct, ← h]
  simp [dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, surfaceZLogLeft, emb]

theorem plusPad_ket (a : F2) :
    plusPad m ((rowBlock m 0).ket a) =
      ((Real.sqrt (Nat.card (surfaceCode m).C_X) : ℝ) : ℂ)⁻¹ •
        cosetW (extW m) (if a = 0 then 0 else gRow m (m + 1) 0) := by
  funext y
  rcases F2.eq_zero_or_eq_one a with rfl | rfl
  · simp only [plusPad, rowBlock, LogicalBlock.ket_zero, Pi.smul_apply, cosetW, ↓reduceIte]
    change ((Real.sqrt _ : ℝ) : ℂ)⁻¹ • (surfaceCode m).cosetState 0 (y ∘ emb m) = _
    have h1 : y ∘ emb m - 0 ∈ (surfaceCode m).C_X ↔ y + 0 ∈ extW m := by
      rw [sub_zero, add_zero]; rfl
    simp only [CSSCode.cosetState, smul_eq_mul]
    split_ifs with ha hb hb
    · rfl
    · exact absurd (h1.1 ha) hb
    · exact absurd (h1.2 hb) ha
    · rfl
  · rw [rowBlock, LogicalBlock.ofCSS_ket_one]
    simp only [plusPad, Pi.smul_apply, cosetW, CSSCode.cosetState,
      show (1 : F2) ≠ 0 by decide, ↓reduceIte]
    have e : y ∘ emb m - xRow m 0 = (y + gRow m (m + 1) 0) ∘ emb m := by
      rw [Function.comp_def, Function.comp_def, ← gRow_comp_emb]
      funext q
      simp [sub_eq_add_neg]
    rw [e, mem_extW]

/-- **The corrected growth** (Horsman et al., arXiv:1111.4022, §4.2, Fig. 7(d)–(e), corrected).
Grow the planar patch of distance `m + 1` holding `α|0̄⟩ + β|1̄⟩` by one column past the ends of
its `X̄` rows, with every new qubit in `|+⟩`, and measure the `Z` checks and then the `X` checks of
the grown patch. Every outcome branch is `c X(w) (α|0̄⟩ + β|1̄⟩)` in the grown patch: the logical
state is preserved up to the Pauli frame `X(w)` chosen by the outcomes. -/
theorem surfaceGrow_frame (α β : ℂ) (sX : Fin (Fintype.card (Fin m × Fin (m + 1 + 1))) → F2)
    (sZ : Fin (Fintype.card (Fin (m + 1) × Fin (m + 1))) → F2) :
    ∃ (w : GrownQubit m → F2) (c : ℂ),
      AncillaMeas.synProj (fun j => Pauli.ofX (rectXChecks m (m + 1) j)) sX *ᵥ
          (AncillaMeas.synProj (fun k => Pauli.ofZ (rectZChecks m (m + 1) k)) sZ *ᵥ
            plusPad m (α • (rowBlock m 0).ket 0 + β • (rowBlock m 0).ket 1)) =
        c • (Pauli.toMatrix (Pauli.ofX w) *ᵥ
          (α • (rectBlock m (m + 1) (Fin.last (m + 1))).ket 0 +
            β • (rectBlock m (m + 1) (Fin.last (m + 1))).ket 1)) := by
  have hin : plusPad m (α • (rowBlock m 0).ket 0 + β • (rowBlock m 0).ket 1) =
      ((Real.sqrt (Nat.card (surfaceCode m).C_X) : ℝ) : ℂ)⁻¹ •
        (α • cosetW (extW m) 0 + β • cosetW (extW m) (gRow m (m + 1) 0)) := by
    have e0 := plusPad_ket m 0
    have e1 := plusPad_ket m 1
    simp only [show (1 : F2) ≠ 0 by decide, ↓reduceIte] at e0 e1
    funext y
    have h0 := congrFun e0 y
    have h1 := congrFun e1 y
    simp only [plusPad, Pi.smul_apply, Pi.add_apply, smul_eq_mul] at h0 h1 ⊢
    rw [h0, h1]
    ring
  obtain ⟨w, c, hwc⟩ := deform_frame (rectXChecks m (m + 1)) (rectZChecks m (m + 1))
    (rectCode_C_X_eq m (m + 1)) (rectCode_C_Z_eq m (m + 1)) (extW m) (rectXChecks_mem_extW m)
    (gRow m (m + 1) 0) (gCol m (m + 1) 0) (gRow_mem_dual_C_Z m (m + 1) 0)
    (gCol_mem_dual_C_X m (m + 1) 0) (gRow_dotProduct_gCol m (m + 1) 0 0)
    (gCol_zero_dotProduct_eq_zero m) (numLogical_rectCode m (m + 1)) α β sX sZ
  refine ⟨w, ((Real.sqrt (Nat.card (surfaceCode m).C_X) : ℝ) : ℂ)⁻¹ * c, ?_⟩
  rw [hin, Matrix.mulVec_smul, Matrix.mulVec_smul, hwc, smul_smul]
  rfl

end Planar

/-! ### The planar patch grown by one row past the ends of its `Z̄` columns -/

section RowGrowth

variable (a b : ℕ)

/-- The rectangle sits in the top `a + 1` rows of the rectangle grown by one row. -/
def rowEmb : RectQubit a b → RectQubit (a + 1) b :=
  Sum.map (fun p => (p.1.castSucc, p.2)) (fun p => (p.1.castSucc, p.2))

theorem rowEmb_injective : Function.Injective (rowEmb a b) := by
  refine Sum.map_injective.2 ⟨?_, ?_⟩ <;>
  · intro p q h
    simp only [Prod.mk.injEq, Fin.castSucc_inj] at h
    exact Prod.ext h.1 h.2

theorem gCol_comp_rowEmb (c : Fin (b + 1)) : gCol (a + 1) b c ∘ rowEmb a b = gCol a b c := by
  funext q
  rcases q with ⟨r, c'⟩ | ⟨i, j⟩ <;> simp [gCol, rowEmb]

theorem gRow_comp_rowEmb : gRow (a + 1) b 0 ∘ rowEmb a b = gRow a b 0 := by
  funext q
  rcases q with ⟨r, c⟩ | ⟨i, j⟩ <;> simp [gRow, rowEmb]

/-- The top row of the grown rectangle vanishes on the new row. -/
theorem gRow_mem_zeroOff : gRow (a + 1) b 0 ∈ zeroOff (rowEmb a b) := by
  intro q hq
  rcases q with ⟨r, c⟩ | ⟨i, j⟩
  · simp only [gRow, Sum.elim_inl, ite_eq_right_iff]
    rintro rfl
    exact absurd ⟨.inl (0, c), by simp [rowEmb]⟩ hq
  · rfl

/-- The `Z` checks of the grown rectangle restrict to `Z` checks of the small one, or to `0` (the
faces of the new row). -/
theorem rectZChecks_comp_rowEmb_mem (k : Fin (Fintype.card (Fin (a + 1 + 1) × Fin b))) :
    rectZChecks (a + 1) b k ∘ rowEmb a b ∈ (rectCode a b).C_Z := by
  rw [rectZChecks]
  obtain ⟨r, j⟩ := (Fintype.equivFin (Fin (a + 1 + 1) × Fin b)).symm k
  induction r using Fin.lastCases with
  | last =>
    convert (rectCode a b).C_Z.zero_mem
    funext q
    rcases q with ⟨r', c⟩ | ⟨i, j'⟩
    · simp only [rowEmb, Function.comp_apply, Sum.map_inl, hgpHZ_apply_inl, Pi.zero_apply]
      rw [ite_eq_right_iff]
      intro h
      exact absurd h.symm (Fin.castSucc_ne_last _)
    · simp only [rowEmb, Function.comp_apply, Sum.map_inr, hgpHZ_apply_inr, Pi.zero_apply]
      split_ifs
      · simp only [openRepCheck, Matrix.of_apply, Fin.val_castSucc, Fin.val_last]
        have := i.isLt
        rw [ite_eq_right_iff]
        intro h
        omega
      · rfl
  | cast r =>
    have e : hgpHZ (openRepCheck (a + 1)) (openRepCheck b) (r.castSucc, j) ∘ rowEmb a b =
        hgpHZ (openRepCheck a) (openRepCheck b) (r, j) := by
      funext q
      rcases q with ⟨r', c⟩ | ⟨i, j'⟩
      · simp [rowEmb, Fin.castSucc_inj]
      · simp only [rowEmb, Function.comp_apply, Sum.map_inr, hgpHZ_apply_inr]
        split_ifs
        · simp [openRepCheck]
        · rfl
    rw [e, rectCode, CSSCode.hgp, CSSCode.ofCheck_C_Z]
    exact LinearCode.row_mem_ofGenerator _ _

/-- **Growth past the ends of the `Z̄` strings, with every new qubit in `|0⟩`** (Horsman et al.,
arXiv:1111.4022, §4.2, Fig. 7(d)–(e), the growth past the boundary where the logical `Z`
strings end, with the source's initial state `|0⟩`). Grow the rectangular patch with `a + 1`
rows holding `α|0̄⟩ + β|1̄⟩` by one row below its bottom boundary, where its `Z̄` columns end,
with every new qubit in `|0⟩`, and measure the `X` checks and then the `Z` checks of the grown
patch. Every outcome branch is `c Z(w) (α|0̄⟩ + β|1̄⟩)` in the grown patch, with `Z̄` along the
extended column `c₀`: the logical state is preserved up to the Pauli frame `Z(w)` chosen by the
outcomes. -/
theorem rowGrow_frame (c₀ : Fin (b + 1)) (α β : ℂ)
    (sX : Fin (Fintype.card (Fin (a + 1) × Fin (b + 1))) → F2)
    (sZ : Fin (Fintype.card (Fin (a + 1 + 1) × Fin b)) → F2) :
    ∃ (w : RectQubit (a + 1) b → F2) (c : ℂ),
      AncillaMeas.synProj (fun k => Pauli.ofZ (rectZChecks (a + 1) b k)) sZ *ᵥ
          (AncillaMeas.synProj (fun j => Pauli.ofX (rectXChecks (a + 1) b j)) sX *ᵥ
            zeroExt (rowEmb a b) (α • (rectBlock a b c₀).ket 0 + β • (rectBlock a b c₀).ket 1)) =
        c • (Pauli.toMatrix (Pauli.ofZ w) *ᵥ
          (α • (rectBlock (a + 1) b c₀).ket 0 + β • (rectBlock (a + 1) b c₀).ket 1)) := by
  set e := rowEmb a b
  set U : Submodule F2 (RectQubit (a + 1) b → F2) :=
    (rectCode a b).C_X.comap (LinearMap.funLeft F2 F2 e) ⊓ zeroOff e with hUdef
  have hin : zeroExt e (α • (rectBlock a b c₀).ket 0 + β • (rectBlock a b c₀).ket 1) =
      ((Real.sqrt (Nat.card (rectCode a b).C_X) : ℝ) : ℂ)⁻¹ •
        (α • cosetW U 0 + β • cosetW U (gRow (a + 1) b 0)) := by
    rw [rectBlock, ofCSS_ket_add, zeroExt_smul, zeroExt_add, zeroExt_smul, zeroExt_smul,
      zeroExt_cosetW e _ (u := 0) (zeroOff e).zero_mem rfl,
      zeroExt_cosetW e _ (gRow_mem_zeroOff a b) (gRow_comp_rowEmb a b)]
  have hU : U ≤ (rectCode (a + 1) b).C_Z.dual := fun y hy =>
    (mem_dual_C_Z_iff_checks (rectZChecks (a + 1) b) (rectCode_C_Z_eq (a + 1) b) y).2 fun k => by
      rw [dotProduct_eq_comp e (rowEmb_injective a b) hy.2]
      exact LinearCode.mem_dual.1 ((rectCode a b).orth hy.1) _ (rectZChecks_comp_rowEmb_mem a b k)
  have hzU : ∀ u ∈ U, gCol (a + 1) b c₀ ⬝ᵥ u = 0 := fun u hu => by
    rw [dotProduct_eq_comp e (rowEmb_injective a b) hu.2, gCol_comp_rowEmb, dotProduct_comm]
    exact LinearCode.mem_dual.1 (gCol_mem_dual_C_X a b c₀) _ hu.1
  obtain ⟨w, c, hwc⟩ := deform_frame_zero (rectXChecks (a + 1) b) (rectZChecks (a + 1) b)
    (rectCode_C_X_eq (a + 1) b) (rectCode_C_Z_eq (a + 1) b) (gRow (a + 1) b 0) (gCol (a + 1) b c₀)
    (gRow_mem_dual_C_Z (a + 1) b 0) (gCol_mem_dual_C_X (a + 1) b c₀)
    (gRow_dotProduct_gCol (a + 1) b 0 c₀) (numLogical_rectCode (a + 1) b) U hU hzU α β sX sZ
  refine ⟨w, ((Real.sqrt (Nat.card (rectCode a b).C_X) : ℝ) : ℂ)⁻¹ * c, ?_⟩
  rw [hin, Matrix.mulVec_smul, Matrix.mulVec_smul, hwc, smul_smul]
  rfl

end RowGrowth

/-! ### Growth in both directions -/

/-- **Growth in both directions, with the corrected initial states** (Horsman et al.,
arXiv:1111.4022, §4.2, Fig. 7(d)–(e), corrected: the new qubits are added along the bottom row
and the right column). Start from the planar patch of distance `m + 1` holding
`α|0̄⟩ + β|1̄⟩`. Grow it by one column past the ends of its `X̄` rows with the new qubits in
`|+⟩`, and measure the `Z` checks and then the `X` checks (`surfaceGrow_frame`); then grow the
result by one row past the ends of its `Z̄` columns with the new qubits, the corner included, in
`|0⟩`, and measure the `X` checks and then the `Z` checks (`rowGrow_frame`). Every outcome branch
is `c X(w_X) Z(w_Z) (α|0̄⟩ + β|1̄⟩)` in the planar patch of distance `m + 2`
(`rectCode (m + 1) (m + 1)`, which is `surfaceCode (m + 1)`), with `X̄` along the top row and
`Z̄` along the new column: the logical state is preserved up to a Pauli frame chosen by the
outcomes. -/
theorem surfaceGrowBoth_frame (m : ℕ) (α β : ℂ)
    (sX₁ : Fin (Fintype.card (Fin m × Fin (m + 1 + 1))) → F2)
    (sZ₁ : Fin (Fintype.card (Fin (m + 1) × Fin (m + 1))) → F2)
    (sX₂ : Fin (Fintype.card (Fin (m + 1) × Fin (m + 1 + 1))) → F2)
    (sZ₂ : Fin (Fintype.card (Fin (m + 1 + 1) × Fin (m + 1))) → F2) :
    ∃ (wX wZ : RectQubit (m + 1) (m + 1) → F2) (c : ℂ),
      AncillaMeas.synProj (fun k => Pauli.ofZ (rectZChecks (m + 1) (m + 1) k)) sZ₂ *ᵥ
          (AncillaMeas.synProj (fun j => Pauli.ofX (rectXChecks (m + 1) (m + 1) j)) sX₂ *ᵥ
            zeroExt (rowEmb m (m + 1))
              (AncillaMeas.synProj (fun j => Pauli.ofX (rectXChecks m (m + 1) j)) sX₁ *ᵥ
                (AncillaMeas.synProj (fun k => Pauli.ofZ (rectZChecks m (m + 1) k)) sZ₁ *ᵥ
                  plusPad m (α • (rowBlock m 0).ket 0 + β • (rowBlock m 0).ket 1)))) =
        c • (Pauli.toMatrix (Pauli.ofX wX) *ᵥ (Pauli.toMatrix (Pauli.ofZ wZ) *ᵥ
          (α • (rectBlock (m + 1) (m + 1) (Fin.last (m + 1))).ket 0 +
            β • (rectBlock (m + 1) (m + 1) (Fin.last (m + 1))).ket 1))) := by
  obtain ⟨w₁, c₁, h₁⟩ := surfaceGrow_frame m α β sX₁ sZ₁
  set v := Function.extend (rowEmb m (m + 1)) w₁ 0
  obtain ⟨w₂, c₂, h₂⟩ := rowGrow_frame m (m + 1) (Fin.last (m + 1)) α β sX₂
    (sZ₂ + fun k => rectZChecks (m + 1) (m + 1) k ⬝ᵥ v)
  refine ⟨v, w₂, c₁ * c₂, ?_⟩
  rw [h₁, zeroExt_smul, zeroExt_ofX_mulVec _ (rowEmb_injective m (m + 1)), Matrix.mulVec_smul,
    Matrix.mulVec_smul, twoRound_ofX_mulVec, h₂, Matrix.mulVec_smul, smul_smul]

end PatchGrowth
