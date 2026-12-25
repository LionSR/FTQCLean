/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SurfaceUniversalLogic

/-!
# Noisy preparation of the encoded `|0̄⟩` and `|+̄⟩` on surface-code patches

Gottesman, *Surviving as a Quantum Computer in a Classical World*, §17.3.2 (state preparation
for surface codes) and §17.3.5. A readout with delivery (`SurfaceComputation.readStep`) assumes
that the delivered patch state is the intended one (`needs`). Here the delivered state is
*produced* by a noisy preparation, and the assumption is replaced by a witnessed failure event.

## The preparation

Two patches are prepared together: all physical qubits start in `|0⟩` (the vector
`Pi.single 0 1`), then one noisy memory step of the two patches is run
(`SurfaceComputation.memoryStepXZ`: `T + 1` rounds of data `X` and `Z` errors and noisy
measurements of all checks, a perfect readout, and the corrections of the two spacetime
decoders). The first round of `X` checks projects `|0…0⟩` onto a random `X` syndrome, that is,
onto the encoded `|0̄ 0̄⟩` up to a `Z` frame; the `Z` decoder removes the frame up to an operator
with trivial `X` syndrome, which fixes `|0̄ 0̄⟩`. So the preparation fails only if the `X`
decoder fails (`SurfaceComputation.MemFails`), an event with a cluster witness
(`witnessed_memoryStepFT`); the `Z` decoder need only be consistent.

## Main definitions and statements

* `Step.discharge`: a step whose requirement is implied by the complement of an event becomes a
  step with no requirement that also fails on that event.
* `prepZeroPair`, `prepZeroPair_law`: the prepared pair is a multiple of `|0̄ 0̄⟩` unless the
  `X` decoder fails.
* `prepZero`, `prepPlus`: the state of the left patch after a destructive `Z` readout of the
  partner (outcome `r`), and its image under the transversal Hadamard with transposition
  (the same protocol with the roles of `X` and `Z` exchanged on the transposed patch).
* `prepZeroStep`, `prepPlusStep`: **reset of a patch** to `|0̄⟩`, `|+̄⟩` as a two-patch step with
  no requirement; `witnessed_prepZeroStep`, `witnessed_prepPlusStep`.

## Restrictions

The preparation is that of a pair of patches under the two-patch phenomenological model of
`memoryStepXZ` (data errors, report flips, a perfect final readout); the partner patch is
measured out. A reset first reads the old content of the patch, and fails if that readout
fails, although its outcome is discarded.
-/

open Finset Matrix
open ComposableFT (clusterBound)

namespace SurfaceComputation

namespace Step

variable {Ω V : Type*} [Fintype V] [DecidableEq V] {S : Submodule ℂ (V → ℂ)}

/-- **Discharging a requirement.** If the requirement of the step `g` holds whenever the event
`F` does not occur, then `g` with the failure event `g.fails ∨ F` is a step with no
requirement. -/
def discharge (g : Step Ω V S) (F : Ω → Prop) (h : ∀ ω, ¬ F ω → g.needs ω) : Step Ω V S where
  op := g.op
  ideal := g.ideal
  fails ω := g.fails ω ∨ F ω
  needs _ := True
  law ω hf _ := g.law ω (fun h' => hf (Or.inl h')) (h ω fun h' => hf (Or.inr h'))
  maps := g.maps

@[simp] theorem discharge_ideal (g : Step Ω V S) (F : Ω → Prop) (h : ∀ ω, ¬ F ω → g.needs ω) :
    (g.discharge F h).ideal = g.ideal := rfl

@[simp] theorem discharge_op (g : Step Ω V S) (F : Ω → Prop) (h : ∀ ω, ¬ F ω → g.needs ω) :
    (g.discharge F h).op = g.op := rfl

end Step

open LatticeSurgery LatticeSurgery.Seam LatticeSurgery.Seam.Noise LatticeSurgery.Seam.Time
  LatticeSurgery.Seam.Time.Detector ZFrame SurfaceUniversal PatchRegister
open Toric.Extraction (bitSign)
open LatticeSurgery.Seam.Persistent (shift)

variable {m T : ℕ} {Ω : Type*}

section XMeas

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The `X` shift `X^u` maps the zero word to the word `u`. -/
theorem shift_mulVec_single_zero (u y : ι → F2) :
    (shift u *ᵥ (Pi.single 0 1 : (ι → F2) → ℂ)) y = if u = y then 1 else 0 := by
  rw [Matrix.mulVec_single_one]
  simp [Pauli.toMatrix_apply, eq_comm]

/-- The amplitudes of the projection of the zero word onto the `X`-syndrome outcome `r`: a
character sum over the products of checks equal to the given word. -/
theorem xMeas_single_zero_apply (H : Matrix κ ι F2) (r : κ → F2) (y : ι → F2) :
    (xMeas H r *ᵥ (Pi.single 0 1 : (ι → F2) → ℂ)) y = (2 : ℂ)⁻¹ ^ Fintype.card κ *
      ∑ g : κ → F2, if Hᵀ *ᵥ g = y then bitSign (r ⬝ᵥ g) else 0 := by
  simp only [xMeas, Matrix.smul_mulVec, Matrix.sum_mulVec, Pi.smul_apply, Finset.sum_apply,
    smul_eq_mul, shift_mulVec_single_zero, mul_ite, mul_one, mul_zero]

/-- The projection of the zero word onto the syndrome `H a` is the projection onto the trivial
syndrome followed by `Z^a`. -/
theorem xMeas_syndrome_single_zero (H : Matrix κ ι F2) (a : ι → F2) :
    xMeas H (H *ᵥ a) *ᵥ (Pi.single 0 1 : (ι → F2) → ℂ) =
      zph a *ᵥ (xMeas H 0 *ᵥ Pi.single 0 1) := by
  funext y
  rw [zph_eq, Matrix.mulVec_diagonal, xMeas_single_zero_apply, xMeas_single_zero_apply,
    Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine sum_congr rfl fun g _ => ?_
  split_ifs with h
  · subst h
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, zero_dotProduct]
    simp [bitSign, mul_comm]
  · simp

/-- The projection of the zero word onto an outcome `r` that is not a syndrome vanishes: a
product of checks `Hᵀ g₀ = 0` with `r · g₀ = 1` pairs the terms with opposite signs. -/
theorem xMeas_single_zero_eq_zero (H : Matrix κ ι F2) {r g₀ : κ → F2} (h0 : Hᵀ *ᵥ g₀ = 0)
    (h1 : r ⬝ᵥ g₀ = 1) : xMeas H r *ᵥ (Pi.single 0 1 : (ι → F2) → ℂ) = 0 := by
  funext y
  rw [xMeas_single_zero_apply, Pi.zero_apply]
  set f : (κ → F2) → ℂ := fun g => if Hᵀ *ᵥ g = y then bitSign (r ⬝ᵥ g) else 0
  have hf (g : κ → F2) : f (g + g₀) = -f g := by
    simp only [f, Matrix.mulVec_add, h0, add_zero, dotProduct_add, h1, Toric.Extraction.sign_add]
    split_ifs <;> simp [bitSign, show (1 : F2).val = 1 from rfl]
  have hs : ∑ g, f g = -∑ g, f g :=
    calc ∑ g, f g = ∑ g, f (g + g₀) := (Equiv.sum_comp (Equiv.addRight g₀) f).symm
      _ = -∑ g, f g := by rw [← Finset.sum_neg_distrib]; exact sum_congr rfl fun g _ => hf g
  rw [show ∑ g, f g = 0 from by linear_combination hs / 2, mul_zero]

/-- The projection of the zero word onto the trivial syndrome is constant on the row space of
the checks and vanishes outside it. -/
theorem xMeas_zero_single_zero_apply (H : Matrix κ ι F2) (y : ι → F2) :
    (xMeas H 0 *ᵥ (Pi.single 0 1 : (ι → F2) → ℂ)) y =
      if ∃ g, Hᵀ *ᵥ g = y then (xMeas H 0 *ᵥ (Pi.single 0 1 : (ι → F2) → ℂ)) 0 else 0 := by
  split_ifs with h
  · obtain ⟨g₁, rfl⟩ := h
    rw [xMeas_single_zero_apply, xMeas_single_zero_apply,
      ← Equiv.sum_comp (Equiv.addRight g₁)]
    congr 1
    refine sum_congr rfl fun g _ => ?_
    simp only [Equiv.coe_addRight, Matrix.mulVec_add, add_eq_right, zero_dotProduct]
  · rw [xMeas_single_zero_apply, sum_eq_zero fun g _ => ite_eq_right fun hg => h ⟨g, hg⟩,
      mul_zero]

end XMeas

/-- An outcome `w` that is not a syndrome `H a` has odd overlap with some product of checks
`g₀` with `Hᵀ g₀ = 0`. -/
theorem exists_of_not_syndrome {ι κ : Type} [Fintype ι] [Fintype κ] (H : Matrix κ ι F2)
    {w : κ → F2} (hw : ¬ ∃ a, w = H *ᵥ a) : ∃ g₀, Hᵀ *ᵥ g₀ = 0 ∧ w ⬝ᵥ g₀ = 1 := by
  have hmem : w ∉ (LinearCode.ofCheck Hᵀ).dual := by
    rw [← LinearCode.dual_ofGenerator, LinearCode.dual_dual, LinearCode.mem_ofGenerator]
    rintro ⟨c, hc⟩
    exact hw ⟨c, by rw [← hc, Matrix.vecMul_transpose]⟩
  rw [LinearCode.mem_dual] at hmem
  push Not at hmem
  obtain ⟨g₀, hg, hne⟩ := hmem
  refine ⟨g₀, LinearCode.mem_ofCheck.mp hg, ?_⟩
  rw [dotProduct_comm]
  exact (F2.eq_zero_or_eq_one _).resolve_left hne

/-- The `X`-stabilizer words of a patch are the products of its `X` checks. -/
theorem mem_C_X_iff (y : SurfaceQubit m → F2) :
    y ∈ (surfaceCode m).C_X ↔
      ∃ c, (hgpHX (openRepCheck m) (openRepCheck m))ᵀ *ᵥ c = y := by
  rw [surfaceCode, CSSCode.hgp, CSSCode.ofCheck_C_X, LinearCode.mem_ofGenerator]
  simp only [Matrix.mulVec_transpose]

open Classical in
/-- The amplitudes of `|0̄⟩`: `1 / nX` on the `X`-stabilizer words, `0` elsewhere. -/
theorem ket_zero_apply (x : SurfaceQubit m → F2) :
    (surfaceLogicalBlock m).ket 0 x = if x ∈ (surfaceCode m).C_X then (nX m)⁻¹ else 0 := by
  rw [ket_eq_coset, zero_smul, Pi.smul_apply, CSSCode.cosetState, sub_zero, smul_eq_mul,
    mul_ite, mul_one, mul_zero]

/-- A product of the `X` checks of the two patches is a product of checks on each patch. -/
theorem mergePatchHX_transpose_mulVec (g : SurfaceMergeXCheck m → F2) :
    (mergePatchHX m)ᵀ *ᵥ g = Sum.elim
      ((hgpHX (openRepCheck m) (openRepCheck m))ᵀ *ᵥ (g ∘ Sum.inl))
      ((hgpHX (openRepCheck m) (openRepCheck m))ᵀ *ᵥ (g ∘ Sum.inr)) := by
  have hl (r) (q) := congrFun (mergePatchHX_row_inl (m := m) r) q
  have hr (r) (q) := congrFun (mergePatchHX_row_inr (m := m) r) q
  simp only [Matrix.row_apply] at hl hr
  funext q
  rcases q with q | q <;>
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, hl, hr, Matrix.transpose_apply]

/-- The normalization `nX m` of the logical basis states is nonzero. -/
theorem nX_ne_zero (m : ℕ) : nX m ≠ 0 := by
  rw [nX, Complex.ofReal_ne_zero, Real.sqrt_ne_zero']
  exact_mod_cast Nat.card_pos

/-- The encoded state `|0̄ 0̄⟩` of two patches (not normalized). -/
noncomputable def zeroPair (m : ℕ) : Early.Word m → ℂ :=
  tensorSum ((surfaceLogicalBlock m).ket 0) ((surfaceLogicalBlock m).ket 0)

/-- `|0̄ 0̄⟩` is a code state of the two patches. -/
theorem zeroPair_mem (m : ℕ) : zeroPair m ∈ (incoming m).codeSpace :=
  tensorSum_mem_codeSpace_sumBlock ((surfaceLogicalBlock m).ket_mem_codeSpace 0)
    ((surfaceLogicalBlock m).ket_mem_codeSpace 0)

open Classical in
/-- The amplitudes of `|0̄ 0̄⟩`: `1 / nX²` on the words whose halves are `X`-stabilizer words,
`0` elsewhere. -/
theorem zeroPair_apply (y : Early.Word m) :
    zeroPair m y = if y ∘ Sum.inl ∈ (surfaceCode m).C_X ∧ y ∘ Sum.inr ∈ (surfaceCode m).C_X
      then (nX m)⁻¹ * (nX m)⁻¹ else 0 := by
  rw [zeroPair, tensorSum, ket_zero_apply, ket_zero_apply]
  split_ifs <;> simp_all

/-- The products of the `X` checks of the two patches are the words whose halves are
`X`-stabilizer words. -/
theorem exists_mergePatchHX_iff (y : Early.Word m) :
    (∃ g, (mergePatchHX m)ᵀ *ᵥ g = y) ↔
      y ∘ Sum.inl ∈ (surfaceCode m).C_X ∧ y ∘ Sum.inr ∈ (surfaceCode m).C_X := by
  simp only [mem_C_X_iff]
  constructor
  · rintro ⟨g, rfl⟩
    rw [mergePatchHX_transpose_mulVec]
    exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
  · rintro ⟨⟨c₁, h₁⟩, ⟨c₂, h₂⟩⟩
    refine ⟨Sum.elim c₁ c₂, ?_⟩
    rw [mergePatchHX_transpose_mulVec]
    funext q
    rcases q with q | q
    · exact congrFun h₁ q
    · exact congrFun h₂ q

/-- **The physical zero word in the `X`-syndrome basis.** The component of `|0…0⟩` with
`X` syndrome `w` is a multiple of `|0̄ 0̄⟩` with a `Z` frame (the multiple is `0` when `w` is not
a syndrome). -/
theorem xSynProj_single_zero (w : SurfaceMergeXCheck m → F2) :
    ∃ (κ : ℂ) (a : Early.Word m),
      xSynProj w *ᵥ (Pi.single 0 1 : Early.Word m → ℂ) = κ • (zph a *ᵥ zeroPair m) := by
  by_cases hw : ∃ a, w = mergePatchHX m *ᵥ a
  · obtain ⟨a, rfl⟩ := hw
    set v := xMeas (mergePatchHX m) 0 *ᵥ (Pi.single 0 1 : Early.Word m → ℂ)
    refine ⟨v 0 * nX m * nX m, a, ?_⟩
    rw [xSynProj, xMeas_syndrome_single_zero, ← Matrix.mulVec_smul]
    congr 1
    funext y
    have hn := nX_ne_zero m
    rw [xMeas_zero_single_zero_apply, Pi.smul_apply, zeroPair_apply]
    split_ifs with h₁ h₂ h₂
    · rw [smul_eq_mul]
      field_simp
      rfl
    · exact absurd ((exists_mergePatchHX_iff y).mp h₁) h₂
    · exact absurd ((exists_mergePatchHX_iff y).mpr h₂) h₁
    · simp
  · obtain ⟨g₀, h0, h1⟩ := exists_of_not_syndrome _ hw
    exact ⟨0, 0, by rw [xSynProj, xMeas_single_zero_eq_zero _ h0 h1, zero_smul]⟩

/-- A `Z` operator with trivial `X` syndrome fixes `|0̄ 0̄⟩`. -/
theorem zph_zeroPair {c : Early.Word m} (hc : mergePatchHX m *ᵥ c = 0) :
    zph c *ᵥ zeroPair m = zeroPair m := by
  funext y
  rw [zph_eq, Matrix.mulVec_diagonal]
  by_cases hy : y ∘ Sum.inl ∈ (surfaceCode m).C_X ∧ y ∘ Sum.inr ∈ (surfaceCode m).C_X
  · obtain ⟨hL, hR⟩ := halves_mem_dual hc
    have h0 : c ⬝ᵥ y = 0 := by
      have e : c ⬝ᵥ y = (y ∘ Sum.inl) ⬝ᵥ (c ∘ Sum.inl) + (y ∘ Sum.inr) ⬝ᵥ (c ∘ Sum.inr) := by
        simp [dotProduct, Fintype.sum_sum_type, mul_comm]
      rw [e, LinearCode.mem_dual.mp hL _ hy.1, LinearCode.mem_dual.mp hR _ hy.2, add_zero]
    rw [h0]
    simp [bitSign]
  · rw [zeroPair_apply, ite_eq_right hy, mul_zero]

/-- The `Z` fault history consisting of the data error `a` before the first round. -/
def zFirst (a : Early.Word m) : MemZSlot m T → F2
  | .inl (j, q) => if j = 0 then a q else 0
  | .inr _ => 0

/-- The first data error of `z + zFirst a` is that of `z` plus `a`. -/
theorem data_add_zFirst_zero (z : MemZSlot m T → F2) (a : Early.Word m) :
    FrameDem.data (z + zFirst a) 0 = FrameDem.data z 0 + a := by
  funext q
  simp [FrameDem.data, zFirst]

/-- The later data errors of `z + zFirst a` are those of `z`. -/
theorem data_add_zFirst_of_ne (z : MemZSlot m T → F2) (a : Early.Word m) {j : Fin (T + 2)}
    (hj : j ≠ 0) : FrameDem.data (z + zFirst a) j = FrameDem.data z j := by
  funext q
  simp [FrameDem.data, zFirst, hj]

/-- The report flips of `z + zFirst a` are those of `z`. -/
theorem flip_add_zFirst (z : MemZSlot m T → F2) (a : Early.Word m) :
    FrameDem.flip (z + zFirst a) = FrameDem.flip z := by
  funext j c
  simp [FrameDem.flip, zFirst]

/-- **A `Z` error before the noisy rounds is a fault of the first round.** -/
theorem memRoundsXZ_mul_zph (f : MemSlot m T → F2) (z : MemZSlot m T → F2)
    (o : Fin (T + 1) → Early.OldWord m) (xo : Fin (T + 1) → SurfaceMergeXCheck m → F2)
    (a : Early.Word m) (i : Fin (T + 1)) :
    memRoundsXZ f z o xo i * zph a =
      bitSign (a ⬝ᵥ FrameDem.data f 0) • memRoundsXZ f (z + zFirst a) o xo i := by
  induction i using Fin.induction with
  | zero =>
    simp only [memRoundsXZ, Fin.induction_zero, Matrix.mul_assoc, shift_mul_zph,
      Matrix.mul_smul, flip_add_zFirst, data_add_zFirst_zero]
    rw [← Matrix.mul_assoc (zph _) (zph a), ← zph_add]
  | succ j ih =>
    have hj : (j.succ.castSucc : Fin (T + 2)) ≠ 0 := by simp [Fin.ext_iff]
    have e (z' : MemZSlot m T → F2) : memRoundsXZ f z' o xo j.succ =
        xSynProj (xo j.succ + FrameDem.flip z' j.succ) *
          (synProj (o j.succ + FrameDem.flip f j.succ) * (zph (FrameDem.data z' j.succ.castSucc) *
            (shift (FrameDem.data f j.succ.castSucc) * memRoundsXZ f z' o xo j.castSucc))) := by
      simp only [memRoundsXZ, Fin.induction_succ]
    rw [e, e, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, ih,
      flip_add_zFirst, data_add_zFirst_of_ne z a hj]
    simp only [Matrix.mul_smul]

/-- **Noisy memory with a consistent `Z` decoder on a code state.** If the `X` decoder does not
fail on `f`, then for any `Z` fault history `z` the step maps a code state `ψ` to a multiple of
`Z^c ψ` with `c` without patch `X` syndrome. -/
theorem memoryXZ_apply (dec : Decoder (memProblem m T)) {decZ : Decoder (memZProblem m T)}
    (hdecZ : decZ.IsConsistent) (loc : Ω → Finset (MemSlot m T)) (z : MemZSlot m T → F2)
    (o : Ω → Fin (T + 1) → Early.OldWord m) (xo : Fin (T + 1) → SurfaceMergeXCheck m → F2)
    (w : Ω → Early.OldWord m) (wx : SurfaceMergeXCheck m → F2) (ω : Ω)
    (hf : ¬ MemFails dec (F2.indicator (loc ω)))
    {ψ : Early.Word m → ℂ} (hψ : ψ ∈ (incoming m).codeSpace) :
    ∃ (κ : ℂ) (c : Early.Word m), mergePatchHX m *ᵥ c = 0 ∧
      (zMemKraus decZ xo wx * (memKraus dec (o ω) (w ω) *
        (shift (FrameDem.data (F2.indicator (loc ω)) (Fin.last (T + 1))) *
          (zph (FrameDem.data z (Fin.last (T + 1))) *
            memRoundsXZ (F2.indicator (loc ω)) z (o ω) xo (Fin.last T))))) *ᵥ ψ =
        κ • (zph c *ᵥ ψ) := by
  set f := F2.indicator (loc ω)
  obtain ⟨κX, hκX⟩ := (memoryStepFT dec loc o w).law ω hf trivial
  obtain ⟨c, hc, hψc⟩ := memRoundsXZ_apply f z (o ω) xo (Fin.last T)
  by_cases hc0 : c = 0
  · refine ⟨0, 0, Matrix.mulVec_zero _, ?_⟩
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, hψc ψ hψ, hc0]
    simp
  have hx := hc hc0
  have hlast : FrameDem.data z (Fin.last (T + 1)) + FrameDem.acc z (Fin.last T).castSucc =
      FrameDem.final z := by
    rw [← FrameDem.acc_last, FrameDem.acc_pred z (Fin.last (T + 1)) (by simp)]
    congr 2
  set e := decZ.decode ((memZProblem m T).H *ᵥ z)
  refine ⟨c * bitSign (FrameDem.final z ⬝ᵥ FrameDem.data f (Fin.last (T + 1))) *
    bitSign (FrameDem.final z ⬝ᵥ
      FrameDem.final (dec.decode (FrameDem.detect T (memRecord (o ω) (w ω))))) * κX *
    (if wx = mergePatchHX m *ᵥ FrameDem.final z then (1 : ℂ) else 0),
    FrameDem.final (z + e), FrameDem.syndrome_residual hdecZ z, ?_⟩
  have hX := hκX ψ hψ
  change (memKraus dec (o ω) (w ω) * (shift (FrameDem.data f (Fin.last (T + 1))) *
    memRounds f (o ω) (Fin.last T))) *ᵥ ψ = κX • ((1 : Matrix _ _ ℂ) *ᵥ ψ) at hX
  rw [Matrix.one_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at hX
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, hψc ψ hψ]
  simp only [Matrix.mulVec_smul]
  rw [Matrix.mulVec_mulVec (M := zph _) (N := zph _), ← zph_add, hlast, shift_zph_mulVec]
  simp only [Matrix.mulVec_smul]
  rw [memKraus_zph, hX]
  simp only [Matrix.mulVec_smul]
  rw [zMemKraus, ← Matrix.mulVec_mulVec, xSynProj, xMeas_zph _ _ _ fun g => patch_stab hψ g]
  split_ifs with hw
  · rw [Matrix.mulVec_mulVec, ← zph_add, hw, zMemDetect_eq hx, FrameDem.final_add,
      add_comm (FrameDem.final e)]
    simp only [smul_smul, mul_one, mul_assoc]
  · simp

/-- **Noisy memory on a code state with a `Z` frame.** If the `Z` decoder is consistent and the
`X` decoder does not fail, a memory step maps `Z^a ψ`, for a code state `ψ` of the two patches
and any `a`, to a multiple of `Z^c ψ` for some `c` with trivial `X` syndrome. -/
theorem memoryStepXZ_op_zph (dec : Decoder (memProblem m T)) {decZ : Decoder (memZProblem m T)}
    (hdecZ : decZ.IsConsistent)
    (loc : Ω → Finset (MemSlot m T)) (zloc : Ω → Finset (MemZSlot m T))
    (o : Ω → Fin (T + 1) → Early.OldWord m) (xo : Ω → Fin (T + 1) → SurfaceMergeXCheck m → F2)
    (w : Ω → Early.OldWord m) (wx : Ω → SurfaceMergeXCheck m → F2) (ω : Ω)
    (hf : ¬ MemFails dec (F2.indicator (loc ω))) (a : Early.Word m)
    {ψ : Early.Word m → ℂ} (hψ : ψ ∈ (incoming m).codeSpace) :
    ∃ (κ : ℂ) (c : Early.Word m), mergePatchHX m *ᵥ c = 0 ∧
      (memoryStepXZ dec decZ loc zloc o xo w wx).op ω *ᵥ (zph a *ᵥ ψ) = κ • (zph c *ᵥ ψ) := by
  obtain ⟨κ, c, hc, h⟩ := memoryXZ_apply dec hdecZ loc (F2.indicator (zloc ω) + zFirst a) o
    (xo ω) w (wx ω) ω hf hψ
  refine ⟨bitSign (a ⬝ᵥ FrameDem.data (F2.indicator (loc ω)) 0) * κ, c, hc, ?_⟩
  have hl : (Fin.last (T + 1)) ≠ 0 := by simp [Fin.ext_iff]
  rw [Matrix.mulVec_mulVec, ← smul_smul, ← h]
  simp only [memoryStepXZ, Matrix.mul_assoc, memRoundsXZ_mul_zph, Matrix.mul_smul,
    data_add_zFirst_of_ne _ a hl, Matrix.smul_mulVec]

/-- **The noisy preparation of a pair of patches in `|0̄ 0̄⟩`**: one noisy memory step applied to
the physical state `|0…0⟩`. -/
noncomputable def prepZeroPair (dec : Decoder (memProblem m T)) (decZ : Decoder (memZProblem m T))
    (loc : Ω → Finset (MemSlot m T)) (zloc : Ω → Finset (MemZSlot m T))
    (o : Ω → Fin (T + 1) → Early.OldWord m) (xo : Ω → Fin (T + 1) → SurfaceMergeXCheck m → F2)
    (w : Ω → Early.OldWord m) (wx : Ω → SurfaceMergeXCheck m → F2) (ω : Ω) :
    Early.Word m → ℂ :=
  (memoryStepXZ dec decZ loc zloc o xo w wx).op ω *ᵥ Pi.single 0 1

/-- **Soundness of the preparation.** With a consistent `Z` decoder, the prepared pair is a
multiple of `|0̄ 0̄⟩` on every run on which the `X` decoder does not fail. -/
theorem prepZeroPair_law (dec : Decoder (memProblem m T)) {decZ : Decoder (memZProblem m T)}
    (hdecZ : decZ.IsConsistent)
    (loc : Ω → Finset (MemSlot m T)) (zloc : Ω → Finset (MemZSlot m T))
    (o : Ω → Fin (T + 1) → Early.OldWord m) (xo : Ω → Fin (T + 1) → SurfaceMergeXCheck m → F2)
    (w : Ω → Early.OldWord m) (wx : Ω → SurfaceMergeXCheck m → F2) (ω : Ω)
    (hf : ¬ MemFails dec (F2.indicator (loc ω))) :
    ∃ κ : ℂ, prepZeroPair dec decZ loc zloc o xo w wx ω = κ • zeroPair m := by
  have h1 (r : SurfaceMergeXCheck m → F2) : ∃ κ : ℂ, (memoryStepXZ dec decZ loc zloc o xo w wx).op ω
      *ᵥ (xSynProj r *ᵥ Pi.single 0 1) = κ • zeroPair m := by
    obtain ⟨κ, a, ha⟩ := xSynProj_single_zero r
    obtain ⟨κ', c, hc, h⟩ :=
      memoryStepXZ_op_zph dec hdecZ loc zloc o xo w wx ω hf a (zeroPair_mem m)
    exact ⟨κ * κ', by rw [ha, Matrix.mulVec_smul, h, zph_zeroPair hc, smul_smul]⟩
  choose κ hκ using h1
  refine ⟨∑ r, κ r, ?_⟩
  have e : (Pi.single 0 1 : Early.Word m → ℂ) = ∑ r, xSynProj r *ᵥ Pi.single 0 1 := by
    rw [← Matrix.sum_mulVec]
    simp only [xSynProj]
    rw [sum_xMeas, Matrix.one_mulVec]
  rw [prepZeroPair, e, Matrix.mulVec_sum, Finset.sum_smul]
  exact sum_congr rfl fun r _ => hκ r

/-- **The prepared patch**: the left patch of the prepared pair after a destructive `Z` readout
of the right one with outcome `r ω`. -/
noncomputable def prepZero (dec : Decoder (memProblem m T)) (decZ : Decoder (memZProblem m T))
    (loc : Ω → Finset (MemSlot m T)) (zloc : Ω → Finset (MemZSlot m T))
    (o : Ω → Fin (T + 1) → Early.OldWord m) (xo : Ω → Fin (T + 1) → SurfaceMergeXCheck m → F2)
    (w : Ω → Early.OldWord m) (wx : Ω → SurfaceMergeXCheck m → F2)
    (r : Ω → SurfaceQubit m → F2) (ω : Ω) : (SurfaceQubit m → F2) → ℂ :=
  lslice (prepZeroPair dec decZ loc zloc o xo w wx ω) (r ω)

/-- The prepared patch is a multiple of `|0̄⟩` unless the `X` decoder fails. -/
theorem prepZero_law (dec : Decoder (memProblem m T)) {decZ : Decoder (memZProblem m T)}
    (hdecZ : decZ.IsConsistent)
    (loc : Ω → Finset (MemSlot m T)) (zloc : Ω → Finset (MemZSlot m T))
    (o : Ω → Fin (T + 1) → Early.OldWord m) (xo : Ω → Fin (T + 1) → SurfaceMergeXCheck m → F2)
    (w : Ω → Early.OldWord m) (wx : Ω → SurfaceMergeXCheck m → F2)
    (r : Ω → SurfaceQubit m → F2) (ω : Ω) (hf : ¬ MemFails dec (F2.indicator (loc ω))) :
    ∃ κ : ℂ, prepZero dec decZ loc zloc o xo w wx r ω = κ • (surfaceLogicalBlock m).ket 0 := by
  obtain ⟨κ, h⟩ := prepZeroPair_law dec hdecZ loc zloc o xo w wx ω hf
  refine ⟨κ * (surfaceLogicalBlock m).ket 0 (r ω), ?_⟩
  funext v
  simp only [prepZero, lslice, h, zeroPair, tensorSum, Pi.smul_apply, smul_eq_mul]
  have e1 : (Sum.elim v (r ω) : SurfaceQubit m ⊕ SurfaceQubit m → F2) ∘ Sum.inl = v := rfl
  have e2 : (Sum.elim v (r ω) : SurfaceQubit m ⊕ SurfaceQubit m → F2) ∘ Sum.inr = r ω := rfl
  rw [e1, e2]
  ring

/-- **The prepared `|+̄⟩` patch**: the prepared `|0̄⟩` patch followed by the transversal Hadamard
with transposition, i.e. the same preparation with the roles of `X` and `Z` exchanged on the
transposed patch. -/
noncomputable def prepPlus (dec : Decoder (memProblem m T)) (decZ : Decoder (memZProblem m T))
    (loc : Ω → Finset (MemSlot m T)) (zloc : Ω → Finset (MemZSlot m T))
    (o : Ω → Fin (T + 1) → Early.OldWord m) (xo : Ω → Fin (T + 1) → SurfaceMergeXCheck m → F2)
    (w : Ω → Early.OldWord m) (wx : Ω → SurfaceMergeXCheck m → F2)
    (r : Ω → SurfaceQubit m → F2) (ω : Ω) : (SurfaceQubit m → F2) → ℂ :=
  hadT m *ᵥ prepZero dec decZ loc zloc o xo w wx r ω

/-- The prepared `|+̄⟩` patch is a multiple of `|+̄⟩` unless the decoder fails. -/
theorem prepPlus_law (dec : Decoder (memProblem m T)) {decZ : Decoder (memZProblem m T)}
    (hdecZ : decZ.IsConsistent)
    (loc : Ω → Finset (MemSlot m T)) (zloc : Ω → Finset (MemZSlot m T))
    (o : Ω → Fin (T + 1) → Early.OldWord m) (xo : Ω → Fin (T + 1) → SurfaceMergeXCheck m → F2)
    (w : Ω → Early.OldWord m) (wx : Ω → SurfaceMergeXCheck m → F2)
    (r : Ω → SurfaceQubit m → F2) (ω : Ω) (hf : ¬ MemFails dec (F2.indicator (loc ω))) :
    ∃ κ : ℂ, prepPlus dec decZ loc zloc o xo w wx r ω = κ • (surfaceLogicalBlock m).ketPlus := by
  obtain ⟨κ, h⟩ := prepZero_law dec hdecZ loc zloc o xo w wx r ω hf
  exact ⟨κ, by rw [prepPlus, h, Matrix.mulVec_smul, hadT_ket_zero]⟩

/-- `|+̄⟩` is a code state. -/
theorem ketPlus_mem (m : ℕ) :
    (surfaceLogicalBlock m).ketPlus ∈ (surfaceCode m).toStabCode.codeSpace := by
  rw [← hadT_ket_zero]
  exact hadT_mem ((surfaceLogicalBlock m).ket_mem_codeSpace 0)

/-- **Reset of a patch to `|0̄⟩`**, as a two-patch step with no requirement: a destructive `Z`
readout of the left patch (faulty qubits `rloc ω`, bits `y ω`) followed by the delivery of a
noisily prepared `|0̄⟩`. It fails if the readout decoder or the `X` decoder of the preparation
fails. -/
noncomputable def prepZeroStep (rdec : Decoder (readProblem m)) (hrdec : rdec.IsConsistent)
    (dec : Decoder (memProblem m T)) {decZ : Decoder (memZProblem m T)}
    (hdecZ : decZ.IsConsistent) (rloc : Ω → Finset (SurfaceQubit m))
    (y : Ω → SurfaceQubit m → F2)
    (loc : Ω → Finset (MemSlot m T)) (zloc : Ω → Finset (MemZSlot m T))
    (o : Ω → Fin (T + 1) → Early.OldWord m) (xo : Ω → Fin (T + 1) → SurfaceMergeXCheck m → F2)
    (w : Ω → Early.OldWord m) (wx : Ω → SurfaceMergeXCheck m → F2)
    (r : Ω → SurfaceQubit m → F2) : Step Ω (Early.Word m) (incoming m).codeSpace :=
  (readStep rdec hrdec ((surfaceLogicalBlock m).ket 0)
    ((surfaceLogicalBlock m).ket_mem_codeSpace 0) rloc y
    (prepZero dec decZ loc zloc o xo w wx r)).discharge
    (fun ω => MemFails dec (F2.indicator (loc ω)))
    (fun ω hf => prepZero_law dec hdecZ loc zloc o xo w wx r ω hf)

/-- **Reset of a patch to `|+̄⟩`**, as a two-patch step with no requirement. -/
noncomputable def prepPlusStep (rdec : Decoder (readProblem m)) (hrdec : rdec.IsConsistent)
    (dec : Decoder (memProblem m T)) {decZ : Decoder (memZProblem m T)}
    (hdecZ : decZ.IsConsistent) (rloc : Ω → Finset (SurfaceQubit m))
    (y : Ω → SurfaceQubit m → F2)
    (loc : Ω → Finset (MemSlot m T)) (zloc : Ω → Finset (MemZSlot m T))
    (o : Ω → Fin (T + 1) → Early.OldWord m) (xo : Ω → Fin (T + 1) → SurfaceMergeXCheck m → F2)
    (w : Ω → Early.OldWord m) (wx : Ω → SurfaceMergeXCheck m → F2)
    (r : Ω → SurfaceQubit m → F2) : Step Ω (Early.Word m) (incoming m).codeSpace :=
  (readStep rdec hrdec (surfaceLogicalBlock m).ketPlus (ketPlus_mem m) rloc y
    (prepPlus dec decZ loc zloc o xo w wx r)).discharge
    (fun ω => MemFails dec (F2.indicator (loc ω)))
    (fun ω hf => prepPlus_law dec hdecZ loc zloc o xo w wx r ω hf)

variable {Loc : Type*} {path : Ω → Finset Loc}

/-- **A reset to `|0̄⟩` has a cluster witness**: with cluster-halving readout and `X` decoders
it fails with weight `clusterBound |patch| 6 (m + 1) p + clusterBound |MemSlot m T| 10 (m + 1) p`
on the locations of the readout and of the `X` history of the preparation. -/
theorem witnessed_prepZeroStep [DecidableEq Loc] (rdec : Decoder (readProblem m))
    (hrdec : rdec.IsClusterHalving) (dec : Decoder (memProblem m T))
    (hdec : dec.IsClusterHalving) {decZ : Decoder (memZProblem m T)} (hdecZ : decZ.IsConsistent)
    (remb : SurfaceQubit m ↪ Loc) (emb : MemSlot m T ↪ Loc) {p : ℝ} (hp : 0 ≤ p)
    (hr : 2 * Real.exp 1 * 10 * Real.sqrt p < 1)
    (rloc : Ω → Finset (SurfaceQubit m)) (hrloc : ∀ ω, (rloc ω).map remb ⊆ path ω)
    (y : Ω → SurfaceQubit m → F2)
    (loc : Ω → Finset (MemSlot m T)) (hloc : ∀ ω, (loc ω).map emb ⊆ path ω)
    (zloc : Ω → Finset (MemZSlot m T))
    (o : Ω → Fin (T + 1) → Early.OldWord m) (xo : Ω → Fin (T + 1) → SurfaceMergeXCheck m → F2)
    (w : Ω → Early.OldWord m) (wx : Ω → SurfaceMergeXCheck m → F2)
    (r : Ω → SurfaceQubit m → F2) :
    Witnessed path (fun _ => p) (univ.map remb ∪ univ.map emb)
      (prepZeroStep rdec hrdec.1 dec hdecZ rloc y loc zloc o xo w wx r).fails
      (clusterBound (Fintype.card (SurfaceQubit m)) 6 (m + 1) p +
        clusterBound (Fintype.card (MemSlot m T)) 10 (m + 1) p) :=
  Witnessed.or (fun _ => hp)
    (witnessed_readStep rdec hrdec _ _ remb hp (rate_le_of_le (by norm_num) hr) rloc hrloc y _)
    (witnessed_memoryStepFT dec hdec emb hp hr loc hloc o w)

/-- **A reset to `|+̄⟩` has a cluster witness**, with the bound of `witnessed_prepZeroStep`. -/
theorem witnessed_prepPlusStep [DecidableEq Loc] (rdec : Decoder (readProblem m))
    (hrdec : rdec.IsClusterHalving) (dec : Decoder (memProblem m T))
    (hdec : dec.IsClusterHalving) {decZ : Decoder (memZProblem m T)} (hdecZ : decZ.IsConsistent)
    (remb : SurfaceQubit m ↪ Loc) (emb : MemSlot m T ↪ Loc) {p : ℝ} (hp : 0 ≤ p)
    (hr : 2 * Real.exp 1 * 10 * Real.sqrt p < 1)
    (rloc : Ω → Finset (SurfaceQubit m)) (hrloc : ∀ ω, (rloc ω).map remb ⊆ path ω)
    (y : Ω → SurfaceQubit m → F2)
    (loc : Ω → Finset (MemSlot m T)) (hloc : ∀ ω, (loc ω).map emb ⊆ path ω)
    (zloc : Ω → Finset (MemZSlot m T))
    (o : Ω → Fin (T + 1) → Early.OldWord m) (xo : Ω → Fin (T + 1) → SurfaceMergeXCheck m → F2)
    (w : Ω → Early.OldWord m) (wx : Ω → SurfaceMergeXCheck m → F2)
    (r : Ω → SurfaceQubit m → F2) :
    Witnessed path (fun _ => p) (univ.map remb ∪ univ.map emb)
      (prepPlusStep rdec hrdec.1 dec hdecZ rloc y loc zloc o xo w wx r).fails
      (clusterBound (Fintype.card (SurfaceQubit m)) 6 (m + 1) p +
        clusterBound (Fintype.card (MemSlot m T)) 10 (m + 1) p) :=
  Witnessed.or (fun _ => hp)
    (witnessed_readStep rdec hrdec _ _ remb hp (rate_le_of_le (by norm_num) hr) rloc hrloc y _)
    (witnessed_memoryStepFT dec hdec emb hp hr loc hloc o w)

end SurfaceComputation
