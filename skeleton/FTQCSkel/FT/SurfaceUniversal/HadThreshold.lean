/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SurfaceUniversal.SrcThreshold
import FTQCSkel.FT.SurfaceUniversal.HadAncillaGadgets
import FTQCSkel.FT.SurfaceUniversal.HadGadget

/-!
# The threshold for words with every gadget constructed

`Src.surface_threshold_words_had` is `Src.surface_threshold_words_realized` without its
hypothesis on the logical Hadamard: the library `srcLibraryH` takes the Hadamard gadget of
`hadGadget`, the program `hadProg x` (`√X`, `S`, `√X`, each teleported through a `|Y⟩` from the
factory of the library onto the spare `|0̄⟩` patch) run by the gadgets of the library. Its
weight is `8 (U + F r)`: eight steps, each at most a merge (`U`) or a reset from the factory of
`|Y⟩` (readout at most `U`, factory `F r`). The arithmetic is that of
`surface_threshold_numbers30` at `8 N` locations (`surface_threshold_numbers30_mul`).

**Construction differing from the book:** Section 17.3.4 (Figure 17.24) implements the logical
Hadamard as the transversal Hadamard followed by the rotation of the patch. Here it is three
teleported gates with `|Y⟩` states, which the same section uses for the phase gate; the rotation
decoder (`RotationDecoder`) is not needed.

**Restrictions:** those of `SrcThreshold`: phenomenological noise (noiseless Pauli corrections
and Pauli frames, the frame of the Hadamard included), a perfect last round in every merge,
reset, growth stage and readout, independent `X` and `Z` minimum weight decoding, operations
one at a time with idle patches noiseless, fresh patches in code states, `T = m = d - 1`, the
raw states of the factories prepared exactly on the distance-`2` patch, the grown state
normalized for each fault set.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World*, 2026 draft,
Section 17.3.4 (Figure 17.24), Section 17.3.5 (eq. (17.13), Protocol 17.7) and Theorem 10.4.
-/

open Finset Matrix

namespace SurfaceComputation

open LatticeSurgery LatticeSurgery.Seam LatticeSurgery.Seam.Time
  LatticeSurgery.Seam.Time.Detector

namespace SrcFactory

variable (R15 : LogicalRound In15 vin15 PrepState.magicT.vec)
  (R7 : LogicalRound (Fin 7) (fun _ => PrepState.stateY.vec) PrepState.stateY.vec)

/-- The failure weight of the library with the constructed Hadamard: `8 (U + F r)`. -/
noncomputable def weightH (ε₀ U : ℝ) (r : ℕ) : ℝ := 8 * (U + F R15 R7 ε₀ U r)

variable {K : ℕ} {c : ℝ} {Δ : ℕ} {p : ℝ} (C : CliffLib (K + 2) c Δ p)
  (hr20 : 2 * Real.exp 1 * 20 * Real.sqrt p ≤ 1 / 4)

include C in
/-- The weights of the resets from the factories and of the merges are at most the weight of the
library. -/
theorem weightH_ge (r : ℕ) :
    clusterBound (Fintype.card (SurfaceQubit (K + 1))) 6 (K + 1 + 1) p +
          F R15 R7 (SurfaceDelivery.injWeight 0 p) (uniformBound c Δ p (K + 2)) r ≤
        weightH R15 R7 (SurfaceDelivery.injWeight 0 p) (uniformBound c Δ p (K + 2)) r ∧
      uniformBound c Δ p (K + 2) ≤
        weightH R15 R7 (SurfaceDelivery.injWeight 0 p) (uniformBound c Δ p (K + 2)) r := by
  have hU := C.uniformBound_nonneg
  have hF := F_nonneg R15 R7 C r
  have hR : clusterBound (Fintype.card (SurfaceQubit (K + 1))) 6 (K + 1 + 1) p ≤
      uniformBound c Δ p (K + 2) := C.readout_le
  unfold weightH
  exact ⟨by nlinarith, by nlinarith⟩

/-- **The sources with the constructed Hadamard**: the Hadamard from `hadGadget` with the
factory of `|Y⟩` of level `r`, the resets to `|T⟩` and `|Y⟩` from the factories of level `r`. -/
noncomputable def sourcesH (r : ℕ) {κ : Type} [Fintype κ] [DecidableEq κ] :
    Sources κ (K + 2) p
      (weightH R15 R7 (SurfaceDelivery.injWeight 0 p) (uniformBound c Δ p (K + 2)) r) where
  had x := (hadGadget x (C.hadSteps (yFactory R15 R7 C hr20 r) (F_nonneg R15 R7 C r) x)).weaken
    (by simp [weightH])
  magicT x := ((tFactory R15 R7 C hr20 r).toGadget .magicT x C.hp C.hr6).weaken
    (weightH_ge R15 R7 C r).1
  stateY x := ((yFactory R15 R7 C hr20 r).toGadget .stateY x C.hp C.hr6).weaken
    (weightH_ge R15 R7 C r).1

/-- **The library with all its sources constructed.** -/
noncomputable def libraryH (r : ℕ) {κ : Type} [Fintype κ] [DecidableEq κ] :
    Library κ (K + 2) c Δ p
      (weightH R15 R7 (SurfaceDelivery.injWeight 0 p) (uniformBound c Δ p (K + 2)) r) where
  alg := C.alg
  merge := C.merge
  mergeMass := C.mergeMass
  mergeMass_pos := C.mergeMass_pos
  merge_complete := C.merge_complete
  prep := C.prep
  prepMass := C.prepMass
  prepMass_pos := C.prepMass_pos
  prep_complete := C.prep_complete
  sources := sourcesH R15 R7 C hr20 r
  hd := C.hd
  hΔ := C.hΔ
  hc := C.hc
  hp := C.hp
  hr := C.hr
  hβ := (weightH_ge R15 R7 C r).2

end SrcFactory

/-- **The library with every gadget constructed** at distance `K + 2` and factory level `r`, for
the selection rule `alg`, at the constants `c = 36`, `Δ = 40`. -/
noncomputable def srcLibraryH (alg : Selection) {p : ℝ} (hp : 0 < p) (hpth : p < pthSrc)
    (K r : ℕ) {κ : Type} [Fintype κ] [DecidableEq κ] :
    Library κ (K + 2) 36 40 p (SrcFactory.weightH round15 round7
      (SurfaceDelivery.injWeight 0 p) (uniformBound 36 40 p (K + 2)) r) :=
  SrcFactory.libraryH round15 round7
    (Classical.choice (nonempty_cliffLib alg (by omega) (by norm_num) le_rfl hp.le
      (lt_pthSrc hp.le hpth).1))
    (lt_pthSrc hp.le hpth).2.1 r

/-- **The arithmetic of the threshold at `k N` locations**: as `surface_threshold_numbers30`, with
the failure bound multiplied by a fixed `k ≥ 1` and the same logarithmic growth in `N / ε`. -/
theorem surface_threshold_numbers30_mul {Δ : ℕ} (hΔ : 1 ≤ Δ) {c cG cR ε₀ p : ℝ} (hc : 0 ≤ c)
    (hcG : 0 ≤ cG) (hcR : 0 ≤ cR) (hp : 0 < p) (hr : 2 * Real.exp 1 * Δ * Real.sqrt p < 1)
    (hε₀ : 0 < ε₀) (hq : 4 * 120180 * ε₀ ^ 2 < 1) {k : ℕ} (hk : 1 ≤ k) :
    ∃ a b : ℝ, ∀ (N : ℕ) (ε : ℝ), 1 ≤ N → 0 < ε → ε ≤ 1 →
      ∃ K r : ℕ, ((K + 2 : ℕ) : ℝ) ≤ a * Real.log (N / ε) + b ∧
        (3 : ℝ) ^ r ≤ a * Real.log (N / ε) + b ∧
        k * (cG * N * uniformBound c Δ p (K + 2) +
          N * factoryBound 30 3 3 ε₀ (cR * uniformBound c Δ p (K + 2)) r) ≤ ε := by
  obtain ⟨a, b, h⟩ := surface_threshold_numbers30 hΔ hc hcG hcR hp hr hε₀ hq
  refine ⟨max a 0, b + max a 0 * Real.log k, fun N ε hN hε hε1 => ?_⟩
  obtain ⟨K, r, hK, hr3, hb⟩ := h (k * N) ε (one_le_mul hk hN) hε hε1
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNε : 0 < (N : ℝ) / ε := by positivity
  have hlog : a * Real.log ((k * N : ℕ) / ε) + b ≤
      max a 0 * Real.log (N / ε) + (b + max a 0 * Real.log k) := by
    have hkN : Real.log ((k * N : ℕ) / ε) = Real.log k + Real.log (N / ε) := by
      rw [Nat.cast_mul, mul_div_assoc, Real.log_mul hk0.ne' hNε.ne']
    have hl1 : 0 ≤ Real.log k := Real.log_nonneg (by exact_mod_cast hk)
    have hl2 : 0 ≤ Real.log (N / ε) :=
      Real.log_nonneg ((one_le_div hε).mpr (hε1.trans hN1))
    rw [hkN]
    rcases le_or_gt 0 a with ha | ha
    · rw [max_eq_left ha]; linarith
    · rw [max_eq_right ha.le]; nlinarith
  refine ⟨K, r, hK.trans hlog, hr3.trans hlog, le_of_eq_of_le ?_ hb⟩
  push_cast
  ring

open Classical in
/-- **The threshold for surface-code computation, for words over `{H, T, T†, CNOT}`, with every
gadget constructed** (Section 17.3.5, in the form of Theorem 10.4). For every selection rule
`alg` and every `p` below the explicit threshold `pthSrc` there are `a`, `b` such that for every
number of locations `N ≥ 1` and every `ε ∈ (0, 1]` a distance `K + 2` and a factory level `r` with
`K + 2, 3 ^ r ≤ a log (N / ε) + b` suffice: for every word `gl` with `6 |gl| + 2 |ι| ≤ N`, under
every local stochastic noise of strength `p` on the fault slots of the run of its compiled program
by `srcLibraryH` (the slots of the factories and of the Hadamard programs included), the law of
the output is within `ε` in statistical distance of the Born distribution of `gl` applied to
`|0…0⟩`.

**Construction differing from the book:** the logical Hadamard is `√X S √X`, teleported through
`|Y⟩` states from the factory, instead of the transversal Hadamard and the rotation of the patch
(Figure 17.24); see the module docstring.
**Restrictions:** phenomenological noise, perfect last rounds, sequential operations with
noiseless idle patches, noiseless Pauli corrections and frames, fresh patches in code states, raw
states prepared exactly before their growth (see the module docstring). -/
theorem Src.surface_threshold_words_had (alg : Selection) {p : ℝ} (hp : 0 < p)
    (hpth : p < pthSrc) :
    ∃ a b : ℝ, ∀ (N : ℕ) (ε : ℝ), 1 ≤ N → 0 < ε → ε ≤ 1 →
      ∃ K r : ℕ, ((K + 2 : ℕ) : ℝ) ≤ a * Real.log (N / ε) + b ∧
        (3 : ℝ) ^ r ≤ a * Real.log (N / ε) + b ∧
        ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (gl : List (MagicRealize.RGate ι)),
          6 * gl.length + 2 * Fintype.card ι ≤ N →
          ∀ (ν : (Fin (LogicalCompile.prog gl).length →
              Finset (RunLoc fun t : Fin (LogicalCompile.prog gl).length =>
                (srcLibraryH alg hp hpth K r).gadgetOf
                  ((LogicalCompile.prog gl).get t).instr)) → ℝ)
            (φ : (Option ι → F2) → ℂ),
            (∀ f, 0 ≤ ν f) → ∑ f, ν f = 1 → vecNormSq φ = 1 →
            IsLocalStochastic
              (pathLaw ((srcLibraryH alg hp hpth K r).realization gl).path
                (((srcLibraryH alg hp hpth K r).realization gl).μ ν φ)) (fun _ => p) →
            statDist (((srcLibraryH alg hp hpth K r).realization gl).outputLaw ν
                (LogicalCompile.outFn gl) φ)
              (CompilingBudget.born (CompilingBudget.circuitOut
                (gl.reverse.map MagicRealize.RGate.mat).prod (EuclideanSpace.single 0 1))) ≤ ε := by
  have hε₀ : 0 < SurfaceDelivery.injWeight 0 p := by
    unfold SurfaceDelivery.injWeight
    positivity
  obtain ⟨h40, -, hq⟩ := lt_pthSrc hp.le hpth
  obtain ⟨a, b, h⟩ := surface_threshold_numbers30_mul (Δ := 40) (c := 36) (cG := 1)
    (cR := (round15.prog.length : ℝ) + round7.prog.length) (k := 8) (by norm_num) (by norm_num)
    zero_le_one (by positivity) hp h40 hε₀ hq (by norm_num)
  refine ⟨a, b, fun N ε hN hε hε1 => ?_⟩
  obtain ⟨K, r, hKa, hra, hbound⟩ := h N ε hN hε hε1
  refine ⟨K, r, hKa, hra, fun {ι} _ _ gl hgl ν φ hν hν1 hφ noise => ?_⟩
  have hborn : progLaw (LogicalCompile.prog gl) (LogicalCompile.outFn gl) φ =
      CompilingBudget.born (CompilingBudget.circuitOut
        (gl.reverse.map MagicRealize.RGate.mat).prod (EuclideanSpace.single 0 1)) :=
    funext fun x => by
      rw [LogicalCompile.progLaw_prog gl φ hφ x, LogicalCompile.wordMat, List.take_length]
      simp [CompilingBudget.born, CompilingBudget.circuitOut, Complex.normSq_eq_norm_sq]
  rw [← hborn]
  refine (Realization.statDist_le _ ν hν hν1 _ φ hφ).trans <| (Realization.prob_not_good_le _
    hp.le (fun t => univ.map ⟨Sigma.mk t, sigma_mk_injective⟩)
    (Run.witnessed_not_good fun t =>
      (srcLibraryH alg hp hpth K r).gadgetOf ((LogicalCompile.prog gl).get t).instr) _
    (fun ω => mul_nonneg (hν _) (sum_nonneg fun _ _ => Complex.normSq_nonneg _)) noise).trans ?_
  have hW : 0 ≤ SrcFactory.weightH round15 round7 (SurfaceDelivery.injWeight 0 p)
      (uniformBound 36 40 p (K + 2)) r :=
    (srcLibraryH alg hp hpth K r (κ := Option ι)).weight_nonneg
  have hPN : ((LogicalCompile.prog gl).length : ℝ) ≤ N := by
    rw [LogicalCompile.length_prog]
    exact_mod_cast (by omega : _ ≤ _).trans hgl
  calc ((LogicalCompile.prog gl).length : ℝ) * SrcFactory.weightH round15 round7
        (SurfaceDelivery.injWeight 0 p) (uniformBound 36 40 p (K + 2)) r
      ≤ N * SrcFactory.weightH round15 round7
        (SurfaceDelivery.injWeight 0 p) (uniformBound 36 40 p (K + 2)) r :=
        mul_le_mul_of_nonneg_right hPN hW
    _ ≤ ε := by
      refine le_of_eq_of_le ?_ hbound
      simp only [SrcFactory.weightH, SrcFactory.F, SrcFactory.δR]
      push_cast
      ring

end SurfaceComputation
