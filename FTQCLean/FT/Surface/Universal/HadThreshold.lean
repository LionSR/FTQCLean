/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Universal.Distillation.Threshold
import FTQCLean.FT.Surface.Universal.HadAncillaGadgets
import FTQCLean.FT.Surface.Universal.HadGadget

/-!
# The threshold for computation with surface codes

`Src.surface_threshold_words_had` is the threshold statement of Section 17.3.5, in the form of
Theorem 10.4: every word over `{H, T, T†, CNOT}` is run by lattice surgery on surface-code patches,
every operation given by a constructed gadget, and below the explicit threshold `pthSrc` the law of
the output is within `ε` of the Born distribution of the word at a distance and a factory level
that grow as `log (N / ε)`.

* `SrcFactory.instrGadget`: the gadget of every logical instruction. Measurements and resets to
  `|0⟩` and `|+⟩` are those of `CliffLib`; the resets to `|T⟩` and `|Y⟩` take the state from the
  factories `tFactory`, `yFactory`; the Hadamard is `hadGadget`, the program `hadProg x`
  (`√X`, `S`, `√X`, each teleported through a `|Y⟩` from the factory onto the spare `|0̄⟩` patch).
  All patches that a gadget does not touch wait, that is undergo noisy memory for the duration of
  the operation (for each of the eight steps of a Hadamard).
* The weight of an instruction is at most `16 ((1 + n) U + F r)` on `n` patches: eight steps,
  each for both values of its guard, with one merge or reset (at most `U + F r`) and `n` waiting
  patches (`U` each).

**Noise model** (Section 17.3.5): phenomenological. In every time step every data qubit has an
error and every reported check is flipped, by faults on the slots of the run; the locations of the
step are otherwise performed perfectly, which here includes the Pauli corrections, the
fresh patches in code states and the raw states before their growth. As for eq. (17.13), the last
round of checks of every operation is perfect. The noise is any local stochastic noise of strength
`p` on all these slots.

**Choices left open by the book:** `d - 1` rounds and minimum weight decoding, the `X` and `Z`
faults decoded separately; operations on one or two patches at a time. The logical Hadamard is
three teleported gates with `|Y⟩` states, which Section 17.3.4 uses for the phase gate, in place of
the transversal Hadamard followed by the rotation of the patch (Figure 17.24).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World*, 2026 draft,
Section 17.3.4, Section 17.3.5 (eq. (17.13), Protocol 17.7) and Theorem 10.4.
-/

open Finset Matrix

namespace SurfaceComputation

open LatticeSurgery LatticeSurgery.Seam LatticeSurgery.Seam.Time
  LatticeSurgery.Seam.Time.Detector

namespace SrcFactory

variable (R15 : LogicalRound In15 vin15 PrepState.magicT.vec)
  (R7 : LogicalRound (Fin 7) (fun _ => PrepState.stateY.vec) PrepState.stateY.vec)

/-- The failure weight of an instruction on `n` patches with factories of level `r`:
`16 ((1 + n) U + F r)`. -/
noncomputable def weight (ε₀ U : ℝ) (n r : ℕ) : ℝ := 16 * ((1 + n) * U + F R15 R7 ε₀ U r)

variable {K : ℕ} {c : ℝ} {Δ : ℕ} {p : ℝ} (C : CliffLib (K + 2) c Δ p)
  (hr20 : 2 * Real.exp 1 * 20 * Real.sqrt p ≤ 1 / 4)

include C in
/-- The weight of an instruction is at least that of one operation while the other patches wait,
also when it takes a state from a factory. -/
theorem le_weight (n r : ℕ) {β : ℝ} (hβ : β ≤ uniformBound c Δ p (K + 2) +
      F R15 R7 (SurfaceDelivery.injWeight 0 p) (uniformBound c Δ p (K + 2)) r) :
    β + n * uniformBound c Δ p (K + 2) ≤
      weight R15 R7 (SurfaceDelivery.injWeight 0 p) (uniformBound c Δ p (K + 2)) n r := by
  have hU := C.uniformBound_nonneg
  have hF := F_nonneg R15 R7 C r
  have hn := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hU
  unfold weight
  linarith

include C in
theorem weight_nonneg (n r : ℕ) : 0 ≤
    weight R15 R7 (SurfaceDelivery.injWeight 0 p) (uniformBound c Δ p (K + 2)) n r :=
  mul_nonneg (by norm_num) <|
    add_nonneg (mul_nonneg (by positivity) C.uniformBound_nonneg) (F_nonneg R15 R7 C r)

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- The gadget of a Clifford instruction with the weight `weight`. -/
noncomputable def cliffGadget (r : ℕ) (I : LInstr κ) (hI : I.IsCliff) :
    Gadget (regEnc (K + 1)) I.kraus p (weight R15 R7 (SurfaceDelivery.injWeight 0 p)
      (uniformBound c Δ p (K + 2)) (nPatch κ) r) :=
  (C.stepGadget I hI).weaken
    (le_weight R15 R7 C _ r (le_add_of_nonneg_right (F_nonneg R15 R7 C r)))

/-- The reset of the qubit `x` to a state delivered by a factory of level `r`, while the other
patches wait. -/
noncomputable def sourceGadget (r : ℕ) (s : PrepState)
    (S : PatchSource (K + 1) s.vec p
      (F R15 R7 (SurfaceDelivery.injWeight 0 p) (uniformBound c Δ p (K + 2)) r)) (x : κ) :
    Gadget (regEnc (K + 1)) (LInstr.prep x s).kraus p (weight R15 R7 (SurfaceDelivery.injWeight 0 p)
      (uniformBound c Δ p (K + 2)) (nPatch κ) r) :=
  (C.idle (regEnc_mem _) (S.toGadget s x C.hp C.hr6) {dataPatch x}ᶜ).weaken
    (le_weight R15 R7 C _ r (add_le_add C.readout_le le_rfl))

/-- **The gadget of a logical instruction** on the register of patches, with factories of level
`r`. -/
noncomputable def instrGadget (r : ℕ) : ∀ I : LInstr κ,
    Gadget (regEnc (K + 1)) I.kraus p (weight R15 R7 (SurfaceDelivery.injWeight 0 p)
      (uniformBound c Δ p (K + 2)) (nPatch κ) r)
  | .had x => (hadGadget x
      (C.hadSteps (yFactory R15 R7 C hr20 r) (F_nonneg R15 R7 C r) x)).weaken
      (le_of_eq (by rw [length_hadProg, weight]; push_cast; ring))
  | .prep x .magicT => sourceGadget R15 R7 C r .magicT (tFactory R15 R7 C hr20 r) x
  | .prep x .stateY => sourceGadget R15 R7 C r .stateY (yFactory R15 R7 C hr20 r) x
  | .prep x .zero => cliffGadget R15 R7 C r (.prep x .zero) trivial
  | .prep x .plus => cliffGadget R15 R7 C r (.prep x .plus) trivial
  | .skip => cliffGadget R15 R7 C r .skip trivial
  | .mzz x y => cliffGadget R15 R7 C r (.mzz x y) trivial
  | .mxx x y => cliffGadget R15 R7 C r (.mxx x y) trivial
  | .mz x => cliffGadget R15 R7 C r (.mz x) trivial
  | .mx x => cliffGadget R15 R7 C r (.mx x) trivial

end SrcFactory

variable {p : ℝ}

/-- **The gadgets of the steps of a program** at distance `K + 2` and factory level `r`, for the
selection rule `alg`, at the constants `c = 36`, `Δ = 40`. -/
noncomputable def srcGadgets (alg : Selection) (hp : 0 < p) (hpth : p < pthSrc) (K r : ℕ)
    {κ : Type} [Fintype κ] [DecidableEq κ] (P : List (GInstr κ)) (x : Fin P.length × Bool) :
    Gadget (regEnc (K + 1)) (stepInstr P x).kraus p (SrcFactory.weight round15 round7
      (SurfaceDelivery.injWeight 0 p) (uniformBound 36 40 p (K + 2)) (nPatch κ) r) :=
  SrcFactory.instrGadget round15 round7
    (Classical.choice (nonempty_cliffLib alg (by omega) (by norm_num) le_rfl hp.le
      (lt_pthSrc hp.le hpth).1))
    (lt_pthSrc hp.le hpth).2.1 r (stepInstr P x)

/-- **The noisy run of the compiled program of the word `gl`** on surface-code patches at distance
`K + 2`, with factories of level `r`. -/
noncomputable def srcRun (alg : Selection) (hp : 0 < p) (hpth : p < pthSrc) (K r : ℕ) {ι : Type}
    [Fintype ι] [DecidableEq ι] (gl : List (MagicRealize.RGate ι)) :
    Realization (LogicalCompile.prog gl)
      (RunLoc (srcGadgets alg hp hpth K r (LogicalCompile.prog gl)))
      (RunCoord (srcGadgets alg hp hpth K r (LogicalCompile.prog gl)))
      (Finset (RunLoc (srcGadgets alg hp hpth K r (LogicalCompile.prog gl))))
      (SurfReg (nPatch (Option ι)) (K + 1)) :=
  Realization.ofGadgets (regEnc_norm (K + 1)) (srcGadgets alg hp hpth K r (LogicalCompile.prog gl))

open Classical in
/-- **The threshold for surface-code computation** (Section 17.3.5, in the form of Theorem 10.4),
for words over `{H, T, T†, CNOT}`. For every selection rule `alg` and every `p` below the explicit
threshold `pthSrc` there are `a`, `b` such that for every number of locations `N ≥ 1` and every
`ε ∈ (0, 1]` a distance `K + 2` and a factory level `r` with `K + 2, 3 ^ r ≤ a log (N / ε) + b`
suffice: for every word `gl` with `6 |gl| + 2 |ι| ≤ N`, under every local stochastic noise of
strength `p` on the fault slots of the run of its compiled program (the slots of the factories, of
the Hadamard programs and of the waiting patches included), the law of the output is within `ε` in
statistical distance of the Born distribution of `gl` applied to `|0…0⟩`.

The noise is the phenomenological model of the section, and the logical Hadamard is three
teleported gates instead of the rotation of the patch of Figure 17.24; see the module docstring. -/
theorem Src.surface_threshold_words_had (alg : Selection) (hp : 0 < p) (hpth : p < pthSrc) :
    ∃ a b : ℝ, ∀ (N : ℕ) (ε : ℝ), 1 ≤ N → 0 < ε → ε ≤ 1 →
      ∃ K r : ℕ, ((K + 2 : ℕ) : ℝ) ≤ a * Real.log (N / ε) + b ∧
        (3 : ℝ) ^ r ≤ a * Real.log (N / ε) + b ∧
        ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (gl : List (MagicRealize.RGate ι)),
          6 * gl.length + 2 * Fintype.card ι ≤ N →
          ∀ (ν : (Fin (LogicalCompile.prog gl).length →
              Finset (RunLoc (srcGadgets alg hp hpth K r (LogicalCompile.prog gl)))) → ℝ)
            (φ : (Option ι → F2) → ℂ),
            (∀ f, 0 ≤ ν f) → ∑ f, ν f = 1 → vecNormSq φ = 1 →
            IsLocalStochastic (fiberWeight (srcRun alg hp hpth K r gl).path
              ((srcRun alg hp hpth K r gl).μ ν φ)) (fun _ => p) →
            statDist ((srcRun alg hp hpth K r gl).outputLaw ν (LogicalCompile.outFn gl) φ)
              (CompilingBudget.born (CompilingBudget.circuitOut
                (gl.reverse.map MagicRealize.RGate.mat).prod (EuclideanSpace.single 0 1))) ≤ ε := by
  have hε₀ : 0 < SurfaceDelivery.injWeight 0 p := by
    unfold SurfaceDelivery.injWeight
    positivity
  obtain ⟨h40, -, hq⟩ := lt_pthSrc hp.le hpth
  obtain ⟨a, b, h⟩ := surface_threshold_numbers30_sq (Δ := 40) (c := 36)
    (cR := (SrcFactory.opsR round15 round7 : ℝ)) (k := 160) (by norm_num) (by norm_num)
    (Nat.cast_nonneg _) hp h40 hε₀ hq (by norm_num)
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
  have := Run.nonempty_coords (srcGadgets alg hp hpth K r (LogicalCompile.prog gl))
    (ψ := regEnc (K + 1) φ) (by rw [regEnc_norm, hφ]; exact one_ne_zero)
  refine (Realization.statDist_le _ ν hν hν1 _ φ hφ).trans <| (Realization.prob_not_good_le _
    hp.le (fun t => univ.filter fun l => l.fst.1 = t)
    (Run.witnessed_not_good (srcGadgets alg hp hpth K r (LogicalCompile.prog gl))) _
    (fun ω => mul_nonneg (hν _) (sum_nonneg fun _ _ => Complex.normSq_nonneg _)) noise).trans ?_
  obtain ⟨C⟩ := nonempty_cliffLib (d := K + 2) alg (by omega) (show 10 ≤ 40 by norm_num)
    (le_refl (36 : ℝ)) hp.le h40
  have hU := C.uniformBound_nonneg
  have hF := SrcFactory.F_nonneg round15 round7 C r
  set U := uniformBound 36 40 p (K + 2)
  set f := SrcFactory.F round15 round7 (SurfaceDelivery.injWeight 0 p) U r
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hPN : ((LogicalCompile.prog gl).length : ℝ) ≤ N := by
    rw [LogicalCompile.length_prog]
    exact_mod_cast (by omega : _ ≤ _).trans hgl
  have hn : (1 + nPatch (Option ι) : ℝ) ≤ 5 * N := by
    have hι : (Fintype.card ι : ℝ) ≤ N := by
      exact_mod_cast (show Fintype.card ι ≤ 6 * gl.length + 2 * Fintype.card ι by omega).trans hgl
    simp only [nPatch, Fintype.card_option]
    push_cast
    linarith
  calc ((LogicalCompile.prog gl).length : ℝ) *
        (2 * (16 * ((1 + nPatch (Option ι)) * U + f)))
      ≤ N * (2 * (16 * (5 * N * U + 5 * N * f))) := by
        have h1 : f ≤ 5 * N * f := le_mul_of_one_le_left hF (by linarith)
        gcongr
    _ = 160 * (N : ℝ) ^ 2 * (U + f) := by ring
    _ ≤ ε := by exact_mod_cast hbound

end SurfaceComputation
