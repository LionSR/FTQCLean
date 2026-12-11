/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.SurfaceUniversal.RealRun
import FTQCSkel.FT.SurfaceUniversal.RealSurgery
import FTQCSkel.FT.SurfaceUniversal.RealPrep

/-!
# The surface-code threshold for words, with the realization constructed

A `Library` collects what the run of a compiled lattice-surgery program needs: complete
enumerations of the records of the merge-and-split and of the reset of the library, and the
`Sources`, the gadgets that this development does not construct (the logical Hadamard by the
rotation of a patch, the resets to `|T⟩` and to `|Y⟩` by delivery from growth and
distillation). `Library.gadgetOf` assigns to every instruction its gadget on the register of
patches, and `Library.realization` is the run of the compiled program of a word.

`surface_threshold_words_realized` is the threshold statement of Section 17.3.5 for that run:
there is no hypothesis of a realization; the hypotheses are the local stochastic noise and the
library. `nonempty_library` shows that a library exists as soon as the sources do.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World*, 2026 draft,
Section 17.3.5 (eq. (17.13)) and Theorem 10.4.
-/

open Finset Matrix

namespace SurfaceComputation

open LatticeSurgery LatticeSurgery.Seam LatticeSurgery.Seam.Time
  LatticeSurgery.Seam.Time.Detector

/-- A gadget with a larger failure weight. -/
def Gadget.weaken {W V : Type} [Fintype W] [Fintype V] [DecidableEq V]
    {enc : (W → ℂ) →ₗ[ℂ] (V → ℂ)} {K : F2 → Matrix W W ℂ} {p β β' : ℝ}
    (g : Gadget enc K p β) (h : β ≤ β') : Gadget enc K p β' where
  Slot := g.Slot
  Rec := g.Rec
  bit := g.bit
  op := g.op
  complete := g.complete
  fails := g.fails
  witnessed := g.witnessed.mono subset_rfl (fun _ hω => hω) h
  law := g.law

variable {κ : Type} [Fintype κ] [DecidableEq κ]

omit [Fintype κ] [DecidableEq κ] in
/-- The sum of a vector over `F2` with itself vanishes. -/
theorem F2_pi_add_self (v : κ → F2) : v + v = 0 := by
  funext k
  simp only [Pi.add_apply, Pi.zero_apply]
  generalize v k = a
  fin_cases a <;> decide

/-- The measurement of `Z_x Z_x` is that of the identity: its operator of the bit `0` is the
identity. -/
theorem LInstr.kraus_mzz_self {x y : κ} (h : x = y) : (LInstr.mzz x y).kraus 0 = 1 := by
  subst h
  rw [LInstr.kraus, F2_pi_add_self, zProj]
  simp

/-- The measurement of `X_x X_x` is that of the identity: its operator of the bit `0` is the
identity. -/
theorem LInstr.kraus_mxx_self {x y : κ} (h : x = y) : (LInstr.mxx x y).kraus 0 = 1 := by
  subst h
  have hf : flipOp (0 : κ → F2) = 1 := by
    ext u v
    simp [flipOp, Matrix.one_apply]
  rw [LInstr.kraus, F2_pi_add_self, xProj, hf]
  ext u v
  simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  norm_num
  ring

/-- **The operations that are not constructed here**, as gadgets on the register of patches of
distance `d` with failure weight `β`: the logical Hadamard (Section 17.3.4: the transversal
Hadamard followed by the rotation of the patch), and the resets to the magic state `|T⟩` and to
`|Y⟩` (Section 17.3.5: injection, growth and distillation). -/
structure Sources (κ : Type) [Fintype κ] [DecidableEq κ] (d : ℕ) (p β : ℝ) where
  /-- The gadget of the logical Hadamard on `x`. -/
  had : ∀ x : κ, Gadget (regEnc (d - 1)) (LInstr.had x).kraus p β
  /-- The gadget of the reset of `x` to the magic state `|T⟩`. -/
  magicT : ∀ x : κ, Gadget (regEnc (d - 1)) (LInstr.prep x PrepState.magicT).kraus p β
  /-- The gadget of the reset of `x` to `|Y⟩`. -/
  stateY : ∀ x : κ, Gadget (regEnc (d - 1)) (LInstr.prep x PrepState.stateY).kraus p β

/-- **A library of gadgets for lattice-surgery programs on the logical qubits `κ`** at distance
`d`: complete enumerations of the records of the merge-and-split and of the reset, the sources,
and the conditions under which the uniform bound holds and is at most the failure weight `β`. -/
structure Library (κ : Type) [Fintype κ] [DecidableEq κ] (d : ℕ) (c : ℝ) (Δ : ℕ) (p β : ℝ) where
  /-- The rule selecting the outcome of a merge from its tape. -/
  alg : Selection
  /-- The records of the merge-and-split. -/
  merge : MergeRecords d
  /-- The mass of the merge-and-split. -/
  mergeMass : ℝ
  /-- The mass of the merge-and-split is positive. -/
  mergeMass_pos : 0 < mergeMass
  /-- The records of the merge-and-split are complete. -/
  merge_complete : merge.IsComplete mergeMass
  /-- The records of the reset. -/
  prep : PrepRecords d
  /-- The mass of the reset. -/
  prepMass : ℝ
  /-- The mass of the reset is positive. -/
  prepMass_pos : 0 < prepMass
  /-- The records of the reset are complete. -/
  prep_complete : prep.IsComplete prepMass
  /-- The gadgets that are not constructed here. -/
  sources : Sources κ d p β
  /-- The distance is positive. -/
  hd : 1 ≤ d
  /-- The degree bound of the decoding problems. -/
  hΔ : 10 ≤ Δ
  /-- The constant of the uniform bound. -/
  hc : 36 ≤ c
  /-- The strength of the noise is nonnegative. -/
  hp : 0 ≤ p
  /-- The noise is below the threshold of the cluster bound. -/
  hr : 2 * Real.exp 1 * Δ * Real.sqrt p < 1
  /-- The uniform bound at distance `d` is at most the failure weight. -/
  hβ : uniformBound c Δ p d ≤ β

/-- **A library exists as soon as the sources do**: the records of the merge-and-split and of
the reset can be enumerated completely. -/
theorem nonempty_library {d : ℕ} {c : ℝ} {Δ : ℕ} {p β : ℝ} (alg : Selection)
    (S : Sources κ d p β) (hd : 1 ≤ d) (hΔ : 10 ≤ Δ) (hc : 36 ≤ c) (hp : 0 ≤ p)
    (hr : 2 * Real.exp 1 * Δ * Real.sqrt p < 1) (hβ : uniformBound c Δ p d ≤ β) :
    Nonempty (Library κ d c Δ p β) := by
  obtain ⟨M, mm, hmm, hM⟩ := MergeRecords.exists_isComplete d
  obtain ⟨Q, qm, hqm, hQ⟩ := PrepRecords.exists_isComplete d
  exact ⟨⟨alg, M, mm, hmm, hM, Q, qm, hqm, hQ, S, hd, hΔ, hc, hp, hr, hβ⟩⟩

namespace Library

variable {d : ℕ} {c : ℝ} {Δ : ℕ} {p β : ℝ}

/-- The failure weight of a library is nonnegative. -/
theorem weight_nonneg (L : Library κ d c Δ p β) : 0 ≤ β := by
  have hc0 : (0 : ℝ) ≤ c := by linarith [L.hc]
  have hU : 0 ≤ uniformBound c Δ p d := by
    unfold uniformBound
    exact clusterBound_nonneg (by positivity) L.hr
  exact hU.trans L.hβ

/-- **The gadget of an instruction**: resets to `|0⟩` and `|+⟩` by the reset of the library,
measurements of `Z_x Z_y` and `Z_x` by smooth merges and of `X_x X_y` and `X_x` by rough merges
(with the spare patches for one qubit, and nothing to do when `x = y`), the Hadamard and the
resets to `|T⟩`, `|Y⟩` from the sources. -/
noncomputable def gadgetOf (L : Library κ d c Δ p β) :
    ∀ I : LInstr κ, Gadget (regEnc (d - 1)) I.kraus p β
  | .skip => Gadget.trivial (by simp [LInstr.kraus]) L.weight_nonneg
  | .had x => L.sources.had x
  | .mzz x y =>
    if h : x = y then Gadget.trivial (LInstr.kraus_mzz_self h) L.weight_nonneg
    else (MergeRecords.mzzGadget L.mergeMass_pos L.merge_complete L.hd L.hΔ L.hc L.hp L.hr
      L.alg x y h).weaken L.hβ
  | .mxx x y =>
    if h : x = y then Gadget.trivial (LInstr.kraus_mxx_self h) L.weight_nonneg
    else (MergeRecords.mxxGadget L.mergeMass_pos L.merge_complete L.hd L.hΔ L.hc L.hp L.hr
      L.alg x y h).weaken L.hβ
  | .mz x => (MergeRecords.mzGadget L.mergeMass_pos L.merge_complete L.hd L.hΔ L.hc L.hp L.hr
      L.alg x).weaken L.hβ
  | .mx x => (MergeRecords.mxGadget L.mergeMass_pos L.merge_complete L.hd L.hΔ L.hc L.hp L.hr
      L.alg x).weaken L.hβ
  | .prep x .zero => (PrepRecords.prepZeroGadget L.prepMass_pos L.prep_complete L.hd L.hΔ L.hc
      L.hp L.hr x).weaken L.hβ
  | .prep x .plus => (PrepRecords.prepPlusGadget L.prepMass_pos L.prep_complete L.hd L.hΔ L.hc
      L.hp L.hr x).weaken L.hβ
  | .prep x .magicT => L.sources.magicT x
  | .prep x .stateY => L.sources.stateY x

end Library

/-- **The run of the compiled program of a word by a library**: the realization of
`LogicalCompile.prog gl` on the register of patches whose gadgets are those of the library. -/
noncomputable def Library.realization {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ} {c : ℝ}
    {Δ : ℕ} {p β : ℝ} (L : Library (Option ι) d c Δ p β) (gl : List (MagicRealize.RGate ι)) :=
  Realization.ofGadgets (regEnc_norm (d - 1))
    fun t : Fin (LogicalCompile.prog gl).length =>
      L.gadgetOf ((LogicalCompile.prog gl).get t).instr

open Classical in
/-- **The threshold for surface-code computation, for words over `{H, T, T†, CNOT}`, with the
realization constructed** (Section 17.3.5, in the form of Theorem 10.4). Below the threshold
there are constants `a`, `b` such that for every size `N` and every `ε` a distance `d` and a
factory level `r` with `d, 3 ^ r ≤ a log (N / ε) + b` suffice: for every word `gl` with
`6 |gl| + 2 |ι| ≤ N` and every library of gadgets at distance `d` whose failure weight is the
bound of `cG` operations at distance `d` and one factory of level `r`, under every local
stochastic noise of strength `p` on the fault slots of the run, the law of the output of the
run of the compiled program is within `ε` in statistical distance of the Born distribution of
the circuit `gl` applied to `|0…0⟩`. -/
theorem surface_threshold_words_realized {Δ : ℕ} (hΔ : 1 ≤ Δ) {c cG cR ε₀ p : ℝ} (hc : 0 ≤ c)
    (hcG : 0 ≤ cG) (hcR : 0 ≤ cR) (hp : 0 < p) (hr : 2 * Real.exp 1 * Δ * Real.sqrt p < 1)
    (hε₀ : 0 < ε₀) (hq : 4 * 14865 * ε₀ ^ 2 < 1) :
    ∃ a b : ℝ, ∀ (N : ℕ) (ε : ℝ), 1 ≤ N → 0 < ε → ε ≤ 1 →
      ∃ d r : ℕ, 1 ≤ d ∧ (d : ℝ) ≤ a * Real.log (N / ε) + b ∧
        (3 : ℝ) ^ r ≤ a * Real.log (N / ε) + b ∧
        ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (gl : List (MagicRealize.RGate ι)),
          6 * gl.length + 2 * Fintype.card ι ≤ N →
          ∀ (L : Library (Option ι) d c Δ p (cG * uniformBound c Δ p d +
              factoryBound 15 3 3 ε₀ (cR * uniformBound c Δ p d) r))
            (ν : (Fin (LogicalCompile.prog gl).length →
              Finset (RunLoc fun t : Fin (LogicalCompile.prog gl).length =>
                L.gadgetOf ((LogicalCompile.prog gl).get t).instr)) → ℝ)
            (φ : (Option ι → F2) → ℂ),
            (∀ f, 0 ≤ ν f) → ∑ f, ν f = 1 → vecNormSq φ = 1 →
            IsLocalStochastic (pathLaw (L.realization gl).path ((L.realization gl).μ ν φ))
              (fun _ => p) →
            statDist ((L.realization gl).outputLaw ν (LogicalCompile.outFn gl) φ)
              (CompilingBudget.born (CompilingBudget.circuitOut
                (gl.reverse.map MagicRealize.RGate.mat).prod (EuclideanSpace.single 0 1))) ≤ ε := by
  obtain ⟨a, b, h⟩ := surface_threshold_gadgets hΔ hc hcG hcR hp hr hε₀ hq
  refine ⟨a, b, fun N ε hN hε hε1 => ?_⟩
  obtain ⟨d, r, hd, hda, hra, hrun⟩ := h N ε hN hε hε1
  refine ⟨d, r, hd, hda, hra, fun gl hgl L ν φ hν hν1 hφ hloc => ?_⟩
  exact hrun gl hgl (regEnc_norm (d - 1))
    (fun t => L.gadgetOf ((LogicalCompile.prog gl).get t).instr) ν φ hν hν1 hφ hloc

end SurfaceComputation
