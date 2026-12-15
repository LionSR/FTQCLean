/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.SurfaceUniversal.SrcLeaf
import FTQCSkel.FT.SurfaceUniversal.SrcProg15
import FTQCSkel.FT.SurfaceUniversal.SrcProg7

/-!
# The factories of `|T⟩` and `|Y⟩`, and the library they complete

Protocol 17.7 (Section 17.3.5): raw states grown to the full patch (`leafSource`) feed rounds
of distillation, each round run by the gadgets of the library on its own patches. This file
assembles the factories and the library.

* `CliffLib`: the part of a `Library` that does not need sources (the records of the
  merge-and-split and of the reset, the selection rule, the conditions on the constants);
  `CliffLib.gadget` runs every Clifford instruction, with weight `uniformBound c Δ p d`.
* `roundT`, `roundY`: the physical rounds of the logical 15-to-1 and 7-to-1 rounds.
* `yFactory k`, `tFactory k`: the factories of level `k`; a node of level `k + 1` takes its
  inputs from factories of level `k` (the `|Y⟩` inputs of the 15-to-1 round from the `|Y⟩`
  factory). Both have weight `factoryBound 30 3 3 ε₀ δ k` with `ε₀ = injWeight 0 p` and
  `δ = (|prog₁₅| + |prog₇|) · uniformBound c Δ p d`: a node fails when a candidate has a failed
  round or three bad inputs out of at most thirty, or every candidate has a failed round or a
  bad input.
* `SrcFactory.sources`, `SrcFactory.library`: the Hadamard from a one-patch Hadamard gadget
  (the remaining hypothesis), the resets to `|T⟩` and `|Y⟩` from the factories of level `r`.

The distance is `d = K + 2` (growth starts from the distance-2 patch).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World*, 2026 draft,
Section 17.3.5 (Protocol 17.7, eq. (17.13)).
-/

open Finset Matrix

namespace SurfaceComputation

open LatticeSurgery LatticeSurgery.Seam LatticeSurgery.Seam.Time
  LatticeSurgery.Seam.Time.Detector

/-- **The library without sources** at distance `d`: the selection rule, complete records of
the merge-and-split and of the reset, and the conditions on the constants. -/
structure CliffLib (d : ℕ) (c : ℝ) (Δ : ℕ) (p : ℝ) where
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

/-- A library without sources exists for every selection rule. -/
theorem nonempty_cliffLib {d : ℕ} {c : ℝ} {Δ : ℕ} {p : ℝ} (alg : Selection) (hd : 1 ≤ d)
    (hΔ : 10 ≤ Δ) (hc : 36 ≤ c) (hp : 0 ≤ p) (hr : 2 * Real.exp 1 * Δ * Real.sqrt p < 1) :
    Nonempty (CliffLib d c Δ p) := by
  obtain ⟨M, mm, hmm, hM⟩ := MergeRecords.exists_isComplete d
  obtain ⟨Q, qm, hqm, hQ⟩ := PrepRecords.exists_isComplete d
  exact ⟨⟨alg, M, mm, hmm, hM, Q, qm, hqm, hQ, hd, hΔ, hc, hp, hr⟩⟩

namespace CliffLib

variable {d : ℕ} {c : ℝ} {Δ : ℕ} {p : ℝ}

/-- The uniform bound is nonnegative. -/
theorem uniformBound_nonneg (C : CliffLib d c Δ p) : 0 ≤ uniformBound c Δ p d := by
  have hc0 : (0 : ℝ) ≤ c := by linarith [C.hc]
  unfold uniformBound
  exact clusterBound_nonneg (by positivity) C.hr

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- **The gadget of a Clifford instruction**: as in `Library.gadgetOf`, without sources. -/
noncomputable def gadget (C : CliffLib d c Δ p) :
    ∀ I : LInstr κ, I.IsCliff → Gadget (regEnc (d - 1)) I.kraus p (uniformBound c Δ p d)
  | .skip, _ => Gadget.trivial (by simp [LInstr.kraus]) C.uniformBound_nonneg
  | .had _, h => False.elim h
  | .mzz x y, _ =>
    if h : x = y then Gadget.trivial (LInstr.kraus_mzz_self h) C.uniformBound_nonneg
    else MergeRecords.mzzGadget C.mergeMass_pos C.merge_complete C.hd C.hΔ C.hc C.hp C.hr
      C.alg x y h
  | .mxx x y, _ =>
    if h : x = y then Gadget.trivial (LInstr.kraus_mxx_self h) C.uniformBound_nonneg
    else MergeRecords.mxxGadget C.mergeMass_pos C.merge_complete C.hd C.hΔ C.hc C.hp C.hr
      C.alg x y h
  | .mz x, _ => MergeRecords.mzGadget C.mergeMass_pos C.merge_complete C.hd C.hΔ C.hc C.hp C.hr
      C.alg x
  | .mx x, _ => MergeRecords.mxGadget C.mergeMass_pos C.merge_complete C.hd C.hΔ C.hc C.hp C.hr
      C.alg x
  | .prep x .zero, _ => PrepRecords.prepZeroGadget C.prepMass_pos C.prep_complete C.hd C.hΔ C.hc
      C.hp C.hr x
  | .prep x .plus, _ => PrepRecords.prepPlusGadget C.prepMass_pos C.prep_complete C.hd C.hΔ C.hc
      C.hp C.hr x
  | .prep _ .magicT, h => False.elim h
  | .prep _ .stateY, h => False.elim h

-- SKEL unit=g17.src_factory size=M route=perfect last readouts and consistent decoders per step
/-- **The gadgets of the library preserve the code space of the register**: every one ends
with perfect readouts and the corrections of consistent decoders. -/
theorem gadget_maps (C : CliffLib d c Δ p) (I : LInstr κ) (hI : I.IsCliff)
    (F : Finset (C.gadget I hI).Slot)
    (r : (C.gadget I hI).Rec) (Ψ : SurfReg (nPatch κ) (d - 1) → ℂ)
    (hΨ : Ψ ∈ surfRegCode (nPatch κ) (d - 1)) :
    (C.gadget I hI).op F r *ᵥ Ψ ∈ surfRegCode (nPatch κ) (d - 1) := by
  sorry

/-- The readout bound of a patch is at most the uniform bound. -/
theorem readout_le (C : CliffLib d c Δ p) :
    clusterBound (Fintype.card (SurfaceQubit (d - 1))) 6 (d - 1 + 1) p ≤
      uniformBound c Δ p d := by
  have hS : (Fintype.card (SurfaceQubit (d - 1)) : ℝ) ≤ c * (d : ℝ) ^ 3 := by
    obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by have := C.hd; omega⟩
    rw [card_surfaceQubit, Nat.add_sub_cancel]
    push_cast
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have h2 : (k + 1 : ℝ) ^ 2 + (k : ℝ) ^ 2 ≤ 36 * ((k : ℝ) + 1) ^ 3 := by
      nlinarith [sq_nonneg (k : ℝ), mul_nonneg hk (sq_nonneg (k : ℝ))]
    exact h2.trans (mul_le_mul_of_nonneg_right C.hc (by positivity))
  exact clusterBound_mono (Nat.cast_nonneg _) hS (by norm_num) (by linarith [C.hΔ]) C.hd
    (by omega) C.hr

/-- The noise is below the threshold of the readout. -/
theorem hr6 (C : CliffLib d c Δ p) : 2 * Real.exp 1 * 6 * Real.sqrt p < 1 := by
  have hΔ : (6 : ℝ) ≤ Δ := by exact_mod_cast (show 6 ≤ Δ by linarith [C.hΔ])
  exact lt_of_le_of_lt (by gcongr) C.hr

end CliffLib

/-- A round with a larger failure weight. -/
def RoundMap.weaken {m : ℕ} {J : Type} [Fintype J] {vin : J → F2 → ℂ} {vout : F2 → ℂ}
    {p δ δ' : ℝ} (R : RoundMap m J vin vout p δ) (h : δ ≤ δ') : RoundMap m J vin vout p δ' where
  Slot := R.Slot
  Rec := R.Rec
  out := R.out
  accept := R.accept
  complete := R.complete
  mem := R.mem
  fails := R.fails
  witnessed := R.witnessed.mono subset_rfl (fun _ hω => hω) h
  good := R.good
  reject := R.reject

/-- **One step of the factory recursion with at most thirty inputs** is bounded by the next
level of `factoryBound 30 3 3`. -/
theorem node_step_le {n : ℕ} (hn : n ≤ 30) {ε₀ δ : ℝ} (hε : 0 ≤ ε₀) (hδ : 0 ≤ δ) (k : ℕ) :
    3 * (δ + (n.choose 3 : ℕ) * factoryBound 30 3 3 ε₀ δ k ^ 3) +
        (δ + n * factoryBound 30 3 3 ε₀ δ k) ^ 3 ≤ factoryBound 30 3 3 ε₀ δ (k + 1) := by
  have hu := factoryBound_nonneg (n := 30) (t := 3) (K := 3) hε hδ k
  have h1 : ((n.choose 3 : ℕ) : ℝ) ≤ ((Nat.choose 30 3 : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_le_choose 3 hn
  have h2 : (n : ℝ) ≤ ((30 : ℕ) : ℝ) := by exact_mod_cast hn
  rw [factoryBound]
  push_cast at h1 h2 ⊢
  gcongr

/-- The leaf weight is nonnegative. -/
theorem injWeight_zero_nonneg {p : ℝ} (hp : 0 ≤ p) : 0 ≤ SurfaceDelivery.injWeight 0 p := by
  unfold SurfaceDelivery.injWeight
  positivity

namespace SrcFactory

variable (R15 : LogicalRound In15 vin15 PrepState.magicT.vec)
  (R7 : LogicalRound (Fin 7) (fun _ => PrepState.stateY.vec) PrepState.stateY.vec)

/-- The weight of a round from the weight `U` of one gadget: `(|prog₁₅| + |prog₇|) U`. -/
noncomputable def δR (U : ℝ) : ℝ := (R15.prog.length + R7.prog.length) * U

/-- The level-`k` weight of the factories: `factoryBound 30 3 3 ε₀ (δR U) k`. -/
noncomputable def F (ε₀ U : ℝ) (k : ℕ) : ℝ := factoryBound 30 3 3 ε₀ (δR R15 R7 U) k

variable {K : ℕ} {c : ℝ} {Δ : ℕ} {p : ℝ} (C : CliffLib (K + 2) c Δ p)
  (hr20 : 2 * Real.exp 1 * 20 * Real.sqrt p ≤ 1 / 4)

/-- The uniform bound of the library at distance `K + 2`. -/
noncomputable abbrev U : ℝ := uniformBound c Δ p (K + 2)

theorem δR_nonneg (C : CliffLib (K + 2) c Δ p) : 0 ≤ δR R15 R7 (uniformBound c Δ p (K + 2)) :=
  mul_nonneg (by positivity) C.uniformBound_nonneg

theorem F_nonneg (C : CliffLib (K + 2) c Δ p) (k : ℕ) :
    0 ≤ F R15 R7 (SurfaceDelivery.injWeight 0 p) (uniformBound c Δ p (K + 2)) k :=
  factoryBound_nonneg (injWeight_zero_nonneg C.hp) (δR_nonneg R15 R7 C) k

/-- **The physical 15-to-1 round**, run by the gadgets of the library. -/
noncomputable def roundT : RoundMap (K + 1) In15 vin15 PrepState.magicT.vec p
    (δR R15 R7 (uniformBound c Δ p (K + 2))) :=
  (R15.toRoundMap (m := K + 1) (fun t => C.gadget _ (R15.cliff t))
    (fun t => C.gadget_maps _ (R15.cliff t)) C.uniformBound_nonneg).weaken
    (mul_le_mul_of_nonneg_right (by simp) C.uniformBound_nonneg)

/-- **The physical 7-to-1 round**, run by the gadgets of the library. -/
noncomputable def roundY :
    RoundMap (K + 1) (Fin 7) (fun _ => PrepState.stateY.vec) PrepState.stateY.vec p
      (δR R15 R7 (uniformBound c Δ p (K + 2))) :=
  (R7.toRoundMap (m := K + 1) (fun t => C.gadget _ (R7.cliff t))
    (fun t => C.gadget_maps _ (R7.cliff t)) C.uniformBound_nonneg).weaken
    (mul_le_mul_of_nonneg_right (by simp) C.uniformBound_nonneg)

/-- The leaf of the factory of the state `s`: the grown raw state. -/
noncomputable def leaf (s : PrepState) :
    PatchSource (K + 1) s.vec p (SurfaceDelivery.injWeight 0 p) :=
  leafSource K s.vec s.vecNormSq_vec _ _
    (Classical.choose_spec (Classical.choose_spec (exists_rect_magic_eq (K + 1) s.vec))) C.hp hr20

/-- **The factory of `|Y⟩` of level `k`.** -/
noncomputable def yFactory : (k : ℕ) → PatchSource (K + 1) PrepState.stateY.vec p
    (F R15 R7 (SurfaceDelivery.injWeight 0 p) (uniformBound c Δ p (K + 2)) k)
  | 0 => (leaf C hr20 .stateY).weaken (le_of_eq (by simp [F, factoryBound]))
  | k + 1 => ((roundY R15 R7 C).node (fun _ _ => yFactory k) C.hp (δR_nonneg R15 R7 C)
      (F_nonneg R15 R7 C k)).weaken
      (node_step_le (by simp) (injWeight_zero_nonneg C.hp) (δR_nonneg R15 R7 C) k)

/-- **The factory of `|T⟩` of level `k`**: its nodes take fifteen inputs from the factory of
`|T⟩` and fifteen from the factory of `|Y⟩` of the level below. -/
noncomputable def tFactory : (k : ℕ) → PatchSource (K + 1) PrepState.magicT.vec p
    (F R15 R7 (SurfaceDelivery.injWeight 0 p) (uniformBound c Δ p (K + 2)) k)
  | 0 => (leaf C hr20 .magicT).weaken (le_of_eq (by simp [F, factoryBound]))
  | k + 1 => ((roundT R15 R7 C).node
      (fun _ j => match j with
        | .inl _ => tFactory k
        | .inr _ => yFactory R15 R7 C hr20 k) C.hp (δR_nonneg R15 R7 C)
      (F_nonneg R15 R7 C k)).weaken
      (node_step_le (by simp) (injWeight_zero_nonneg C.hp) (δR_nonneg R15 R7 C) k)

/-- The failure weight of the library: `cH + 1` uniform bounds (the Hadamard, the readout of a
reset) and the factory of level `r`. -/
noncomputable def weight (cH ε₀ U : ℝ) (r : ℕ) : ℝ := (cH + 1) * U + F R15 R7 ε₀ U r

-- SKEL unit=g17.src_factory size=S route=readout_le, F_nonneg, 0 ≤ cH
/-- The weights of the sources are at most the weight of the library. -/
theorem weight_ge {cH : ℝ} (hcH : 0 ≤ cH) (r : ℕ) :
    cH * uniformBound c Δ p (K + 2) ≤
      weight R15 R7 cH (SurfaceDelivery.injWeight 0 p)
        (uniformBound c Δ p (K + 2)) r ∧
      clusterBound (Fintype.card (SurfaceQubit (K + 1))) 6 (K + 1 + 1) p +
          F R15 R7 (SurfaceDelivery.injWeight 0 p) (uniformBound c Δ p (K + 2)) r ≤
        weight R15 R7 cH (SurfaceDelivery.injWeight 0 p) (uniformBound c Δ p (K + 2)) r ∧
      uniformBound c Δ p (K + 2) ≤
        weight R15 R7 cH (SurfaceDelivery.injWeight 0 p)
        (uniformBound c Δ p (K + 2)) r := by
  sorry

variable {cH : ℝ} (H : PatchHad (K + 1) p (cH * uniformBound c Δ p (K + 2)))

/-- **The sources**: the Hadamard from the one-patch Hadamard gadget `H`, the resets to `|T⟩`
and `|Y⟩` from the factories of level `r`. -/
noncomputable def sources (hcH : 0 ≤ cH) (r : ℕ) {κ : Type} [Fintype κ] [DecidableEq κ] :
    Sources κ (K + 2) p
      (weight R15 R7 cH (SurfaceDelivery.injWeight 0 p)
        (uniformBound c Δ p (K + 2)) r) where
  had x := (H.toGadget x).weaken (weight_ge R15 R7 hcH r).1
  magicT x := ((tFactory R15 R7 C hr20 r).toGadget .magicT x C.hp C.hr6).weaken
    (weight_ge R15 R7 hcH r).2.1
  stateY x := ((yFactory R15 R7 C hr20 r).toGadget .stateY x C.hp C.hr6).weaken
    (weight_ge R15 R7 hcH r).2.1

/-- **The library with its sources constructed**, except the Hadamard gadget `H`. -/
noncomputable def library (hcH : 0 ≤ cH) (r : ℕ) {κ : Type} [Fintype κ] [DecidableEq κ] :
    Library κ (K + 2) c Δ p
      (weight R15 R7 cH (SurfaceDelivery.injWeight 0 p)
        (uniformBound c Δ p (K + 2)) r) where
  alg := C.alg
  merge := C.merge
  mergeMass := C.mergeMass
  mergeMass_pos := C.mergeMass_pos
  merge_complete := C.merge_complete
  prep := C.prep
  prepMass := C.prepMass
  prepMass_pos := C.prepMass_pos
  prep_complete := C.prep_complete
  sources := sources R15 R7 C hr20 H hcH r
  hd := C.hd
  hΔ := C.hΔ
  hc := C.hc
  hp := C.hp
  hr := C.hr
  hβ := (weight_ge R15 R7 hcH r).2.2

end SrcFactory

end SurfaceComputation
