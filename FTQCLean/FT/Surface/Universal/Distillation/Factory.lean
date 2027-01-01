/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Universal.Distillation.Leaf
import FTQCLean.FT.Surface.Universal.Distillation.Prog15
import FTQCLean.FT.Surface.Universal.Distillation.Prog7
import FTQCLean.FT.Surface.Universal.Wait

/-!
# The factories of `|T⟩` and `|Y⟩`

Protocol 17.7 (Section 17.3.5): raw states grown to the full patch (`leafSource`) feed rounds
of distillation, each round run by the gadgets of the library on its own patches. This file
assembles the factories.

* `CliffLib`: the gadgets that do not need sources, given by the records of the merge-and-split
  and of the reset, the selection rule and the conditions on the constants; `CliffLib.gadget`
  runs every Clifford instruction, with weight `uniformBound c Δ p d`, and preserves the register
  code (`gadget_maps`).
* `LInstr.touched I`: the patches on which the gadget of `I` acts. The others wait:
  `CliffLib.stepGadget` is the gadget of `I` with one block of noisy memory of every patch that it
  does not touch, with weight `(1 + n) uniformBound c Δ p d` on a register of `n` patches.
* `roundT`, `roundY`: the physical rounds of the logical 15-to-1 and 7-to-1 rounds.
* `yFactory k`, `tFactory k`: the factories of level `k`; a node of level `k + 1` takes its
  inputs from factories of level `k` (the `|Y⟩` inputs of the 15-to-1 round from the `|Y⟩`
  factory). Both have weight `factoryBound 30 3 3 ε₀ δ k` with `ε₀ = injWeight 0 p` and
  `δ` the weight of a round (`δR`): a node fails when a candidate has a failed round or three bad
  inputs out of at most thirty, or every candidate has a failed round or a bad input.

The factories work on patches of their own, each started so that it delivers when its output is
needed. The distance is `d = K + 2` (growth starts from the distance-2 patch).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World*, 2026 draft,
Section 17.3.5 (Protocol 17.7, eq. (17.13)).
-/

open Finset Matrix
open ComposableFT (clusterBound)

namespace SurfaceComputation

open LatticeSurgery LatticeSurgery.Seam LatticeSurgery.Seam.Time
  LatticeSurgery.Seam.Time.Detector

/-- **The library of the gadgets without sources** at distance `d`: the selection rule, complete
records of the merge-and-split and of the reset, and the conditions on the constants. -/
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

/-- **The patches on which the gadget of an instruction acts**: the patches of its qubits, and the
spare patch that a one-qubit measurement merges with. The identity acts on none. -/
noncomputable def LInstr.touched {κ : Type} [Fintype κ] [DecidableEq κ] :
    LInstr κ → Finset (Fin (nPatch κ))
  | .skip => ∅
  | .had x => {dataPatch x}
  | .mzz x y => if x = y then ∅ else {dataPatch x, dataPatch y}
  | .mxx x y => if x = y then ∅ else {dataPatch x, dataPatch y}
  | .mz x => {dataPatch x, spareZero}
  | .mx x => {dataPatch x, sparePlus}
  | .prep x _ => {dataPatch x}

namespace CliffLib

variable {d : ℕ} {c : ℝ} {Δ : ℕ} {p : ℝ}

/-- The uniform bound is nonnegative. -/
theorem uniformBound_nonneg (C : CliffLib d c Δ p) : 0 ≤ uniformBound c Δ p d := by
  have hc0 : (0 : ℝ) ≤ c := by linarith [C.hc]
  have := sub_pos.2 C.hr
  unfold uniformBound
  positivity

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- **The gadget of a Clifford instruction** on the patches that it touches. A measurement of
`Z Z` or `X X` of a qubit with itself is the identity with outcome `0`. -/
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

/-- **The gadgets of the library preserve the code space of the register**: every one ends
with perfect readouts and the corrections of consistent decoders. -/
theorem gadget_maps (C : CliffLib d c Δ p) (I : LInstr κ) (hI : I.IsCliff)
    (F : Finset (C.gadget I hI).Slot)
    (r : (C.gadget I hI).Rec) (Ψ : SurfReg (nPatch κ) (d - 1) → ℂ)
    (hΨ : Ψ ∈ surfRegCode (nPatch κ) (d - 1)) :
    (C.gadget I hI).op F r *ᵥ Ψ ∈ surfRegCode (nPatch κ) (d - 1) := by
  have hM (rough : Bool) θ ψ (_ : ψ ∈ (incoming (d - 1)).codeSpace) :=
    C.merge.step_op_mem rough C.alg θ ψ
  have hP (plus : Bool) θ ψ (hψ : ψ ∈ (incoming (d - 1)).codeSpace) :=
    C.prep.step_op_mem plus θ hψ
  revert F r Ψ
  cases I with
  | skip =>
    intro F r Ψ hΨ
    rwa [show (C.gadget .skip hI).op F r = 1 from rfl, Matrix.one_mulVec]
  | had x => exact hI.elim
  | mzz x y =>
    rw [gadget]
    by_cases h : x = y
    · rw [dite_eq_left h]
      intro F r Ψ hΨ
      rwa [show (Gadget.trivial (LInstr.kraus_mzz_self h) C.uniformBound_nonneg).op F r = 1
        from rfl, Matrix.one_mulVec]
    · rw [dite_eq_right h]
      intro F r Ψ hΨ
      exact PatchGadget.toGadget_op_mulVec_mem _ _ _ _ _ (hM false) F r hΨ
  | mxx x y =>
    rw [gadget]
    by_cases h : x = y
    · rw [dite_eq_left h]
      intro F r Ψ hΨ
      rwa [show (Gadget.trivial (LInstr.kraus_mxx_self h) C.uniformBound_nonneg).op F r = 1
        from rfl, Matrix.one_mulVec]
    · rw [dite_eq_right h]
      intro F r Ψ hΨ
      exact PatchGadget.toGadget_op_mulVec_mem _ _ _ _ _ (hM true) F r hΨ
  | mz x =>
    rw [gadget]
    exact fun F r Ψ hΨ => PatchGadget.toGadget_op_mulVec_mem _ _ _ _ _ (hM false) F r hΨ
  | mx x =>
    rw [gadget]
    exact fun F r Ψ hΨ => PatchGadget.toGadget_op_mulVec_mem _ _ _ _ _ (hM true) F r hΨ
  | prep x s =>
    cases s with
    | zero =>
      rw [gadget]
      exact fun F r Ψ hΨ => PatchGadget.toGadget_op_mulVec_mem _ _ _ _ _ (hP false) F r hΨ
    | plus =>
      rw [gadget]
      exact fun F r Ψ hΨ => PatchGadget.toGadget_op_mulVec_mem _ _ _ _ _ (hP true) F r hΨ
    | magicT => exact hI.elim
    | stateY => exact hI.elim

/-- **An operation while other patches wait**: the gadget `g`, and one block of noisy memory of
every patch of `S`. -/
noncomputable def idle (C : CliffLib d c Δ p) {n : ℕ}
    {enc : ((κ → F2) → ℂ) →ₗ[ℂ] (SurfReg n (d - 1) → ℂ)}
    (hmem : ∀ φ, enc φ ∈ surfRegCode n (d - 1)) {β : ℝ} {K : F2 → Matrix (κ → F2) (κ → F2) ℂ}
    (g : Gadget enc K p β) (S : Finset (Fin n)) :
    Gadget enc K p (β + n * uniformBound c Δ p d) :=
  g.withIdle hmem C.hd C.hΔ C.hc C.hp C.hr S

/-- **The gadget of a Clifford instruction on the whole register**: the gadget of the
instruction, and one block of noisy memory of every patch that it does not touch. -/
noncomputable def stepGadget (C : CliffLib d c Δ p) (I : LInstr κ) (hI : I.IsCliff) :
    Gadget (regEnc (d - 1)) I.kraus p (uniformBound c Δ p d + nPatch κ * uniformBound c Δ p d) :=
  C.idle (regEnc_mem _) (C.gadget I hI) I.touchedᶜ

/-- The gadgets on the whole register preserve its code space. -/
theorem stepGadget_maps (C : CliffLib d c Δ p) (I : LInstr κ) (hI : I.IsCliff)
    (F : Finset (C.stepGadget I hI).Slot) (r : (C.stepGadget I hI).Rec)
    (Ψ : SurfReg (nPatch κ) (d - 1) → ℂ) (hΨ : Ψ ∈ surfRegCode (nPatch κ) (d - 1)) :
    (C.stepGadget I hI).op F r *ᵥ Ψ ∈ surfRegCode (nPatch κ) (d - 1) :=
  Gadget.withIdle_op_mem _ C.hd C.hΔ C.hc C.hp C.hr _ _ (C.gadget_maps I hI) F r Ψ hΨ

/-- The readout bound of a patch is at most the uniform bound. -/
theorem readout_le (C : CliffLib d c Δ p) :
    clusterBound (Fintype.card (SurfaceQubit (d - 1))) 6 (d - 1 + 1) p ≤
      uniformBound c Δ p d := by
  have hS : (Fintype.card (SurfaceQubit (d - 1)) : ℝ) ≤ c * (d : ℝ) ^ 3 := by
    obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by have := C.hd; omega⟩
    rw [card_qubits_surfaceCode, Nat.add_sub_cancel]
    push_cast
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have h2 : (k + 1 : ℝ) ^ 2 + (k : ℝ) ^ 2 ≤ 36 * ((k : ℝ) + 1) ^ 3 := by
      nlinarith [sq_nonneg (k : ℝ), mul_nonneg hk (sq_nonneg (k : ℝ))]
    exact h2.trans (mul_le_mul_of_nonneg_right C.hc (by positivity))
  exact clusterBound_le_uniform (Nat.cast_nonneg _) hS (by norm_num) (by linarith [C.hΔ]) C.hd
    (by omega) C.hp C.hr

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

/-- The number of operations of the two rounds, the blocks of memory of the waiting patches
included, counted for both values of the guards: `2 |prog| (1 + n)` for a program on `n`
patches. -/
def opsR : ℕ :=
  R15.prog.length * (2 * (1 + nPatch R15.A)) + R7.prog.length * (2 * (1 + nPatch R7.A))

/-- The weight of a round from the weight `U` of one operation. -/
noncomputable def δR (U : ℝ) : ℝ := opsR R15 R7 * U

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

/-- **The physical 15-to-1 round**, run by the gadgets of the library while the other patches of
the round wait. -/
noncomputable def roundT : RoundMap (K + 1) In15 vin15 PrepState.magicT.vec p
    (δR R15 R7 (uniformBound c Δ p (K + 2))) :=
  (R15.toRoundMap (m := K + 1) (fun x => C.stepGadget _ (stepInstr_isCliff R15.cliff x))
    fun x => C.stepGadget_maps _ (stepInstr_isCliff R15.cliff x)).weaken <| by
    have h := mul_nonneg (Nat.cast_nonneg (α := ℝ) (R7.prog.length * (2 * (1 + nPatch R7.A))))
      C.uniformBound_nonneg
    unfold δR opsR
    push_cast at h ⊢
    linarith

/-- **The physical 7-to-1 round**, run by the gadgets of the library while the other patches of
the round wait. -/
noncomputable def roundY :
    RoundMap (K + 1) (Fin 7) (fun _ => PrepState.stateY.vec) PrepState.stateY.vec p
      (δR R15 R7 (uniformBound c Δ p (K + 2))) :=
  (R7.toRoundMap (m := K + 1) (fun x => C.stepGadget _ (stepInstr_isCliff R7.cliff x))
    fun x => C.stepGadget_maps _ (stepInstr_isCliff R7.cliff x)).weaken <| by
    have h := mul_nonneg (Nat.cast_nonneg (α := ℝ) (R15.prog.length * (2 * (1 + nPatch R15.A))))
      C.uniformBound_nonneg
    unfold δR opsR
    push_cast at h ⊢
    linarith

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

end SrcFactory

end SurfaceComputation
