/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.AdaptiveThreshold
import FTQCLean.FT.Tower.QuantumLocalTower

/-!
# A local threshold for Clifford circuits with classical feed-forward

Gottesman, Sections 15.2.2–15.2.3 (Figure 15.3), for the circuits of `ATower`: Clifford circuits
whose Hadamard and phase gates are chosen by causal functions of earlier measurement outcomes
(the classically controlled corrections of Section 13.2, in particular the outcome-controlled `S`
of the `T` injection). The tower of `ATower` is not local; the local tower of `QLocal`
(`FTQCLean.FT.Tower.QuantumLocalTower`) is for circuits without feed-forward. This file builds the
local tower of a circuit with feed-forward: every level `k + 1` is `FT` of the level `k` with its
gates chosen on the decoded logical record, placed on reused sites and converted to two lines of
nearest-neighbour qubits.

## The observation

The conversion `QLocal.conv` acts on the program only: the gate flags of a converted location
are those of its original location (`QLocal.conv` copies `had`, `ph`, `dg` to the flagged
location of each block). So the conversion of a level of `ATower`, with flags chosen on the
logical record `κ`, is the conversion of the slice of the level on `κ`
(`slice_convLevel`, from `conv_reflag`: the converted program does not depend on the flags,
`progOf_reflag`), and the Born rule of the conversion (`QLocal.bornLaw_conv`)
applies slice by slice. The record-dependent fault patterns of `ATower.anoisy` are converted
slice by slice (`exists_conv_law`).

## Results

* `ULocal.convLevel`: a level of `ATower` converted to sites; `ULocal.good_conv`: it is again a
  good level (causal flags, sorted program, causal decoder, prepared qubits).
* `ULocal.convRef`, `ULocal.stepRef`: the conversions as location refinements of the
  `NoisyCircuit`s `ATower.anoisy` (faults confined to a block act as faults of its location, on
  every logical record).
* `ULocal.atower`: the local tower of a placed level, `ULocal.APlaced.step` = `FT` with its waits
  prepared, on reused sites (`QLocal.slot`), converted to two lines (`QLocal.stripσ`,
  `QLocal.stripW`).
* `ULocal.atower_statDist_le` (**the local threshold theorem with feed-forward**): under every
  adversarial local stochastic Pauli noise of rate `p ≤ p_loc = 1 / (C(810, 2) A²)` on level `l`,
  the outcome distribution is within `T p_loc (p / p_loc) ^ (2 ^ l)` of the ideal one. No level
  reduction is assumed: they are `ATower.levelReductionA` refined by the conversion.
* `ULocal.localize_adaptive_statDist_le`, `ULocal.localize_adaptive_toleratesRate`: for every
  Clifford circuit with causal feed-forward, laid out on two lines, every rate
  `p < 1 / 708971684445` is tolerated, with the physical controller of `ATower` (decoding in time
  order, applying the gates chosen on the decoded record); `ULocal.isNN_atower`: every `CNOT` of
  every level acts on nearest neighbours of two lines.
* `ULocal.ffZ_localize`: non-vacuity, the feed-forward circuit `ATower.ffZ` (whose outcome is
  deterministic only with its feed-forward) under the local tower at the rate `10⁻¹²`.

## Restrictions

As `ATower` and `QLocal`: Pauli faults (adversarial local stochastic noise, fault patterns that
may depend on the logical record), the Steane code, sequential circuits (only space locality is
enforced), two lines of qubits. The `T` gate needs magic states, whose local tower is
`FTQCLean.FT.Tower.MagicLocal`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft),
Sections 13.2, 14.2 (Lemma 14.5, Theorems 14.6, 14.7), 15.2.1–15.2.3 and Theorem 10.4.
-/

open Finset STower CSSTower HTower ATower QLocal LocalBitTower

namespace ULocal

variable {Out : Type} {A : ACircuit Out}

/-! ### Converted levels -/

section Conv

variable {P : Type} [Fintype P] [DecidableEq P]

/-- **A level of `ATower` converted to the sites `P`** (`QLocal.conv`): the flags of a flagged
location are those of its original location, the decoder reads the records of the flagged
locations, and every location of a block is owned by the owner of its location. -/
noncomputable def convLevel (lv : Level A) (σ : lv.B.Q → P) (path : lv.B.Q → lv.B.Q → List P) :
    Level A where
  B := conv lv.B σ path
  hadK κ y := if y.val.2.1 then lv.hadK κ y.val.1 else false
  phK κ y := if y.val.2.1 then lv.phK κ y.val.1 else false
  roK κ r := lv.roK κ fun l => r (mainLab lv.B σ path l)
  own y := lv.own y.val.1

omit [Fintype P] in
/-- The converted program does not depend on the flags. -/
theorem progOf_reflag {Out' Out'' : Type} (D : STower.Circuit Out') (had ph : D.L → Bool)
    (ro : (D.L → Bool) → Out'') (σ : D.Q → P) (path : D.Q → D.Q → List P) :
    ∀ (R : List (D.L × Op D.Q)) (h : ∀ x ∈ R, x ∈ D.prog),
      progOf (reflag D had ph ro) σ path R h = progOf D σ path R h
  | [], _ => rfl
  | x :: R, h => by
    rw [progOf_cons, progOf_cons, progOf_reflag D had ph ro σ path R]
    rfl

/-- **The conversion commutes with the choice of the flags**: the conversion of `D` with the
flags `had`, `ph` is the conversion of `D` with the flags of the flagged locations. -/
theorem conv_reflag {Out' Out'' : Type} (D : STower.Circuit Out') (had ph : D.L → Bool)
    (ro : (D.L → Bool) → Out'') (σ : D.Q → P) (path : D.Q → D.Q → List P) :
    conv (reflag D had ph ro) σ path = reflag (conv D σ path)
      (fun y => if y.val.2.1 then had y.val.1 else false)
      (fun y => if y.val.2.1 then ph y.val.1 else false)
      (fun r => ro fun l => r (mainLab D σ path l)) := by
  have hp := progOf_reflag D had ph ro σ path D.prog (fun _ h => h)
  unfold QLocal.conv reflag
  congr

/-- **The slices of a converted level are the conversions of the slices.** -/
theorem slice_convLevel (lv : Level A) (σ : lv.B.Q → P) (path : lv.B.Q → lv.B.Q → List P)
    (κ : A.C.L → Bool) : conv (lv.slice κ) σ path = (convLevel lv σ path).slice κ :=
  conv_reflag lv.B (lv.hadK κ) (lv.phK κ) (lv.roK κ) σ path

omit [Fintype P] [DecidableEq P] in
/-- Equal circuits have equal Born rules (with the faults moved along the equality). -/
theorem bornLaw_of_eq {Out' : Type} [DecidableEq Out'] {C C' : STower.Circuit Out'}
    (h : C = C') (F : C.L → Fault) (F' : C'.L → Fault) (hF : HEq F F') :
    C.bornLaw F = C'.bornLaw F' := by
  subst h
  cases hF
  rfl

omit [Fintype P] in
/-- The labels of the block of a location carry that location. -/
theorem fst_of_mem_rawBlock {Q L : Type} {σ : Q → P} {path : Q → Q → List P} {x : L × Op Q}
    {y : (L × Bool × ℕ) × Op P} (hy : y ∈ rawBlock σ path x) : y.1.1 = x.1 := by
  obtain ⟨z, -, rfl⟩ := List.mem_map.mp hy
  rfl

/-- **The converted program is sorted by owners** if the program is. -/
theorem pairwise_conv_prog (lv : Level A) (σ : lv.B.Q → P) (path : lv.B.Q → lv.B.Q → List P)
    (hs : lv.B.prog.Pairwise fun x y => A.rk (lv.own x.1) ≤ A.rk (lv.own y.1)) :
    (conv lv.B σ path).prog.Pairwise fun x y =>
      A.rk (lv.own x.1.val.1) ≤ A.rk (lv.own y.1.val.1) := by
  have h : (lv.B.prog.flatMap (rawBlock σ path)).Pairwise fun x y =>
      A.rk (lv.own x.1.1) ≤ A.rk (lv.own y.1.1) := by
    refine List.pairwise_flatMap.mpr ⟨fun x _ => ?_, ?_⟩
    · refine List.Pairwise.imp_of_mem (R := fun _ _ => True) (fun hy hy' _ => ?_)
        (List.pairwise_of_forall fun _ _ => trivial)
      rw [fst_of_mem_rawBlock hy, fst_of_mem_rawBlock hy']
    · refine hs.imp_of_mem fun {x x'} _ _ h y hy y' hy' => ?_
      rw [fst_of_mem_rawBlock hy, fst_of_mem_rawBlock hy']
      exact h
  rw [← map_progOf lv.B σ path lv.B.prog (fun _ h => h)] at h
  exact (List.pairwise_map (f := fun y : Lab lv.B σ path × Op P =>
    ((y.1 : lv.B.L × Bool × ℕ), y.2))).mp h

/-- **A converted good level is good.** -/
theorem good_conv {lv : Level A} (hg : Good A lv) {σ : lv.B.Q → P}
    {path : lv.B.Q → lv.B.Q → List P} (hs : SafeWalks σ path) : Good A (convLevel lv σ path) where
  prep κ := by
    have h := prepFirstH_conv (lv.slice κ) σ path hs (hg.prep κ)
    rw [slice_convLevel] at h
    exact h
  flags κ κ' s h := by
    obtain ⟨h1, h2⟩ := hg.flags κ κ' s.val.1 h
    refine ⟨?_, ?_⟩
    · change (if s.val.2.1 then lv.hadK κ s.val.1 else false) =
        (if s.val.2.1 then lv.hadK κ' s.val.1 else false)
      rw [h1]
    · change (if s.val.2.1 then lv.phK κ s.val.1 else false) =
        (if s.val.2.1 then lv.phK κ' s.val.1 else false)
      rw [h2]
  sorted := pairwise_conv_prog lv σ path hg.sorted
  ro κ κ' ρ ρ' i hκ hρ := hg.ro κ κ' _ _ i hκ fun t ht => hρ (mainLab lv.B σ path t) ht

variable [Fintype Out] [DecidableEq Out]

/-- **The converted level with record-dependent faults is the level with record-dependent faults
confined to the faulty blocks**: `QLocal.bornLaw_conv` on every slice. -/
theorem exists_conv_law (lv : Level A) (hg : Good A lv) {σ : lv.B.Q → P}
    {path : lv.B.Q → lv.B.Q → List P} (hs : SafeWalks σ path) (o₀ : P → Option lv.B.Q)
    (hWF : WF σ o₀) (hocc : OccOK σ o₀ lv.B.prog) {Φ : Finset (convLevel lv σ path).B.L}
    (G : (anoisy (convLevel lv σ path) (good_conv hg hs)).Real Φ) :
    ∃ G' : (A.C.L → Bool) → lv.B.L → Fault,
      (∀ κ l, l ∉ Φ.image (fun y => y.val.1) → G' κ l = 0) ∧
      ∀ κ, (lv.slice κ).bornLaw (G' κ) = ((convLevel lv σ path).slice κ).bornLaw (G.val κ) := by
  have hS : ∀ κ, ∃ G' : lv.B.L → Fault, (∀ l, l ∉ Φ.image (fun y => y.val.1) → G' l = 0) ∧
      (lv.slice κ).bornLaw G' = ((convLevel lv σ path).slice κ).bornLaw (G.val κ) := by
    intro κ
    obtain ⟨G', hG', h⟩ := bornLaw_conv (lv.slice κ) σ path hs o₀ hWF hocc (G.val κ)
    refine ⟨G', fun l hl => ?_,
      h.symm.trans (bornLaw_of_eq (slice_convLevel lv σ path κ) (G.val κ) (G.val κ) HEq.rfl)⟩
    by_contra hne
    obtain ⟨y, hy, hFy⟩ := hG' l hne
    by_cases hΦ : y ∈ Φ
    · exact hl (Finset.mem_image.mpr ⟨y, hΦ, hy⟩)
    · exact hFy (G.property.1 κ y hΦ)
  choose G' hG' hlaw using hS
  exact ⟨G', hG', hlaw⟩

/-- **The conversion of a level as a location refinement** of the record-dependent noisy
circuits: the parent of a location is the location whose block it belongs to. -/
noncomputable def convRef (lv : Level A) (hg : Good A lv) {σ : lv.B.Q → P}
    {path : lv.B.Q → lv.B.Q → List P} (hs : SafeWalks σ path) (o₀ : P → Option lv.B.Q)
    (hWF : WF σ o₀) (hocc : OccOK σ o₀ lv.B.prog) :
    LocationRefinement (anoisy (convLevel lv σ path) (good_conv hg hs)) (anoisy lv hg) where
  parent y := y.val.1
  sim {Φ} G := by
    obtain ⟨G', hG', hlaw⟩ := exists_conv_law lv hg hs o₀ hWF hocc G
    have he : lv.lawG G' = (convLevel lv σ path).lawG G.val := by
      funext x
      simp only [Level.lawG, hlaw]
    exact ⟨⟨G', hG', he ▸ G.property.2⟩, he⟩

/-- **The conversion keeps the ideal outcome distribution.** -/
theorem anoisy_convLevel_ideal (lv : Level A) (hg : Good A lv) {σ : lv.B.Q → P}
    {path : lv.B.Q → lv.B.Q → List P} (hs : SafeWalks σ path) (o₀ : P → Option lv.B.Q)
    (hWF : WF σ o₀) (hocc : OccOK σ o₀ lv.B.prog) :
    (anoisy (convLevel lv σ path) (good_conv hg hs)).ideal = (anoisy lv hg).ideal := by
  have h0 : ∀ κ l, l ∉ (∅ : Finset (convLevel lv σ path).B.L) →
      (fun _ _ => (0 : Fault) : (A.C.L → Bool) → (convLevel lv σ path).B.L → Fault) κ l = 0 :=
    fun _ _ _ => rfl
  have hp : IsProbDist ((convLevel lv σ path).lawG fun _ _ => 0) :=
    (anoisy (convLevel lv σ path) (good_conv hg hs)).isProbDist_ideal
  obtain ⟨r', hr'⟩ := (convRef lv hg hs o₀ hWF hocc).sim (Φ := ∅) ⟨fun _ _ => 0, h0, hp⟩
  rw [← (anoisy (convLevel lv σ path) (good_conv hg hs)).out_empty ⟨fun _ _ => 0, h0, hp⟩]
  exact hr'.symm.trans ((anoisy lv hg).out_eq_ideal r' (Finset.image_empty _))

end Conv

/-! ### One step of the local tower -/

section Step

/-- **`FT` of a level with its waits on unprepared qubits prepared**: the level `B_{k+1}'` whose
conversion to two lines is the next local level. -/
noncomputable def stepLevel (lv : Level A) : Level A where
  B := lv.next.B.fixC
  hadK := lv.next.hadK
  phK := lv.next.phK
  roK := lv.next.roK
  own := lv.next.own

theorem slice_stepLevel (lv : Level A) (κ : A.C.L → Bool) :
    (stepLevel lv).slice κ = (lv.next.slice κ).fixC :=
  rfl

/-- `FT(C')` with its waits prepared acts on prepared qubits, if `C` does. -/
theorem prepFirstS_ftY_of {Out' : Type} (C : STower.Circuit Out') (hC : PrepFirst ∅ C.prog) :
    PrepFirstS ∅ (ftY C).prog :=
  CSSTower.prepFirstS_fixC (sft C.fixC).toHCircuit.toCircuit
    (prepFirst_ftProg (CSSTower.prepFirstS_fixC C.toHCircuit.toCircuit hC))

theorem good_step {lv : Level A} (hg : Good A lv) : Good A (stepLevel lv) where
  prep κ := prepFirstH_of_prepFirstS (prepFirstS_ftY_of (lv.slice κ) (hg.prep κ).prepFirst)
  flags := hg.next.flags
  sorted := pairwise_fixP (P := lv.next.B.prog) (fun l => A.rk (lv.next.own l)) ∅ hg.next.sorted
  ro := hg.next.ro

/-- **Every location of `FT(C')` acts on the occupants of its reused sites** (from the empty
occupancy), if `FT(C')` acts on prepared qubits. -/
theorem occOK_ftY_of {Out' : Type} {N : ℕ} (C : STower.Circuit Out') (pos : C.Q → Fin N)
    (hpos : Function.Injective pos) (hP : PrepFirstS ∅ (ftY C).prog) :
    OccOK (stripσ (slot C pos)) (fun _ => none) (ftY C).prog := by
  refine occOK_none (own := ownF C.fixC.prog) (tag := tagS C.fixC.prog) (fun z z' hne h => ?_)
    hP ?_
  · have h' := congrArg (fun u : Fin (70 * N) × Bool => (u.1 : ℕ)) h
    exact slot_ownOK C.fixC.prog (pos := fun q => (pos q : ℕ))
      (fun _ _ e => hpos (Fin.ext e)) hne h'
  · change OwnOK _ _ ∅ none ((fixP ∅ (ftProg C.fixC.prog)).map fun y => (y.1, y.2.supp))
    rw [map_supp_fixP]
    exact ownOK_ftProg C.fixC.prog C.fixC.nodup

theorem occOK_stepLevel {N : ℕ} (lv : Level A) (hg : Good A lv) (pos : lv.B.Q → Fin N)
    (hpos : Function.Injective pos) :
    OccOK (stripσ (slot lv.B pos)) (fun _ => none) (stepLevel lv).B.prog :=
  occOK_ftY_of lv.B pos hpos
    (prepFirstS_ftY_of lv.B (hg.prep fun _ => false).prepFirst)

variable [Fintype Out] [DecidableEq Out]

/-- **The location refinement of a local step**: the conversion of `FT(B')` with its waits
prepared refines `FT(B)` (`QLocal.bornLaw_conv` and `STower.Circuit.bornLaw_fixC` on every
slice). -/
noncomputable def stepRef {N : ℕ} (lv : Level A) (hg : Good A lv) (pos : lv.B.Q → Fin N)
    (hpos : Function.Injective pos) :
    LocationRefinement
      (anoisy (convLevel (stepLevel lv) (stripσ (slot lv.B pos)) (stripW (slot lv.B pos)))
        (good_conv (good_step hg) (safeWalks_strip _)))
      (anoisy lv.next hg.next) where
  parent y := y.val.1
  sim {Φ} G := by
    obtain ⟨G', hG', hlaw⟩ := exists_conv_law (stepLevel lv) (good_step hg) (safeWalks_strip _) _
      (wf_none _) (occOK_stepLevel lv hg pos hpos) G
    have hlaw' : ∀ κ, (lv.next.slice κ).bornLaw (G' κ) =
        ((convLevel (stepLevel lv) (stripσ (slot lv.B pos))
          (stripW (slot lv.B pos))).slice κ).bornLaw (G.val κ) := by
      intro κ
      exact (Circuit.bornLaw_fixC (lv.next.slice κ) (hg.next.prep κ) (G' κ)).symm.trans (hlaw κ)
    have he : lv.next.lawG G' = (convLevel (stepLevel lv) (stripσ (slot lv.B pos))
        (stripW (slot lv.B pos))).lawG G.val := by
      funext x
      simp only [Level.lawG, hlaw']
    exact ⟨⟨G', hG', he ▸ G.property.2⟩, he⟩

/-- **The blocks of a local step have at most `7 (70 r + 70) + 1` locations** if the level has
range `r`. -/
theorem card_fiber_stepRef_le {N : ℕ} (lv : Level A) (hg : Good A lv) (pos : lv.B.Q → Fin N)
    (hpos : Function.Injective pos) {r : ℕ} (hr : RangeOK pos lv.B.prog r)
    (L : lv.next.B.L) : #((stepRef lv hg pos hpos).fiber L) ≤ blockA r :=
  card_fiber_refinement_le (stepLevel lv).B (stripσ (slot lv.B pos)) (stripW (slot lv.B pos))
    (safeWalks_strip _) _ (wf_none _) (occOK_stepLevel lv hg pos hpos)
    (length_blockOps_ftY lv.B pos hr) L

end Step

/-! ### The local tower -/

section Tower

variable (A) in
/-- **A level of `ATower` with its qubits on distinct sites of a line.** -/
structure APlaced where
  /-- The level. -/
  lv : Level A
  /-- The level is good. -/
  good : Good A lv
  /-- The number of sites. -/
  N : ℕ
  /-- The site of a qubit. -/
  pos : lv.B.Q → Fin N
  /-- Distinct qubits have distinct sites. -/
  inj : Function.Injective pos

/-- **One level of the local tower with feed-forward**: `FT(B')` of the level with the gates of
the level as transversal gates, its waits prepared, on reused sites (`QLocal.slot`), converted to
two lines; its sites are numbered by `stripPos`. -/
noncomputable def APlaced.step (X : APlaced A) : APlaced A where
  lv := convLevel (stepLevel X.lv) (stripσ (slot X.lv.B X.pos)) (stripW (slot X.lv.B X.pos))
  good := good_conv (good_step X.good) (safeWalks_strip _)
  N := 2 * (70 * X.N)
  pos := stripPos (70 * X.N)
  inj := (stripPos (70 * X.N)).injective

/-- **The local tower of a circuit with feed-forward** (Gottesman, Sections 15.2.2–15.2.3). -/
noncomputable def atower (X : APlaced A) : ℕ → APlaced A
  | 0 => X
  | k + 1 => (atower X k).step

/-- **Every level `k ≥ 1` has range at most `2`**, every level at most `max r₀ 2`. -/
theorem rangeOK_atower (X : APlaced A) {r₀ : ℕ} (h0 : RangeOK X.pos X.lv.B.prog r₀) (k : ℕ) :
    RangeOK (atower X k).pos (atower X k).lv.B.prog (max r₀ 2) := by
  cases k with
  | zero => exact fun x hx u hu v hv => (h0 x hx u hu v hv).trans (le_max_left _ _)
  | succ k =>
    exact fun x hx u hu v hv => (rangeOK_conv_strip (stepLevel (atower X k).lv).B
      (slot (atower X k).lv.B (atower X k).pos) x hx u hu v hv).trans (le_max_right _ _)

/-- **Every two-qubit location of every level `k ≥ 1` acts on nearest neighbours of two
lines.** -/
theorem isNN_atower (X : APlaced A) (k : ℕ) :
    ∀ x ∈ (atower X (k + 1)).lv.B.prog, ∀ u v h, x.2 = .cnot u v h →
      StripNN (N := 70 * (atower X k).N) u v :=
  isNN_conv _ _

variable [Fintype Out] [DecidableEq Out]

/-- The level reduction from the level `k + 1` of the local tower to the level `k`: the level
reduction of `ATower` refined by the local step. -/
noncomputable def aRed (X : APlaced A) (k : ℕ) :
    LevelReduction (anoisy (atower X (k + 1)).lv (atower X (k + 1)).good)
      (anoisy (atower X k).lv (atower X k).good) :=
  (levelReductionA (atower X k).lv (atower X k).good).refine
    (stepRef (atower X k).lv (atower X k).good (atower X k).pos (atower X k).inj)

variable {I : Type} [Fintype I]

/-- **The local threshold theorem for Clifford circuits with feed-forward** (Gottesman,
Sections 15.2.2–15.2.3 with Section 13.2). Let `X` be a good level of `ATower` placed on distinct
sites of a line with range at most `r₀`, and `p ≤ p_loc = 1 / (C(810, 2) A²)`,
`A = 7 (70 max r₀ 2 + 70) + 1`. Under every adversarial local stochastic Pauli noise of rate at
most `p` on the level `l` of the local tower (fault patterns that may depend on the logical
record), the outcome distribution is within `T p_loc (p / p_loc) ^ (2 ^ l)` of the ideal one of
`X` (`T` locations). No level reduction is assumed. -/
theorem atower_statDist_le (X : APlaced A) {r₀ : ℕ} (h0 : RangeOK X.pos X.lv.B.prog r₀) {p : ℝ}
    (hp0 : 0 ≤ p) (hp : p ≤ thresholdRate (localConst r₀) 1) (l : ℕ)
    (ν : AdvNoise (anoisy (atower X l).lv (atower X l).good) I) (hν : ∀ L, ν.rate L ≤ p) :
    totalVariationDistance ν.out (anoisy X.lv X.good).ideal ≤ Fintype.card X.lv.B.L *
      (thresholdRate (localConst r₀) 1 * (p / thresholdRate (localConst r₀) 1) ^ (2 ^ l)) := by
  have h := tvDist_le_thresholdRate_pow (Loc := fun k => (atower X k).lv.B.L)
    (fun k => anoisy (atower X k).lv (atower X k).good) (localConst_pos r₀) one_ne_zero hp0 hp
    (fun k q hq _ => (aRed X k).levelReduces fun L => ?_) l ν hν
  · simp only [Nat.reduceAdd] at h
    exact h
  · calc (aRed X k).enumerator L q
        ≤ (levelReductionA (atower X k).lv (atower X k).good).enumerator L
          (blockA (max r₀ 2) * q) :=
          LocationRefinement.enumerator_refine_le _ _
            (card_fiber_stepRef_le _ _ _ _ (rangeOK_atower X h0 k)) hq L
      _ ≤ (810 : ℕ).choose (1 + 1) * (blockA (max r₀ 2) * q) ^ (1 + 1) :=
          (levelReductionA (atower X k).lv (atower X k).good).enumerator_le_choose_mul
            (E := (wir (atower X k).lv.B.fixC.nodup).exRec (Le := Bool × HLoc)
              (Lg := fun _ => HLoc) L fun _ => false) subset_rfl
            (card_exRec_le (atower X k).lv.B.fixC.toHCircuit.toCircuit L _) (by positivity)
      _ = localConst r₀ * q ^ (1 + 1) := by unfold localConst; ring

/-- **The local threshold with feed-forward, physical form**: the fault pattern `F i` with
probability `w i` (`ν`, adversarial local stochastic of rate at most `p ≤ p_loc`), the controller
decoding the logical record in time order and applying the gates chosen on it. -/
theorem atower_physLaw_statDist_le (X : APlaced A) {r₀ : ℕ} (h0 : RangeOK X.pos X.lv.B.prog r₀)
    {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ thresholdRate (localConst r₀) 1) (l : ℕ)
    (ν : AdvNoise (snoisy (atower X l).lv.B) I) (hν : ∀ L, ν.rate L ≤ p) :
    totalVariationDistance (fun x => ∑ i, ν.w i * (atower X l).lv.physLaw (ν.real i).val x)
        (anoisy X.lv X.good).ideal ≤ Fintype.card X.lv.B.L *
      (thresholdRate (localConst r₀) 1 * (p / thresholdRate (localConst r₀) 1) ^ (2 ^ l)) := by
  have hg := (atower X l).good
  let ν' : AdvNoise (anoisy (atower X l).lv hg) I :=
    { w := ν.w
      w_nonneg := ν.w_nonneg
      w_sum := ν.w_sum
      path := ν.path
      real := fun i => ⟨fun _ => (ν.real i).val, fun _ => (ν.real i).property, by
        rw [Level.lawG_const hg]; exact Level.isProbDist_physLaw hg _⟩
      rate := ν.rate
      sum_superset_le := ν.sum_superset_le }
  have h := atower_statDist_le X h0 hp0 hp l ν' hν
  convert h using 2
  funext x
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [anoisy_out_const (atower X l).lv hg (ν'.real i) (ν.real i).val rfl]

end Tower

/-! ### Any circuit with feed-forward, laid out on two lines -/

section Localize

variable {N : ℕ}

variable (A) in
/-- **A circuit with feed-forward laid out on two lines** as the logical level of the local
tower: the qubit `q` on the site `pos q` of the bottom line, the walks of its `CNOT`s on the top
line. -/
noncomputable def localized (pos : A.C.Q → Fin N) : APlaced A where
  lv := convLevel (level0 A) (stripσ pos) (stripW pos)
  good := good_conv good_level0 (safeWalks_strip pos)
  N := 2 * N
  pos := stripPos N
  inj := (stripPos N).injective

theorem rangeOK_localized (pos : A.C.Q → Fin N) :
    RangeOK (localized A pos).pos (localized A pos).lv.B.prog 2 :=
  rangeOK_conv_strip (level0 A).B pos

/-- The logical level on two lines acts with nearest-neighbour `CNOT`s. -/
theorem isNN_localized (pos : A.C.Q → Fin N) :
    ∀ x ∈ (localized A pos).lv.B.prog, ∀ u v h, x.2 = .cnot u v h → StripNN (N := N) u v :=
  isNN_conv _ _

variable [Fintype Out] [DecidableEq Out]

/-- **The layout on two lines keeps the ideal outcome distribution**: it is the adaptive Born law
of the circuit. -/
theorem localized_ideal (pos : A.C.Q → Fin N) (hpos : Function.Injective pos) :
    (anoisy (localized A pos).lv (localized A pos).good).ideal = A.bornLaw := by
  rw [← anoisy_level_zero_ideal]
  exact anoisy_convLevel_ideal (level0 A) good_level0 (safeWalks_strip pos) _ (wf_occInj _)
    (occOK_inj (stripσ_injective hpos) _ _ (occInj_apply (stripσ_injective hpos)))

variable {I : Type} [Fintype I]

/-- **The local threshold for every Clifford circuit with feed-forward, explicit bound**
(Gottesman, Sections 13.2 and 15.2.2–15.2.3): lay the circuit out on two lines, its qubits
anywhere on the line (`pos` injective), and build the local tower. Under every adversarial local
stochastic Pauli noise of rate `p ≤ p_loc = 1 / 708971684445` on the level `l`, the physical
outcome distribution (the controller decoding in time order and applying the gates chosen on the
decoded record) is within `T p_loc (p / p_loc)^(2^l)` of the adaptive Born law of the circuit,
`T` the number of locations of the circuit on two lines. Every `CNOT` of every level acts on
nearest neighbours of two lines (`isNN_localized`, `isNN_atower`). -/
theorem localize_adaptive_statDist_le (pos : A.C.Q → Fin N) (hpos : Function.Injective pos)
    {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / 708971684445) (l : ℕ)
    (ν : AdvNoise (snoisy (atower (localized A pos) l).lv.B) I) (hν : ∀ L, ν.rate L ≤ p) :
    totalVariationDistance (fun x => ∑ i, ν.w i * (atower (localized A pos) l).lv.physLaw (ν.real
        i).val x)
        A.bornLaw ≤ Fintype.card (localized A pos).lv.B.L *
      (1 / 708971684445 * (p / (1 / 708971684445)) ^ (2 ^ l)) := by
  have h := atower_physLaw_statDist_le (localized A pos) (rangeOK_localized pos) hp0
    (by rwa [thresholdRate_localConst_two]) l ν hν
  rwa [thresholdRate_localConst_two, localized_ideal pos hpos] at h

/-- **The local threshold `p_loc` for circuits with feed-forward**: every rate
`p < 1 / 708971684445` is tolerated by the local tower. -/
theorem localize_adaptive_toleratesRate (pos : A.C.Q → Fin N) (hpos : Function.Injective pos)
    {p : ℝ} (hp0 : 0 ≤ p) (hp : p < 1 / 708971684445) :
    ∀ ε : ℝ, 0 < ε → ∃ l₀ : ℕ, ∀ l, l₀ ≤ l →
      ∀ ν : AdvNoise (anoisy (atower (localized A pos) l).lv (atower (localized A pos) l).good) I,
        (∀ L, ν.rate L ≤ p) → totalVariationDistance ν.out A.bornLaw ≤ ε := by
  set θ : ℝ := 1 / 708971684445 with hθ
  have hθ0 : 0 < θ := by norm_num [hθ]
  have hq : p / θ < 1 := (div_lt_one hθ0).mpr hp
  have hq0 : 0 ≤ p / θ := div_nonneg hp0 hθ0.le
  set T : ℝ := (Fintype.card (localized A pos).lv.B.L : ℝ)
  have hT : (0 : ℝ) ≤ T * θ := by positivity
  intro ε hε
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hε (by positivity : (0 : ℝ) < T * θ + 1)) hq
  refine ⟨n, fun l hl ν hν => ?_⟩
  have h := atower_statDist_le (localized A pos) (rangeOK_localized pos) hp0
    (by rw [thresholdRate_localConst_two]; exact hp.le) l ν hν
  rw [thresholdRate_localConst_two, localized_ideal pos hpos] at h
  refine h.trans ?_
  have h1 : (p / θ) ^ (2 ^ l) ≤ (p / θ) ^ n :=
    pow_le_pow_of_le_one hq0 hq.le ((Nat.lt_two_pow_self).le.trans' hl |>.trans le_rfl)
  calc T * (θ * (p / θ) ^ (2 ^ l)) = (T * θ) * (p / θ) ^ (2 ^ l) := by ring
    _ ≤ (T * θ + 1) * (ε / (T * θ + 1)) := by
      gcongr
      · linarith
      · exact h1.trans hn.le
    _ = ε := by field_simp

end Localize

/-! ### A concrete circuit (non-vacuity) -/

/-- **The feed-forward circuit under the local tower** (non-vacuity): `ATower.ffZ` (a Bell pair,
one half measured, `Z` on the other controlled by the outcome, `X` measurement), whose outcome is
`0` only thanks to its feed-forward, laid out on two lines, outputs `0` with probability tending
to `1` at the rate `10⁻¹²`, the controller decoding in time order. -/
theorem ffZ_localize :
    ∀ ε : ℝ, 0 < ε → ∃ l₀ : ℕ, ∀ l, l₀ ≤ l →
      ∀ ν : AdvNoise (anoisy (atower (localized ffZ id) l).lv
        (atower (localized ffZ id) l).good) Unit,
        (∀ L, ν.rate L ≤ 1 / 10 ^ 12) →
        totalVariationDistance ν.out (fun b : Bool => if b then (0 : ℝ) else 1) ≤ ε := by
  have h := localize_adaptive_toleratesRate (A := ffZ) (I := Unit) (N := 2) id
    Function.injective_id (p := 1 / 10 ^ 12) (by norm_num) (by norm_num)
  rwa [ffZ_bornLaw] at h

end ULocal
