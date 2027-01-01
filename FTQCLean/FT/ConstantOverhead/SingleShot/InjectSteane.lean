/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverhead.SingleShot.Inject
import FTQCLean.FT.ConstantOverhead.SingleShot.JointNoise
import FTQCLean.FT.Tower.Codes.Steane.WaitTower

/-!
# The single-shot engine with ancillas from towers under one noise law

Gottesman's Main Theorem (`arXiv:1310.2984v3`, Theorem `thm:main`, lines 139–154) assumes one
adversarial local stochastic noise model on the whole simulating circuit, the circuits that
prepare the ancillas of the teleported gates included (Section 6, lines 441–502). Here the
memory is the single-shot extraction circuit of
`FTQCLean/FT/ConstantOverhead/HGP/Teleportation/Teleport.lean` (any composite failure bound
`SingleShotCirc.CompositeFailBound`, such as `SingleShotCSS.TeleMeasBound.compositeFailBound`), and
the ancilla pairs are delivered by a family of towers `Z k` (`FTQCLean.Tower.PairTower`) of a given
quality (`FTQCLean.Tower.PairTower.Quality`), such as Steane towers (`Steane.steanePT_quality`; FGL
`arXiv:1808.03821`, Lemma 5). The faults of all locations, engine and towers, have one law `w`,
local stochastic of rate `p`; the adversary chooses the error vectors of the engine and the Pauli
faults of the towers with a kernel `κ` that may see the fault path and the ideal records of the
towers (`ConstantOverheadJointNoise.jointWeightRec`).

The unencoded ancilla error of tower `k`, read as a pair of Pauli errors, is supported in its
bad region modulo the pair subspace `Sp k` outside a tower failure event. Its representative in
the region (`CircuitMemory.supportedRep`) is placed on the elementary locations of the engine by
`plX` (its `X` part, on the sector of `X` errors, checked by `hgpHX`) and `plZ` (its `Z` part).
The faulty engine locations and the placed regions are jointly local stochastic
(`ConstantOverheadJointNoise.isLocalStochasticSet_jointInj`), so the engine bound applies to the
run with any injected errors supported in the placed regions
(`SingleShotCirc.CompositeFailBound.inject`); the bad event is the existence of such errors, and
of engine error vectors supported on the fault path, on which the engine fails, so one event
serves the representatives of every family of subspaces and every choice of the engine errors.

## Main definitions

* `SingleShotCirc.towerCircs`: the circuits of a family of towers.
* `SingleShotCirc.pairTowerAnc`, `SingleShotCirc.pairTowerReg`: the unencoded ancilla error of a
  tower and its bad region on a sample of the joint noise.
* `SingleShotCirc.steaneTowers`, `SingleShotCirc.towerAnc`, `SingleShotCirc.towerReg`: the same
  for the family of Steane towers `k ↦ steanePT (X k) (n k)` (abbreviations).
* `SingleShotCirc.injSteaneThreshold`: the threshold, `min pairThreshold (r ^ V / badConst)` with
  `r = min 1 (p_e / 2 ^ V)`, for an engine bound at rate `p_e` and placements of degree `V`.

## Main statements

* `SingleShotCirc.injSteaneThreshold_pos`: the threshold is positive for `p_e > 0`.
* `SingleShotCirc.CompositeFailBound.sum_exists_engine_fail_le`: below the thresholds of the
  towers and of the spread, the samples on which some tower fails, or some engine error vectors
  supported on the fault path together with some injected errors in the placed bad regions make
  the engine fail, weigh at most `ε + ∑ k, φ k p`.
* `SingleShotCirc.CompositeFailBound.inject_towers`: the same event for the engine error vectors
  of the sample; outside the tower failure event every injected representative differs from the
  ancilla error by an element of `Sp k`.
* `SingleShotCirc.CompositeFailBound.inject_steane`: **the engine with Steane-tower ancillas
  under one noise law**, with failure probability at most
  `ε + ∑ k, |X k| p r(p) ^ (2 ^ (n k) - 1)`, `r` the contraction ratio of the Steane tower.

**Scope restriction (frame level; representative modulo `Sp`; Pauli tower faults):** the
injected errors are the representatives of the tower residuals modulo the subspaces `Sp k`;
that a difference in `Sp k` does not change the outcome law is a statement about states, not
proved here (`docs/paper-gaps/gottesman_unencoding.tex`). The faults of the tower locations
are Pauli operators. The engine bound itself carries the restrictions of
`FTQCLean/FT/ConstantOverhead/HGP/Teleportation/Teleport.lean`; the placements `plX`, `plZ` (which
elementary locations receive the ancilla pairs) are data, not derived from a teleportation circuit.
-/

open Finset SmallSetFlip CircuitMemory ConstantOverheadCircuit ConstantOverheadJointNoise
  FTQCLean.Tower FTQCLean.Tower.Steane

namespace SingleShotCirc

/-! ### The threshold -/

/-- **The threshold of the engine with Steane-tower ancillas**, for an engine bound at rate
`pe` and placements putting at most `V` tower qubits on an elementary location. With
`r = min 1 (pe / 2 ^ V)` it is the smaller of the threshold `pairThreshold` of the towers of a
menu (below it the Steane tower contracts, `towerRatio p ≤ 1/2`; Gottesman `1310.2984v3`,
Theorem 10.4 at `t = 1`) and `r ^ V / badConst`, at which the regions of the unencoding gadgets
(enumerators at most `badConst p`) spread to rate `2 ^ V r ≤ pe`. -/
noncomputable def injSteaneThreshold (pe : ℝ) (V : ℕ) : ℝ :=
  min pairThreshold (min 1 (pe / 2 ^ V) ^ V / badConst)

/-- The threshold is positive. -/
theorem injSteaneThreshold_pos {pe : ℝ} (hpe : 0 < pe) (V : ℕ) : 0 < injSteaneThreshold pe V := by
  have : 0 < min 1 (pe / 2 ^ V) := lt_min one_pos (by positivity)
  exact lt_min pairThreshold_pos (div_pos (pow_pos this V) (Nat.cast_pos.2 badConst_pos))

/-- Below the threshold the regions of the unencoding gadgets are within `r ^ V`. -/
theorem badConst_mul_le_of_le_injSteaneThreshold {pe p : ℝ} {V : ℕ}
    (hp : p ≤ injSteaneThreshold pe V) : badConst * p ≤ min 1 (pe / 2 ^ V) ^ V := by
  have h := hp.trans (min_le_right _ _)
  rw [le_div_iff₀ (Nat.cast_pos.2 badConst_pos)] at h
  linarith

/-- The spread rate `2 ^ V r` is at most the rate `pe` of the engine bound. -/
theorem two_pow_mul_min_le (pe : ℝ) (V : ℕ) : 2 ^ V * min 1 (pe / 2 ^ V) ≤ pe := by
  have h2 : (0 : ℝ) < 2 ^ V := by positivity
  calc 2 ^ V * min 1 (pe / 2 ^ V) ≤ 2 ^ V * (pe / 2 ^ V) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) h2.le
    _ = pe := by field_simp

/-! ### The towers on the joint sample -/

section Towers

variable {Out P : Type} [Fintype P] [DecidableEq P] {N : ℕ}

/-- **The circuits of a family of towers** delivering ancilla pairs. -/
abbrev towerCircs (Z : Fin N → PairTower Out P) : Fin N → Circ Out :=
  fun k => (Z k).out.circ

/-- **The circuits of the Steane towers** preparing the ancilla pairs `X k` at the levels
`n k`: the circuits of the family `k ↦ steanePT (X k) (n k)`. -/
noncomputable abbrev steaneTowers (X : Fin N → OutCirc Out (P ⊕ P)) (n : Fin N → ℕ) :
    Fin N → Circ Out :=
  towerCircs fun k => steanePT (X k) (n k)

variable {α C : Type*} [DecidableEq α]

/-- **The unencoded ancilla error of the tower `k`** of a family of towers on a sample of the
joint noise: the residual of the tower for its fault path, the adversary's Pauli faults on it and
its ideal records, read as a pair of Pauli errors. -/
noncomputable def pairTowerAnc (Z : Fin N → PairTower Out P)
    (ω : JointSampleOf (towerCircs Z) α C) (k : Fin N) : (P ⊕ P) ⊕ (P ⊕ P) → F2 :=
  pairSymp ((Z k).res (towerFault ω.1.1 ω.1.2.2 k) (ω.2 k))

/-- **The bad region of the tower `k`** of a family of towers on a sample of the joint noise: the
output qubits of its unencoding gadget that meet a faulty bad set of its fault path. -/
noncomputable def pairTowerReg (Z : Fin N → PairTower Out P)
    (ω : JointSampleOf (towerCircs Z) α C) (k : Fin N) : Finset (P ⊕ P) :=
  (Z k).gadget.region (towerPath ω.1.1 k)

omit [Fintype P] [DecidableEq P] [DecidableEq α] in
/-- The unencoded ancilla error of a tower does not change when the locations of the circuit
are relabelled. -/
@[simp] theorem pairTowerAnc_mapLoc {α' : Type*} (Z : Fin N → PairTower Out P)
    (j : α ↪ α') (ω : JointSampleOf (towerCircs Z) α C) (k : Fin N) :
    pairTowerAnc Z (ω.mapLoc j) k = pairTowerAnc Z ω k := by
  simp only [pairTowerAnc, JointSampleOf.mapLoc, towerFault_map_jointLocMap]

omit [DecidableEq P] [DecidableEq α] in
/-- The bad region of a tower does not change when the locations of the circuit are
relabelled. -/
@[simp] theorem pairTowerReg_mapLoc {α' : Type*} (Z : Fin N → PairTower Out P)
    (j : α ↪ α') (ω : JointSampleOf (towerCircs Z) α C) (k : Fin N) :
    pairTowerReg Z (ω.mapLoc j) k = pairTowerReg Z ω k := by
  simp only [pairTowerReg, JointSampleOf.mapLoc, towerPath_map_jointLocMap]

/-- **The unencoded ancilla error of the Steane tower `k`** on a sample of the joint noise:
`pairTowerAnc` of the family `k ↦ steanePT (X k) (n k)`. -/
noncomputable abbrev towerAnc (X : Fin N → OutCirc Out (P ⊕ P)) (n : Fin N → ℕ)
    (ω : JointSampleOf (steaneTowers X n) α C) (k : Fin N) : (P ⊕ P) ⊕ (P ⊕ P) → F2 :=
  pairTowerAnc (fun k => steanePT (X k) (n k)) ω k

/-- **The bad region of the Steane tower `k`** on a sample of the joint noise: `pairTowerReg` of
the family `k ↦ steanePT (X k) (n k)`. -/
noncomputable abbrev towerReg (X : Fin N → OutCirc Out (P ⊕ P)) (n : Fin N → ℕ)
    (ω : JointSampleOf (steaneTowers X n) α C) (k : Fin N) : Finset (P ⊕ P) :=
  pairTowerReg (fun k => steanePT (X k) (n k)) ω k

end Towers

/-! ### The engine with injected ancillas -/

section Inject

variable {β Q C C' : Type} [DecidableEq β] [DecidableEq Q] [DecidableEq C] [DecidableEq C']
  [Fintype β] [Fintype Q] [Fintype C] [Fintype C'] {S T : ℕ}

omit [Fintype β] [Fintype Q] [Fintype C] in
/-- A flip of a restricted vector plus a vector supported in `J` lies in the restriction set or
in `J`. -/
theorem mem_of_restrictTo_add_ne_zero {Φ J : Finset (ExtLoc (β × Q) (β × C) S T)}
    {x y : ExtLoc (β × Q) (β × C) S T → F2} (hy : ∀ e, y e ≠ 0 → e ∈ J)
    {e : ExtLoc (β × Q) (β × C) S T} (h : (restrictTo Φ x + y) e ≠ 0) : e ∈ Φ ∪ J := by
  rw [Pi.add_apply] at h
  by_cases hr : restrictTo Φ x e = 0
  · rw [hr, zero_add] at h
    exact mem_union_right _ (hy e h)
  · refine mem_union_left _ ?_
    unfold restrictTo at hr
    by_contra hm
    exact hr (by simp [hm])

omit [DecidableEq C] [DecidableEq C'] [Fintype β] [Fintype Q] [Fintype C] [Fintype C'] in
/-- A read-out flip lies at a faulty read-out location. -/
theorem mem_of_readFlip_ne_zero {Λ : Type*} [DecidableEq Λ] {ω : Finset (Λ ⊕ RLoc β Q T)}
    {y : RLoc β Q T → F2} {r : RLoc β Q T} (h : readFlip ω y r ≠ 0) : Sum.inr r ∈ ω := by
  unfold readFlip at h
  by_contra hm
  exact h (by simp [hm])

-- The location spaces are nested sums of products.
set_option synthInstance.maxSize 4096 in
open Classical in
/-- **The engine with ancillas from towers fails for some engine errors with small probability**
(Gottesman `arXiv:1310.2984v3`, Theorem `thm:main`, Section 2, lines 95–125, and Section 6,
lines 441–502; Fawzi–Grospellier–Leverrier `arXiv:1808.03821`, Lemma 5 and Theorem 1). Let
`CompositeFailBound Fail s (K' + 1) pe ε` hold with `1 ≤ s` (for instance
`SingleShotCSS.TeleMeasBound.compositeFailBound`), and fix a physical circuit `Λ` with spreads
`effX`, `effZ` of sizes at most `s` and multiplicities at most `K'`. Let the ancilla pairs be
delivered by towers `Z k` of quality `Sp k`, `fail k`, `θ`, `c`, `φ k`
(`FTQCLean.Tower.PairTower.Quality`) and placed on the elementary locations of the two sectors by
`plX`, `plZ`, at most `V ≥ 2` tower qubits on any elementary location. Let the fault path of
**all** locations (engine, read-out and towers) have a law `w` local stochastic of rate `p`, with
`0 ≤ p ≤ θ`, `1 ≤ c` and `c p ≤ r ^ V` for `r = min 1 (pe / 2 ^ V)`, and let the adversary choose
a value in `Ch` and the Pauli faults of the towers with a kernel `κ` that sees the fault path and
the ideal records of the towers. Then the samples on which some tower fails (its ancilla error is
not supported in its bad region modulo `Sp k`), or on which some error vectors `x` of the two
sectors, restricted to the spread of the fault path and to its faulty read-out locations,
together with some injected errors `uX`, `uZ` supported in the images of the bad regions under
the placements (`towerInjReg`), make the engine fail, weigh at most `ε + ∑ k, φ k p`.

The event does not involve the value in `Ch`, so it bounds the failure for engine errors that
are any function of the sample, the ideal records of the towers included.

**Scope restriction (representative modulo `Sp`):** see the module docstring. -/
theorem CompositeFailBound.sum_exists_engine_fail_le
    {Fail : SectorErr β Q C S T → SectorErr β Q C' S T → Prop}
    [∀ a b, Decidable (Fail a b)] {s K' : ℕ} {pe ε : ℝ}
    (h : CompositeFailBound Fail s (K' + 1) pe ε) (hs : 1 ≤ s)
    {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (effX : Λ → Finset (ExtLoc (β × Q) (β × C) S T))
    (effZ : Λ → Finset (ExtLoc (β × Q) (β × C') S T))
    (hsX : ∀ l, #(effX l) ≤ s) (hsZ : ∀ l, #(effZ l) ≤ s)
    (hKX : ∀ e, #(univ.filter fun l : Λ => e ∈ effX l) ≤ K')
    (hKZ : ∀ e, #(univ.filter fun l : Λ => e ∈ effZ l) ≤ K')
    {Out P : Type} [Fintype P] {N : ℕ} {Z : Fin N → PairTower Out P}
    {Sp : Fin N → Submodule F2 ((P ⊕ P) ⊕ (P ⊕ P) → F2)}
    {fail : ∀ k, Finset (Z k).out.circ.Loc → Prop} [∀ k, DecidablePred (fail k)]
    {θ c : ℝ} {φ : Fin N → ℝ → ℝ} (hQ : ∀ k, (Z k).Quality (Sp k) (fail k) θ c (φ k))
    {Ch : Type} [Fintype Ch]
    {w : Finset (JointLoc (towerCircs Z) (Λ ⊕ RLoc β Q T)) → ℝ} {p : ℝ}
    (hw : IsLocalStochastic w fun _ => p) (hp : 0 ≤ p) (hθ : p ≤ θ)
    {κ : Finset (JointLoc (towerCircs Z) (Λ ⊕ RLoc β Q T)) → TowerRec (towerCircs Z) →
      Ch × TowerChoice (towerCircs Z) → ℝ}
    (hκ0 : ∀ Ψ r x, 0 ≤ κ Ψ r x) (hκ1 : ∀ Ψ r, ∑ x, κ Ψ r x = 1)
    (plX : Fin N → P ⊕ P → ExtLoc (β × Q) (β × C) S T)
    (plZ : Fin N → P ⊕ P → ExtLoc (β × Q) (β × C') S T) {V : ℕ} (hV : 2 ≤ V)
    (hVX : ∀ e, #(univ.filter fun ko : Σ _ : Fin N, P ⊕ P => plX ko.1 ko.2 = e) ≤ V)
    (hVZ : ∀ e, #(univ.filter fun ko : Σ _ : Fin N, P ⊕ P => plZ ko.1 ko.2 = e) ≤ V)
    (hpe : 0 ≤ pe) (hc : 1 ≤ c) (hcV : c * p ≤ min 1 (pe / 2 ^ V) ^ V) :
    ∑ ω : JointSampleOf (towerCircs Z) (Λ ⊕ RLoc β Q T) Ch with
        ((∃ k, ¬ IsSupportedMod (Sp k) (pairTowerAnc Z ω k) (pairRegion (pairTowerReg Z ω k))) ∨
          ∃ x : SectorErr β Q C S T × SectorErr β Q C' S T, ∃ uX uZ,
            (∀ e, uX e ≠ 0 → e ∈ towerInjReg plX (pairTowerReg Z ω)) ∧
            (∀ e, uZ e ≠ 0 → e ∈ towerInjReg plZ (pairTowerReg Z ω)) ∧
            Fail (restrictTo (ω.1.1.toLeft.toLeft.biUnion effX) x.1.1 + uX,
                readFlip ω.1.1.toLeft x.1.2)
              (restrictTo (ω.1.1.toLeft.toLeft.biUnion effZ) x.2.1 + uZ,
                readFlip ω.1.1.toLeft x.2.2)),
        jointWeightRec w κ ω ≤ ε + ∑ k, φ k p := by
  have hr0 : 0 ≤ min 1 (pe / 2 ^ V) := le_min zero_le_one (by positivity)
  have hr1 : min 1 (pe / 2 ^ V) ≤ 1 := min_le_left _ _
  have hμ0 : ∀ ω : JointSampleOf (towerCircs Z) (Λ ⊕ RLoc β Q T) Ch,
      0 ≤ jointWeightRec w κ ω :=
    jointWeightRec_nonneg hw hκ0
  have hμ1 : ∑ ω : JointSampleOf (towerCircs Z) (Λ ⊕ RLoc β Q T) Ch,
      jointWeightRec w κ ω = 1 :=
    sum_jointWeightRec hw hκ1
  -- the towers: outside their failure events, on records of positive probability, the ancilla
  -- error is supported in the bad region
  have hle : ∀ (μ : JointSampleOf (towerCircs Z) (Λ ⊕ RLoc β Q T) Ch → ℝ), (∀ ω, 0 ≤ μ ω) →
      ∀ (A B : JointSampleOf (towerCircs Z) (Λ ⊕ RLoc β Q T) Ch → Prop)
      [DecidablePred A] [DecidablePred B], (∀ ω, A ω → μ ω ≠ 0 → B ω) →
      ∑ ω with A ω, μ ω ≤ ∑ ω with B ω, μ ω := by
    intro μ hμ A B _ _ hAB
    rw [sum_filter, sum_filter]
    refine sum_le_sum fun ω _ => ?_
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact (not_not.1 fun hne => h2 (hAB ω h1 hne)).le
    · exact hμ ω
    · exact le_rfl
  have htow : ∀ k, ∑ ω : JointSampleOf (towerCircs Z) (Λ ⊕ RLoc β Q T) Ch with
      ¬ IsSupportedMod (Sp k) (pairTowerAnc Z ω k) (pairRegion (pairTowerReg Z ω k)),
      jointWeightRec w κ ω ≤ φ k p := fun k =>
    le_trans (hle _ hμ0 _ _ fun ω hA hne => by
        by_contra hf
        refine hA (isSupportedMod_pairSymp ((hQ k).sound (towerPath ω.1.1 k)
          (towerFault ω.1.1 ω.1.2.2 k) (adm_towerFault ω.1.1 ω.1.2.2 k) hf (ω.2 k) ?_))
        exact fun hr => hne (jointWeightRec_eq_zero_of_rec k ω hr))
      ((hQ k).fail_le (Ω := JointSampleOf (towerCircs Z) (Λ ⊕ RLoc β Q T) Ch) hμ0 hp hθ
        (isLocalStochasticSet_towerPath_jointWeightRec hw hκ1 k))
  obtain ⟨hfail, -, -, -⟩ := supply_of_fail_le hμ0 htow plX
  -- the joint law of the faulty engine locations and the injected regions
  have hLS0 := isLocalStochasticSet_jointInj (Y := towerCircs Z) (α := Λ ⊕ RLoc β Q T)
    (C := Ch) hw hp hc hκ1 (fun k => (Z k).gadget)
    (fun k o => (hQ k).enumerator_bad_le o hp hθ) plX plZ hV hVX hVZ hr0 hr1 hcV
  have hLS := hLS0.mono_rate (by positivity) (two_pow_mul_min_le pe V)
  -- the engine and injected errors: failing ones if there are some
  have hu : ∀ ω : JointSampleOf (towerCircs Z) (Λ ⊕ RLoc β Q T) Ch,
      ∃ x : SectorErr β Q C S T × SectorErr β Q C' S T, ∃ uX uZ,
      (∀ e, uX e ≠ 0 → e ∈ towerInjReg plX (pairTowerReg Z ω)) ∧
      (∀ e, uZ e ≠ 0 → e ∈ towerInjReg plZ (pairTowerReg Z ω)) ∧
      ((∃ x : SectorErr β Q C S T × SectorErr β Q C' S T, ∃ uX uZ,
          (∀ e, uX e ≠ 0 → e ∈ towerInjReg plX (pairTowerReg Z ω)) ∧
          (∀ e, uZ e ≠ 0 → e ∈ towerInjReg plZ (pairTowerReg Z ω)) ∧
          Fail (restrictTo (ω.1.1.toLeft.toLeft.biUnion effX) x.1.1 + uX,
              readFlip ω.1.1.toLeft x.1.2)
            (restrictTo (ω.1.1.toLeft.toLeft.biUnion effZ) x.2.1 + uZ,
              readFlip ω.1.1.toLeft x.2.2)) →
        Fail (restrictTo (ω.1.1.toLeft.toLeft.biUnion effX) x.1.1 + uX,
            readFlip ω.1.1.toLeft x.1.2)
          (restrictTo (ω.1.1.toLeft.toLeft.biUnion effZ) x.2.1 + uZ,
            readFlip ω.1.1.toLeft x.2.2)) := by
    intro ω
    by_cases hω : ∃ x : SectorErr β Q C S T × SectorErr β Q C' S T, ∃ uX uZ,
        (∀ e, uX e ≠ 0 → e ∈ towerInjReg plX (pairTowerReg Z ω)) ∧
        (∀ e, uZ e ≠ 0 → e ∈ towerInjReg plZ (pairTowerReg Z ω)) ∧
        Fail (restrictTo (ω.1.1.toLeft.toLeft.biUnion effX) x.1.1 + uX,
            readFlip ω.1.1.toLeft x.1.2)
          (restrictTo (ω.1.1.toLeft.toLeft.biUnion effZ) x.2.1 + uZ,
            readFlip ω.1.1.toLeft x.2.2)
    · obtain ⟨x, uX, uZ, h1, h2, h3⟩ := hω
      exact ⟨x, uX, uZ, h1, h2, fun _ => h3⟩
    · exact ⟨0, 0, 0, fun e he => absurd rfl he, fun e he => absurd rfl he,
        fun h' => absurd h' hω⟩
  choose x uX uZ huX huZ huF using hu
  -- the engine with the injected errors
  have hinj := h.inject hs effX effZ hsX hsZ hKX hKZ hμ0 hμ1 (fun ω => ω.1.1.toLeft)
    (fun ω => towerInjReg plX (pairTowerReg Z ω)) (fun ω => towerInjReg plZ (pairTowerReg Z ω))
    hLS (E := Unit) (κ := fun _ _ => 1) (fun _ _ => zero_le_one) (fun _ => by simp)
    (fun ω _ => ((restrictTo (ω.1.1.toLeft.toLeft.biUnion effX) (x ω).1.1 + uX ω,
            readFlip ω.1.1.toLeft (x ω).1.2),
          (restrictTo (ω.1.1.toLeft.toLeft.biUnion effZ) (x ω).2.1 + uZ ω,
            readFlip ω.1.1.toLeft (x ω).2.2)))
    (fun _ => False)
    (fun ω _ _ _ he => mem_of_restrictTo_add_ne_zero (huX ω) he)
    (fun ω _ _ _ he => mem_of_restrictTo_add_ne_zero (huZ ω) he)
    (fun _ _ _ _ he => mem_of_readFlip_ne_zero he) (fun _ _ _ _ he => mem_of_readFlip_ne_zero he)
    (δ := 0) (by simp only [filter_false]; exact sum_empty.le)
  simp only [Fintype.sum_unique, mul_one, add_zero] at hinj
  calc _ ≤ _ := Finset.sum_filter_or_le hμ0 _ _
    _ ≤ _ := add_le_add hfail ((sum_le_sum_of_subset_of_nonneg
          (fun ω hω => mem_filter.2 ⟨mem_univ _, huF ω (mem_filter.1 hω).2⟩)
          fun ω _ _ => hμ0 ω).trans ((sum_filter _ _).trans_le hinj))
    _ = _ := add_comm _ _

-- The location spaces are nested sums of products.
set_option synthInstance.maxSize 4096 in
open Classical in
/-- **The single-shot engine with ancillas from towers under one noise law** (Gottesman
`arXiv:1310.2984v3`, Theorem `thm:main` and Section 6, lines 441–502; Fawzi–Grospellier–Leverrier
`arXiv:1808.03821`, Lemma 5 and Theorem 1). Under the hypotheses of
`CompositeFailBound.sum_exists_engine_fail_le`, with the adversary's value the error vectors of
the engine:

* the probability that some tower fails (its ancilla error is not supported in its bad region
  modulo `Sp k`) or the engine fails on the run with some injected errors `uX`, `uZ` supported
  in the injected regions is at most `ε + ∑ k, φ k p`; one event serves every choice of the
  injected errors, such as the representatives of the ancilla errors in their bad regions
  (`towerInjX`, `towerInjZ`);
* outside the tower failure event every representative differs from the ancilla error of its
  tower by an element of `Sp k`.

**Scope restriction (representative modulo `Sp`):** see the module docstring. -/
theorem CompositeFailBound.inject_towers
    {Fail : SectorErr β Q C S T → SectorErr β Q C' S T → Prop}
    [∀ a b, Decidable (Fail a b)] {s K' : ℕ} {pe ε : ℝ}
    (h : CompositeFailBound Fail s (K' + 1) pe ε) (hs : 1 ≤ s)
    {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (effX : Λ → Finset (ExtLoc (β × Q) (β × C) S T))
    (effZ : Λ → Finset (ExtLoc (β × Q) (β × C') S T))
    (hsX : ∀ l, #(effX l) ≤ s) (hsZ : ∀ l, #(effZ l) ≤ s)
    (hKX : ∀ e, #(univ.filter fun l : Λ => e ∈ effX l) ≤ K')
    (hKZ : ∀ e, #(univ.filter fun l : Λ => e ∈ effZ l) ≤ K')
    {Out P : Type} [Fintype P] {N : ℕ} {Z : Fin N → PairTower Out P}
    {Sp : Fin N → Submodule F2 ((P ⊕ P) ⊕ (P ⊕ P) → F2)}
    {fail : ∀ k, Finset (Z k).out.circ.Loc → Prop} [∀ k, DecidablePred (fail k)]
    {θ c : ℝ} {φ : Fin N → ℝ → ℝ} (hQ : ∀ k, (Z k).Quality (Sp k) (fail k) θ c (φ k))
    {w : Finset (JointLoc (towerCircs Z) (Λ ⊕ RLoc β Q T)) → ℝ} {p : ℝ}
    (hw : IsLocalStochastic w fun _ => p) (hp : 0 ≤ p) (hθ : p ≤ θ)
    {κ : Finset (JointLoc (towerCircs Z) (Λ ⊕ RLoc β Q T)) → TowerRec (towerCircs Z) →
      (SectorErr β Q C S T × SectorErr β Q C' S T) × TowerChoice (towerCircs Z) → ℝ}
    (hκ0 : ∀ Ψ r x, 0 ≤ κ Ψ r x) (hκ1 : ∀ Ψ r, ∑ x, κ Ψ r x = 1)
    (plX : Fin N → P ⊕ P → ExtLoc (β × Q) (β × C) S T)
    (plZ : Fin N → P ⊕ P → ExtLoc (β × Q) (β × C') S T) {V : ℕ} (hV : 2 ≤ V)
    (hVX : ∀ e, #(univ.filter fun ko : Σ _ : Fin N, P ⊕ P => plX ko.1 ko.2 = e) ≤ V)
    (hVZ : ∀ e, #(univ.filter fun ko : Σ _ : Fin N, P ⊕ P => plZ ko.1 ko.2 = e) ≤ V)
    (hpe : 0 ≤ pe) (hc : 1 ≤ c) (hcV : c * p ≤ min 1 (pe / 2 ^ V) ^ V) :
    (∑ ω : JointSampleOf (towerCircs Z) (Λ ⊕ RLoc β Q T)
          (SectorErr β Q C S T × SectorErr β Q C' S T) with
        ((∃ k, ¬ IsSupportedMod (Sp k) (pairTowerAnc Z ω k) (pairRegion (pairTowerReg Z ω k))) ∨
          ∃ uX uZ, (∀ e, uX e ≠ 0 → e ∈ towerInjReg plX (pairTowerReg Z ω)) ∧
            (∀ e, uZ e ≠ 0 → e ∈ towerInjReg plZ (pairTowerReg Z ω)) ∧
            Fail (restrictTo (ω.1.1.toLeft.toLeft.biUnion effX) ω.1.2.1.1.1 + uX,
                readFlip ω.1.1.toLeft ω.1.2.1.1.2)
              (restrictTo (ω.1.1.toLeft.toLeft.biUnion effZ) ω.1.2.1.2.1 + uZ,
                readFlip ω.1.1.toLeft ω.1.2.1.2.2)),
        jointWeightRec w κ ω) ≤ ε + ∑ k, φ k p ∧
    ∀ ω : JointSampleOf (towerCircs Z) (Λ ⊕ RLoc β Q T)
        (SectorErr β Q C S T × SectorErr β Q C' S T),
      (∀ k, IsSupportedMod (Sp k) (pairTowerAnc Z ω k) (pairRegion (pairTowerReg Z ω k))) →
      ∀ k, pairTowerAnc Z ω k +
        supportedRep (Sp k) (pairTowerAnc Z ω k) (pairRegion (pairTowerReg Z ω k)) ∈ Sp k := by
  refine ⟨le_trans (sum_le_sum_of_subset_of_nonneg (fun ω hω => ?_)
      fun ω _ _ => jointWeightRec_nonneg hw hκ0 ω)
    (h.sum_exists_engine_fail_le hs effX effZ hsX hsZ hKX hKZ hQ hw hp hθ hκ0 hκ1 plX plZ hV
      hVX hVZ hpe hc hcV), fun ω hω k => add_supportedRep_mem (hω k)⟩
  rw [mem_filter] at hω ⊢
  exact ⟨mem_univ _, hω.2.imp id fun ⟨uX, uZ, h1, h2, h3⟩ => ⟨ω.1.2.1, uX, uZ, h1, h2, h3⟩⟩

-- The location spaces are nested sums of products.
set_option synthInstance.maxSize 4096 in
open Classical in
/-- **The single-shot engine with ancillas from Steane towers under one noise law** (Gottesman
`arXiv:1310.2984v3`, Theorem `thm:main` and Section 6, lines 441–502; Fawzi–Grospellier–Leverrier
`arXiv:1808.03821`, Lemma 5 and Theorem 1). Let `CompositeFailBound Fail s (K' + 1) pe ε` hold
with `1 ≤ s` (for instance `SingleShotCSS.TeleMeasBound.compositeFailBound`), and fix a physical
circuit `Λ` with spreads `effX`, `effZ` of sizes at most `s` and multiplicities at most `K'`. Let
the ancilla pairs be prepared by well-formed circuits `X k` that act on every output qubit and
never measure one, with the images of their `Z`-type input errors in `Sp k`, unencoded in Steane
towers of levels `n k`, and placed on the elementary locations of the two sectors by `plX`,
`plZ`, at most `V ≥ 2` tower qubits on any elementary location. Let the fault path of **all**
locations (engine, read-out and towers) have a law `w` local stochastic of rate `p` with
`0 ≤ p ≤ injSteaneThreshold pe V`, and let the adversary choose the error vectors of the engine
and the Pauli faults of the towers with any kernel `κ` given the fault path and the ideal records
of the towers. The injected region of each sector is the image of the bad regions of the towers
under the placement (`towerInjReg`). Then

* the probability that some tower fails (its ancilla error is not supported in its bad region
  modulo `Sp k`) or the engine fails on the run with some injected errors `uX`, `uZ` supported
  in the injected regions is at most `ε + ∑ k, |X k| p r(p) ^ (2 ^ (n k) - 1)`, with `r` the
  contraction ratio of the Steane tower; one
  event serves every choice of the injected errors, such as the representatives of the ancilla
  errors in their bad regions (`towerInjX`, `towerInjZ`);
* outside the tower failure event every representative differs from the ancilla error of its
  tower by an element of `Sp k`.

This is `CompositeFailBound.inject_towers` for the Steane towers (`Steane.steanePT_quality`, at
the threshold `pairThreshold` and the constant `badConst` of a menu).

**Scope restriction (representative modulo `Sp`):** see the module docstring. -/
theorem CompositeFailBound.inject_steane
    {Fail : SectorErr β Q C S T → SectorErr β Q C' S T → Prop}
    [∀ a b, Decidable (Fail a b)] {s K' : ℕ} {pe ε : ℝ}
    (h : CompositeFailBound Fail s (K' + 1) pe ε) (hs : 1 ≤ s)
    {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (effX : Λ → Finset (ExtLoc (β × Q) (β × C) S T))
    (effZ : Λ → Finset (ExtLoc (β × Q) (β × C') S T))
    (hsX : ∀ l, #(effX l) ≤ s) (hsZ : ∀ l, #(effZ l) ≤ s)
    (hKX : ∀ e, #(univ.filter fun l : Λ => e ∈ effX l) ≤ K')
    (hKZ : ∀ e, #(univ.filter fun l : Λ => e ∈ effZ l) ≤ K')
    {Out P : Type} [Fintype P] [DecidableEq P] {N : ℕ}
    {X : Fin N → OutCirc Out (P ⊕ P)} (hX : ∀ k, (X k).circ.frag.WellFormed)
    (hXout : ∀ k o, ∃ L, (X k).out o ∈ ((X k).circ.frag.op L).support)
    (hmeas : ∀ k o L, (X k).out o ∈ ((X k).circ.frag.op L).support →
      ¬ ((X k).circ.frag.op L).kind.IsMeas)
    (n : Fin N → ℕ) {Sp : Fin N → Submodule F2 ((P ⊕ P) ⊕ (P ⊕ P) → F2)}
    {w : Finset (JointLoc (steaneTowers X n) (Λ ⊕ RLoc β Q T)) → ℝ} {p : ℝ}
    (hw : IsLocalStochastic w fun _ => p) (hp : 0 ≤ p)
    {κ : Finset (JointLoc (steaneTowers X n) (Λ ⊕ RLoc β Q T)) → TowerRec (steaneTowers X n) →
      (SectorErr β Q C S T × SectorErr β Q C' S T) × TowerChoice (steaneTowers X n) → ℝ}
    (hκ0 : ∀ Ψ r x, 0 ≤ κ Ψ r x) (hκ1 : ∀ Ψ r, ∑ x, κ Ψ r x = 1)
    (h0 : ∀ k, ∀ v : Symp (X k).circ.Q F2, Symp.x v = 0 →
      pairSymp (Symp.comap (X k).out ((X k).circ.frag.outFrame v 0)) ∈ Sp k)
    (plX : Fin N → P ⊕ P → ExtLoc (β × Q) (β × C) S T)
    (plZ : Fin N → P ⊕ P → ExtLoc (β × Q) (β × C') S T) {V : ℕ} (hV : 2 ≤ V)
    (hVX : ∀ e, #(univ.filter fun ko : Σ _ : Fin N, P ⊕ P => plX ko.1 ko.2 = e) ≤ V)
    (hVZ : ∀ e, #(univ.filter fun ko : Σ _ : Fin N, P ⊕ P => plZ ko.1 ko.2 = e) ≤ V)
    (hpe : 0 ≤ pe) (hthr : p ≤ injSteaneThreshold pe V) :
    (∑ ω : JointSampleOf (steaneTowers X n) (Λ ⊕ RLoc β Q T)
          (SectorErr β Q C S T × SectorErr β Q C' S T) with
        ((∃ k, ¬ IsSupportedMod (Sp k) (towerAnc X n ω k) (pairRegion (towerReg X n ω k))) ∨
          ∃ uX uZ, (∀ e, uX e ≠ 0 → e ∈ towerInjReg plX (towerReg X n ω)) ∧
            (∀ e, uZ e ≠ 0 → e ∈ towerInjReg plZ (towerReg X n ω)) ∧
            Fail (restrictTo (ω.1.1.toLeft.toLeft.biUnion effX) ω.1.2.1.1.1 + uX,
                readFlip ω.1.1.toLeft ω.1.2.1.1.2)
              (restrictTo (ω.1.1.toLeft.toLeft.biUnion effZ) ω.1.2.1.2.1 + uZ,
                readFlip ω.1.1.toLeft ω.1.2.1.2.2)),
        jointWeightRec w κ ω) ≤
      ε + ∑ k, towerBase (X k) * (p * towerRatio p ^ (2 ^ n k - 1)) ∧
    ∀ ω : JointSampleOf (steaneTowers X n) (Λ ⊕ RLoc β Q T)
        (SectorErr β Q C S T × SectorErr β Q C' S T),
      (∀ k, IsSupportedMod (Sp k) (towerAnc X n ω k) (pairRegion (towerReg X n ω k))) →
      ∀ k, towerAnc X n ω k +
        supportedRep (Sp k) (towerAnc X n ω k) (pairRegion (towerReg X n ω k)) ∈ Sp k :=
  h.inject_towers hs effX effZ hsX hsZ hKX hKZ (Z := fun k => steanePT (X k) (n k))
    (fail := fun k => towerFail (X k) (n k))
    (φ := fun k p => towerBase (X k) * (p * towerRatio p ^ (2 ^ n k - 1)))
    (fun k => (steanePT_quality (hX k) (hXout k) (hmeas k) (n k) (h0 k)).mono le_rfl
      pairThreshold_le_steaneThreshold (Nat.cast_le.2 steaneBadConst_le_badConst)
      fun _ _ _ => le_rfl) hw hp
    (hthr.trans (min_le_left _ _)) hκ0 hκ1 plX plZ hV hVX hVZ hpe
    (Nat.one_le_cast.2 badConst_pos) (badConst_mul_le_of_le_injSteaneThreshold hthr)

end Inject

end SingleShotCirc
