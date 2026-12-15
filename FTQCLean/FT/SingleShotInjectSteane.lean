/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SingleShotInject
import FTQCLean.FT.SingleShotJointNoise

/-!
# The single-shot engine with ancillas from Steane towers under one noise law

Gottesman's Main Theorem (`arXiv:1310.2984v3`, Theorem `thm:main`, lines 139–154) assumes one
adversarial local stochastic noise model on the whole simulating circuit, the circuits that
prepare the ancillas of the teleported gates included (Section 6, lines 441–502). Here the
memory is the single-shot extraction circuit of `FTQCLean/FT/HGPSingleShotTeleport.lean` (any
composite failure bound `SingleShotCirc.CompositeFailBound`, such as
`SingleShotCSS.TeleMeasBound.compositeFailBound`), and the ancilla pairs are prepared and
unencoded in Steane towers (`Steane.steane_supply`; FGL `arXiv:1808.03821`, Lemma 5). The faults
of all locations, engine and towers, have one law `w`, local stochastic of rate `p`.

The unencoded ancilla error of tower `k`, read as a pair of Pauli errors, is supported in its
bad region modulo the pair subspace `Sp k` outside a tower failure event. Its representative in
the region (`CircuitMemory.supportedRep`) is placed on the elementary locations of the engine by
`plX` (its `X` part, on the sector of `X` errors, checked by `hgpHX`) and `plZ` (its `Z` part).
The faulty engine locations and the placed regions are jointly local stochastic
(`ConstantOverheadJointNoise.isLocalStochasticSet_jointInj`), so the engine bound applies to the
run with any injected errors supported in the placed regions
(`SingleShotCirc.CompositeFailBound.inject`); the bad event is the existence of such errors on
which the engine fails, so one event serves the representatives of every family of subspaces.

## Main definitions

* `SingleShotCirc.steaneTowers`: the towers `steaneUnenc.lev (X k) (n k)`.
* `SingleShotCirc.towerAnc`, `SingleShotCirc.towerReg`: the unencoded ancilla error of a tower
  and its bad region on a sample of the joint noise.
* `SingleShotCirc.injSteaneThreshold`: the threshold, `min (1 / (2 C(A, 2))) (r ^ V / 40)` with
  `r = min 1 (p_e / 2 ^ V)`, for an engine bound at rate `p_e` and placements of degree `V`.

## Main statements

* `SingleShotCirc.injSteaneThreshold_pos`: the threshold is positive for `p_e > 0`.
* `SingleShotCirc.CompositeFailBound.inject_steane`: **the engine with Steane-tower ancillas
  under one noise law**. Below the threshold, the probability that some tower fails or the
  engine fails on the run with some injected errors supported in the placed bad regions is at
  most
  `ε + ∑ k, |X k| p (levelRatio 1 p) ^ (2 ^ (n k) - 1)`; outside the tower failure event every
  injected representative differs from the ancilla error by an element of `Sp k`.

**Scope restriction (frame level; representative modulo `Sp`; Pauli tower faults):** the
injected errors are the representatives of the tower residuals modulo the subspaces `Sp k`;
that a difference in `Sp k` does not change the outcome law is a statement about states, not
proved here (`docs/paper-gaps/gottesman_unencoding.tex`). The faults of the tower locations
are Pauli operators chosen as a function of the fault path. The engine bound itself carries the
restrictions of `FTQCLean/FT/HGPSingleShotTeleport.lean`; the placements `plX`, `plZ` (which
elementary locations receive the ancilla pairs) are data, not derived from a teleportation
circuit.
-/

open Finset SmallSetFlip CircuitMemory ConstantOverheadCircuit ConstantOverheadJointNoise
  FTQCLean.Tower FTQCLean.Tower.Steane

namespace SingleShotCirc

/-! ### The threshold -/

/-- **The threshold of the engine with Steane-tower ancillas**, for an engine bound at rate
`pe` and placements putting at most `V` tower qubits on an elementary location. With
`r = min 1 (pe / 2 ^ V)` it is the smaller of the threshold `1 / (2 C(A, 2))` of the Steane tower
(`levelRatio 1 p ≤ 1/2`; Gottesman `1310.2984v3`, Theorem 10.4 at `t = 1`) and `r ^ V / 40`, at
which the regions of the unencoding gadgets (enumerators at most `40 p`) spread to rate
`2 ^ V r ≤ pe`. -/
noncomputable def injSteaneThreshold (pe : ℝ) (V : ℕ) : ℝ :=
  min (1 / (2 * (steane.exRecBound.choose 2 : ℝ))) (min 1 (pe / 2 ^ V) ^ V / 40)

/-- The threshold is positive. -/
theorem injSteaneThreshold_pos {pe : ℝ} (hpe : 0 < pe) (V : ℕ) : 0 < injSteaneThreshold pe V := by
  unfold injSteaneThreshold
  rw [cast_choose_exRecBound]
  have : 0 < min 1 (pe / 2 ^ V) := lt_min one_pos (by positivity)
  exact lt_min (by norm_num) (by positivity)

/-- Below the threshold the Steane tower contracts: `levelRatio 1 p ≤ 1/2`. -/
theorem levelRatio_le_of_le_injSteaneThreshold {pe p : ℝ} {V : ℕ}
    (hp : p ≤ injSteaneThreshold pe V) : steane.levelRatio 1 p ≤ 1 / 2 := by
  have h := hp.trans (min_le_left _ _)
  rw [cast_choose_exRecBound] at h
  have e : steane.levelRatio 1 p = (steane.exRecBound.choose 2 : ℝ) * p := by
    simp only [Gadgets.levelRatio, pow_one]
  rw [e, cast_choose_exRecBound]
  rw [le_div_iff₀ (by norm_num)] at h
  linarith

/-- Below the threshold the regions of the unencoding gadgets are within `r ^ V`. -/
theorem forty_mul_le_of_le_injSteaneThreshold {pe p : ℝ} {V : ℕ}
    (hp : p ≤ injSteaneThreshold pe V) : 40 * p ≤ min 1 (pe / 2 ^ V) ^ V := by
  have h := hp.trans (min_le_right _ _)
  rw [le_div_iff₀ (by norm_num)] at h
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

/-- **The Steane towers** preparing the ancilla pairs `X k` at the levels `n k`. -/
noncomputable abbrev steaneTowers (X : Fin N → OutCirc Out (P ⊕ P)) (n : Fin N → ℕ) :
    Fin N → Circ Out :=
  fun k => (steaneUnenc.lev (X k) (n k)).circ

variable {α C : Type*} [DecidableEq α]

/-- **The unencoded ancilla error of the tower `k`** on a sample of the joint noise: the
residual of the tower for its fault path, the adversary's Pauli faults on it and its ideal
records, read as a pair of Pauli errors. -/
noncomputable def towerAnc (X : Fin N → OutCirc Out (P ⊕ P)) (n : Fin N → ℕ)
    (ω : JointSampleOf (steaneTowers X n) α C) (k : Fin N) : (P ⊕ P) ⊕ (P ⊕ P) → F2 :=
  pairSymp ((steaneUnenc.lev (X k) (n k)).residual (steaneUnenc.frLev (X k) decTrX decTrZ (n k))
    (towerFault ω.1.1 ω.1.2.2 k) (ω.2 k))

/-- **The bad region of the tower `k`** on a sample of the joint noise: the output qubits of the
unencoding gadget that meet a faulty bad set of its fault path. -/
noncomputable def towerReg (X : Fin N → OutCirc Out (P ⊕ P)) (n : Fin N → ℕ)
    (ω : JointSampleOf (steaneTowers X n) α C) (k : Fin N) : Finset (P ⊕ P) :=
  (steaneUnenc.unencodeGadget 1 (X k) (n k)).region (towerPath ω.1.1 k)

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
/-- **The single-shot engine with ancillas from Steane towers under one noise law** (Gottesman
`arXiv:1310.2984v3`, Theorem `thm:main` and Section 6, lines 441–502; Fawzi–Grospellier–Leverrier
`arXiv:1808.03821`, Lemma 5 and Theorem 1). Let `CompositeFailBound Fail s (K' + 1) pe ε` hold
with `1 ≤ s` (for instance `SingleShotCSS.TeleMeasBound.compositeFailBound`), and fix a physical
circuit `Λ` with spreads `effX`, `effZ` of sizes at most `s` and multiplicities at most `K'`. Let
the ancilla pairs be prepared by circuits `X k` satisfying the hypotheses of
`Steane.steane_supply` and unencoded in Steane towers of levels `n k`, and placed on the
elementary locations of the two sectors by `plX`, `plZ`, at most `V ≥ 2` tower qubits on any
elementary location. Let the fault path of **all** locations (engine, read-out and towers) have
a law `w` local stochastic of rate `p` with `0 ≤ p ≤ injSteaneThreshold pe V`, and let the
adversary choose the error vectors of the engine and the Pauli faults of the towers with any
kernel `κ` given the fault path. The injected region of each sector is the image of the bad
regions of the towers under the placement (`towerInjReg`). For each tower `k`, either the images
of the `Z`-type input errors of `X k` lie in `Sp k`, or on every sample of nonzero weight the
ancilla error of the tower `k` is supported in its bad region modulo `Sp k`. Then

* the probability that some tower fails (its ancilla error is not supported in its bad region
  modulo `Sp k`) or the engine fails on the run with some injected errors `uX`, `uZ` supported
  in the injected regions is at most `ε + ∑ k, |X k| p (levelRatio 1 p) ^ (2 ^ (n k) - 1)`; one
  event serves every choice of the injected errors, such as the representatives of the ancilla
  errors in their bad regions (`towerInjX`, `towerInjZ`);
* outside the tower failure event every representative differs from the ancilla error of its
  tower by an element of `Sp k`.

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
    {κ : Finset (JointLoc (steaneTowers X n) (Λ ⊕ RLoc β Q T)) →
      (SectorErr β Q C S T × SectorErr β Q C' S T) × TowerChoice (steaneTowers X n) → ℝ}
    (hκ0 : ∀ Ψ x, 0 ≤ κ Ψ x) (hκ1 : ∀ Ψ, ∑ x, κ Ψ x = 1)
    (hres : ∀ k, (∀ v : Symp (X k).circ.Q F2, Symp.x v = 0 →
        pairSymp (Symp.comap (X k).out ((X k).circ.frag.outFrame v 0)) ∈ Sp k) ∨
      ∀ ω : JointSampleOf (steaneTowers X n) (Λ ⊕ RLoc β Q T)
          (SectorErr β Q C S T × SectorErr β Q C' S T),
        jointWeight w κ ω ≠ 0 →
          IsSupportedMod (Sp k) (towerAnc X n ω k) (pairRegion (towerReg X n ω k)))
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
        jointWeight w κ ω) ≤
      ε + ∑ k, Fintype.card (X k).circ.Loc * (p * steane.levelRatio 1 p ^ (2 ^ n k - 1)) ∧
    ∀ ω : JointSampleOf (steaneTowers X n) (Λ ⊕ RLoc β Q T)
        (SectorErr β Q C S T × SectorErr β Q C' S T),
      (∀ k, IsSupportedMod (Sp k) (towerAnc X n ω k) (pairRegion (towerReg X n ω k))) →
      ∀ k, towerAnc X n ω k +
        supportedRep (Sp k) (towerAnc X n ω k) (pairRegion (towerReg X n ω k)) ∈ Sp k := by
  have hc := levelRatio_le_of_le_injSteaneThreshold hthr
  have h40 := forty_mul_le_of_le_injSteaneThreshold hthr
  have hr0 : 0 ≤ min 1 (pe / 2 ^ V) := le_min zero_le_one (by positivity)
  have hr1 : min 1 (pe / 2 ^ V) ≤ 1 := min_le_left _ _
  have hμ0 : ∀ ω : JointSampleOf (steaneTowers X n) (Λ ⊕ RLoc β Q T)
      (SectorErr β Q C S T × SectorErr β Q C' S T), 0 ≤ jointWeight w κ ω :=
    jointWeight_nonneg hw hκ0
  have hμ1 : ∑ ω : JointSampleOf (steaneTowers X n) (Λ ⊕ RLoc β Q T)
      (SectorErr β Q C S T × SectorErr β Q C' S T), jointWeight w κ ω = 1 :=
    sum_jointWeight hw hκ1
  have hp1 : 2 * Fintype.card steaneUnenc.frag.Loc * p ≤ 1 := by
    rw [card_steaneUnenc_loc]
    have := pow_le_one₀ (n := V) hr0 hr1
    push_cast
    linarith
  -- the towers
  obtain ⟨hfail, hrep, -, -⟩ := steane_supply hX hXout hmeas n hμ0
    (Φ := fun k ω => towerPath ω.1.1 k) (F := fun k ω => towerFault ω.1.1 ω.1.2.2 k)
    (s := fun k ω => ω.2 k) (fun k ω => adm_towerFault (Y := steaneTowers X n) ω.1.1 ω.1.2.2 k)
    (fun k ω h => jointWeight_eq_zero_of_rec k ω h) hres hp
    (fun k => isLocalStochasticSet_towerPath_jointWeight hw hκ1 k) hc hp1 plX
  refine ⟨?_, hrep⟩
  -- the joint law of the faulty engine locations and the injected regions
  have hLS0 := isLocalStochasticSet_jointInj (Y := steaneTowers X n) (α := Λ ⊕ RLoc β Q T)
    (C := SectorErr β Q C S T × SectorErr β Q C' S T) hw hp (c := 40) (by norm_num) hκ1
    (fun k => steaneUnenc.unencodeGadget 1 (X k) (n k))
    (fun k o => enumerator_unencodeGadget_bad_le (X k) (n k) o hp hc) plX plZ hV hVX hVZ
    hr0 hr1 h40
  have hLS := hLS0.mono_rate (by positivity) (two_pow_mul_min_le pe V)
  -- the injected errors: a failing pair of errors in the injected regions if there is one
  have hu : ∀ ω : JointSampleOf (steaneTowers X n) (Λ ⊕ RLoc β Q T)
      (SectorErr β Q C S T × SectorErr β Q C' S T), ∃ uX uZ,
      (∀ e, uX e ≠ 0 → e ∈ towerInjReg plX (towerReg X n ω)) ∧
      (∀ e, uZ e ≠ 0 → e ∈ towerInjReg plZ (towerReg X n ω)) ∧
      ((∃ uX uZ, (∀ e, uX e ≠ 0 → e ∈ towerInjReg plX (towerReg X n ω)) ∧
          (∀ e, uZ e ≠ 0 → e ∈ towerInjReg plZ (towerReg X n ω)) ∧
          Fail (restrictTo (ω.1.1.toLeft.toLeft.biUnion effX) ω.1.2.1.1.1 + uX,
              readFlip ω.1.1.toLeft ω.1.2.1.1.2)
            (restrictTo (ω.1.1.toLeft.toLeft.biUnion effZ) ω.1.2.1.2.1 + uZ,
              readFlip ω.1.1.toLeft ω.1.2.1.2.2)) →
        Fail (restrictTo (ω.1.1.toLeft.toLeft.biUnion effX) ω.1.2.1.1.1 + uX,
            readFlip ω.1.1.toLeft ω.1.2.1.1.2)
          (restrictTo (ω.1.1.toLeft.toLeft.biUnion effZ) ω.1.2.1.2.1 + uZ,
            readFlip ω.1.1.toLeft ω.1.2.1.2.2)) := by
    intro ω
    by_cases hω : ∃ uX uZ, (∀ e, uX e ≠ 0 → e ∈ towerInjReg plX (towerReg X n ω)) ∧
        (∀ e, uZ e ≠ 0 → e ∈ towerInjReg plZ (towerReg X n ω)) ∧
        Fail (restrictTo (ω.1.1.toLeft.toLeft.biUnion effX) ω.1.2.1.1.1 + uX,
            readFlip ω.1.1.toLeft ω.1.2.1.1.2)
          (restrictTo (ω.1.1.toLeft.toLeft.biUnion effZ) ω.1.2.1.2.1 + uZ,
            readFlip ω.1.1.toLeft ω.1.2.1.2.2)
    · obtain ⟨uX, uZ, h1, h2, h3⟩ := hω
      exact ⟨uX, uZ, h1, h2, fun _ => h3⟩
    · exact ⟨0, 0, fun e he => absurd rfl he, fun e he => absurd rfl he, fun h' => absurd h' hω⟩
  choose uX uZ huX huZ huF using hu
  -- the engine with the injected errors
  have hinj := h.inject hs effX effZ hsX hsZ hKX hKZ hμ0 hμ1 (fun ω => ω.1.1.toLeft)
    (fun ω => towerInjReg plX (towerReg X n ω)) (fun ω => towerInjReg plZ (towerReg X n ω)) hLS
    (E := Unit) (κ := fun _ _ => 1) (fun _ _ => zero_le_one) (fun _ => by simp)
    (fun ω _ => ((restrictTo (ω.1.1.toLeft.toLeft.biUnion effX) ω.1.2.1.1.1 + uX ω,
            readFlip ω.1.1.toLeft ω.1.2.1.1.2),
          (restrictTo (ω.1.1.toLeft.toLeft.biUnion effZ) ω.1.2.1.2.1 + uZ ω,
            readFlip ω.1.1.toLeft ω.1.2.1.2.2)))
    (fun _ => False)
    (fun ω _ _ _ he => mem_of_restrictTo_add_ne_zero (huX ω) he)
    (fun ω _ _ _ he => mem_of_restrictTo_add_ne_zero (huZ ω) he)
    (fun _ _ _ _ he => mem_of_readFlip_ne_zero he) (fun _ _ _ _ he => mem_of_readFlip_ne_zero he)
    (δ := 0) (by simp only [filter_false]; exact sum_empty.le)
  simp only [Fintype.sum_unique, mul_one, add_zero] at hinj
  calc _ ≤ _ := SingleShotCSS.sum_filter_or_le hμ0 _ _
    _ ≤ _ := add_le_add hfail ((sum_le_sum_of_subset_of_nonneg
          (fun ω hω => mem_filter.2 ⟨mem_univ _, huF ω (mem_filter.1 hω).2⟩)
          fun ω _ _ => hμ0 ω).trans ((sum_filter _ _).trans_le hinj))
    _ = _ := add_comm _ _

end Inject

end SingleShotCirc
