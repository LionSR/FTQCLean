/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.CSSGateTower
import FTQCLean.FT.ConstantOverheadCircuitBoth
import FTQCLean.FT.Tower.Register.Circuit
import FTQCLean.FT.Tower.Post.SelLevelSite
import FTQCLean.FT.Decoding.SSFWitnessSum
import FTQCLean.FT.ConstantOverheadGateWitness

/-!
# One local stochastic noise law on the memory stages and the ancilla towers

Gottesman's Main Theorem (`arXiv:1310.2984v3`, Theorem `thm:main`, lines 139–154) assumes one
adversarial local stochastic noise model of rate `p` on the whole simulating circuit. The chain
of memory and teleported-gate stages with ancillas from the Steane unencoding tower
(`IsSSFSector.gateChain_fails_le_of_steaneTower`, `FT/ConstantOverheadAncillaTower.lean`) takes
the faults of the towers as separate random variables: for each gate stage `k`, a fault path
`Φ k`, faults `F k` and records `s k` on a probability space, with three hypotheses on them
(`hadm`: the faults are admissible on the fault path; `hs0`: records of zero ideal probability
have probability zero; `hΦ`: the fault path is local stochastic of rate `p`). This file builds
that probability space from one noise law, for both sectors of a quantum expander code.

The locations of the protocol are the locations of the `N` memory stages of the interleaved
extraction circuit of the `X`- and `Z`-checks (`ConstantOverheadCircuitBoth.BothLoc`) together
with the locations of the `N` Steane unencoding towers (`JointLoc`). A sample is

* a fault path `Ψ`, a set of locations, of law `w`, local stochastic of rate `p` on all
  locations;
* the adversary's choice, of conditional law `κ Ψ` given the fault path: the Pauli fault
  `(x, z) ∈ F2 × F2` of every extraction location, and a Pauli operator on the qubits of every
  tower location (`TowerChoice`); only the choices at faulty locations act;
* the ideal record of every tower, independent of the rest, of law the product of the ideal
  record laws (`recWeight`). The noisy record of a tower with faults `F` is the ideal record
  plus the flip of `F` (`FTQCLean.Tower.Circ.out_eq`), so sampling the ideal record
  independently of the faults gives the outcome law of the noisy tower.

The weight of a sample is `jointWeight w κ`. The fault path of a tower is the restriction of the
global fault path to its locations (`towerPath`), and its faults are the adversary's Pauli
choices there, admissible by construction (`adm_towerFault`). The bits of each sector are local
stochastic by bounded spreading (the tower locations spread onto no memory bit), and the bits of
the direct sum of the two sectors (`jointBits`) are local stochastic of rate `√ρ + √ρ` when those
of each sector are of rate `ρ`. The restriction of `Ψ` to a tower is local stochastic of rate
`p`, so the ancilla pair of the tower, unencoded on both sectors, has residual of rate
`√(40 p)` on the Pauli coordinates; the record factor gives `hs0`. The final transversal readout
has no separate locations: its flips are the readout bits of the last stage (`jointReadout`), as
for the measurements of a teleported gate, so their law is derived from the same noise law.

## Main statements

* `ConstantOverheadJointNoise.isLocalStochastic_inducedWeight_toLeft`: bounded spreading of the
  locations of the left summand, the right summand spreading onto nothing.
* `ConstantOverheadJointNoise.isLocalStochasticSet_pathAt`,
  `ConstantOverheadJointNoise.adm_faultAt`,
  `ConstantOverheadJointNoise.jointWeight_eq_zero_of_recAt`: the three tower hypotheses.
* `ConstantOverheadJointNoise.isLocalStochasticSet_jointBits`: the bits of both sectors.
* `CSSCode.hgp_sympGateChain_outcome_tv_le_of_jointNoise`: the law of the logical outcome of the
  chain on both sectors of `hgp H₁ H₂` whose gate of stage `k` has any Pauli-frame correction
  `Λ k` preserving the stabilizers and an ancilla pair prepared by `X k` and unencoded by the
  Steane tower, under one local stochastic noise law on all locations of the protocol, in total
  variation from the law of the ideal logical outcome, below the threshold
  `hgpSympWitThreshold`, which does not depend on the decoding radius: the memory stages hand the
  residual on along the witnessed regions (`CSSCode.hgpSympWitRule`, FGL `1808.03821`, Lemma 19),
  whose rate involves no radius, and the radius `d` enters only the Peierls bound of the readout.
* `CSSCode.hgp_cssGateChain_outcome_tv_le_of_jointNoise`: the instance with the logical CSS
  gates `cssFrame (Lx k) (Lz k)` and the ancillas `hgpCSSPrep`.
* `CSSCode.hgp_logicalCnotChain_outcome_tv_le_of_jointNoise`: the instance with the logical
  controlled-NOT within one block at every gate stage, not the identity gate
  (`FTQCLean.Tower.logicalCnotZ_ne_id`).

**Scope restriction (two sectors by a joint decoder; frame level; fresh block; Pauli tower
faults):** both sectors are decoded by one small-set-flip decoder
on the direct sum of the two sectors (`CircuitMemory.IsSSFSector.sum`), a joint greedy decoder
whose flips are the union of the flips of the two sectors, not by two independent decoders; its
parameters are the larger of those of the two sectors (`hgpSympDeg`, `hgpSympWitDensity`,
`hgpSympWidth`), and the bits of the direct sum have rate `√ρ + √ρ`, so each sector is run at
`ρ = (r / 2)²`. The statement concerns the propagation of Pauli frames: the ideal run is
represented by its ideal outcome strings as data of zero syndrome, and that the preparations
`X k` prepare the intended encoded states is not proved
(`docs/paper-gaps/gottesman_unencoding.tex`). The memory block starts perfect (no initial error
and an empty initial region): the initial preparation of the encoded data is not part of the
noisy circuit. As in the tower (`FTQCLean.Tower.pauliModel`), the faults of the tower locations
are Pauli operators on the qubits of their locations; the adversary chooses them, as the faults
of the extraction locations, as a function of the fault path only, not of the records. The
teleportation circuit and the final readout have no separate locations: their readout flips are
the readout bits of a stage. The quantum expander codes are taken with equal expansion constants
`δ` in each ordering (`IsLTZExpanding H₁ H₂ Δ₁ Δ₂ m₁ m₂ δ δ`), the case in which the witnessed
rounds are proved (`CSSCode.hasWitnessedRounds_hgpSymp`).
-/

open Finset Matrix

namespace ConstantOverheadJointNoise

open ConstantOverheadCircuit ConstantOverheadCircuitBoth SmallSetFlip CircuitMemory FTQCLean.Tower

/-! ## Bounded spreading on a sum of location types -/

section Spreading

variable {α β ι X : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype ι]
  [DecidableEq ι] [Fintype X]

/-- **Bounded spreading when only one summand of the locations spreads** (Gottesman
`1310.2984v3`, Section 4). Let the fault paths of the locations `α ⊕ β` be local stochastic of
rate `p`, let the adversary choose with a probability kernel `κ`, and let the flipped bits
`E Ψ.toLeft x` depend only on the faulty locations of `α`, within the union of their spreads.
If every spread has at most `m ≥ 1` bits, at most `K` locations spread onto any bit and
`K p ≤ r ^ m` with `0 ≤ r ≤ 1`, the law of the flipped bits is local stochastic of rate `r`:
the locations of `β` spread onto nothing. -/
theorem isLocalStochastic_inducedWeight_toLeft {w : Finset (α ⊕ β) → ℝ} {p : ℝ}
    (hw : IsLocalStochastic w fun _ => p) {κ : Finset (α ⊕ β) → X → ℝ}
    (hκ0 : ∀ Ψ x, 0 ≤ κ Ψ x) (hκ1 : ∀ Ψ, ∑ x, κ Ψ x = 1) (spread : α → Finset ι)
    {E : Finset α → X → Finset ι} (hE : ∀ Ψ x, E Ψ x ⊆ eventFaultPath spread Ψ) {m : ℕ}
    (hm0 : 0 < m) (hm : ∀ l, #(spread l) ≤ m) {K : ℕ}
    (hK : ∀ b, #(univ.filter fun l => b ∈ spread l) ≤ K) (hp0 : 0 ≤ p) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r ≤ 1) (hKr : (K : ℝ) * p ≤ r ^ m) :
    IsLocalStochastic (inducedWeight w κ fun Ψ x => E Ψ.toLeft x) fun _ => r := by
  refine isLocalStochastic_inducedWeight hw hκ0 hκ1 (Sum.elim spread fun _ => ∅)
    (fun Ψ x => (hE _ x).trans fun b hb => ?_) hm0 ?_ (mul_nonneg K.cast_nonneg hp0)
    (fun b => ?_) hr0 hr1 hKr
  · obtain ⟨e, he, hbe⟩ := mem_eventFaultPath.1 hb
    exact mem_eventFaultPath.2 ⟨Sum.inl e, mem_toLeft.1 he, hbe⟩
  · rintro (l | l)
    · exact hm l
    · simp
  · rw [sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ hp0
    have hsub : (univ.filter fun l : α ⊕ β => b ∈ Sum.elim spread (fun _ => ∅) l) ⊆
        (univ.filter fun l => b ∈ spread l).map Function.Embedding.inl := by
      rintro (l | l) hl
      · exact mem_map.2 ⟨l, mem_filter.2 ⟨mem_univ _, (mem_filter.1 hl).2⟩, rfl⟩
      · simp at hl
    have h1 : #(univ.filter fun l : α ⊕ β => b ∈ Sum.elim spread (fun _ => ∅) l) ≤ K :=
      (card_le_card hsub).trans ((card_map _).le.trans (hK b))
    exact_mod_cast h1

omit [Fintype ι] in
/-- The law of the random set `E Ψ x`, read on the pairs `(Ψ, x)` of a fault path and a choice
of the adversary, is the induced law `inducedWeight w κ E`. -/
theorem sum_filter_eq_inducedWeight {Loc : Type*} [Fintype Loc]
    (w : Finset Loc → ℝ) (κ : Finset Loc → X → ℝ) (E : Finset Loc → X → Finset ι)
    (B : Finset ι) :
    ∑ a : Finset Loc × X with E a.1 a.2 = B, w a.1 * κ a.1 a.2 = inducedWeight w κ E B := by
  rw [sum_filter, Fintype.sum_prod_type]
  rfl

/-- A random set read through a function of the induced flips is local stochastic on the pairs
of a fault path and a choice of the adversary when it is under the induced law. -/
theorem isLocalStochasticSet_comp_inducedWeight {Loc γ : Type*} [Fintype Loc]
    [DecidableEq γ] {w : Finset Loc → ℝ} {κ : Finset Loc → X → ℝ}
    {E : Finset Loc → X → Finset ι} {Z : Finset ι → Finset γ} {p : ℝ}
    (hZ : IsLocalStochasticSet (inducedWeight w κ E) Z p) :
    IsLocalStochasticSet (fun a : Finset Loc × X => w a.1 * κ a.1 a.2)
      (fun a => Z (E a.1 a.2)) p := by
  have h : (fun B => ∑ a : Finset Loc × X with E a.1 a.2 = B, w a.1 * κ a.1 a.2) =
      inducedWeight w κ E := funext (sum_filter_eq_inducedWeight w κ E)
  refine isLocalStochasticSet_comp (fun a : Finset Loc × X => E a.1 a.2) ?_
  rw [h]
  exact hZ

end Spreading

/-! ## The sample space of the joint noise -/

section Joint

variable {N : ℕ} {Out : Type} (Y : Fin N → Circ Out) (α : Type*) (V : Type*)

/-- **The locations of the protocol**: the locations `α` of the memory stages and the locations
of the `N` circuits `Y k` (the towers preparing the ancillas). -/
abbrev JointLoc : Type _ := α ⊕ (Σ k : Fin N, (Y k).Loc)

/-- The adversary's choice at the tower locations: a Pauli operator, as a symplectic vector, on
the qubits of every location; it acts only where the location is faulty. -/
def TowerChoice : Type :=
  (k : Fin N) → (l : (Y k).Loc) →
    {v : Symp (Y k).Q F2 // Symp.support v ⊆ ((Y k).frag.op l).support}

/-- The ideal records of the towers, one per location of every tower. -/
def TowerRec : Type := (k : Fin N) → (Y k).Loc → F2

/-- **The sample space of the joint noise, for any choices at the memory locations**: a fault
path on all locations, the adversary's choice at the memory locations (a value of `C`, such as
the error vectors of a single-shot extraction circuit, `FTQCLean/FT/SingleShotJointNoise.lean`)
and a Pauli operator at every tower location, and the ideal records of the towers. -/
def JointSampleOf (C : Type*) : Type _ :=
  (Finset (JointLoc Y α) × (C × TowerChoice Y)) × TowerRec Y

/-- **The sample space of the joint noise**: a fault path on all locations, the adversary's
choices (a value in `V` at every memory location, such as a Pauli fault `(x, z) ∈ F2 × F2`, and
a Pauli operator at every tower location), and the ideal records of the towers. It is
`JointSampleOf` with the choices `α → V` at the memory locations. -/
def JointSample : Type _ :=
  JointSampleOf Y α (α → V)

instance instFintypeTowerChoice : Fintype (TowerChoice Y) :=
  inferInstanceAs (Fintype ((k : Fin N) → (l : (Y k).Loc) →
    {v : Symp (Y k).Q F2 // Symp.support v ⊆ ((Y k).frag.op l).support}))

instance instFintypeTowerRec : Fintype (TowerRec Y) :=
  inferInstanceAs (Fintype ((k : Fin N) → (Y k).Loc → F2))

instance instFintypeJointSampleOf [Fintype α] [DecidableEq α] (C : Type*) [Fintype C] :
    Fintype (JointSampleOf Y α C) :=
  inferInstanceAs (Fintype ((Finset (JointLoc Y α) × (C × TowerChoice Y)) × TowerRec Y))

instance instFintypeJointSample [Fintype α] [DecidableEq α] [Fintype V] :
    Fintype (JointSample Y α V) :=
  inferInstanceAs (Fintype ((Finset (JointLoc Y α) × ((α → V) × TowerChoice Y)) × TowerRec Y))

variable {Y α V}

/-- The fault path of the tower `k`: the locations of `Y k` in the fault path `Ψ`. -/
noncomputable def towerPath (Ψ : Finset (JointLoc Y α)) (k : Fin N) : Finset (Y k).Loc :=
  Ψ.preimage (fun l => Sum.inr ⟨k, l⟩)
    (Function.Injective.injOn (f := fun l : (Y k).Loc => (Sum.inr ⟨k, l⟩ : JointLoc Y α))
      fun _ _ h => by simpa using h)

@[simp] theorem mem_towerPath {Ψ : Finset (JointLoc Y α)} {k : Fin N} {l : (Y k).Loc} :
    l ∈ towerPath Ψ k ↔ Sum.inr ⟨k, l⟩ ∈ Ψ := by
  exact Finset.mem_preimage

/-- The faults of the tower `k`: the adversary's Pauli operator at the faulty locations of the
tower, the identity elsewhere. -/
noncomputable def towerFault (Ψ : Finset (JointLoc Y α)) (c : TowerChoice Y) (k : Fin N) :
    (Y k).Loc → Symp (Y k).Q F2 :=
  fun l => if l ∈ towerPath Ψ k then (c k l).1 else 0

/-- The faults of a tower are admissible on its fault path. -/
theorem adm_towerFault (Ψ : Finset (JointLoc Y α)) (c : TowerChoice Y) (k : Fin N) :
    (Y k).frag.Adm (towerPath Ψ k) (towerFault Ψ c k) := by
  refine ⟨fun l hl => by simp [towerFault, hl], fun l => ?_⟩
  unfold towerFault
  split_ifs
  · exact (c k l).2
  · simp [Symp.support]

/-- The fault path of a tower is local stochastic with the rate of the fault path on all
locations. -/
theorem isLocalStochasticSet_towerPath [Fintype α] [DecidableEq α]
    {w : Finset (JointLoc Y α) → ℝ} {p : ℝ}
    (hw : IsLocalStochastic w fun _ => p) (k : Fin N) :
    IsLocalStochasticSet w (fun Ψ => towerPath Ψ k) p :=
  isLocalStochasticSet_of_embedding hw _
    ⟨fun l => Sum.inr ⟨k, l⟩, Sum.inr_injective.comp sigma_mk_injective⟩
    fun _ _ hl => mem_towerPath.1 hl

/-- **The law of the ideal records of the towers**: the product of the ideal record laws. -/
noncomputable def recWeight (s : TowerRec Y) : ℝ := ∏ k, (Y k).frag.recLaw (s k)

theorem recWeight_nonneg (s : TowerRec Y) : 0 ≤ recWeight s :=
  prod_nonneg fun _ _ => Frag.recLaw_nonneg _ _

theorem sum_recWeight : ∑ s : TowerRec Y, recWeight s = 1 := by
  have h := Fintype.prod_sum fun k (j : (Y k).Loc → F2) => (Y k).frag.recLaw j
  rw [prod_eq_one fun k _ => Frag.sum_recLaw _] at h
  exact h.symm

variable [Fintype α]

/-- **The weight of a sample of the joint noise**: the law `w` of the fault path, the kernel `κ`
of the adversary's choices given the fault path, and the independent law of the ideal records
of the towers. -/
noncomputable def jointWeight {X : Type*} (w : Finset (JointLoc Y α) → ℝ)
    (κ : Finset (JointLoc Y α) → X → ℝ) (ω : (Finset (JointLoc Y α) × X) × TowerRec Y) : ℝ :=
  w ω.1.1 * κ ω.1.1 ω.1.2 * recWeight ω.2

variable {X : Type*} [Fintype X] {w : Finset (JointLoc Y α) → ℝ}
  {κ : Finset (JointLoc Y α) → X → ℝ}

omit [Fintype X] in
theorem jointWeight_nonneg [DecidableEq α] {π : JointLoc Y α → ℝ} (hw : IsLocalStochastic w π)
    (hκ0 : ∀ Ψ x, 0 ≤ κ Ψ x) (ω : (Finset (JointLoc Y α) × X) × TowerRec Y) :
    0 ≤ jointWeight w κ ω :=
  mul_nonneg (mul_nonneg (hw.nonneg _) (hκ0 _ _)) (recWeight_nonneg _)

theorem sum_jointWeight [DecidableEq α] {π : JointLoc Y α → ℝ} (hw : IsLocalStochastic w π)
    (hκ1 : ∀ Ψ, ∑ x, κ Ψ x = 1) :
    ∑ ω : (Finset (JointLoc Y α) × X) × TowerRec Y, jointWeight w κ ω = 1 := by
  unfold jointWeight
  rw [Fintype.sum_prod_type]
  simp_rw [← mul_sum, sum_recWeight, mul_one]
  rw [Fintype.sum_prod_type]
  simp_rw [← mul_sum, hκ1, mul_one]
  exact hw.sum_eq_one

/-- A random set of the fault path and the choices that is local stochastic under the law of
the pair is local stochastic under the joint weight. -/
theorem IsLocalStochasticSet.jointWeight_of_pair {γ : Type*} [DecidableEq γ]
    {Z : Finset (JointLoc Y α) × X → Finset γ} {p : ℝ}
    (hZ : IsLocalStochasticSet (fun a : Finset (JointLoc Y α) × X => w a.1 * κ a.1 a.2) Z p) :
    IsLocalStochasticSet (jointWeight w κ) (fun ω => Z ω.1) p :=
  hZ.kernel (ν := fun _ s => recWeight s) fun _ => sum_recWeight

/-- A random set of the fault path that is local stochastic under `w` is local stochastic
under the joint weight. -/
theorem IsLocalStochasticSet.jointWeight {γ : Type*} [DecidableEq γ]
    {Z : Finset (JointLoc Y α) → Finset γ} {p : ℝ} (hκ1 : ∀ Ψ, ∑ x, κ Ψ x = 1)
    (hZ : IsLocalStochasticSet w Z p) :
    IsLocalStochasticSet (jointWeight w κ) (fun ω => Z ω.1.1) p :=
  IsLocalStochasticSet.jointWeight_of_pair (Z := fun a => Z a.1) (hZ.kernel (ν := κ) hκ1)

end Joint

/-! ## The data of the towers indexed by the stages -/

section Stages

variable {Out : Type} (Z : ℕ → Circ Out) (N : ℕ) {α C : Type*}

/-- The towers of the first `N` stages of a family of circuits indexed by the stages. -/
abbrev towersUpTo : Fin N → Circ Out := fun k => Z k

variable {N}

/-- The fault path of the tower of stage `k` (empty for `k ≥ N`). -/
noncomputable def pathAt (k : ℕ) (ω : JointSampleOf (towersUpTo Z N) α C) : Finset (Z k).Loc :=
  if h : k < N then towerPath ω.1.1 (⟨k, h⟩ : Fin N) else ∅

/-- The faults of the tower of stage `k` (none for `k ≥ N`). -/
noncomputable def faultAt (k : ℕ) (ω : JointSampleOf (towersUpTo Z N) α C) :
    (Z k).Loc → Symp (Z k).Q F2 :=
  if h : k < N then towerFault ω.1.1 ω.1.2.2 (⟨k, h⟩ : Fin N) else 0

/-- The ideal record of the tower of stage `k` (for `k ≥ N`, a fixed record of nonzero ideal
probability). -/
noncomputable def recAt (k : ℕ) (ω : JointSampleOf (towersUpTo Z N) α C) : (Z k).Loc → F2 :=
  if h : k < N then ω.2 (⟨k, h⟩ : Fin N) else Classical.choose (Z k).frag.exists_recLaw_ne_zero

variable {Z}

/-- **`hadm`**: the faults of every tower are admissible on its fault path. -/
theorem adm_faultAt (k : ℕ) (ω : JointSampleOf (towersUpTo Z N) α C) :
    (Z k).frag.Adm (pathAt Z k ω) (faultAt Z k ω) := by
  unfold pathAt faultAt
  split_ifs with h
  · exact adm_towerFault (Y := towersUpTo Z N) ω.1.1 ω.1.2.2 ⟨k, h⟩
  · exact (Z k).frag.adm_zero ∅

variable {w : Finset (JointLoc (towersUpTo Z N) α) → ℝ}
  {κ : Finset (JointLoc (towersUpTo Z N) α) → C × TowerChoice (towersUpTo Z N) → ℝ}

/-- **`hs0`**: a record of zero ideal probability has joint weight zero. -/
theorem jointWeight_eq_zero_of_recAt (k : ℕ) (ω : JointSampleOf (towersUpTo Z N) α C)
    (h : (Z k).frag.recLaw (recAt Z k ω) = 0) : jointWeight w κ ω = 0 := by
  unfold recAt at h
  split_ifs at h with hk
  · unfold jointWeight recWeight
    rw [prod_eq_zero (mem_univ (⟨k, hk⟩ : Fin N)) h, mul_zero]
  · exact absurd h (Classical.choose_spec (Z k).frag.exists_recLaw_ne_zero)

/-- **`hΦ`**: the fault path of every tower is local stochastic of rate `p` under the joint
weight. -/
theorem isLocalStochasticSet_pathAt [Fintype α] [DecidableEq α] [Fintype C] {p : ℝ}
    (hw : IsLocalStochastic w fun _ => p)
    (hκ1 : ∀ Ψ, ∑ x, κ Ψ x = 1) (hp0 : 0 ≤ p) (k : ℕ) :
    IsLocalStochasticSet (jointWeight w κ) (pathAt Z k) p := by
  by_cases hk : k < N
  · have h : (pathAt Z k : JointSampleOf (towersUpTo Z N) α C → Finset (Z k).Loc) =
        fun ω : JointSampleOf (towersUpTo Z N) α C =>
          towerPath (Y := towersUpTo Z N) ω.1.1 (⟨k, hk⟩ : Fin N) :=
      funext fun (ω : JointSampleOf (towersUpTo Z N) α C) => by simp [pathAt, hk]
    rw [h]
    have h1 := isLocalStochasticSet_towerPath hw ⟨k, hk⟩
    have h2 := IsLocalStochasticSet.jointWeight (κ := κ) hκ1 h1
    exact h2
  · have h : (pathAt Z k : JointSampleOf (towersUpTo Z N) α C → Finset (Z k).Loc) = fun _ => ∅ :=
      funext fun (ω : JointSampleOf (towersUpTo Z N) α C) => by simp [pathAt, hk]
    rw [h]
    exact isLocalStochasticSet_empty (sum_jointWeight hw hκ1) hp0

end Stages

/-! ## The memory bits of both sectors -/

section Memory

variable {Q CX CZ : Type*} [Fintype Q] [Fintype CX] [Fintype CZ] [DecidableEq Q]
  [DecidableEq CX] [DecidableEq CZ] {S T N : ℕ} {Out : Type} {Y : Fin N → Circ Out}

/-- Decidable equality of the spacetime bits of both sectors, named so that instance search on
the bits of a quantum expander code stays within its size limit. -/
instance instDecidableEqBothBit : DecidableEq (Bit (Q ⊕ Q) (CZ ⊕ CX) T) :=
  inferInstance

/-- Decidable equality of the locations of `N` stages of both sectors, named so that instance
search on the locations of a quantum expander code stays within its size limit. -/
instance instDecidableEqBothStageLoc : DecidableEq (Σ _ : Fin N, BothLoc Q CX CZ S T) :=
  inferInstance

/-- The joint samples with Pauli faults at the locations of `N` stages of both sectors form a
finite type; named so that instance search on the samples of a quantum expander code stays
within its size limit. -/
instance instFintypeJointSampleBoth :
    Fintype (JointSample Y (Σ _ : Fin N, BothLoc Q CX CZ S T) (F2 × F2)) :=
  inferInstance

/-- The spacetime bits of stage `k` of the memory on both sectors: the bits of the `X`-error
sector (checks `HZ`) and of the `Z`-error sector (checks `HX`) flipped by the faulty locations of
the interleaved extraction circuit with the adversary's Pauli faults, side by side as bits of the
direct sum (`CircuitMemory.sumBits`). -/
noncomputable def jointBits (HX : Matrix CX Q F2) (τX : CX → Q → Fin S) (HZ : Matrix CZ Q F2)
    (τZ : CZ → Q → Fin S) (k : ℕ)
    (ω : JointSample Y (Σ _ : Fin N, BothLoc Q CX CZ S T) (F2 × F2)) :
    Finset (Bit (Q ⊕ Q) (CZ ⊕ CX) T) :=
  sumBits (stageBitsAt (xStageBits HX τX HZ τZ ω.1.1.toLeft ω.1.2.1) k)
    (stageBitsAt (zStageBits HX τX HZ τZ ω.1.1.toLeft ω.1.2.1) k)

/-- **The memory bits of both sectors are local stochastic under the joint weight**: if the
bits of each sector flipped on all stages are local stochastic of rate `ρ` under the induced law,
the bits of stage `k` of the direct sum are local stochastic of rate `√ρ + √ρ`. -/
theorem isLocalStochasticSet_jointBits (HX : Matrix CX Q F2) (τX : CX → Q → Fin S)
    (HZ : Matrix CZ Q F2) (τZ : CZ → Q → Fin S)
    {w : Finset (JointLoc Y (Σ _ : Fin N, BothLoc Q CX CZ S T)) → ℝ} {π : _ → ℝ}
    (hw : IsLocalStochastic w π)
    {κ : Finset (JointLoc Y (Σ _ : Fin N, BothLoc Q CX CZ S T)) →
      ((Σ _ : Fin N, BothLoc Q CX CZ S T) → F2 × F2) × TowerChoice Y → ℝ}
    (hκ0 : ∀ Ψ x, 0 ≤ κ Ψ x) {ρ : ℝ}
    (hX : IsLocalStochastic (inducedWeight w κ fun Ψ x => xStageBits HX τX HZ τZ Ψ.toLeft x.1)
      fun _ => ρ)
    (hZ : IsLocalStochastic (inducedWeight w κ fun Ψ x => zStageBits HX τX HZ τZ Ψ.toLeft x.1)
      fun _ => ρ) (hρ0 : 0 ≤ ρ) (k : ℕ) :
    IsLocalStochasticSet (jointWeight w κ) (jointBits HX τX HZ τZ k)
      (Real.sqrt ρ + Real.sqrt ρ) := by
  have hX1 := isLocalStochasticSet_pair_stageBitsAt hX hρ0 k
  have hZ1 := isLocalStochasticSet_pair_stageBitsAt hZ hρ0 k
  have hX2 := IsLocalStochasticSet.jointWeight_of_pair hX1
  have hZ2 := IsLocalStochasticSet.jointWeight_of_pair hZ1
  exact IsLocalStochasticSet.sumBits (jointWeight_nonneg hw hκ0) hρ0 hρ0 hX2 hZ2

/-- **The final readout on the joint sample** (Gottesman `1310.2984v3`, Section 6: the block is
finally measured transversally and the outcomes are decoded classically): the ideal final string
`final` and the logical readout `logical` are data; the readout flips are the readout bits of the
last of the `N` stages in both sectors, as for the measurements of a teleported gate
(`GateChain.stageGate`), so they come from the same noise law as the rest of the protocol. -/
noncomputable def jointReadout {K : Type*} (HX : Matrix CX Q F2) (τX : CX → Q → Fin S)
    (HZ : Matrix CZ Q F2) (τZ : CZ → Q → Fin S)
    (final : JointSample Y (Σ _ : Fin N, BothLoc Q CX CZ S T) (F2 × F2) → Symp Q F2)
    (logical : Symp Q F2 →ₗ[F2] (K → F2)) :
    GateChain.Readout (JointSample Y (Σ _ : Fin N, BothLoc Q CX CZ S T) (F2 × F2)) (Q ⊕ Q) K where
  final := final
  logical := logical
  flip ω := readFlip (jointBits HX τX HZ τZ (N - 1) ω)
  flipReg ω := readSet (jointBits HX τX HZ τZ (N - 1) ω)

end Memory

end ConstantOverheadJointNoise

/-! ## The threshold of both sectors of a quantum expander code -/

section Threshold

open CircuitMemory ConstantOverheadCircuit ConstantOverheadCircuitBoth FTQCLean.Tower
  FTQCLean.Tower.Steane

/-- The admissible rate of the spacetime bits of both sectors of `hgp H₁ H₂` with witnessed
regions and witness constant `c` (`witBitRate` of the direct sum of the two sectors: degree
`hgpSympDeg`, density `hgpSympWitDensity`, column weight `max(Δ₂', Δ₁', Δ₁, Δ₂)` and width
`hgpSympWidth`). It involves no cluster radius. -/
noncomputable def hgpSympWitBitRate (Δ₁ Δ₂ Δ₁' Δ₂' c : ℕ) : ℝ :=
  witBitRate (hgpSympDeg Δ₁ Δ₂ Δ₁' Δ₂') (hgpSympWitDensity Δ₁ Δ₂ Δ₁' Δ₂')
    (max (max Δ₂' Δ₁') (max Δ₁ Δ₂)) c (hgpSympWidth Δ₁ Δ₂ Δ₁' Δ₂')

/-- **The threshold of the chain of memory and teleported-gate stages on both sectors of a
quantum expander code** with witness constant `c` and an interleaved extraction schedule of depth
`L`. It is the smallest of four constants:

* the two spreading conditions of the sectors: the bits of the direct sum are local stochastic of
  rate `√ρ + √ρ` when those of each sector are of rate `ρ`, so each sector is run at
  `ρ = (r / 2)²` for the admissible rate `r = hgpSympWitBitRate`; a fault of the `X`-error sector
  flips at most `(Δ₁' + Δ₂' + 1)(max(Δ₂', Δ₁') + 1)` of its bits and every bit is flipped by at
  most `bothK (Δ₂ + Δ₁) (max(Δ₁, Δ₂)) L` locations, and symmetrically for the `Z`-error sector;
* the threshold `1 / (2 C(A, 2))` of the Steane tower (`levelRatio 1 p ≤ 1/2`, `A` the size
  bound of an extended rectangle; Gottesman `1310.2984v3`, Theorem 10.4 at `t = 1`);
* the rate `memResRate² / 40` at which the unencoded ancillas, of rate `√(40 p)`, are within the
  rate of the witnessed regions.

It depends on the degrees, `c` and `L` only, not on the cluster radius. -/
noncomputable def hgpSympWitThreshold (Δ₁ Δ₂ Δ₁' Δ₂' c L : ℕ) : ℝ :=
  min (min (((hgpSympWitBitRate Δ₁ Δ₂ Δ₁' Δ₂' c / 2) ^ 2) ^
        ((Δ₁' + Δ₂' + 1) * (max Δ₂' Δ₁' + 1)) / bothK (Δ₂ + Δ₁) (max Δ₁ Δ₂) L)
      (((hgpSympWitBitRate Δ₁ Δ₂ Δ₁' Δ₂' c / 2) ^ 2) ^ ((Δ₂ + Δ₁ + 1) * (max Δ₁ Δ₂ + 1)) /
        bothK (Δ₁' + Δ₂') (max Δ₂' Δ₁') L))
    (min (1 / (2 * (steane.exRecBound.choose 2 : ℝ)))
      (memResRate (hgpSympDeg Δ₁ Δ₂ Δ₁' Δ₂') (hgpSympWitDensity Δ₁ Δ₂ Δ₁' Δ₂') ^ 2 / 40))

/-- The threshold of the chain on both sectors is positive. -/
theorem hgpSympWitThreshold_pos {Δ₁ Δ₂ Δ₁' Δ₂' : ℕ} (hΔ : 1 ≤ Δ₁) (hΔ' : 1 ≤ Δ₁') (c L : ℕ) :
    0 < hgpSympWitThreshold Δ₁ Δ₂ Δ₁' Δ₂' c L := by
  have hD := one_le_hgpSympDeg (Δ₂ := Δ₂) (Δ₂' := Δ₂') hΔ hΔ'
  have h := memResRate_pos hD (hgpSympWitDensity Δ₁ Δ₂ Δ₁' Δ₂')
  have hr : 0 < hgpSympWitBitRate Δ₁ Δ₂ Δ₁' Δ₂' c := witBitRate_pos hD _ _ _ _
  unfold hgpSympWitThreshold bothK
  rw [cast_choose_exRecBound]
  exact lt_min (lt_min (by positivity) (by positivity)) (lt_min (by norm_num) (by positivity))

/-- Below the threshold the Steane tower contracts: `levelRatio 1 p ≤ 1/2`. -/
theorem levelRatio_le_of_le_hgpSympWitThreshold {Δ₁ Δ₂ Δ₁' Δ₂' c L : ℕ} {p : ℝ}
    (hp : p ≤ hgpSympWitThreshold Δ₁ Δ₂ Δ₁' Δ₂' c L) : steane.levelRatio 1 p ≤ 1 / 2 := by
  have h := hp.trans ((min_le_right _ _).trans (min_le_left _ _))
  rw [cast_choose_exRecBound] at h
  have e : steane.levelRatio 1 p = (steane.exRecBound.choose 2 : ℝ) * p := by
    simp only [Gadgets.levelRatio, pow_one]
  rw [e, cast_choose_exRecBound]
  rw [le_div_iff₀ (by norm_num)] at h
  linarith

/-- Below the threshold the unencoded ancillas are within the rate of the witnessed regions:
`√(40 p) ≤ memResRate D k`. -/
theorem sqrt_le_memResRate_of_le_hgpSympWitThreshold {Δ₁ Δ₂ Δ₁' Δ₂' c L : ℕ} {p : ℝ}
    (hp : p ≤ hgpSympWitThreshold Δ₁ Δ₂ Δ₁' Δ₂' c L) :
    Real.sqrt (40 * p) ≤
      memResRate (hgpSympDeg Δ₁ Δ₂ Δ₁' Δ₂') (hgpSympWitDensity Δ₁ Δ₂ Δ₁' Δ₂') := by
  have h := hp.trans ((min_le_right _ _).trans (min_le_right _ _))
  have h40 : 40 * p ≤
      memResRate (hgpSympDeg Δ₁ Δ₂ Δ₁' Δ₂') (hgpSympWitDensity Δ₁ Δ₂ Δ₁' Δ₂') ^ 2 := by
    linarith
  have hm : 0 ≤ memResRate (hgpSympDeg Δ₁ Δ₂ Δ₁' Δ₂') (hgpSympWitDensity Δ₁ Δ₂ Δ₁' Δ₂') := by
    unfold memResRate memQ
    positivity
  exact (Real.sqrt_le_sqrt h40).trans_eq (Real.sqrt_sq hm)

end Threshold

namespace CSSCode

open CircuitMemory SmallSetFlip ConstantOverheadCircuit ConstantOverheadCircuitBoth ComposableFT
  FTQCLean.Tower FTQCLean.Tower.Steane ConstantOverheadJointNoise

/-- The Steane unencoding towers of the ancilla preparations `X k`, at the level `n k` at stage
`k`. -/
noncomputable abbrev steaneAncTower {Q : Type} [Fintype Q] [DecidableEq Q]
    (X : ℕ → OutCirc Unit (Q ⊕ Q)) (n : ℕ → ℕ) :
    ℕ → Circ Unit :=
  fun k => (steaneUnenc.lev (X k) (n k)).circ

variable {r₁ n₁ r₂ n₂ : Type} [Fintype r₁] [Fintype n₁] [Fintype r₂] [Fintype n₂]
  [DecidableEq r₁] [DecidableEq n₁] [DecidableEq r₂] [DecidableEq n₂]

/-- The region rule of the witnessed regions of the direct sum of the two sectors of
`hgp H₁ H₂` with witness constant `c` (`CircuitMemory.witRule`; FGL, arXiv:1808.03821v1,
Lemma 19 and the proof of Theorem 1), for stages of `T` rounds. -/
noncomputable abbrev hgpSympWitRule (H₁ : Matrix r₁ n₁ F2) (H₂ : Matrix r₂ n₂ F2) (c T : ℕ) :=
  witRule (T := T) (CSSCode.sympCheck (hgpHX H₁ H₂) (hgpHZ H₁ H₂))
    (sumFlips (hgpFlipsX H₁ H₂) (hgpFlips H₁ H₂)) (CSSCode.hgp H₁ H₂).sympStab
    (checkGraph (hgpHZ H₁ H₂) (hgpHX H₁ H₂) ⊕g checkGraph (hgpHX H₁ H₂) (hgpHZ H₁ H₂)) c

open Classical in
/-- **The run of the chain of memory and teleported-gate stages on both sectors of a quantum
expander code, under one local stochastic noise law on all locations, below a threshold
independent of the decoding radius, in total variation** (Gottesman `1310.2984v3`, Main
Theorem, lines 139–154: one adversarial local stochastic noise model on the whole simulating
circuit; Sections 5 to 7, the gates by teleportation of Section 6, lines 441–502; FGL
`1808.03821`, Lemma 5, Lemma 19 (lines 906–926), Theorem 6 and the proof of Theorem 1). Let
`hgp H₁ H₂` be a quantum expander code in both orderings of the factors
(`IsLTZExpanding H₁ H₂ Δ₁ Δ₂ m₁ m₂ δ δ` for the `Z`-errors and
`IsLTZExpanding H₂ H₁ Δ₂' Δ₁' m₂' m₁' δ' δ'` for the `X`-errors, `0 ≤ δ, δ'`), with a witness
constant `c` such that `4 ≤ (1 - 16 δ) c` and `4 ≤ (1 - 16 δ') c`, and let
`1 ≤ d ≤ min(m₁, m₂) + 1`, `d ≤ min(m₂', m₁') + 1`. The protocol has `N` stages of `T` rounds of
the interleaved extraction circuit of the `X`- and `Z`-checks (schedules `τX`, `τZ` of depth
`L`), from a perfect block, decoded by small-set-flip on the direct sum of the two sectors with
the residual handed from stage to stage along the witnessed regions (`hgpSympWitRule`); every
stage `k ∈ gate`, `k < N`, is followed by a teleported gate whose Pauli-frame correction is any
linear map `Λ k` of Pauli errors preserving the stabilizers (it may mix the `X` and `Z` parts),
and whose ancilla pair is prepared by a circuit `X k` and unencoded at level `n k` of the Steane
tower; after the `N` stages the block is read out (`jointReadout`: an ideal final Pauli frame
`final` of zero syndrome, a logical readout `logical` vanishing on the stabilizers, flips the
readout bits of the last stage). The locations are the extraction locations of all stages and the
locations of all towers (`JointLoc`); the fault path has one law `w`, local stochastic of rate `p`
on all of them; the adversary chooses, with any conditional law `κ` given the fault path, a Pauli
fault at every location, acting at the faulty ones; the ideal records of the towers are
independent of the rest (`jointWeight`). If every preparation is well formed, acts on every
output qubit and measures none, every `Z`-type input error of `X k` propagates into the joint
graph subspace of `Λ k` (`h0`), `0 ≤ p ≤ hgpSympWitThreshold Δ₁ Δ₂ Δ₁' Δ₂' c L` and the ideal
gate outcomes have zero syndrome, then the law of the logical outcome of the run
(`GateChain.outcome`) is within total variation
`∑_{k < N} (T ε + [k ∈ gate] (|X k| p · levelRatio 1 p ^ (2 ^ n k - 1) + ε)) + ε` of the law of
the logical readout of the ideal final frame, `ε = 2 |Q| / (e D) · (1/2)^d / (1 - 1/2)` for the
`2 |Q|` Pauli coordinates of a block, with `D = hgpSympDeg` the degree of the direct sum of the two
sectors. The threshold does not depend on `d`, so `d` may be chosen as large as the expansion
allows. No hypothesis on the tower faults or on the readout flips remains.

The proof is `IsSSFSector.gateChain_outcome_tv_le_witnessed` for the direct sum of the two
sectors (`IsSSFSector.sum` of `isSSFSector_hgpX` and `isSSFSector_hgpZ`, witnessed rounds
`hasWitnessedRounds_hgpSymp`) with the ancilla qualities of
`GateChain.ancillaQuality_of_steaneTower`.

**Scope restriction (two sectors by a joint decoder; frame level; fresh block; Pauli tower
faults):** see the module docstring. -/
theorem hgp_sympGateChain_outcome_tv_le_of_jointNoise {H₁ : Matrix r₁ n₁ F2}
    {H₂ : Matrix r₂ n₂ F2} {Δ₁ Δ₂ m₁ m₂ Δ₁' Δ₂' m₁' m₂' : ℕ} {δ δ' : ℝ}
    (hZ : IsLTZExpanding H₁ H₂ Δ₁ Δ₂ m₁ m₂ δ δ)
    (hX' : IsLTZExpanding H₂ H₁ Δ₂' Δ₁' m₂' m₁' δ' δ') (hδ0 : 0 ≤ δ) (hδ0' : 0 ≤ δ') {c : ℕ}
    (hc : 4 ≤ (1 - 16 * δ) * c) (hc' : 4 ≤ (1 - 16 * δ') * c) {d : ℕ} (hd1 : 1 ≤ d)
    (hdZ : d ≤ min m₁ m₂ + 1) (hdX : d ≤ min m₂' m₁' + 1) {L T N : ℕ}
    (τX : r₁ × n₂ → (n₁ × n₂) ⊕ (r₁ × r₂) → Fin L)
    (τZ : n₁ × r₂ → (n₁ × n₂) ⊕ (r₁ × r₂) → Fin L)
    (Λ : ℕ → Symp ((n₁ × n₂) ⊕ (r₁ × r₂)) F2 →ₗ[F2] Symp ((n₁ × n₂) ⊕ (r₁ × r₂)) F2)
    (X : ℕ → OutCirc Unit (((n₁ × n₂) ⊕ (r₁ × r₂)) ⊕ ((n₁ × n₂) ⊕ (r₁ × r₂)))) (n : ℕ → ℕ)
    {w : Finset (JointLoc (towersUpTo (steaneAncTower X n) N)
      (Σ _ : Fin N, BothLoc ((n₁ × n₂) ⊕ (r₁ × r₂)) (r₁ × n₂) (n₁ × r₂) L T)) → ℝ} {p : ℝ}
    (hw : IsLocalStochastic w fun _ => p)
    {κ : Finset (JointLoc (towersUpTo (steaneAncTower X n) N)
        (Σ _ : Fin N, BothLoc ((n₁ × n₂) ⊕ (r₁ × r₂)) (r₁ × n₂) (n₁ × r₂) L T)) →
      ((Σ _ : Fin N, BothLoc ((n₁ × n₂) ⊕ (r₁ × r₂)) (r₁ × n₂) (n₁ × r₂) L T) → F2 × F2) ×
        TowerChoice (towersUpTo (steaneAncTower X n) N) → ℝ}
    (hκ0 : ∀ Ψ x, 0 ≤ κ Ψ x) (hκ1 : ∀ Ψ, ∑ x, κ Ψ x = 1) (hp0 : 0 ≤ p)
    (hp : p ≤ hgpSympWitThreshold Δ₁ Δ₂ Δ₁' Δ₂' c L)
    (gate : Finset ℕ)
    (hΛ : ∀ k ∈ gate, ∀ s ∈ (CSSCode.hgp H₁ H₂).sympStab, Λ k s ∈ (CSSCode.hgp H₁ H₂).sympStab)
    (hXw : ∀ k ∈ gate, (X k).circ.frag.WellFormed)
    (hXo : ∀ k ∈ gate, ∀ o, ∃ l, (X k).out o ∈ ((X k).circ.frag.op l).support)
    (hXm : ∀ k ∈ gate, ∀ o l, (X k).out o ∈ ((X k).circ.frag.op l).support →
      ¬ ((X k).circ.frag.op l).kind.IsMeas)
    (h0 : ∀ k ∈ gate, ∀ v : Symp (X k).circ.Q F2, Symp.x v = 0 →
      pairSymp (Symp.comap (X k).out ((X k).circ.frag.outFrame v 0)) ∈
        graphStab (CSSCode.sympCheck (hgpHX H₁ H₂) (hgpHZ H₁ H₂)) (CSSCode.hgp H₁ H₂).sympStab
          (Λ k))
    (idealOut : ℕ → JointSample (towersUpTo (steaneAncTower X n) N)
      (Σ _ : Fin N, BothLoc ((n₁ × n₂) ⊕ (r₁ × r₂)) (r₁ × n₂) (n₁ × r₂) L T) (F2 × F2) →
      Symp ((n₁ × n₂) ⊕ (r₁ × r₂)) F2)
    (hideal : ∀ k ω, CSSCode.sympCheck (hgpHX H₁ H₂) (hgpHZ H₁ H₂) *ᵥ idealOut k ω = 0)
    {K : Type*} [Fintype K] [DecidableEq K]
    (final : JointSample (towersUpTo (steaneAncTower X n) N)
      (Σ _ : Fin N, BothLoc ((n₁ × n₂) ⊕ (r₁ × r₂)) (r₁ × n₂) (n₁ × r₂) L T) (F2 × F2) →
      Symp ((n₁ × n₂) ⊕ (r₁ × r₂)) F2)
    (logical : Symp ((n₁ × n₂) ⊕ (r₁ × r₂)) F2 →ₗ[F2] (K → F2))
    (hℓ : ∀ s ∈ (CSSCode.hgp H₁ H₂).sympStab, logical s = 0)
    (hfin : ∀ ω, CSSCode.sympCheck (hgpHX H₁ H₂) (hgpHZ H₁ H₂) *ᵥ final ω = 0) :
    tvDist (fun x ↦ ∑ ω with (sympGateChain Λ X
          (fun ω k ↦ jointBits (hgpHX H₁ H₂) τX (hgpHZ H₁ H₂) τZ k ω) gate idealOut
          (fun _ ↦ 0) (fun _ ↦ ∅) n (pathAt (steaneAncTower X n))
          (faultAt (steaneAncTower X n)) (recAt (steaneAncTower X n))).outcome
          (CSSCode.sympCheck (hgpHX H₁ H₂) (hgpHZ H₁ H₂))
          (sumFlips (hgpFlipsX H₁ H₂) (hgpFlips H₁ H₂)) (hgpSympWitRule H₁ H₂ c T)
          (jointReadout (hgpHX H₁ H₂) τX (hgpHZ H₁ H₂) τZ final logical) N ω = x,
          jointWeight w κ ω)
        (fun x ↦ ∑ ω with logical (final ω) = x, jointWeight w κ ω) ≤
      ∑ k ∈ range N, (T * memPeierls (Fintype.card (((n₁ × n₂) ⊕ (r₁ × r₂)) ⊕
          ((n₁ × n₂) ⊕ (r₁ × r₂)))) (hgpSympDeg Δ₁ Δ₂ Δ₁' Δ₂') d +
        if k ∈ gate then
          Fintype.card (X k).circ.Loc * (p * steane.levelRatio 1 p ^ (2 ^ n k - 1)) +
            memPeierls (Fintype.card (((n₁ × n₂) ⊕ (r₁ × r₂)) ⊕ ((n₁ × n₂) ⊕ (r₁ × r₂))))
              (hgpSympDeg Δ₁ Δ₂ Δ₁' Δ₂') d
        else 0) +
        memPeierls (Fintype.card (((n₁ × n₂) ⊕ (r₁ × r₂)) ⊕ ((n₁ × n₂) ⊕ (r₁ × r₂))))
          (hgpSympDeg Δ₁ Δ₂ Δ₁' Δ₂') d := by
  -- weights of the checks
  have hc₁ : H₁.ColWeightLe Δ₁ := fun j ↦ (hZ.col_weight₁ j).le
  have hr₂ : H₂.RowWeightLe Δ₂ := fun i ↦ (hZ.row_weight₂ i).le
  have hr₁ : H₁.RowWeightLe Δ₁' := fun i ↦ (hX'.row_weight₂ i).le
  have hc₂ : H₂.ColWeightLe Δ₂' := fun j ↦ (hX'.col_weight₁ j).le
  have hcX : (hgpHX H₁ H₂).ColWeightLe (max Δ₁ Δ₂) := colWeightLe_hgpHX hc₁ hr₂
  have hrX : (hgpHX H₁ H₂).RowWeightLe (Δ₁' + Δ₂') := rowWeightLe_hgpHX hr₁ hc₂
  have hcZ : (hgpHZ H₁ H₂).ColWeightLe (max Δ₂' Δ₁') := colWeightLe_hgpHZ hr₁ hc₂
  have hrZ : (hgpHZ H₁ H₂).RowWeightLe (Δ₂ + Δ₁) := rowWeightLe_hgpHZ hc₁ hr₂
  -- the sector of both error types and its witnessed rounds
  have hH := (isSSFSector_hgpX hX' hc₁ hr₂ hZ.pos₂).sum (isSSFSector_hgpZ hZ hr₁ hc₂ hX'.pos₂)
  have hwit := hasWitnessedRounds_hgpSymp hZ hX' hδ0 hδ0' hc hc' hdZ hdX
  have hD1 : 1 ≤ hgpSympDeg Δ₁ Δ₂ Δ₁' Δ₂' := one_le_hgpSympDeg hZ.pos₁ hX'.pos₂
  obtain ⟨-, -, -, -, -, hB0', hB1', -⟩ := witRates_spec (b := max (max Δ₂' Δ₁') (max Δ₁ Δ₂))
    (c := c) (V' := hgpSympWidth Δ₁ Δ₂ Δ₁' Δ₂') hD1 (one_le_hgpSympWitDensity Δ₁ Δ₂ Δ₁' Δ₂')
  set B := hgpSympWitBitRate Δ₁ Δ₂ Δ₁' Δ₂' c with hBdef
  have hB0 : 0 ≤ B := hB0'
  have hB1 : B ≤ 1 := hB1'
  set ρ := (B / 2) ^ 2 with hρdef
  have hρ0 : 0 ≤ ρ := by positivity
  have hρ1 : ρ ≤ 1 := by
    rw [hρdef]
    exact pow_le_one₀ (by positivity) (by linarith)
  have hsq : Real.sqrt ρ + Real.sqrt ρ = B := by
    rw [hρdef, Real.sqrt_sq (by positivity)]
    ring
  -- bounded spreading in each sector
  have hp1 := hp.trans (min_le_left _ _)
  have hKX : (bothK (Δ₂ + Δ₁) (max Δ₁ Δ₂) L : ℝ) * p ≤
      ρ ^ ((Δ₁' + Δ₂' + 1) * (max Δ₂' Δ₁' + 1)) := by
    have hK : (0 : ℝ) < bothK (Δ₂ + Δ₁) (max Δ₁ Δ₂) L := by unfold bothK; positivity
    have h := (hp1.trans (min_le_left _ _))
    rw [le_div_iff₀ hK] at h
    linarith
  have hKZ : (bothK (Δ₁' + Δ₂') (max Δ₂' Δ₁') L : ℝ) * p ≤
      ρ ^ ((Δ₂ + Δ₁ + 1) * (max Δ₁ Δ₂ + 1)) := by
    have hK : (0 : ℝ) < bothK (Δ₁' + Δ₂') (max Δ₂' Δ₁') L := by unfold bothK; positivity
    have h := (hp1.trans (min_le_right _ _))
    rw [le_div_iff₀ hK] at h
    linarith
  have hLSX := isLocalStochastic_inducedWeight_toLeft hw hκ0 hκ1
    (secStageSpread (hgpHZ H₁ H₂) τZ (hgpHX H₁ H₂) τX swapLoc)
    (E := fun Ψ x => xStageBits (hgpHX H₁ H₂) τX (hgpHZ H₁ H₂) τZ Ψ x.1)
    (fun Ψ x => secStageBits_subset _ _ _ _ _ _ Ψ x.1)
    (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
    (card_secStageSpread_le hcZ τZ hrX τX swapLoc) (card_secStageTouch_le hrZ τZ hcX τX swapLoc)
    hp0 hρ0 hρ1 hKX
  have hLSZ := isLocalStochastic_inducedWeight_toLeft hw hκ0 hκ1
    (secStageSpread (hgpHX H₁ H₂) τX (hgpHZ H₁ H₂) τZ (Equiv.refl _))
    (E := fun Ψ x => zStageBits (hgpHX H₁ H₂) τX (hgpHZ H₁ H₂) τZ Ψ x.1)
    (fun Ψ x => secStageBits_subset _ _ _ _ _ _ Ψ x.1)
    (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
    (card_secStageSpread_le hcX τX hrZ τZ (Equiv.refl _))
    (card_secStageTouch_le hrX τX hcZ τZ (Equiv.refl _)) hp0 hρ0 hρ1 hKZ
  have hW0 := jointWeight_nonneg hw hκ0
  have hW1 := sum_jointWeight hw hκ1
  have hbits : ∀ k, IsLocalStochasticSet (jointWeight w κ)
      (jointBits (hgpHX H₁ H₂) τX (hgpHZ H₁ H₂) τZ k) B := fun k ↦ by
    rw [← hsq]
    exact isLocalStochasticSet_jointBits _ τX _ τZ hw hκ0 hLSX hLSZ hρ0 k
  have hflip : IsLocalStochasticSet (jointWeight w κ)
      (jointReadout (hgpHX H₁ H₂) τX (hgpHZ H₁ H₂) τZ final logical).flipReg
      (memResRate (hgpSympDeg Δ₁ Δ₂ Δ₁' Δ₂') (hgpSympWitDensity Δ₁ Δ₂ Δ₁' Δ₂')) :=
    (isLocalStochasticSet_comp (X := readSet) (jointBits (hgpHX H₁ H₂) τX (hgpHZ H₁ H₂) τZ (N - 1))
      (isLocalStochasticSet_readSet ((hbits (N - 1)).isLocalStochastic hW0 hW1))).mono_rate
      hB0 (witBitRate_le_memResRate _ _ _ _ _)
  set γ := sympGateChain Λ X (fun ω k ↦ jointBits (hgpHX H₁ H₂) τX (hgpHZ H₁ H₂) τZ k ω) gate
    idealOut (fun _ ↦ 0) (fun _ ↦ ∅) n (pathAt (steaneAncTower X n))
    (faultAt (steaneAncTower X n)) (recAt (steaneAncTower X n)) with hγ
  have hanc := γ.ancillaQuality_of_steaneTower hW0
    (fun k ↦ graphStab (CSSCode.sympCheck (hgpHX H₁ H₂) (hgpHZ H₁ H₂))
      (CSSCode.hgp H₁ H₂).sympStab (Λ k)) X n hXw hXo hXm h0
    (pathAt (steaneAncTower X n)) (faultAt (steaneAncTower X n)) (recAt (steaneAncTower X n))
    (fun k _ ω ↦ adm_faultAt k ω) (fun k _ ω h ↦ jointWeight_eq_zero_of_recAt k ω h) hp0
    (fun k _ ↦ isLocalStochasticSet_pathAt hw hκ1 hp0 k)
    (levelRatio_le_of_le_hgpSympWitThreshold hp) (sqrt_le_memResRate_of_le_hgpSympWitThreshold hp)
    (memResRate_le_one hD1 _) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
  have h := hH.gateChain_outcome_tv_le_witnessed hwit
    (hgpSympDensity_le_hgpSympWitDensity Δ₁ Δ₂ Δ₁' Δ₂') hd1 (by omega) hW0 hW1 γ hbits hB0 le_rfl
    (isLocalStochasticSet_empty hW1 (memResRate_pos hD1 _).le) hideal
    (fun k hk ↦ isPairStab_graphStab (hΛ k hk)) _ hanc
    (jointReadout (hgpHX H₁ H₂) τX (hgpHZ H₁ H₂) τZ final logical) hℓ hfin
    (fun _ _ h ↦ mem_readSet_of_readFlip_ne_zero h) hflip N
  rw [sum_filter_eq_zero_of_forall fun ω h ↦ h (isSupportedMod_zero _ _), zero_add] at h
  exact h

/-- The ancilla preparations `cssGate (hgpHX H₁ H₂) C_Z (Lz k)` of logical CSS gates on
`hgp H₁ H₂` whose action on `Z`-type operators is `Lz k`. -/
noncomputable abbrev hgpCSSPrep (H₁ : Matrix r₁ n₁ F2) (H₂ : Matrix r₂ n₂ F2)
    (Lz : ℕ → ((n₁ × n₂) ⊕ (r₁ × r₂) → F2) →ₗ[F2] ((n₁ × n₂) ⊕ (r₁ × r₂) → F2)) :
    ℕ → OutCirc Unit (((n₁ × n₂) ⊕ (r₁ × r₂)) ⊕ ((n₁ × n₂) ⊕ (r₁ × r₂))) :=
  fun k ↦ cssGate (hgpHX H₁ H₂) (CSSCode.hgp H₁ H₂).C_Z (Lz k)

/-- The ancilla preparations of the logical controlled-NOT within one block at every stage. -/
noncomputable abbrev hgpCnotPrep (H₁ : Matrix r₁ n₁ F2) (H₂ : Matrix r₂ n₂ F2)
    (xt zc : (n₁ × n₂) ⊕ (r₁ × r₂) → F2) :
    ℕ → OutCirc Unit (((n₁ × n₂) ⊕ (r₁ × r₂)) ⊕ ((n₁ × n₂) ⊕ (r₁ × r₂))) :=
  hgpCSSPrep H₁ H₂ fun _ ↦ logicalCnotZ xt zc

open Classical in
/-- **The run on both sectors for logical CSS gates** (Gottesman `1310.2984v3`, Section 6,
lines 441–449; FGL `1808.03821`, Section 4). The run of
`hgp_sympGateChain_outcome_tv_le_of_jointNoise` whose gate of stage `k` acts by `Lx k` on
`X`-type and by `Lz k` on `Z`-type operators, a frame pair (`IsCSSFramePair`), with the ancilla
prepared by `cssGate (hgpHX H₁ H₂) C_Z (Lz k)` (`hgpCSSPrep`): the corrections preserve the
stabilizers (`cssFrame_mem_sympStab`), the circuit hypotheses are `cssState_wellFormed`,
`cssState_out_mem` and `cssState_not_isMeas`, and `h0` is `cssGate_h0_symp` with the kernels of
the check matrices (`hgpHX_mulVec_eq_zero_iff`, `hgpHZ_mulVec_eq_zero_iff`).

**Scope restriction (two sectors by a joint decoder; frame level; fresh block; Pauli tower
faults):** see the module docstring. -/
theorem hgp_cssGateChain_outcome_tv_le_of_jointNoise {H₁ : Matrix r₁ n₁ F2}
    {H₂ : Matrix r₂ n₂ F2} {Δ₁ Δ₂ m₁ m₂ Δ₁' Δ₂' m₁' m₂' : ℕ} {δ δ' : ℝ}
    (hZ : IsLTZExpanding H₁ H₂ Δ₁ Δ₂ m₁ m₂ δ δ)
    (hX' : IsLTZExpanding H₂ H₁ Δ₂' Δ₁' m₂' m₁' δ' δ') (hδ0 : 0 ≤ δ) (hδ0' : 0 ≤ δ') {c : ℕ}
    (hc : 4 ≤ (1 - 16 * δ) * c) (hc' : 4 ≤ (1 - 16 * δ') * c) {d : ℕ} (hd1 : 1 ≤ d)
    (hdZ : d ≤ min m₁ m₂ + 1) (hdX : d ≤ min m₂' m₁' + 1) {L T N : ℕ}
    (τX : r₁ × n₂ → (n₁ × n₂) ⊕ (r₁ × r₂) → Fin L)
    (τZ : n₁ × r₂ → (n₁ × n₂) ⊕ (r₁ × r₂) → Fin L)
    (Lx Lz : ℕ → ((n₁ × n₂) ⊕ (r₁ × r₂) → F2) →ₗ[F2] ((n₁ × n₂) ⊕ (r₁ × r₂) → F2)) (n : ℕ → ℕ)
    {w : Finset (JointLoc (towersUpTo (steaneAncTower (hgpCSSPrep H₁ H₂ Lz) n) N)
      (Σ _ : Fin N, BothLoc ((n₁ × n₂) ⊕ (r₁ × r₂)) (r₁ × n₂) (n₁ × r₂) L T)) → ℝ} {p : ℝ}
    (hw : IsLocalStochastic w fun _ => p)
    {κ : Finset (JointLoc (towersUpTo (steaneAncTower (hgpCSSPrep H₁ H₂ Lz) n) N)
        (Σ _ : Fin N, BothLoc ((n₁ × n₂) ⊕ (r₁ × r₂)) (r₁ × n₂) (n₁ × r₂) L T)) →
      ((Σ _ : Fin N, BothLoc ((n₁ × n₂) ⊕ (r₁ × r₂)) (r₁ × n₂) (n₁ × r₂) L T) → F2 × F2) ×
        TowerChoice (towersUpTo (steaneAncTower (hgpCSSPrep H₁ H₂ Lz) n) N) → ℝ}
    (hκ0 : ∀ Ψ x, 0 ≤ κ Ψ x) (hκ1 : ∀ Ψ, ∑ x, κ Ψ x = 1) (hp0 : 0 ≤ p)
    (hp : p ≤ hgpSympWitThreshold Δ₁ Δ₂ Δ₁' Δ₂' c L)
    (gate : Finset ℕ)
    (hLL : ∀ k ∈ gate, IsCSSFramePair (CSSCode.hgp H₁ H₂) (Lx k) (Lz k))
    (idealOut : ℕ → JointSample (towersUpTo (steaneAncTower (hgpCSSPrep H₁ H₂ Lz) n) N)
      (Σ _ : Fin N, BothLoc ((n₁ × n₂) ⊕ (r₁ × r₂)) (r₁ × n₂) (n₁ × r₂) L T) (F2 × F2) →
      Symp ((n₁ × n₂) ⊕ (r₁ × r₂)) F2)
    (hideal : ∀ k ω, CSSCode.sympCheck (hgpHX H₁ H₂) (hgpHZ H₁ H₂) *ᵥ idealOut k ω = 0)
    {K : Type*} [Fintype K] [DecidableEq K]
    (final : JointSample (towersUpTo (steaneAncTower (hgpCSSPrep H₁ H₂ Lz) n) N)
      (Σ _ : Fin N, BothLoc ((n₁ × n₂) ⊕ (r₁ × r₂)) (r₁ × n₂) (n₁ × r₂) L T) (F2 × F2) →
      Symp ((n₁ × n₂) ⊕ (r₁ × r₂)) F2)
    (logical : Symp ((n₁ × n₂) ⊕ (r₁ × r₂)) F2 →ₗ[F2] (K → F2))
    (hℓ : ∀ s ∈ (CSSCode.hgp H₁ H₂).sympStab, logical s = 0)
    (hfin : ∀ ω, CSSCode.sympCheck (hgpHX H₁ H₂) (hgpHZ H₁ H₂) *ᵥ final ω = 0) :
    tvDist (fun x ↦ ∑ ω with (sympGateChain (fun k ↦ cssFrame (Lx k) (Lz k))
          (hgpCSSPrep H₁ H₂ Lz)
          (fun ω k ↦ jointBits (hgpHX H₁ H₂) τX (hgpHZ H₁ H₂) τZ k ω) gate idealOut
          (fun _ ↦ 0) (fun _ ↦ ∅) n (pathAt (steaneAncTower (hgpCSSPrep H₁ H₂ Lz) n))
          (faultAt (steaneAncTower (hgpCSSPrep H₁ H₂ Lz) n))
          (recAt (steaneAncTower (hgpCSSPrep H₁ H₂ Lz) n))).outcome
          (CSSCode.sympCheck (hgpHX H₁ H₂) (hgpHZ H₁ H₂))
          (sumFlips (hgpFlipsX H₁ H₂) (hgpFlips H₁ H₂)) (hgpSympWitRule H₁ H₂ c T)
          (jointReadout (hgpHX H₁ H₂) τX (hgpHZ H₁ H₂) τZ final logical) N ω = x,
          jointWeight w κ ω)
        (fun x ↦ ∑ ω with logical (final ω) = x, jointWeight w κ ω) ≤
      ∑ k ∈ range N, (T * memPeierls (Fintype.card (((n₁ × n₂) ⊕ (r₁ × r₂)) ⊕
          ((n₁ × n₂) ⊕ (r₁ × r₂)))) (hgpSympDeg Δ₁ Δ₂ Δ₁' Δ₂') d +
        if k ∈ gate then
          Fintype.card (hgpCSSPrep H₁ H₂ Lz k).circ.Loc *
              (p * steane.levelRatio 1 p ^ (2 ^ n k - 1)) +
            memPeierls (Fintype.card (((n₁ × n₂) ⊕ (r₁ × r₂)) ⊕ ((n₁ × n₂) ⊕ (r₁ × r₂))))
              (hgpSympDeg Δ₁ Δ₂ Δ₁' Δ₂') d
        else 0) +
        memPeierls (Fintype.card (((n₁ × n₂) ⊕ (r₁ × r₂)) ⊕ ((n₁ × n₂) ⊕ (r₁ × r₂))))
          (hgpSympDeg Δ₁ Δ₂ Δ₁' Δ₂') d :=
  hgp_sympGateChain_outcome_tv_le_of_jointNoise hZ hX' hδ0 hδ0' hc hc' hd1 hdZ hdX τX τZ _ _ n hw
    hκ0 hκ1 hp0 hp gate (fun k hk ↦ cssFrame_mem_sympStab (hLL k hk))
    (fun _ _ ↦ cssState_wellFormed _) (fun _ _ ↦ cssState_out_mem _)
    (fun _ _ ↦ cssState_not_isMeas _)
    (fun k hk ↦ cssGate_h0_symp _ (hgpHX_mulVec_eq_zero_iff H₁ H₂)
      (hgpHZ_mulVec_eq_zero_iff H₁ H₂) (hLL k hk)) idealOut hideal final logical hℓ hfin

open Classical in
/-- **The run on both sectors for a non-identity gate: the logical controlled-NOT within one
block** (Gottesman `1310.2984v3`, Section 6, line 443; FGL `1808.03821`, Section 4). The run of
`hgp_cssGateChain_outcome_tv_le_of_jointNoise` with the logical controlled-NOT at every gate
stage, acting by `logicalCnotX xt zc` on `X`-type and by `logicalCnotZ xt zc` on `Z`-type
operators, for a logical `X` operator `xt ∈ C_Z^⊥` of the target and a logical `Z` operator
`zc ∈ C_X^⊥` of the control with `xt ⬝ᵥ zc = 0` (`isCSSFramePair_logicalCnot`); for nonzero
`xt` and `zc` the gate is not the identity (`logicalCnotZ_ne_id`).

**Scope restriction (two sectors by a joint decoder; frame level; fresh block; Pauli tower
faults):** see the module docstring. -/
theorem hgp_logicalCnotChain_outcome_tv_le_of_jointNoise {H₁ : Matrix r₁ n₁ F2}
    {H₂ : Matrix r₂ n₂ F2} {Δ₁ Δ₂ m₁ m₂ Δ₁' Δ₂' m₁' m₂' : ℕ} {δ δ' : ℝ}
    (hZ : IsLTZExpanding H₁ H₂ Δ₁ Δ₂ m₁ m₂ δ δ)
    (hX' : IsLTZExpanding H₂ H₁ Δ₂' Δ₁' m₂' m₁' δ' δ') (hδ0 : 0 ≤ δ) (hδ0' : 0 ≤ δ') {c : ℕ}
    (hc : 4 ≤ (1 - 16 * δ) * c) (hc' : 4 ≤ (1 - 16 * δ') * c) {d : ℕ} (hd1 : 1 ≤ d)
    (hdZ : d ≤ min m₁ m₂ + 1) (hdX : d ≤ min m₂' m₁' + 1) {L T N : ℕ}
    (τX : r₁ × n₂ → (n₁ × n₂) ⊕ (r₁ × r₂) → Fin L)
    (τZ : n₁ × r₂ → (n₁ × n₂) ⊕ (r₁ × r₂) → Fin L)
    {xt zc : (n₁ × n₂) ⊕ (r₁ × r₂) → F2} (hxt : xt ∈ (CSSCode.hgp H₁ H₂).C_Z.dual)
    (hzc : zc ∈ (CSSCode.hgp H₁ H₂).C_X.dual) (hxz : xt ⬝ᵥ zc = 0) (n : ℕ → ℕ)
    {w : Finset (JointLoc (towersUpTo (steaneAncTower (hgpCnotPrep H₁ H₂ xt zc) n) N)
      (Σ _ : Fin N, BothLoc ((n₁ × n₂) ⊕ (r₁ × r₂)) (r₁ × n₂) (n₁ × r₂) L T)) → ℝ} {p : ℝ}
    (hw : IsLocalStochastic w fun _ => p)
    {κ : Finset (JointLoc (towersUpTo (steaneAncTower (hgpCnotPrep H₁ H₂ xt zc) n) N)
        (Σ _ : Fin N, BothLoc ((n₁ × n₂) ⊕ (r₁ × r₂)) (r₁ × n₂) (n₁ × r₂) L T)) →
      ((Σ _ : Fin N, BothLoc ((n₁ × n₂) ⊕ (r₁ × r₂)) (r₁ × n₂) (n₁ × r₂) L T) → F2 × F2) ×
        TowerChoice (towersUpTo (steaneAncTower (hgpCnotPrep H₁ H₂ xt zc) n) N) → ℝ}
    (hκ0 : ∀ Ψ x, 0 ≤ κ Ψ x) (hκ1 : ∀ Ψ, ∑ x, κ Ψ x = 1) (hp0 : 0 ≤ p)
    (hp : p ≤ hgpSympWitThreshold Δ₁ Δ₂ Δ₁' Δ₂' c L)
    (gate : Finset ℕ)
    (idealOut : ℕ →
      JointSample (towersUpTo (steaneAncTower (hgpCnotPrep H₁ H₂ xt zc) n) N)
      (Σ _ : Fin N, BothLoc ((n₁ × n₂) ⊕ (r₁ × r₂)) (r₁ × n₂) (n₁ × r₂) L T) (F2 × F2) →
      Symp ((n₁ × n₂) ⊕ (r₁ × r₂)) F2)
    (hideal : ∀ k ω, CSSCode.sympCheck (hgpHX H₁ H₂) (hgpHZ H₁ H₂) *ᵥ idealOut k ω = 0)
    {K : Type*} [Fintype K] [DecidableEq K]
    (final : JointSample (towersUpTo (steaneAncTower (hgpCnotPrep H₁ H₂ xt zc) n) N)
      (Σ _ : Fin N, BothLoc ((n₁ × n₂) ⊕ (r₁ × r₂)) (r₁ × n₂) (n₁ × r₂) L T) (F2 × F2) →
      Symp ((n₁ × n₂) ⊕ (r₁ × r₂)) F2)
    (logical : Symp ((n₁ × n₂) ⊕ (r₁ × r₂)) F2 →ₗ[F2] (K → F2))
    (hℓ : ∀ s ∈ (CSSCode.hgp H₁ H₂).sympStab, logical s = 0)
    (hfin : ∀ ω, CSSCode.sympCheck (hgpHX H₁ H₂) (hgpHZ H₁ H₂) *ᵥ final ω = 0) :
    tvDist (fun x ↦ ∑ ω with (sympGateChain
          (fun _ ↦ cssFrame (logicalCnotX xt zc) (logicalCnotZ xt zc))
          (hgpCnotPrep H₁ H₂ xt zc)
          (fun ω k ↦ jointBits (hgpHX H₁ H₂) τX (hgpHZ H₁ H₂) τZ k ω) gate idealOut
          (fun _ ↦ 0) (fun _ ↦ ∅) n (pathAt (steaneAncTower (hgpCnotPrep H₁ H₂ xt zc) n))
          (faultAt (steaneAncTower (hgpCnotPrep H₁ H₂ xt zc) n))
          (recAt (steaneAncTower (hgpCnotPrep H₁ H₂ xt zc) n))).outcome
          (CSSCode.sympCheck (hgpHX H₁ H₂) (hgpHZ H₁ H₂))
          (sumFlips (hgpFlipsX H₁ H₂) (hgpFlips H₁ H₂)) (hgpSympWitRule H₁ H₂ c T)
          (jointReadout (hgpHX H₁ H₂) τX (hgpHZ H₁ H₂) τZ final logical) N ω = x,
          jointWeight w κ ω)
        (fun x ↦ ∑ ω with logical (final ω) = x, jointWeight w κ ω) ≤
      ∑ k ∈ range N, (T * memPeierls (Fintype.card (((n₁ × n₂) ⊕ (r₁ × r₂)) ⊕
          ((n₁ × n₂) ⊕ (r₁ × r₂)))) (hgpSympDeg Δ₁ Δ₂ Δ₁' Δ₂') d +
        if k ∈ gate then
          Fintype.card (hgpCnotPrep H₁ H₂ xt zc k).circ.Loc *
              (p * steane.levelRatio 1 p ^ (2 ^ n k - 1)) +
            memPeierls (Fintype.card (((n₁ × n₂) ⊕ (r₁ × r₂)) ⊕ ((n₁ × n₂) ⊕ (r₁ × r₂))))
              (hgpSympDeg Δ₁ Δ₂ Δ₁' Δ₂') d
        else 0) +
        memPeierls (Fintype.card (((n₁ × n₂) ⊕ (r₁ × r₂)) ⊕ ((n₁ × n₂) ⊕ (r₁ × r₂))))
          (hgpSympDeg Δ₁ Δ₂ Δ₁' Δ₂') d :=
  hgp_cssGateChain_outcome_tv_le_of_jointNoise hZ hX' hδ0 hδ0' hc hc' hd1 hdZ hdX τX τZ
    (fun _ ↦ logicalCnotX xt zc) (fun _ ↦ logicalCnotZ xt zc) n hw hκ0 hκ1 hp0 hp gate
    (fun _ _ ↦ isCSSFramePair_logicalCnot _ hxt hzc hxz) idealOut hideal final logical hℓ hfin

end CSSCode
