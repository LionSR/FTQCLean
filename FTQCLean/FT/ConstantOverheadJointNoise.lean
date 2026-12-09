/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.CSSGateTower
import FTQCLean.FT.Tower.Register.Circuit
import FTQCLean.FT.Tower.Post.SelLevelSite

/-!
# One local stochastic noise law on the memory stages and the ancilla towers

Gottesman's Main Theorem (`arXiv:1310.2984v3`, Theorem `thm:main`, lines 139–154) assumes one
adversarial local stochastic noise model of rate `p` on the whole simulating circuit. The chain
of memory and teleported-gate stages with ancillas from the Steane unencoding tower
(`cssGateChain`, `FT/Tower/CSSGateTower.lean`) takes the faults of the towers as separate random
variables: for each gate stage `k`, a fault path `Φ k`, faults `F k` and records `s k` on a
probability space, with three hypotheses on them (`hadm`: the faults are admissible on the fault
path; `hs0`: records of zero ideal probability have probability zero; `hΦ`: the fault path is
local stochastic of rate `p`). This file builds that probability space from one noise law.

The locations of the protocol are the extraction locations of the `N` memory stages together
with the locations of the `N` Steane unencoding towers (`JointLoc`). A sample is

* a fault path `Ψ`, a set of locations, of law `w`, local stochastic of rate `p` on all
  locations;
* the adversary's choice, of conditional law `κ Ψ` given the fault path: what every extraction
  location does when it is faulty (a bit), and a Pauli operator on the qubits of every tower
  location (`TowerChoice`); only the choices at faulty locations act (`stageConfig`,
  `towerFault`);
* the ideal record of every tower, independent of the rest, of law the product of the ideal
  record laws (`recWeight`). The noisy record of a tower with faults `F` is the ideal record
  plus the flip of `F` (`FTQCLean.Tower.Circ.out_eq`), so sampling the ideal record
  independently of the faults gives the outcome law of the noisy tower.

The weight of a sample is `jointWeight w κ`. The fault path of a tower is the restriction of the
global fault path to its locations (`towerPath`), and its faults are the adversary's Pauli
choices there, admissible by construction (`adm_towerFault`). The memory bits are local
stochastic by bounded spreading (the tower locations spread onto no memory bit), the restriction
of `Ψ` to a tower is local stochastic of rate `p`, and the record factor gives `hs0`. The final
transversal readout has no separate locations: its flips are the readout bits of the last stage
(`jointReadout`), as for the measurements of a teleported gate, so their law is derived from the
same noise law.

## Main statements

* `ConstantOverheadJointNoise.isLocalStochastic_inducedWeight_toLeft`: bounded spreading of the
  locations of the left summand, the right summand spreading onto nothing.
* `ConstantOverheadJointNoise.isLocalStochasticSet_pathAt`,
  `ConstantOverheadJointNoise.adm_faultAt`,
  `ConstantOverheadJointNoise.jointWeight_eq_zero_of_recAt`: the three tower hypotheses.
* `CSSCode.hgp_cssGateChain_outcome_tv_le_of_jointNoise`: the law of the logical outcome of the
  chain on `hgp H₁ H₂` whose gate of stage `k` uses the ancilla `cssGate (hgpHX H₁ H₂) C_Z (Lc k)`
  for any linear corrections `Lc k` preserving `C_Z`, under one local stochastic noise law on all
  locations of the protocol, in total variation from the law of the ideal logical outcome.
* `CSSCode.hgp_logicalCnotChain_outcome_tv_le_of_jointNoise`: the instance with the logical
  controlled-NOT within one block at every gate stage, not the identity gate
  (`FTQCLean.Tower.logicalCnotZ_ne_id`).

**Scope restriction (one sector; frame level; fresh block; Pauli tower faults; radius-dependent
threshold):** the statement concerns the `Z`-error sector only (the one-sector restriction of
`FT/ConstantOverheadGate.lean`) and the propagation of Pauli frames: the ideal run is
represented by its ideal outcome strings as data of zero syndrome, and that
`cssGate H C_Z (Lc k)` prepares the state `(I ⊗ Ū)|Φ̄⟩` is not proved
(`docs/paper-gaps/gottesman_unencoding.tex`). The memory block starts perfect (no initial error
and an empty initial region): the initial preparation of the encoded data is not part of the
noisy circuit. As in the tower (`FTQCLean.Tower.pauliModel`), the faults of the tower locations
are Pauli operators on the qubits of their locations; the adversary chooses them, as the bits of
the extraction locations, as a function of the fault path only, not of the records. The
teleportation circuit and the final readout have no separate locations: their readout flips are
the readout bits of a stage. The threshold `hgpMemoryThreshold` depends on the decoding radius
`d`, so the statement is not of the form of the Main Theorem with `ε` and `k₀`.
-/

open Finset Matrix

namespace ConstantOverheadJointNoise

open ConstantOverheadCircuit SmallSetFlip CircuitMemory FTQCLean.Tower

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

/-- **The sample space of the joint noise**: a fault path on all locations, the adversary's
choices (a value in `V` at every memory location, such as a Pauli fault `(x, z) ∈ F2 × F2`, and
a Pauli operator at every tower location), and the ideal records of the towers. -/
def JointSample : Type _ :=
  (Finset (JointLoc Y α) × ((α → V) × TowerChoice Y)) × TowerRec Y

instance instFintypeTowerChoice : Fintype (TowerChoice Y) :=
  inferInstanceAs (Fintype ((k : Fin N) → (l : (Y k).Loc) →
    {v : Symp (Y k).Q F2 // Symp.support v ⊆ ((Y k).frag.op l).support}))

instance instFintypeTowerRec : Fintype (TowerRec Y) :=
  inferInstanceAs (Fintype ((k : Fin N) → (Y k).Loc → F2))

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

variable {Out : Type} (Z : ℕ → Circ Out) (N : ℕ) {α V : Type*}

/-- The towers of the first `N` stages of a family of circuits indexed by the stages. -/
abbrev towersUpTo : Fin N → Circ Out := fun k => Z k

variable {N}

/-- The fault path of the tower of stage `k` (empty for `k ≥ N`). -/
noncomputable def pathAt (k : ℕ) (ω : JointSample (towersUpTo Z N) α V) : Finset (Z k).Loc :=
  if h : k < N then towerPath ω.1.1 (⟨k, h⟩ : Fin N) else ∅

/-- The faults of the tower of stage `k` (none for `k ≥ N`). -/
noncomputable def faultAt (k : ℕ) (ω : JointSample (towersUpTo Z N) α V) :
    (Z k).Loc → Symp (Z k).Q F2 :=
  if h : k < N then towerFault ω.1.1 ω.1.2.2 (⟨k, h⟩ : Fin N) else 0

/-- The ideal record of the tower of stage `k` (for `k ≥ N`, a fixed record of nonzero ideal
probability). -/
noncomputable def recAt (k : ℕ) (ω : JointSample (towersUpTo Z N) α V) : (Z k).Loc → F2 :=
  if h : k < N then ω.2 (⟨k, h⟩ : Fin N) else Classical.choose (Z k).frag.exists_recLaw_ne_zero

variable {Z}

/-- **`hadm`**: the faults of every tower are admissible on its fault path. -/
theorem adm_faultAt (k : ℕ) (ω : JointSample (towersUpTo Z N) α V) :
    (Z k).frag.Adm (pathAt Z k ω) (faultAt Z k ω) := by
  unfold pathAt faultAt
  split_ifs with h
  · exact adm_towerFault (Y := towersUpTo Z N) ω.1.1 ω.1.2.2 ⟨k, h⟩
  · exact (Z k).frag.adm_zero ∅

variable {w : Finset (JointLoc (towersUpTo Z N) α) → ℝ}
  {κ : Finset (JointLoc (towersUpTo Z N) α) → (α → V) × TowerChoice (towersUpTo Z N) → ℝ}

/-- **`hs0`**: a record of zero ideal probability has joint weight zero. -/
theorem jointWeight_eq_zero_of_recAt (k : ℕ) (ω : JointSample (towersUpTo Z N) α V)
    (h : (Z k).frag.recLaw (recAt Z k ω) = 0) : jointWeight w κ ω = 0 := by
  unfold recAt at h
  split_ifs at h with hk
  · unfold jointWeight recWeight
    rw [prod_eq_zero (mem_univ (⟨k, hk⟩ : Fin N)) h, mul_zero]
  · exact absurd h (Classical.choose_spec (Z k).frag.exists_recLaw_ne_zero)

/-- **`hΦ`**: the fault path of every tower is local stochastic of rate `p` under the joint
weight. -/
theorem isLocalStochasticSet_pathAt [Fintype α] [DecidableEq α] [Fintype V] {p : ℝ}
    (hw : IsLocalStochastic w fun _ => p)
    (hκ1 : ∀ Ψ, ∑ x, κ Ψ x = 1) (hp0 : 0 ≤ p) (k : ℕ) :
    IsLocalStochasticSet (jointWeight w κ) (pathAt Z k) p := by
  by_cases hk : k < N
  · have h : (pathAt Z k : JointSample (towersUpTo Z N) α V → Finset (Z k).Loc) =
        fun ω : JointSample (towersUpTo Z N) α =>
          towerPath (Y := towersUpTo Z N) ω.1.1 (⟨k, hk⟩ : Fin N) :=
      funext fun (ω : JointSample (towersUpTo Z N) α V) => by simp [pathAt, hk]
    rw [h]
    have h1 := isLocalStochasticSet_towerPath hw ⟨k, hk⟩
    have h2 := IsLocalStochasticSet.jointWeight (κ := κ) hκ1 h1
    exact h2
  · have h : (pathAt Z k : JointSample (towersUpTo Z N) α V → Finset (Z k).Loc) = fun _ => ∅ :=
      funext fun (ω : JointSample (towersUpTo Z N) α V) => by simp [pathAt, hk]
    rw [h]
    exact isLocalStochasticSet_empty (sum_jointWeight hw hκ1) hp0

end Stages

/-! ## The memory bits -/

section Memory

variable {Q C : Type*} [Fintype Q] [Fintype C] [DecidableEq Q] [DecidableEq C] {S T N : ℕ}
  {Out : Type} {Y : Fin N → Circ Out}

/-- The spacetime bits of stage `k` of the memory: the bits flipped by the faulty extraction
locations of the fault path with the adversary's bits. -/
noncomputable def jointBits (H : Matrix C Q F2) (τ : C → Q → Fin S) (k : ℕ)
    (ω : JointSample Y (Σ _ : Fin N, ExtLoc Q C S T)) : Finset (Bit Q C T) :=
  stageBitsAt (stageBits H τ ω.1.1.toLeft ω.1.2.1) k

/-- The memory bits of every stage are local stochastic under the joint weight when the bits
flipped on all stages are under the induced law. -/
theorem isLocalStochasticSet_jointBits (H : Matrix C Q F2) (τ : C → Q → Fin S)
    {w : Finset (JointLoc Y (Σ _ : Fin N, ExtLoc Q C S T)) → ℝ}
    {κ : Finset (JointLoc Y (Σ _ : Fin N, ExtLoc Q C S T)) →
      ((Σ _ : Fin N, ExtLoc Q C S T) → F2) × TowerChoice Y → ℝ} {r : ℝ}
    (hLS : IsLocalStochastic (inducedWeight w κ fun Ψ x => stageBits H τ Ψ.toLeft x.1)
      fun _ => r) (hr0 : 0 ≤ r) (k : ℕ) :
    IsLocalStochasticSet (jointWeight w κ) (jointBits H τ k) r := by
  have h1 := isLocalStochasticSet_stageBitsAt hLS hr0 k
  have h2 := isLocalStochasticSet_comp_inducedWeight h1
  have h3 := IsLocalStochasticSet.jointWeight_of_pair h2
  exact h3

/-- **The final readout on the joint sample** (Gottesman `1310.2984v3`, Section 6: the block is
finally measured transversally and the outcomes are decoded classically): the ideal final string
`final` and the logical readout `logical` are data; the readout flips are the readout bits of the
last of the `N` stages, as for the measurements of a teleported gate (`GateChain.stageGate`), so
they come from the same noise law as the rest of the protocol. -/
noncomputable def jointReadout {K : Type*} (H : Matrix C Q F2) (τ : C → Q → Fin S)
    (final : JointSample Y (Σ _ : Fin N, ExtLoc Q C S T) → Q → F2)
    (logical : (Q → F2) →ₗ[F2] (K → F2)) :
    GateChain.Readout (JointSample Y (Σ _ : Fin N, ExtLoc Q C S T)) Q K where
  final := final
  logical := logical
  flip ω := readFlip (jointBits H τ (N - 1) ω)
  flipReg ω := readSet (jointBits H τ (N - 1) ω)

end Memory

end ConstantOverheadJointNoise

namespace CSSCode

open CircuitMemory SmallSetFlip ConstantOverheadCircuit ComposableFT FTQCLean.Tower
  FTQCLean.Tower.Steane ConstantOverheadJointNoise

variable {r₁ n₁ r₂ n₂ : Type} [Fintype r₁] [Fintype n₁] [Fintype r₂] [Fintype n₂]
  [DecidableEq r₁] [DecidableEq n₁] [DecidableEq r₂] [DecidableEq n₂]

/-- The Steane unencoding towers of the ancillas `cssGate (hgpHX H₁ H₂) C_Z (Lc k)` of
`hgp H₁ H₂`, at the level `n k` at stage `k`. -/
noncomputable abbrev hgpGateTower (H₁ : Matrix r₁ n₁ F2) (H₂ : Matrix r₂ n₂ F2)
    (Lc : ℕ → ((n₁ × n₂) ⊕ (r₁ × r₂) → F2) →ₗ[F2] ((n₁ × n₂) ⊕ (r₁ × r₂) → F2))
    (n : ℕ → ℕ) : ℕ → Circ Unit :=
  fun k => (steaneUnenc.lev (cssGate (hgpHX H₁ H₂) (CSSCode.hgp H₁ H₂).C_Z (Lc k)) (n k)).circ

open Classical in
/-- **The run of the chain of memory and teleported-gate stages on a quantum expander code, under
one local stochastic noise law on all locations, in total variation** (Gottesman `1310.2984v3`,
Main Theorem, lines 139–154: one adversarial local stochastic noise model on the whole
simulating circuit; Sections 5 to 7, the ancillas of Section 6, lines 441–502; FGL
`1808.03821`, Lemma 5, §4, Theorem 2 and the proof of Theorem 1). Let `hgp H₁ H₂` be a quantum
expander code (`IsLTZExpanding`, rows of `H₁` of weight at most `w₁ ≥ 1`, columns of `H₂` of
weight at most `w₂`), `1 ≤ d ≤ min(m₁, m₂) + 1`, `D = hgpDeg Δ₁ Δ₂ w₁ w₂`,
`k₀ = 1 + (Δ₁ + Δ₂) max(Δ₁, Δ₂)`. The protocol has `N` stages of `T` rounds of the bit-flip
extraction circuit of the `X`-checks (schedule `τ` of depth `L`), from a perfect block; every
stage `k ∈ gate`, `k < N`, is followed by a teleported gate whose Pauli-frame correction is the
linear map `Lc k`, preserving `C_Z`, and whose ancilla is prepared by
`cssGate (hgpHX H₁ H₂) C_Z (Lc k)` and unencoded at level `n k` of the Steane tower; after the
`N` stages the block is read out transversally (`jointReadout`: an ideal final string `final` of
zero syndrome, a logical readout `logical` vanishing on `C_Z`, flips the readout bits of the last
stage). The locations are the extraction locations of all stages and the locations of all towers
(`JointLoc`); the fault path has one law `w`, local stochastic of rate `p` on all of them; the
adversary chooses, with any conditional law `κ` given the fault path, a bit at every extraction
location and a Pauli operator on the qubits of every tower location, which act at the faulty
locations; the ideal records of the towers are independent of the rest (`jointWeight`). If
`0 ≤ p ≤ hgpMemoryThreshold`, `levelRatio 1 p ≤ 1/2` and `40 p ≤ memResRate D k₀`, and the ideal
gate outcomes have zero syndrome, then the law of the logical outcome of the run
(`GateChain.outcome`) is within total variation
`∑_{k < N} (T ε + [k ∈ gate] (|cssGate (Lc k)| p · levelRatio 1 p ^ (2 ^ n k - 1) + ε)) + ε` of
the law of the logical readout of the ideal final string,
`ε = |Q| / (e D) · (1/2)^d / (1 - 1/2)` for the `|Q|` qubits of a block. No hypothesis on the
towers, on the ancillas or on the readout flips remains: the faults, records and fault paths of
the towers are read off the sample (`faultAt`, `recAt`, `pathAt`) and the readout flips are bits
of the sample.

The proof is `IsSSFSector.gateChain_outcome_tv_le` with the ancilla qualities of
`GateChain.ancillaQuality_of_steaneTower` for the preparations `cssGate` (circuit hypotheses
`cssState_wellFormed`, `cssState_out_mem`, `cssState_not_isMeas`, `h0` from `cssGate_h0`).

**Scope restriction (one sector; frame level; fresh block; Pauli tower faults; radius-dependent
threshold):** see the module docstring. -/
theorem hgp_cssGateChain_outcome_tv_le_of_jointNoise {H₁ : Matrix r₁ n₁ F2}
    {H₂ : Matrix r₂ n₂ F2} {Δ₁ Δ₂ m₁ m₂ : ℕ} {δ₁ δ₂ : ℝ}
    (hL : IsLTZExpanding H₁ H₂ Δ₁ Δ₂ m₁ m₂ δ₁ δ₂) {w₁ w₂ : ℕ}
    (hw₁ : H₁.RowWeightLe w₁) (hw₂ : H₂.ColWeightLe w₂) (hw₁0 : 1 ≤ w₁) {d : ℕ} (hd1 : 1 ≤ d)
    (hdm : d ≤ min m₁ m₂ + 1) {L T N : ℕ} (τ : r₁ × n₂ → (n₁ × n₂) ⊕ (r₁ × r₂) → Fin L)
    (Lc : ℕ → ((n₁ × n₂) ⊕ (r₁ × r₂) → F2) →ₗ[F2] ((n₁ × n₂) ⊕ (r₁ × r₂) → F2))
    (n : ℕ → ℕ)
    {w : Finset (JointLoc (towersUpTo (hgpGateTower H₁ H₂ Lc n) N)
      (Σ _ : Fin N, ExtLoc ((n₁ × n₂) ⊕ (r₁ × r₂)) (r₁ × n₂) L T)) → ℝ} {p : ℝ}
    (hw : IsLocalStochastic w fun _ => p)
    {κ : Finset (JointLoc (towersUpTo (hgpGateTower H₁ H₂ Lc n) N)
        (Σ _ : Fin N, ExtLoc ((n₁ × n₂) ⊕ (r₁ × r₂)) (r₁ × n₂) L T)) →
      ((Σ _ : Fin N, ExtLoc ((n₁ × n₂) ⊕ (r₁ × r₂)) (r₁ × n₂) L T) → F2) ×
        TowerChoice (towersUpTo (hgpGateTower H₁ H₂ Lc n) N) → ℝ}
    (hκ0 : ∀ Ψ x, 0 ≤ κ Ψ x) (hκ1 : ∀ Ψ, ∑ x, κ Ψ x = 1) (hp0 : 0 ≤ p)
    (hp : p ≤ hgpMemoryThreshold Δ₁ Δ₂ w₁ w₂ d L) (hc : steane.levelRatio 1 p ≤ 1 / 2)
    (hb : 40 * p ≤ memResRate (hgpDeg Δ₁ Δ₂ w₁ w₂) (1 + (Δ₁ + Δ₂) * max Δ₁ Δ₂))
    (gate : Finset ℕ)
    (hLc : ∀ k ∈ gate, ∀ s ∈ (CSSCode.hgp H₁ H₂).C_Z, Lc k s ∈ (CSSCode.hgp H₁ H₂).C_Z)
    (idealOut : ℕ → JointSample (towersUpTo (hgpGateTower H₁ H₂ Lc n) N)
      (Σ _ : Fin N, ExtLoc ((n₁ × n₂) ⊕ (r₁ × r₂)) (r₁ × n₂) L T) → (n₁ × n₂) ⊕ (r₁ × r₂) → F2)
    (hideal : ∀ k ω, hgpHX H₁ H₂ *ᵥ idealOut k ω = 0) {K : Type*} [Fintype K] [DecidableEq K]
    (final : JointSample (towersUpTo (hgpGateTower H₁ H₂ Lc n) N)
      (Σ _ : Fin N, ExtLoc ((n₁ × n₂) ⊕ (r₁ × r₂)) (r₁ × n₂) L T) → (n₁ × n₂) ⊕ (r₁ × r₂) → F2)
    (logical : ((n₁ × n₂) ⊕ (r₁ × r₂) → F2) →ₗ[F2] (K → F2))
    (hℓ : ∀ s ∈ (CSSCode.hgp H₁ H₂).C_Z, logical s = 0)
    (hfin : ∀ ω, hgpHX H₁ H₂ *ᵥ final ω = 0) :
    tvDist (fun x ↦ ∑ ω with (cssGateChain (hgpHX H₁ H₂) (CSSCode.hgp H₁ H₂).C_Z Lc
          (fun ω k ↦ jointBits (hgpHX H₁ H₂) τ k ω) gate idealOut (fun _ ↦ 0) (fun _ ↦ ∅) n
          (pathAt (hgpGateTower H₁ H₂ Lc n)) (faultAt (hgpGateTower H₁ H₂ Lc n))
          (recAt (hgpGateTower H₁ H₂ Lc n))).outcome (hgpHX H₁ H₂) (hgpFlips H₁ H₂)
          (checkGraph (hgpHX H₁ H₂) (hgpHZ H₁ H₂)) d
          (jointReadout (hgpHX H₁ H₂) τ final logical) N ω = x, jointWeight w κ ω)
        (fun x ↦ ∑ ω with logical (final ω) = x, jointWeight w κ ω) ≤
      ∑ k ∈ range N, (T * memPeierls (Fintype.card ((n₁ × n₂) ⊕ (r₁ × r₂)))
          (hgpDeg Δ₁ Δ₂ w₁ w₂) d +
        if k ∈ gate then
          Fintype.card (cssGate (hgpHX H₁ H₂) (CSSCode.hgp H₁ H₂).C_Z (Lc k)).circ.Loc *
              (p * steane.levelRatio 1 p ^ (2 ^ n k - 1)) +
            memPeierls (Fintype.card ((n₁ × n₂) ⊕ (r₁ × r₂))) (hgpDeg Δ₁ Δ₂ w₁ w₂) d
        else 0) +
        memPeierls (Fintype.card ((n₁ × n₂) ⊕ (r₁ × r₂))) (hgpDeg Δ₁ Δ₂ w₁ w₂) d := by
  have hcX : (hgpHX H₁ H₂).ColWeightLe (max Δ₁ Δ₂) :=
    colWeightLe_hgpHX (fun j ↦ (hL.col_weight₁ j).le) (fun i ↦ (hL.row_weight₂ i).le)
  have hrX : (hgpHX H₁ H₂).RowWeightLe (w₁ + w₂) := rowWeightLe_hgpHX hw₁ hw₂
  have hD1 := one_le_hgpDeg (Δ₂ := Δ₂) (w₂ := w₂) hL.pos₁ hw₁0
  have hV := one_le_clusterBound hD1 hd1
  have hV' : 1 ≤ max (max Δ₁ Δ₂) (w₁ + w₂) := le_max_of_le_right (by omega)
  obtain ⟨-, -, -, -, -, -, hpb0, hpb1, -⟩ :=
    memRates_spec (k := 1 + (Δ₁ + Δ₂) * max Δ₁ Δ₂) hD1 hV hV'
  have hK : (0 : ℝ) < extK (w₁ + w₂) L := by unfold extK; positivity
  have hKp : (extK (w₁ + w₂) L : ℝ) * p ≤
      memBitRate (hgpDeg Δ₁ Δ₂ w₁ w₂) (1 + (Δ₁ + Δ₂) * max Δ₁ Δ₂)
        ⌈(d : ℝ) * d * (Real.exp 1 * (hgpDeg Δ₁ Δ₂ w₁ w₂ : ℕ)) ^ d⌉₊
        (max (max Δ₁ Δ₂) (w₁ + w₂)) ^ (max Δ₁ Δ₂ + 1) := by
    unfold hgpMemoryThreshold memThreshold at hp
    rw [le_div_iff₀ hK] at hp
    linarith
  have hLS := isLocalStochastic_inducedWeight_toLeft hw hκ0 hκ1
    (stageSpread (hgpHX H₁ H₂) τ) (E := fun Ψ x => stageBits (hgpHX H₁ H₂) τ Ψ x.1)
    (fun Ψ x => stageBits_subset _ τ Ψ x.1) (Nat.succ_pos (max Δ₁ Δ₂))
    (card_stageSpread_le hcX τ) (card_stageTouch_le hrX τ) hp0 hpb0 hpb1 hKp
  have hW0 := jointWeight_nonneg hw hκ0
  have hW1 := sum_jointWeight hw hκ1
  have hbits := isLocalStochasticSet_jointBits (hgpHX H₁ H₂) τ hLS hpb0
  have hflip : IsLocalStochasticSet (jointWeight w κ)
      (jointReadout (hgpHX H₁ H₂) τ final logical).flipReg
      (memResRate (hgpDeg Δ₁ Δ₂ w₁ w₂) (1 + (Δ₁ + Δ₂) * max Δ₁ Δ₂)) :=
    (isLocalStochasticSet_comp (X := readSet) (jointBits (hgpHX H₁ H₂) τ (N - 1))
      (isLocalStochasticSet_readSet ((hbits (N - 1)).isLocalStochastic hW0 hW1))).mono_rate
      hpb0 (memBitRate_le_memResRate hD1 hV hV')
  set γ := cssGateChain (hgpHX H₁ H₂) (CSSCode.hgp H₁ H₂).C_Z Lc
    (fun ω k ↦ jointBits (hgpHX H₁ H₂) τ k ω) gate idealOut (fun _ ↦ 0) (fun _ ↦ ∅) n
    (pathAt (hgpGateTower H₁ H₂ Lc n)) (faultAt (hgpGateTower H₁ H₂ Lc n))
    (recAt (hgpGateTower H₁ H₂ Lc n)) with hγ
  have hanc := γ.ancillaQuality_of_steaneTower hW0 Lc
    (fun k ↦ cssGate (hgpHX H₁ H₂) (CSSCode.hgp H₁ H₂).C_Z (Lc k)) n
    (fun _ _ ↦ cssState_wellFormed _) (fun _ _ ↦ cssState_out_mem _)
    (fun _ _ ↦ cssState_not_isMeas _) (fun k _ ↦ cssGate_h0 _ _ (Lc k))
    (pathAt (hgpGateTower H₁ H₂ Lc n)) (faultAt (hgpGateTower H₁ H₂ Lc n))
    (recAt (hgpGateTower H₁ H₂ Lc n)) (fun k _ ω ↦ adm_faultAt k ω)
    (fun k _ ω h ↦ jointWeight_eq_zero_of_recAt k ω h) hp0
    (fun k _ ↦ isLocalStochasticSet_pathAt hw hκ1 hp0 k) hc hb (fun _ _ _ ↦ rfl)
    (fun _ _ _ ↦ rfl)
  have h := (isSSFSector_hgpZ hL hw₁ hw₂ hw₁0).gateChain_outcome_tv_le hd1 hdm hW0 hW1 γ hbits
    hpb0 le_rfl (isLocalStochasticSet_empty hW1 (memResRate_pos hD1 _).le) hideal
    (fun k hk ↦ isPairStab_graphStab (hLc k hk)) _ hanc
    (jointReadout (hgpHX H₁ H₂) τ final logical) hℓ hfin
    (fun _ _ h ↦ mem_readSet_of_readFlip_ne_zero h) hflip N
  rw [sum_filter_eq_zero_of_forall fun ω h ↦ h (isSupportedMod_zero _ _), zero_add] at h
  exact h

open Classical in
/-- **The endpoint for a non-identity gate: the logical controlled-NOT within one block**
(Gottesman `1310.2984v3`, Section 6, line 443; FGL `1808.03821`, Section 4). The run of
`hgp_cssGateChain_outcome_tv_le_of_jointNoise` with the logical controlled-NOT
`logicalCnotZ xt zc` at every gate stage, for a logical `X` operator `xt ∈ C_Z^⊥` of the target
and any `zc`: the hypothesis that the corrections preserve `C_Z` is discharged by
`logicalCnotZ_mem`, and for nonzero `xt` and `zc` the gate is not the identity
(`logicalCnotZ_ne_id`).

**Scope restriction (one sector; frame level; fresh block; Pauli tower faults; radius-dependent
threshold):** see the module docstring. -/
theorem hgp_logicalCnotChain_outcome_tv_le_of_jointNoise {H₁ : Matrix r₁ n₁ F2}
    {H₂ : Matrix r₂ n₂ F2} {Δ₁ Δ₂ m₁ m₂ : ℕ} {δ₁ δ₂ : ℝ}
    (hL : IsLTZExpanding H₁ H₂ Δ₁ Δ₂ m₁ m₂ δ₁ δ₂) {w₁ w₂ : ℕ}
    (hw₁ : H₁.RowWeightLe w₁) (hw₂ : H₂.ColWeightLe w₂) (hw₁0 : 1 ≤ w₁) {d : ℕ} (hd1 : 1 ≤ d)
    (hdm : d ≤ min m₁ m₂ + 1) {L T N : ℕ} (τ : r₁ × n₂ → (n₁ × n₂) ⊕ (r₁ × r₂) → Fin L)
    {xt : (n₁ × n₂) ⊕ (r₁ × r₂) → F2} (hxt : xt ∈ (CSSCode.hgp H₁ H₂).C_Z.dual)
    (zc : (n₁ × n₂) ⊕ (r₁ × r₂) → F2) (n : ℕ → ℕ)
    {w : Finset (JointLoc (towersUpTo (hgpGateTower H₁ H₂ (fun _ ↦ logicalCnotZ xt zc) n) N)
      (Σ _ : Fin N, ExtLoc ((n₁ × n₂) ⊕ (r₁ × r₂)) (r₁ × n₂) L T)) → ℝ} {p : ℝ}
    (hw : IsLocalStochastic w fun _ => p)
    {κ : Finset (JointLoc (towersUpTo (hgpGateTower H₁ H₂ (fun _ ↦ logicalCnotZ xt zc) n) N)
        (Σ _ : Fin N, ExtLoc ((n₁ × n₂) ⊕ (r₁ × r₂)) (r₁ × n₂) L T)) →
      ((Σ _ : Fin N, ExtLoc ((n₁ × n₂) ⊕ (r₁ × r₂)) (r₁ × n₂) L T) → F2) ×
        TowerChoice (towersUpTo (hgpGateTower H₁ H₂ (fun _ ↦ logicalCnotZ xt zc) n) N) → ℝ}
    (hκ0 : ∀ Ψ x, 0 ≤ κ Ψ x) (hκ1 : ∀ Ψ, ∑ x, κ Ψ x = 1) (hp0 : 0 ≤ p)
    (hp : p ≤ hgpMemoryThreshold Δ₁ Δ₂ w₁ w₂ d L) (hc : steane.levelRatio 1 p ≤ 1 / 2)
    (hb : 40 * p ≤ memResRate (hgpDeg Δ₁ Δ₂ w₁ w₂) (1 + (Δ₁ + Δ₂) * max Δ₁ Δ₂))
    (gate : Finset ℕ)
    (idealOut : ℕ →
      JointSample (towersUpTo (hgpGateTower H₁ H₂ (fun _ ↦ logicalCnotZ xt zc) n) N)
        (Σ _ : Fin N, ExtLoc ((n₁ × n₂) ⊕ (r₁ × r₂)) (r₁ × n₂) L T) →
        (n₁ × n₂) ⊕ (r₁ × r₂) → F2)
    (hideal : ∀ k ω, hgpHX H₁ H₂ *ᵥ idealOut k ω = 0) {K : Type*} [Fintype K] [DecidableEq K]
    (final : JointSample (towersUpTo (hgpGateTower H₁ H₂ (fun _ ↦ logicalCnotZ xt zc) n) N)
      (Σ _ : Fin N, ExtLoc ((n₁ × n₂) ⊕ (r₁ × r₂)) (r₁ × n₂) L T) → (n₁ × n₂) ⊕ (r₁ × r₂) → F2)
    (logical : ((n₁ × n₂) ⊕ (r₁ × r₂) → F2) →ₗ[F2] (K → F2))
    (hℓ : ∀ s ∈ (CSSCode.hgp H₁ H₂).C_Z, logical s = 0)
    (hfin : ∀ ω, hgpHX H₁ H₂ *ᵥ final ω = 0) :
    tvDist (fun x ↦ ∑ ω with (cssGateChain (hgpHX H₁ H₂) (CSSCode.hgp H₁ H₂).C_Z
          (fun _ ↦ logicalCnotZ xt zc) (fun ω k ↦ jointBits (hgpHX H₁ H₂) τ k ω) gate idealOut
          (fun _ ↦ 0) (fun _ ↦ ∅) n
          (pathAt (hgpGateTower H₁ H₂ (fun _ ↦ logicalCnotZ xt zc) n))
          (faultAt (hgpGateTower H₁ H₂ (fun _ ↦ logicalCnotZ xt zc) n))
          (recAt (hgpGateTower H₁ H₂ (fun _ ↦ logicalCnotZ xt zc) n))).outcome (hgpHX H₁ H₂)
          (hgpFlips H₁ H₂) (checkGraph (hgpHX H₁ H₂) (hgpHZ H₁ H₂)) d
          (jointReadout (hgpHX H₁ H₂) τ final logical) N ω = x, jointWeight w κ ω)
        (fun x ↦ ∑ ω with logical (final ω) = x, jointWeight w κ ω) ≤
      ∑ k ∈ range N, (T * memPeierls (Fintype.card ((n₁ × n₂) ⊕ (r₁ × r₂)))
          (hgpDeg Δ₁ Δ₂ w₁ w₂) d +
        if k ∈ gate then
          Fintype.card
              (cssGate (hgpHX H₁ H₂) (CSSCode.hgp H₁ H₂).C_Z (logicalCnotZ xt zc)).circ.Loc *
              (p * steane.levelRatio 1 p ^ (2 ^ n k - 1)) +
            memPeierls (Fintype.card ((n₁ × n₂) ⊕ (r₁ × r₂))) (hgpDeg Δ₁ Δ₂ w₁ w₂) d
        else 0) +
        memPeierls (Fintype.card ((n₁ × n₂) ⊕ (r₁ × r₂))) (hgpDeg Δ₁ Δ₂ w₁ w₂) d :=
  hgp_cssGateChain_outcome_tv_le_of_jointNoise hL hw₁ hw₂ hw₁0 hd1 hdm τ _ n hw hκ0 hκ1 hp0 hp
    hc hb gate (fun _ _ ↦ logicalCnotZ_mem hxt zc) idealOut hideal final logical hℓ hfin

end CSSCode
