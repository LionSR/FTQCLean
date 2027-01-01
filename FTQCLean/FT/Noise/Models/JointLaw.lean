/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Register.Circuit
import FTQCLean.Stabilizer.Expander.SmallSetFlip.LocalStochasticSet

/-!
# One noise law on a circuit and its ancilla towers

Gottesman's Main Theorem (`arXiv:1310.2984v3`, Theorem `thm:main`, lines 139–154) assumes one
adversarial local stochastic noise model of rate `p` on the whole simulating circuit. This file
builds the probability space of such a law on the locations `α` of a circuit together with the
locations of `N` circuits `Y k` that prepare its ancillas (`JointLoc`). A sample is

* a fault path `Ψ`, a set of locations, of law `w`, local stochastic of rate `p` on all
  locations;
* the adversary's choice, of conditional law `κ Ψ r` given the fault path and the ideal records
  `r` of the towers: a value at the locations of the circuit, and a Pauli operator on the qubits
  of every tower location (`TowerChoice`); only the choices at faulty locations act;
* the ideal record of every tower, independent of the fault path, of law the product of the ideal
  record laws (`recWeight`). The noisy record of a tower with faults `F` is the ideal record
  plus the flip of `F` (`FTQCLean.Tower.Circ.out_eq`), so sampling the ideal record
  independently of the faults gives the outcome law of the noisy tower.

The weight of a sample is `jointWeightRec w κ`, for a kernel `κ` that sees the fault path and the
ideal records of the towers. The fault path of a tower is the restriction of the
global fault path to its locations (`towerPath`), local stochastic of rate `p`, and its faults
are the adversary's Pauli choices there, admissible by construction (`adm_towerFault`). The
single-shot line instantiates this law in `FT/ConstantOverhead/SingleShot/JointNoise.lean`.

## Main definitions

* `ConstantOverheadJointNoise.JointLoc`, `ConstantOverheadJointNoise.JointSampleOf`: the
  locations and the sample space.
* `ConstantOverheadJointNoise.towerPath`, `ConstantOverheadJointNoise.towerFault`: the fault
  path and the faults of a tower.
* `ConstantOverheadJointNoise.recWeight`: the law of the ideal records.
* `ConstantOverheadJointNoise.jointWeightRec`: the weight of a sample for a kernel that sees the
  ideal records.

## Main statements

* `ConstantOverheadJointNoise.isLocalStochasticSet_towerPath`,
  `ConstantOverheadJointNoise.adm_towerFault`: the fault path of a tower is local stochastic and
  its faults are admissible.
* `ConstantOverheadJointNoise.sum_jointWeightRec`: the joint weight is a probability law.
* `ConstantOverheadJointNoise.sum_jointWeightRec_filter`: the fault path has law `w` under the
  joint weight, whatever the kernel.
* `ConstantOverheadJointNoise.IsLocalStochasticSet.jointWeightRec`: a random set of the fault path
  keeps its local stochastic law under the joint weight.
-/

open Finset Matrix

namespace ConstantOverheadJointNoise

open SmallSetFlip FTQCLean.Tower

/-! ## The sample space of the joint noise -/

section Joint

variable {N : ℕ} {Out : Type} (Y : Fin N → Circ Out) (α : Type*)

/-- **The locations of the protocol**: the locations `α` of the circuit and the locations of the
`N` circuits `Y k` (the towers preparing the ancillas). -/
abbrev JointLoc : Type _ := α ⊕ (Σ k : Fin N, (Y k).Loc)

/-- The adversary's choice at the tower locations: a Pauli operator, as a symplectic vector, on
the qubits of every location; it acts only where the location is faulty. -/
def TowerChoice : Type :=
  (k : Fin N) → (l : (Y k).Loc) →
    {v : Symp (Y k).Q F2 // Symp.support v ⊆ ((Y k).frag.op l).support}

/-- The ideal records of the towers, one per location of every tower. -/
def TowerRec : Type := (k : Fin N) → (Y k).Loc → F2

/-- **The sample space of the joint noise, for any choices at the circuit locations**: a fault
path on all locations, the adversary's choice at the circuit locations (a value of `C`, such as
the error vectors of a single-shot extraction circuit,
`FTQCLean/FT/ConstantOverhead/SingleShot/JointNoise.lean`) and a Pauli operator at every tower
location, and the ideal records of the towers. -/
def JointSampleOf (C : Type*) : Type _ :=
  (Finset (JointLoc Y α) × (C × TowerChoice Y)) × TowerRec Y

instance instFintypeTowerChoice : Fintype (TowerChoice Y) :=
  inferInstanceAs (Fintype ((k : Fin N) → (l : (Y k).Loc) →
    {v : Symp (Y k).Q F2 // Symp.support v ⊆ ((Y k).frag.op l).support}))

instance instFintypeTowerRec : Fintype (TowerRec Y) :=
  inferInstanceAs (Fintype ((k : Fin N) → (Y k).Loc → F2))

instance instFintypeJointSampleOf [Fintype α] [DecidableEq α] (C : Type*) [Fintype C] :
    Fintype (JointSampleOf Y α C) :=
  inferInstanceAs (Fintype ((Finset (JointLoc Y α) × (C × TowerChoice Y)) × TowerRec Y))

variable {Y α}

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
  fun l => if l ∈ towerPath Ψ k then (c k l).val else 0

/-- The faults of a tower are admissible on its fault path. -/
theorem adm_towerFault (Ψ : Finset (JointLoc Y α)) (c : TowerChoice Y) (k : Fin N) :
    (Y k).frag.Adm (towerPath Ψ k) (towerFault Ψ c k) := by
  refine ⟨fun l hl => by simp [towerFault, hl], fun l => ?_⟩
  unfold towerFault
  split_ifs
  · exact (c k l).property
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

variable {X : Type*} [Fintype X] {w : Finset (JointLoc Y α) → ℝ}

omit [Fintype X] in
/-- **The weight of a sample of the joint noise for a kernel that sees the ideal records**: the
law `w` of the fault path, the kernel `κ` of the adversary's choices given the fault path and the
ideal records of the towers, and the independent law of the ideal records. A kernel that does not
look at the records is the case `fun Ψ _ => κ Ψ`. -/
noncomputable def jointWeightRec (w : Finset (JointLoc Y α) → ℝ)
    (κ : Finset (JointLoc Y α) → TowerRec Y → X → ℝ)
    (ω : (Finset (JointLoc Y α) × X) × TowerRec Y) : ℝ :=
  w ω.1.1 * κ ω.1.1 ω.2 ω.1.2 * recWeight ω.2

variable {κR : Finset (JointLoc Y α) → TowerRec Y → X → ℝ}

omit [Fintype X] in
theorem jointWeightRec_nonneg [DecidableEq α] {π : JointLoc Y α → ℝ}
    (hw : IsLocalStochastic w π) (hκ0 : ∀ Ψ r x, 0 ≤ κR Ψ r x)
    (ω : (Finset (JointLoc Y α) × X) × TowerRec Y) : 0 ≤ jointWeightRec w κR ω :=
  mul_nonneg (mul_nonneg (hw.nonneg _) (hκ0 _ _ _)) (recWeight_nonneg _)

/-- **The fault path has law `w` under the joint weight**, for every kernel normalized at every
fault path and every record: the samples whose fault path has a property `P` weigh the
`w`-probability of `P`. -/
theorem sum_jointWeightRec_filter (P : Finset (JointLoc Y α) → Prop)
    [DecidablePred P] (hκ1 : ∀ Ψ r, ∑ x, κR Ψ r x = 1) :
    ∑ ω : (Finset (JointLoc Y α) × X) × TowerRec Y with P ω.1.1, jointWeightRec w κR ω =
      ∑ Ψ with P Ψ, w Ψ := by
  rw [sum_filter, sum_filter, Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine sum_congr rfl fun Ψ _ => ?_
  by_cases hP : P Ψ
  · simp only [hP, ↓reduceIte, jointWeightRec]
    rw [Finset.sum_comm]
    calc ∑ r, ∑ x, w Ψ * κR Ψ r x * recWeight r = ∑ r, w Ψ * recWeight r * ∑ x, κR Ψ r x :=
          sum_congr rfl fun r _ => by rw [mul_sum]; exact sum_congr rfl fun x _ => by ring
      _ = w Ψ := by simp_rw [hκ1, mul_one, ← mul_sum, sum_recWeight, mul_one]
  · simp only [hP, ↓reduceIte, sum_const_zero]

theorem sum_jointWeightRec [DecidableEq α] {π : JointLoc Y α → ℝ} (hw : IsLocalStochastic w π)
    (hκ1 : ∀ Ψ r, ∑ x, κR Ψ r x = 1) :
    ∑ ω : (Finset (JointLoc Y α) × X) × TowerRec Y, jointWeightRec w κR ω = 1 := by
  have h := sum_jointWeightRec_filter (w := w) (fun _ => True) hκ1
  rw [filter_true, filter_true] at h
  rw [h]
  exact hw.sum_eq_one

/-- A random set of the fault path that is local stochastic under `w` is local stochastic
under the joint weight, for every kernel normalized at every fault path and every record. -/
theorem IsLocalStochasticSet.jointWeightRec {γ : Type*} [DecidableEq γ]
    {Z : Finset (JointLoc Y α) → Finset γ} {p : ℝ} (hκ1 : ∀ Ψ r, ∑ x, κR Ψ r x = 1)
    (hZ : IsLocalStochasticSet w Z p) :
    IsLocalStochasticSet (jointWeightRec w κR) (fun ω => Z ω.1.1) p := fun A =>
  (sum_jointWeightRec_filter (fun Ψ => A ⊆ Z Ψ) hκ1).trans_le (hZ A)

end Joint

/-! ## Relabelling the locations of the circuit -/

section MapLoc

variable {N : ℕ} {Out : Type} {Y : Fin N → Circ Out} {α α' : Type*}

/-- **The locations of the protocol along an embedding `j` of the locations of the circuit**: a
location `a` of the circuit goes to `j a`, the tower locations stay. -/
def jointLocMap (j : α ↪ α') : JointLoc Y α ↪ JointLoc Y α' :=
  Function.Embedding.sumMap j (Function.Embedding.refl _)

/-- **A sample with the locations of the circuit relabelled along an embedding `j`**: the fault
path carried along `jointLocMap j`, the same choices and ideal records. -/
def JointSampleOf.mapLoc (j : α ↪ α') {C : Type*} (ω : JointSampleOf Y α C) :
    JointSampleOf Y α' C :=
  ((ω.1.1.map (jointLocMap j), ω.1.2), ω.2)

/-- The faulty circuit locations of a relabelled fault path are the relabelled faulty circuit
locations. -/
@[simp] theorem toLeft_map_jointLocMap (j : α ↪ α')
    (Ψ : Finset (JointLoc Y α)) : (Ψ.map (jointLocMap j)).toLeft = Ψ.toLeft.map j := by
  ext a
  simp only [mem_toLeft, mem_map, jointLocMap, Function.Embedding.coe_sumMap]
  constructor
  · rintro ⟨x | x, hx, h⟩
    · exact ⟨x, hx, by simpa using h⟩
    · simp at h
  · rintro ⟨x, hx, rfl⟩
    exact ⟨.inl x, hx, rfl⟩

/-- The fault path of a tower does not change when the circuit locations are relabelled. -/
@[simp] theorem towerPath_map_jointLocMap (j : α ↪ α') (Ψ : Finset (JointLoc Y α)) (k : Fin N) :
    towerPath (Ψ.map (jointLocMap j)) k = towerPath Ψ k := by
  ext l
  simp only [mem_towerPath, mem_map, jointLocMap, Function.Embedding.coe_sumMap]
  constructor
  · rintro ⟨x | x, hx, h⟩
    · simp at h
    · simp only [Sum.map_inr, Function.Embedding.refl_apply, Sum.inr.injEq] at h
      exact h ▸ hx
  · exact fun h => ⟨_, h, rfl⟩

/-- The faults of a tower do not change when the circuit locations are relabelled. -/
@[simp] theorem towerFault_map_jointLocMap (j : α ↪ α') (Ψ : Finset (JointLoc Y α))
    (c : TowerChoice Y) (k : Fin N) :
    towerFault (Ψ.map (jointLocMap j)) c k = towerFault Ψ c k := by
  funext l
  simp only [towerFault, towerPath_map_jointLocMap]

variable [Fintype α] [DecidableEq α] [Fintype α'] [DecidableEq α'] {X : Type*} [Fintype X]

/-- **A local stochastic law of the fault path carried along an embedding of the locations of the
circuit** (Gottesman `arXiv:1310.2984v3`, Theorem `thm:main`, lines 139–154: the noise is a local
stochastic law on all locations). Let `w` be local stochastic of rate `p` on the locations of the
circuit with locations `α` and of the towers, and `κ` a normalized kernel that sees the fault path
and the ideal records of the towers. For an embedding `j : α ↪ α'` such that `α` is nonempty when
`α'` is, the image law `w'` of the fault path carried along `j` is local stochastic of the same
rate on the locations with circuit locations `α'`, and with the kernel `κ'` reading the preimage
of the fault path, the relabelling `JointSampleOf.mapLoc j` of a sample keeps its weight; so the
samples whose relabelling has a property `P` weigh at most the samples of the relabelled law with
the property `P`. -/
theorem exists_isLocalStochastic_mapLoc {w : Finset (JointLoc Y α) → ℝ} {p : ℝ}
    (hw : IsLocalStochastic w fun _ => p) {κ : Finset (JointLoc Y α) → TowerRec Y → X → ℝ}
    (hκ0 : ∀ Ψ r x, 0 ≤ κ Ψ r x) (hκ1 : ∀ Ψ r, ∑ x, κ Ψ r x = 1) (j : α ↪ α')
    (hne : Nonempty α' → Nonempty α) :
    ∃ (w' : Finset (JointLoc Y α') → ℝ) (κ' : Finset (JointLoc Y α') → TowerRec Y → X → ℝ),
      IsLocalStochastic w' (fun _ => p) ∧ (∀ Ψ r x, 0 ≤ κ' Ψ r x) ∧
        (∀ Ψ r, ∑ x, κ' Ψ r x = 1) ∧
        ∀ (P : (Finset (JointLoc Y α') × X) × TowerRec Y → Prop) [DecidablePred P],
          ∑ ω : (Finset (JointLoc Y α) × X) × TowerRec Y with
              P ((ω.1.1.map (jointLocMap j), ω.1.2), ω.2), jointWeightRec w κ ω ≤
            ∑ ω with P ω, jointWeightRec w' κ' ω := by
  set e : JointLoc Y α ↪ JointLoc Y α' := jointLocMap j
  let w' : Finset (JointLoc Y α') → ℝ := fun Φ' => ∑ Φ with Φ.map e = Φ', w Φ
  let κ' : Finset (JointLoc Y α') → TowerRec Y → X → ℝ := fun Ψ' =>
    κ (Ψ'.preimage e e.injective.injOn)
  have hp0 : ∀ l : JointLoc Y α', 0 ≤ p := by
    rintro (a | t)
    · exact hw.rate_nonneg (.inl (hne ⟨a⟩).some)
    · exact hw.rate_nonneg (.inr t)
  have key : ∀ S : Finset (JointLoc Y α'),
      ∑ Φ' with S ⊆ Φ', w' Φ' = ∑ Φ with S ⊆ Φ.map e, w Φ := by
    intro S
    rw [sum_filter, sum_filter, ← sum_fiberwise_of_maps_to (s := univ) (t := univ)
      (g := fun Φ : Finset (JointLoc Y α) => Φ.map e) (fun _ _ => mem_univ _)]
    refine sum_congr rfl fun Φ' _ => ?_
    split_ifs with h
    · exact sum_congr rfl fun Φ hΦ => by rw [(mem_filter.1 hΦ).2, ite_eq_left h]
    · exact (sum_eq_zero fun Φ hΦ => by rw [(mem_filter.1 hΦ).2, ite_eq_right h]).symm
  have hw' : IsLocalStochastic w' fun _ => p := by
    refine ⟨fun Φ' => sum_nonneg fun Φ _ => hw.nonneg Φ, ?_, fun S => ?_⟩
    · rw [sum_fiberwise_of_maps_to (fun _ _ => mem_univ _), hw.sum_eq_one]
    rw [key]
    by_cases hS : ∀ l ∈ S, ∃ b, e b = l
    · set S₀ : Finset (JointLoc Y α) := univ.filter fun b => e b ∈ S
      have hS₀ : ∀ Φ, S ⊆ Φ.map e ↔ S₀ ⊆ Φ := fun Φ => by
        constructor
        · intro h b hb
          obtain ⟨b', hb', hbb'⟩ := mem_map.1 (h (mem_filter.1 hb).2)
          rwa [← e.injective hbb']
        · intro h l hl
          obtain ⟨b, rfl⟩ := hS l hl
          exact mem_map_of_mem e (h (mem_filter.2 ⟨mem_univ _, hl⟩))
      have hmap : S₀.map e = S := by
        ext l
        simp only [S₀, mem_map, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨b, hb, rfl⟩
          exact hb
        · intro hl
          obtain ⟨b, rfl⟩ := hS l hl
          exact ⟨b, hl, rfl⟩
      calc ∑ Φ with S ⊆ Φ.map e, w Φ = ∑ Φ with S₀ ⊆ Φ, w Φ :=
            sum_congr (filter_congr fun Φ _ => hS₀ Φ) fun _ _ => rfl
        _ ≤ ∏ _l ∈ S₀, p := hw.sum_superset_le S₀
        _ = ∏ _l ∈ S, p := by rw [prod_const, prod_const, ← hmap, card_map]
    · push Not at hS
      obtain ⟨l, hl, hle⟩ := hS
      rw [sum_eq_zero]
      · exact prod_nonneg fun l _ => hp0 l
      intro Φ hΦ
      obtain ⟨b, -, hb⟩ := mem_map.1 ((mem_filter.1 hΦ).2 hl)
      exact absurd hb (hle b)
  refine ⟨w', κ', hw', fun Ψ r x => hκ0 _ r x, fun Ψ r => hκ1 _ r, fun P _ => ?_⟩
  set g : (Finset (JointLoc Y α) × X) × TowerRec Y → (Finset (JointLoc Y α') × X) × TowerRec Y :=
    fun ω => ((ω.1.1.map e, ω.1.2), ω.2)
  have hg : Function.Injective g := by
    rintro ⟨⟨Ψ₁, x₁⟩, r₁⟩ ⟨⟨Ψ₂, x₂⟩, r₂⟩ h
    simp only [g, Prod.mk.injEq, map_inj] at h
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    rfl
  have hW : ∀ ω, jointWeightRec w' κ' (g ω) = jointWeightRec w κ ω := by
    rintro ⟨⟨Ψ, x⟩, r⟩
    have h1 : w' (Ψ.map e) = w Ψ := by
      refine (sum_eq_single_of_mem Ψ (mem_filter.2 ⟨mem_univ _, rfl⟩) fun Φ hΦ hne' =>
        absurd (map_inj.1 (mem_filter.1 hΦ).2) hne')
    simp only [jointWeightRec, g, h1, κ', preimage_map]
  classical
  calc ∑ ω with P (g ω), jointWeightRec w κ ω
      = ∑ ω ∈ (univ.filter fun ω => P (g ω)).image g, jointWeightRec w' κ' ω := by
        rw [sum_image fun _ _ _ _ h => hg h]
        exact sum_congr rfl fun ω _ => (hW ω).symm
    _ ≤ ∑ ω with P ω, jointWeightRec w' κ' ω := by
        refine sum_le_sum_of_subset_of_nonneg (fun ω hω => ?_)
          fun ω _ _ => jointWeightRec_nonneg hw' (fun Ψ r x => hκ0 _ r x) ω
        obtain ⟨ω₀, hω₀, rfl⟩ := mem_image.1 hω
        exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hω₀).2⟩

end MapLoc

end ConstantOverheadJointNoise
