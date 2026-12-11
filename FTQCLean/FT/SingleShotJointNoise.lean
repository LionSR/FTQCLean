/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Decoding.SSFWitnessDual
import FTQCLean.FT.Noise.JointLaw
import FTQCLean.FT.Schema.Law
import FTQCLean.FT.SingleShotInject
import FTQCLean.FT.Tower.Post.SelLevelSite
import FTQCLean.FT.Tower.SympGateState
import FTQCLean.FT.Tower.UnencodeSupply

/-!
# One noise law on the single-shot engine and the ancilla towers

Gottesman's Main Theorem (`arXiv:1310.2984v3`, Theorem `thm:main`, lines 139–154) assumes one
adversarial local stochastic noise model on the whole simulating circuit: the extraction circuit
of the memory and the concatenated circuits that prepare the ancillas of the teleported gates
(Section 6). `FTQCLean/FT/Noise/JointLaw.lean` builds the sample space of such a law
for any type `α` of memory locations (`ConstantOverheadJointNoise.JointLoc`) and any choices of
the adversary at them (`ConstantOverheadJointNoise.JointSampleOf`). This file takes `α` to be
the physical locations `Λ ⊕ RLoc β Q T` of the single-shot engine and its read-out, and proves
the hypothesis of `SingleShotCirc.CompositeFailBound.inject`: the faulty memory locations and the
injected regions of the towers, placed on elementary locations of the two sectors, are **jointly**
local stochastic.

The tower regions are the bad regions of unencoding gadgets (`CircuitMemory.UnencodeGadget`)
on the fault paths of the towers. The memory locations and the gadgets of all towers form one
unencoding gadget on all locations (`ConstantOverheadJointNoise.jointGadget`: a memory location
is its own bad set), whose output qubits have pairwise disjoint location sets; so the disjoint
union of the faulty memory locations and the tower regions is local stochastic with no loss in
the exponent (`isLocalStochasticSet_jointRegion`, by `UnencodeGadget.isLocalStochasticSet_region`).
A qubit of a tower region is then placed on one elementary location of each sector; this spread
of degree at most `V` (`V ≥ 2`) gives rate `2 ^ V s` for `c p ≤ s ^ V`
(`isLocalStochasticSet_jointInj`, by `IsLocalStochasticSet.biUnion`).

## Main statements

* `ConstantOverheadJointNoise.region_jointGadget`: the region of the joint gadget is the faulty
  memory locations beside the tower regions.
* `ConstantOverheadJointNoise.isLocalStochasticSet_jointRegion`: its tail bound `c p`.
* `ConstantOverheadJointNoise.isLocalStochasticSet_jointInj`: the faulty memory locations and the
  placed tower regions are jointly local stochastic of rate `2 ^ V s` under the joint weight.
* `ConstantOverheadJointNoise.jointWeight_eq_zero_of_rec`,
  `ConstantOverheadJointNoise.isLocalStochasticSet_towerPath_jointWeight`: with
  `ConstantOverheadJointNoise.adm_towerFault`, the tower hypotheses of `Steane.steane_supply`
  on the joint sample.

**Scope restriction (frame level; representative modulo `Sp`; Pauli tower faults):** the
injected errors are the representatives of the tower residuals modulo the stabilizer subspaces
`Sp k` of the ideal pairs (`FTQCLean/FT/Tower/UnencodeSupply.lean`); that a difference in `Sp k`
does not change the outcome law is a statement about states, not proved here
(`docs/paper-gaps/gottesman_unencoding.tex`). As in `FTQCLean/FT/Noise/JointLaw.lean`,
the faults of the tower locations are Pauli operators chosen as a function of the fault path.
-/

open Finset SmallSetFlip CircuitMemory FTQCLean.Tower

namespace ConstantOverheadJointNoise

variable {N : ℕ} {Out : Type} {Y : Fin N → Circ Out} {α O : Type*}

/-! ### One unencoding gadget on all locations -/

/-- The locations of the tower `k` among all locations. -/
def towerEmb (k : Fin N) : (Y k).Loc ↪ JointLoc Y α :=
  ⟨fun l => Sum.inr ⟨k, l⟩, fun _ _ h => by simpa using h⟩

/-- A set of locations of the tower `k`, read among all locations, lies in the fault path if and
only if it lies in the fault path of the tower. -/
theorem map_towerEmb_subset_iff {Ψ : Finset (JointLoc Y α)} {k : Fin N}
    {g : Finset (Y k).Loc} : g.map (towerEmb k) ⊆ Ψ ↔ g ⊆ towerPath Ψ k := by
  refine ⟨fun h x hx => mem_towerPath.2 (h (mem_map_of_mem _ hx)), fun h y hy => ?_⟩
  obtain ⟨x, hx, rfl⟩ := mem_map.1 hy
  exact mem_towerPath.1 (h hx)

/-- **The unencoding gadget of the memory and all towers**: a memory location `l` is an output
with the bad family `{{l}}`, and the qubit `o` of the tower `k` has the locations and the bad
family of the gadget `U k`, read among all locations. -/
def jointGadget (U : ∀ k, UnencodeGadget (Y k).Loc O) :
    UnencodeGadget (JointLoc Y α) (α ⊕ Σ _ : Fin N, O) where
  loc := Sum.elim (fun l => {Sum.inl l}) fun ko => ((U ko.1).loc ko.2).map (towerEmb ko.1)
  bad := Sum.elim (fun l => {{Sum.inl l}}) fun ko =>
    ((U ko.1).bad ko.2).map (Finset.mapEmbedding (towerEmb ko.1)).toEmbedding
  bad_subset := by
    rintro (l | ⟨k, o⟩) f hf
    · rw [Sum.elim_inl, mem_singleton] at hf
      subst hf
      exact subset_rfl
    · obtain ⟨g, hg, rfl⟩ := mem_map.1 hf
      exact map_subset_map.2 ((U k).bad_subset o g hg)
  disjoint := by
    rintro (l | ⟨k, o⟩) (l' | ⟨k', o'⟩) h
    · exact disjoint_singleton.2 fun e => h (congrArg Sum.inl (Sum.inl_injective e))
    · refine disjoint_singleton_left.2 fun hm => ?_
      obtain ⟨x, -, hx⟩ := mem_map.1 hm
      simp [towerEmb] at hx
    · refine disjoint_singleton_right.2 fun hm => ?_
      obtain ⟨x, -, hx⟩ := mem_map.1 hm
      simp [towerEmb] at hx
    · by_cases hk : k = k'
      · subst hk
        have ho : o ≠ o' := fun e => h (by rw [e])
        exact (disjoint_map _).2 ((U k).disjoint o o' ho)
      · refine disjoint_left.2 fun x hx hx' => ?_
        obtain ⟨y, -, rfl⟩ := mem_map.1 hx
        obtain ⟨y', -, hy⟩ := mem_map.1 hx'
        exact hk (Sigma.mk.inj_iff.1 (Sum.inr_injective hy)).1.symm

/-- **The region of the joint gadget** is the set of faulty memory locations beside the bad
regions of the towers on their fault paths. -/
theorem region_jointGadget [Fintype α] [DecidableEq α] [Fintype O]
    (U : ∀ k, UnencodeGadget (Y k).Loc O) (Ψ : Finset (JointLoc Y α)) :
    (jointGadget U).region Ψ =
      Ψ.toLeft.disjSum (univ.sigma fun k => (U k).region (towerPath Ψ k)) := by
  ext x
  rcases x with l | ⟨k, o⟩
  · simp [UnencodeGadget.region, jointGadget, BadFamily.not_avoiding_iff]
  · simp only [UnencodeGadget.region, mem_filter, mem_univ, true_and, BadFamily.not_avoiding_iff,
      jointGadget, Sum.elim_inr, inr_mem_disjSum, mem_sigma]
    constructor
    · rintro ⟨f, hf, hfΨ⟩
      obtain ⟨g, hg, rfl⟩ := mem_map.1 hf
      exact ⟨g, hg, map_towerEmb_subset_iff.1 hfΨ⟩
    · rintro ⟨g, hg, hgΨ⟩
      exact ⟨_, mem_map_of_mem _ hg, map_towerEmb_subset_iff.2 hgΨ⟩

/-- Reading a bad family along an embedding keeps its enumerator at a constant rate. -/
theorem enumerator_map_mapEmbedding {A B : Type*} (F : BadFamily A) (f : A ↪ B) (p : ℝ) :
    BadFamily.enumerator (F.map (Finset.mapEmbedding f).toEmbedding) (fun _ => p) =
      F.enumerator fun _ => p := by
  unfold BadFamily.enumerator
  rw [sum_map]
  refine sum_congr rfl fun g _ => ?_
  simp

/-- **The faulty memory locations and the tower regions are jointly local stochastic** of rate
`c p`, for a law of the fault paths of all locations that is local stochastic of rate `p ≥ 0`
and gadgets whose bad families have enumerators at most `c p`, `c ≥ 1` (Gottesman
`arXiv:1310.2984v3`, Theorem `thm:main` and Section 6; FGL `arXiv:1808.03821`, Lemma 5;
He–Nguyen–Pattison `2508.08246v2`, Proposition 2.8). No independence is used. -/
theorem isLocalStochasticSet_jointRegion [Fintype α] [DecidableEq α] [Fintype O] [DecidableEq O]
    {w : Finset (JointLoc Y α) → ℝ} {p c : ℝ} (hw : IsLocalStochastic w fun _ => p)
    (hp : 0 ≤ p) (hc : 1 ≤ c) (U : ∀ k, UnencodeGadget (Y k).Loc O)
    (henum : ∀ k o, ((U k).bad o).enumerator (fun _ => p) ≤ c * p) :
    IsLocalStochasticSet w
      (fun Ψ => Ψ.toLeft.disjSum (univ.sigma fun k => (U k).region (towerPath Ψ k))) (c * p) := by
  have h := (jointGadget (α := α) U).isLocalStochasticSet_region hw.nonneg hp
    (F := id) hw.isLocalStochasticSet (c := c) (by
      rintro (l | ⟨k, o⟩)
      · simp only [jointGadget, Sum.elim_inl, BadFamily.enumerator_singleton, prod_singleton]
        exact le_mul_of_one_le_left hp hc
      · simp only [jointGadget, Sum.elim_inr]
        rw [enumerator_map_mapEmbedding]
        exact henum k o)
  simpa only [id, region_jointGadget] using h

/-! ### Placement on the elementary locations of the two sectors -/

section Place

variable {Q EX EZ : Type*} [Fintype Q] [DecidableEq Q] [Fintype EX] [DecidableEq EX]
  [Fintype EZ] [DecidableEq EZ]

/-- The elementary locations a memory location or a qubit of a tower region is spread onto: a
memory location onto itself, the qubit `o` of the tower `k` onto the elementary location
`plX k o` of the sector of `X` errors and `plZ k o` of the sector of `Z` errors. -/
def placeRel [DecidableEq α] (plX : Fin N → Q ⊕ Q → EX) (plZ : Fin N → Q ⊕ Q → EZ) :
    α ⊕ (Σ _ : Fin N, Q ⊕ Q) → Finset (α ⊕ (EX ⊕ EZ)) :=
  Sum.elim (fun l => {Sum.inl l}) fun ko =>
    {Sum.inr (Sum.inl (plX ko.1 ko.2)), Sum.inr (Sum.inr (plZ ko.1 ko.2))}

omit [Fintype Q] [DecidableEq Q] [Fintype EX] [Fintype EZ] in
theorem biUnion_placeRel [DecidableEq α] (plX : Fin N → Q ⊕ Q → EX)
    (plZ : Fin N → Q ⊕ Q → EZ) (M : Finset α) (R : Fin N → Finset (Q ⊕ Q)) :
    (M.disjSum (univ.sigma R)).biUnion (placeRel plX plZ) =
      M.disjSum ((towerInjReg plX R).disjSum (towerInjReg plZ R)) := by
  ext x
  rw [mem_biUnion]
  constructor
  · rintro ⟨b, hb, hx⟩
    rcases b with l | ko
    · rw [inl_mem_disjSum] at hb
      have e : x = Sum.inl l := by simpa [placeRel] using hx
      rw [e]
      exact inl_mem_disjSum.2 hb
    · rw [inr_mem_disjSum] at hb
      simp only [placeRel, Sum.elim_inr, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact inr_mem_disjSum.2 (inl_mem_disjSum.2 (mem_image.2 ⟨ko, hb, rfl⟩))
      · exact inr_mem_disjSum.2 (inr_mem_disjSum.2 (mem_image.2 ⟨ko, hb, rfl⟩))
  · intro hx
    rcases x with l | e | e
    · exact ⟨Sum.inl l, inl_mem_disjSum.2 (inl_mem_disjSum.1 hx), by simp [placeRel]⟩
    · obtain ⟨ko, hko, rfl⟩ := mem_image.1 (inl_mem_disjSum.1 (inr_mem_disjSum.1 hx))
      exact ⟨Sum.inr ko, inr_mem_disjSum.2 hko, by simp [placeRel]⟩
    · obtain ⟨ko, hko, rfl⟩ := mem_image.1 (inr_mem_disjSum.1 (inr_mem_disjSum.1 hx))
      exact ⟨Sum.inr ko, inr_mem_disjSum.2 hko, by simp [placeRel]⟩

omit [DecidableEq Q] [Fintype EX] [Fintype EZ] in
/-- **The faulty memory locations and the placed tower regions are jointly local stochastic**
(Gottesman `arXiv:1310.2984v3`, Theorem `thm:main` and Section 6; FGL `arXiv:1808.03821`,
Lemma 5). Let the fault paths of all locations have a law `w` local stochastic of rate `p ≥ 0`,
let the adversary choose with a probability kernel `κ`, let the gadgets `U k` of the towers have
enumerators at most `c p` with `c ≥ 1`, and let the placements `plX`, `plZ` put at most `V ≥ 2`
tower qubits on any elementary location. If `0 ≤ s ≤ 1` and `c p ≤ s ^ V`, then under the joint
weight the disjoint union of the faulty memory locations and the injected regions of both
sectors is local stochastic of rate `2 ^ V s`. For `α = Λ ⊕ RLoc β Q T` and `EX`, `EZ` the
elementary locations of the extraction circuit this is the joint hypothesis of
`SingleShotCirc.CompositeFailBound.inject`. -/
theorem isLocalStochasticSet_jointInj [Fintype α] [DecidableEq α] [Finite EX] [Finite EZ]
    {C : Type*} [Fintype C]
    {w : Finset (JointLoc Y α) → ℝ} {p c s : ℝ} (hw : IsLocalStochastic w fun _ => p)
    (hp : 0 ≤ p) (hc : 1 ≤ c) {κ : Finset (JointLoc Y α) → C × TowerChoice Y → ℝ}
    (hκ1 : ∀ Ψ, ∑ x, κ Ψ x = 1) (U : ∀ k, UnencodeGadget (Y k).Loc (Q ⊕ Q))
    (henum : ∀ k o, ((U k).bad o).enumerator (fun _ => p) ≤ c * p)
    (plX : Fin N → Q ⊕ Q → EX) (plZ : Fin N → Q ⊕ Q → EZ) {V : ℕ} (hV : 2 ≤ V)
    (hVX : ∀ e, #(univ.filter fun ko : Σ _ : Fin N, Q ⊕ Q => plX ko.1 ko.2 = e) ≤ V)
    (hVZ : ∀ e, #(univ.filter fun ko : Σ _ : Fin N, Q ⊕ Q => plZ ko.1 ko.2 = e) ≤ V)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hcs : c * p ≤ s ^ V) :
    IsLocalStochasticSet (jointWeight w κ) (fun ω : JointSampleOf Y α C =>
      ω.1.1.toLeft.disjSum
        ((towerInjReg plX fun k => (U k).region (towerPath ω.1.1 k)).disjSum
          (towerInjReg plZ fun k => (U k).region (towerPath ω.1.1 k)))) (2 ^ V * s) := by
  classical
  have := Fintype.ofFinite EX
  have := Fintype.ofFinite EZ
  have hR := isLocalStochasticSet_jointRegion hw hp hc U henum
  have hB := hR.biUnion hw.nonneg hw.sum_eq_one (placeRel plX plZ) (by omega) (fun b => ?_)
    (fun x => ?_) hs0 hs1 hcs
  · have h2 := IsLocalStochasticSet.jointWeight (κ := κ) hκ1 hB
    have e : ∀ Ψ : Finset (JointLoc Y α), (Ψ.toLeft.disjSum
        (univ.sigma fun k => (U k).region (towerPath Ψ k))).biUnion (placeRel plX plZ) =
        Ψ.toLeft.disjSum ((towerInjReg plX fun k => (U k).region (towerPath Ψ k)).disjSum
          (towerInjReg plZ fun k => (U k).region (towerPath Ψ k))) :=
      fun Ψ => biUnion_placeRel plX plZ _ _
    simp only [e] at h2
    exact h2
  · rcases b with l | ko
    · simp only [placeRel, Sum.elim_inl, card_singleton]
      omega
    · exact (card_le_two (a := Sum.inr (Sum.inl (plX ko.1 ko.2)))).trans hV
  · classical
    rcases x with l | e | e
    · refine (card_le_card (t := {Sum.inl l}) fun b hb => ?_).trans
        ((card_singleton _).le.trans (by omega))
      rcases b with l' | ko
      · have h' : (Sum.inl l : α ⊕ (EX ⊕ EZ)) = Sum.inl l' := by
          simpa [placeRel] using (mem_filter.1 hb).2
        rw [Sum.inl_injective h']
        exact mem_singleton_self _
      · exact absurd (mem_filter.1 hb).2 (by simp [placeRel])
    · refine (card_le_card (t := (univ.filter fun ko : Σ _ : Fin N, Q ⊕ Q =>
          plX ko.1 ko.2 = e).map Function.Embedding.inr) fun b hb => ?_).trans
        ((card_map _).trans_le (hVX e))
      rcases b with l' | ko
      · exact absurd (mem_filter.1 hb).2 (by simp [placeRel])
      · have hb' := (mem_filter.1 hb).2
        simp only [placeRel, Sum.elim_inr, mem_insert, mem_singleton, Sum.inr.injEq,
          Sum.inl.injEq, reduceCtorEq, or_false] at hb'
        exact mem_map_of_mem _ (mem_filter.2 ⟨mem_univ _, hb'.symm⟩)
    · refine (card_le_card (t := (univ.filter fun ko : Σ _ : Fin N, Q ⊕ Q =>
          plZ ko.1 ko.2 = e).map Function.Embedding.inr) fun b hb => ?_).trans
        ((card_map _).trans_le (hVZ e))
      rcases b with l' | ko
      · exact absurd (mem_filter.1 hb).2 (by simp [placeRel])
      · have hb' := (mem_filter.1 hb).2
        simp only [placeRel, Sum.elim_inr, mem_insert, mem_singleton, Sum.inr.injEq,
          reduceCtorEq, false_or] at hb'
        exact mem_map_of_mem _ (mem_filter.2 ⟨mem_univ _, hb'.symm⟩)

end Place

/-! ### The tower hypotheses on the joint sample -/

section Towers

variable [Fintype α] [DecidableEq α] {C : Type*} [Fintype C]
  {w : Finset (JointLoc Y α) → ℝ} {κ : Finset (JointLoc Y α) → C × TowerChoice Y → ℝ}

omit [Fintype α] [DecidableEq α] [Fintype C] in
/-- **`hs0` for the tower `k`**: a record of zero ideal probability has joint weight zero. -/
theorem jointWeight_eq_zero_of_rec (k : Fin N) (ω : JointSampleOf Y α C)
    (h : (Y k).frag.recLaw (ω.2 k) = 0) : jointWeight w κ ω = 0 := by
  unfold jointWeight recWeight
  rw [prod_eq_zero (mem_univ k) h, mul_zero]

/-- **`hΦ` for the tower `k`**: its fault path is local stochastic of rate `p` under the joint
weight. -/
theorem isLocalStochasticSet_towerPath_jointWeight {p : ℝ} (hw : IsLocalStochastic w fun _ => p)
    (hκ1 : ∀ Ψ, ∑ x, κ Ψ x = 1) (k : Fin N) :
    IsLocalStochasticSet (jointWeight w κ) (fun ω => towerPath ω.1.1 k) p := by
  have h1 := isLocalStochasticSet_towerPath hw k
  have h2 := IsLocalStochasticSet.jointWeight (κ := κ) hκ1 h1
  exact h2

end Towers

end ConstantOverheadJointNoise
