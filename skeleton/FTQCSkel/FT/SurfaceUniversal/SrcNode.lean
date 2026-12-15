/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.SurfaceUniversal.SrcSource
import FTQCLean.FT.SurfaceFactory

/-!
# A node of a factory: three candidate rounds, the first accepted one delivered

A distillation round (Protocols 13.2 and 17.7) takes `|J|` patch states, the inputs, and either
accepts and delivers one patch state or rejects. `RoundMap` records what a physical round must
satisfy: for every fault set, its outputs over the records have total squared norm the product of
the squared norms of the inputs (the discarded patches are read out completely); outside a
witnessed failure event of weight `δ`,

* (accept) if the round accepts and at most two inputs are not multiples of their targets, the
  output is a multiple of the target `vout` (the code detects two arbitrary input errors);
* (reject) if the round rejects although every input is a multiple of its target, the output
  vanishes (perfect inputs are never rejected, as in Protocol 13.2).

`RoundMap.node` runs three candidates, each on its own inputs from its own children, and
delivers the output of the first accepted candidate (of the last one if none accepts), the
other outputs being read out. It is a `PatchSource` with the weight of one step of the factory
recursion: `3 (δ + C(|J|, 3) u³) + (δ + |J| u)³`, the first term for a candidate with a failed
round or three bad inputs, the second for three candidates each with a failed round or one bad
input (`SurfaceFactory`).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World*, 2026 draft,
Section 17.3.5 (Protocol 17.7) and Section 13.3 (Protocols 13.2 and 13.4).
-/

open Finset Matrix PatchRegister

namespace SurfaceComputation

open LatticeSurgery

open Classical in
/-- **A physical distillation round** on patches of `surfaceCode m`, with inputs `J` of targets
`vin`, the target `vout` of the output, under faults of strength `p` with failure weight `δ`. -/
structure RoundMap (m : ℕ) (J : Type) [Fintype J] (vin : J → F2 → ℂ) (vout : F2 → ℂ)
    (p δ : ℝ) where
  /-- The fault slots of the round. -/
  Slot : Type
  /-- The records of the round. -/
  Rec : Type
  /-- The slots are finitely many. -/
  [fintypeSlot : Fintype Slot]
  /-- Equality of slots is decidable. -/
  [decEqSlot : DecidableEq Slot]
  /-- The records are finitely many. -/
  [fintypeRec : Fintype Rec]
  /-- Equality of records is decidable. -/
  [decEqRec : DecidableEq Rec]
  /-- The output for the faulty slots `F`, the record `r` and the input states `χ`. -/
  out : Finset Slot → Rec → (J → (SurfaceQubit m → F2) → ℂ) → (SurfaceQubit m → F2) → ℂ
  /-- Whether the round accepts. -/
  accept : Rec → Bool
  /-- For every fault set the outputs on code-state inputs have total squared norm that of the
  inputs. -/
  complete : ∀ (F : Finset Slot) (χ : J → (SurfaceQubit m → F2) → ℂ),
    (∀ j, χ j ∈ (surfaceCode m).toStabCode.codeSpace) →
    ∑ r, vecNormSq (out F r χ) = ∏ j, vecNormSq (χ j)
  /-- The outputs on code-state inputs are code states. -/
  mem : ∀ F r (χ : J → (SurfaceQubit m → F2) → ℂ),
    (∀ j, χ j ∈ (surfaceCode m).toStabCode.codeSpace) →
    out F r χ ∈ (surfaceCode m).toStabCode.codeSpace
  /-- The failure event of the round. -/
  fails : Finset Slot × Rec → Prop
  /-- The failure event is witnessed by sets of faulty slots of weight at most `δ`. -/
  witnessed : Witnessed (fun θ : Finset Slot × Rec => θ.1) (fun _ => p) Finset.univ fails δ
  /-- An accepting round with at most two bad code-state inputs delivers the target. -/
  good : ∀ F r (χ : J → (SurfaceQubit m → F2) → ℂ), ¬ fails (F, r) → accept r = true →
    (∀ j, χ j ∈ (surfaceCode m).toStabCode.codeSpace) →
    #{j | ¬ ∃ c : ℂ, χ j = c • patchState m (vin j)} ≤ 2 →
    ∃ c : ℂ, out F r χ = c • patchState m vout
  /-- A rejecting round with inputs that are all multiples of their targets delivers zero. -/
  reject : ∀ F r (χ : J → (SurfaceQubit m → F2) → ℂ), ¬ fails (F, r) → accept r = false →
    (∀ j, ∃ c : ℂ, χ j = c • patchState m (vin j)) → out F r χ = 0

attribute [instance] RoundMap.fintypeSlot RoundMap.decEqSlot RoundMap.fintypeRec
  RoundMap.decEqRec

/-- The candidate delivered by a node: the first accepted one, the last one if none is. -/
def selCand (acc : Fin 3 → Bool) : Fin 3 := if acc 0 then 0 else if acc 1 then 1 else 2

/-- If the delivered candidate is not accepted, no candidate is. -/
theorem apply_eq_false_of_selCand {acc : Fin 3 → Bool} (h : acc (selCand acc) = false)
    (c : Fin 3) : acc c = false := by
  by_cases h0 : acc 0 <;> by_cases h1 : acc 1 <;> simp only [selCand, h0, h1] at h <;>
    fin_cases c <;> simp_all

/-- **Pulling a witnessed event back along an embedding of slots.** If an event of the fault
sets of `S` and of the records `Q` is witnessed with weight `b` under the uniform rate `p`, the
same event read off a run through an embedding `e` of `S` into the locations, and a map `g` to the
records, is witnessed with weight `b` in every region containing the image of `e`. -/
theorem Witnessed.comap {S Q Loc Ω : Type*} [Fintype S] [DecidableEq Loc] {p b : ℝ}
    {E : Finset S × Q → Prop}
    (h : Witnessed (fun θ : Finset S × Q => θ.1) (fun _ => p) univ E b) (e : S ↪ Loc)
    (path : Ω → Finset Loc) (g : Ω → Q) {R : Finset Loc} (hR : ∀ s, e s ∈ R) :
    Witnessed path (fun _ => p) R (fun ω => E (univ.filter fun s => e s ∈ path ω, g ω)) b := by
  obtain ⟨Fam, -, hw, he⟩ := h
  refine ⟨Fam.map (Finset.mapEmbedding e).toEmbedding, fun f hf => ?_, fun ω hω => ?_, ?_⟩
  · obtain ⟨f, -, rfl⟩ := Finset.mem_map.mp hf
    intro l hl
    obtain ⟨s, -, rfl⟩ := Finset.mem_map.mp hl
    exact hR s
  · obtain ⟨f, hf, hfs⟩ := hw _ hω
    refine ⟨f.map e, Finset.mem_map_of_mem _ hf, fun l hl => ?_⟩
    obtain ⟨s, hs, rfl⟩ := Finset.mem_map.mp hl
    exact (Finset.mem_filter.mp (hfs hs)).2
  · simpa [BadFamily.enumerator, Finset.sum_map] using he

/-- **Summing over the words of all coordinates but one.** Summed over the words `w c` of all
coordinates, the product over `c ≠ s` of the squared amplitudes of `v c` at `w c` is the number
of words times the product of the squared norms of the `v c`, `c ≠ s`. -/
theorem sum_prod_erase_normSq {ι W : Type*} [Fintype ι] [DecidableEq ι] [Fintype W]
    (v : ι → W → ℂ) (s : ι) :
    ∑ w : ι → W, ∏ c ∈ univ.erase s, Complex.normSq (v c (w c)) =
      Fintype.card W * ∏ c ∈ univ.erase s, vecNormSq (v c) := by
  set g : ι → W → ℝ := fun c x => if c = s then 1 else Complex.normSq (v c x)
  have hg (f : ι → W → ℝ) (hf : ∀ c, c ≠ s → ∀ x, f c x = g c x) (w : ι → W) :
      ∏ c ∈ univ.erase s, f c (w c) = ∏ c, g c (w c) := by
    rw [← Finset.mul_prod_erase univ _ (mem_univ s)]
    simp only [g, ↓reduceIte, one_mul]
    exact prod_congr rfl fun c hc => hf c (ne_of_mem_erase hc) (w c)
  simp_rw [hg (fun c x => Complex.normSq (v c x)) fun c hc x => by simp [g, hc],
    ← Fintype.prod_sum]
  rw [← Finset.mul_prod_erase univ _ (mem_univ s)]
  simp only [g, ↓reduceIte, sum_const, card_univ, nsmul_eq_mul, mul_one]
  exact congrArg _ (prod_congr rfl fun c hc => by simp [ne_of_mem_erase hc, vecNormSq])

namespace RoundMap

variable {m : ℕ} {J : Type} [Fintype J] [DecidableEq J] {vin : J → F2 → ℂ} {vout : F2 → ℂ}
  {p δ u : ℝ} (R : RoundMap m J vin vout p δ) (ch : Fin 3 → (j : J) → PatchSource m (vin j) p u)

/-- The fault slots of a node: for every candidate, those of its round and of its children. -/
abbrev NodeSlot : Type := Σ c : Fin 3, R.Slot ⊕ Σ j : J, (ch c j).Slot

/-- The records of a node: for every candidate a record of its round and of its children, and
the readout words of the discarded outputs. -/
abbrev NodeRec : Type :=
  ((c : Fin 3) → R.Rec × ((j : J) → (ch c j).Rec)) × (Fin 3 → SurfaceQubit m → F2)

/-- The faulty slots of the round of candidate `c`. -/
def roundSlots (F : Finset (NodeSlot R ch)) (c : Fin 3) : Finset R.Slot :=
  univ.filter fun s => (⟨c, Sum.inl s⟩ : NodeSlot R ch) ∈ F

/-- The faulty slots of the child `j` of candidate `c`. -/
def childSlots (F : Finset (NodeSlot R ch)) (c : Fin 3) (j : J) : Finset (ch c j).Slot :=
  univ.filter fun s => (⟨c, Sum.inr ⟨j, s⟩⟩ : NodeSlot R ch) ∈ F

/-- The output of candidate `c`: its round applied to the states delivered by its children. -/
noncomputable def cand (F : Finset (NodeSlot R ch)) (r : NodeRec R ch) (c : Fin 3) :
    (SurfaceQubit m → F2) → ℂ :=
  R.out (roundSlots R ch F c) (r.1 c).1 fun j => (ch c j).out (childSlots R ch F c j) ((r.1 c).2 j)

/-- The candidate selected on the record `r`. -/
def sel (r : NodeRec R ch) : Fin 3 := selCand fun c => R.accept (r.1 c).1

/-- **The output of a node**: the output of the selected candidate, times the amplitudes of the
readout words of the other outputs, normalized by the number of words of one patch. -/
noncomputable def nodeOut (F : Finset (NodeSlot R ch)) (r : NodeRec R ch) :
    (SurfaceQubit m → F2) → ℂ :=
  ((∏ c ∈ univ.erase (sel R ch r), cand R ch F r c (r.2 c)) *
      ((Real.sqrt (Fintype.card (SurfaceQubit m → F2)) : ℝ) : ℂ)⁻¹) • cand R ch F r (sel R ch r)

open Classical in
/-- Candidate `c` is bad: its round fails or at least three of its children fail. -/
def BadCand (θ : Finset (NodeSlot R ch) × NodeRec R ch) (c : Fin 3) : Prop :=
  R.fails (roundSlots R ch θ.1 c, (θ.2.1 c).1) ∨
    3 ≤ #{j | (ch c j).fails (childSlots R ch θ.1 c j, (θ.2.1 c).2 j)}

/-- Candidate `c` is weak: its round fails or one of its children fails. -/
def WeakCand (θ : Finset (NodeSlot R ch) × NodeRec R ch) (c : Fin 3) : Prop :=
  R.fails (roundSlots R ch θ.1 c, (θ.2.1 c).1) ∨
    ∃ j, (ch c j).fails (childSlots R ch θ.1 c j, (θ.2.1 c).2 j)

/-- The failure event of a node: some candidate is bad, or every candidate is weak. -/
def NodeFails (θ : Finset (NodeSlot R ch) × NodeRec R ch) : Prop :=
  (∃ c, BadCand R ch θ c) ∨ ∀ c, WeakCand R ch θ c

/-- **A candidate is complete**: for every fault set the outputs of candidate `c` over the
records of its round and of its children have total squared norm one. -/
theorem cand_complete (F : Finset (NodeSlot R ch)) (c : Fin 3) :
    ∑ x : R.Rec × ((j : J) → (ch c j).Rec), vecNormSq (R.out (roundSlots R ch F c) x.1
      fun j => (ch c j).out (childSlots R ch F c j) (x.2 j)) = 1 := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine (sum_congr rfl fun y _ => R.complete _ _ fun j => (ch c j).mem _ _).trans ?_
  rw [← Fintype.prod_sum fun j z => vecNormSq ((ch c j).out (childSlots R ch F c j) z)]
  exact prod_eq_one fun j _ => (ch c j).complete _

/-- **A node is complete**: for every fault set its outputs have total squared norm one. -/
theorem nodeOut_complete (F : Finset (NodeSlot R ch)) :
    ∑ r, vecNormSq (nodeOut R ch F r) = 1 := by
  have hN : (0 : ℝ) < Fintype.card (SurfaceQubit m → F2) := Nat.cast_pos.2 Fintype.card_pos
  have hsq : Complex.normSq (((Real.sqrt (Fintype.card (SurfaceQubit m → F2)) : ℝ) : ℂ)⁻¹) =
      (Fintype.card (SurfaceQubit m → F2) : ℝ)⁻¹ := by
    rw [Complex.normSq_inv, Complex.normSq_ofReal, Real.mul_self_sqrt hN.le]
  let V (c : Fin 3) (x : R.Rec × ((j : J) → (ch c j).Rec)) : (SurfaceQubit m → F2) → ℂ :=
    R.out (roundSlots R ch F c) x.1 fun j => (ch c j).out (childSlots R ch F c j) (x.2 j)
  let s (a : (c : Fin 3) → R.Rec × ((j : J) → (ch c j).Rec)) : Fin 3 :=
    selCand fun c => R.accept (a c).1
  have hnode (a w) : vecNormSq (nodeOut R ch F (a, w)) =
      (∏ c ∈ univ.erase (s a), Complex.normSq (V c (a c) (w c))) *
        (Fintype.card (SurfaceQubit m → F2) : ℝ)⁻¹ * vecNormSq (V (s a) (a (s a))) := by
    rw [nodeOut, vecNormSq_smul, Complex.normSq_mul, map_prod, hsq]
    rfl
  have ha (a) : ∑ w, vecNormSq (nodeOut R ch F (a, w)) = ∏ c, vecNormSq (V c (a c)) := by
    simp_rw [hnode, ← Finset.sum_mul, sum_prod_erase_normSq (fun c => V c (a c)) (s a)]
    rw [← Finset.prod_erase_mul _ _ (mem_univ (s a))]
    field_simp
  rw [Fintype.sum_prod_type]
  simp_rw [ha]
  rw [← Fintype.prod_sum fun c x => vecNormSq (V c x)]
  exact prod_eq_one fun c _ => cand_complete R ch F c

/-- **The law of a node**: unless the node fails, it delivers a multiple of the target. -/
theorem nodeOut_law (F : Finset (NodeSlot R ch)) (r : NodeRec R ch)
    (h : ¬ NodeFails R ch (F, r)) : ∃ c : ℂ, nodeOut R ch F r = c • patchState m vout := by
  simp only [NodeFails, BadCand, WeakCand, not_or, not_exists, not_forall, not_le] at h
  obtain ⟨hbad, c₀, hround₀, hchild₀⟩ := h
  by_cases hacc : R.accept (r.1 (sel R ch r)).1 = true
  · obtain ⟨hround, hthree⟩ := hbad (sel R ch r)
    obtain ⟨k, hk⟩ : ∃ k : ℂ, cand R ch F r (sel R ch r) = k • patchState m vout := by
      refine R.good _ _ _ hround hacc (fun j => (ch _ j).mem _ _) ?_
      refine le_trans (card_le_card fun j hj => ?_) (Nat.le_of_lt_succ hthree)
      simp only [mem_filter, mem_univ, true_and] at hj ⊢
      exact of_not_not fun hf => hj ((ch _ j).law _ _ hf)
    exact ⟨_, by rw [nodeOut, hk, smul_smul]⟩
  · have hz : cand R ch F r c₀ = 0 :=
      R.reject _ _ _ hround₀ (apply_eq_false_of_selCand (acc := fun c => R.accept (r.1 c).1)
        (Bool.eq_false_iff.2 hacc) c₀) fun j => (ch c₀ j).law _ _ (hchild₀ j)
    refine ⟨0, ?_⟩
    rw [zero_smul, nodeOut]
    by_cases hc : c₀ = sel R ch r
    · rw [← hc, hz, smul_zero]
    · rw [prod_eq_zero (mem_erase.2 ⟨hc, mem_univ _⟩) (by rw [hz]; rfl), zero_mul, zero_smul]

/-- The part of a node a slot belongs to: its candidate, and its child (`none` for the
round). -/
def slotPart : NodeSlot R ch → Fin 3 × Option J
  | ⟨c, Sum.inl _⟩ => (c, none)
  | ⟨c, Sum.inr y⟩ => (c, some y.fst)

/-- The failure of the round of candidate `c` is witnessed with weight `δ` on the slots of that
round. -/
theorem roundFails_witnessed (c : Fin 3) :
    Witnessed (fun θ : Finset (NodeSlot R ch) × NodeRec R ch => θ.1) (fun _ => p)
      (univ.filter fun x => slotPart R ch x = (c, none))
      (fun θ => R.fails (roundSlots R ch θ.1 c, (θ.2.1 c).1)) δ :=
  R.witnessed.comap ⟨fun s => ⟨c, Sum.inl s⟩, fun _ _ h => by simpa using h⟩
    (fun θ : Finset (NodeSlot R ch) × NodeRec R ch => θ.1) (fun θ => (θ.2.1 c).1)
    fun _ => mem_filter.2 ⟨mem_univ _, rfl⟩

/-- The failure of the child `j` of candidate `c` is witnessed with weight `u` on the slots of
that child. -/
theorem childFails_witnessed (c : Fin 3) (j : J) :
    Witnessed (fun θ : Finset (NodeSlot R ch) × NodeRec R ch => θ.1) (fun _ => p)
      (univ.filter fun x => slotPart R ch x = (c, some j))
      (fun θ => (ch c j).fails (childSlots R ch θ.1 c j, (θ.2.1 c).2 j)) u :=
  (ch c j).witnessed.comap ⟨fun s => ⟨c, Sum.inr ⟨j, s⟩⟩, fun _ _ h => by simpa using h⟩
    (fun θ : Finset (NodeSlot R ch) × NodeRec R ch => θ.1) (fun θ => (θ.2.1 c).2 j)
    fun _ => mem_filter.2 ⟨mem_univ _, rfl⟩

/-- The slots of the round and of the children of candidate `c` belong to candidate `c`. -/
theorem union_slotPart_subset (c : Fin 3) :
    (univ.filter fun x => slotPart R ch x = (c, none)) ∪
        univ.biUnion (fun j => univ.filter fun x => slotPart R ch x = (c, some j)) ⊆
      univ.filter fun x => (slotPart R ch x).1 = c := by
  intro x hx
  simp only [mem_union, mem_filter, mem_biUnion, mem_univ, true_and] at hx ⊢
  rcases hx with hx | ⟨j, hx⟩ <;> rw [hx]

/-- **A bad candidate is witnessed**: on the slots of candidate `c`, with weight
`δ + C(|J|, 3) u³` (its round fails, or three of its children fail). -/
theorem badCand_witnessed (hp : 0 ≤ p) (c : Fin 3) :
    Witnessed (fun θ : Finset (NodeSlot R ch) × NodeRec R ch => θ.1) (fun _ => p)
      (univ.filter fun x => (slotPart R ch x).1 = c) (fun θ => BadCand R ch θ c)
      (δ + (Fintype.card J).choose 3 * u ^ 3) := by
  have h3 := Witnessed.atLeast (fun _ => hp) 3 (fun j j' hj => disjoint_filter.2
    fun x _ h h' => hj (by simpa [h] using h')) (childFails_witnessed R ch c)
  refine ((roundFails_witnessed R ch c).or (fun _ => hp) h3).mono
    (union_slotPart_subset R ch c) (fun θ h => ?_) le_rfl
  rcases h with h | h
  · exact Or.inl h
  · obtain ⟨S, hS, hcard⟩ := exists_subset_card_eq h
    refine Or.inr ⟨S, mem_powersetCard.2 ⟨subset_univ _, hcard⟩, fun j hj => ?_⟩
    simpa using hS hj

/-- **A weak candidate is witnessed**: on the slots of candidate `c`, with weight `δ + |J| u`
(its round fails, or one of its children fails). -/
theorem weakCand_witnessed (hp : 0 ≤ p) (c : Fin 3) :
    Witnessed (fun θ : Finset (NodeSlot R ch) × NodeRec R ch => θ.1) (fun _ => p)
      (univ.filter fun x => (slotPart R ch x).1 = c) (fun θ => WeakCand R ch θ c)
      (δ + Fintype.card J * u) := by
  refine ((roundFails_witnessed R ch c).or (fun _ => hp)
    (Witnessed.biUnion (fun _ => hp) univ fun j _ => childFails_witnessed R ch c j)).mono
    (union_slotPart_subset R ch c) (fun θ h => ?_) (by rw [sum_const, card_univ, nsmul_eq_mul])
  rcases h with h | ⟨j, hj⟩
  · exact Or.inl h
  · exact Or.inr ⟨j, mem_univ _, hj⟩

-- The bound holds without `0 ≤ δ` and `0 ≤ u`: only the nonnegativity of the rate is used.
set_option linter.unusedVariables false in
/-- **The failure of a node is witnessed** with the weight of one step of the factory
recursion. -/
theorem nodeFails_witnessed (hp : 0 ≤ p) (hδ : 0 ≤ δ) (hu : 0 ≤ u) :
    Witnessed (fun θ : Finset (NodeSlot R ch) × NodeRec R ch => θ.1) (fun _ => p) Finset.univ
      (NodeFails R ch)
      (3 * (δ + (Fintype.card J).choose 3 * u ^ 3) + (δ + Fintype.card J * u) ^ 3) := by
  have hB := Witnessed.biUnion (fun _ => hp) univ fun c _ => badCand_witnessed R ch hp c
  have hW := Witnessed.biInter (fun _ => hp) univ
    (fun c _ c' _ h => disjoint_filter.2 fun x _ hx hx' => h (hx.symm.trans hx'))
    fun c _ => weakCand_witnessed R ch hp c
  refine (hB.or (fun _ => hp) hW).mono (subset_univ _) (fun θ h => ?_) (by simp [mul_add])
  rcases h with ⟨c, hc⟩ | h
  · exact Or.inl ⟨c, mem_univ _, hc⟩
  · exact Or.inr fun c _ => h c

/-- **The node of three candidates** as a source of the target `vout`. -/
noncomputable def node (hp : 0 ≤ p) (hδ : 0 ≤ δ) (hu : 0 ≤ u) :
    PatchSource m vout p
      (3 * (δ + (Fintype.card J).choose 3 * u ^ 3) + (δ + Fintype.card J * u) ^ 3) where
  Slot := NodeSlot R ch
  Rec := NodeRec R ch
  decEqRec := Classical.decEq _
  out := nodeOut R ch
  complete := nodeOut_complete R ch
  mem _ _ := Submodule.smul_mem _ _ (R.mem _ _ _ fun _ => PatchSource.mem _ _ _)
  fails := NodeFails R ch
  witnessed := nodeFails_witnessed R ch hp hδ hu
  law := nodeOut_law R ch

end RoundMap

end SurfaceComputation
