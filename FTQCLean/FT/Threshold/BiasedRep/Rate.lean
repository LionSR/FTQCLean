/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.BiasedRep.Charge

/-!
# The rate of the encoded locations under biased noise

Let the gadgets have blocks of `n = 2 t + 1` qubits and `r = 2 u + 1` repetitions of a parity, and
let the noise of the encoded circuit have the rate `ε` for dephasing faults and `ε'` for the other
faults. Then the simulated circuit has noise of rate at most (`BiasedRep.encRate`)

`(5 n r + 4 n + 4 r) ε' + C(r, u + 1) ([(2 n + 2) ε]^(u+1) + [(3 n + 2) ε]^(u+1))
  + 2 C(n, t + 1) [(r + 1) ε]^(t+1) + C(n, t + 1) ([(3 r + 2) ε]^(t+1) + [(2 r + 2) ε]^(t+1))`

(`BiasedRep.exists_reduce_enc`). The first term counts the used labels of a gadget: at most `5 n r`
couplings, `2 n` preparations and `2 n` measurements of block qubits, `2 r` preparations and `2 r`
measurements of the ancilla. The second one is for the two parities, with two and three blocks. The
third one is for the `X` measurements of the two input blocks without errors of the inputs, and the
last one for the `Z` errors of the two output blocks, counted from the preparation of a block to its
measurement: a qubit of a block goes through at most `3 r` couplings.

The published bound is `7 n ^ 2 ε' + 2 C(n, (n+1)/2) ([(2 n + 2) ε]^((n+1)/2) +
[(3 n + 2) ε]^((n+1)/2))` for `r = n`; the present one is lower in the first term, since a gadget
has two parities with five blocks altogether, and contains the additional third term.

## Main definitions

* `BiasedRep.encRate`: the bound.

## Main statements

* `BiasedRep.exists_reduce_enc`: the simulated noise.

Source: P. Aliferis and J. Preskill, *Fault-tolerant quantum computation against biased noise*,
arXiv:0710.1301, Section IV, eq. (5)–(9); D. Gottesman, *Surviving as a Quantum Computer in a
Classical World* (draft of 31 March 2026), Section 14.3 (Theorem 14.6), Section 15.5.
-/

open Finset

namespace BiasedRep

open CSSTower (Op Fault SelectCircuit)

/-! ### The numbers of couplings -/

section Card

variable {Q L : Type} [DecidableEq L] {t u : ℕ} {l : L} {b : Bool} {op : Op Q}

/-- A location of each of the four types. -/
def kinds : Fin 4 → Op Bool :=
  ![.prep false, .cnot false true Bool.false_ne_true, .meas false, .wait false]

/-- The blocks in the parities depend on the type of the location. -/
theorem exists_inc_eq (b : Bool) (op : Op Q) : ∃ o, inc b op = inc b (kinds o) := by
  cases op with
  | prep a => exact ⟨0, rfl⟩
  | cnot a c h => exact ⟨1, rfl⟩
  | meas a => exact ⟨2, rfl⟩
  | wait a => exact ⟨3, rfl⟩

theorem card_inc_le (b : Bool) (op : Op Q) (z : Bool) :
    #{s | inc b op z s = true} ≤ bif z then 3 else 2 := by
  obtain ⟨o, h⟩ := exists_inc_eq b op
  rw [h]
  clear h op
  revert b z o
  decide

theorem card_inc_in_le (b : Bool) (op : Op Q) (j : Bool) :
    #{z | inc b op z (false, j) = true} ≤ 1 := by
  obtain ⟨o, h⟩ := exists_inc_eq b op
  rw [h]
  clear h op
  revert b j o
  decide

theorem card_inc_out_le (b : Bool) (op : Op Q) (p : Bool) :
    #{z | inc b op z (true, p) = true} ≤ if p = b then 2 else 1 := by
  obtain ⟨o, h⟩ := exists_inc_eq b op
  rw [h]
  clear h op
  revert b p o
  decide

theorem card_inc_all_le (b : Bool) (op : Op Q) :
    #{y : Bool × Bool × Bool | inc b op y.1 y.2 = true} ≤ 5 := by
  obtain ⟨o, h⟩ := exists_inc_eq b op
  rw [h]
  clear h op
  revert b o
  decide

theorem card_parGroup_le (z : Bool) (k : Fin (2 * u + 1)) :
    #(parGroup (t := t) l b op z k) ≤ 2 + (bif z then 3 else 2) * (2 * t + 1) := by
  refine (card_union_le _ _).trans (add_le_add card_le_two (card_image_le.trans ?_))
  rw [card_product, card_univ, Fintype.card_fin]
  exact Nat.mul_le_mul_right _ (card_inc_le b op z)

theorem card_inGroup_le (j : Bool) (i : Fin (2 * t + 1)) :
    #(inGroup (u := u) l b op j i) ≤ 1 + (2 * u + 1) := by
  refine (card_union_le _ _).trans (add_le_add (card_singleton _).le (card_image_le.trans ?_))
  rw [card_product, card_univ, Fintype.card_fin]
  exact (Nat.mul_le_mul_right _ (card_inc_in_le b op j)).trans (one_mul _).le

theorem card_outGroup_le (p : Bool) (i : Fin (2 * t + 1)) :
    #(outGroup (u := u) l b op p i) ≤ 1 + (if p = b then 2 else 1) * (2 * u + 1) := by
  refine (card_union_le _ _).trans (add_le_add (card_singleton _).le (card_image_le.trans ?_))
  rw [card_product, card_univ, Fintype.card_fin]
  exact Nat.mul_le_mul_right _ (card_inc_out_le b op p)

/-- **The number of the used labels of a gadget.** -/
theorem card_act_le (b : Bool) (op : Op Q) : #{a : Lab t u | act b op a = true} ≤
    5 * ((2 * t + 1) * (2 * u + 1)) + 4 * (2 * t + 1) + 4 * (2 * u + 1) := by
  classical
  have h : (univ.filter fun a : Lab t u => act b op a = true) ⊆
      ((univ.filter fun y : Bool × Bool × Bool => inc b op y.1 y.2 = true) ×ˢ
        (univ : Finset (Fin (2 * t + 1) × Fin (2 * u + 1)))).image
          (fun y => .cpl y.1.1 y.2.2 y.1.2 y.2.1) ∪
      ((univ : Finset ((Bool × Bool) × Fin (2 * t + 1))).image
          (fun y => if y.1.1 then .fresh y.1.2 y.2 else .mx y.1.2 y.2) ∪
        (univ : Finset ((Bool × Bool) × Fin (2 * u + 1))).image
          fun y => if y.1.1 then .anc y.1.2 y.2 else .read y.1.2 y.2) := by
    intro a ha
    have ha := (mem_filter.mp ha).2
    simp only [mem_union, mem_image, mem_product, mem_filter, mem_univ, true_and, and_true]
    cases a with
    | fresh p i => exact Or.inr (Or.inl ⟨((true, p), i), rfl⟩)
    | mx j i => exact Or.inr (Or.inl ⟨((false, j), i), rfl⟩)
    | anc z k => exact Or.inr (Or.inr ⟨((true, z), k), rfl⟩)
    | read z k => exact Or.inr (Or.inr ⟨((false, z), k), rfl⟩)
    | cpl z k s i => exact Or.inl ⟨((z, s), (i, k)), ha, rfl⟩
    | close => exact absurd ha Bool.false_ne_true
  refine (card_le_card h).trans ((card_union_le _ _).trans ?_)
  rw [add_assoc]
  refine add_le_add (card_image_le.trans ?_) ((card_union_le _ _).trans (add_le_add
    (card_image_le.trans ?_) (card_image_le.trans ?_)))
  · rw [card_product, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact Nat.mul_le_mul_right _ (card_inc_all_le b op)
  · rw [card_univ, Fintype.card_prod, Fintype.card_fin]
    exact le_rfl
  · rw [card_univ, Fintype.card_prod, Fintype.card_fin]
    exact le_rfl

end Card

/-! ### The groups are disjoint -/

section Disjoint

variable {Q L : Type} [DecidableEq L] {t u : ℕ} {l : L} {b : Bool} {op : Op Q}

theorem disjoint_parGroup (z : Bool) (k k' : Fin (2 * u + 1)) (h : k ≠ k') :
    Disjoint (parGroup (t := t) l b op z k) (parGroup l b op z k') := by
  refine disjoint_left.mpr fun y hy hy' => h ?_
  rcases mem_parGroup.mp hy with rfl | rfl | ⟨s, i, -, rfl⟩ <;>
    rcases mem_parGroup.mp hy' with h | h | ⟨s, i, -, h⟩ <;> simp_all

theorem disjoint_inGroup (j : Bool) (i i' : Fin (2 * t + 1)) (h : i ≠ i') :
    Disjoint (inGroup (u := u) l b op j i) (inGroup l b op j i') := by
  refine disjoint_left.mpr fun y hy hy' => h ?_
  rcases mem_inGroup.mp hy with rfl | ⟨z, k, -, rfl⟩ <;>
    rcases mem_inGroup.mp hy' with h | ⟨z, k, -, h⟩ <;> simp_all

variable {Out : Type} {D : SelectCircuit Out} {κ : Type}

theorem disjoint_wireGroup (cons : D.L × Bool → (D.L × Bool) ⊕ κ) (w : D.L × Bool)
    (i i' : Fin (2 * t + 1)) (h : i ≠ i') :
    Disjoint (wireGroup (u := u) cons w i) (wireGroup cons w i') := by
  refine disjoint_left.mpr fun y hy hy' => h ?_
  unfold wireGroup at hy hy'
  cases hv : cons w with
  | inr x =>
    rw [hv] at hy hy'
    simp only [union_empty] at hy hy'
    rcases mem_outGroup.mp hy with rfl | ⟨z, k, -, rfl⟩ <;>
      rcases mem_outGroup.mp hy' with h | ⟨z, k, -, h⟩ <;> simp_all
  | inl v =>
    rw [hv] at hy hy'
    rcases mem_union.mp hy with hy | hy <;> rcases mem_union.mp hy' with hy' | hy'
    · rcases mem_outGroup.mp hy with rfl | ⟨z, k, -, rfl⟩ <;>
        rcases mem_outGroup.mp hy' with h | ⟨z, k, -, h⟩ <;> simp_all
    · rcases mem_outGroup.mp hy with rfl | ⟨z, k, -, rfl⟩ <;>
        rcases mem_inGroup.mp hy' with h | ⟨z, k, -, h⟩ <;> simp_all
    · rcases mem_inGroup.mp hy with rfl | ⟨z, k, -, rfl⟩ <;>
        rcases mem_outGroup.mp hy' with h | ⟨z, k, -, h⟩ <;> simp_all
    · rcases mem_inGroup.mp hy with rfl | ⟨z, k, -, rfl⟩ <;>
        rcases mem_inGroup.mp hy' with h | ⟨z, k, -, h⟩ <;> simp_all

end Disjoint

/-! ### The rate -/

/-- **The rate of the simulated locations** for gadgets with blocks of `2 t + 1` qubits and
`2 u + 1` repetitions, at the rates `ε` of dephasing and `ε'` of other faults. -/
noncomputable def encRate (t u : ℕ) (ε ε' : ℝ) : ℝ :=
  (5 * ((2 * t + 1) * (2 * u + 1)) + 4 * (2 * t + 1) + 4 * (2 * u + 1) : ℕ) * ε' +
    ((2 * u + 1).choose (u + 1) * (((2 + 2 * (2 * t + 1) : ℕ) * ε) ^ (u + 1) +
        ((2 + 3 * (2 * t + 1) : ℕ) * ε) ^ (u + 1)) +
      (2 * ((2 * t + 1).choose (t + 1) * ((1 + (2 * u + 1) : ℕ) * ε) ^ (t + 1)) +
        (2 * t + 1).choose (t + 1) * (((2 + 3 * (2 * u + 1) : ℕ) * ε) ^ (t + 1) +
          ((2 + 2 * (2 * u + 1) : ℕ) * ε) ^ (t + 1))))

section Rate

variable {Out : Type} {D : SelectCircuit Out} {t u : ℕ} {κ : Type}

/-- The weight of a set of dephasing faults. -/
theorem sum_le_of_inl {L : Type} {G : Finset ((L × Lab t u) ⊕ (L × Lab t u))} {m : ℕ}
    (hG : #G ≤ m) (hl : ∀ y ∈ G, ∃ a, y = .inl a) {p : (L × Lab t u) ⊕ (L × Lab t u) → ℝ}
    {ε : ℝ} (hε : 0 ≤ ε) (hp : ∀ a, p (.inl a) ≤ ε) : ∑ y ∈ G, p y ≤ m * ε := by
  refine (sum_le_card_nsmul G p ε fun y hy => ?_).trans ?_
  · obtain ⟨a, rfl⟩ := hl y hy
    exact hp a
  · rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hG) hε

theorem card_wireGroup_le (cons : D.L × Bool → (D.L × Bool) ⊕ κ) (l : D.L) (q : Bool)
    (i : Fin (2 * t + 1)) : #(wireGroup (u := u) cons (l, q) i) ≤
      2 + (if q = D.basis l then 3 else 2) * (2 * u + 1) := by
  have h1 := card_outGroup_le (l := l) (u := u) (b := D.basis l) (op := D.opAt l) q i
  refine (card_union_le _ _).trans ((Nat.add_le_add h1 (?_ : _ ≤ 1 + (2 * u + 1))).trans ?_)
  · cases cons (l, q) with
    | inl v => exact card_inGroup_le _ _
    | inr x => exact Nat.zero_le _
  · split_ifs <;> omega

theorem exists_inl_of_mem_wireGroup {cons : D.L × Bool → (D.L × Bool) ⊕ κ} {w : D.L × Bool}
    {i : Fin (2 * t + 1)} {y : (D.L × Lab t u) ⊕ (D.L × Lab t u)} (hy : y ∈ wireGroup cons w i) :
    ∃ a, y = .inl a := by
  rcases mem_union.mp hy with hy | hy
  · rcases mem_outGroup.mp hy with rfl | ⟨z, k, -, rfl⟩ <;> exact ⟨_, rfl⟩
  · cases hv : cons w with
    | inl v =>
      rw [hv] at hy
      rcases mem_inGroup.mp hy with rfl | ⟨z, k, -, rfl⟩ <;> exact ⟨_, rfl⟩
    | inr x =>
      rw [hv] at hy
      exact absurd hy (notMem_empty _)

theorem sum_pick_wireGroup_le (cons : D.L × Bool → (D.L × Bool) ⊕ κ) (l : D.L) (q : Bool)
    {p : (D.L × Lab t u) ⊕ (D.L × Lab t u) → ℝ} (h0 : ∀ y, 0 ≤ p y) {ε : ℝ} (hε : 0 ≤ ε)
    (hp : ∀ a, p (.inl a) ≤ ε) :
    ∑ S ∈ FaultGroups.pick (wireGroup cons (l, q)) (t + 1), ∏ y ∈ S, p y ≤
      (2 * t + 1).choose (t + 1) *
        ((2 + (if q = D.basis l then 3 else 2) * (2 * u + 1) : ℕ) * ε) ^ (t + 1) := by
  have hw : ∀ i, ∑ y ∈ wireGroup cons (l, q) i, p y ≤
      (2 + (if q = D.basis l then 3 else 2) * (2 * u + 1) : ℕ) * ε := fun i =>
    sum_le_of_inl (card_wireGroup_le cons l q i) (fun y hy => exists_inl_of_mem_wireGroup hy) hε hp
  refine (FaultGroups.sum_pick_le (disjoint_wireGroup cons (l, q)) (t + 1) h0 hw).trans_eq ?_
  rw [Fintype.card_fin]

/-- **The weight of the malignant sets of a location.** -/
theorem sum_malignant_le (cons : D.L × Bool → (D.L × Bool) ⊕ κ) (l : D.L)
    {p : (D.L × Lab t u) ⊕ (D.L × Lab t u) → ℝ} (h0 : ∀ y, 0 ≤ p y) {ε ε' : ℝ}
    (hp : ∀ a, p (.inl a) ≤ ε) (hp' : ∀ a, p (.inr a) ≤ ε') :
    ∑ S ∈ malignant cons l, ∏ y ∈ S, p y ≤ encRate t u ε ε' := by
  have hε : 0 ≤ ε := (h0 _).trans (hp (l, .close))
  have hε' : 0 ≤ ε' := (h0 _).trans (hp' (l, .close))
  have hprod : ∀ S : Finset ((D.L × Lab t u) ⊕ (D.L × Lab t u)), 0 ≤ ∏ y ∈ S, p y :=
    fun S => prod_nonneg fun y _ => h0 y
  have hunion : ∀ A B : Finset (Finset ((D.L × Lab t u) ⊕ (D.L × Lab t u))),
      ∑ S ∈ A ∪ B, ∏ y ∈ S, p y ≤ ∑ S ∈ A, ∏ y ∈ S, p y + ∑ S ∈ B, ∏ y ∈ S, p y := fun A B => by
    rw [← sum_union_inter]
    exact le_add_of_nonneg_right (sum_nonneg fun S _ => hprod S)
  have hbool : ∀ A : Bool → Finset (Finset ((D.L × Lab t u) ⊕ (D.L × Lab t u))),
      ∑ S ∈ univ.biUnion A, ∏ y ∈ S, p y ≤
        ∑ S ∈ A true, ∏ y ∈ S, p y + ∑ S ∈ A false, ∏ y ∈ S, p y := fun A =>
    (sum_biUnion_le_sum_of_nonneg _ _ _ hprod).trans (Fintype.sum_bool _).le
  have hcard : ∀ n : ℕ, Fintype.card (Fin n) = n := Fintype.card_fin
  refine (hunion _ _).trans (add_le_add ?_ ((hunion _ _).trans (add_le_add ?_
    ((hunion _ _).trans (add_le_add ?_ ?_)))))
  · refine (sum_image_le_sum_of_nonneg _ _ _ hprod).trans ?_
    simp only [prod_singleton]
    refine (sum_le_card_nsmul _ _ ε' fun a _ => hp' _).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_act_le _ _)) hε'
  · refine (hbool _).trans ?_
    have h := fun z => FaultGroups.sum_pick_le (disjoint_parGroup (t := t) (u := u) (l := l)
      (b := D.basis l) (op := D.opAt l) z) (u + 1) h0 fun k => sum_le_of_inl
        (card_parGroup_le z k) (fun y hy => by
          rcases mem_parGroup.mp hy with rfl | rfl | ⟨s, i, -, rfl⟩ <;> exact ⟨_, rfl⟩) hε hp
    simp only [hcard] at h
    rw [mul_add, add_comm (_ * ((2 + 2 * (2 * t + 1) : ℕ) * ε) ^ (u + 1))]
    exact add_le_add (h true) (h false)
  · refine (hbool _).trans ?_
    have h := fun j => FaultGroups.sum_pick_le (disjoint_inGroup (t := t) (u := u) (l := l)
      (b := D.basis l) (op := D.opAt l) j) (t + 1) h0 fun i => sum_le_of_inl
        (card_inGroup_le j i) (fun y hy => by
          rcases mem_inGroup.mp hy with rfl | ⟨z, k, -, rfl⟩ <;> exact ⟨_, rfl⟩) hε hp
    simp only [hcard] at h
    exact (add_le_add (h true) (h false)).trans_eq (two_mul _).symm
  · refine (hbool _).trans ?_
    have h := fun q => sum_pick_wireGroup_le cons l q h0 hε hp
    rw [mul_add]
    have h3 := h true
    have h4 := h false
    cases hb : D.basis l
    · rw [hb, ite_eq_right (by decide)] at h3
      rw [hb, ite_eq_left rfl] at h4
      exact (add_comm _ _).trans_le (add_le_add h4 h3)
    · rw [hb, ite_eq_left rfl] at h3
      rw [hb, ite_eq_right Bool.false_ne_true] at h4
      exact add_le_add h3 h4

/-- **Biased noise on the encoded circuit is simulated by noise of rate `BiasedRep.encRate` on
`D`**, for a circuit whose choices read earlier records and do not depend on the tape and whose
wires are used once. -/
theorem exists_reduce_enc [Fintype Out] [DecidableEq Out] (hD : D.ChecksBefore) (hT : D.TapeFree)
    {out : κ → D.Q} (hU : D.OnceUsed out) {I : Type*} [Fintype I]
    (ν : AdvNoise ((enc D t u).biased frame) I) {ε ε' : ℝ} (hν : ∀ y, ν.rate (.inl y) ≤ ε)
    (hν' : ∀ y, ν.rate (.inr y) ≤ ε') :
    ∃ ν' : AdvNoise D.noisy I, ν'.out = ν.out ∧ ∀ l, ν'.rate l ≤ encRate t u ε ε' := by
  obtain ⟨cons, hc⟩ := hU
  obtain ⟨ν', h1, h2⟩ := ν.exists_reduce_of_witness (N₀ := D.noisy) (malignant cons)
    (exists_reduced_real hD hT fun c => (hc c).1)
  exact ⟨ν', h1, fun l => (h2 l).trans_le (sum_malignant_le cons l ν.rate_nonneg hν hν')⟩

end Rate

/-- **The rate for blocks of eleven qubits and eleven repetitions** at `ε = 2.53 × 10⁻³` and
`ε' = 10⁻⁴ ε` is below `6.7 × 10⁻⁴`. -/
theorem encRate_five_le : encRate 5 5 (253 / 10 ^ 5) (253 / 10 ^ 9) ≤ 67 / 100000 := by
  unfold encRate
  have h : (2 * 5 + 1).choose (5 + 1) = 462 := by decide +kernel
  rw [h]
  norm_num

end BiasedRep
