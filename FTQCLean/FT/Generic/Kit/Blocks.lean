/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.Compiled.AmplitudeClasses
import FTQCLean.FT.Generic.Scheduling.Reorder

/-!
# Programs one after another on the same systems

A program can be put together from parts that are run one after another on the same systems, each
with a classical memory of its own. If every part maps a subspace into the next one on its good
fault paths, the whole program maps the first subspace into the last one on the fault paths whose
parts are all good, and the total amplitudes of the other fault paths combine as
`(1 + e₁) (1 + e₂) - 1` (Gottesman, *Surviving as a Quantum Computer in a Classical World*,
Section 15.8.3, Lemma 15.7). The systems of a part can be reused by the next one.

## Main definitions

* `Kit.LocData.both`: two families of locations on the same systems.
* `Kit.LocData.along`: a family of locations on some of the systems.

## Main statements

* `Kit.LocData.act_ops_both`: the runs through two parts.
* `Kit.LocData.ops_along`: the runs on some of the systems.
* `AmpLE.sum`: **the total amplitude of the fault paths with a bad part.**
* `ampLE_empty`: the total amplitude of the fault paths with a fault.
* `Kit.timeList_idxOf`: a list of locations in the order of its members.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definition 10.1, Section 15.8.3.
-/

open Finset Matrix

namespace HilbertMB

universe w

/-! ### Amplitudes -/

section Amplitude

variable {L L₁ L₂ : Type} [Fintype L] [DecidableEq L] [Fintype L₁] [DecidableEq L₁] [Fintype L₂]
  [DecidableEq L₂]

open Classical in
/-- The total amplitude of the fault paths outside `𝒢` for a family that is bounded by `c` times the
rates. -/
theorem AmpLE.le_mul {𝒢 : Set (Finset L)} {ρ : L → ℝ} {e : ℝ} (h : AmpLE.{w} 𝒢 ρ e)
    (hρ : ∀ l, 0 ≤ ρ l) {V : Type w} [NormedAddCommGroup V] [NormedSpace ℝ V] {W : Finset L → V}
    {c : ℝ} (hc : 0 ≤ c) (hW : ∀ S, ‖∑ Φ with S ⊆ Φ, W Φ‖ ≤ c * ∏ l ∈ S, ρ l) :
    ‖∑ Φ with Φ ∉ 𝒢, W Φ‖ ≤ c * e := by
  have key : ∀ c', c < c' → ‖∑ Φ with Φ ∉ 𝒢, W Φ‖ ≤ c' * e := fun c' hc' => by
    have h0 : 0 < c' := hc.trans_lt hc'
    have h1 := h V (fun Φ => c'⁻¹ • W Φ) fun S => by
      rw [← smul_sum, norm_smul, norm_inv, Real.norm_of_nonneg h0.le, inv_mul_le_iff₀ h0]
      exact (hW S).trans (mul_le_mul_of_nonneg_right hc'.le (prod_nonneg fun l _ => hρ l))
    rwa [← smul_sum, norm_smul, norm_inv, Real.norm_of_nonneg h0.le, inv_mul_le_iff₀ h0] at h1
  have h2 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add c
  rw [add_zero] at h2
  exact ge_of_tendsto' (h2.mul_const e) fun n => key _ (lt_add_of_pos_right c (by positivity))

/-- **The fault paths with a fault** have the total amplitude `∏ (1 + ρ l) - 1`. -/
theorem ampLE_empty (ρ : L → ℝ) : AmpLE.{w} {(∅ : Finset L)} ρ (∏ l, (1 + ρ l) - 1) := by
  classical
  generalize h𝒢 : ({(∅ : Finset L)} : Set (Finset L)) = 𝒢
  intro V _ _ W hW
  refine le_of_eq_of_le (congrArg norm (sum_congr (filter_congr fun Φ _ => ?_) fun _ _ => rfl))
    (NonMarkovianThreshold.norm_sum_nonempty_le hW)
  rw [← h𝒢]
  exact ne_empty_iff_nonempty

/-- No fault path is bad. -/
theorem ampLE_univ (ρ : L → ℝ) {e : ℝ} (he : 0 ≤ e) :
    AmpLE.{w} (Set.univ : Set (Finset L)) ρ e := by
  classical
  generalize h𝒢 : (Set.univ : Set (Finset L)) = 𝒢
  intro V _ _ W _
  rw [filter_false_of_mem fun Φ _ h => h (h𝒢 ▸ Set.mem_univ Φ), sum_empty, norm_zero]
  exact he

/-- **The total amplitude of the fault paths with a bad part** (Gottesman, Section 15.8.3): for two
parts of a circuit whose bad fault paths have the total amplitudes `e₁` and `e₂`, the fault paths of
the circuit of which one part is bad have the total amplitude `(1 + e₁) (1 + e₂) - 1`. -/
theorem AmpLE.sum {𝒢₁ : Set (Finset L₁)} {𝒢₂ : Set (Finset L₂)} {ρ₁ : L₁ → ℝ} {ρ₂ : L₂ → ℝ}
    {e₁ e₂ : ℝ} (h₁ : AmpLE.{w} 𝒢₁ ρ₁ e₁) (h₂ : AmpLE.{w} 𝒢₂ ρ₂ e₂) (hρ₁ : ∀ l, 0 ≤ ρ₁ l)
    (hρ₂ : ∀ l, 0 ≤ ρ₂ l) (he : 0 ≤ e₂) :
    AmpLE.{w} {Φ : Finset (L₁ ⊕ L₂) | Φ.toLeft ∈ 𝒢₁ ∧ Φ.toRight ∈ 𝒢₂} (Sum.elim ρ₁ ρ₂)
      ((1 + e₁) * (1 + e₂) - 1) := by
  classical
  generalize h𝒢 : {Φ : Finset (L₁ ⊕ L₂) | Φ.toLeft ∈ 𝒢₁ ∧ Φ.toRight ∈ 𝒢₂} = 𝒢
  intro V _ _ W hW
  let W' : Finset L₁ → Finset L₂ → V := fun A B => W (A.disjSum B)
  have hsum : ∀ f : Finset (L₁ ⊕ L₂) → V, ∑ Φ, f Φ =
      ∑ A : Finset L₁, ∑ B : Finset L₂, f (A.disjSum B) := fun f => by
    rw [← Fintype.sum_prod_type']
    exact Fintype.sum_equiv sumEquiv.toEquiv _ _ fun Φ => congrArg f toLeft_disjSum_toRight.symm
  have hprod : ∀ (S : Finset L₁) (T : Finset L₂), ∏ l ∈ S.disjSum T, Sum.elim ρ₁ ρ₂ l =
      (∏ l ∈ S, ρ₁ l) * ∏ l ∈ T, ρ₂ l := fun S T => prod_disjSum _ _ _
  have hsub : ∀ (S A : Finset L₁) (T B : Finset L₂),
      S.disjSum T ⊆ A.disjSum B ↔ S ⊆ A ∧ T ⊆ B := fun S A T B =>
    sumEquiv.symm.le_iff_le (x := (S, T)) (y := (A, B))
  have hle : ∀ (S : Finset L₁) (T : Finset L₂),
      ‖∑ A with S ⊆ A, ∑ B with T ⊆ B, W' A B‖ ≤ (∏ l ∈ S, ρ₁ l) * ∏ l ∈ T, ρ₂ l := fun S T => by
    refine le_of_eq_of_le (congrArg norm ?_) ((hW (S.disjSum T)).trans_eq (hprod S T))
    rw [sum_filter, sum_filter, hsum]
    refine sum_congr rfl fun A _ => ?_
    rw [sum_filter]
    split_ifs with h
    · refine sum_congr rfl fun B _ => if_congr ?_ rfl rfl
      exact ((hsub S A T B).trans (and_iff_right h)).symm
    · refine (sum_eq_zero fun B _ => ite_eq_right fun h' => h ?_).symm
      exact ((hsub S A T B).1 h').1
  have h0 : ∀ S : Finset L₁, 0 ≤ ∏ l ∈ S, ρ₁ l := fun S => prod_nonneg fun l _ => hρ₁ l
  -- the first part is bad
  have hA : ‖∑ A with A ∉ 𝒢₁, ∑ B, W' A B‖ ≤ e₁ := h₁ V (fun A => ∑ B, W' A B) fun S => by
    have h := hle S ∅
    simpa only [empty_subset, filter_true, prod_empty, mul_one] using h
  -- the second part is bad
  have hB' : ∀ S : Finset L₁, ‖∑ A with S ⊆ A, ∑ B with B ∉ 𝒢₂, W' A B‖ ≤
      e₂ * ∏ l ∈ S, ρ₁ l := fun S => by
    rw [sum_comm, mul_comm]
    refine h₂.le_mul hρ₂ (W := fun B => ∑ A with S ⊆ A, W' A B) (h0 S) fun T => ?_
    rw [sum_comm]
    exact hle S T
  have hB : ‖∑ A, ∑ B with B ∉ 𝒢₂, W' A B‖ ≤ e₂ := by
    have h := hB' ∅
    simpa only [empty_subset, filter_true, prod_empty, mul_one] using h
  -- both parts are bad
  have hC : ‖∑ A with A ∉ 𝒢₁, ∑ B with B ∉ 𝒢₂, W' A B‖ ≤ e₂ * e₁ :=
    h₁.le_mul hρ₁ (W := fun A => ∑ B with B ∉ 𝒢₂, W' A B) he hB'
  have hs : ∑ Φ with Φ ∉ 𝒢, W Φ =
      ∑ A with A ∉ 𝒢₁, ∑ B, W' A B + ∑ A, ∑ B with B ∉ 𝒢₂, W' A B -
        ∑ A with A ∉ 𝒢₁, ∑ B with B ∉ 𝒢₂, W' A B := by
    rw [sum_filter, hsum, sum_filter, sum_filter, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun A _ => ?_
    have h3 : ∀ B, A.disjSum B ∉ 𝒢 ↔ ¬(A ∈ 𝒢₁ ∧ B ∈ 𝒢₂) := fun B => by
      rw [← h𝒢, Set.mem_ofPred_eq, toLeft_disjSum, toRight_disjSum]
    by_cases hA : A ∈ 𝒢₁
    · rw [ite_eq_right (not_not.2 hA), ite_eq_right (not_not.2 hA), zero_add, sub_zero, sum_filter]
      exact sum_congr rfl fun B _ => if_congr ((h3 B).trans (by rw [and_iff_right hA])) rfl rfl
    · rw [ite_eq_left hA, ite_eq_left hA, add_sub_cancel_right]
      exact sum_congr rfl fun B _ => ite_eq_left ((h3 B).2 fun h => hA h.1)
  rw [hs]
  refine (norm_sub_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add hA hB))
    hC).trans_eq (by ring))

end Amplitude

namespace Kit

open HilbertStrip Compile

variable {Lb : Type} [Fintype Lb] [DecidableEq Lb] {A : Alphabet Lb}

namespace LocData

/-! ### Two families of locations -/

section Both

variable {V M₁ M₂ I₁ I₂ : Type} (D₁ : LocData A V M₁ I₁) (D₂ : LocData A V M₂ I₂)

/-- **Two families of locations on the same systems**, each with its own memory. -/
def both : LocData A V (M₁ × M₂) (I₁ ⊕ I₂) where
  sh := Sum.elim D₁.sh D₂.sh
  pos := Sum.rec D₁.pos D₂.pos
  sel := Sum.rec (fun i m => D₁.sel i m.1) fun i m => D₂.sel i m.2
  upd := Sum.rec (fun i m o => (D₁.upd i m.1 o, m.2)) fun i m o => (m.1, D₂.upd i m.2 o)

theorem memL_both_inl (v : ∀ i, A.Ov ((D₁.both D₂).sh i)) : ∀ (l : List I₁) (m : M₁ × M₂),
    (D₁.both D₂).memL v (l.map .inl) m = (D₁.memL (fun i => v (.inl i)) l m.1, m.2)
  | [], _ => rfl
  | i :: l, m => memL_both_inl v l (D₁.upd i m.1 (v (.inl i)), m.2)

theorem memL_both_inr (v : ∀ i, A.Ov ((D₁.both D₂).sh i)) : ∀ (l : List I₂) (m : M₁ × M₂),
    (D₁.both D₂).memL v (l.map .inr) m = (m.1, D₂.memL (fun i => v (.inr i)) l m.2)
  | [], _ => rfl
  | i :: l, m => memL_both_inr v l (m.1, D₂.upd i m.2 (v (.inr i)))

/-- The memory after the locations of both families. -/
theorem memL_both (v : ∀ i, A.Ov ((D₁.both D₂).sh i)) (l₁ : List I₁) (l₂ : List I₂) (m : M₁ × M₂) :
    (D₁.both D₂).memL v (l₁.map .inl ++ l₂.map .inr) m =
      (D₁.memL (fun i => v (.inl i)) l₁ m.1, D₂.memL (fun i => v (.inr i)) l₂ m.2) := by
  rw [memL_append, memL_both_inl, memL_both_inr]

variable [Fintype V] [DecidableEq V]

theorem ops_both_inl (F : I₁ ⊕ I₂ → Prop) (v : ∀ i, A.Ov ((D₁.both D₂).sh i)) :
    ∀ (l : List I₁) (m : M₁ × M₂), (D₁.both D₂).ops F v (l.map .inl) m =
      D₁.ops (fun i => F (.inl i)) (fun i => v (.inl i)) l m.1
  | [], _ => rfl
  | i :: l, m => congrArg (· * (locSp (D₁.sh i) (F (.inl i)) (D₁.sel i m.1) (v (.inl i))).map
      (liftA (D₁.pos i)).toLinearMap) (ops_both_inl F v l (D₁.upd i m.1 (v (.inl i)), m.2))

theorem ops_both_inr (F : I₁ ⊕ I₂ → Prop) (v : ∀ i, A.Ov ((D₁.both D₂).sh i)) :
    ∀ (l : List I₂) (m : M₁ × M₂), (D₁.both D₂).ops F v (l.map .inr) m =
      D₂.ops (fun i => F (.inr i)) (fun i => v (.inr i)) l m.2
  | [], _ => rfl
  | i :: l, m => congrArg (· * (locSp (D₂.sh i) (F (.inr i)) (D₂.sel i m.2) (v (.inr i))).map
      (liftA (D₂.pos i)).toLinearMap) (ops_both_inr F v l (m.1, D₂.upd i m.2 (v (.inr i))))

variable {D₁ D₂}

/-- **The runs through two families one after the other**: the first maps `E` into `E'`, the second
`E'` into `J`. -/
theorem act_ops_both {F : I₁ ⊕ I₂ → Prop} {v : ∀ i, A.Ov ((D₁.both D₂).sh i)} {l₁ : List I₁}
    {l₂ : List I₂} {m : M₁ × M₂} {E E' J : Submodule ℂ ((V → Lb) → ℂ)}
    (h₁ : act (D₁.ops (fun i => F (.inl i)) (fun i => v (.inl i)) l₁ m.1) E ≤ E')
    (h₂ : act (D₂.ops (fun i => F (.inr i)) (fun i => v (.inr i)) l₂ m.2) E' ≤ J) :
    act ((D₁.both D₂).ops F v (l₁.map .inl ++ l₂.map .inr) m) E ≤ J := by
  refine (act_mono ((D₁.both D₂).ops_append F v _ _ _).le le_rfl).trans (act_mul_le (W := E') ?_ ?_)
  · rw [ops_both_inl]
    exact h₁
  · rw [memL_both_inl, ops_both_inr]
    exact h₂

omit [Fintype Lb] [DecidableEq Lb] [Fintype V] [DecidableEq V] in
theorem nodup_both {l₁ : List I₁} {l₂ : List I₂} (h₁ : l₁.Nodup) (h₂ : l₂.Nodup) :
    (l₁.map Sum.inl ++ l₂.map Sum.inr : List (I₁ ⊕ I₂)).Nodup := by
  refine List.nodup_append.2 ⟨h₁.map Sum.inl_injective, h₂.map Sum.inr_injective, ?_⟩
  intro x hx y hy e
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
  obtain ⟨j, -, h⟩ := List.mem_map.1 hy
  exact Sum.inl_ne_inr (e.trans h.symm)

theorem mem_both {l₁ : List I₁} {l₂ : List I₂} (h₁ : ∀ i, i ∈ l₁) (h₂ : ∀ i, i ∈ l₂) :
    ∀ x, x ∈ (l₁.map Sum.inl ++ l₂.map Sum.inr : List (I₁ ⊕ I₂))
  | .inl i => List.mem_append_left _ (List.mem_map_of_mem (h₁ i))
  | .inr i => List.mem_append_right _ (List.mem_map_of_mem (h₂ i))

end Both

/-! ### Locations on some of the systems -/

section Along

variable {V V' Mm I : Type} (D : LocData A V Mm I) (x : V ↪ V')

/-- **Locations on some of the systems**, the system `b` being `x b`. -/
def along : LocData A V' Mm I :=
  ⟨D.sh, fun i => (D.pos i).trans x, D.sel, D.upd⟩

/-- **The runs on some of the systems** are the runs on them. -/
theorem ops_along [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V'] (F : I → Prop)
    (v : ∀ i, A.Ov (D.sh i)) : ∀ (l : List I) (m : Mm),
    (D.along x).ops F v l m = (D.ops F v l m).map (liftA x).toLinearMap
  | [], m => by
    refine le_antisymm (Submodule.one_le.2 ⟨1, Submodule.one_le.1 le_rfl, map_one (liftA x)⟩) ?_
    rintro _ ⟨N, hN, rfl⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_one.1 hN
    exact Submodule.mem_one.2 ⟨c, ((liftA (Lb := Lb) x).commutes c).symm⟩
  | i :: l, m => by
    have h1 : (locSp (D.sh i) (F i) (D.sel i m) (v i)).map
        (liftA ((D.pos i).trans x)).toLinearMap =
          ((locSp (D.sh i) (F i) (D.sel i m) (v i)).map (liftA (D.pos i)).toLinearMap).map
            (liftA x).toLinearMap := by
      rw [← Submodule.map_comp]
      exact congrArg (fun f => Submodule.map (AlgHom.toLinearMap f) _) (liftA_trans (D.pos i) x)
    refine (congrArg₂ (· * ·) (ops_along F v l (D.upd i m (v i))) h1).trans ?_
    exact (Submodule.map_mul _ _ (liftA x)).symm

end Along

end LocData

/-! ### A list in the order of its members -/

section IdxOf

variable {I : Type} [Fintype I] [DecidableEq I]

/-- **The members of a list in the order of their positions** form the list. -/
theorem timeList_idxOf {l : List I} (hn : l.Nodup) (hl : ∀ i, i ∈ l) (h2 : 2 ≤ Fintype.card I) :
    timeList (fun i => l.idxOf i) h2 (fun _ => True) = l := by
  have h1 : l.Pairwise fun i j => l.idxOf i ≤ l.idxOf j := by
    refine List.pairwise_iff_getElem.2 fun i j hi hj hij => ?_
    rw [hn.idxOf_getElem, hn.idxOf_getElem]
    exact hij.le
  refine List.Perm.eq_of_pairwise (fun a b _ _ hab hba => ?_) (pairwise_timeList _ h2 _) h1
    ((List.perm_ext_iff_of_nodup (nodup_timeList _ h2 _) hn).2 fun i =>
      ⟨fun _ => hl i, fun _ => (mem_timeList _ h2).2 trivial⟩)
  exact (List.idxOf_inj (hl a)).1 (le_antisymm hab hba)

end IdxOf

end Kit

end HilbertMB
