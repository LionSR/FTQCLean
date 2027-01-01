/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Universal.Adaptive.Book

/-!
# Preparations that come first on their qubit

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Definition 10.1 (L8054–8083). A
circuit in time steps has a wait location on every idle qubit. The filled circuit `QSpec.wfill` has
no waits between a location and a later reset of its qubit. In the circuit of an adaptive word with
its factories every preparation is the first location on its qubit (`FProg.FreshPrep`), and the
reset of the qubit that opens the program comes one step before. So the filled program of the word
has a location in every time step between any two locations on a qubit, resets included
(`CRec.exists_step_alinSched`).

## Main definitions

* `FProg.FreshPrep`: every preparation is the first location on its qubit.

## Main statements

* `CRec.freshPrep_awCirc`: this holds for the circuit of an adaptive word with its factories.
* `QSpec.exists_step_wfill`: if a location comes one step before every reset of a used qubit, then
  the filled circuit has no idle step, not even before a reset.
* `CRec.exists_step_alinSched`: the program of an adaptive word in time steps has no idle step.
-/

open Finset

namespace HilbertMB

namespace MemTower

open HilbertStrip

namespace FProg

open CSSTower MTower MInj DistillTower CDist

section Fresh

variable {L L' Q Q' : Type}

/-- **Every preparation is the first location on its qubit.** -/
def FreshPrep (P : List (L × Op Q)) : Prop :=
  P.Pairwise fun x y => ∀ q, y.2 = .prep q → q ∉ x.2.supp

/-- A list of locations without preparations. -/
theorem freshPrep_of_no_prep {P : List (L × Op Q)} (h : ∀ x ∈ P, ∀ q, x.2 ≠ .prep q) :
    FreshPrep P :=
  List.pairwise_of_forall_mem_list fun _ _ y hy q e => absurd e (h y hy q)

/-- Two lists of locations in a row, the second without preparations. -/
theorem FreshPrep.append_no_prep {P P' : List (L × Op Q)} (h : FreshPrep P)
    (h' : ∀ x ∈ P', ∀ q, x.2 ≠ .prep q) : FreshPrep (P ++ P') :=
  List.pairwise_append.2 ⟨h, freshPrep_of_no_prep h', fun _ _ y hy q e => absurd e (h' y hy q)⟩

/-- Preparations of distinct qubits. -/
theorem freshPrep_map {α : Type} {l : List α} (hl : l.Nodup) (f : α → L) {g : α → Q}
    (hg : Function.Injective g) : FreshPrep (l.map fun a => (f a, Op.prep (g a))) :=
  List.pairwise_map.2 (hl.imp fun hne q e hq => by
    simp only [Op.prep.injEq] at e
    simp only [Op.supp, List.mem_singleton] at hq
    exact hne (hg (e.trans hq).symm))

/-- The preparations of a list of locations moved to other qubits. -/
theorem exists_of_map_eq_prep {e : Q → Q'} (he : Function.Injective e) {op : Op Q} {q' : Q'}
    (h : op.map e he = .prep q') : ∃ q, op = .prep q ∧ e q = q' := by
  cases op with
  | prep q => exact ⟨q, rfl, Op.prep.inj h⟩
  | _ => cases h

/-- The qubits of a location moved to other qubits. -/
theorem mem_supp_map_iff {e : Q → Q'} (he : Function.Injective e) {op : Op Q} {q' : Q'} :
    q' ∈ (op.map e he).supp ↔ ∃ q ∈ op.supp, e q = q' := by
  cases op <;> simp [Op.map, Op.supp, eq_comm]

/-- The property of a list of locations moved to other qubits and labels. -/
theorem FreshPrep.map {P : List (L × Op Q)} (h : FreshPrep P) {e : Q → Q'}
    (he : Function.Injective e) (f : L → L') :
    FreshPrep (P.map fun x => (f x.1, x.2.map e he)) :=
  List.pairwise_map.2 (h.imp fun hxy q' hq' hx => by
    obtain ⟨q, hq, rfl⟩ := exists_of_map_eq_prep he hq'
    obtain ⟨q₁, hq₁, e₁⟩ := (mem_supp_map_iff he).1 hx
    exact hxy q hq (he e₁ ▸ hq₁))

/-- The property of a list of locations with other labels. -/
theorem FreshPrep.map_label {P : List (L × Op Q)} (h : FreshPrep P) (f : L → L') :
    FreshPrep (P.map fun x => (f x.1, x.2)) :=
  List.pairwise_map.2 h

/-- **Copies of a list of locations on disjoint qubits.** -/
theorem FreshPrep.flatMap {κ : Type} {l : List κ} (hl : l.Nodup) {P : List (L × Op Q)}
    (h : FreshPrep P) (e : κ → Q → Q') (he : ∀ k, Function.Injective (e k))
    (hd : ∀ k k' q q', e k q = e k' q' → k = k') (f : κ → L → L') :
    FreshPrep (l.flatMap fun k => P.map fun x => (f k x.1, x.2.map (e k) (he k))) := by
  refine List.pairwise_flatMap.2 ⟨fun k _ => h.map (he k) _,
    hl.imp fun hne x hx y hy q hq hqx => ?_⟩
  obtain ⟨x, -, rfl⟩ := List.mem_map.1 hx
  obtain ⟨y, -, rfl⟩ := List.mem_map.1 hy
  obtain ⟨q₁, -, rfl⟩ := exists_of_map_eq_prep (he _) hq
  obtain ⟨q₂, -, e₂⟩ := (mem_supp_map_iff (he _)).1 hqx
  exact hne (hd _ _ _ _ e₂)

end Fresh

/-! ### The factories -/

section Factory

open DistillCircuit in
/-- The distillation gadget prepares its qubits, and it prepares no qubit afterwards. -/
theorem exists_distill_eq (R : Type) : ∃ P : List (DL × Op (DQ R)),
    (DistillCircuit.prog : List (DL × Op (DQ R))) = (st0 ++ st1) ++ P ∧
      ∀ x ∈ P, ∀ q, x.2 ≠ .prep q := by
  refine ⟨st2 ++ (st3 ++ (st4 ++ (st5 ++ (st6 ++ (st7 ++ (st8 ++ (st9 ++ (st10 ++ st11)))))))),
    by simp only [DistillCircuit.prog, List.append_assoc], fun x hx => ?_⟩
  have hf : ∀ (lab : Fin 5 → _ → DL) x, x ∈ (fanL lab : List (_ × Op (DQ R))) →
      ∀ q, x.2 ≠ .prep q := by
    intro lab x hx q
    obtain ⟨i, -, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hx
    simp only [fanOp]
    split_ifs <;> simp
  have hl : ∀ {n : ℕ} {ι : Type} (e : Fin n ≃ ι) (lab : ι → DL) (op : ι → Op (DQ R)),
      (∀ i q, op i ≠ .prep q) → ∀ x ∈ layerL e lab op, ∀ q, x.2 ≠ .prep q := by
    intro n ι e lab op h x hx q
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
    exact h _ q
  simp only [List.mem_append] at hx
  rcases hx with hx | hx | hx | hx | hx | hx | hx | hx | hx | hx
  · exact hl _ _ _ (by simp) x hx
  · exact hf _ x hx
  · exact hl _ _ _ (by simp) x hx
  · exact hl _ _ _ (by simp) x hx
  · exact hl _ _ _ (by simp) x hx
  · exact hl _ _ _ (by simp) x hx
  · exact hf _ x hx
  · exact hl _ _ _ (by simp) x hx
  · exact hl _ _ _ (by simp) x hx
  · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
    simp

open DistillCircuit in
/-- **The distillation gadget prepares fresh qubits.** -/
theorem freshPrep_distill {R : Type} :
    FreshPrep (DistillCircuit.prog : List (DL × Op (DQ R))) := by
  obtain ⟨P, e, hP⟩ := exists_distill_eq R
  rw [e]
  refine FreshPrep.append_no_prep (List.pairwise_append.2 ⟨freshPrep_map (List.nodup_finRange _) _
    (code_injective.comp ptE.injective),
    freshPrep_map (List.nodup_finRange _) _ info_injective, ?_⟩) hP
  intro x hx y hy q hq
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hy
  simp only [Op.prep.injEq] at hq
  subst hq
  simp [Op.supp]

open DistillCircuit in
/-- The distillation gadget prepares qubits of its block and of its information register only. -/
theorem prep_distill {R : Type} {x : DL × Op (DQ R)}
    (hx : x ∈ (DistillCircuit.prog : List (DL × Op (DQ R)))) {q : DQ R} (hq : x.2 = .prep q) :
    (∃ p, q = .code p) ∨ ∃ i, q = .info i := by
  obtain ⟨P, e, hP⟩ := exists_distill_eq R
  rw [e] at hx
  rcases List.mem_append.1 hx with hx | hx
  · rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
      exact Or.inl ⟨_, (Op.prep.inj hq).symm⟩
    · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
      exact Or.inr ⟨_, (Op.prep.inj hq).symm⟩
  · exact absurd hq (hP x hx q)

/-- **The factories prepare fresh qubits**, for every number of rounds. -/
theorem freshPrep_depth : ∀ r, FreshPrep (Fac.depth r).prog
  | 0 => List.Pairwise.nil
  | r + 1 => by
    change FreshPrep (stepProg (Fac.depth r))
    refine List.pairwise_append.2 ⟨(freshPrep_depth r).flatMap (List.nodup_finRange 15)
      (fun k => subQ (Fac.depth r) (DistillCircuit.ptE k)) (fun k => subQ_injective _ _)
      (fun k k' q q' h => DistillCircuit.ptE.injective (subQ_eq_imp _ h))
      fun k l => Sum.inl (DistillCircuit.ptE k, l), freshPrep_distill.map_label _, ?_⟩
    intro x hx y hy q hq hqx
    obtain ⟨k, -, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 hx
    obtain ⟨y, hy', rfl⟩ := List.mem_map.1 hy
    obtain ⟨q₁, -, e₁⟩ := (mem_supp_map_iff (subQ_injective _ _)).1 hqx
    have h1 : (∃ p, q = .mag p) ∨ ∃ z, q = .env z := by
      rw [← e₁, subQ]
      split_ifs
      · exact Or.inl ⟨_, rfl⟩
      · exact Or.inr ⟨_, rfl⟩
    rcases h1 with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rcases prep_distill hy' hq with ⟨_, h⟩ | ⟨_, h⟩ <;>
      cases h

/-- **A circuit fed by factories prepares fresh qubits**, if the circuit and the factory do and
the circuit prepares none of its magic qubits. -/
theorem freshPrep_comp {Out Rm : Type} [Fintype Rm] [DecidableEq Rm] (A : FCircuit Out)
    (M : MagicIn A Rm) (F : Fac) (hA : FreshPrep A.C.prog) (hF : FreshPrep F.prog)
    (hM : ∀ x ∈ A.C.prog, ∀ r, x.2 ≠ .prep (M.ι r)) : FreshPrep (comp A M F).C.prog := by
  change FreshPrep (compProg A M F)
  refine List.pairwise_append.2 ⟨hF.flatMap (List.nodup_finRange _)
    (fun k => gr A M F (eR.symm k)) (fun k => gr_injective _ _ _ _)
    (fun k k' q q' h => eR.symm.injective (gr_eq_imp A M F h)) fun k l => Sum.inl (eR.symm k, l),
    hA.map Sum.inl_injective _, ?_⟩
  intro x hx y hy q hq hqx
  obtain ⟨k, -, hx⟩ := List.mem_flatMap.1 hx
  obtain ⟨x, -, rfl⟩ := List.mem_map.1 hx
  obtain ⟨y, hy', rfl⟩ := List.mem_map.1 hy
  obtain ⟨q, hq', rfl⟩ := exists_of_map_eq_prep Sum.inl_injective hq
  obtain ⟨q₁, -, e₁⟩ := (mem_supp_map_iff (gr_injective _ _ _ _)).1 hqx
  exact gr_ne_inl A M F (fun r e => hM y hy' r (e ▸ hq')) e₁

end Factory

/-! ### The program of a circuit -/

section Prog

/-- **The first step of a prepared qubit** is the step of its preparation. -/
theorem firstT_eq_of_prep {L Q : Type} [DecidableEq Q] {ph : (L → Bool) → L → Bool} {θ : L → ℕ}
    {P : List (L × Op Q)} (hθ : OpSched ph θ P) (hP : FreshPrep P) {x : L × Op Q} (hx : x ∈ P)
    {q : Q} (hq : x.2 = .prep q) : firstT θ P q = θ x.1 := by
  classical
  have hqx : q ∈ x.2.supp := by simp [hq, Op.supp]
  obtain ⟨⟨x₀, hx₀, hq₀, e⟩, hle⟩ := firstT_spec θ hx hqx
  have h1 := hle x hx hqx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx₀
  rcases lt_trichotomy i j with h | rfl | h
  · have h2 := List.pairwise_iff_getElem.1 hθ i j hi hj h
    rcases lt_or_ge (θ P[i].1) (θ P[j].1) with h3 | h3
    · omega
    · exact absurd hq₀ ((h2 h3).1 hqx)
  · exact e
  · exact absurd hq₀ (List.pairwise_iff_getElem.1 hP j i hj hi h q hq)

variable {Out : Type} (A : FCircuit Out)

/-- **Before every reset of a used qubit there is a location one step earlier** in the program of a
circuit that prepares fresh qubits: the reset that opens the program. -/
theorem exists_step_progTime (J : Finset A.C.Q) {θ : A.C.L → ℕ} (hθ : OpSched A.ph θ A.C.prog)
    (hP : FreshPrep A.C.prog) (i j : Fin ((progKs A J).length + 2)) (q : UQ A) (hij : i < j)
    (hi : q ∈ (prog A J).blk i) (hj : q ∈ (prog A J).blk j) (hr : ((prog A J).kind j).IsReset) :
    ∃ k, q ∈ (prog A J).blk k ∧ progTime A J θ k + 1 = progTime A J θ j := by
  have key : (progSt A J θ).Pairwise fun p p' => p'.1.IsReset → ∀ u, u ∈ p.1.supp →
      u ∈ p'.1.supp → ∃ p'' ∈ progSt A J θ, u ∈ p''.1.supp ∧ p''.2 + 1 = p'.2 := by
    have hB : ∀ p' ∈ A.C.prog.flatMap (fun x => (trOp A x).zip (trTs A θ x)), p'.1.IsReset →
        ∀ u ∈ p'.1.supp, ∃ p'' ∈ progSt A J θ, u ∈ p''.1.supp ∧ p''.2 + 1 = p'.2 := by
      intro p' hp' hr u hu
      obtain ⟨x, hx, hp'⟩ := List.mem_flatMap.1 hp'
      obtain ⟨q, hq, rfl⟩ : ∃ q, x.2 = .prep q ∧ p' = (.prep (.inl q), 2 * θ x.1 + 2) := by
        obtain ⟨l, op⟩ := x
        cases op with
        | prep q => exact ⟨q, rfl, by simpa [trOp, trTs] using hp'⟩
        | cnot a b h =>
          obtain rfl : p' = (.cx (.inl a) (.inl b), 2 * θ l + 2) := by
            simpa [trOp, trTs] using hp'
          exact hr.elim
        | meas q =>
          have hp' : p' = (.cx (.inl q) (.inr (some l)), 2 * θ l + 2) ∨
              p' = (.measZ (.inr (some l)), 2 * θ l + 3) := by
            simpa [trOp, trTs] using hp'
          rcases hp' with rfl | rfl <;> exact hr.elim
        | wait q =>
          simp only [trOp, trTs] at hp'
          split_ifs at hp' <;>
            (simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_singleton] at hp'
             subst hp'
             exact hr.elim)
      obtain rfl : u = .inl q := Finset.mem_singleton.1 hu
      refine ⟨(resetK (J.map ⟨Sum.inl, Sum.inl_injective⟩) (.inl q), resetT A θ (.inl q)), ?_, ?_,
        ?_⟩
      · rw [progSt_eq]
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.2
          ⟨_, Finset.mem_toList.2 (Finset.mem_univ _), rfl⟩))
      · rw [supp_resetK]
        exact Finset.mem_singleton_self _
      · simp only [resetT, firstT_eq_of_prep hθ hP hx hq]
    have hI : ∀ p' ∈ [((QK.idle (.inr none) : QK (UQ A)), 1), (QK.idle (.inr none), 2)],
        ¬ p'.1.IsReset := by
      intro p' hp'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl <;> exact QK.not_isReset_idle _
    rw [progSt_eq] at hB ⊢
    refine List.pairwise_append.2 ⟨List.pairwise_append.2 ⟨List.pairwise_map.2
      ((Finset.nodup_toList _).imp fun hne _ u hu hu' => ?_),
      List.pairwise_of_forall_mem_list fun _ _ p' hp' hr u _ hu => hB p' hp' hr u hu,
      fun _ _ p' hp' hr u _ hu => hB p' hp' hr u hu⟩,
      List.pairwise_of_forall_mem_list fun _ _ p' hp' hr => absurd hr (hI p' hp'),
      fun _ _ p' hp' hr => absurd hr (hI p' hp')⟩
    rw [supp_resetK, Finset.mem_singleton] at hu hu'
    exact absurd (hu.symm.trans hu') hne
  obtain ⟨hi', ei⟩ := List.getElem?_eq_some_iff.1 (getElem?_progSt A J θ i)
  obtain ⟨hj', ej⟩ := List.getElem?_eq_some_iff.1 (getElem?_progSt A J θ j)
  have h := List.pairwise_iff_getElem.1 key i j hi' hj' hij
  rw [ei, ej] at h
  obtain ⟨p, hp, hqp, hpt⟩ := h hr q hi hj
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
  have hk' : k < (progKs A J).length + 2 := by
    simpa [progSt, length_progTs A J θ] using hk
  obtain ⟨_, ek⟩ := List.getElem?_eq_some_iff.1 (getElem?_progSt A J θ ⟨k, hk'⟩)
  simp only at ek
  rw [ek] at hqp hpt
  exact ⟨⟨k, hk'⟩, hqp, hpt⟩

end Prog

end FProg

/-! ### The filled circuit -/

namespace QSpec

variable {Q : Type} [Fintype Q] [DecidableEq Q] {n : ℕ} {Out : Type}

/-- **The filled circuit has no idle step, not even before a reset** (Gottesman, Definition 10.1,
item 3), if in the circuit a location comes one step before every reset of a used qubit: a location
on a qubit that is not the first one in time comes one step after another location on this qubit. -/
theorem exists_step_wfill {A : QSpec Q n Out} {τ : Fin (n + 2) → ℕ} (h : A.IsSched τ)
    (hr : ∀ i j q, i < j → q ∈ A.blk i → q ∈ A.blk j → (A.kind j).IsReset →
      ∃ k, q ∈ A.blk k ∧ τ k + 1 = τ j) (y' y : Fin (A.wn τ + 2)) (q : Q)
    (hq' : q ∈ (A.wfill τ).blk y') (hq : q ∈ (A.wfill τ).blk y)
    (hlt : A.wtime τ y' < A.wtime τ y) :
    ∃ z, q ∈ (A.wfill τ).blk z ∧ A.wtime τ z + 1 = A.wtime τ y := by
  have hy : y' < y := by
    by_contra hle
    rcases (not_lt.1 hle).eq_or_lt with rfl | hlt'
    · exact lt_irrefl _ hlt
    · exact lt_asymm hlt (wtime_lt_of_lt h hlt' hq hq')
  by_cases hres : ((A.wfill τ).kind y).IsReset
  · obtain ⟨⟨j, t⟩, rfl⟩ := (A.wEq τ).surjective y
    obtain ⟨⟨j', t'⟩, rfl⟩ := (A.wEq τ).surjective y'
    have ht : ¬ t.val < (A.wcells τ j).length := fun ht => by
      rw [A.wfill_kind_wait τ j t ht] at hres
      exact QK.not_isReset_idle _ hres
    obtain rfl := A.eq_wlast_of_not_lt τ ht
    rw [wfill_kind_last] at hres
    rcases (A.wEq_lt_iff τ).1 hy with hj | ⟨-, ht'⟩
    · obtain ⟨k, hk, hkt⟩ := hr j' j q hj (A.blk_wfill_subset τ j' t' hq')
        (A.blk_wfill_subset τ j _ hq) hres
      refine ⟨A.wEq τ ⟨k, A.wlast τ k⟩, ?_, ?_⟩
      · rw [blk, wfill_kind_last]
        exact hk
      · rw [wtime_wEq, wtime_wEq, wstep_last, wstep_last]
        exact hkt
    · have h1 := A.wlen_of_isReset τ hres
      have h2 := (A.wlast τ j).isLt
      simp only at ht'
      omega
  · cases hp : (A.wfill τ).prev y q with
    | none => exact absurd hq' ((A.wfill τ).prev_eq_none_iff.1 hp y' hy)
    | some i =>
      exact ⟨i, ((A.wfill τ).prev_eq_some_iff.1 hp).2.1,
        (isFull_wfill h y q hq hres i hp).symm⟩

end QSpec

end MemTower

end HilbertMB

namespace CRec

open HilbertMB HilbertMB.MemTower HilbertMB.MemTower.FProg HilbertStrip CSSTower MTower MInj
  DistillTower MagicRealize CDist

/-- The gadgets of the letters prepare no qubit. -/
theorem ops_ne_prep {ι R α : Type} (i : α) (a : ALetter ι R) (j : Fin 3) (q : ι ⊕ α) :
    a.ops i j ≠ .prep q := by
  cases a with
  | gate a => cases a <;> fin_cases j <;> simp [ALetter.ops, RGate.ops]
  | _ => fin_cases j <;> simp [ALetter.ops]

variable {ι R : Type} [Fintype ι] [DecidableEq ι] [DecidableEq R] {k : ℕ}
  (g : Fin k → ALetter ι R) {Out : Type} (rd : (ι → F2) → (R → F2) → Out)

/-- **The circuit of an adaptive word with its factories prepares fresh qubits.** -/
theorem freshPrep_awCirc (r : ℕ) : FreshPrep (awCirc g rd r).C.prog := by
  have h1 : ∀ x ∈ (progA g ++ progM : List ((Fin k × Fin 3 ⊕ ι) × Op (ι ⊕ Fin k))), ∀ q,
      x.2 ≠ .prep q := by
    intro x hx q
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨p, -, rfl⟩ := List.mem_map.1 hx
      exact ops_ne_prep _ _ _ _
    · obtain ⟨p, -, rfl⟩ := List.mem_map.1 hx
      exact fun h => by cases h
  have h2 : ∀ x ∈ (progA g ++ progM).map
      (fun x : (Fin k × Fin 3 ⊕ ι) × Op (ι ⊕ Fin k) =>
        ((Sum.inr x.1 : (prepPre (pQ (sh g))).Lp ⊕ (acircR g rd).C.L), x.2)), ∀ q,
          x.2 ≠ .prep q := by
    intro x hx q
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact h1 y hy q
  have hinj : Function.Injective (pQ (sh g)) := by
    rintro (a | a) (b | b) h
    · exact congrArg Sum.inl (Sum.inl_injective h)
    · exact absurd h Sum.inl_ne_inr
    · exact absurd h Sum.inr_ne_inl
    · exact congrArg Sum.inr (Subtype.ext (Sum.inr_injective h))
  have hP : FreshPrep (apcirc g rd).C.prog :=
    ((freshPrep_map (Finset.nodup_toList _) id hinj).map_label Sum.inl).append_no_prep h2
  have hq : ∀ x ∈ (apcirc g rd).C.prog, ∀ q, x.2 = .prep q → ∃ y, pQ (sh g) y = q := by
    intro x hx q hxq
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨x, hx', rfl⟩ := List.mem_map.1 hx
      obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx'
      exact ⟨y, Op.prep.inj hxq⟩
    · exact absurd hxq (h2 x hx q)
  have hw : ∀ x ∈ (waitPre (tQ (sh g))).prog, ∃ r, x.2 = .wait (tQ (sh g) r) := by
    intro x hx
    obtain ⟨r, -, rfl⟩ := List.mem_map.1 hx
    exact ⟨r, rfl⟩
  have hA : ∀ x ∈ (accirc g rd).C.prog, ∀ q, x.2 = .prep q → ∃ y, pQ (sh g) y = q := by
    intro x hx q hxq
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨x, hx', rfl⟩ := List.mem_map.1 hx
      obtain ⟨r, hr⟩ := hw x hx'
      exact absurd (hr.symm.trans hxq) (by simp)
    · obtain ⟨x, hx', rfl⟩ := List.mem_map.1 hx
      exact hq x hx' q hxq
  refine freshPrep_comp (accirc g rd) (amag g rd) (Fac.depth r) (List.pairwise_append.2
    ⟨freshPrep_of_no_prep fun x hx q hxq => ?_, hP.map_label _, fun x hx y hy q hyq hqx => ?_⟩)
    (freshPrep_depth r) fun x hx r hxr => ?_
  · obtain ⟨x, hx', rfl⟩ := List.mem_map.1 hx
    obtain ⟨r, hr⟩ := hw x hx'
    exact absurd (hr.symm.trans hxq) (by simp)
  · obtain ⟨x, hx', rfl⟩ := List.mem_map.1 hx
    obtain ⟨y, hy', rfl⟩ := List.mem_map.1 hy
    obtain ⟨r, hr⟩ := hw x hx'
    obtain ⟨z, hz⟩ := hq y hy' q hyq
    simp only [hr, Op.supp] at hqx
    exact pQ_notMem (sh g) z r ((List.mem_singleton.1 hqx).symm.trans hz.symm)
  · obtain ⟨z, hz⟩ := hA x hx _ hxr
    exact pQ_notMem (sh g) z r hz.symm

/-- **The program of an adaptive word in time steps has no idle step** (Gottesman, Definition 10.1,
item 3): a location on a qubit that is not the first one in time comes one step after another
location on this qubit. This holds for the resets too. -/
theorem exists_step_alinSched {σ : Fin k → ℕ} (hσ : AWSched g σ) (r : ℕ)
    (i j : Fin ((alinSched g rd σ r).n + 2)) (q : AWQ g rd r)
    (hi : q ∈ (alinSched g rd σ r).spec.blk i) (hj : q ∈ (alinSched g rd σ r).spec.blk j)
    (hij : (alinSched g rd σ r).time i < (alinSched g rd σ r).time j) :
    ∃ z, q ∈ (alinSched g rd σ r).spec.blk z ∧
      (alinSched g rd σ r).time z + 1 = (alinSched g rd σ r).time j :=
  QSpec.exists_step_wfill (isSched_awordTime g rd hσ r)
    (exists_step_progTime _ _ (opSched_awLabTime g rd hσ r) (freshPrep_awCirc g rd r))
    i j q hi hj hij

end CRec
