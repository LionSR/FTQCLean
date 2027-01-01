/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.Grid.Free

/-!
# Circuits with arriving states

In a placed circuit with arriving states (`AGP.Grid.PlacedA`) a state arrives at a preparation with
a direction. The physical circuit holds the state from the start, and has a wait location at this
place (`AGP.Grid.arrC`), whose fault is that of the state. For a computational state with the bits
`v` its records are those of the circuit with the preparation of `|0⟩` and the flip `v`
(`AGP.Grid.run_arr`); they do not depend on the bases of the other measurements, because a measured
qubit is not used again.

The decoded record of a location depends on the records of its gadget, and on those of the EC
gadgets of the locations before it (`AGP.Grid.track_congr_at`).

## Main definitions

* `AGP.Grid.arrC`: the physical circuit.

## Main statements

* `AGP.Grid.run_arr`: its records.
* `AGP.Grid.track_congr_at`: the records that a decoded outcome depends on.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Sections 13.2 and 13.4, Definition 10.6.
-/

open Finset

namespace AGP

namespace Grid

open CSSTower (Sch QSt live Walk WPre wpost)

variable {Q L : Type}

/-! ### The physical circuit -/

/-- The operation at a location of the physical circuit: a wait where a state arrives. -/
def unp (d : Option (Fin 4)) : CSSTower.Op Q → CSSTower.Op Q
  | .prep q => if d.isSome then .wait q else .prep q
  | op => op

/-- **The physical circuit of a scheduled circuit with arriving states**: the states are in the
register from the start, and the preparations at which they arrive are wait locations. -/
abbrev arrC {Out : Type} (C : CSSTower.Circuit Out) (σ : C.L → Sch) : CSSTower.Circuit Out where
  Q := C.Q
  L := C.L
  prog := C.prog.map fun x => (x.1, unp (σ x.1).1 x.2)
  nodup := by
    rw [List.map_map]
    exact C.nodup
  complete l := by
    rw [List.map_map]
    exact C.complete l
  basis := C.basis
  readout := C.readout

theorem add_bitF_of_false {φ : L → CSSTower.PF} {bb : L → Bool} {l : L} (h : bb l = false) :
    (φ + bitF bb) l = φ l := by
  rw [Pi.add_apply, bitF, h]
  exact add_zero _

variable [DecidableEq Q] [DecidableEq L]

/-- **The records of the physical circuit** on the computational state `v₀` are those of the
circuit with preparations of `|0⟩` and the flips `v₀` at the places where the states arrive. The
record at `l'` depends on the basis of `l'`, and on the bases of no other measurement. -/
theorem run_arr {σ : L → Sch} {b b' bb : L → Bool} {φ : L → CSSTower.PF} {v₀ : Q → Bool}
    {ω : L → Bool} : ∀ (P : List (L × CSSTower.Op Q)) (st : Q → QSt) (s s' : CSSTower.PSt Q L),
    Walk σ st P →
    (∀ l op, (l, op) ∈ P → (∀ q, op = .prep q → (σ l).1.isSome = true →
        b' l = false ∧ bb l = v₀ q) ∧
      (arrives (σ l).1 op = false → bb l = false ∧ ((∀ q, op ≠ .meas q) → b l = b' l))) →
    (∀ q, (st q = none → s.v q = v₀ q) ∧ (st q ≠ none → st q ≠ some none → s.v q = s'.v q)) →
    ∀ l', b l' = b' l' → s.r l' = s'.r l' →
      (CSSTower.run b (P.map fun x => (x.1, unp (σ x.1).1 x.2)) φ ω s).r l' =
        (CSSTower.run b' P (φ + bitF bb) ω s').r l'
  | [], _, _, _, _, _, _, _, _, h => h
  | (l, op) :: P, st, s, s', hW, hH, hv, l', hb, hr => by
    obtain ⟨hW, hW'⟩ := hW
    simp only at hW hW'
    obtain ⟨h1, h2⟩ := hH l op List.mem_cons_self
    change (CSSTower.run b (P.map _) φ ω (CSSTower.step (b l) l (unp (σ l).1 op) (φ l) (ω l) s)).r
      l' = (CSSTower.run b' P (φ + bitF bb) ω
        (CSSTower.step (b' l) l op ((φ + bitF bb) l) (ω l) s')).r l'
    refine run_arr P _ _ _ hW' (fun l op h => hH l op (List.mem_cons_of_mem _ h)) (fun q => ?_)
      l' hb ?_
    · by_cases hq : q ∈ op.supp
      · cases op with
        | prep q' =>
          obtain rfl : q = q' := by simpa [CSSTower.Op.supp] using hq
          simp only [wpost, Function.update_self]
          refine ⟨fun h => absurd h (by simp), fun _ _ => ?_⟩
          by_cases ha : (σ l).1.isSome = true
          · obtain ⟨h3, h4⟩ := h1 q rfl ha
            simp only [unp, ha, ↓reduceIte, CSSTower.step, Function.update_self, h3, Pi.add_apply,
              bitF, h4, (hv q).1 hW]
            change v₀ q + (φ l).1.1 = 0 + ((φ l).1.1 + v₀ q)
            rw [zero_add, add_comm]
          · obtain ⟨h3, h4⟩ := h2 (by simpa [arrives] using ha)
            rw [add_bitF_of_false h3]
            simp only [unp, ha, Bool.false_eq_true, ↓reduceIte, CSSTower.step,
              Function.update_self, h4 (by simp)]
        | cnot a c hac =>
          obtain ⟨h3, h4⟩ := h2 rfl
          obtain ⟨-, h5, h6⟩ := hW
          have h7 := (hv a).2 (by simp [h5]) (by simp [h5])
          have h8 := (hv c).2 (by simp [h6]) (by simp [h6])
          rw [add_bitF_of_false h3, h4 (by simp)]
          simp only [CSSTower.Op.supp, List.mem_cons, List.not_mem_nil, or_false] at hq
          refine ⟨fun h => ?_, fun _ _ => ?_⟩
          · rcases hq with rfl | rfl
            · simp [wpost, hac] at h
            · simp [wpost] at h
          · simp only [unp, CSSTower.step]
            rcases hq with rfl | rfl <;> cases b' l <;> simp [hac, h7, h8]
        | meas q' =>
          obtain rfl : q = q' := by simpa [CSSTower.Op.supp] using hq
          simp [wpost]
        | wait q' =>
          obtain rfl : q = q' := by simpa [CSSTower.Op.supp] using hq
          obtain ⟨h3, h4⟩ := h2 rfl
          rw [add_bitF_of_false h3]
          simp only [wpost, Function.update_self]
          refine ⟨fun h => absurd h (by simp), fun _ _ => ?_⟩
          have h7 := (hv q).2 (by simp [show st q = _ from hW]) (by simp [show st q = _ from hW])
          simp [unp, CSSTower.step, h7]
      · have hq' : q ∉ (unp (σ l).1 op).supp := by
          cases op with
          | prep q' =>
            unfold unp
            split_ifs <;> exact hq
          | _ => exact hq
        rw [CSSTower.wpost_of_notMem hq, CSSTower.step_v_of_notMem hq',
          CSSTower.step_v_of_notMem hq]
        exact hv q
    · by_cases hl : l' = l
      · subst hl
        cases op with
        | meas q =>
          obtain ⟨h3, -⟩ := h2 rfl
          obtain ⟨-, h5⟩ := hW
          have h7 := (hv q).2 (by simp [h5]) (by simp [h5])
          rw [add_bitF_of_false h3, hb]
          simp only [unp, CSSTower.step]
          cases b' l' <;> simp [h7, hr]
        | prep q =>
          unfold unp
          split_ifs <;> exact hr
        | cnot a c hac =>
          simp only [unp, CSSTower.step]
          split_ifs <;> exact hr
        | wait q => exact hr
      · rw [CSSTower.step_r_of_ne hl, CSSTower.step_r_of_ne hl]
        exact hr

/-! ### The records that a decoded outcome depends on -/

section Track

variable {P : List (L × CSSTower.Op Q)} {β : L → Bool} {g : L → Option (Fin 4) × Bool} {tw : Bool}

/-- **The records of the picture that the decoded outcome of `l` depends on** are those of the
gadget of `l`, and those of the EC gadgets of the locations up to `l`, if the program is sorted by
`f`. -/
theorem track_congr_at (f : L → ℕ) (hs : P.Pairwise fun x y => f x.1 ≤ f y.1) {p : Pic}
    {r r' : Site P β g tw → Bool} (l : L)
    (h1 : ∀ i, p.basis (siteEnt P β g tw (DagExRec.Site.gad l i)).1.basis = false →
      r (DagExRec.Site.gad l i) = r' (DagExRec.Site.gad l i))
    (h2 : ∀ k e, f k.val.1 ≤ f l →
      p.basis (siteEnt P β g tw (DagExRec.Site.ec k e)).1.basis = false →
      r (DagExRec.Site.ec k e) = r' (DagExRec.Site.ec k e)) :
    track P p r l = track P p r' l := by
  have key : ∀ s m, (p.basis (siteEnt P β g tw s).1.basis = false → r s = r' s) →
      (if r s then rd p ((siteEnt P β g tw s).1, m) else 0) =
        if r' s then rd p ((siteEnt P β g tw s).1, m) else 0 := by
    intro s m h
    by_cases hb : p.basis (siteEnt P β g tw s).1.basis = true
    · simp [rd_of_basis hb]
    · rw [h (by simpa using hb)]
  have he : ∀ k, f k.val.1 ≤ f l → ecRec p r k = ecRec p r' k := fun k hk =>
    congrArg xsum (List.map_congr_left fun e _ => key (DagExRec.Site.ec k e) _ (h2 k e hk))
  have hm : measRec p r l = measRec p r' l :=
    congrArg xsum (List.map_congr_left fun i _ => key (DagExRec.Site.gad l i) _ (h1 i))
  have main : ∀ (P' : List (L × CSSTower.Op Q)) (t t' : (Q → ℕ × ℕ × ℕ) × (L → Bool)),
      (P'.Pairwise fun x y => f x.1 ≤ f y.1) → t.2 l = t'.2 l →
      (t.1 = t'.1 ∨ ∀ x ∈ P', f l < f x.1) →
      (P'.foldl (trStep P p r) t).2 l = (P'.foldl (trStep P p r') t').2 l := by
    intro P'
    induction P' with
    | nil => exact fun _ _ _ h _ => h
    | cons x P' ih =>
      intro t t' hs h3 h4
      rw [List.pairwise_cons] at hs
      obtain ⟨j, op⟩ := x
      simp only [List.foldl_cons]
      have hr : ∀ (r₁ : Site P β g tw → Bool) (t₁ : (Q → ℕ × ℕ × ℕ) × (L → Bool)), j ≠ l →
          (trStep P p r₁ t₁ (j, op)).2 l = t₁.2 l := fun r₁ t₁ hj => by
        cases op with
        | meas q =>
          simp only [trStep, trGad]
          split_ifs
          · rfl
          · exact Function.update_of_ne (Ne.symm hj) _ _
        | cnot a c hac =>
          simp only [trStep, trGad]
          split_ifs <;> rfl
        | _ => rfl
      by_cases hf : f j ≤ f l
      · have h5 : t.1 = t'.1 := h4.resolve_right fun h =>
          absurd (h _ List.mem_cons_self) (Nat.not_lt.mpr hf)
        have h6 : ∀ (b : Bool), (trGad P p b j r t op).1 = (trGad P p b j r' t' op).1 := fun b => by
          cases op with
          | prep q | wait q => simp only [trGad, h5]
          | cnot a c hac | meas q =>
            simp only [trGad]
            split_ifs <;> simp only [h5]
        refine ih _ _ hs.2 ?_ (Or.inl ?_)
        · by_cases hj : j = l
          · subst hj
            cases op with
            | meas q =>
              simp only [trStep, trGad]
              split_ifs
              · exact h3
              · simp only [Function.update_self, hm, h5]
            | cnot a c hac =>
              simp only [trStep, trGad]
              split_ifs <;> exact h3
            | _ => exact h3
          · rw [hr r t hj, hr r' t' hj]
            exact h3
        · simp only [trStep, trEcs, h6]
          refine congrFun (congrArg (fun F => List.foldl F _)
            (funext fun est => funext fun q => ?_)) op.supp
          split_ifs with hk
          · rw [he ⟨(j, q), hk⟩ hf]
          · rfl
      · have hj : j ≠ l := fun h => hf (h ▸ le_rfl)
        refine ih _ _ hs.2 ?_ (Or.inr fun y hy => (Nat.lt_of_not_le hf).trans_le (hs.1 y hy))
        rw [hr r t hj, hr r' t' hj]
        exact h3
  exact main P _ _ hs rfl (Or.inl rfl)

/-- The program of the simulation is sorted by the ranks of the locations of `C`. -/
theorem pairwise_ftProg {f : L → ℕ} (hs : P.Pairwise fun x y => f x.1 ≤ f y.1) :
    (ftProg P β g tw).Pairwise fun x y => f (ownS x.1) ≤ f (ownS y.1) := by
  have ho : ∀ {x : L × CSSTower.Op Q} {a : Site P β g tw × CSSTower.Op (CSSTower.FQ P)},
      a ∈ blkProg P β g tw x → ownS a.1 = x.1 := fun ha =>
    DagExRec.owner_of_mem_block (ecProg_fst β g tw) (gadProg_fst β g tw _)
      (List.mem_map_of_mem ha)
  rw [ftProg, List.pairwise_flatMap]
  refine ⟨fun x _ => ?_, hs.imp fun {x y} hxy a ha b hb => ?_⟩
  · refine List.Pairwise.imp_of_mem ?_ (List.pairwise_of_forall (R := fun _ _ => True)
      (fun _ _ => trivial))
    intro a b ha hb _
    rw [ho ha, ho hb]
  · rw [ho ha, ho hb]
    exact hxy

end Track

end Grid

end AGP
