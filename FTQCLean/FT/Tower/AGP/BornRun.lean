/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.AGP.Born

/-!
# Freezing the classical control

On the event that the run of a program ends with the record `ρ`, the run is the run of the
program whose control reads `ρ` on the labels before it, and `0` on the others
(`AGP.freeze`, `AGP.arun_freeze`). The frozen program has constant controls, and its Kraus
operators are those of the program on `ρ` (`AGP.akprod_freeze`).
-/

namespace AGP

open Matrix CSSTower

variable {Q L : Type} [DecidableEq Q] [DecidableEq L]

/-- The program with its control frozen to the record `ρ`, the labels `S` being already seen. -/
def freezeAux (ρ : L → Bool) : List L → List (AStep Q L) → List (AStep Q L)
  | _, [] => []
  | S, .loc l op :: P => .loc l op :: freezeAux ρ (S ++ [l]) P
  | S, .sel q c :: P => .sel q (fun _ => c (mask S ρ)) :: freezeAux ρ S P
  | S, .fix q f g :: P => .fix q (fun _ => f (mask S ρ)) (fun _ => g (mask S ρ)) :: freezeAux ρ S P

/-- **The program with its control frozen to the record `ρ`**: a step of the control reads `ρ`
on the labels of the locations before it and `0` on the others. -/
def freeze (ρ : L → Bool) (P : List (AStep Q L)) : List (AStep Q L) :=
  freezeAux ρ [] P

omit [DecidableEq Q] in
theorem labels_freezeAux (ρ : L → Bool) : ∀ (S : List L) (P : List (AStep Q L)),
    labels (freezeAux ρ S P) = labels P
  | _, [] => rfl
  | S, .loc l op :: P => by rw [freezeAux, labels_loc, labels_loc, labels_freezeAux]
  | S, .sel q c :: P => by rw [freezeAux, labels_sel, labels_sel, labels_freezeAux]
  | S, .fix q f g :: P => by rw [freezeAux, labels_fix, labels_fix, labels_freezeAux]

omit [DecidableEq Q] in
theorem labels_freeze (ρ : L → Bool) (P : List (AStep Q L)) : labels (freeze ρ P) = labels P :=
  labels_freezeAux ρ [] P

omit [DecidableEq Q] in
theorem opsOf_freezeAux (ρ : L → Bool) : ∀ (S : List L) (P : List (AStep Q L)),
    opsOf (freezeAux ρ S P) = opsOf P
  | _, [] => rfl
  | S, .loc l op :: P => by rw [freezeAux, opsOf, opsOf, opsOf_freezeAux]
  | S, .sel q c :: P => by simp only [freezeAux, opsOf, opsOf_freezeAux]
  | S, .fix q f g :: P => by simp only [freezeAux, opsOf, opsOf_freezeAux]

omit [DecidableEq Q] in
theorem opsOf_freeze (ρ : L → Bool) (P : List (AStep Q L)) : opsOf (freeze ρ P) = opsOf P :=
  opsOf_freezeAux ρ [] P

omit [DecidableEq Q] in
theorem mask_append_of_ne {S : List L} {l j : L} (ρ : L → Bool) (h : j ≠ l) :
    mask (S ++ [l]) ρ j = mask S ρ j := by
  simp [mask, h]

section Run

variable {K : Type} {mk : L → Bool → K} {β : L → Bool} {F : L → Fault} {ω : L → Bool}

/-- The invariant of the frozen run: on the event that one of the two runs ends with the record
`ρ`, the runs agree. -/
theorem arun_freezeAux (ρ : L → Bool) : ∀ (S : List L) (P : List (AStep Q L)) (s : St Q L K),
    (S ++ labels P).Nodup → s.r = mask S ρ →
    ((arun mk β F ω P s).r = ρ ∨ (arun mk β F ω (freezeAux ρ S P) s).r = ρ) →
    arun mk β F ω (freezeAux ρ S P) s = arun mk β F ω P s
  | _, [], _, _, _, _ => rfl
  | S, .loc l op :: P, s, hn, hs, hρ => by
    rw [labels_loc] at hn
    have hl : l ∉ labels P := fun h =>
      (List.nodup_cons.mp (List.nodup_middle.mp hn)).1 (List.mem_append_right _ h)
    have hn' : (S ++ [l] ++ labels P).Nodup := by simpa using hn
    simp only [freezeAux, arun_cons] at hρ ⊢
    have hr : (exec mk β F ω s (.loc l op)).r = mask (S ++ [l]) ρ := by
      funext j
      by_cases hj : j = l
      · subst hj
        have hS : j ∉ S := fun h => (List.nodup_cons.mp (List.nodup_middle.mp hn)).1
          (List.mem_append_left _ h)
        have e : ∀ P' : List (AStep Q L), j ∉ labels P' → ∀ s',
            (arun mk β F ω P' s').r j = s'.r j := fun P' h s' =>
          (o_eq_iff.mp (arun_o_of_notMem h s')).1
        have hm : mask (S ++ [j]) ρ j = ρ j := by simp [mask]
        rw [hm]
        rcases hρ with hρ | hρ
        · rw [← hρ, e P hl]
        · rw [← hρ, e _ (by rwa [labels_freezeAux])]
      · rw [mask_append_of_ne ρ hj, ← hs]
        exact (o_eq_iff.mp (exec_loc_o_of_ne hj)).1
    exact arun_freezeAux ρ (S ++ [l]) P _ hn' hr hρ
  | S, .sel q c :: P, s, hn, hs, hρ => by
    rw [labels_sel] at hn
    simp only [freezeAux, arun_cons] at hρ ⊢
    have e : exec mk β F ω s (.sel q fun _ => c (mask S ρ)) = exec mk β F ω s (.sel q c) := by
      simp only [exec, hs]
    rw [e] at hρ ⊢
    exact arun_freezeAux ρ S P _ hn hs hρ
  | S, .fix q f g :: P, s, hn, hs, hρ => by
    rw [labels_fix] at hn
    simp only [freezeAux, arun_cons] at hρ ⊢
    have e : exec mk β F ω s (.fix q (fun _ => f (mask S ρ)) fun _ => g (mask S ρ)) =
        exec mk β F ω s (.fix q f g) := by
      simp only [exec, hs]
    rw [e] at hρ ⊢
    exact arun_freezeAux ρ S P _ hn hs hρ

/-- **On the event that the run ends with the record `ρ`, it is the run of the frozen
program.** -/
theorem arun_freeze (ρ : L → Bool) (P : List (AStep Q L)) (hn : (labels P).Nodup)
    (h : (arun mk β F ω P St.init).r = ρ ∨ (arun mk β F ω (freeze ρ P) St.init).r = ρ) :
    arun mk β F ω (freeze ρ P) St.init = arun mk β F ω P St.init :=
  arun_freezeAux ρ [] P St.init hn (funext fun _ => by simp [mask, St.init]; rfl) h

/-- The two runs end with the record `ρ` together. -/
theorem arun_freeze_r_iff (ρ : L → Bool) (P : List (AStep Q L)) (hn : (labels P).Nodup) :
    (arun mk β F ω (freeze ρ P) St.init).r = ρ ↔ (arun mk β F ω P St.init).r = ρ :=
  ⟨fun h => arun_freeze ρ P hn (Or.inr h) ▸ h, fun h => (arun_freeze ρ P hn (Or.inl h)).symm ▸ h⟩

end Run

section Born

variable [Fintype Q] {β : L → Bool} {F : L → Fault}

theorem akfold_freezeAux (ρ ρ' m : L → Bool) : ∀ (S : List L) (P : List (AStep Q L)) M,
    (freezeAux ρ S P).foldl (akfold β F ctlM ρ' m) (S, M) =
      P.foldl (akfold β F ctlM ρ m) (S, M)
  | _, [], _ => rfl
  | S, .loc l op :: P, M => by
    simp only [freezeAux, List.foldl_cons, akfold, akstep, AStep.lab?, Option.toList_some]
    exact akfold_freezeAux ρ ρ' m (S ++ [l]) P _
  | S, .sel q c :: P, M => by
    simp only [freezeAux, List.foldl_cons, akfold, akstep, ctlM, AStep.lab?, Option.toList_none,
      List.append_nil]
    exact akfold_freezeAux ρ ρ' m S P _
  | S, .fix q f g :: P, M => by
    simp only [freezeAux, List.foldl_cons, akfold, akstep, ctlM, AStep.lab?, Option.toList_none,
      List.append_nil]
    exact akfold_freezeAux ρ ρ' m S P _

/-- **The Kraus operators of the frozen program** do not depend on the record, and are those of
the program on the record `ρ`. -/
theorem akprod_freeze (ρ ρ' m : L → Bool) (P : List (AStep Q L)) :
    akprod β F ctlM ρ' m (freeze ρ P) = akprod β F ctlM ρ m P := by
  rw [akprod, akprod, freeze, akfold_freezeAux]

omit [DecidableEq L] in
theorem swapM_mul_apply (q q' : Q) (A : Matrix (Q → F2) (Q → F2) ℂ) (u v : Q → F2) :
    (swapM q q' * A * (swapM q q')ᴴ) u v =
      A (u ∘ Equiv.swap q q') (v ∘ Equiv.swap q q') := by
  have hσ : ∀ w : Q → F2, (w ∘ Equiv.swap q q') ∘ Equiv.swap q q' = w := fun w => by
    funext i; simp
  have e : ∀ a b : Q → F2, b = a ∘ Equiv.swap q q' → a = b ∘ Equiv.swap q q' := by
    rintro a b rfl; rw [hσ]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, swapM, Matrix.of_apply]
  rw [Finset.sum_eq_single (v ∘ Equiv.swap q q') (fun b _ hb => by
    simp [show ¬ v = b ∘ Equiv.swap q q' from fun h => hb (e _ _ h)]) (by simp)]
  rw [Finset.sum_eq_single (u ∘ Equiv.swap q q') (fun a _ ha => by
    simp [show ¬ u = a ∘ Equiv.swap q q' from fun h => ha (e _ _ h)]) (by simp)]
  simp [hσ]

omit [DecidableEq L] in
/-- **Covariance under the exchange of two wires**: the exchange of `q` and `q'` conjugates
`A(x, z)` to `A(x ∘ swap, z ∘ swap)`. -/
theorem swapM_conj_ppoB (q q' : Q) (x z : Q → Bool) :
    swapM q q' * ppoB x z * (swapM q q')ᴴ =
      ppoB (x ∘ Equiv.swap q q') (z ∘ Equiv.swap q q') := by
  ext u v
  rw [swapM_mul_apply, ppoB, ppoB, ppo_apply, ppo_apply]
  have e1 : (v ∘ Equiv.swap q q' = toF x) ↔ (v = toF (x ∘ Equiv.swap q q')) := by
    constructor
    · rintro h; funext i; simpa [toF] using congrFun h (Equiv.swap q q' i)
    · rintro rfl; funext i; simp [toF]
  have e2 : toF z ⬝ᵥ (u ∘ Equiv.swap q q' + toF x) =
      toF (z ∘ Equiv.swap q q') ⬝ᵥ (u + toF (x ∘ Equiv.swap q q')) := by
    simp only [dotProduct]
    exact (Equiv.sum_comp (Equiv.swap q q') _).symm.trans (by simp [toF])
  simp only [e1, e2]

end Born

end AGP
