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

/-! ### The two-bit run of a program in both pictures -/

namespace AGP

open Matrix CSSTower

section Pair

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] (β : L → Bool) (F : L → Fault)

/-- **One step of the two-bit run in both pictures**, the controls reading the zero record: a
location as in `CSSTower.pstep`, an exchange of wires, a Pauli correction. -/
def pexec (ω : L → Bool) (s : PSt Q L × PSt Q L) : AStep Q L → PSt Q L × PSt Q L
  | .loc l op => pstep (β l) l op (F l) (ω l) s
  | .sel q c => (⟨s.1.v ∘ Equiv.swap q (c 0), s.1.r⟩, ⟨s.2.v ∘ Equiv.swap q (c 0), s.2.r⟩)
  | .fix q f g => (⟨s.1.v + Pi.single q (f 0), s.1.r⟩, ⟨s.2.v + Pi.single q (g 0), s.2.r⟩)

/-- The two-bit run of a program in both pictures, from the point `(0, z₀)`. -/
def prunA (P : List (AStep Q L)) (ω : L → Bool) (z₀ : Q → Bool) : PSt Q L × PSt Q L :=
  P.foldl (pexec β F ω) (⟨0, 0⟩, ⟨z₀, 0⟩)

/-- The record of the two-bit run: the `Z` measurements from the `X` picture, the `X`
measurements from the `Z` picture. -/
def precA (P : List (AStep Q L)) (ω : L → Bool) (z₀ : Q → Bool) (l : L) : Bool :=
  if β l then (prunA β F P ω z₀).2.r l else (prunA β F P ω z₀).1.r l

theorem prunA_snoc (P : List (AStep Q L)) (x : AStep Q L) (ω : L → Bool) (z₀ : Q → Bool) :
    prunA β F (P ++ [x]) ω z₀ = pexec β F ω (prunA β F P ω z₀) x := by
  simp [prunA, List.foldl_append]

theorem precA_snoc_loc (P : List (AStep Q L)) (l : L) (op : Op Q) (ω : L → Bool)
    (z₀ : Q → Bool) : precA β F (P ++ [.loc l op]) ω z₀ = qupd l op
      (pbit (β l) op (prunA β F P ω z₀) + flipOf (β l) (F l)) (precA β F P ω z₀) := by
  funext l'
  unfold precA
  cases op with
  | meas q =>
    simp only [prunA_snoc, pexec, pstep, step_r, qupd, pbit, flipOf]
    by_cases hl : l' = l
    · subst hl
      cases β l' <;> simp
    · cases β l <;> simp [Function.update_of_ne hl]
  | _ => simp only [prunA_snoc, pexec, pstep, step_r, qupd]

theorem precA_snoc_sel (P : List (AStep Q L)) (q : Q) (c : (L → Bool) → Q) (ω : L → Bool)
    (z₀ : Q → Bool) : precA β F (P ++ [.sel q c]) ω z₀ = precA β F P ω z₀ := by
  funext l'
  simp only [precA, prunA_snoc, pexec]

theorem precA_snoc_fix (P : List (AStep Q L)) (q : Q) (f g : (L → Bool) → Bool) (ω : L → Bool)
    (z₀ : Q → Bool) : precA β F (P ++ [.fix q f g]) ω z₀ = precA β F P ω z₀ := by
  funext l'
  simp only [precA, prunA_snoc, pexec]

theorem prunA_update {P : List (AStep Q L)} {l : L} (hl : l ∉ labels P) (ω : L → Bool)
    (c : Bool) (z₀ : Q → Bool) : prunA β F P (Function.update ω l c) z₀ = prunA β F P ω z₀ := by
  refine foldl_congr_mem (fun x hx s => ?_) _
  cases x with
  | loc l' op =>
    have : l' ≠ l := fun e => hl (by
      obtain ⟨P₁, P₂, rfl⟩ := List.append_of_mem hx
      simp [labels_append, labels_loc, e])
    simp only [pexec, Function.update_of_ne this]
  | sel => rfl
  | fix => rfl

theorem precA_update {P : List (AStep Q L)} {l : L} (hl : l ∉ labels P) (ω : L → Bool)
    (c : Bool) (z₀ : Q → Bool) : precA β F P (Function.update ω l c) z₀ = precA β F P ω z₀ := by
  unfold precA
  rw [prunA_update β F hl]

omit [DecidableEq Q] [DecidableEq L] in
theorem opsOf_append (P P' : List (AStep Q L)) : opsOf (P ++ P') = opsOf P ++ opsOf P' := by
  induction P with
  | nil => rfl
  | cons x P ih => cases x <;> simp [opsOf, ih]

omit [DecidableEq Q] [DecidableEq L] in
theorem map_fst_opsOf (P : List (AStep Q L)) : (opsOf P).map Prod.fst = labels P := by
  induction P with
  | nil => rfl
  | cons x P ih => cases x <;> simp [opsOf, ih, labels_loc, labels_sel, labels_fix]

omit [DecidableEq Q] in
theorem arec_snoc_loc (P : List (AStep Q L)) (l : L) (op : Op Q) (m : L → Bool) :
    arec β F (P ++ [.loc l op]) m = qupd l op (m l + flipOf (β l) (F l)) (arec β F P m) := by
  rw [arec, opsOf_append, opsOf, opsOf, qrec_snoc, arec]

omit [DecidableEq Q] in
theorem arec_snoc_ctl (P : List (AStep Q L)) (x : AStep Q L) (hx : x.lab? = none)
    (m : L → Bool) : arec β F (P ++ [x]) m = arec β F P m := by
  cases x with
  | loc => cases hx
  | sel => simp [arec, opsOf_append, opsOf]
  | fix => simp [arec, opsOf_append, opsOf]

omit [DecidableEq Q] in
theorem arec_update {P : List (AStep Q L)} {l : L} (hl : l ∉ labels P) (m : L → Bool)
    (c : Bool) : arec β F P (Function.update m l c) = arec β F P m :=
  qrec_update β F (by rwa [map_fst_opsOf]) m c

omit [DecidableEq Q] in
theorem mask_zero (S : List L) : mask S (0 : L → Bool) = 0 := by
  funext l; unfold mask; split_ifs <;> rfl

variable [Fintype Q]

omit [DecidableEq L] in
theorem akstep_loc (ρ m : L → Bool) (l : L) (op : Op Q) :
    akstep β F ctlM ρ m (.loc l op) = kraus (β l) op (F l) (m l) := by
  cases op <;> rfl

theorem akprod_update {P : List (AStep Q L)} {l : L} (hl : l ∉ labels P) (ρ m : L → Bool)
    (c : Bool) : akprod β F ctlM ρ (Function.update m l c) P = akprod β F ctlM ρ m P :=
  akprod_congr (fun _ _ => rfl) fun j hj =>
    Function.update_of_ne (fun e => hl (by rw [← e]; exact hj)) c m

variable [Fintype L]

/-- **The invariant of the run of a program with classical control**, the controls reading the
zero record: `2^n ∑_m g(rec m) K_m A(0, z₀) K_mᴴ = ∑_ω g(rec ω) A(x(ω), z(ω))`, where `n` is the
number of locations. The exchanges of wires and the Pauli corrections act on phase-point
operators as on points. -/
theorem inv_progA (z₀ : Q → Bool) (P : List (AStep Q L)) (hP : (labels P).Nodup)
    (g : (L → Bool) → ℂ) :
    (2 : ℂ) ^ (labels P).length • ∑ m, g (arec β F P m) •
        (akprod β F ctlM 0 m P * ppoB 0 z₀ * (akprod β F ctlM 0 m P)ᴴ) =
      ∑ ω, g (precA β F P ω z₀) • ppS (prunA β F P ω z₀) := by
  induction P using List.reverseRecOn generalizing g with
  | nil =>
    have hr : ∀ ω, precA β F ([] : List (AStep Q L)) ω z₀ = 0 := fun ω => by
      funext l
      simp only [precA, prunA, List.foldl_nil]
      split_ifs <;> rfl
    have hq : ∀ m, arec β F ([] : List (AStep Q L)) m = 0 := fun _ => rfl
    simp only [labels_nil, List.length_nil, pow_zero, one_smul, hq, hr, akprod, List.foldl_nil,
      Matrix.one_mul, conjTranspose_one, Matrix.mul_one, prunA]
  | append_singleton P x ih =>
    have hP' : (labels P).Nodup := by
      rw [labels_append] at hP; exact hP.sublist (List.sublist_append_left _ _)
    have ih := ih hP'
    cases x with
    | loc l op =>
      have hl : l ∉ labels P := by
        rw [labels_append] at hP
        exact fun h => (List.nodup_append.mp hP).2.2 l h l (by simp) rfl
      refine (smul_right_injective _ (two_ne_zero : (2 : ℂ) ≠ 0)) ?_
      simp only
      have hq : (2 : ℂ) • ((2 : ℂ) ^ (labels (P ++ [.loc l op])).length • ∑ m,
          g (arec β F (P ++ [.loc l op]) m) •
            (akprod β F ctlM 0 m (P ++ [.loc l op]) * ppoB 0 z₀ *
              (akprod β F ctlM 0 m (P ++ [.loc l op]))ᴴ)) =
          ∑ ω, (2 : ℂ) • ∑ b, g (qupd l op (b + flipOf (β l) (F l)) (precA β F P ω z₀)) •
            (kraus (β l) op (F l) b * ppS (prunA β F P ω z₀) * (kraus (β l) op (F l) b)ᴴ) := by
        simp only [labels_append, labels_loc, labels_nil, List.length_append,
          List.length_singleton, pow_succ, arec_snoc_loc, akprod_snoc, akstep_loc, CSSTower.conj_mul]
        rw [mul_smul, sum_flip l (fun m b =>
            g (qupd l op (b + flipOf (β l) (F l)) (arec β F P m)) •
              (kraus (β l) op (F l) b * (akprod β F ctlM 0 m P * ppoB 0 z₀ *
                (akprod β F ctlM 0 m P)ᴴ) * (kraus (β l) op (F l) b)ᴴ))
            (fun m c b => by simp only [arec_update β F hl, akprod_update β F hl]),
          Finset.sum_comm, Finset.smul_sum]
        have hb : ∀ b, (2 : ℂ) ^ (labels P).length • ∑ m,
            g (qupd l op (b + flipOf (β l) (F l)) (arec β F P m)) •
              (kraus (β l) op (F l) b * (akprod β F ctlM 0 m P * ppoB 0 z₀ *
                (akprod β F ctlM 0 m P)ᴴ) * (kraus (β l) op (F l) b)ᴴ) =
            ∑ ω, g (qupd l op (b + flipOf (β l) (F l)) (precA β F P ω z₀)) •
              (kraus (β l) op (F l) b * ppS (prunA β F P ω z₀) * (kraus (β l) op (F l) b)ᴴ) := by
          intro b
          rw [← conj_sum_smul, ← conj_smul,
            ih (fun R => g (qupd l op (b + flipOf (β l) (F l)) R)), conj_sum_smul]
        simp only [hb]
        rw [Finset.sum_comm, Finset.smul_sum]
      rw [hq]
      simp only [li, precA_snoc_loc, prunA_snoc, pexec]
      rw [sum_flip l (fun ω w =>
          g (qupd l op (pbit (β l) op (prunA β F P ω z₀) + flipOf (β l) (F l))
            (precA β F P ω z₀)) • ppS (pstep (β l) l op (F l) w (prunA β F P ω z₀)))
          (fun ω c w => by simp only [precA_update β F hl, prunA_update β F hl])]
    | sel q c =>
      simp only [labels_append, labels_sel, labels_nil, List.append_nil, arec_snoc_ctl β F P (.sel q c) rfl,
        akprod_snoc, akstep, ctlM, mask_zero, CSSTower.conj_mul, precA_snoc_sel, prunA_snoc, pexec]
      rw [← conj_sum_smul, ← conj_smul, ih, conj_sum_smul]
      simp only [swapM_conj_ppoB]
    | fix q f g' =>
      simp only [labels_append, labels_fix, labels_nil, List.append_nil, arec_snoc_ctl β F P (.fix q f g') rfl,
        akprod_snoc, akstep, ctlM, mask_zero, CSSTower.conj_mul, precA_snoc_fix, prunA_snoc, pexec]
      rw [← conj_sum_smul, ← conj_smul, ih, conj_sum_smul]
      simp only [pmat_conj_ppoB]

end Pair

end AGP
