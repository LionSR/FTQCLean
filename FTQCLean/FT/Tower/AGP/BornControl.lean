/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.CSS.Circuits.BornLocal
import FTQCLean.FT.Tower.AGP.Circuit

/-!
# The invariant of the two-bit model of circuits with classical control

A program of `AGP.AStep` has, besides its locations, steps that exchange two wires or apply a
Pauli correction, chosen by the record. In the Born semantics these steps are unitary matrices
`um ρ x` between the Kraus operators of the locations (`AGP.akprod`); as in the run `AGP.arun`,
which starts from the zero record, a step reads the record of the locations before it and `0`
on the other labels (`AGP.mask`). The exchanges and the corrections are the matrices
`AGP.ctlM`.

The invariant `AGP.inv_progA` is the identity `2^n ∑_m g(rec m) K_m A(0, z₀) K_mᴴ =
∑_ω g(rec ω) A(x(ω), z(ω))` of `CSSTower.inv_prog`, for programs with classical control: an
exchange of wires and a Pauli correction act on phase-point operators as on points
(`AGP.swapM_conj_ppoB`, `CSSTower.pmat_conj_ppoB`). On a program of locations it is
`CSSTower.inv_prog`, which `FTQCLean.FT.Tower.CSS.Circuits.BornBridge` derives from it.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Sections 2.3 (the Born rule) and 12.3 (CSS circuits); P. Aliferis,
D. Gottesman, J. Preskill, arXiv:quant-ph/0504218v3, Section 8 (the classical control of the
gadgets).
-/

open Matrix Finset

namespace AGP

open CSSTower

variable {Q L : Type} [Fintype Q] [DecidableEq Q] [DecidableEq L]

/-- The locations of a program. -/
def opsOf : List (AStep Q L) → List (L × Op Q)
  | [] => []
  | .loc l op :: P => (l, op) :: opsOf P
  | _ :: P => opsOf P

/-- **The matrix of a step**: the Kraus operator of a location with its branch, or the unitary of
a step of the classical control on the record `ρ`. -/
noncomputable def akstep (β : L → Bool) (F : L → Fault)
    (um : (L → Bool) → AStep Q L → Matrix (Q → F2) (Q → F2) ℂ) (ρ m : L → Bool) :
    AStep Q L → Matrix (Q → F2) (Q → F2) ℂ
  | .loc l op => kraus (β l) op (F l) (m l)
  | x => um ρ x

/-- The record `ρ` on the labels `S`, and `0` on the others. -/
def mask (S : List L) (ρ : L → Bool) (l : L) : Bool :=
  if l ∈ S then ρ l else false

/-- A step of the product: the labels seen so far, and the product so far. -/
noncomputable def akfold (β : L → Bool) (F : L → Fault)
    (um : (L → Bool) → AStep Q L → Matrix (Q → F2) (Q → F2) ℂ) (ρ m : L → Bool)
    (p : List L × Matrix (Q → F2) (Q → F2) ℂ) (x : AStep Q L) :
    List L × Matrix (Q → F2) (Q → F2) ℂ :=
  (p.1 ++ x.lab?.toList, akstep β F um (mask p.1 ρ) m x * p.2)

/-- **The Kraus operator of the branch `m`** with the controls read from the record `ρ`: a step
of the control reads `ρ` on the labels of the locations before it. -/
noncomputable def akprod (β : L → Bool) (F : L → Fault)
    (um : (L → Bool) → AStep Q L → Matrix (Q → F2) (Q → F2) ℂ) (ρ m : L → Bool)
    (P : List (AStep Q L)) : Matrix (Q → F2) (Q → F2) ℂ :=
  (P.foldl (akfold β F um ρ m) ([], 1)).2

variable {β : L → Bool} {F : L → Fault} {um : (L → Bool) → AStep Q L → Matrix (Q → F2) (Q → F2) ℂ}

theorem akfold_fst (ρ m : L → Bool) : ∀ (P : List (AStep Q L)) (p : List L × _),
    (P.foldl (akfold β F um ρ m) p).1 = p.1 ++ labels P
  | [], _ => by simp [labels]
  | x :: P, p => by
    rw [List.foldl_cons, akfold_fst ρ m P]
    cases x with
    | loc l op => simp [akfold, labels_loc, AStep.lab?]
    | sel q c => simp [akfold, labels_sel, AStep.lab?]
    | fix q f g => simp [akfold, labels_fix, AStep.lab?]

theorem akprod_snoc (ρ m : L → Bool) (P : List (AStep Q L)) (x : AStep Q L) :
    akprod β F um ρ m (P ++ [x]) = akstep β F um (mask (labels P) ρ) m x * akprod β F um ρ m P := by
  rw [akprod, List.foldl_append, List.foldl_cons, List.foldl_nil, akfold, akfold_fst,
    List.nil_append, akprod]

/-- **The Kraus operator depends only on the branch and the record on the labels of the
program.** -/
theorem akprod_congr {ρ ρ' m m' : L → Bool} : ∀ {P : List (AStep Q L)},
    (∀ l ∈ labels P, ρ l = ρ' l) → (∀ l ∈ labels P, m l = m' l) →
    akprod β F um ρ m P = akprod β F um ρ' m' P := by
  intro P
  induction P using List.reverseRecOn with
  | nil => intros; simp only [akprod, List.foldl_nil]
  | append_singleton P x ih =>
    intro hρ hm
    rw [labels_append] at hρ hm
    rw [akprod_snoc, akprod_snoc, ih (fun l hl => hρ l (by simp [hl]))
      (fun l hl => hm l (by simp [hl]))]
    have e : mask (labels P) ρ = mask (labels P) ρ' := funext fun l => by
      unfold mask; split_ifs with h
      · exact hρ l (by simp [h])
      · rfl
    cases x with
    | loc l op => simp only [akstep, hm l (by simp [labels_loc])]
    | sel => simp only [akstep, e]
    | fix => simp only [akstep, e]

omit [Fintype Q] [DecidableEq Q] [DecidableEq L] in
theorem opsOf_locs (P : List (L × Op Q)) : opsOf (locs P) = P := by
  induction P with
  | nil => rfl
  | cons x P ih => simp [opsOf, ih]

omit [Fintype Q] [DecidableEq Q] [DecidableEq L] in
theorem locs_snoc (P : List (L × Op Q)) (x : L × Op Q) :
    locs (P ++ [x]) = locs P ++ [.loc x.1 x.2] := by
  simp [locs]

/-- The record of the branch `m`: the outcome of every measurement plus its record flip. -/
def arec (β : L → Bool) (F : L → Fault) (P : List (AStep Q L)) (m : L → Bool) : L → Bool :=
  qrec β F (opsOf P) m

/-! ### The controls -/

/-- The exchange of the wires `q` and `q'` in the computational basis. -/
noncomputable def swapM (q q' : Q) : Matrix (Q → F2) (Q → F2) ℂ :=
  Matrix.of fun u v => if u = v ∘ Equiv.swap q q' then 1 else 0

theorem swapM_unitary (q q' : Q) : (swapM q q')ᴴ * swapM q q' = 1 := by
  ext u v
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, swapM, Matrix.of_apply]
  rw [Finset.sum_eq_single (u ∘ Equiv.swap q q')]
  · have e : (u ∘ Equiv.swap q q' = v ∘ Equiv.swap q q') ↔ u = v := by
      constructor
      · intro h; funext i; simpa using congrFun h (Equiv.swap q q' i)
      · rintro rfl; rfl
    by_cases h : u = v
    · subst h; simp
    · simp [e, h, Matrix.one_apply_ne h]
  · intro w _ hw; simp [hw]
  · simp

/-- **The unitaries of the classical control**: the exchange of two wires, and the Pauli
operator `X ^ f ρ * Z ^ g ρ` on a wire. -/
noncomputable def ctlM (ρ : L → Bool) : AStep Q L → Matrix (Q → F2) (Q → F2) ℂ
  | .loc _ _ => 1
  | .sel q c => swapM q (c ρ)
  | .fix q f g => pmat (toF (Pi.single q (f ρ))) (toF (Pi.single q (g ρ)))

omit [DecidableEq L] in
theorem ctlM_unitary (ρ : L → Bool) (x : AStep Q L) : (ctlM ρ x)ᴴ * ctlM ρ x = 1 := by
  cases x with
  | loc => simp [ctlM]
  | sel q c => exact swapM_unitary q (c ρ)
  | fix q f g => exact pmat_conjTranspose_mul_self _ _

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

/-! ### The two-bit run of a program in both pictures -/

/-! ### The two-bit run of a program in both pictures -/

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
    akstep β F ctlM ρ m (.loc l op) = kraus (β l) op (F l) (m l) := rfl

theorem akprod_update {P : List (AStep Q L)} {l : L} (hl : l ∉ labels P) (ρ m : L → Bool)
    (c : Bool) : akprod β F ctlM ρ (Function.update m l c) P = akprod β F ctlM ρ m P :=
  akprod_congr (fun _ _ => rfl) fun j hj =>
    Function.update_of_ne (fun e => hl (by rw [← e]; exact hj)) c m

variable [Fintype L]

/-- **The invariant of the run of a program with classical control**, the controls reading the
zero record: `2^n ∑_m g(rec m) K_m A(0, z₀) K_mᴴ = ∑_ω g(rec ω) A(x(ω), z(ω))`, where `n` is the
number of locations. The exchanges of wires and the Pauli corrections act on phase-point
operators as on points.

On a program of locations only this is `CSSTower.inv_prog`. That theorem stays, since it comes
before the Kraus operators of `STower` used here in the order of the imports. -/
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
          List.length_singleton, pow_succ, arec_snoc_loc, akprod_snoc, akstep_loc,
          CSSTower.conj_mul]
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
      simp only [labels_append, labels_sel, labels_nil, List.append_nil,
        arec_snoc_ctl β F P (.sel q c) rfl,
        akprod_snoc, akstep, ctlM, mask_zero, CSSTower.conj_mul, precA_snoc_sel, prunA_snoc, pexec]
      rw [← conj_sum_smul, ← conj_smul, ih, conj_sum_smul]
      simp only [swapM_conj_ppoB]
    | fix q f g' =>
      simp only [labels_append, labels_fix, labels_nil, List.append_nil,
        arec_snoc_ctl β F P (.fix q f g') rfl,
        akprod_snoc, akstep, ctlM, mask_zero, CSSTower.conj_mul, precA_snoc_fix, prunA_snoc, pexec]
      rw [← conj_sum_smul, ← conj_smul, ih, conj_sum_smul]
      simp only [pmat_conj_ppoB]

end Pair

end AGP
