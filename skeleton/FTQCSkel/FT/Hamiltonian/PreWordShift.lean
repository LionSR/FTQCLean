/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.DistGramLeaf
import FTQCLean.FT.Hamiltonian.DistFactor

/-!
# Bit flips of unprepared qubits are absorbed in the Gram form of fault runs

In the Hamiltonian model of Definition 15.2 (p. 308) a qubit is coupled to the bath before its
preparation. On a qubit in `|0⟩` the effect of such a coupling is a combination of the identity
and of a bit flip. This file shows that a bit flip of the input on a qubit that the circuit
prepares before using it does not change the Gram form of two fault runs on the records, up to
a constant and a change of the operators at the faulty locations (Lemma 15.7, p. 312, uses only
this form).

Up to its first preparation, the locations on such a qubit are plain waits. A run with a faulty
location on the qubit there absorbs the flip in the first one. In a run that is ideal there, the
flip relabels the cell of the preparation or changes its sign, and the record does not read this
cell; the sum over the cell carries the flip to the other run, which absorbs it, or, if both
runs are ideal there, gives `1` for equal flips and `0` otherwise.

## Main statements

* `QHam.exists_gram_xflip`: the argument for an abstract flip of the preparation cell, moving
  from one side of the Gram form to the other.
* `QHam.exists_gram_shift_single`: one flipped qubit.
* `QHam.exists_gram_shift`: several flipped qubits.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3, Definition 15.2 (p. 308), Lemma 15.7 (p. 312).
-/

open Matrix Finset

namespace QHam

open QCoh QRead CSSTower HTower STower CoherentTower NonMarkovianModel NonMarkovianLimit
  DistillTower

section Lists

variable {α : Type}

/-- A list with an element satisfying `p` splits at the first such element. -/
theorem exists_split_first (p : α → Prop) :
    ∀ {A : List α}, (∃ y ∈ A, p y) → ∃ A₁ y A₂, A = A₁ ++ y :: A₂ ∧ p y ∧ ∀ z ∈ A₁, ¬p z
  | [], ⟨_, hy, _⟩ => absurd hy List.not_mem_nil
  | x :: A, h => by
    by_cases hx : p x
    · exact ⟨[], x, A, rfl, hx, by simp⟩
    · obtain ⟨y, hy, hpy⟩ := h
      have hyA : y ∈ A := (List.mem_cons.mp hy).resolve_left fun e => hx (e ▸ hpy)
      obtain ⟨A₁, z, A₂, e, hz, h₁⟩ := exists_split_first p ⟨y, hyA, hpy⟩
      refine ⟨x :: A₁, z, A₂, by rw [e]; rfl, hz, fun w hw => ?_⟩
      rcases List.mem_cons.mp hw with rfl | hw
      · exact hx
      · exact h₁ w hw

/-- A list with an element satisfying `p` splits at the last such element. -/
theorem exists_split_last (p : α → Prop) {A : List α} (h : ∃ y ∈ A, p y) :
    ∃ A₁ y A₂, A = A₁ ++ y :: A₂ ∧ p y ∧ ∀ z ∈ A₂, ¬p z := by
  obtain ⟨y, hy, hpy⟩ := h
  obtain ⟨B₁, z, B₂, e, hz, h₁⟩ :=
    exists_split_first p (A := A.reverse) ⟨y, List.mem_reverse.mpr hy, hpy⟩
  refine ⟨B₂.reverse, z, B₁.reverse, ?_, hz, fun w hw => h₁ w (List.mem_reverse.mp hw)⟩
  rw [← List.reverse_reverse A, e]
  simp

end Lists

section Generic

variable {L Q : Type} [Fintype Q] [DecidableEq Q]

/-- The product of the location operators along a concatenation of two programs. -/
theorem nprod_append (N : L → Bool → Matrix (Q → F2) (Q → F2) ℂ)
    (P₁ P₂ : List (L × CSSTower.Op Q)) (s : L → Bool) :
    nprod N (P₁ ++ P₂) s = nprod N P₂ s * nprod N P₁ s := by
  induction P₂ using List.reverseRecOn with
  | nil => simp [nprod]
  | append_singleton P₂ x ih =>
    rw [← List.append_assoc, nprod_snoc, nprod_snoc, ih, Matrix.mul_assoc]

/-- The product of the location operators along a program with a first location. -/
theorem nprod_cons (N : L → Bool → Matrix (Q → F2) (Q → F2) ℂ) (x : L × CSSTower.Op Q)
    (P : List (L × CSSTower.Op Q)) (s : L → Bool) :
    nprod N (x :: P) s = nprod N P s * N x.1 (s x.1) := by
  rw [← List.singleton_append, nprod_append]
  simp [nprod]

/-- The product of the location operators ignores the operators of labels outside the
program. -/
theorem nprod_update_loc [DecidableEq L] (N : L → Bool → Matrix (Q → F2) (Q → F2) ℂ)
    {P : List (L × CSSTower.Op Q)} {l : L} (hl : l ∉ P.map Prod.fst)
    (F : Bool → Matrix (Q → F2) (Q → F2) ℂ) (s : L → Bool) :
    nprod (Function.update N l F) P s = nprod N P s :=
  foldl_congr_mem (fun x hx _ => by rw [Function.update_of_ne (ne_of_not_mem_fst hl hx)]) 1

omit [Fintype Q] [DecidableEq Q] in
/-- In a program with distinct labels, the label of a location is not the label of another
location. -/
theorem fst_not_mem_of_nodup {P₁ P₂ : List (L × CSSTower.Op Q)} {y : L × CSSTower.Op Q}
    (h : ((P₁ ++ y :: P₂).map Prod.fst).Nodup) : y.1 ∉ (P₁ ++ P₂).map Prod.fst := by
  rw [List.map_append, List.map_cons] at h
  rw [List.map_append]
  exact (List.nodup_cons.mp (List.nodup_middle.mp h)).1

/-- The product of the location operators depends only on the operators of the labels of the
program. -/
theorem nprod_congr {N N' : L → Bool → Matrix (Q → F2) (Q → F2) ℂ}
    {P : List (L × CSSTower.Op Q)} (h : ∀ x ∈ P, N x.1 = N' x.1) (s : L → Bool) :
    nprod N P s = nprod N' P s :=
  foldl_congr_mem (fun x hx _ => by rw [h x hx]) 1

/-- **Absorbing an operator on the right in a location.** If `M` commutes with the operators of
the locations before `y`, the product of the location operators times `M` on the right is the
product with the operators `N_y(b)` replaced by `N_y(b) M`. -/
theorem nprod_mul_eq_update [DecidableEq L] (N : L → Bool → Matrix (Q → F2) (Q → F2) ℂ)
    (M : Matrix (Q → F2) (Q → F2) ℂ) {A R : List (L × CSSTower.Op Q)} {y : L × CSSTower.Op Q}
    (hy : y.1 ∉ (A ++ R).map Prod.fst) (hA : ∀ z ∈ A, ∀ t, Commute M (N z.1 t))
    (s : L → Bool) :
    nprod N (A ++ y :: R) s * M =
      nprod (Function.update N y.1 fun b => N y.1 b * M) (A ++ y :: R) s := by
  simp only [List.map_append, List.mem_append, not_or] at hy
  rw [nprod_append, nprod_append, nprod_cons, nprod_cons, nprod_update_loc _ hy.1,
    nprod_update_loc _ hy.2, Function.update_self]
  simp only [Matrix.mul_assoc, (commute_nprod hA s).eq]

/-- **Absorbing an operator on the left in a location.** If `M` commutes with the operators of
the locations after `y`, `M` times the product of the location operators is the product with
the operators `N_y(b)` replaced by `M N_y(b)`. -/
theorem mul_nprod_eq_update [DecidableEq L] (N : L → Bool → Matrix (Q → F2) (Q → F2) ℂ)
    (M : Matrix (Q → F2) (Q → F2) ℂ) {A R : List (L × CSSTower.Op Q)} {y : L × CSSTower.Op Q}
    (hy : y.1 ∉ (A ++ R).map Prod.fst) (hR : ∀ z ∈ R, ∀ t, Commute M (N z.1 t))
    (s : L → Bool) :
    M * nprod N (A ++ y :: R) s =
      nprod (Function.update N y.1 fun b => M * N y.1 b) (A ++ y :: R) s := by
  simp only [List.map_append, List.mem_append, not_or] at hy
  rw [nprod_append, nprod_append, nprod_cons, nprod_cons, nprod_update_loc _ hy.1,
    nprod_update_loc _ hy.2, Function.update_self, ← Matrix.mul_assoc M,
    ← Matrix.mul_assoc M, (commute_nprod hR s).eq]
  simp only [Matrix.mul_assoc]

/-- A product of location operators that preserve the vectors vanishing off `q = 0` preserves
them. -/
theorem zeroAt_nprod_mulVec {N : L → Bool → Matrix (Q → F2) (Q → F2) ℂ}
    {P : List (L × CSSTower.Op Q)} {q : Q}
    (h : ∀ x ∈ P, ∀ t v, ZeroAt v q → ZeroAt (N x.1 t *ᵥ v) q) (s : L → Bool)
    {v : (Q → F2) → ℂ} (hv : ZeroAt v q) : ZeroAt (nprod N P s *ᵥ v) q := by
  induction P using List.reverseRecOn with
  | nil => simpa [nprod] using hv
  | append_singleton P x ih =>
    rw [nprod_snoc, ← mulVec_mulVec]
    exact h x (by simp) _ _ (ih fun y hy => h y (by simp [hy]))

/-- A local matrix off `q` preserves the vectors vanishing off `q = 0`. -/
theorem zeroAt_mulVec_of_isLocalMat {S : Finset Q} {M : Matrix (Q → F2) (Q → F2) ℂ}
    (hM : IsLocalMat S M) {q : Q} (hq : q ∉ S) {v : (Q → F2) → ℂ} (hv : ZeroAt v q) :
    ZeroAt (M *ᵥ v) q := by
  intro τ hτ
  simp only [mulVec, dotProduct]
  refine Finset.sum_eq_zero fun y _ => ?_
  by_cases hy : y q = 0
  · rw [hM.1 τ y ⟨q, hq, by rw [hy]; exact hτ⟩, zero_mul]
  · rw [hv y hy, mul_zero]

end Generic

section Prep

variable {L Q : Type} [Fintype Q] [DecidableEq Q]

omit [Fintype Q] in
/-- **Before the first preparation of a qubit outside `S`**, the locations acting on it are
plain waits. -/
theorem PrepFirstH.head {had : L → Bool} {q : Q} :
    ∀ {S : Set Q} {A R : List (L × CSSTower.Op Q)}, q ∉ S → PrepFirstH had S (A ++ R) →
      (∀ y ∈ A, y.2 ≠ .prep q) → ∀ y ∈ A, q ∈ opSupp y.2 → y.2 = .wait q ∧ had y.1 = false
  | _, [], _, _, _, _, y, hy, _ => absurd hy List.not_mem_nil
  | S, (l, op) :: A, R, hq, h, hp, y, hy, hqy => by
    rcases List.mem_cons.mp hy with rfl | hyA
    · cases op with
      | prep a =>
        simp only [opSupp, Finset.mem_singleton] at hqy
        exact absurd (by rw [hqy]) (hp _ List.mem_cons_self)
      | cnot a b _ =>
        simp only [opSupp, Finset.mem_insert, Finset.mem_singleton] at hqy
        rcases hqy with rfl | rfl
        · exact absurd h.1 hq
        · exact absurd h.2.1 hq
      | meas a =>
        simp only [opSupp, Finset.mem_singleton] at hqy
        subst hqy
        exact absurd h.1 hq
      | wait a =>
        simp only [opSupp, Finset.mem_singleton] at hqy
        subst hqy
        refine ⟨rfl, ?_⟩
        by_contra hh
        exact hq (h.1 (by simpa using hh))
    · have hp' : ∀ z ∈ A, z.2 ≠ .prep q := fun z hz => hp z (List.mem_cons_of_mem _ hz)
      cases op with
      | prep a =>
        have ha : a ≠ q := fun e => hp _ List.mem_cons_self (by rw [e])
        exact PrepFirstH.head (S := insert a S)
          (fun h' => hq ((Set.mem_insert_iff.mp h').resolve_left (Ne.symm ha))) h hp' y hyA hqy
      | cnot a b _ => exact PrepFirstH.head hq h.2.2 hp' y hyA hqy
      | meas a => exact PrepFirstH.head hq h.2 hp' y hyA hqy
      | wait a => exact PrepFirstH.head hq h.2 hp' y hyA hqy

end Prep

section Flip

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- The flip of the qubit `q` acts only on `q`. -/
theorem isLocalMat_xflip (q : Q) : IsLocalMat {q} (pmat (Pi.single q 1) 0) :=
  isLocalMat_pmat (single_mem_supF q 1 (mem_singleton_self q)) (zero_mem_supF _)

/-- The phase flip of `q` fixes the vectors vanishing off `q = 0`. -/
theorem zflip_mulVec_of_zeroAt {q : Q} {v : (Q → F2) → ℂ} (hv : ZeroAt v q) :
    pmat 0 (Pi.single q 1) *ᵥ v = v := by
  funext σ
  rw [pmat_mulVec_apply, add_zero]
  by_cases h : σ q = 0
  · simp [h]
  · rw [hv σ h, mul_zero]

/-- Two vectors vanishing off `q = 0` are orthogonal after the flip of `q` of one of them. -/
theorem dotProduct_xflip_of_zeroAt {q : Q} {u v : (Q → F2) → ℂ} (hu : ZeroAt u q)
    (hv : ZeroAt v q) : star u ⬝ᵥ (pmat (Pi.single q 1) 0 *ᵥ v) = 0 := by
  refine Finset.sum_eq_zero fun σ _ => ?_
  rw [pmat_mulVec_apply]
  by_cases h : σ q = 0
  · rw [hv _ (by simp [h]), mul_zero, mul_zero]
  · rw [Pi.star_apply, hu σ h, star_zero, zero_mul]

/-- `P_b X = X P_{b+1}` for the projections of the measurement of `Z` on `q`. -/
theorem measProjZ_mul_xflip (q : Q) (b : F2) :
    Pauli.measProj (Pauli.Z q) b * pmat (Pi.single q 1) 0 =
      pmat (Pi.single q 1) 0 * Pauli.measProj (Pauli.Z q) (b + 1) := by
  rw [measProj_Z, measProj_Z, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul,
    Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, pmat_mul_pmat, pmat_mul_pmat, sg_add]
  simp

/-- `P_b X = (-1)^b P_b` for the projections of the measurement of `X` on `q`. -/
theorem measProjX_mul_xflip (q : Q) (b : F2) :
    Pauli.measProj (Pauli.X q) b * pmat (Pi.single q 1) 0 =
      sg b • Pauli.measProj (Pauli.X q) b := by
  rw [measProj_X, Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, pmatX_mul_self]
  rcases F2.eq_zero_or_eq_one b with rfl | rfl <;> simp only [sg_zero, sg_one] <;> module

end Flip

section PrepOps

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- The ideal operators of a preparation of `q`: `X^m P^Z_m` in the `Z` basis, `Z^m P^X_m` in the
`X` basis. -/
theorem skraus_prep_zero (β h p d : Bool) (q : Q) (m : Bool) :
    skraus β h p d (.prep q) 0 m = if β then
      pmat 0 (Pi.single q (bf m)) * Pauli.measProj (Pauli.X q) (bf m)
      else pmat (Pi.single q (bf m)) 0 * Pauli.measProj (Pauli.Z q) (bf m) := by
  cases β <;>
    simp [skraus, hkraus, faultX_zero, faultZ_zero, pmat_zero_zero, baseH, baseKraus,
      CSSTower.toF_single]

/-- A preparation in the `Z` basis absorbs the flip of its qubit by complementing its cell. -/
theorem skraus_prepZ_mul_xflip (h p d : Bool) (q : Q) (m : Bool) :
    skraus false h p d (.prep q) 0 m * pmat (Pi.single q 1) 0 =
      skraus false h p d (.prep q) 0 (!m) := by
  rw [skraus_prep_zero, skraus_prep_zero]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [Matrix.mul_assoc, measProjZ_mul_xflip, ← Matrix.mul_assoc, pmat_mul_pmat, ← Pi.single_add,
    CSSTower.bf_not]
  simp

/-- A preparation in the `X` basis absorbs the flip of its qubit as the sign `(-1)^m`. -/
theorem skraus_prepX_mul_xflip (h p d : Bool) (q : Q) (m : Bool) :
    skraus true h p d (.prep q) 0 m * pmat (Pi.single q 1) 0 =
      sg (bf m) • skraus true h p d (.prep q) 0 m := by
  rw [skraus_prep_zero]
  simp only [↓reduceIte]
  rw [Matrix.mul_assoc, measProjX_mul_xflip, Matrix.mul_smul]

/-- A preparation in the `Z` basis with the cell `1` annihilates the vectors vanishing off
`q = 0`. -/
theorem skraus_prepZ_true_mulVec (h p d : Bool) (q : Q) {v : (Q → F2) → ℂ}
    (hv : ZeroAt v q) : skraus false h p d (.prep q) 0 true *ᵥ v = 0 := by
  rw [skraus_prep_zero]
  simp only [Bool.false_eq_true, ↓reduceIte, bf_true]
  rw [← mulVec_mulVec, measProj_Z, smul_mulVec, add_mulVec, smul_mulVec, one_mulVec,
    zflip_mulVec_of_zeroAt hv, sg_one]
  simp

/-- A preparation in the `X` basis acts on the vectors vanishing off `q = 0` independently of its
cell. -/
theorem skraus_prepX_mulVec (h p d : Bool) (q : Q) {v : (Q → F2) → ℂ}
    (hv : ZeroAt v q) (m : Bool) :
    skraus true h p d (.prep q) 0 m *ᵥ v = skraus true h p d (.prep q) 0 false *ᵥ v := by
  cases m
  · rfl
  rw [skraus_prep_zero, skraus_prep_zero]
  simp only [↓reduceIte, bf_true, bf_false, Pi.single_zero, pmat_zero_zero, Matrix.one_mul,
    measProj_X, sg_zero, sg_one]
  have hZX : pmat 0 (Pi.single q 1) * pmat (Pi.single q 1) 0 =
      -(pmat (Pi.single q 1) 0 * pmat 0 (Pi.single q (1 : F2))) := by
    rw [pmat_mul_pmat, pmat_mul_pmat]
    simp
  rw [Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, hZX]
  simp only [smul_mulVec, add_mulVec, neg_mulVec, ← mulVec_mulVec, zflip_mulVec_of_zeroAt hv,
    one_mulVec]
  module

end PrepOps

section Gram

variable {L Q : Type} [Fintype L] [DecidableEq L] [Fintype Q] [DecidableEq Q]

/-- **The Gram form of two families of operators** indexed by the registers, applied to the
inputs `x` and `x'`, on the registers with the record `r`. -/
noncomputable def gramS (P : List (L × CSSTower.Op Q))
    (f g : (L → Bool) → Matrix (Q → F2) (Q → F2) ℂ) (x x' : (Q → F2) → ℂ) (r : L → Bool) : ℂ :=
  ∑ s with regRec P s = r, star (f s *ᵥ x) ⬝ᵥ (g s *ᵥ x')

/-- Exchanging the two families of the Gram form conjugates it. -/
theorem gramS_swap (P : List (L × CSSTower.Op Q))
    (f g : (L → Bool) → Matrix (Q → F2) (Q → F2) ℂ) (x x' : (Q → F2) → ℂ) (r : L → Bool) :
    gramS P f g x x' r = star (gramS P g f x' x r) := by
  simp only [gramS, star_sum, dotProduct, Pi.star_apply, star_mul', star_star]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- The complement of the cell `l` of a register. -/
def cellFlip (l : L) : (L → Bool) ≃ (L → Bool) :=
  Function.Involutive.toPerm (fun s => Function.update s l (!s l)) fun s => by simp

omit [Fintype L] [Fintype Q] [DecidableEq Q] in
/-- The complement of the cell `l` changes only the cell `l`. -/
theorem cellFlip_apply (l : L) (s : L → Bool) :
    cellFlip l s = Function.update s l (!s l) := rfl

omit [Fintype L] [Fintype Q] [DecidableEq Q] in
/-- The record of a register does not read the cell of a location that is not a measurement. -/
theorem regRec_cellFlip {P : List (L × CSSTower.Op Q)} {l : L}
    (hl : ∀ x ∈ P, x.1 = l → ∀ a, x.2 ≠ .meas a) (s : L → Bool) :
    regRec P (cellFlip l s) = regRec P s :=
  QHam.regRec_congr fun x hx => by
    by_cases h : x.1 = l
    · exact Or.inl (hl x hx h)
    · exact Or.inr (by rw [cellFlip_apply, Function.update_of_ne h])

/-- **The Gram form is invariant under the complement of the cell of a location that is not a
measurement.** -/
theorem gramS_cellFlip {P : List (L × CSSTower.Op Q)} {l : L}
    (hl : ∀ x ∈ P, x.1 = l → ∀ a, x.2 ≠ .meas a)
    (f g : (L → Bool) → Matrix (Q → F2) (Q → F2) ℂ) (x x' : (Q → F2) → ℂ) (r : L → Bool) :
    gramS P (fun s => f (cellFlip l s)) (fun s => g (cellFlip l s)) x x' r =
      gramS P f g x x' r := by
  unfold gramS
  refine Finset.sum_nbij' (cellFlip l) (cellFlip l) (fun s hs => ?_) (fun s hs => ?_)
    (fun s _ => (cellFlip l).symm_apply_apply s) (fun s _ => (cellFlip l).symm_apply_apply s)
    fun s _ => rfl
  · simpa [regRec_cellFlip hl] using hs
  · simpa [regRec_cellFlip hl] using hs

/-- **The flip of a preparation cell** of a family of operators: the cell `l` is complemented
(`β = false`, a preparation in the `Z` basis) or the operator gets the sign `(-1)^{s_l}`
(`β = true`, the `X` basis). -/
noncomputable def cflip (β : Bool) (l : L) (f : (L → Bool) → Matrix (Q → F2) (Q → F2) ℂ)
    (s : L → Bool) : Matrix (Q → F2) (Q → F2) ℂ :=
  if β then sg (bf (s l)) • f s else f (cellFlip l s)

omit [Fintype L] [Fintype Q] [DecidableEq Q] in
/-- The flip of a preparation cell is an involution. -/
theorem cflip_cflip (β : Bool) (l : L) (f : (L → Bool) → Matrix (Q → F2) (Q → F2) ℂ) :
    cflip β l (cflip β l f) = f := by
  funext s
  cases β
  · simp only [cflip, Bool.false_eq_true, ↓reduceIte]
    exact congrArg f ((cellFlip l).symm_apply_apply s)
  · simp only [cflip, ↓reduceIte, smul_smul, sg_mul_self, one_smul]

/-- The flip of a preparation cell moves from one side of the Gram form to the other. -/
theorem gramS_cflip {P : List (L × CSSTower.Op Q)} {l : L}
    (hl : ∀ x ∈ P, x.1 = l → ∀ a, x.2 ≠ .meas a) (β : Bool)
    (f g : (L → Bool) → Matrix (Q → F2) (Q → F2) ℂ) (x x' : (Q → F2) → ℂ) (r : L → Bool) :
    gramS P (cflip β l f) g x x' r = gramS P f (cflip β l g) x x' r := by
  cases β
  · rw [← gramS_cellFlip hl f]
    simp only [cflip, Bool.false_eq_true, ↓reduceIte]
    congr 1
    funext s
    exact congrArg g ((cellFlip l).symm_apply_apply s).symm
  · unfold gramS
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [cflip, ↓reduceIte, smul_mulVec, star_smul, smul_dotProduct, dotProduct_smul,
      star_sg]

end Gram

variable {Out : Type}

/-- The Gram form of two fault runs of a circuit from clear registers is the Gram form of the
products of their location operators. -/
theorem gramQ_runF (D : STower.Circuit Out) (N N' : D.L → Bool → Matrix (D.Q → F2) (D.Q → F2) ℂ)
    (x x' : (D.Q → F2) → ℂ) (r : D.L → Bool) :
    gramQ (fun p : Cfg D.L D.Q => regRec D.prog p.1) (runF (cfgOf x) D.prog N)
        (runF (cfgOf x') D.prog N') r =
      gramS D.prog (nprod N D.prog) (nprod N' D.prog) x x' r := by
  have h : ∀ (M : D.L → Bool → Matrix (D.Q → F2) (D.Q → F2) ℂ) (z : (D.Q → F2) → ℂ)
      (p : Cfg D.L D.Q), runF (cfgOf z) D.prog M p = (nprod M D.prog p.1 *ᵥ z) p.2 :=
    fun M z p => by
      rw [runF_cfgOf_apply _ z D.prog D.nodup, ite_eq_left fun l hl => absurd (D.complete l) hl]
  simp only [gramQ, gramS, h, dotProduct, Pi.star_apply]
  rw [Finset.sum_filter, Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ => ?_
  split_ifs <;> simp

/-- **Absorbing a bit flip in the Gram form, abstractly.** Let `Tr` be an involution of the
families of operators that moves from one side of the Gram form to the other, and `HF` a
property of fault paths such that: on a fault path with `HF`, the location operators times the
flip `X` of `q` on the right are `Tr` of the location operators; on a fault path without `HF`,
both the location operators times `X` on the right and `Tr` of them are the location operators
of fault runs on the same path; and the Gram form of a run and `Tr` of a run, both on fault paths
with `HF`, vanishes on inputs vanishing off `q = 0`. Then the Gram form of two fault runs times
`X^ε` and `X^{ε'}` on the right is a constant times the Gram form of two fault runs on the same
fault paths. -/
theorem exists_gram_xflip (D : STower.Circuit Out) (q : D.Q) (HF : Finset D.L → Prop)
    (Tr : ((D.L → Bool) → Matrix (D.Q → F2) (D.Q → F2) ℂ) →
      (D.L → Bool) → Matrix (D.Q → F2) (D.Q → F2) ℂ)
    (h1 : ∀ Ψ N, N ∈ Frames D Ψ → HF Ψ →
      (fun s => nprod N D.prog s * pmat (Pi.single q 1) 0) = Tr (nprod N D.prog))
    (h2 : ∀ Ψ N, N ∈ Frames D Ψ → ¬HF Ψ → ∃ N₁ ∈ Frames D Ψ,
      (fun s => nprod N D.prog s * pmat (Pi.single q 1) 0) = nprod N₁ D.prog)
    (h3 : ∀ Ψ N, N ∈ Frames D Ψ → ¬HF Ψ → ∃ N₁ ∈ Frames D Ψ,
      Tr (nprod N D.prog) = nprod N₁ D.prog)
    (h4 : ∀ f g x x' r, gramS D.prog (Tr f) g x x' r = gramS D.prog f (Tr g) x x' r)
    (h5 : ∀ f, Tr (Tr f) = f)
    (h6 : ∀ Ψ Ψ' N N', N ∈ Frames D Ψ → N' ∈ Frames D Ψ' → HF Ψ → HF Ψ' →
      ∀ ψ ψ' : (D.Q → F2) → ℂ, ZeroAt ψ q → ZeroAt ψ' q → ∀ r,
        gramS D.prog (nprod N D.prog) (Tr (nprod N' D.prog)) ψ ψ' r = 0)
    (ε ε' : F2) {Ψ Ψ' : Finset D.L} {N N' : D.L → Bool → Matrix (D.Q → F2) (D.Q → F2) ℂ}
    (hN : N ∈ Frames D Ψ) (hN' : N' ∈ Frames D Ψ') :
    ∃ (c : ℂ) (N₁ N₂ : D.L → Bool → Matrix (D.Q → F2) (D.Q → F2) ℂ),
      N₁ ∈ Frames D Ψ ∧ N₂ ∈ Frames D Ψ' ∧
      ∀ ψ ψ' : (D.Q → F2) → ℂ, ZeroAt ψ q → ZeroAt ψ' q → ∀ r : D.L → Bool,
        gramS D.prog (fun s => nprod N D.prog s * pmat (Pi.single q ε) 0)
            (fun s => nprod N' D.prog s * pmat (Pi.single q ε') 0) ψ ψ' r =
          c * gramS D.prog (nprod N₁ D.prog) (nprod N₂ D.prog) ψ ψ' r := by
  set X : Matrix (D.Q → F2) (D.Q → F2) ℂ := pmat (Pi.single q 1) 0
  have key10 : ∀ (Ψ Ψ' : Finset D.L) (N N' : D.L → Bool → Matrix (D.Q → F2) (D.Q → F2) ℂ),
      N ∈ Frames D Ψ → N' ∈ Frames D Ψ' →
      ∃ (c : ℂ) (N₁ N₂ : D.L → Bool → Matrix (D.Q → F2) (D.Q → F2) ℂ),
        N₁ ∈ Frames D Ψ ∧ N₂ ∈ Frames D Ψ' ∧
        ∀ ψ ψ' : (D.Q → F2) → ℂ, ZeroAt ψ q → ZeroAt ψ' q → ∀ r : D.L → Bool,
          gramS D.prog (fun s => nprod N D.prog s * X) (nprod N' D.prog) ψ ψ' r =
            c * gramS D.prog (nprod N₁ D.prog) (nprod N₂ D.prog) ψ ψ' r := by
    intro Ψ Ψ' N N' hN hN'
    by_cases hF : HF Ψ
    · by_cases hF' : HF Ψ'
      · exact ⟨0, N, N', hN, hN', fun ψ ψ' hψ hψ' r => by
          rw [h1 Ψ N hN hF, h4, h6 Ψ Ψ' N N' hN hN' hF hF' ψ ψ' hψ hψ' r, zero_mul]⟩
      · obtain ⟨N₃, h₃, e⟩ := h3 Ψ' N' hN' hF'
        exact ⟨1, N, N₃, hN, h₃, fun ψ ψ' _ _ r => by rw [h1 Ψ N hN hF, h4, e, one_mul]⟩
    · obtain ⟨N₁, h₁, e⟩ := h2 Ψ N hN hF
      exact ⟨1, N₁, N', h₁, hN', fun ψ ψ' _ _ r => by rw [e, one_mul]⟩
  have key01 : ∀ (Ψ Ψ' : Finset D.L) (N N' : D.L → Bool → Matrix (D.Q → F2) (D.Q → F2) ℂ),
      N ∈ Frames D Ψ → N' ∈ Frames D Ψ' →
      ∃ (c : ℂ) (N₁ N₂ : D.L → Bool → Matrix (D.Q → F2) (D.Q → F2) ℂ),
        N₁ ∈ Frames D Ψ ∧ N₂ ∈ Frames D Ψ' ∧
        ∀ ψ ψ' : (D.Q → F2) → ℂ, ZeroAt ψ q → ZeroAt ψ' q → ∀ r : D.L → Bool,
          gramS D.prog (nprod N D.prog) (fun s => nprod N' D.prog s * X) ψ ψ' r =
            c * gramS D.prog (nprod N₁ D.prog) (nprod N₂ D.prog) ψ ψ' r := by
    intro Ψ Ψ' N N' hN hN'
    obtain ⟨c, N₁, N₂, h₁, h₂, e⟩ := key10 Ψ' Ψ N' N hN' hN
    exact ⟨star c, N₂, N₁, h₂, h₁, fun ψ ψ' hψ hψ' r => by
      rw [gramS_swap, e ψ' ψ hψ' hψ r, star_mul', ← gramS_swap]⟩
  have h0 : pmat (Pi.single q (0 : F2)) (0 : D.Q → F2) = 1 := by
    rw [Pi.single_zero, pmat_zero_zero]
  rcases F2.eq_zero_or_eq_one ε with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one ε' with rfl | rfl <;>
    try simp only [h0, Matrix.mul_one]
  · exact ⟨1, N, N', hN, hN', fun ψ ψ' _ _ r => (one_mul _).symm⟩
  · exact key01 Ψ Ψ' N N' hN hN'
  · exact key10 Ψ Ψ' N N' hN hN'
  · by_cases hF : HF Ψ
    · by_cases hF' : HF Ψ'
      · refine ⟨1, N, N', hN, hN', fun ψ ψ' _ _ r => ?_⟩
        rw [h1 Ψ N hN hF, h1 Ψ' N' hN' hF', h4, h5, one_mul]
      · obtain ⟨N₂, h₂, e⟩ := h2 Ψ' N' hN' hF'
        rw [e]
        exact key10 Ψ Ψ' N N₂ hN h₂
    · obtain ⟨N₁, h₁, e⟩ := h2 Ψ N hN hF
      rw [e]
      exact key01 Ψ Ψ' N₁ N' h₁ hN'

section Circuit

variable (D : STower.Circuit Out)

/-- The operators of a fault run at a location act only on the qubits of the location. -/
theorem isLocalMat_of_mem_frames {Ψ : Finset D.L}
    {N : D.L → Bool → Matrix (D.Q → F2) (D.Q → F2) ℂ} (hN : N ∈ Frames D Ψ)
    {x : D.L × CSSTower.Op D.Q} (hx : x ∈ D.prog) (b : Bool) :
    IsLocalMat (opSupp x.2) (N x.1 b) := by
  by_cases h : x.1 ∈ Ψ
  · exact (hN x hx).2 h b
  · rw [(hN x hx).1 h]
    exact isLocalMat_skraus _ _ _ _ _ _

/-- Replacing the operators of a fault run at a location of its fault path by operators acting
on the qubits of the location gives a fault run. -/
theorem update_mem_frames {Ψ : Finset D.L} {N : D.L → Bool → Matrix (D.Q → F2) (D.Q → F2) ℂ}
    (hN : N ∈ Frames D Ψ) {y : D.L × CSSTower.Op D.Q} (hy : y ∈ D.prog) (hyΨ : y.1 ∈ Ψ)
    {F : Bool → Matrix (D.Q → F2) (D.Q → F2) ℂ} (hF : ∀ b, IsLocalMat (opSupp y.2) (F b)) :
    Function.update N y.1 F ∈ Frames D Ψ := by
  intro x hx
  by_cases h : x.1 = y.1
  · have e : x.2 = y.2 := by rw [← opOf_eq' D hx, ← opOf_eq' D hy, h]
    refine ⟨fun h' => absurd (h ▸ hyΨ) h', fun _ b => ?_⟩
    rw [h, Function.update_self, e]
    exact hF b
  · rw [Function.update_of_ne h]
    exact hN x hx

/-- The ideal operators of a plain wait: the identity at the cell `0`, zero at the cell `1`. -/
theorem idealK_plain {x : D.L × CSSTower.Op D.Q} {a : D.Q} (hx : x.2 = .wait a)
    (hg : D.gates x.1 = false) : idealK D x = fun c => if c then 0 else 1 := by
  obtain ⟨hh, hp⟩ := Bool.or_eq_false_iff.mp hg
  funext c
  obtain ⟨l, op⟩ := x
  simp only at hx hh hp
  subst hx
  simp [idealK, skraus, hkraus, baseH, baseKraus, hh, hp, faultX_zero, faultZ_zero,
    pmat_zero_zero]

/-- **The flip of `q` commutes with the operators of a location** that does not act on `q`, or
that is a plain wait on `q` outside the fault path. -/
theorem commute_xflip {Ψ : Finset D.L} {N : D.L → Bool → Matrix (D.Q → F2) (D.Q → F2) ℂ}
    (hN : N ∈ Frames D Ψ) {q : D.Q} {y : D.L × CSSTower.Op D.Q} (hy : y ∈ D.prog)
    (hw : q ∈ opSupp y.2 → y.2 = .wait q ∧ D.gates y.1 = false)
    (hΨ : q ∈ opSupp y.2 → y.1 ∉ Ψ) (b : Bool) :
    Commute (pmat (Pi.single q 1) 0) (N y.1 b) := by
  by_cases hq : q ∈ opSupp y.2
  · rw [(hN y hy).1 (hΨ hq), idealK_plain D (hw hq).1 (hw hq).2]
    cases b
    · exact Commute.one_right _
    · exact Commute.zero_right _
  · exact (isLocalMat_xflip q).commute (isLocalMat_of_mem_frames D hN hy b)
      (Finset.disjoint_singleton_left.mpr hq)

/-- The operators of a location that does not act on `q`, or that is a plain wait on `q`
outside the fault path, preserve the vectors vanishing off `q = 0`. -/
theorem zeroAt_frames_mulVec {Ψ : Finset D.L}
    {N : D.L → Bool → Matrix (D.Q → F2) (D.Q → F2) ℂ} (hN : N ∈ Frames D Ψ) {q : D.Q}
    {y : D.L × CSSTower.Op D.Q} (hy : y ∈ D.prog)
    (hw : q ∈ opSupp y.2 → y.2 = .wait q ∧ D.gates y.1 = false)
    (hΨ : q ∈ opSupp y.2 → y.1 ∉ Ψ) (b : Bool) {v : (D.Q → F2) → ℂ} (hv : ZeroAt v q) :
    ZeroAt (N y.1 b *ᵥ v) q := by
  by_cases hq : q ∈ opSupp y.2
  · rw [(hN y hy).1 (hΨ hq), idealK_plain D (hw hq).1 (hw hq).2]
    cases b
    · simpa using hv
    · intro τ _
      simp
  · exact zeroAt_mulVec_of_isLocalMat (isLocalMat_of_mem_frames D hN hy b) hq hv

/-- **The first location of the fault path on `q` before its preparation absorbs a flip of `q`
on the right.** -/
theorem exists_absorb_right {A R : List (D.L × CSSTower.Op D.Q)} (hP : D.prog = A ++ R) {q : D.Q}
    (hA : ∀ y ∈ A, q ∈ opSupp y.2 → y.2 = .wait q ∧ D.gates y.1 = false) {Ψ : Finset D.L}
    {N : D.L → Bool → Matrix (D.Q → F2) (D.Q → F2) ℂ} (hN : N ∈ Frames D Ψ)
    (hex : ∃ y ∈ A, q ∈ opSupp y.2 ∧ y.1 ∈ Ψ) :
    ∃ N₁ ∈ Frames D Ψ,
      (fun s => nprod N D.prog s * pmat (Pi.single q 1) 0) = nprod N₁ D.prog := by
  obtain ⟨A₁, y, A₂, hA12, ⟨hqy, hyΨ⟩, hfirst⟩ := exists_split_first _ hex
  have hP' : D.prog = A₁ ++ y :: (A₂ ++ R) := by rw [hP, hA12]; simp
  have hy : y ∈ D.prog := by rw [hP']; simp
  have hmem : ∀ z ∈ A₁, z ∈ A := fun z hz => by rw [hA12]; simp [hz]
  have hnd := D.nodup
  rw [hP'] at hnd
  refine ⟨_, update_mem_frames D hN hy hyΨ fun b => (isLocalMat_of_mem_frames D hN hy b).mul
    ((isLocalMat_xflip q).mono (Finset.singleton_subset_iff.mpr hqy)), ?_⟩
  funext s
  rw [hP']
  exact nprod_mul_eq_update N _ (fst_not_mem_of_nodup hnd) (fun z hz => commute_xflip D hN
    (by rw [hP]; simp [hmem z hz]) (hA z (hmem z hz))
    (fun hqz hzΨ => hfirst z hz ⟨hqz, hzΨ⟩)) s

/-- **The last location of the fault path on `q` before its preparation absorbs a flip of `q`
on the left.** -/
theorem exists_absorb_left {A R : List (D.L × CSSTower.Op D.Q)} (hP : D.prog = A ++ R) {q : D.Q}
    (hA : ∀ y ∈ A, q ∈ opSupp y.2 → y.2 = .wait q ∧ D.gates y.1 = false) {Ψ : Finset D.L}
    {N : D.L → Bool → Matrix (D.Q → F2) (D.Q → F2) ℂ} (hN : N ∈ Frames D Ψ)
    (hex : ∃ y ∈ A, q ∈ opSupp y.2 ∧ y.1 ∈ Ψ) :
    ∃ N₁ ∈ Frames D Ψ, (∀ x ∈ R, N₁ x.1 = N x.1) ∧
      ∀ s, pmat (Pi.single q 1) 0 * nprod N A s = nprod N₁ A s := by
  obtain ⟨A₁, y, A₂, hA12, ⟨hqy, hyΨ⟩, hlast⟩ := exists_split_last _ hex
  have hP' : D.prog = A₁ ++ y :: (A₂ ++ R) := by rw [hP, hA12]; simp
  have hy : y ∈ D.prog := by rw [hP']; simp
  have hmem : ∀ z ∈ A₂, z ∈ A := fun z hz => by rw [hA12]; simp [hz]
  have hnd := D.nodup
  rw [hP'] at hnd
  have hny := fst_not_mem_of_nodup hnd
  refine ⟨_, update_mem_frames D hN hy hyΨ fun b => ((isLocalMat_xflip q).mono
    (Finset.singleton_subset_iff.mpr hqy)).mul (isLocalMat_of_mem_frames D hN hy b),
    fun x hx => Function.update_of_ne (fun e : x.1 = y.1 => hny (by
      rw [← e]; exact List.mem_map_of_mem (by simp [hx]))) _ _, fun s => ?_⟩
  rw [hA12]
  exact mul_nprod_eq_update N _ (fun h => hny (by simp at h ⊢; tauto)) (fun z hz =>
    commute_xflip D hN (by rw [hP]; simp [hmem z hz]) (hA z (hmem z hz))
    (fun hqz hzΨ => hlast z hz ⟨hqz, hzΨ⟩)) s

end Circuit


/-! ### A qubit with a preparation -/

/-- **The head of a qubit `q` with a preparation**: the program is `A`, then the first
preparation `lp` of `q`, then `B`; the locations of `A` acting on `q` are plain waits. -/
structure PrepHead (D : STower.Circuit Out) (q : D.Q) where
  /-- The locations before the first preparation of `q`. -/
  A : List (D.L × CSSTower.Op D.Q)
  /-- The locations after the first preparation of `q`. -/
  B : List (D.L × CSSTower.Op D.Q)
  /-- The label of the first preparation of `q`. -/
  lp : D.L
  /-- The program around the first preparation of `q`. -/
  split : D.prog = A ++ (lp, .prep q) :: B
  /-- The locations before the first preparation of `q` that act on `q` are plain waits. -/
  head : ∀ y ∈ A, q ∈ opSupp y.2 → y.2 = .wait q ∧ D.gates y.1 = false

namespace PrepHead

variable {D : STower.Circuit Out} {q : D.Q} (H : PrepHead D q)

/-- A fault path is *ideal on the head* of `q` if it contains no location of `A` on `q` and not
the preparation. -/
def Ideal (Ψ : Finset D.L) : Prop :=
  (∀ y ∈ H.A, q ∈ opSupp y.2 → y.1 ∉ Ψ) ∧ H.lp ∉ Ψ

/-- The first preparation of `q` is a location of the program. -/
theorem prep_mem : (H.lp, CSSTower.Op.prep q) ∈ D.prog := by
  rw [H.split]
  simp

/-- The locations before the first preparation of `q` are locations of the program. -/
theorem mem_of_A {y : D.L × CSSTower.Op D.Q} (hy : y ∈ H.A) : y ∈ D.prog := by
  rw [H.split]
  simp [hy]

/-- The label of the first preparation of `q` is the label of no other location. -/
theorem lp_not_mem : H.lp ∉ (H.A ++ H.B).map Prod.fst := by
  have h := D.nodup
  rw [H.split] at h
  exact fst_not_mem_of_nodup h

/-- The preparation is the only location with its label, and it is not a measurement. -/
theorem not_meas : ∀ x ∈ D.prog, x.1 = H.lp → ∀ a, x.2 ≠ .meas a := by
  intro x hx e a
  rw [← opOf_eq' D hx, e, opOf_eq' D H.prep_mem]
  simp

/-- The product of the location operators around the preparation. -/
theorem nprod_split (N : D.L → Bool → Matrix (D.Q → F2) (D.Q → F2) ℂ) (s : D.L → Bool) :
    nprod N D.prog s = nprod N H.B s * N H.lp (s H.lp) * nprod N H.A s := by
  rw [H.split, nprod_append, nprod_cons]

/-- The product of the location operators on the register with the preparation cell
complemented. -/
theorem nprod_cellFlip (N : D.L → Bool → Matrix (D.Q → F2) (D.Q → F2) ℂ) (s : D.L → Bool) :
    nprod N D.prog (cellFlip H.lp s) = nprod N H.B s * N H.lp (!s H.lp) * nprod N H.A s := by
  have hl := H.lp_not_mem
  simp only [List.map_append, List.mem_append, not_or] at hl
  rw [H.nprod_split, cellFlip_apply, nprod_update N hl.1, nprod_update N hl.2,
    Function.update_self]

/-- The operators of a fault run at the preparation, outside its fault path. -/
theorem idealK_eq {Ψ : Finset D.L} {N : D.L → Bool → Matrix (D.Q → F2) (D.Q → F2) ℂ}
    (hN : N ∈ Frames D Ψ) (hlp : H.lp ∉ Ψ) (m : Bool) :
    N H.lp m = skraus (D.basis H.lp) (D.had H.lp) (D.ph H.lp) (D.dg H.lp) (.prep q) 0 m :=
  congrFun ((hN _ H.prep_mem).1 hlp) m

/-- **The flip of the preparation cell of an ideal preparation** inserts the flip of `q` just
before the preparation. -/
theorem cflip_eq {Ψ : Finset D.L} {N : D.L → Bool → Matrix (D.Q → F2) (D.Q → F2) ℂ}
    (hN : N ∈ Frames D Ψ) (hlp : H.lp ∉ Ψ) (s : D.L → Bool) :
    cflip (D.basis H.lp) H.lp (nprod N D.prog) s =
      nprod N H.B s * (N H.lp (s H.lp) * pmat (Pi.single q 1) 0) * nprod N H.A s := by
  have hK := H.idealK_eq hN hlp
  unfold cflip
  cases hβ : D.basis H.lp
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [H.nprod_cellFlip, hK, hK, hβ, skraus_prepZ_mul_xflip]
  · simp only [↓reduceIte]
    rw [H.nprod_split, hK, hβ, skraus_prepX_mul_xflip, Matrix.mul_smul, Matrix.smul_mul]

/-- On a fault path ideal on the head, the location operators times the flip of `q` on the right
are the flip of the preparation cell of the location operators. -/
theorem mul_xflip {Ψ : Finset D.L} {N : D.L → Bool → Matrix (D.Q → F2) (D.Q → F2) ℂ}
    (hN : N ∈ Frames D Ψ) (hF : H.Ideal Ψ) :
    (fun s => nprod N D.prog s * pmat (Pi.single q 1) 0) =
      cflip (D.basis H.lp) H.lp (nprod N D.prog) := by
  funext s
  have hc : Commute (pmat (Pi.single q 1) 0) (nprod N H.A s) := commute_nprod (fun z hz t =>
    commute_xflip D hN (H.mem_of_A hz) (H.head z hz) (hF.1 z hz) t) s
  rw [H.cflip_eq hN hF.2, H.nprod_split]
  simp only [Matrix.mul_assoc, hc.eq]

/-- On a fault path not ideal on the head, the location operators times the flip of `q` on the
right are those of a fault run on the same path: the flip is absorbed in the first location of
the fault path on `q`, up to the preparation. -/
theorem exists_mul_xflip {Ψ : Finset D.L} {N : D.L → Bool → Matrix (D.Q → F2) (D.Q → F2) ℂ}
    (hN : N ∈ Frames D Ψ) (hF : ¬H.Ideal Ψ) :
    ∃ N₁ ∈ Frames D Ψ,
      (fun s => nprod N D.prog s * pmat (Pi.single q 1) 0) = nprod N₁ D.prog := by
  by_cases hex : ∃ y ∈ H.A, q ∈ opSupp y.2 ∧ y.1 ∈ Ψ
  · exact exists_absorb_right D H.split H.head hN hex
  · push Not at hex
    have hlp : H.lp ∈ Ψ := by
      by_contra h
      exact hF ⟨hex, h⟩
    have hm := H.prep_mem
    refine ⟨_, update_mem_frames D hN hm hlp fun b =>
      (isLocalMat_of_mem_frames D hN hm b).mul (isLocalMat_xflip q), ?_⟩
    funext s
    rw [H.split]
    exact nprod_mul_eq_update N _ H.lp_not_mem (fun z hz t =>
      commute_xflip D hN (H.mem_of_A hz) (H.head z hz) (hex z hz) t) s

/-- On a fault path not ideal on the head, the flip of the preparation cell is absorbed in the
preparation or in the last faulty location before it. -/
theorem exists_cflip {Ψ : Finset D.L} {N : D.L → Bool → Matrix (D.Q → F2) (D.Q → F2) ℂ}
    (hN : N ∈ Frames D Ψ) (hF : ¬H.Ideal Ψ) :
    ∃ N₁ ∈ Frames D Ψ, cflip (D.basis H.lp) H.lp (nprod N D.prog) = nprod N₁ D.prog := by
  have hl := H.lp_not_mem
  simp only [List.map_append, List.mem_append, not_or] at hl
  by_cases hlp : H.lp ∈ Ψ
  · have hm := H.prep_mem
    cases hβ : D.basis H.lp
    · refine ⟨Function.update N H.lp fun b => N H.lp (!b),
        update_mem_frames D hN hm hlp fun b => isLocalMat_of_mem_frames D hN hm _,
        funext fun s => ?_⟩
      simp only [cflip, Bool.false_eq_true, ↓reduceIte]
      rw [H.nprod_cellFlip, H.nprod_split, nprod_update_loc _ hl.1, nprod_update_loc _ hl.2,
        Function.update_self]
    · refine ⟨Function.update N H.lp fun b => sg (bf b) • N H.lp b,
        update_mem_frames D hN hm hlp fun b => (isLocalMat_of_mem_frames D hN hm b).smul _,
        funext fun s => ?_⟩
      simp only [cflip, ↓reduceIte]
      rw [H.nprod_split, H.nprod_split, nprod_update_loc _ hl.1, nprod_update_loc _ hl.2,
        Function.update_self, Matrix.mul_smul, Matrix.smul_mul]
  · have hex : ∃ y ∈ H.A, q ∈ opSupp y.2 ∧ y.1 ∈ Ψ := by
      by_contra h
      push Not at h
      exact hF ⟨h, hlp⟩
    obtain ⟨N₁, h₁, hR, hAeq⟩ := exists_absorb_left D H.split H.head hN hex
    refine ⟨N₁, h₁, funext fun s => ?_⟩
    rw [H.cflip_eq hN hlp, H.nprod_split N₁, ← hAeq,
      nprod_congr (fun x hx => (hR x (List.mem_cons_of_mem _ hx)).symm),
      hR _ List.mem_cons_self]
    simp only [Matrix.mul_assoc]

/-- On a fault path ideal on the head, the operators of `A` preserve the vectors vanishing off
`q = 0`. -/
theorem zeroAt_A {Ψ : Finset D.L} {N : D.L → Bool → Matrix (D.Q → F2) (D.Q → F2) ℂ}
    (hN : N ∈ Frames D Ψ) (hF : H.Ideal Ψ) (s : D.L → Bool) {ψ : (D.Q → F2) → ℂ}
    (hψ : ZeroAt ψ q) : ZeroAt (nprod N H.A s *ᵥ ψ) q :=
  zeroAt_nprod_mulVec (fun x hx t _ hv => zeroAt_frames_mulVec D hN (H.mem_of_A hx)
    (H.head x hx) (hF.1 x hx) t hv) s hψ

/-- **Two runs ideal on the head**: the Gram form of a run and the flip of the preparation cell
of another vanishes on inputs vanishing off `q = 0`. -/
theorem gram_zero {Ψ Ψ' : Finset D.L} {N N' : D.L → Bool → Matrix (D.Q → F2) (D.Q → F2) ℂ}
    (hN : N ∈ Frames D Ψ) (hN' : N' ∈ Frames D Ψ') (hF : H.Ideal Ψ) (hF' : H.Ideal Ψ')
    {ψ ψ' : (D.Q → F2) → ℂ} (hψ : ZeroAt ψ q) (hψ' : ZeroAt ψ' q) (r : D.L → Bool) :
    gramS D.prog (nprod N D.prog) (cflip (D.basis H.lp) H.lp (nprod N' D.prog)) ψ ψ' r = 0 := by
  cases hβ : D.basis H.lp
  · have hz : ∀ {Ψ : Finset D.L} {N : D.L → Bool → Matrix (D.Q → F2) (D.Q → F2) ℂ},
        N ∈ Frames D Ψ → H.Ideal Ψ → ∀ ψ : (D.Q → F2) → ℂ, ZeroAt ψ q → ∀ s : D.L → Bool,
        s H.lp = true → nprod N D.prog s *ᵥ ψ = 0 := by
      intro Ψ N hN hF ψ hψ s hs
      rw [H.nprod_split]
      simp only [← mulVec_mulVec]
      rw [hs, H.idealK_eq hN hF.2, hβ, skraus_prepZ_true_mulVec _ _ _ _ (H.zeroAt_A hN hF s hψ),
        mulVec_zero]
    refine Finset.sum_eq_zero fun s _ => ?_
    simp only [cflip, Bool.false_eq_true, ↓reduceIte]
    cases hs : s H.lp
    · rw [hz hN' hF' ψ' hψ' (cellFlip H.lp s) (by simp [cellFlip_apply, hs]), dotProduct_zero]
    · rw [hz hN hF ψ hψ s hs, star_zero, zero_dotProduct]
  · have hx : ∀ {Ψ : Finset D.L} {N : D.L → Bool → Matrix (D.Q → F2) (D.Q → F2) ℂ},
        N ∈ Frames D Ψ → H.Ideal Ψ → ∀ ψ : (D.Q → F2) → ℂ, ZeroAt ψ q → ∀ s : D.L → Bool,
        nprod N D.prog (cellFlip H.lp s) *ᵥ ψ = nprod N D.prog s *ᵥ ψ := by
      intro Ψ N hN hF ψ hψ s
      rw [H.nprod_cellFlip, H.nprod_split]
      simp only [← mulVec_mulVec]
      rw [H.idealK_eq hN hF.2, H.idealK_eq hN hF.2, hβ,
        skraus_prepX_mulVec _ _ _ _ (H.zeroAt_A hN hF s hψ) (!s H.lp),
        skraus_prepX_mulVec _ _ _ _ (H.zeroAt_A hN hF s hψ) (s H.lp)]
    have e := gramS_cellFlip H.not_meas (nprod N D.prog) (cflip true H.lp (nprod N' D.prog))
      ψ ψ' r
    refine self_eq_neg.mp (e.symm.trans ?_)
    unfold gramS
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [cflip, ↓reduceIte, smul_mulVec]
    rw [hx hN hF ψ hψ, hx hN' hF' ψ' hψ']
    simp only [cellFlip_apply, Function.update_self, CSSTower.bf_not, sg_add, sg_one,
      dotProduct_smul, smul_eq_mul]
    ring

end PrepHead

/-! ### A qubit without preparation -/

section NoPrep

variable (D : STower.Circuit Out) {q : D.Q}

/-- The flip of `q` moves from one side of a Gram form to the other. -/
theorem gramS_xflip (f g : (D.L → Bool) → Matrix (D.Q → F2) (D.Q → F2) ℂ)
    (x x' : (D.Q → F2) → ℂ) (r : D.L → Bool) :
    gramS D.prog (fun s => pmat (Pi.single q 1) 0 * f s) g x x' r =
      gramS D.prog f (fun s => pmat (Pi.single q 1) 0 * g s) x x' r := by
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec, star_mulVec, ← dotProduct_mulVec,
    pmat_single_conjTranspose]

end NoPrep


/-- **A bit flip of an unprepared qubit of the inputs is absorbed in the Gram form.** Let the
locations of `D` act on prepared qubits, `S` being prepared initially, and let `q ∉ S`. For two
fault runs of `D` on the fault paths `Ψ`, `Ψ'` and flips `ε`, `ε'` of `q`, there are a constant
`c` and fault runs on the same fault paths such that, for all inputs `ψ`, `ψ'` that are `|0⟩`
on `q`, the Gram form on the records of the runs from `ψ` and `ψ'` flipped at `q` is `c` times
the Gram form of the new runs from `ψ` and `ψ'`. -/
theorem exists_gram_shift_single (D : STower.Circuit Out) {S : Set D.Q}
    (hD : PrepFirstH D.gates S D.prog) {q : D.Q} (hq : q ∉ S) (ε ε' : F2)
    {Ψ Ψ' : Finset D.L} {N N' : D.L → Bool → Matrix (D.Q → F2) (D.Q → F2) ℂ}
    (hN : N ∈ Frames D Ψ) (hN' : N' ∈ Frames D Ψ') :
    ∃ (c : ℂ) (N₁ N₂ : D.L → Bool → Matrix (D.Q → F2) (D.Q → F2) ℂ),
      N₁ ∈ Frames D Ψ ∧ N₂ ∈ Frames D Ψ' ∧
      ∀ ψ ψ' : (D.Q → F2) → ℂ, ZeroAt ψ q → ZeroAt ψ' q → ∀ r : D.L → Bool,
        gramQ (fun p : Cfg D.L D.Q => regRec D.prog p.1)
            (runF (cfgOf fun y => ψ (y + Pi.single q ε)) D.prog N)
            (runF (cfgOf fun y => ψ' (y + Pi.single q ε')) D.prog N') r =
          c * gramQ (fun p : Cfg D.L D.Q => regRec D.prog p.1)
            (runF (cfgOf ψ) D.prog N₁) (runF (cfgOf ψ') D.prog N₂) r := by
  have hshift : ∀ (ψ : (D.Q → F2) → ℂ) (e : F2),
      (fun y => ψ (y + Pi.single q e)) = pmat (Pi.single q e) 0 *ᵥ ψ := fun ψ e => by
    funext y
    rw [pmat_mulVec_apply]
    simp
  suffices h : ∃ (c : ℂ) (N₁ N₂ : D.L → Bool → Matrix (D.Q → F2) (D.Q → F2) ℂ),
      N₁ ∈ Frames D Ψ ∧ N₂ ∈ Frames D Ψ' ∧
      ∀ ψ ψ' : (D.Q → F2) → ℂ, ZeroAt ψ q → ZeroAt ψ' q → ∀ r : D.L → Bool,
        gramS D.prog (fun s => nprod N D.prog s * pmat (Pi.single q ε) 0)
            (fun s => nprod N' D.prog s * pmat (Pi.single q ε') 0) ψ ψ' r =
          c * gramS D.prog (nprod N₁ D.prog) (nprod N₂ D.prog) ψ ψ' r by
    obtain ⟨c, N₁, N₂, h₁, h₂, h₃⟩ := h
    refine ⟨c, N₁, N₂, h₁, h₂, fun ψ ψ' hψ hψ' r => ?_⟩
    rw [gramQ_runF, gramQ_runF, hshift, hshift, ← h₃ ψ ψ' hψ hψ' r]
    simp only [gramS, mulVec_mulVec]
  by_cases hex : ∃ y ∈ D.prog, y.2 = .prep q
  · obtain ⟨A, ⟨lp, op⟩, B, hP, hx, hfirst⟩ := exists_split_first _ hex
    simp only at hx
    subst hx
    have hD' : PrepFirstH D.gates S (A ++ (lp, .prep q) :: B) := hP ▸ hD
    let H : PrepHead D q := ⟨A, B, lp, hP, PrepFirstH.head hq hD' hfirst⟩
    exact exists_gram_xflip D q H.Ideal (cflip (D.basis H.lp) H.lp)
      (fun _ _ hN hF => H.mul_xflip hN hF) (fun _ _ hN hF => H.exists_mul_xflip hN hF)
      (fun _ _ hN hF => H.exists_cflip hN hF)
      (fun f g x x' r => gramS_cflip H.not_meas _ f g x x' r) (cflip_cflip _ _)
      (fun _ _ _ _ hN hN' hF hF' _ _ hψ hψ' r => H.gram_zero hN hN' hF hF' hψ hψ' r)
      ε ε' hN hN'
  · push Not at hex
    have hP : D.prog = D.prog ++ [] := (List.append_nil _).symm
    have hA := PrepFirstH.head (R := []) hq (by rw [List.append_nil]; exact hD) hex
    have hz : ∀ {Ψ : Finset D.L} {N : D.L → Bool → Matrix (D.Q → F2) (D.Q → F2) ℂ},
        N ∈ Frames D Ψ → (∀ y ∈ D.prog, q ∈ opSupp y.2 → y.1 ∉ Ψ) → ∀ s ψ, ZeroAt ψ q →
        ZeroAt (nprod N D.prog s *ᵥ ψ) q := fun hN hF s _ hψ =>
      zeroAt_nprod_mulVec (fun x hx t _ hv => zeroAt_frames_mulVec D hN hx (hA x hx) (hF x hx) t
        hv) s hψ
    exact exists_gram_xflip D q (fun Ψ => ∀ y ∈ D.prog, q ∈ opSupp y.2 → y.1 ∉ Ψ)
      (fun f s => pmat (Pi.single q 1) 0 * f s)
      (fun _ _ hN hF => funext fun s => (commute_nprod (fun z hz t =>
        commute_xflip D hN hz (hA z hz) (hF z hz) t) s).eq.symm)
      (fun _ _ hN hF => exists_absorb_right D hP hA hN (by push Not at hF; exact hF))
      (fun _ _ hN hF => by
        obtain ⟨N₁, h₁, -, e⟩ := exists_absorb_left D hP hA hN (by push Not at hF; exact hF)
        exact ⟨N₁, h₁, funext e⟩)
      (gramS_xflip D)
      (fun f => funext fun s => by rw [← Matrix.mul_assoc, pmatX_mul_self, Matrix.one_mul])
      (fun _ _ _ _ hN hN' hF hF' ψ ψ' hψ hψ' r => Finset.sum_eq_zero fun s _ => by
        rw [← mulVec_mulVec]
        exact dotProduct_xflip_of_zeroAt (hz hN hF s ψ hψ) (hz hN' hF' s ψ' hψ'))
      ε ε' hN hN'

/-- **Bit flips of unprepared qubits of the inputs are absorbed in the Gram form.** As
`QHam.exists_gram_shift_single`, for flips `a`, `a'` of several qubits outside `S` and inputs
that are `|0⟩` on the flipped qubits. -/
theorem exists_gram_shift (D : STower.Circuit Out) {S : Set D.Q}
    (hD : PrepFirstH D.gates S D.prog) (a a' : D.Q → F2)
    (ha : ∀ q, a q ≠ 0 ∨ a' q ≠ 0 → q ∉ S)
    {Ψ Ψ' : Finset D.L} {N N' : D.L → Bool → Matrix (D.Q → F2) (D.Q → F2) ℂ}
    (hN : N ∈ Frames D Ψ) (hN' : N' ∈ Frames D Ψ') :
    ∃ (c : ℂ) (N₁ N₂ : D.L → Bool → Matrix (D.Q → F2) (D.Q → F2) ℂ),
      N₁ ∈ Frames D Ψ ∧ N₂ ∈ Frames D Ψ' ∧
      ∀ ψ ψ' : (D.Q → F2) → ℂ, (∀ q, a q ≠ 0 ∨ a' q ≠ 0 → ZeroAt ψ q ∧ ZeroAt ψ' q) →
        ∀ r : D.L → Bool,
        gramQ (fun p : Cfg D.L D.Q => regRec D.prog p.1)
            (runF (cfgOf fun y => ψ (y + a)) D.prog N)
            (runF (cfgOf fun y => ψ' (y + a')) D.prog N') r =
          c * gramQ (fun p : Cfg D.L D.Q => regRec D.prog p.1)
            (runF (cfgOf ψ) D.prog N₁) (runF (cfgOf ψ') D.prog N₂) r := by
  classical
  suffices key : ∀ (s : Finset D.Q) (a a' : D.Q → F2), (∀ q, a q ≠ 0 ∨ a' q ≠ 0 → q ∈ s) →
      (∀ q ∈ s, q ∉ S) → ∀ N N' : D.L → Bool → Matrix (D.Q → F2) (D.Q → F2) ℂ,
      N ∈ Frames D Ψ → N' ∈ Frames D Ψ' →
      ∃ (c : ℂ) (N₁ N₂ : D.L → Bool → Matrix (D.Q → F2) (D.Q → F2) ℂ),
        N₁ ∈ Frames D Ψ ∧ N₂ ∈ Frames D Ψ' ∧
        ∀ ψ ψ' : (D.Q → F2) → ℂ, (∀ q ∈ s, ZeroAt ψ q ∧ ZeroAt ψ' q) → ∀ r : D.L → Bool,
          gramQ (fun p : Cfg D.L D.Q => regRec D.prog p.1)
              (runF (cfgOf fun y => ψ (y + a)) D.prog N)
              (runF (cfgOf fun y => ψ' (y + a')) D.prog N') r =
            c * gramQ (fun p : Cfg D.L D.Q => regRec D.prog p.1)
              (runF (cfgOf ψ) D.prog N₁) (runF (cfgOf ψ') D.prog N₂) r by
    obtain ⟨c, N₁, N₂, h1, h2, h3⟩ := key (univ.filter fun q => a q ≠ 0 ∨ a' q ≠ 0) a a'
      (fun q hq => mem_filter.mpr ⟨mem_univ q, hq⟩) (fun q hq => ha q (mem_filter.mp hq).2)
      N N' hN hN'
    exact ⟨c, N₁, N₂, h1, h2, fun ψ ψ' hψ r =>
      h3 ψ ψ' (fun q hq => hψ q (mem_filter.mp hq).2) r⟩
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro a a' hs _ N N' hN hN'
    have e : a = 0 := funext fun q => by
      by_contra h
      exact absurd (hs q (Or.inl h)) (notMem_empty q)
    have e' : a' = 0 := funext fun q => by
      by_contra h
      exact absurd (hs q (Or.inr h)) (notMem_empty q)
    subst e e'
    exact ⟨1, N, N', hN, hN', fun ψ ψ' _ r => by simp⟩
  | insert q s hq ih =>
    intro a a' hs hS N N' hN hN'
    obtain ⟨c₁, N₁, N₂, h1, h2, h3⟩ := exists_gram_shift_single D hD
      (hS q (mem_insert_self q s)) (a q) (a' q) hN hN'
    have hb : ∀ x : D.Q → F2, ∀ t, Function.update x q 0 t ≠ 0 → x t ≠ 0 ∧ t ≠ q := by
      intro x t ht
      by_cases htq : t = q
      · rw [htq, Function.update_self] at ht
        exact absurd rfl ht
      · rw [Function.update_of_ne htq] at ht
        exact ⟨ht, htq⟩
    obtain ⟨c₂, N₃, N₄, h4, h5, h6⟩ := ih (Function.update a q 0) (Function.update a' q 0)
      (fun t ht => by
        rcases ht with ht | ht
        · exact (mem_insert.mp (hs t (Or.inl (hb a t ht).1))).resolve_left (hb a t ht).2
        · exact (mem_insert.mp (hs t (Or.inr (hb a' t ht).1))).resolve_left (hb a' t ht).2)
      (fun t ht => hS t (mem_insert_of_mem ht)) N₁ N₂ h1 h2
    refine ⟨c₁ * c₂, N₃, N₄, h4, h5, fun ψ ψ' hψ r => ?_⟩
    have hsplit : ∀ x : D.Q → F2, ∀ y : D.Q → F2,
        y + x = y + Pi.single q (x q) + Function.update x q 0 := by
      intro x y
      funext t
      by_cases htq : t = q
      · subst htq
        simp
      · simp [Pi.single_eq_of_ne htq, Function.update_of_ne htq]
    have hz : ∀ (χ : (D.Q → F2) → ℂ) (x : D.Q → F2), ZeroAt χ q →
        ZeroAt (fun y => χ (y + Function.update x q 0)) q := by
      intro χ x hχ τ hτ
      exact hχ _ (by simpa using hτ)
    have e1 : (fun y => ψ (y + a)) = fun y =>
        (fun y => ψ (y + Function.update a q 0)) (y + Pi.single q (a q)) :=
      funext fun y => congrArg ψ (hsplit a y)
    have e2 : (fun y => ψ' (y + a')) = fun y =>
        (fun y => ψ' (y + Function.update a' q 0)) (y + Pi.single q (a' q)) :=
      funext fun y => congrArg ψ' (hsplit a' y)
    rw [e1, e2, h3 _ _ (hz ψ a (hψ q (mem_insert_self q s)).1)
      (hz ψ' a' (hψ q (mem_insert_self q s)).2) r,
      h6 ψ ψ' (fun t ht => hψ t (mem_insert_of_mem ht)) r, mul_assoc]

end QHam
