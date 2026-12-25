/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.AdaptiveBorn
import FTQCLean.FT.Tower.AGP.Step

/-!
# The Born rule of circuits with classical control

A program of `AGP.AStep` has, besides its locations, steps that exchange two wires or apply a
Pauli correction, chosen by the record. In the Born semantics these steps are unitary matrices
`um ρ x` that depend on the record `ρ`, between the Kraus operators of the locations
(`AGP.akprod`). As in the run `AGP.arun`, which starts from the zero record, a step reads the
record of the locations before it and `0` on the other labels (`AGP.mask`). So the control is
causal by definition, and the Born probabilities of the records sum to one
(`AGP.sum_arecDist`), for every program in which distinct locations have distinct labels.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 2.3 (the Born rule); P. Aliferis, D. Gottesman, J. Preskill,
arXiv:quant-ph/0504218v3, Section 8 (the classical control of the gadgets).
-/

open Matrix Finset

namespace AGP

open CSSTower HTower STower ATower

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
  | .loc l op => skraus (β l) false false false op (F l) (m l)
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

/-- A unitary matrix preserves the norm of a vector. -/
theorem sum_normSq_unitary (U : Matrix (Q → F2) (Q → F2) ℂ) (hU : Uᴴ * U = 1)
    (v : (Q → F2) → ℂ) : ∑ u, Complex.normSq ((U *ᵥ v) u) = ∑ u, Complex.normSq (v u) := by
  apply Complex.ofReal_injective
  have h := sum_normSq_mulVec (1 : Matrix (Q → F2) (Q → F2) ℂ) v
  simp only [Matrix.one_mulVec, conjTranspose_one, Matrix.mul_one] at h
  rw [h, sum_normSq_mulVec, hU, Matrix.one_mulVec]

theorem sum_normSq_mul_col (U A : Matrix (Q → F2) (Q → F2) ℂ) (hU : Uᴴ * U = 1) :
    ∑ u, Complex.normSq ((U * A) u 0) = ∑ u, Complex.normSq (A u 0) := by
  have := sum_normSq_unitary U hU fun u => A u 0
  simpa only [Matrix.mulVec, dotProduct, Matrix.mul_apply] using this

variable [Fintype L]

/-- **The chain rule**: summed over the branches, the squared norms of the Kraus operators of a
program make `2 ^ (|L| - n)`, where `n` is the number of its locations. -/
theorem sum_akprod_mul (R : (L → Bool) → L → Bool)
    (hR : ∀ m l b j, j ≠ l → R (Function.update m l b) j = R m j) :
    ∀ P : List (AStep Q L), (labels P).Nodup →
      (∀ ρ x, x.lab? = none → (um ρ x)ᴴ * um ρ x = 1) →
      (∑ m, ∑ u, Complex.normSq (akprod β F um (R m) m P u 0)) * 2 ^ (labels P).length =
        2 ^ Fintype.card L := by
  intro P
  induction P using List.reverseRecOn with
  | nil =>
    intro _ _
    have : ∀ m : L → Bool, ∑ u, Complex.normSq (akprod β F um (R m) m [] u 0) = 1 := by
      intro m
      simp only [akprod, List.foldl_nil]
      rw [Finset.sum_eq_single 0 (fun u _ hu => by simp [Matrix.one_apply_ne hu]) (by simp)]
      simp
    simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      nsmul_eq_mul, mul_one, labels_nil, List.length_nil, pow_zero]
    push_cast
    rfl
  | append_singleton P x ih =>
    intro hn hu
    have hn' : (labels P).Nodup := by
      rw [labels_append] at hn; exact hn.sublist (List.sublist_append_left _ _)
    have ih := ih hn' hu
    cases x with
    | loc l op =>
      have hl : l ∉ labels P := by
        rw [labels_append] at hn
        exact fun h => (List.nodup_append.mp hn).2.2 l h l (by simp) rfl
      have hA : ∀ m b, akprod β F um (R (Function.update m l b)) (Function.update m l b) P =
          akprod β F um (R m) m P := fun m b =>
        akprod_congr (fun j hj => hR m l b j fun e => hl (by rw [← e]; exact hj))
          (fun j hj => Function.update_of_ne (fun e => hl (by rw [← e]; exact hj)) b m)
      have hstep : ∀ m : L → Bool, ∑ b : Bool, ∑ u, Complex.normSq (akprod β F um
          (R (Function.update m l b)) (Function.update m l b) (P ++ [.loc l op]) u 0) =
          ∑ u, Complex.normSq (akprod β F um (R m) m P u 0) := by
        intro m
        simp only [akprod_snoc, akstep, Function.update_self, hA]
        have := sum_normSq_skraus (β l) false false false op (F l)
          (fun u => akprod β F um (R m) m P u 0)
        simpa only [Matrix.mulVec, dotProduct, Matrix.mul_apply] using this
      have h2 := sum_update_bool l fun m => ∑ u, Complex.normSq
        (akprod β F um (R m) m (P ++ [.loc l op]) u 0)
      simp only [hstep] at h2
      rw [← ih, h2, labels_append, labels_loc, labels_nil, List.length_append,
        List.length_singleton, pow_succ]
      ring
    | sel q c =>
      simp only [labels_append, labels_sel, labels_nil, List.append_nil] at ih ⊢
      rw [← ih]
      congr 1
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [akprod_snoc]
      exact sum_normSq_mul_col _ _ (hu _ _ rfl)
    | fix q f g =>
      simp only [labels_append, labels_fix, labels_nil, List.append_nil] at ih ⊢
      rw [← ih]
      congr 1
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [akprod_snoc]
      exact sum_normSq_mul_col _ _ (hu _ _ rfl)

/-- The record of the branch `m`: the outcome of every measurement plus its record flip. -/
def arec (β : L → Bool) (F : L → Fault) (P : List (AStep Q L)) (m : L → Bool) : L → Bool :=
  qrec β F (opsOf P) m

/-- **The Born probability of the record `ρ`**, with the controls read from `ρ`. The branch of a
label of no location is free; the factor counts it once. -/
noncomputable def arecDist (β : L → Bool) (F : L → Fault)
    (um : (L → Bool) → AStep Q L → Matrix (Q → F2) (Q → F2) ℂ) (P : List (AStep Q L))
    (ρ : L → Bool) : ℝ :=
  2 ^ (labels P).length / 2 ^ Fintype.card L *
    ∑ m, if arec β F P m = ρ then ∑ u, Complex.normSq (akprod β F um ρ m P u 0) else 0

/-- **The Born rule of a circuit with classical control is a probability distribution**: if
every location has its own label and every step of the control is unitary, the Born
probabilities of the records sum to one, for every Pauli fault pattern. -/
theorem sum_arecDist (P : List (AStep Q L)) (hn : (labels P).Nodup)
    (hu : ∀ ρ x, x.lab? = none → (um ρ x)ᴴ * um ρ x = 1) :
    ∑ ρ, arecDist β F um P ρ = 1 := by
  unfold arecDist
  rw [← Finset.mul_sum, Finset.sum_comm]
  have e : ∀ m : L → Bool, (∑ ρ, if arec β F P m = ρ then ∑ u, Complex.normSq
      (akprod β F um ρ m P u 0) else 0) =
      ∑ u, Complex.normSq (akprod β F um (arec β F P m) m P u 0) := fun m => by
    rw [Finset.sum_eq_single (arec β F P m) (fun ρ _ hρ => by simp [Ne.symm hρ]) (by simp)]
    simp
  simp only [e]
  have hR : ∀ m l b j, j ≠ l → arec β F P (Function.update m l b) j = arec β F P m j :=
    fun m l b j hj => qrec_congr _ _ _ (Function.update_of_ne hj b m)
  have h := sum_akprod_mul (β := β) (F := F) (arec β F P) hR P hn hu
  have hp : (0 : ℝ) < 2 ^ Fintype.card L := by positivity
  rw [div_mul_eq_mul_div, ← h]
  have : (2 : ℝ) ^ (labels P).length ≠ 0 := by positivity
  have hs : (∑ m, ∑ u, Complex.normSq (akprod β F um (arec β F P m) m P u 0)) ≠ 0 := by
    intro h0; rw [h0, zero_mul] at h; exact hp.ne' h.symm
  field_simp

/-! ### The controls of the gadgets -/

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

omit [DecidableEq L] [Fintype L] in
theorem ctlM_unitary (ρ : L → Bool) (x : AStep Q L) : (ctlM ρ x)ᴴ * ctlM ρ x = 1 := by
  cases x with
  | loc => simp [ctlM]
  | sel q c => exact swapM_unitary q (c ρ)
  | fix q f g => exact pmat_conjTranspose_mul_self _ _

/-- **The Born rule of the circuits of Aliferis, Gottesman and Preskill is a probability
distribution**: for a program in which every location has its own label, the Born probabilities
of the records sum to one, for every Pauli fault pattern. -/
theorem sum_arecDist_ctl (P : List (AStep Q L)) (hn : (labels P).Nodup) :
    ∑ ρ, arecDist β F ctlM P ρ = 1 :=
  sum_arecDist P hn fun ρ x _ => ctlM_unitary ρ x

/-- **The Born rule of the simulation is a probability distribution**: if distinct locations of
the circuit `P` have distinct labels, the Born probabilities of the records of its simulation
`AGP.ft P` sum to one, for every Pauli fault pattern. -/
theorem sum_arecDist_ft (P : List (AStep Q L)) (hn : (labels P).Nodup) (β : L → Bool)
    (F : FL L → Fault) : ∑ ρ, arecDist (ftB β) F ctlM (ft P) ρ = 1 :=
  sum_arecDist_ctl (ft P) (nodup_labels_ft hn)

end AGP
