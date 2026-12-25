/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.AdaptiveBorn
import FTQCLean.FT.Tower.AGP.Adaptive

/-!
# The Born rule of circuits with classical control

A program of `AGP.AStep` has, besides its locations, steps that exchange two wires or apply a
Pauli correction, chosen by the record. In the Born semantics these steps are unitary matrices
`um ρ x` that depend on the record `ρ`, between the Kraus operators of the locations
(`AGP.akprod`). If each of them depends only on the records of the locations before it
(`AGP.CausalU`), the Born probabilities of the records sum to one (`AGP.sum_akprod`).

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

/-- **The Kraus operator of the branch `m`** with the controls read from the record `ρ`. -/
noncomputable def akprod (β : L → Bool) (F : L → Fault)
    (um : (L → Bool) → AStep Q L → Matrix (Q → F2) (Q → F2) ℂ) (ρ m : L → Bool)
    (P : List (AStep Q L)) : Matrix (Q → F2) (Q → F2) ℂ :=
  P.foldl (fun M x => akstep β F um ρ m x * M) 1

/-- **Causal controls**: every step of the classical control depends only on the records of the
locations before it. -/
def CausalU (um : (L → Bool) → AStep Q L → Matrix (Q → F2) (Q → F2) ℂ)
    (P : List (AStep Q L)) : Prop :=
  ∀ P₁ x P₂, P = P₁ ++ x :: P₂ → ∀ ρ ρ' : L → Bool, (∀ l ∈ labels P₁, ρ l = ρ' l) →
    um ρ x = um ρ' x

variable {β : L → Bool} {F : L → Fault} {um : (L → Bool) → AStep Q L → Matrix (Q → F2) (Q → F2) ℂ}

omit [DecidableEq L] in
theorem akprod_snoc (ρ m : L → Bool) (P : List (AStep Q L)) (x : AStep Q L) :
    akprod β F um ρ m (P ++ [x]) = akstep β F um ρ m x * akprod β F um ρ m P := by
  simp [akprod, List.foldl_append]

omit [Fintype Q] [DecidableEq Q] [DecidableEq L] in
theorem CausalU.prefix {P : List (AStep Q L)} {x : AStep Q L} (h : CausalU um (P ++ [x])) :
    CausalU um P := fun P₁ y P₂ e => h P₁ y (P₂ ++ [x]) (by rw [e]; simp)

omit [Fintype Q] [DecidableEq Q] [DecidableEq L] in
theorem mem_labels_split {P P₁ P₂ : List (AStep Q L)} {y : AStep Q L} (e : P = P₁ ++ y :: P₂)
    {l : L} (hl : l ∈ labels P₁) : l ∈ labels P := by
  subst e; simp [hl]

omit [DecidableEq L] in
/-- **The Kraus operator depends only on the branch and the record on the labels of the
program.** -/
theorem akprod_congr {P : List (AStep Q L)} (hc : CausalU um P) {ρ ρ' m m' : L → Bool}
    (hρ : ∀ l ∈ labels P, ρ l = ρ' l) (hm : ∀ l ∈ labels P, m l = m' l) :
    akprod β F um ρ m P = akprod β F um ρ' m' P := by
  unfold akprod
  refine foldl_congr_mem (fun y hy M => ?_) 1
  obtain ⟨P₁, P₂, e⟩ := List.append_of_mem hy
  cases y with
  | loc l op =>
    have : l ∈ labels P := by subst e; simp
    simp only [akstep, hm l this]
  | sel q c =>
    simp only [akstep]
    rw [hc P₁ _ P₂ e ρ ρ' fun l hl => hρ l (mem_labels_split e hl)]
  | fix q f g =>
    simp only [akstep]
    rw [hc P₁ _ P₂ e ρ ρ' fun l hl => hρ l (mem_labels_split e hl)]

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
    ∀ P : List (AStep Q L), (labels P).Nodup → CausalU um P →
      (∀ ρ x, x.lab? = none → (um ρ x)ᴴ * um ρ x = 1) →
      (∑ m, ∑ u, Complex.normSq (akprod β F um (R m) m P u 0)) * 2 ^ (labels P).length =
        2 ^ Fintype.card L := by
  intro P
  induction P using List.reverseRecOn with
  | nil =>
    intro _ _ _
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
    intro hn hc hu
    have hn' : (labels P).Nodup := by
      rw [labels_append] at hn; exact hn.sublist (List.sublist_append_left _ _)
    have ih := ih hn' hc.prefix hu
    cases x with
    | loc l op =>
      have hl : l ∉ labels P := by
        rw [labels_append] at hn
        exact fun h => (List.nodup_append.mp hn).2.2 l h l (by simp) rfl
      have hA : ∀ m b, akprod β F um (R (Function.update m l b)) (Function.update m l b) P =
          akprod β F um (R m) m P := fun m b =>
        akprod_congr hc.prefix (fun j hj => hR m l b j fun e => hl (by rw [← e]; exact hj))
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

/-- **The Born rule of a circuit with causal classical control is a probability distribution**:
if every location has its own label, and every step of the control is unitary and depends only
on the records of the locations before it, the Born probabilities of the records sum to one, for
every Pauli fault pattern. -/
theorem sum_arecDist (P : List (AStep Q L)) (hn : (labels P).Nodup) (hc : CausalU um P)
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
  have h := sum_akprod_mul (β := β) (F := F) (arec β F P) hR P hn hc hu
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

/-- **Causal classical control**: the wire chosen by a `sel` and the correction of a `fix` depend
only on the records of the locations before them. -/
def Causal (P : List (AStep Q L)) : Prop :=
  ∀ P₁ x P₂, P = P₁ ++ x :: P₂ → ∀ ρ ρ' : L → Bool, (∀ l ∈ labels P₁, ρ l = ρ' l) →
    match x with
    | .loc _ _ => True
    | .sel _ c => c ρ = c ρ'
    | .fix _ f g => f ρ = f ρ' ∧ g ρ = g ρ'

omit [Fintype L] [DecidableEq L] in
theorem Causal.causalU {P : List (AStep Q L)} (h : Causal P) : CausalU ctlM P := by
  intro P₁ x P₂ e ρ ρ' hρ
  have := h P₁ x P₂ e ρ ρ' hρ
  cases x with
  | loc => rfl
  | sel q c => simp only at this; simp only [ctlM, this]
  | fix q f g => simp only at this; simp only [ctlM, this.1, this.2]

/-- **The Born rule of the circuits of Aliferis, Gottesman and Preskill is a probability
distribution**: for a program with causal classical control in which every location has its own
label, the Born probabilities of the records sum to one, for every Pauli fault pattern. -/
theorem sum_arecDist_ctl (P : List (AStep Q L)) (hn : (labels P).Nodup) (hc : Causal P) :
    ∑ ρ, arecDist β F ctlM P ρ = 1 :=
  sum_arecDist P hn hc.causalU fun ρ x _ => ctlM_unitary ρ x

end AGP
