/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.AdaptiveBorn
import FTQCLean.FT.Tower.BornControl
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
  {β : L → Bool} {F : L → Fault} {um : (L → Bool) → AStep Q L → Matrix (Q → F2) (Q → F2) ℂ}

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
        have hk : ∀ b, kraus (β l) op (F l) b = skraus (β l) false false false op (F l) b :=
          fun _ => by cases op <;> rfl
        simp only [hk]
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
