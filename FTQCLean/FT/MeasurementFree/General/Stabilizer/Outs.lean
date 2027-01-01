/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MeasurementFree.General.Stabilizer.Layout
/-!
# Encoded states with errors and the filters of the blocks (Definitions 10.10, 10.11)

Gottesman, Definitions 10.8, 10.10, 10.11, 10.17, 10.18 and Section 15.3.1. For a stabilizer code
of distance at least `2t + 1`, the encoded states with errors on at most
`R ≤ t` qubits are the combinations of encoded states whose syndromes pass the `R`-filter.

## Main statements

* `encCol_mem_DS`, `enc1_mem_DS`: a syndrome that passes the filter is an encoded state with
  errors.
* `ket_mem_outs`, `DS_le_outs`, `DS_le_outs1`, `ES_le_outs1`: the converse.
* `lay_waits`: waiting qubits do not spread errors.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.8, 10.10, 10.11, 10.17, 10.18, Section 15.3.1.
-/

open Finset Matrix

namespace HilbertMB

namespace StabKit

open Pauli HilbertStrip SteaneCh Wire KitCode

variable {ι κ lam Lb : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype lam] [DecidableEq lam] [Fintype Lb] [DecidableEq Lb] {S : StabCode ι}
  {F : S.Frame lam κ} {z₀ : F.toLogicalFrame.ZeroState} {eL : Lb ≃ (lam → F2)} {U Cl : Type}
  [Fintype U] [DecidableEq U] [DecidableEq Cl] {cl : ι → Cl}

section Many

variable {N B : Type} [Fintype N] [DecidableEq N] [Fintype B] (e : N ≃ B)
  (n₀ : N × U)

omit [Fintype κ] [DecidableEq κ] [DecidableEq ι] [DecidableEq lam] [Fintype U] [DecidableEq U] in
/-- The weight in columns of the operators of the table of several blocks. -/
theorem weight_errC_eq (ρ : B → LR κ ι lam U) :
    colWt (Prod.map id cl) (errC F fun p : Fin 2 × N => (ρ (e p.2)).1 p.1) =
      ∑ b, colWt (Prod.map id cl) (errC F (ρ b).1) := by
  rw [weight_errC, Fintype.sum_prod_type, sum_comm, ← e.sum_comp]
  exact sum_congr rfl fun n _ => (weight_errC F cl _).symm

/-- **The encoded basis states whose syndromes pass the filters are encoded states with
errors.** -/
theorem encCol_mem_DS {r : B → ℕ} {ρ : B → LR κ ι lam U} (hρ : ∀ b, lpass cl F (r b) (ρ b)) :
    encCol (lay cl F z₀ eL) ρ ∈ DS cl F z₀ (dW (wB e.toEmbedding n₀)) (∑ b, r b) {trB eL e} := by
  have h := ket_eq_encCol cl F z₀ eL e n₀ (fun v => Sum.elim (fun _ => 0) (ρ v.1).2.2 v.2)
    (fun p => (ρ (e p.2)).1 p.1) fun n => (ρ (e n.1)).2.1 n.2
  simp only [e.apply_symm_apply, Sum.elim_inr] at h
  rw [← (h : _ = encCol (lay cl F z₀ eL) ρ)]
  have h1 := ket_errC_mem_ES (cl := cl) (F := F) (z₀ := z₀) (d := dW (wB (ι := ι) e.toEmbedding n₀))
    (y := fun v => Sum.elim (fun _ => 0) (ρ v.1).2.2 v.2) (E := 1)
    (σ := fun p => (ρ (e p.2)).1 p.1) (R := ∑ b, r b)
    (𝓚 := {K | ∃ x, ∃ L ∈ ({trB eL e} : Set _), K = iot x * L})
    (by rw [colWt_one, zero_add, weight_errC_eq]; exact sum_le_sum fun b _ => hρ b)
    (Submodule.subset_span ⟨fun n => (ρ (e n.1)).2.1 n.2, trB eL e, rfl, rfl⟩)
  rwa [map_one, Matrix.one_mul] at h1

omit [Fintype κ] [DecidableEq κ] [DecidableEq ι] [DecidableEq lam] [Fintype N] [DecidableEq N] in
/-- The weight in columns of an operator on the qubits of the block `b`. -/
theorem weight_synB_le (hF : F.IsMinCol cl) (E : Pauli ((Fin 2 × N) × ι)) (n : N) :
    colWt (Prod.map id cl) (errC F fun j : Fin 2 => synB F E (j, n)) ≤
      ∑ j, colWt cl (blockSlice E (j, n)) := by
  rw [weight_errC]
  exact sum_le_sum fun j _ => hF _

/-- **An encoded state with errors in at most `R b ≤ t` columns of the block `b`** is a multiple
of an encoded basis state that passes the filters `R`. -/
theorem ket_mem_outs [DecidableEq B] (hF : F.IsMinCol cl) {t : ℕ} (hd : S.ColDistGE cl (2 * t + 1))
    {R : B → ℕ} (hR : ∀ b, R b ≤ t) {E : Pauli ((Fin 2 × N) × ι)}
    (hE : ∀ n, ∑ j, colWt cl (blockSlice E (j, n)) ≤ R (e n)) (y : B × LA ι U → F2)
    (x : N × lam → F2)
    {𝓛 : Set (Matrix (B → Lb) (B → Lb) ℂ)} {L : Matrix (B → Lb) (B → Lb) ℂ} (hL : L ∈ 𝓛) :
    ket (dW (wB e.toEmbedding n₀)) y (toMatrix E * (encP F z₀ 0 * (iot x * (trB eL e * L)))) ∈
      outs (lay cl F z₀ eL) (lpass cl F) R 𝓛 := by
  obtain ⟨c, hc⟩ := exists_mul_encP_zero F z₀ hF hd (E := E) fun p => by
    have h1 : colWt cl (blockSlice E p) ≤ ∑ j, colWt cl (blockSlice E (j, p.2)) :=
      single_le_sum (f := fun j => colWt cl (blockSlice E (j, p.2))) (fun _ _ => Nat.zero_le _)
        (mem_univ p.1)
    exact h1.trans ((hE p.2).trans (hR _))
  have h2 : toMatrix E * (encP F z₀ 0 * (iot x * (trB eL e * L))) =
      c • (encP F z₀ (synB F E) * (iot x * trB eL e) * L) := by
    rw [← Matrix.mul_assoc, hc, Matrix.smul_mul]
    simp only [Matrix.mul_assoc]
  rw [h2, ket_smul, ← ket_mul, ket_eq_encCol cl]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, fun b => ?_, L, hL, rfl⟩)
  have h3 := weight_synB_le hF E (e.symm b)
  have h4 := hE (e.symm b)
  rw [e.apply_symm_apply] at h4
  exact h3.trans h4

/-- **Encoded states with at most `R ≤ t` errors pass the filter `R`** in every block. -/
theorem DS_le_outs [DecidableEq B] (hF : F.IsMinCol cl) {t : ℕ} (hd : S.ColDistGE cl (2 * t + 1))
    {R : ℕ} (hR : R ≤ t) {𝓜 : Set (Matrix (N × lam → F2) (B → Lb) ℂ)}
    {𝓛 : Set (Matrix (B → Lb) (B → Lb) ℂ)}
    (h𝓜 : ∀ K ∈ 𝓜, ∃ c : ℂ, ∃ L ∈ 𝓛, K = c • (trB eL e * L)) :
    DS cl F z₀ (dW (wB e.toEmbedding n₀)) R 𝓜 ≤ outs (lay cl F z₀ eL) (lpass cl F)
    (fun _ => R) 𝓛 := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨y, E, _, hE, ⟨x, K, hK, rfl⟩, rfl⟩
  obtain ⟨c, L, hL, rfl⟩ := h𝓜 K hK
  rw [Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul, ket_smul]
  refine Submodule.smul_mem _ _ (ket_mem_outs e n₀ hF hd (fun _ => hR) (fun n => ?_) y x hL)
  refine le_trans ?_ hE
  rw [colWt_blocks, Fintype.sum_prod_type, sum_comm]
  exact single_le_sum (f := fun n => ∑ j, colWt cl (blockSlice E (j, n)))
    (fun _ _ => Nat.zero_le _) (mem_univ n)

end Many

/-! ### One block -/

section One

variable (u₀ : U)

/-- **The encoded basis states of one block whose syndrome passes the filter.** -/
theorem enc1_mem_DS {r : ℕ} {ρ : LR κ ι lam U} (hρ : lpass cl F r ρ) :
    enc1 (lay cl F z₀ eL) ρ ∈ DS cl F z₀ (dW (wA u₀)) r {tr₁ eL} := by
  have h := ket_eq_enc1 cl F z₀ eL u₀ (Sum.elim (fun _ => 0) ρ.2.2)
    (fun p => ρ.1 p.1) fun n => ρ.2.1 n.2
  simp only [Sum.elim_inr] at h
  rw [← (h : _ = enc1 (lay cl F z₀ eL) ρ)]
  have h0 : colWt (Prod.map id cl) (errC F fun p : Fin 2 × Unit => ρ.1 p.1) =
      colWt (Prod.map id cl) (errC F ρ.1) := by
    rw [weight_errC, weight_errC, Fintype.sum_prod_type]
    exact sum_congr rfl fun j _ => by rw [univ_unique, sum_singleton]
  have h1 := ket_errC_mem_ES (cl := cl) (F := F) (z₀ := z₀) (d := dW (wA (ι := ι) u₀))
    (y := Sum.elim (fun _ => 0) ρ.2.2) (E := 1) (σ := fun p => ρ.1 p.1) (R := r)
    (𝓚 := {K | ∃ x, ∃ L ∈ ({tr₁ eL} : Set _), K = iot x * L})
    (by rw [colWt_one, zero_add, h0]; exact hρ)
    (Submodule.subset_span ⟨fun n => ρ.2.1 n.2, tr₁ eL, rfl, rfl⟩)
  rwa [map_one, Matrix.one_mul] at h1

/-- The encoded basis states of one block are states of its qubits. -/
theorem enc1_eq_ket (ρ : LR κ ι lam U) :
    ∃ (y : LA ι U → F2) (T : Matrix ((Fin 2 × Unit) × ι → F2) Lb ℂ),
    enc1 (lay cl F z₀ eL) ρ = ket (dW (wA u₀)) y T := by
  have h := ket_eq_enc1 cl F z₀ eL u₀ (Sum.elim (fun _ => 0) ρ.2.2)
    (fun p => ρ.1 p.1) fun n => ρ.2.1 n.2
  simp only [Sum.elim_inr] at h
  exact ⟨_, _, h.symm⟩

/-- An encoded state of one block with at most `R ≤ t` errors passes the filter `R`. -/
theorem ket_mem_outs1 (hF : F.IsMinCol cl) {t : ℕ} (hd : S.ColDistGE cl (2 * t + 1)) {R : ℕ}
    (hR : R ≤ t) {E : Pauli ((Fin 2 × Unit) × ι)} (hE : colWt (Prod.map id cl) E ≤ R)
    (y : LA ι U → F2)
    (x : Unit × lam → F2) {𝓛 : Set (Matrix Lb Lb ℂ)} {L : Matrix Lb Lb ℂ} (hL : L ∈ 𝓛) :
    ket (dW (wA u₀)) y (toMatrix E * (encP F z₀ 0 * (iot x * (tr₁ eL * L)))) ∈
      outs1 (lay cl F z₀ eL) (lpass cl F) R 𝓛 := by
  have h0 : ∑ j, colWt cl (blockSlice E (j, ())) ≤ R := by
    refine le_trans (le_of_eq ?_) hE
    rw [colWt_blocks, Fintype.sum_prod_type]
    exact sum_congr rfl fun j _ => by rw [univ_unique, sum_singleton]
  obtain ⟨c, hc⟩ := exists_mul_encP_zero F z₀ hF hd (E := E) fun p => by
    have h1 : colWt cl (blockSlice E p) ≤ ∑ j, colWt cl (blockSlice E (j, p.2)) :=
      single_le_sum (f := fun j => colWt cl (blockSlice E (j, p.2))) (fun _ _ => Nat.zero_le _)
        (mem_univ p.1)
    exact h1.trans (h0.trans hR)
  have h2 : toMatrix E * (encP F z₀ 0 * (iot x * (tr₁ eL * L))) =
      c • (encP F z₀ (synB F E) * (iot x * tr₁ eL) * L) := by
    rw [← Matrix.mul_assoc, hc, Matrix.smul_mul]
    simp only [Matrix.mul_assoc]
  rw [h2, ket_smul, ← ket_mul, ket_eq_enc1 cl]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ?_, L, hL, rfl⟩)
  have h3 := weight_synB_le hF E ()
  exact h3.trans h0

/-- **Encoded states of one block with at most `R ≤ t` errors pass the filter `R`.** -/
theorem DS_le_outs1 (hF : F.IsMinCol cl) {t : ℕ} (hd : S.ColDistGE cl (2 * t + 1)) {R : ℕ}
    (hR : R ≤ t) : DS cl F z₀ (dW (wA u₀)) R {tr₁ eL} ≤ outs1 (lay cl F z₀ eL) (lpass cl F) R
    {1} := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨y, E, _, hE, ⟨x, _, rfl, rfl⟩, rfl⟩
  have h := ket_mem_outs1 (z₀ := z₀) (eL := eL) u₀ hF hd hR hE y x
    (Set.mem_singleton (1 : Matrix Lb Lb ℂ))
  rwa [Matrix.mul_one] at h

/-- **Encoded states of one block with at most `R ≤ t` errors**, for any logical state. -/
theorem ES_le_outs1 (hF : F.IsMinCol cl) {t : ℕ} (hd : S.ColDistGE cl (2 * t + 1)) {R : ℕ}
    (hR : R ≤ t) : ES cl F z₀ (dW (wA u₀)) R Set.univ ≤ outs1 (lay cl F z₀ eL)
    (lpass cl F) R Set.univ := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨y, E, K, hE, -, rfl⟩
  have h1 : K = ∑ x : Unit × lam → F2,
      iot x * (tr₁ eL * Matrix.of fun a b : Lb => K (pr (fun p => eL a p.2) x) b) := by
    ext q b
    rw [Matrix.sum_apply, sum_eq_single fun n => q ((1, n.1), n.2)]
    · rw [Matrix.mul_apply, sum_eq_single fun n => q ((0, n.1), n.2)]
      · have h2 : q = pr (fun n => q ((0, n.1), n.2)) fun n => q ((1, n.1), n.2) := by
          funext p
          rcases p with ⟨⟨j, n⟩, i⟩
          fin_cases j <;> rfl
        have h4 : (fun n : Unit × lam => q ((0, n.1), n.2)) =
            fun p => eL (eL.symm fun i => q ((0, ()), i)) p.2 := by
          rw [Equiv.apply_symm_apply]
        rw [iot, of_apply, ite_eq_left h2, one_mul, Matrix.mul_apply,
          sum_eq_single (eL.symm fun i => q ((0, ()), i))]
        · rw [tr₁, of_apply, ite_eq_left h4, one_mul, of_apply, ← h4]
          exact congrFun (congrArg K h2) b
        · intro c _ hc
          rw [tr₁, of_apply, ite_eq_right fun h => hc ?_, zero_mul]
          rw [Equiv.eq_symm_apply]
          exact funext fun i => (congrFun h ((), i)).symm
        · exact fun h => absurd (mem_univ _) h
      · intro c _ hc
        rw [iot, of_apply, ite_eq_right fun h => hc (by rw [h]; rfl), zero_mul]
      · exact fun h => absurd (mem_univ _) h
    · intro x _ hx
      rw [Matrix.mul_apply]
      refine sum_eq_zero fun c _ => ?_
      rw [iot, of_apply, ite_eq_right fun h => hx (by rw [h]; rfl), zero_mul]
    · exact fun h => absurd (mem_univ _) h
  have h3 : ∀ (s : Finset (Unit × lam → F2))
      (G : (Unit × lam → F2) → Matrix ((Fin 2 × Unit) × lam → F2) Lb ℂ),
      (∀ x, ket (dW (wA u₀)) y (toMatrix E * (encP F z₀ 0 * G x)) ∈
        outs1 (lay cl F z₀ eL) (lpass cl F) R Set.univ) →
      ket (dW (wA u₀)) y (toMatrix E * (encP F z₀ 0 * ∑ x ∈ s, G x)) ∈
        outs1 (lay cl F z₀ eL) (lpass cl F) R Set.univ := by
    intro s G hG
    induction s using Finset.induction_on with
    | empty =>
      rw [sum_empty, Matrix.mul_zero, Matrix.mul_zero, ket_zero]
      exact zero_mem _
    | insert a s ha ih =>
      rw [sum_insert ha, Matrix.mul_add, Matrix.mul_add, ket_add]
      exact add_mem (hG a) ih
  rw [h1]
  exact h3 _ _ fun x => ket_mem_outs1 u₀ hF hd hR hE y x (Set.mem_univ _)

end One

/-! ### Waiting qubits -/

/-- **Waiting registers do not spread errors** (Gottesman, Section 15.3.1). -/
theorem lay_waits {Uc : Type} [DecidableEq Uc] (uc : U → Uc) (u₀ : U) (hF : F.IsMinCol cl) {t : ℕ}
    (hd : S.ColDistGE cl (2 * t + 1)) {B : Type} [Fintype B] [DecidableEq B] (r : B → ℕ)
    (Q : Finset (LA Cl Uc)) (hr : ∀ b, r b + Q.card ≤ t)
    (ρ : B → LR κ ι lam U) (hρ : ∀ b, lpass cl F (r b) (ρ b))
    (M : Matrix (B × LA ι U → F2) (B × LA ι U → F2) ℂ)
    (hM : Matrix.IsSupportedOn (X := fun _ : B × LA ι U => F2) M
      (univ.filter fun v => lcl cl uc v.2 ∈ Q)) :
    M * encCol (lay cl F z₀ eL) ρ ∈ outs (lay cl F z₀ eL) (lpass cl F) (fun b => r b + Q.card)
    {1} := by
  classical
  obtain hB | ⟨⟨n₀⟩⟩ := isEmpty_or_nonempty B
  · have hM' : ∃ c : ℂ, M = c • 1 := by
      refine ⟨M (fun v => hB.elim v.1) fun v => hB.elim v.1, ?_⟩
      ext σ τ
      obtain rfl : σ = fun v => hB.elim v.1 := funext fun v => hB.elim v.1
      obtain rfl : τ = fun v => hB.elim v.1 := funext fun v => hB.elim v.1
      rw [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    obtain ⟨c, rfl⟩ := hM'
    rw [Matrix.smul_mul, Matrix.one_mul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨ρ, fun b => hB.elim b, 1, rfl, (Matrix.mul_one _).symm⟩)
  let e : B ≃ B := Equiv.refl B
  have h := ket_eq_encCol cl F z₀ eL e (n₀, u₀)
    (fun v => Sum.elim (fun _ => 0) (ρ v.1).2.2 v.2)
    (fun p => (ρ (e p.2)).1 p.1) fun n => (ρ (e n.1)).2.1 n.2
  simp only [e.apply_symm_apply, Sum.elim_inr] at h
  rw [← (h : _ = encCol (lay cl F z₀ eL) ρ), ← toMatrix_errC, Matrix.mul_assoc]
  refine Submodule.span_le.2 ?_ (mul_ket_mem_span hM _ _)
  rintro _ ⟨y, E, -, hE, rfl⟩
  rw [← Matrix.mul_assoc, ← map_mul]
  have h1 := ket_mem_outs e (n₀, u₀) (z₀ := z₀) (eL := eL) hF hd (R := fun b => r b + Q.card) hr
    (E := E * errC F fun p : Fin 2 × B => (ρ (e p.2)).1 p.1) (fun n => ?_) y
    (fun n => (ρ (e n.1)).2.1 n.2) (Set.mem_singleton (1 : Matrix (B → Lb) (B → Lb) ℂ))
  · rwa [Matrix.mul_one] at h1
  have h2 : ∑ j, colWt cl (blockSlice (errC F fun p : Fin 2 × B => (ρ (e p.2)).1 p.1) (j, n)) ≤
      r (e n) := by
    refine le_trans (le_of_eq ?_) (hρ (e n))
    rw [weight_errC]
    rfl
  have h3 : ∑ j, colWt cl (blockSlice E (j, n)) ≤ Q.card := by
    simp only [colWt, colCard]
    rw [← card_sigma]
    refine card_le_card_of_injOn (fun p => .inl (p.1, p.2)) (fun p hp => ?_) fun p _ q _ hpq => ?_
    · obtain ⟨j, c⟩ := p
      obtain ⟨i, hi, rfl⟩ := mem_image.1 (mem_sigma.1 hp).2
      have h5 : E.x ((j, n), i) ≠ 0 ∨ E.z ((j, n), i) ≠ 0 := by
        simpa using hi
      by_contra h6
      have h7 := hE ((j, n), i) fun h8 => h6 (mem_filter.1 h8).2
      exact h5.elim (fun h => h h7.1) fun h => h h7.2
    · obtain ⟨j, i⟩ := p
      obtain ⟨j', i'⟩ := q
      simp only [Sum.inl.injEq, Prod.mk.injEq] at hpq
      obtain ⟨rfl, rfl⟩ := hpq
      rfl
  have h5 : ∀ j, colWt cl (blockSlice (E * errC F fun p : Fin 2 × B => (ρ (e p.2)).1 p.1) (j, n)) ≤
      colWt cl (blockSlice E (j, n)) +
        colWt cl (blockSlice (errC F fun p : Fin 2 × B => (ρ (e p.2)).1 p.1) (j, n)) := fun j => by
    refine le_trans (le_of_eq ?_) (colWt_mul_le _ _ _)
    exact colWt_congr cl ((toSymp_blockSlice_mul _ _ _).trans (GenPauli.toSymp_mul _ _).symm)
  refine (sum_le_sum fun j _ => h5 j).trans ?_
  rw [sum_add_distrib]
  omega

end StabKit

end HilbertMB
