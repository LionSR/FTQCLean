/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MeasurementFree.General.Kit.EC

/-!
# Decoded operators from their action on encoded states (Definitions 10.10, 10.11, 10.17, 10.18)

An operator on some blocks of a code satisfies the gate preservation and the gate correctness
property if it maps the encoded basis states with few errors to encoded states with few errors
after the logical gate. This file states this for a code whose filters are diagonal in the
syndromes: the action on the encoded states (`KitCode.encCol`, `KitCode.outs`) gives the two
properties of the operator conjugated by the \*-decoder, and the same for the error correction
of one block.

## Main statements

* `KitMeas.exists_decQ_of_mem_outs`: the decoded entries of an encoded state after a gate.
* `KitMeas.exists_kronecker_of_outs`: the two properties of a gate from the encoded states.
* `KitMeas.isECb_of_outs1`: the ECRP and the ECCP from the encoded states.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.8, 10.10, 10.11, 10.17, 10.18; Section 15.3.1.
-/

open Finset Matrix
open scoped Kronecker

namespace HilbertMB

namespace KitMeas

open HilbertStrip BlockCode KitCode

variable {A Lb Rq B : Type} [Fintype A] [DecidableEq A] [Fintype Lb] [DecidableEq Lb]
  [Fintype Rq] [DecidableEq Rq] [Fintype B] [DecidableEq B] (Cq : BlockCode (A → F2) Lb Rq)
  {pass : ℕ → Rq → Prop}

/-- Decoding a logical operator followed by an encoding. -/
theorem sum_decQ_mul_encCol_mul (ρ : B → Rq) (L : Matrix (B → Lb) (B → Lb) ℂ)
    (u : (B → Lb) × (B → Rq)) (l : B → Lb) :
    ∑ q, decQ Cq u q * (encCol Cq ρ * L) q l = if u.2 = ρ then L u.1 l else 0 := by
  have h1 : ∑ q, decQ Cq u q * (encCol Cq ρ * L) q l =
      ∑ m, (∑ q, decQ Cq u q * encCol Cq ρ q m) * L m l := by
    simp only [Matrix.mul_apply, mul_sum, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm
  rw [h1]
  simp only [sum_decQ_mul_encCol, Prod.ext_iff]
  rw [sum_eq_single u.1 (fun m _ hm => by
    rw [ite_eq_right fun h => hm h.1.symm, zero_mul]) fun h => absurd (mem_univ _) h]
  by_cases h : u.2 = ρ <;> simp [h]

/-- **The decoded entries of encoded states after the logical operator `G`**: they are the
entries of `G` times a function of the syndromes that vanishes outside the filter. -/
theorem exists_decQ_of_mem_outs {m : ℕ} {G : Matrix (B → Lb) (B → Lb) ℂ}
    {T : Matrix (B × A → F2) (B → Lb) ℂ} (hT : T ∈ outs Cq pass (fun _ => m) {G}) :
    ∃ a : (B → Rq) → ℂ, (∀ ρ', a ρ' ≠ 0 → ∀ b, pass m (ρ' b)) ∧
      ∀ l' ρ' l, ∑ q, decQ Cq (l', ρ') q * T q l = G l' l * a ρ' := by
  induction hT using Submodule.span_induction with
  | mem T hT =>
    obtain ⟨ρ₁, hρ₁, L, rfl, rfl⟩ := hT
    refine ⟨fun ρ' => if ρ' = ρ₁ then 1 else 0, fun ρ' h => ?_, fun l' ρ' l => ?_⟩
    · rw [(ite_ne_right_iff.1 h).1]
      exact hρ₁
    · rw [sum_decQ_mul_encCol_mul, mul_ite, mul_one, mul_zero]
  | zero => exact ⟨0, fun _ h => absurd rfl h, fun _ _ _ => by simp⟩
  | add T T' _ _ h h' =>
    obtain ⟨a, ha, he⟩ := h
    obtain ⟨a', ha', he'⟩ := h'
    refine ⟨a + a', fun ρ' h0 => ?_, fun l' ρ' l => ?_⟩
    · by_cases h1 : a ρ' = 0
      · exact ha' ρ' fun h2 => h0 (by rw [Pi.add_apply, h1, h2, add_zero])
      · exact ha ρ' h1
    · simp only [Matrix.add_apply, mul_add, sum_add_distrib, he, he', Pi.add_apply]
  | smul c T _ h =>
    obtain ⟨a, ha, he⟩ := h
    refine ⟨c • a, fun ρ' h0 => ha ρ' (right_ne_zero_of_mul h0), fun l' ρ' l => ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, mul_left_comm, ← he, mul_sum]
    exact sum_congr rfl fun _ _ => by rw [Matrix.smul_apply, smul_eq_mul, mul_left_comm]

/-- The decoded entries of an operator on some blocks are those of the encoded states after it. -/
theorem gDec_conj_apply (N : Matrix (B × A → F2) (B × A → F2) ℂ) (x : (B → Lb) × (B → Rq))
    (l : B → Lb) (ρ : B → Rq) :
    (Cq.gDec B * N.submatrix (Equiv.curry B A F2).symm (Equiv.curry B A F2).symm *
        (Cq.gDec B)ᴴ) x (l, ρ) = ∑ q, decQ Cq x q * (N * encCol Cq ρ) q l := by
  rw [Matrix.mul_assoc, Matrix.mul_apply, ← (Equiv.curry B A F2).sum_comp]
  refine sum_congr rfl fun q _ => congrArg _ ?_
  rw [Matrix.mul_apply, Matrix.mul_apply, ← (Equiv.curry B A F2).sum_comp]
  rfl

/-- The filters of the blocks are diagonal in the syndromes. -/
theorem gFilt_eq_diagonal [∀ r x, Decidable (pass r x)]
    (hf : ∀ r, Cq.filt r = diagonal fun x => if pass r x then 1 else 0) (r : B → ℕ) :
    Cq.gFilt univ r = diagonal fun ρ => if ∀ b, pass (r b) (ρ b) then 1 else 0 := by
  ext x y
  rw [BlockCode.gFilt, piKron_apply]
  simp only [mem_univ, ite_true, hf, diagonal_apply]
  by_cases h : x = y
  · subst h
    rw [ite_eq_left rfl]
    simp only [ite_true]
    split_ifs with h'
    · exact prod_eq_one fun b _ => ite_eq_left (h' b)
    · push Not at h'
      obtain ⟨b, hb⟩ := h'
      exact prod_eq_zero (mem_univ b) (ite_eq_right hb)
  · rw [ite_eq_right h]
    obtain ⟨b, hb⟩ := Function.ne_iff.1 h
    exact prod_eq_zero (mem_univ b) (ite_eq_right hb)

/-- **The gate correctness and gate preservation properties from the encoded states**
(Gottesman, Definitions 10.10, 10.11): if an operator maps the encoded states that pass the
filters `r` to encodings of the states after the logical operator `G` that pass the filter
`m`, it acts on them as `G` in decoded coordinates and its outputs pass the filter. -/
theorem exists_kronecker_of_outs [∀ r x, Decidable (pass r x)]
    (hf : ∀ r, Cq.filt r = diagonal fun x => if pass r x then 1 else 0) {r : B → ℕ} {m : ℕ}
    {G : Matrix (B → Lb) (B → Lb) ℂ} {N : Matrix (B × A → F2) (B × A → F2) ℂ}
    (h : ∀ ρ : B → Rq, (∀ b, pass (r b) (ρ b)) →
      N * encCol Cq ρ ∈ outs Cq pass (fun _ => m) {G}) :
    ∃ Y : Matrix (B → Rq) (B → Rq) ℂ, Cq.gFilt univ (fun _ => m) * Y = Y ∧
      Cq.gDec B * N.submatrix (Equiv.curry B A F2).symm (Equiv.curry B A F2).symm *
        (Cq.gDec B)ᴴ * ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ Cq.gFilt univ r) = G ⊗ₖ Y := by
  have hex : ∀ ρ : B → Rq, ∃ a : (B → Rq) → ℂ, (∀ ρ', a ρ' ≠ 0 → ∀ b, pass m (ρ' b)) ∧
      ∀ l' ρ' l, (∑ q, decQ Cq (l', ρ') q * (N * encCol Cq ρ) q l) *
        (if ∀ b, pass (r b) (ρ b) then 1 else 0) = G l' l * a ρ' := by
    intro ρ
    by_cases hρ : ∀ b, pass (r b) (ρ b)
    · obtain ⟨a, ha, he⟩ := exists_decQ_of_mem_outs Cq (h ρ hρ)
      exact ⟨a, ha, fun l' ρ' l => by rw [ite_eq_left hρ, mul_one, he]⟩
    · exact ⟨0, fun _ h0 => absurd rfl h0, fun l' ρ' l => by
        rw [ite_eq_right hρ, mul_zero, Pi.zero_apply, mul_zero]⟩
  choose a ha he using hex
  refine ⟨Matrix.of fun ρ' ρ => a ρ ρ', ?_, ?_⟩
  · ext ρ' ρ
    rw [gFilt_eq_diagonal Cq hf, diagonal_mul, of_apply]
    by_cases h0 : a ρ ρ' = 0
    · rw [h0, mul_zero]
    · rw [ite_eq_left (ha ρ ρ' h0), one_mul]
  · ext ⟨l', ρ'⟩ ⟨l, ρ⟩
    rw [gFilt_eq_diagonal Cq hf, mul_one_kron_diagonal_apply, gDec_conj_apply]
    exact he ρ l' ρ' l

/-- A filter that accepts a syndrome operator accepts its product with a logical operator. -/
theorem one_kronecker_mul_of_eq {S : Type} [Fintype S] {F Y : Matrix S S ℂ}
    (h : F * Y = Y) (G : Matrix (B → Lb) (B → Lb) ℂ) :
    ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ F) * (G ⊗ₖ Y) = G ⊗ₖ Y := by
  rw [← mul_kronecker_mul, Matrix.one_mul, h]

/-- **The ECRP and the ECCP from the encoded states** (Gottesman, Definitions 10.17, 10.18): the
error correction maps every state to encoded states that pass the filter `s`, and encoded states
with few errors to encodings of the same logical state. -/
theorem isECb_of_outs1 [Inhabited Lb] [∀ r x, Decidable (pass r x)]
    (hf : ∀ r, Cq.filt r = diagonal fun x => if pass r x then 1 else 0) {t s : ℕ}
    {N : Matrix (A → F2) (A → F2) ℂ}
    (h1 : s ≤ t → ∀ ρ, N * enc1 Cq ρ ∈ outs1 Cq pass s Set.univ)
    (h2 : ∀ r ρ, r + s ≤ t → pass r ρ → N * enc1 Cq ρ ∈ outs1 Cq pass s {1}) :
    Cq.IsECb t N s := by
  have hent : ∀ u l ρ, (Cq.D * N * (Cq.D)ᴴ) u (l, ρ) =
      ∑ q, Cq.D u q * (N * enc1 Cq ρ) q l := fun u l ρ => by
    rw [Matrix.mul_assoc]
    rfl
  refine ⟨fun hs => ?_, fun r hr => ?_⟩
  · rw [hf]
    ext ⟨l', ρ'⟩ ⟨l, ρ⟩
    rw [one_kron_diagonal_mul_apply]
    split_ifs with hp
    · exact one_mul _
    rw [zero_mul, hent]
    have h3 := h1 hs ρ
    generalize N * enc1 Cq ρ = K at h3 ⊢
    symm
    induction h3 using Submodule.span_induction with
    | mem K hK =>
      obtain ⟨ρ₁, hρ₁, K, -, rfl⟩ := hK
      rw [sum_D_mul_enc1_mul]
      refine ite_eq_right fun h => hp ?_
      rw [show ρ' = ρ₁ from h]
      exact hρ₁
    | zero => simp
    | add K K' _ _ h h' =>
      simp only [Matrix.add_apply, mul_add, sum_add_distrib, h, h', add_zero]
    | smul c K _ h =>
      simp only [Matrix.smul_apply, smul_eq_mul]
      rw [← mul_zero c, ← h, mul_sum]
      exact sum_congr rfl fun _ _ => by ring
  · rw [hf]
    refine ⟨Matrix.of fun ρ' ρ => (Cq.D * N * (Cq.D)ᴴ) (default, ρ') (default, ρ) *
      if pass r ρ then 1 else 0, ?_⟩
    ext ⟨l', ρ'⟩ ⟨l, ρ⟩
    rw [mul_one_kron_diagonal_apply, kroneckerMap_apply, of_apply, hent, hent, Matrix.one_apply]
    dsimp only
    by_cases hp : pass r ρ
    swap
    · rw [ite_eq_right hp, mul_zero, mul_zero, mul_zero]
    rw [ite_eq_left hp, mul_one, mul_one, ite_mul, one_mul, zero_mul]
    have h3 := h2 r ρ hr hp
    generalize N * enc1 Cq ρ = K at h3 ⊢
    induction h3 using Submodule.span_induction generalizing l' l with
    | mem K hK =>
      obtain ⟨ρ₁, -, K, rfl, rfl⟩ := hK
      rw [sum_D_mul_enc1_mul, sum_D_mul_enc1_mul, Matrix.one_apply, Matrix.one_apply_eq]
      split_ifs <;> rfl
    | zero => simp
    | add K K' _ _ h h' =>
      simp only [Matrix.add_apply, mul_add, sum_add_distrib]
      rw [h l' l, h' l' l]
      split_ifs <;> simp
    | smul c K _ h =>
      have hc : ∀ (u : Lb × Rq) l, ∑ q, Cq.D u q * (c • K) q l = c * ∑ q, Cq.D u q * K q l :=
        fun u l => by
          rw [mul_sum]
          exact sum_congr rfl fun q _ => by rw [Matrix.smul_apply, smul_eq_mul]; ring
      rw [hc, hc, h l' l, mul_ite, mul_zero]

end KitMeas

end HilbertMB
