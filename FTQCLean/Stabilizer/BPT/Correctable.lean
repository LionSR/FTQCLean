/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Circuit.Loss
import FTQCLean.Stabilizer.Distance
import FTQCLean.Stabilizer.EAQECC
import FTQCLean.Symplectic.Weight
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Correctable regions of a stabilizer code

A region `M` of the qubits of a stabilizer code is *correctable* when the erasure of the qubits
of `M` can be corrected. For a stabilizer code this holds exactly when every element of the
normalizer supported on `M` is an element of the stabilizer up to a phase, that is, when no
nontrivial logical operator is supported on `M`. This is the condition used in the Cleaning
Lemma of Bravyi and Terhal, and it is taken here as the definition.

For a region `M` let `g(M)` be the number of independent logical operators supported on `M`:
the dimension of the space of classes of normalizer elements supported on `M` modulo those of
stabilizer elements supported on `M`. Then `g(M) + g(Mᶜ) = 2 k` for every region `M`, and `M` is
correctable exactly when `g(M) = 0`.

Sources: S. Bravyi, D. Poulin, B. Terhal, *Tradeoffs for reliable quantum information storage
in 2D systems*, Phys. Rev. Lett. 104, 050503 (2010), arXiv:0909.5200 (cited as BPT), definition
of correctable regions (Eq. (7)) and the remark following it; S. Bravyi, B. Terhal, *A no-go
theorem for a two-dimensional self-correcting quantum memory based on stabilizer codes*, New J.
Phys. 11, 043029 (2009), arXiv:0810.1983 (cited as BT), Lemma 1 (Cleaning Lemma), whose case (1)
is the negation of correctability.

## Main definitions

* `StabCode.IsCorrectable S M`: no nontrivial logical operator is supported on `M`.
* `StabCode.logicalDim S M`: the number `g(M)` of independent logical operators supported
  on `M`.

## Main statements

* `StabCode.isCorrectable_iff`: the Pauli form of the definition.
* `StabCode.isCorrectable_of_card_lt`: a region of fewer than `d` qubits is correctable (BPT,
  remark after Eq. (7)).
* `StabCode.logicalDim_add_logicalDim_compl`: `g(M) + g(Mᶜ) = 2 k`.
* `StabCode.isCorrectable_iff_logicalDim_eq_zero`: `M` is correctable exactly when `g(M) = 0`.
* `StabCode.isCorrectable_univ_iff`: the whole system is correctable exactly when `k = 0`.
-/

open Module

namespace Symp

variable {ι K : Type*} [Fintype ι] [Field K]

/-- A vector is orthogonal to a spanned subspace exactly when it is orthogonal to the spanning
family. -/
theorem mem_dual_span_iff {s : Set (Symp ι K)} {w : Symp ι K} :
    w ∈ dual (Submodule.span K s) ↔ ∀ v ∈ s, form v w = 0 := by
  refine ⟨fun h v hv => mem_dual.1 h v (Submodule.subset_span hv), fun h => ?_⟩
  have hle : Submodule.span K s ≤ LinearMap.ker (form.flip w) :=
    Submodule.span_le.2 fun v hv => by simpa using h v hv
  exact mem_dual.2 fun v hv => by simpa using hle hv

omit [Fintype ι] in
/-- Restricting a vector supported on the complement of `s` to `s` gives zero. -/
theorem restrict_eq_zero_of_mem_supported_compl {s : Set ι} [DecidablePred (· ∈ s)]
    {v : Symp ι K} (hv : v ∈ supported sᶜ) : restrict s v = 0 := by
  funext j
  cases j with
  | inl i =>
    by_cases hi : i ∈ s
    · simp [hi, (hv i (by simpa using hi)).1]
    · simp [hi]
  | inr i =>
    by_cases hi : i ∈ s
    · simp [hi, (hv i (by simpa using hi)).2]
    · simp [hi]

omit [Fintype ι] in
/-- Restricting twice to the same set of sites is restricting once. -/
@[simp] theorem restrict_restrict (s : Set ι) [DecidablePred (· ∈ s)] (v : Symp ι K) :
    restrict s (restrict s v) = restrict s v :=
  restrict_eq_self_iff.2 (restrict_mem_supported s v)

omit [Fintype ι] in
/-- A vector supported on `s ∪ t` and on `sᶜ` is supported on `t`. -/
theorem mem_supported_of_union_of_compl {s t : Set ι} {v : Symp ι K}
    (h₁ : v ∈ supported (s ∪ t)) (h₂ : v ∈ supported sᶜ) : v ∈ supported t := by
  intro i hi
  by_cases his : i ∈ s
  · exact h₂ i (by simpa using his)
  · exact h₁ i (by simp [his, hi])

/-- For a subspace `H`, the dimension of the vectors of its dual supported on `s` satisfies
`dim (H^⊥ ∩ V_s) + dim H + 2 |sᶜ| = 2 n + dim (H ∩ V_{sᶜ})`. -/
theorem finrank_dual_inf_supported [DecidableEq ι] (H : Submodule K (Symp ι K))
    (s : Finset ι) :
    finrank K (dual H ⊓ supported (s : Set ι) : Submodule K (Symp ι K)) + finrank K H +
        2 * sᶜ.card =
      2 * Fintype.card ι + finrank K (H ⊓ supported ((sᶜ : Finset ι) : Set ι) :
        Submodule K (Symp ι K)) := by
  have hcoe : ((sᶜ : Finset ι) : Set ι) = (s : Set ι)ᶜ := Finset.coe_compl s
  have hd : dual H ⊓ supported (s : Set ι) = dual (H ⊔ supported ((sᶜ : Finset ι) : Set ι)) := by
    rw [dual_sup, hcoe, dual_supported, compl_compl]
  have h₁ := finrank_add_finrank_dual (H ⊔ supported ((sᶜ : Finset ι) : Set ι))
  have h₂ := Submodule.finrank_sup_add_finrank_inf_eq H
    (supported ((sᶜ : Finset ι) : Set ι) : Submodule K (Symp ι K))
  have hsupp : finrank K (supported ((sᶜ : Finset ι) : Set ι) : Submodule K (Symp ι K)) =
      2 * sᶜ.card := by
    let e : (↥sᶜ → K × K) ≃ₗ[K] (supported ((sᶜ : Finset ι) : Set ι) : Submodule K (Symp ι K)) :=
      { toFun := fun f =>
          ⟨Sum.elim (fun i => if h : i ∈ sᶜ then (f ⟨i, h⟩).fst else 0)
            (fun i => if h : i ∈ sᶜ then (f ⟨i, h⟩).snd else 0),
            fun i hi => by
              have hni : i ∉ sᶜ := hi
              exact ⟨by change (if h : i ∈ sᶜ then (f ⟨i, h⟩).fst else 0) = 0
                        rw [dite_eq_right hni],
                by change (if h : i ∈ sᶜ then (f ⟨i, h⟩).snd else 0) = 0
                   rw [dite_eq_right hni]⟩⟩
        map_add' := fun f g => by
          apply Subtype.ext
          funext x
          cases x with
          | inl i =>
            change (if h : i ∈ sᶜ then ((f + g) ⟨i, h⟩).fst else 0) =
              (if h : i ∈ sᶜ then (f ⟨i, h⟩).fst else 0) +
                (if h : i ∈ sᶜ then (g ⟨i, h⟩).fst else 0)
            by_cases h : i ∈ sᶜ
            · rw [dite_eq_left h, dite_eq_left h, dite_eq_left h]; rfl
            · rw [dite_eq_right h, dite_eq_right h, dite_eq_right h, add_zero]
          | inr i =>
            change (if h : i ∈ sᶜ then ((f + g) ⟨i, h⟩).snd else 0) =
              (if h : i ∈ sᶜ then (f ⟨i, h⟩).snd else 0) +
                (if h : i ∈ sᶜ then (g ⟨i, h⟩).snd else 0)
            by_cases h : i ∈ sᶜ
            · rw [dite_eq_left h, dite_eq_left h, dite_eq_left h]; rfl
            · rw [dite_eq_right h, dite_eq_right h, dite_eq_right h, add_zero]
        map_smul' := fun c f => by
          apply Subtype.ext
          funext x
          cases x with
          | inl i =>
            change (if h : i ∈ sᶜ then ((c • f) ⟨i, h⟩).fst else 0) =
              c * (if h : i ∈ sᶜ then (f ⟨i, h⟩).fst else 0)
            by_cases h : i ∈ sᶜ
            · rw [dite_eq_left h, dite_eq_left h]; rfl
            · rw [dite_eq_right h, dite_eq_right h, mul_zero]
          | inr i =>
            change (if h : i ∈ sᶜ then ((c • f) ⟨i, h⟩).snd else 0) =
              c * (if h : i ∈ sᶜ then (f ⟨i, h⟩).snd else 0)
            by_cases h : i ∈ sᶜ
            · rw [dite_eq_left h, dite_eq_left h]; rfl
            · rw [dite_eq_right h, dite_eq_right h, mul_zero]
        invFun := fun v i => (v.val.x i.val, v.val.z i.val)
        left_inv := fun f => by
          funext i
          apply Prod.ext
          · change (if h : i.val ∈ sᶜ then (f ⟨i.val, h⟩).fst else 0) = (f i).fst
            rw [dite_eq_left i.property]
          · change (if h : i.val ∈ sᶜ then (f ⟨i.val, h⟩).snd else 0) = (f i).snd
            rw [dite_eq_left i.property]
        right_inv := fun v => by
          apply Subtype.ext
          funext x
          cases x with
          | inl i =>
            change (if h' : i ∈ sᶜ then v.val (Sum.inl i) else 0) = v.val (Sum.inl i)
            by_cases h : i ∈ sᶜ
            · rw [dite_eq_left h]
            · rw [dite_eq_right h]
              exact (v.property i h).1.symm
          | inr i =>
            change (if h' : i ∈ sᶜ then v.val (Sum.inr i) else 0) = v.val (Sum.inr i)
            by_cases h : i ∈ sᶜ
            · rw [dite_eq_left h]
            · rw [dite_eq_right h]
              exact (v.property i h).2.symm }
    rw [← e.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
      Fintype.card_coe, Module.finrank_prod, Module.finrank_self, smul_eq_mul]
    ring
  rw [hsupp] at h₂
  rw [hd]
  omega

end Symp

namespace StabCode

open Symp

variable {ι : Type*} [Fintype ι]

/-! ### Correctable regions -/

/-- A region `M` of the qubits of a stabilizer code is correctable when every element of the
symplectic dual of `S.hat` (the classes of the normalizer) supported on `M` lies in `S.hat`:
no nontrivial logical operator is supported on `M`. For stabilizer codes this is the condition
for the erasure of `M` to be correctable (BPT, Eq. (7); BT, Lemma 1, whose case (1) is the
failure of this condition). -/
def IsCorrectable (S : StabCode ι) (M : Set ι) : Prop :=
  dual S.hat ⊓ supported M ≤ S.hat

theorem isCorrectable_iff_symp {S : StabCode ι} {M : Set ι} :
    S.IsCorrectable M ↔ ∀ v ∈ dual S.hat, v ∈ supported M → v ∈ S.hat :=
  ⟨fun h _ hv hM => h ⟨hv, hM⟩, fun h _ hv => h _ hv.1 hv.2⟩

/-- A region is correctable exactly when every element of the normalizer supported on it is an
element of the stabilizer up to a phase (BT, Lemma 1, case (1)). -/
theorem isCorrectable_iff {S : StabCode ι} {M : Set ι} :
    S.IsCorrectable M ↔ ∀ P ∈ S.normalizer, (P.support : Set ι) ⊆ M →
      ∃ a : ZMod 4, GenPauli.scalar a * P ∈ S := by
  rw [isCorrectable_iff_symp]
  constructor
  · intro h P hP hM
    exact toSymp_mem_hat_iff.1 (h _ (mem_normalizer_iff_toSymp.1 hP) (mem_supported_iff.2 hM))
  · intro h v hv hM
    have h1 := h (GenPauli.ofSymp v)
      (mem_normalizer_iff_toSymp.2 (by rwa [GenPauli.toSymp_ofSymp]))
      (by rw [GenPauli.support_def, GenPauli.toSymp_ofSymp]; exact mem_supported_iff.1 hM)
    rwa [← toSymp_mem_hat_iff, GenPauli.toSymp_ofSymp] at h1

/-- A subset of a correctable region is correctable. -/
theorem IsCorrectable.mono {S : StabCode ι} {M M' : Set ι} (h : S.IsCorrectable M)
    (hM : M' ⊆ M) : S.IsCorrectable M' :=
  le_trans (inf_le_inf_left _ (supported_mono hM)) h

/-- The empty region is correctable. -/
theorem isCorrectable_empty (S : StabCode ι) : S.IsCorrectable ∅ := by
  rw [IsCorrectable, supported_empty, inf_bot_eq]
  exact bot_le

/-- A region of fewer than `d` qubits of a stabilizer of distance at least `d` is correctable
(BPT, remark after Eq. (7): "By definition of the distance any region of size smaller than `d`
is correctable"). -/
theorem isCorrectable_of_card_lt {S : StabCode ι} {d : ℕ} (hd : S.DistGE d) (M : Finset ι)
    (hM : M.card < d) : S.IsCorrectable (M : Set ι) := by
  classical
  rw [isCorrectable_iff_symp]
  intro v hv hvM
  refine distGE_iff_symp.1 hd v hv (lt_of_le_of_lt ?_ hM)
  exact Finset.card_le_card (by simpa using mem_supported_iff.1 hvM)

/-- A stabilizer of distance at least `d` is correctable on every region of fewer than `d`
qubits, for regions given as sets. -/
theorem isCorrectable_of_subset_of_card_lt {S : StabCode ι} {d : ℕ} (hd : S.DistGE d)
    {M : Set ι} (F : Finset ι) (hMF : M ⊆ F) (hF : F.card < d) : S.IsCorrectable M :=
  (isCorrectable_of_card_lt hd F hF).mono hMF

/-! ### The number of logical operators supported on a region -/

/-- The number `g(M)` of independent logical operators supported on `M`: the dimension of the
classes of the normalizer supported on `M`, less that of the classes of the stabilizer
supported on `M` (BT, proof of Lemma 1, the groups `C(S) ∩ P(M)` and `S(M)`). -/
noncomputable def logicalDim (S : StabCode ι) (M : Set ι) : ℕ :=
  finrank F2 (dual S.hat ⊓ supported M : Submodule F2 (Symp ι F2)) -
    finrank F2 (S.hat ⊓ supported M : Submodule F2 (Symp ι F2))

theorem hat_inf_le_dual_inf_set (S : StabCode ι) (M : Set ι) :
    (S.hat ⊓ supported M : Submodule F2 (Symp ι F2)) ≤ dual S.hat ⊓ supported M :=
  inf_le_inf_right _ S.hat_le_dual

theorem finrank_hat_inf_le (S : StabCode ι) (M : Set ι) :
    finrank F2 (S.hat ⊓ supported M : Submodule F2 (Symp ι F2)) ≤
      finrank F2 (dual S.hat ⊓ supported M : Submodule F2 (Symp ι F2)) :=
  Submodule.finrank_mono (S.hat_inf_le_dual_inf_set M)

theorem logicalDim_add (S : StabCode ι) (M : Set ι) :
    S.logicalDim M + finrank F2 (S.hat ⊓ supported M : Submodule F2 (Symp ι F2)) =
      finrank F2 (dual S.hat ⊓ supported M : Submodule F2 (Symp ι F2)) :=
  Nat.sub_add_cancel (S.finrank_hat_inf_le M)

/-- A region is correctable exactly when no logical operator is supported on it, `g(M) = 0`. -/
theorem isCorrectable_iff_logicalDim_eq_zero {S : StabCode ι} {M : Set ι} :
    S.IsCorrectable M ↔ S.logicalDim M = 0 := by
  have h := S.logicalDim_add M
  constructor
  · intro hc
    have : dual S.hat ⊓ supported M = S.hat ⊓ supported M :=
      le_antisymm (le_inf hc inf_le_right) (S.hat_inf_le_dual_inf_set M)
    rw [this] at h
    omega
  · intro h0
    rw [h0, zero_add] at h
    have := Submodule.eq_of_le_of_finrank_eq (S.hat_inf_le_dual_inf_set M) h
    rw [IsCorrectable, ← this]
    exact inf_le_left

/-- The numbers of logical operators supported on a region and on its complement add up to
`2 k`: `g(M) + g(Mᶜ) = 2 k`. -/
theorem logicalDim_add_logicalDim_compl [DecidableEq ι] (S : StabCode ι) (M : Finset ι) :
    S.logicalDim (M : Set ι) + S.logicalDim ((Mᶜ : Finset ι) : Set ι) = 2 * S.numLogical := by
  have h₁ := finrank_dual_inf_supported S.hat M
  have h₂ := finrank_dual_inf_supported S.hat Mᶜ
  rw [compl_compl] at h₂
  have h₃ := S.logicalDim_add (M : Set ι)
  have h₄ := S.logicalDim_add ((Mᶜ : Finset ι) : Set ι)
  have h₅ := S.rank_add_numLogical
  have h₆ := Finset.card_add_card_compl M
  rw [rank] at h₅
  omega

/-- If `M` is correctable then `2 k` independent logical operators are supported on its
complement, `g(Mᶜ) = 2 k` (BPT, the stabilizer form of Fact 1). -/
theorem IsCorrectable.logicalDim_compl [DecidableEq ι] {S : StabCode ι} {M : Finset ι}
    (h : S.IsCorrectable (M : Set ι)) :
    S.logicalDim ((Mᶜ : Finset ι) : Set ι) = 2 * S.numLogical := by
  have := S.logicalDim_add_logicalDim_compl M
  rw [isCorrectable_iff_logicalDim_eq_zero.1 h, zero_add] at this
  exact this

/-- The whole system is correctable exactly when the stabilizer encodes no qubit. -/
theorem isCorrectable_univ_iff {S : StabCode ι} :
    S.IsCorrectable Set.univ ↔ S.numLogical = 0 := by
  classical
  have h := S.logicalDim_add_logicalDim_compl Finset.univ
  have h0 : S.logicalDim (((Finset.univ : Finset ι)ᶜ : Finset ι) : Set ι) = 0 := by
    rw [Finset.compl_univ, Finset.coe_empty, ← isCorrectable_iff_logicalDim_eq_zero]
    exact S.isCorrectable_empty
  rw [Finset.coe_univ, h0, add_zero] at h
  rw [isCorrectable_iff_logicalDim_eq_zero, h]
  omega

end StabCode
