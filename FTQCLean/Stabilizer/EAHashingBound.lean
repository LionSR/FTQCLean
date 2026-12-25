/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Clifford.Counting
import FTQCLean.Stabilizer.EAQECC
import FTQCLean.Stabilizer.HashingBound

/-!
# The entanglement-assisted hashing bound

An entanglement-assisted stabilizer code (`EAQECC`, Gottesman, Section 9.4; Brun–Devetak–Hsieh)
on Alice's `n` qubits is a subspace `V` of the symplectic space with an isotropic radical
`V ⊓ V^⊥` of dimension `s` and `c` hyperbolic pairs, the number of ebits Alice shares with Bob. It
encodes `k = n - s - c` qubits; the syndrome of an Alice-only error `e` is its class modulo `V^⊥`,
and a correction `e'` is successful when `e - e' ∈ V ⊓ V^⊥` (it is then a stabilizer of the
Brun–Devetak–Hsieh code on `n + c` qubits: `EAQECC.embedAlice_sub_mem_hat_iff`).

This file proves the **entanglement-assisted hashing bound**: on the independent Pauli channel
`q`, EA stabilizer codes with maximum-likelihood decoding achieve every pair of rates `(R, E)`
(logical qubits and ebits per channel use) with `R + E ≤ 1` and

`R - E < 1 - H₂(q)`,

so each ebit per channel use buys one extra qubit of rate over the hashing bound
`1 - H₂(q)` of `FTQCLean.Stabilizer.HashingBound`; with maximal assistance, `E = 1 - R`, every
rate `R < 1 - H₂(q)/2` is achievable (the entanglement-assisted quantum capacity of a Pauli
channel).

The proof is the random-coding argument of the unassisted hashing bound, run over the EA codes
of type `(s, c)`:

* **Counting.** The isometries of the symplectic form act transitively on nonzero vectors
  (`LinearMap.BilinForm.exists_isometry_apply_eq`) and preserve the type of a code, its dual and
  its radical, so a nonzero error `v` is an undetected nontrivial logical error
  (`v ∈ V^⊥ \ (V ⊓ V^⊥)`) for the same number `C` of codes of each type. Double counting the
  pairs `(V, v)` gives `(4^n - 1) C = N (2^{2n - s - 2c} - 2^s)`
  (`EAQECC.card_sub_one_mul_card_confusable`), hence the fraction `C / N` is at most
  `2^{-(s + 2c)}`.
* **Existence.** Codes of every type with `s + c ≤ n` exist, built from a symplectic basis
  (`EAQECC.exists_isEAType`).
* **Typical-set decoding** and the typical set of `FTQCLean.Stabilizer.HashingBound`: some code
  of type `(s, c)` fails with probability at most `Var/(n δ²) + e^{n(H + δ)} 2^{-(s + 2c)}`, and
  `s + 2c = n - k + c`.

All entropies are in natural units: the hypothesis `R log 2 + H(q) < (1 + E) log 2` is
`R - E < 1 - H₂(q)`.

Sources: T. Brun, I. Devetak, M.-H. Hsieh, *Correcting quantum errors with entanglement*,
Science 314 (2006) 436; M.-H. Hsieh, I. Devetak, T. Brun, *General entanglement-assisted quantum
error-correcting codes*, Phys. Rev. A 76 (2007) 062313; M. M. Wilde, M.-H. Hsieh,
*Entanglement-assisted quantum error-correcting codes: the hashing bound*, and M. M. Wilde,
*Quantum Information Theory*, the chapter on entanglement-assisted quantum communication;
C. H. Bennett, P. W. Shor, J. A. Smolin, A. V. Thapliyal, *Entanglement-assisted capacity of a
quantum channel and the reverse Shannon theorem*, IEEE Trans. Inf. Theory 48 (2002) 2637, for the
capacity `1 - H₂(q)/2`; D. Gottesman, *Surviving as a Quantum Computer in a Classical World*
(2026 draft), Section 9.4, Section 7.1 (eq. (7.3)) and Chapters 18-19.

## Main definitions

* `EAQECC.IsEAType s c W`: `W` has an `s`-dimensional radical and dimension `s + 2c`.

## Main statements

* `EAQECC.dual_map_of_isometry`, `EAQECC.radical_map_of_isometry`: isometries transport duals
  and radicals.
* `EAQECC.card_confusable_eq`, `EAQECC.card_sub_one_mul_card_confusable`,
  `EAQECC.card_confusable_mul_le`: the counting of eq. (7.3) for EA codes.
* `EAQECC.exists_isEAType`: EA codes of every type `(s, c)` with `s + c ≤ n`.
* `EAQECC.embedAlice_sub_mem_hat_iff`, `EAQECC.embedAlice_sub_mem_dual_hat_iff`: the decoding
  conditions are those of the Brun–Devetak–Hsieh stabilizer code for Alice-only errors.
* `EAQECC.exists_sum_confusable_le`, `EAQECC.exists_succProb_ge`,
  `EAQECC.exists_succProb_iidPauli`: random EA codes.
* `EAQECC.ea_hashing_bound`: **the EA hashing bound** `R - E < 1 - H₂(q)`.
* `EAQECC.ea_hashing_bound_maximal`: every rate `R < 1 - H₂(q)/2` with maximal assistance.
* `EAQECC.ea_hashing_bound_depolarizing`: the depolarizing channel.
-/

open Finset Module
open LinearMap (BilinForm)

namespace EAQECC

open CosetDecoding IIDProb StabCode

variable {ι : Type*} [Fintype ι]

/-! ### Isometries and the types of EA codes -/

section Isometry

variable {f : Symp ι F2 ≃ₗ[F2] Symp ι F2}

/-- An isometry of the symplectic form maps the dual of a subspace to the dual of its image. -/
theorem dual_map_of_isometry (hf : ∀ a b, Symp.form (f a) (f b) = Symp.form a b)
    (W : Submodule F2 (Symp ι F2)) :
    Symp.dual (W.map (f : Symp ι F2 →ₗ[F2] Symp ι F2)) =
      (Symp.dual W).map (f : Symp ι F2 →ₗ[F2] Symp ι F2) := by
  ext x
  have h := BilinForm.mem_orthogonal_map_iff hf W (f.symm x)
  rw [LinearEquiv.apply_symm_apply] at h
  rw [Submodule.mem_map_equiv]
  exact h

/-- An isometry of the symplectic form maps the radical of a subspace to the radical of its
image. -/
theorem radical_map_of_isometry (hf : ∀ a b, Symp.form (f a) (f b) = Symp.form a b)
    (W : Submodule F2 (Symp ι F2)) :
    Symp.radical (W.map (f : Symp ι F2 →ₗ[F2] Symp ι F2)) =
      (Symp.radical W).map (f : Symp ι F2 →ₗ[F2] Symp ι F2) := by
  rw [Symp.radical, Symp.radical, dual_map_of_isometry hf,
    Submodule.map_inf _ f.injective]

end Isometry

/-- The subspace `W` is the check space of an EA code of type `(s, c)`: its isotropic radical
`W ⊓ W^⊥` has dimension `s` and `W` has dimension `s + 2c`, that is, `c` hyperbolic pairs
(`c` ebits). -/
def IsEAType (s c : ℕ) (W : Submodule F2 (Symp ι F2)) : Prop :=
  finrank F2 (Symp.radical W) = s ∧ finrank F2 W = s + 2 * c

theorem isoRank_ebits_of_isEAType {s c : ℕ} {C : EAQECC ι} (h : IsEAType s c C.V) :
    C.isoRank = s ∧ C.ebits = c := by
  have h1 := Symp.finrank_eq_radical_add_two_mul_ebitNum C.V
  refine ⟨h.1, ?_⟩
  rw [ebits]
  have := h.2
  have := h.1
  omega

theorem isEAType_of_eq {s c : ℕ} {C : EAQECC ι} (hs : C.isoRank = s) (hc : C.ebits = c) :
    IsEAType s c C.V := by
  refine ⟨hs, ?_⟩
  rw [← hs, ← hc]
  exact (C.isoRank_add_two_mul_ebits).symm

/-! ### Counting the codes for which an error is a nontrivial logical operator -/

section Counting

/-- **All nonzero errors are confusable for the same number of EA codes of a given type**: the
isometries of the symplectic form act transitively on nonzero vectors. -/
theorem card_confusable_eq {u v : Symp ι F2} (hu : u ≠ 0) (hv : v ≠ 0) (s c : ℕ) :
    Nat.card {W : Submodule F2 (Symp ι F2) //
        IsEAType s c W ∧ u ∈ Symp.dual W ∧ u ∉ Symp.radical W} =
      Nat.card {W : Submodule F2 (Symp ι F2) //
        IsEAType s c W ∧ v ∈ Symp.dual W ∧ v ∉ Symp.radical W} := by
  obtain ⟨f, hf, rfl⟩ := BilinForm.exists_isometry_apply_eq Symp.form_nondegenerate
    Symp.form_isAlt hu hv
  have hfin : ∀ W : Submodule F2 (Symp ι F2),
      finrank F2 ((Submodule.orderIsoMapComap f) W) = finrank F2 W := fun W =>
    LinearEquiv.finrank_map_eq f W
  have hrad : ∀ W : Submodule F2 (Symp ι F2),
      finrank F2 (Symp.radical ((Submodule.orderIsoMapComap f) W)) =
        finrank F2 (Symp.radical W) := fun W => by
    rw [Submodule.orderIsoMapComap_apply, radical_map_of_isometry hf]
    exact LinearEquiv.finrank_map_eq f _
  refine Nat.card_congr (Equiv.subtypeEquiv (Submodule.orderIsoMapComap f).toEquiv fun W => ?_)
  simp only [RelIso.coe_fn_toEquiv, IsEAType, hfin, hrad, Submodule.orderIsoMapComap_apply,
    radical_map_of_isometry hf, dual_map_of_isometry hf, BilinForm.mem_map_equiv_apply_iff]

/-- The dual of an EA check space of dimension `d` with radical of dimension `s` contains
`2^{2n - d} - 2^s` vectors outside the radical: the nontrivial logical operators. -/
theorem card_dual_diff_radical (W : Submodule F2 (Symp ι F2)) :
    Nat.card {u : Symp ι F2 // u ∈ Symp.dual W ∧ u ∉ Symp.radical W} =
      2 ^ (2 * Fintype.card ι - finrank F2 W) - 2 ^ finrank F2 (Symp.radical W) := by
  have h := BilinForm.card_and_not_add_card (fun u => u ∈ Symp.dual W)
    (fun u => u ∈ Symp.radical W) (fun u hu => Symp.radical_le_dual W hu)
  have h1 : Nat.card {u // u ∈ Symp.dual W} =
      2 ^ (2 * Fintype.card ι - finrank F2 W) := by
    have h3 := BilinForm.card_submodule (Symp.dual W)
    have h4 := Symp.finrank_add_finrank_dual W
    rw [Nat.card_zmod, show finrank F2 (Symp.dual W) = 2 * Fintype.card ι - finrank F2 W by
      omega] at h3
    exact h3
  have h2 : Nat.card {u // u ∈ Symp.radical W} = 2 ^ finrank F2 (Symp.radical W) := by
    have h3 := BilinForm.card_submodule (Symp.radical W)
    rw [Nat.card_zmod] at h3
    exact h3
  rw [h1, h2] at h
  omega

/-- **Double counting for EA codes** (the analogue of Gottesman's eq. (7.3)): with `N` the number
of EA codes of type `(s, c)` and `C` the number of them for which a fixed nonzero `v` is a
nontrivial logical operator, `(4^n - 1) C = N (2^{2n - s - 2c} - 2^s)`. -/
theorem card_sub_one_mul_card_confusable {v : Symp ι F2} (hv : v ≠ 0) (s c : ℕ) :
    (4 ^ Fintype.card ι - 1) * Nat.card {W : Submodule F2 (Symp ι F2) //
        IsEAType s c W ∧ v ∈ Symp.dual W ∧ v ∉ Symp.radical W} =
      Nat.card {W : Submodule F2 (Symp ι F2) // IsEAType s c W} *
        (2 ^ (2 * Fintype.card ι - (s + 2 * c)) - 2 ^ s) := by
  classical
  have : Finite (Submodule F2 (Symp ι F2)) := Finite.of_injective _ SetLike.coe_injective
  let _ : Fintype (Submodule F2 (Symp ι F2)) := Fintype.ofFinite _
  let R : Submodule F2 (Symp ι F2) → Symp ι F2 → Prop := fun W u =>
    IsEAType s c W ∧ (u ∈ Symp.dual W ∧ u ∉ Symp.radical W)
  have hsum := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := (univ : Finset (Submodule F2 (Symp ι F2)))) (t := (univ : Finset (Symp ι F2))) (r := R)
  have hleft : ∀ W : Submodule F2 (Symp ι F2), #((univ : Finset (Symp ι F2)).bipartiteAbove R W) =
      if IsEAType s c W then 2 ^ (2 * Fintype.card ι - (s + 2 * c)) - 2 ^ s else 0 := by
    intro W
    split_ifs with hW
    · simp only [bipartiteAbove, R, hW, true_and]
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, card_dual_diff_radical, hW.1,
        hW.2]
    · simp [bipartiteAbove, R, hW]
  have hright : ∀ u : Symp ι F2,
      #((univ : Finset (Submodule F2 (Symp ι F2))).bipartiteBelow R u) =
        if u = 0 then 0 else Nat.card {W : Submodule F2 (Symp ι F2) //
          IsEAType s c W ∧ v ∈ Symp.dual W ∧ v ∉ Symp.radical W} := by
    intro u
    split_ifs with hu
    · subst hu
      simp [bipartiteBelow, R]
    · rw [← card_confusable_eq hu hv s c, Nat.card_eq_fintype_card, Fintype.card_subtype,
        bipartiteBelow]
  rw [sum_congr rfl fun W _ => hleft W, sum_congr rfl fun u _ => hright u, sum_ite, sum_ite,
    sum_const_zero, sum_const_zero, add_zero, zero_add, sum_const, sum_const, smul_eq_mul,
    smul_eq_mul, filter_ne', card_erase_of_mem (mem_univ _), card_univ,
    ← Nat.card_eq_fintype_card, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card] at hsum
  have hcard : Fintype.card (Symp ι F2) = 4 ^ Fintype.card ι := by
    rw [Fintype.card_fun, Fintype.card_sum, ZMod.card, ← two_mul, pow_mul]
    norm_num
  rw [hcard, Nat.card_eq_fintype_card (α := ι)] at hsum
  exact hsum.symm

omit [Fintype ι] in
/-- On no qubits the only Pauli class is `0`. -/
theorem card_pos_of_ne_zero [Fintype ι] {v : Symp ι F2} (hv : v ≠ 0) : 0 < Fintype.card ι := by
  by_contra h
  have : IsEmpty ι := Fintype.card_eq_zero_iff.1 (by omega)
  exact hv (StabCode.eq_zero_of_isEmpty v)

/-- **The fraction of EA codes of type `(s, c)` for which a nonzero error is a nontrivial logical
operator is at most `2^{-(s + 2c)}`.** -/
theorem card_confusable_mul_le {v : Symp ι F2} (hv : v ≠ 0) {s c : ℕ}
    (hd : s + 2 * c ≤ 2 * Fintype.card ι) :
    Nat.card {W : Submodule F2 (Symp ι F2) //
        IsEAType s c W ∧ v ∈ Symp.dual W ∧ v ∉ Symp.radical W} * 2 ^ (s + 2 * c) ≤
      Nat.card {W : Submodule F2 (Symp ι F2) // IsEAType s c W} := by
  set n := Fintype.card ι
  set C := Nat.card {W : Submodule F2 (Symp ι F2) //
    IsEAType s c W ∧ v ∈ Symp.dual W ∧ v ∉ Symp.radical W}
  set N := Nat.card {W : Submodule F2 (Symp ι F2) // IsEAType s c W}
  have h := card_sub_one_mul_card_confusable hv s c
  have hn := card_pos_of_ne_zero hv
  have h4 : 2 ≤ 4 ^ n := by
    calc 2 ≤ 4 ^ 1 := by norm_num
      _ ≤ 4 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have hexp : 2 ^ (2 * n - (s + 2 * c)) * 2 ^ (s + 2 * c) = 4 ^ n := by
    rw [← pow_add, Nat.sub_add_cancel hd, pow_mul]
    norm_num
  have hs1 : 1 ≤ 2 ^ s * 2 ^ (s + 2 * c) := Nat.one_le_iff_ne_zero.2 (by positivity)
  have key : (4 ^ n - 1) * (C * 2 ^ (s + 2 * c)) ≤ (4 ^ n - 1) * N := by
    calc (4 ^ n - 1) * (C * 2 ^ (s + 2 * c)) = (4 ^ n - 1) * C * 2 ^ (s + 2 * c) := by ring
      _ = N * ((2 ^ (2 * n - (s + 2 * c)) - 2 ^ s) * 2 ^ (s + 2 * c)) := by rw [h]; ring
      _ = N * (4 ^ n - 2 ^ s * 2 ^ (s + 2 * c)) := by rw [Nat.sub_mul, hexp]
      _ ≤ N * (4 ^ n - 1) := Nat.mul_le_mul_left _ (Nat.sub_le_sub_left hs1 _)
      _ = (4 ^ n - 1) * N := Nat.mul_comm _ _
  exact Nat.le_of_mul_le_mul_left key (by omega)

end Counting

/-! ### Existence of EA codes of every type -/

section Existence

/-- **EA codes of every type exist**: for `s + c ≤ n` there is a check space with an
`s`-dimensional radical and `c` hyperbolic pairs, spanned by `s + c` of the `x`'s and `c` of the
`z`'s of a symplectic basis. -/
theorem exists_isEAType {s c : ℕ} (hsc : s + c ≤ Fintype.card ι) :
    ∃ W : Submodule F2 (Symp ι F2), IsEAType s c W := by
  classical
  set n := Fintype.card ι
  let e : Fin n ≃ ι := (Fintype.equivFin ι).symm
  let x : Fin n → Symp ι F2 := fun j => Symp.mk (Pi.single (e j) 1) 0
  let z : Fin n → Symp ι F2 := fun j => Symp.mk 0 (Pi.single (e j) 1)
  have hfam : (Symp.form (ι := ι) (K := F2)).IsSymplecticFamily x z :=
    Symp.isSymplecticFamily_single.comp e.injective
  have hA := Symp.form_isAlt (ι := ι) (K := F2)
  let a : Fin s → Fin n := fun k => ⟨k, by omega⟩
  let b : Fin c → Fin n := fun i => ⟨s + i, by omega⟩
  have hab : ∀ k i, a k ≠ b i := fun k i h => by
    have := congrArg Fin.val h
    simp only [a, b] at this
    omega
  have hb : Function.Injective b := fun i j h => Fin.ext (by
    have := congrArg Fin.val h
    simp only [b] at this
    omega)
  have ha : Function.Injective a := fun i j h => Fin.ext (by
    have := congrArg Fin.val h
    simpa [a] using this)
  have hneg : (-1 : F2) = 1 := rfl
  let g : Fin s ⊕ (Fin c ⊕ Fin c) → Fin n ⊕ Fin n :=
    Sum.elim (fun k => Sum.inl (a k)) (Sum.elim (fun i => Sum.inl (b i)) fun i => Sum.inr (b i))
  have hg : Function.Injective g := by
    rintro (k | i | i) (l | j | j) h <;> simp only [g, Sum.elim_inl, Sum.elim_inr,
      Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h
    · rw [ha h]
    · exact absurd h (hab k j)
    · exact absurd h.symm (hab l i)
    · rw [hb h]
    · rw [hb h]
  have hcomp : Sum.elim (x ∘ a) (Sum.elim (x ∘ b) (z ∘ b)) = Sum.elim x z ∘ g := by
    funext y
    rcases y with k | i | i <;> rfl
  let B := Symp.DarbouxBasis.ofRelations (x ∘ a) (x ∘ b) (z ∘ b)
    (fun k l => hfam.apply_x_x _ _) (fun i j => hfam.apply_x_x _ _)
    (fun i j => hfam.apply_z_z _ _)
    (fun i j => by
      simp only [Function.comp_apply, hfam.apply_x_z hA, hb.eq_iff, hneg])
    (fun i k => hfam.apply_x_x _ _)
    (fun i k => by
      simp only [Function.comp_apply, hfam.apply_z_x, (hab k i).symm, reduceIte])
    (by rw [hcomp]; exact (hfam.linearIndependent hA).comp g hg)
  exact ⟨_, B.iso_card_eq.symm, B.finrank_eq⟩

end Existence

/-! ### Decoding conditions and the Brun–Devetak–Hsieh code -/

section Extended

/-- A correction `e'` of an Alice-only error `e` succeeds for the EA code exactly when the residual
`e - e'` (on Alice's qubits, the identity on Bob's) is a stabilizer of the Brun–Devetak–Hsieh
stabilizer code `C.extendedStabCode` on `n + c` qubits. -/
theorem embedAlice_sub_mem_hat_iff (C : EAQECC ι) (e e' : Symp ι F2) :
    (Symp.embedAlice (e - e') : Symp (ι ⊕ Fin C.ebits) F2) ∈ C.extendedStabCode.hat ↔
      e - e' ∈ C.radical.toAddSubgroup :=
  C.embedAlice_mem_extendedStabCode_hat (e - e')

/-- Two Alice-only errors have the same syndrome for the Brun–Devetak–Hsieh code exactly when they
differ by an element of `V^⊥`. -/
theorem embedAlice_sub_mem_dual_hat_iff (C : EAQECC ι) (e e' : Symp ι F2) :
    (Symp.embedAlice (e - e') : Symp (ι ⊕ Fin C.ebits) F2) ∈
        Symp.dual C.extendedStabCode.hat ↔ e - e' ∈ (Symp.dual C.V).toAddSubgroup :=
  C.embedAlice_mem_dual_extendedStabCode_hat (e - e')

end Extended

/-! ### Random EA codes -/

section Random

variable [DecidableEq ι]

/-- **Random EA codes against a typical set.** For every distribution `p` of Alice-only Pauli
errors, every set `T` and every type `(s, c)` with `s + c ≤ n`, some EA code of type `(s, c)` has
`∑_{e ∈ T} p e · #{f ∈ T : f - e ∈ V^⊥ \ (V ⊓ V^⊥)} ≤ |T| / 2^{s + 2c}`. -/
theorem exists_sum_confusable_le {s c : ℕ} (hsc : s + c ≤ Fintype.card ι)
    {p : Symp ι F2 → ℝ} (hp : ∀ v, 0 ≤ p v) (hp1 : ∑ v, p v = 1) (T : Finset (Symp ι F2)) :
    ∃ C : EAQECC ι, C.isoRank = s ∧ C.ebits = c ∧
      ∑ e ∈ T, p e * (confusableCount C.radical.toAddSubgroup (Symp.dual C.V).toAddSubgroup T e : ℝ)
        ≤ #T / 2 ^ (s + 2 * c) := by
  classical
  have : Finite (Submodule F2 (Symp ι F2)) := Finite.of_injective _ SetLike.coe_injective
  let _ : Fintype (Submodule F2 (Symp ι F2)) := Fintype.ofFinite _
  set d := s + 2 * c
  have hd : d ≤ 2 * Fintype.card ι := by omega
  set 𝒞 : Finset (Submodule F2 (Symp ι F2)) := univ.filter fun W => IsEAType s c W with h𝒞def
  have h𝒞 : #𝒞 = Nat.card {W : Submodule F2 (Symp ι F2) // IsEAType s c W} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  set P : Symp ι F2 → Symp ι F2 → Submodule F2 (Symp ι F2) → Prop := fun e f W =>
    f - e ∈ (Symp.dual W).toAddSubgroup ∧ f - e ∉ (Symp.radical W).toAddSubgroup with hPdef
  have hpair : ∀ e f : Symp ι F2, #(𝒞.filter (P e f)) * 2 ^ d ≤ #𝒞 := by
    intro e f
    by_cases hfe : f - e = 0
    · have : 𝒞.filter (P e f) = ∅ := by
        refine Finset.filter_eq_empty_iff.2 fun W _ h => h.2 ?_
        rw [hfe]
        exact zero_mem _
      rw [this, card_empty, zero_mul]
      exact Nat.zero_le _
    · have h := card_confusable_mul_le hfe hd
      have hc : #(𝒞.filter (P e f)) = Nat.card {W : Submodule F2 (Symp ι F2) //
          IsEAType s c W ∧ f - e ∈ Symp.dual W ∧ f - e ∉ Symp.radical W} := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype, h𝒞def, Finset.filter_filter]
        rfl
      rw [hc, h𝒞]
      exact h
  have hsum : ∀ e, (∑ W ∈ 𝒞, confusableCount (Symp.radical W).toAddSubgroup
      (Symp.dual W).toAddSubgroup T e) * 2 ^ d ≤ #T * #𝒞 := by
    intro e
    have : ∑ W ∈ 𝒞, confusableCount (Symp.radical W).toAddSubgroup
        (Symp.dual W).toAddSubgroup T e = ∑ f ∈ T, #(𝒞.filter (P e f)) := by
      simp only [confusableCount, Finset.card_filter]
      exact Finset.sum_comm
    rw [this, Finset.sum_mul]
    calc ∑ f ∈ T, #(𝒞.filter (P e f)) * 2 ^ d ≤ ∑ _f ∈ T, #𝒞 :=
          Finset.sum_le_sum fun f _ => hpair e f
      _ = #T * #𝒞 := by rw [Finset.sum_const, smul_eq_mul]
  have hsumR : ∀ e, (∑ W ∈ 𝒞, (confusableCount (Symp.radical W).toAddSubgroup
      (Symp.dual W).toAddSubgroup T e : ℝ)) ≤ #T * #𝒞 / 2 ^ d := by
    intro e
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast hsum e
  have hpT : ∑ e ∈ T, p e ≤ 1 :=
    hp1 ▸ Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun v _ _ => hp v
  have hne : 𝒞.Nonempty := by
    obtain ⟨W, hW⟩ := exists_isEAType hsc
    exact ⟨W, Finset.mem_filter.2 ⟨Finset.mem_univ _, hW⟩⟩
  have htot : ∑ W ∈ 𝒞, ∑ e ∈ T, p e * (confusableCount (Symp.radical W).toAddSubgroup
      (Symp.dual W).toAddSubgroup T e : ℝ) ≤ ∑ _W ∈ 𝒞, (#T / 2 ^ d : ℝ) := by
    rw [Finset.sum_comm, Finset.sum_const, nsmul_eq_mul]
    calc ∑ e ∈ T, ∑ W ∈ 𝒞, p e * (confusableCount (Symp.radical W).toAddSubgroup
          (Symp.dual W).toAddSubgroup T e : ℝ)
        = ∑ e ∈ T, p e * ∑ W ∈ 𝒞, (confusableCount (Symp.radical W).toAddSubgroup
          (Symp.dual W).toAddSubgroup T e : ℝ) := by simp_rw [Finset.mul_sum]
      _ ≤ ∑ e ∈ T, p e * (#T * #𝒞 / 2 ^ d) :=
          Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (hsumR e) (hp e)
      _ = (∑ e ∈ T, p e) * (#T * #𝒞 / 2 ^ d) := by rw [Finset.sum_mul]
      _ ≤ 1 * (#T * #𝒞 / 2 ^ d) :=
          mul_le_mul_of_nonneg_right hpT (by positivity)
      _ = #𝒞 * (#T / 2 ^ d) := by ring
  obtain ⟨W, hW𝒞, hW⟩ := Finset.exists_le_of_sum_le hne htot
  obtain ⟨hs, hc⟩ := isoRank_ebits_of_isEAType (C := ⟨W⟩) (Finset.mem_filter.1 hW𝒞).2
  exact ⟨⟨W⟩, hs, hc, hW⟩

/-- **Random EA codes with maximum-likelihood decoding.** For every distribution `p` of
Alice-only errors, every set `T` and every type `(s, c)` with `s + c ≤ n`, some EA code of type
`(s, c)` is decoded, by every maximum-likelihood decoder for any syndrome map whose fibres are
the cosets of `V^⊥`, with success probability at least `p(T) - |T| / 2^{s + 2c}`. -/
theorem exists_succProb_ge {s c : ℕ} (hsc : s + c ≤ Fintype.card ι)
    {p : Symp ι F2 → ℝ} (hp : ∀ v, 0 ≤ p v) (hp1 : ∑ v, p v = 1) (T : Finset (Symp ι F2)) :
    ∃ C : EAQECC ι, C.isoRank = s ∧ C.ebits = c ∧
      ∀ {Syn : Type} [Finite Syn] (σ : Symp ι F2 → Syn),
        (∀ u v, σ u = σ v ↔ u - v ∈ (Symp.dual C.V).toAddSubgroup) →
        ∀ Q : Syn → Symp ι F2, IsMaxLikelihood C.radical.toAddSubgroup σ p Q →
          ∑ e ∈ T, p e - #T / 2 ^ (s + 2 * c) ≤ succProb C.radical.toAddSubgroup σ p Q := by
  obtain ⟨C, hs, hc, hC⟩ := exists_sum_confusable_le hsc hp hp1 T
  refine ⟨C, hs, hc, fun σ hσ Q hQ => ?_⟩
  have h1 := sum_sub_le_succProb_typicalDecoder (S := C.radical.toAddSubgroup) hσ hp T
  have h2 := succProb_le_of_isMaxLikelihood hσ
    (fun x hx => Symp.radical_le_dual C.V hx) hp hQ (typicalDecoder σ T)
  linarith

/-- **Finite-length EA hashing estimate.** On the independent Pauli channel `q` on `n ≥ 1`
qubits, for every type `(s, c)` with `s + c ≤ n` and every `δ > 0`, some EA code of type `(s, c)`
fails under maximum-likelihood decoding with probability at most
`Var / (n δ²) + e^{n (H(q) + δ)} / 2^{s + 2c}`. -/
theorem exists_succProb_iidPauli {s c : ℕ} (hsc : s + c ≤ Fintype.card ι)
    (hn : 0 < Fintype.card ι) {q : F2 × F2 → ℝ} (hq : ∀ a, 0 ≤ q a) (hq1 : ∑ a, q a = 1)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : EAQECC ι, C.isoRank = s ∧ C.ebits = c ∧
      ∀ {Syn : Type} [Finite Syn] (σ : Symp ι F2 → Syn),
        (∀ u v, σ u = σ v ↔ u - v ∈ (Symp.dual C.V).toAddSubgroup) →
        ∀ Q : Syn → Symp ι F2, IsMaxLikelihood C.radical.toAddSubgroup σ (iidPauli q) Q →
          1 - surprisalVar q / (Fintype.card ι * δ ^ 2) -
              Real.exp (Fintype.card ι * (DiscreteEntropy.H q + δ)) / 2 ^ (s + 2 * c) ≤
            succProb C.radical.toAddSubgroup σ (iidPauli q) Q := by
  set T : Finset (Symp ι F2) := (typicalSet (ι := ι) q δ).map sympEquivPi.symm.toEmbedding
  obtain ⟨C, hs, hc, hC⟩ := exists_succProb_ge hsc (iidPauli_nonneg hq) (sum_iidPauli hq1) T
  refine ⟨C, hs, hc, fun σ hσ Q hQ => le_trans ?_ (hC σ hσ Q hQ)⟩
  have hcomp : 1 - surprisalVar q / (Fintype.card ι * δ ^ 2) ≤ ∑ e ∈ T, iidPauli q e := by
    refine le_trans (sum_typicalSet_ge hq hq1 hδ hn) (le_of_eq ?_)
    rw [Finset.sum_map]
    simp only [Equiv.coe_toEmbedding, iidPauli_eq, Equiv.apply_symm_apply]
  have hcard : (#T : ℝ) ≤ Real.exp (Fintype.card ι * (DiscreteEntropy.H q + δ)) := by
    rw [Finset.card_map]
    exact card_typicalSet_le hq hq1 δ
  have h3 : (#T : ℝ) / 2 ^ (s + 2 * c) ≤
      Real.exp (Fintype.card ι * (DiscreteEntropy.H q + δ)) / 2 ^ (s + 2 * c) :=
    div_le_div_of_nonneg_right hcard (by positivity)
  linarith

end Random

/-! ### The entanglement-assisted hashing bound -/

section Hashing

/-- **The entanglement-assisted hashing bound** (Brun–Devetak–Hsieh 2006; Wilde–Hsieh): on the
independent Pauli channel `q`, EA stabilizer codes with maximum-likelihood decoding achieve every
pair of rates `(R, E)`, `R` logical qubits and `E` ebits per channel use, with `R + E ≤ 1` and
`R - E < 1 - H₂(q)`. Precisely, if `R, E ≥ 0`, `R + E ≤ 1` and
`R log 2 + H(q) < (1 + E) log 2` (entropy in natural units), then for every `ε > 0` and all
sufficiently large `n` there is an EA code on `n` qubits with `k ≥ R n` logical qubits using
`c ≤ E n` ebits on which every maximum-likelihood decoder succeeds with probability at least
`1 - ε`. Each ebit per channel use thus raises the achievable rate above the hashing bound
`1 - H₂(q)` (`StabCode.hashing_bound`) by one qubit per channel use. -/
theorem ea_hashing_bound {q : F2 × F2 → ℝ} (hq : ∀ a, 0 ≤ q a) (hq1 : ∑ a, q a = 1)
    {R E : ℝ} (hR0 : 0 ≤ R) (hE0 : 0 ≤ E) (hRE : R + E ≤ 1)
    (hR : R * Real.log 2 + DiscreteEntropy.H q < (1 + E) * Real.log 2) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ C : EAQECC (Fin n), R * n ≤ C.numLogical ∧ (C.ebits : ℝ) ≤ E * n ∧
      ∀ {Syn : Type} [Finite Syn] (σ : Symp (Fin n) F2 → Syn),
        (∀ u v, σ u = σ v ↔ u - v ∈ (Symp.dual C.V).toAddSubgroup) →
        ∀ Q : Syn → Symp (Fin n) F2, IsMaxLikelihood C.radical.toAddSubgroup σ (iidPauli q) Q →
          1 - ε ≤ succProb C.radical.toAddSubgroup σ (iidPauli q) Q := by
  set H := DiscreteEntropy.H q with hHdef
  set g := (1 + E - R) * Real.log 2 - H with hg
  have hg0 : 0 < g := by rw [hg]; linarith
  set δ := g / 2 with hδdef
  have hδ : 0 < δ := by positivity
  set V := surprisalVar q
  have hV : 0 ≤ V := surprisalVar_nonneg hq
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨⌈16 / (g * ε) + 2 * V / (ε * δ ^ 2)⌉₊ + 1, fun n hn => ?_⟩
  have hn1 : 0 < n := by omega
  have hnR : 16 / (g * ε) + 2 * V / (ε * δ ^ 2) < n := Nat.lt_of_ceil_lt (by omega)
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.2 hn1
  have hRn : 0 ≤ R * n := mul_nonneg hR0 hnpos.le
  have hEn : 0 ≤ E * n := mul_nonneg hE0 hnpos.le
  set k := ⌈R * n⌉₊ with hkdef
  set c := ⌊E * n⌋₊ with hcdef
  have hk1 : (k : ℝ) < R * n + 1 := Nat.ceil_lt_add_one hRn
  have hc1 : (c : ℝ) ≤ E * n := Nat.floor_le hEn
  have hc2 : E * n < c + 1 := Nat.lt_floor_add_one _
  have hkc : k + c ≤ n := by
    have : (k : ℝ) + c < n + 1 := by nlinarith
    exact_mod_cast Nat.lt_succ_iff.1 (by exact_mod_cast this)
  set s := n - k - c with hsdef
  have hsc : s + c ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
  obtain ⟨C, hCs, hCc, hC⟩ := exists_succProb_iidPauli (ι := Fin n) hsc (by simpa using hn1)
    hq hq1 hδ
  have hnum : C.numLogical = k := by
    rw [numLogical, hCs, hCc, Fintype.card_fin]
    omega
  refine ⟨C, ?_, ?_, fun σ hσ Q hQ => le_trans ?_ (hC σ hσ Q hQ)⟩
  · rw [hnum]
    exact Nat.le_ceil _
  · rw [hCc]
    exact hc1
  simp only [Fintype.card_fin]
  -- the atypical errors
  have h1 : V / (n * δ ^ 2) ≤ ε / 2 := by
    have h8 : 0 ≤ 16 / (g * ε) := by positivity
    have hn' : 2 * V / (ε * δ ^ 2) < n := by linarith
    rw [div_lt_iff₀ (by positivity)] at hn'
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  -- the confusable errors
  have h2 : Real.exp (n * (H + δ)) / 2 ^ (s + 2 * c) ≤ ε / 2 := by
    have hd : ((s + 2 * c : ℕ) : ℝ) = n - k + c := by
      have : s + 2 * c + k = n + c := by omega
      have h' : ((s + 2 * c : ℕ) : ℝ) + k = n + c := by exact_mod_cast this
      linarith
    have e1 : Real.exp (n * (H + δ)) / 2 ^ (s + 2 * c) ≤ 4 * Real.exp (-(n * g / 2)) := by
      rw [two_pow_eq_exp, ← Real.exp_sub, hd]
      calc Real.exp (n * (H + δ) - (n - k + c) * Real.log 2)
          ≤ Real.exp (n * (H + δ) - (n - (R * n + 1) + (E * n - 1)) * Real.log 2) := by
            gcongr
            · linarith
        _ = 4 * Real.exp (-(n * g / 2)) := by
            rw [show n * (H + δ) - (n - (R * n + 1) + (E * n - 1)) * Real.log 2 =
              Real.log 4 + -(n * g / 2) by
                rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow, hδdef, hg]; push_cast; ring,
              Real.exp_add, Real.exp_log (by norm_num)]
    have e2 : 4 * Real.exp (-(n * g / 2)) ≤ 8 / (n * g) := by
      have hx : 0 < (n : ℝ) * g / 2 := by positivity
      have hexp : (n : ℝ) * g / 2 + 1 ≤ Real.exp (n * g / 2) := Real.add_one_le_exp _
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
      nlinarith
    have e3 : 8 / (n * g) ≤ ε / 2 := by
      have hn' : 16 / (g * ε) < n := by
        have : 0 ≤ 2 * V / (ε * δ ^ 2) := by positivity
        linarith
      rw [div_lt_iff₀ (by positivity)] at hn'
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  linarith

/-- **Maximal entanglement assistance.** With `E = 1 - R` ebits per channel use, EA stabilizer
codes achieve every rate `R < 1 - H₂(q)/2` on the independent Pauli channel `q` (the
entanglement-assisted quantum capacity of a Pauli channel, Bennett–Shor–Smolin–Thapliyal 2002),
twice the distance of the hashing bound from one. -/
theorem ea_hashing_bound_maximal {q : F2 × F2 → ℝ} (hq : ∀ a, 0 ≤ q a) (hq1 : ∑ a, q a = 1)
    {R : ℝ} (hR0 : 0 ≤ R) (hR : 2 * R * Real.log 2 + DiscreteEntropy.H q < 2 * Real.log 2) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ C : EAQECC (Fin n), R * n ≤ C.numLogical ∧
      (C.ebits : ℝ) ≤ (1 - R) * n ∧
      ∀ {Syn : Type} [Finite Syn] (σ : Symp (Fin n) F2 → Syn),
        (∀ u v, σ u = σ v ↔ u - v ∈ (Symp.dual C.V).toAddSubgroup) →
        ∀ Q : Syn → Symp (Fin n) F2, IsMaxLikelihood C.radical.toAddSubgroup σ (iidPauli q) Q →
          1 - ε ≤ succProb C.radical.toAddSubgroup σ (iidPauli q) Q := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hH : 0 ≤ DiscreteEntropy.H q := entropy_nonneg hq fun a =>
    hq1 ▸ Finset.single_le_sum (fun b _ => hq b) (Finset.mem_univ a)
  have hR1 : R ≤ 1 := by nlinarith
  exact ea_hashing_bound hq hq1 hR0 (by linarith) (by linarith) (by linarith) hε

/-- **The EA hashing bound for the depolarizing channel**: rates `(R, E)` with `R + E ≤ 1` and
`R - E < 1 - h(p) - p log₂ 3` are achievable. -/
theorem ea_hashing_bound_depolarizing {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {R E : ℝ}
    (hR0 : 0 ≤ R) (hE0 : 0 ≤ E) (hRE : R + E ≤ 1)
    (hR : R * Real.log 2 + Real.binEntropy p + p * Real.log 3 < (1 + E) * Real.log 2) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ C : EAQECC (Fin n), R * n ≤ C.numLogical ∧ (C.ebits : ℝ) ≤ E * n ∧
      ∀ {Syn : Type} [Finite Syn] (σ : Symp (Fin n) F2 → Syn),
        (∀ u v, σ u = σ v ↔ u - v ∈ (Symp.dual C.V).toAddSubgroup) →
        ∀ Q : Syn → Symp (Fin n) F2,
          IsMaxLikelihood C.radical.toAddSubgroup σ (iidPauli (depolarizingDist p)) Q →
          1 - ε ≤ succProb C.radical.toAddSubgroup σ (iidPauli (depolarizingDist p)) Q :=
  ea_hashing_bound (depolarizingDist_nonneg hp0 hp1) (sum_depolarizingDist p) hR0 hE0 hRE
    (by rw [entropy_depolarizingDist]; linarith) hε

end Hashing

end EAQECC
