/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Clifford.Counting
import FTQCLean.Clifford.Encoding
import FTQCLean.ForMathlib.Combinatorics.BinomialEntropy
import FTQCLean.Stabilizer.Bounds
import FTQCLean.Stabilizer.Generators

/-!
# Counting stabilizer codes and the sharp quantum Gilbert-Varshamov bound

A stabilizer `S` on `n` qubits is determined by its isotropic subspace `S.hat` of the symplectic
space together with a choice of signs: for an isotropic subspace `V` of dimension `r` there are
exactly `2 ^ r` stabilizers with `S.hat = V`, one for each choice of signs of a basis of
generators. Combined with the count of isotropic subspaces of `FTQCLean.Clifford.Counting` this
evaluates the number `N` of `[[n, k]]` stabilizer codes, which Gottesman's proof of the quantum
Gilbert-Varshamov bound leaves implicit ("we can evaluate `N` exactly if we like, but it is not
necessary for this argument", p. 110):

`N ∏_{i < r} (2^(i+1) - 1) = 2^r ∏_{i < r} (4^(n - i) - 1)`, with `r = n - k`.

For `k = 0` these are the stabilizer states, `2^n ∏_{i = 1}^n (2^i + 1)` of them: `6` on one
qubit, `60` on two and `1080` on three.

The transitivity of the Clifford group on nontrivial Pauli operators gives eq. (7.3) of the book
exactly: every nontrivial error `E` is a logical operator (an element of `N(S) \ S` up to phase)
for the same number `C` of `[[n, k]]` codes, and `(4^n - 1) C = N (2^(n+k) - 2^(n-k))`. From it
follows the sharp form (7.6) of the quantum Gilbert-Varshamov bound,

`2^(n-k) (B - 1) (4^k - 1) < 4^n - 1` with `B = ∑_{j < d} (n choose j) 3^j`

implies the existence of an `[[n, k, d]]` stabilizer code. It implies the form (7.1) proved in
`StabCode.exists_distGE_of_gilbertVarshamov` (that is eqs. (7.7)-(7.8)) and is strictly stronger:
it gives a `[[14, 1, 4]]` code, for which (7.1) fails.

The Clifford group modulo phases acts transitively on the stabilizers with `r` generators, so the
Clifford operations preserving a stabilizer state form a subgroup of index `2^n ∏ (2^i + 1)` in
`Ĉ_n`, of order `2^(n² + n) ∏_{i = 1}^n (2^i - 1)`.

Source: Gottesman, Section 7.1 (Theorem 7.1, eqs. (7.1)-(7.8)), pp. 109-111; Section 3.3
(eq. (3.8)) for the signs; Section 6.4.1 for the transitivity of the Clifford group.

## Main definitions

* `StabCode.ofSigns`: the stabilizer with given classes and given signs of a basis.
* `StabCode.hatEquivSigns`: the stabilizers with `S.hat = V` are the sign choices.

## Main statements

* `StabCode.card_hat_eq`: `2 ^ dim V` stabilizers have `S.hat = V`.
* `StabCode.card_rank_eq_and`: counting stabilizers by a property of their classes.
* `StabCode.card_rank_eq_mul_prod`, `StabCode.card_numLogical_eq_mul_prod`: the number of
  stabilizers with `r` generators, of `[[n, k]]` codes.
* `StabCode.card_rank_eq_card`, `StabCode.card_numLogical_eq_zero`: the number of stabilizer
  states, `6`, `60` and `1080` on one, two and three qubits.
* `StabCode.card_fixer_mul_card_rank_eq`: orbit-stabilizer for the Clifford group acting on
  stabilizer codes (transitively, by `StabCode.exists_mapAut_eq`).
* `StabCode.card_fixer_of_rank_eq_card`: the Clifford operations modulo phases fixing a
  stabilizer state number `2^(n² + n) ∏_{i = 1}^n (2^i - 1)`.
* `StabCode.card_sub_one_mul_card_logical`: eq. (7.3).
* `StabCode.exists_distGE_of_gilbertVarshamov_sharp`: the sharp bound (7.6).
* `StabCode.gilbertVarshamov_sharp_of_le`: (7.1) implies (7.6) (eqs. (7.7)-(7.8)).
* `StabCode.exists_fourteen_one_four`: a `[[14, 1, 4]]` code, beyond the reach of (7.1).
* `StabCode.exists_distGE_of_gilbertVarshamov_entropy`: the entropy form (7.2), for every `n`.
-/

open Module Finset

namespace StabCode

variable {ι : Type*} [Fintype ι]

/-! ### Stabilizers with given classes -/

section Signs

variable (V : Submodule F2 (Symp ι F2))

/-- The generator `± herm (b i)` above the `i`-th vector `b i` of the standard basis of `V`, with
the sign `+` when `s i` holds. -/
noncomputable def signedGen (s : Fin (finrank F2 V) → Bool) (i : Fin (finrank F2 V)) :
    Pauli ι :=
  if s i then Pauli.herm (Module.finBasis F2 V i) else -Pauli.herm (Module.finBasis F2 V i)

variable {V}

@[simp] theorem toSymp_signedGen (s : Fin (finrank F2 V) → Bool) (i : Fin (finrank F2 V)) :
    (signedGen V s i).toSymp = Module.finBasis F2 V i := by
  unfold signedGen
  split_ifs <;> simp [GenPauli.toSymp_neg]

theorem isHermitian_signedGen (s : Fin (finrank F2 V) → Bool) (i : Fin (finrank F2 V)) :
    (signedGen V s i).IsHermitian := by
  rw [Pauli.isHermitian_iff_eq_herm, toSymp_signedGen]
  unfold signedGen
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem span_toSymp_signedGen (s : Fin (finrank F2 V) → Bool) :
    Submodule.span F2 (Set.range fun i => (signedGen V s i).toSymp) = V := by
  have hfun : (fun i => (signedGen V s i).toSymp) = V.subtype ∘ Module.finBasis F2 V :=
    funext fun i => toSymp_signedGen s i
  rw [hfun, Set.range_comp, Submodule.span_image, (Module.finBasis F2 V).span_eq,
    Submodule.map_top, Submodule.range_subtype]

/-- The stabilizer with classes `V` whose generator above the `i`-th basis vector of `V` has the
sign given by `s i` (Gottesman, Section 3.3, p. 47). -/
noncomputable def ofSigns (hV : Symp.IsIsotropic V) (s : Fin (finrank F2 V) → Bool) :
    StabCode ι :=
  ofGenerators (signedGen V s) (isHermitian_signedGen s)
    (fun i j => by
      rw [Pauli.commute_iff, toSymp_signedGen, toSymp_signedGen]
      exact Symp.isIsotropic_iff.1 hV _ (Module.finBasis F2 V i).property _
        (Module.finBasis F2 V j).property)
    (by
      rw [GenPauli.isIndependent_iff]
      have hfun : (fun i => (signedGen V s i).toSymp) = V.subtype ∘ Module.finBasis F2 V :=
        funext fun i => toSymp_signedGen s i
      rw [hfun]
      exact (Module.finBasis F2 V).linearIndependent.map' V.subtype V.ker_subtype)

theorem signedGen_mem_ofSigns (hV : Symp.IsIsotropic V) (s : Fin (finrank F2 V) → Bool)
    (i : Fin (finrank F2 V)) : signedGen V s i ∈ ofSigns hV s :=
  (ofGenerators_isBasis _ _ _ _).isGeneratedBy.mem i

theorem hat_ofSigns (hV : Symp.IsIsotropic V) (s : Fin (finrank F2 V) → Bool) :
    (ofSigns hV s).hat = V :=
  ((ofGenerators_isBasis _ _ _ _).isGeneratedBy.hat_eq).trans (span_toSymp_signedGen s)

open scoped Classical in
/-- The stabilizers whose classes form a given isotropic subspace `V` correspond to the choices
of signs of the generators above a basis of `V`. -/
noncomputable def hatEquivSigns (hV : Symp.IsIsotropic V) :
    {S : StabCode ι // S.hat = V} ≃ (Fin (finrank F2 V) → Bool) where
  toFun S i := decide (Pauli.herm (Module.finBasis F2 V i : Symp ι F2) ∈ S.val)
  invFun s := ⟨ofSigns hV s, hat_ofSigns hV s⟩
  left_inv S := by
    obtain ⟨S, hS⟩ := S
    refine Subtype.ext ?_
    have hmem : ∀ i, signedGen V (fun i => decide (Pauli.herm (Module.finBasis F2 V i :
        Symp ι F2) ∈ S)) i ∈ S := by
      intro i
      unfold signedGen
      by_cases h : Pauli.herm (Module.finBasis F2 V i : Symp ι F2) ∈ S
      · simp [h]
      · have h' : (Module.finBasis F2 V i : Symp ι F2) ∈ S.hat :=
          hS ▸ (Module.finBasis F2 V i).property
        have := mem_or_neg_mem_of_isHermitian (S := S)
          (Pauli.isHermitian_herm (Module.finBasis F2 V i : Symp ι F2))
          (by rwa [Pauli.toSymp_herm])
        simpa [h] using this.resolve_left h
    refine eq_of_le_of_hat_le ?_ (by rw [hS, hat_ofSigns])
    change Subgroup.closure _ ≤ S.toSubgroup
    rw [Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    exact hmem i
  right_inv s := by
    funext i
    have hmem := signedGen_mem_ofSigns hV s i
    unfold signedGen at hmem
    by_cases h : s i
    · simp only [h, ite_true] at hmem
      simp [h, hmem]
    · simp only [h, Bool.false_eq_true, ite_false] at hmem
      have := (ofSigns hV s).neg_notMem hmem
      rw [neg_neg] at this
      simp [h, this]

/-- An isotropic subspace `V` of dimension `r` is the space of classes of exactly `2 ^ r`
stabilizers, one for each choice of the signs of `r` independent generators (Gottesman,
Section 3.3, p. 47). -/
theorem card_hat_eq (hV : Symp.IsIsotropic V) :
    Nat.card {S : StabCode ι // S.hat = V} = 2 ^ finrank F2 V := by
  rw [Nat.card_congr (hatEquivSigns hV), Nat.card_fun, Nat.card_eq_fintype_card (α := Bool),
    Fintype.card_bool, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Every isotropic subspace is the space of classes of some stabilizer. -/
theorem exists_hat_eq (hV : Symp.IsIsotropic V) : ∃ S : StabCode ι, S.hat = V :=
  ⟨ofSigns hV fun _ => true, hat_ofSigns hV _⟩

end Signs

/-! ### The number of stabilizers -/

instance : Finite (StabCode ι) := by
  classical
  have : Finite (Subgroup (Pauli ι)) :=
    Finite.of_injective (fun H : Subgroup (Pauli ι) => (H : Set (Pauli ι))) SetLike.coe_injective
  exact Finite.of_injective _ toSubgroup_injective

/-- The number of stabilizers with `r` generators whose classes have a property `p` is `2 ^ r`
times the number of isotropic subspaces of dimension `r` with the property `p`. -/
theorem card_rank_eq_and (r : ℕ) (p : Submodule F2 (Symp ι F2) → Prop) :
    Nat.card {S : StabCode ι // S.rank = r ∧ p S.hat} =
      2 ^ r * Nat.card {V : Submodule F2 (Symp ι F2) //
        Symp.IsIsotropic V ∧ finrank F2 V = r ∧ p V} := by
  classical
  have : Finite (Submodule F2 (Symp ι F2)) := Finite.of_injective _ SetLike.coe_injective
  let _ : Fintype {V : Submodule F2 (Symp ι F2) //
      Symp.IsIsotropic V ∧ finrank F2 V = r ∧ p V} := Fintype.ofFinite _
  let f : {S : StabCode ι // S.rank = r ∧ p S.hat} →
      {V : Submodule F2 (Symp ι F2) // Symp.IsIsotropic V ∧ finrank F2 V = r ∧ p V} :=
    fun S => ⟨S.val.hat, S.val.isIsotropic_hat, S.property.1, S.property.2⟩
  have hfib : ∀ V, Nat.card {S // f S = V} = 2 ^ r := by
    intro V
    rw [show 2 ^ r = 2 ^ finrank F2 V.val by rw [V.property.2.1], ← card_hat_eq V.property.1]
    exact Nat.card_congr
      { toFun := fun S => ⟨S.val.val, congrArg Subtype.val S.property⟩
        invFun := fun S => ⟨⟨S.val, by rw [rank, S.property]; exact V.property.2.1,
            by rw [S.property]; exact V.property.2.2⟩,
          Subtype.ext S.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [LinearMap.BilinForm.card_eq_sum_card_fiber f, sum_congr rfl fun V _ => hfib V, sum_const,
    card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card, mul_comm]

/-- There are `2 ^ r` times as many stabilizers with `r` generators as isotropic subspaces of
dimension `r`. -/
theorem card_rank_eq (r : ℕ) :
    Nat.card {S : StabCode ι // S.rank = r} =
      2 ^ r * Nat.card {V : Submodule F2 (Symp ι F2) //
        Symp.IsIsotropic V ∧ finrank F2 V = r} := by
  have h := card_rank_eq_and (ι := ι) r fun _ => True
  simp only [and_true] at h
  exact h

/-- The number of isotropic subspaces of dimension `r` of the symplectic space on `n` qubits:
`I_r ∏_{i < r} (2^(i+1) - 1) = ∏_{i < r} (4^(n - i) - 1)`. -/
theorem card_isIsotropic_mul_prod (r : ℕ) :
    Nat.card {V : Submodule F2 (Symp ι F2) // Symp.IsIsotropic V ∧ finrank F2 V = r} *
        ∏ i ∈ range r, (2 ^ (i + 1) - 1) =
      ∏ i ∈ range r, (4 ^ (Fintype.card ι - i) - 1) := by
  have h := LinearMap.BilinForm.card_isotropic_mul_prod' (Symp.form_nondegenerate (ι := ι))
    (Symp.form_isAlt (K := F2)) r
  rw [Symp.finrank_eq, Nat.card_zmod] at h
  have h4 : ∀ i ∈ range r, (2 : ℕ) ^ (2 * Fintype.card ι - 2 * i) - 1 =
      4 ^ (Fintype.card ι - i) - 1 := fun i _ => by
    rw [show 2 * Fintype.card ι - 2 * i = 2 * (Fintype.card ι - i) by omega, pow_mul]
    norm_num
  rw [prod_congr rfl h4] at h
  exact h

/-- The number `N_r` of stabilizers with `r` independent generators on `n` qubits:
`N_r ∏_{i < r} (2^(i+1) - 1) = 2^r ∏_{i < r} (4^(n - i) - 1)` (the number `N` of Gottesman,
Section 7.1, p. 110, for `r = n - k`). -/
theorem card_rank_eq_mul_prod (r : ℕ) :
    Nat.card {S : StabCode ι // S.rank = r} * ∏ i ∈ range r, (2 ^ (i + 1) - 1) =
      2 ^ r * ∏ i ∈ range r, (4 ^ (Fintype.card ι - i) - 1) := by
  rw [card_rank_eq, mul_assoc, card_isIsotropic_mul_prod]

/-- `numLogical = k` means `rank = n - k`. -/
theorem numLogical_eq_iff {S : StabCode ι} {k : ℕ} (hk : k ≤ Fintype.card ι) :
    S.numLogical = k ↔ S.rank = Fintype.card ι - k := by
  have := S.rank_add_numLogical
  omega

/-- The number `N` of `[[n, k]]` stabilizer codes:
`N ∏_{i < n - k} (2^(i+1) - 1) = 2^(n - k) ∏_{i < n - k} (4^(n - i) - 1)` (Gottesman,
Section 7.1, p. 110). -/
theorem card_numLogical_eq_mul_prod {k : ℕ} (hk : k ≤ Fintype.card ι) :
    Nat.card {S : StabCode ι // S.numLogical = k} *
        ∏ i ∈ range (Fintype.card ι - k), (2 ^ (i + 1) - 1) =
      2 ^ (Fintype.card ι - k) *
        ∏ i ∈ range (Fintype.card ι - k), (4 ^ (Fintype.card ι - i) - 1) := by
  rw [← card_rank_eq_mul_prod]
  congr 1
  exact Nat.card_congr (Equiv.subtypeEquivRight fun S => numLogical_eq_iff hk)

/-- The number of stabilizer states on `n` qubits, the stabilizers with `n` independent
generators: `2^n ∏_{i = 1}^n (2^i + 1)`. -/
theorem card_rank_eq_card :
    Nat.card {S : StabCode ι // S.rank = Fintype.card ι} =
      2 ^ Fintype.card ι * ∏ i ∈ range (Fintype.card ι), (2 ^ (i + 1) + 1) := by
  rw [card_rank_eq]
  congr 1
  have h := LinearMap.BilinForm.card_isotropic_half (Symp.form_nondegenerate (ι := ι))
    (Symp.form_isAlt (K := F2)) (n := Fintype.card ι) Symp.finrank_eq
  rw [Nat.card_zmod] at h
  exact h

/-- The stabilizer states on `n` qubits are the stabilizers with no encoded qubit. -/
theorem card_numLogical_eq_zero :
    Nat.card {S : StabCode ι // S.numLogical = 0} =
      2 ^ Fintype.card ι * ∏ i ∈ range (Fintype.card ι), (2 ^ (i + 1) + 1) := by
  rw [← card_rank_eq_card]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun S => by
    rw [numLogical_eq_iff (Nat.zero_le _), Nat.sub_zero])

/-- There are `6` one-qubit stabilizer states, the eigenstates of `X`, `Y` and `Z`. -/
theorem card_stabilizerStates_fin_one :
    Nat.card {S : StabCode (Fin 1) // S.rank = 1} = 6 := by
  have h := card_rank_eq_card (ι := Fin 1)
  rw [Fintype.card_fin] at h
  rw [h]
  decide

/-- There are `60` two-qubit stabilizer states. -/
theorem card_stabilizerStates_fin_two :
    Nat.card {S : StabCode (Fin 2) // S.rank = 2} = 60 := by
  have h := card_rank_eq_card (ι := Fin 2)
  rw [Fintype.card_fin] at h
  rw [h]
  decide

/-- There are `1080` three-qubit stabilizer states. -/
theorem card_stabilizerStates_fin_three :
    Nat.card {S : StabCode (Fin 3) // S.rank = 3} = 1080 := by
  have h := card_rank_eq_card (ι := Fin 3)
  rw [Fintype.card_fin] at h
  rw [h]
  decide

/-- There are `2^n ∏_{i < n} (4^(n - i) - 1) / ∏ (2^(i+1) - 1)` stabilizers with `n - 1`
generators; on two qubits, `[[2, 1]]` codes number `30`. -/
theorem card_numLogical_eq_one_fin_two :
    Nat.card {S : StabCode (Fin 2) // S.numLogical = 1} = 30 := by
  have h := card_numLogical_eq_mul_prod (ι := Fin 2) (k := 1) (by simp)
  simp only [Fintype.card_fin] at h
  norm_num [prod_range_succ] at h
  rwa [Nat.card_eq_fintype_card]

/-- There are `1260` stabilizer codes `[[3, 1]]`. -/
theorem card_numLogical_eq_one_fin_three :
    Nat.card {S : StabCode (Fin 3) // S.numLogical = 1} = 1260 := by
  have h := card_numLogical_eq_mul_prod (ι := Fin 3) (k := 1) (by simp)
  simp only [Fintype.card_fin] at h
  norm_num [prod_range_succ] at h
  rw [Nat.card_eq_fintype_card]
  omega

/-! ### The Clifford group acting on stabilizer codes -/

theorem mapAut_mul_eq_mapAut_mapAut (φ ψ : PauliAut ι) (S : StabCode ι) :
    S.mapAut (φ * ψ) = (S.mapAut ψ).mapAut φ := by
  ext P
  simp [mul_inv_rev]

@[simp] theorem mapAut_one_eq_self (S : StabCode ι) : S.mapAut 1 = S := by
  ext P
  simp

@[simp] theorem rank_mapAut (φ : PauliAut ι) (S : StabCode ι) : (S.mapAut φ).rank = S.rank :=
  rank_map _ _ _

/-- Orbit-stabilizer for the action of the Clifford group modulo phases on stabilizer codes:
since the Clifford group acts transitively on the stabilizers with `r` generators (Gottesman,
Section 6.4.1, `StabCode.exists_mapAut_eq`), the Clifford operations preserving a stabilizer `S`
with `r` generators number `|Ĉ_n| / N_r`. -/
theorem card_fixer_mul_card_rank_eq (S : StabCode ι) :
    Nat.card {φ : PauliAut ι // S.mapAut φ = S} * Nat.card {T : StabCode ι // T.rank = S.rank} =
      Nat.card (PauliAut ι) := by
  classical
  let _ : Fintype {T : StabCode ι // T.rank = S.rank} := Fintype.ofFinite _
  let f : PauliAut ι → {T : StabCode ι // T.rank = S.rank} :=
    fun φ => ⟨S.mapAut φ, rank_mapAut φ S⟩
  have hfib : ∀ T, Nat.card {φ // f φ = T} = Nat.card {φ : PauliAut ι // S.mapAut φ = S} := by
    intro T
    obtain ⟨ψ, hψ⟩ := exists_mapAut_eq T.property.symm
    exact Nat.card_congr
      { toFun := fun φ => ⟨ψ⁻¹ * φ.val, by
          rw [mapAut_mul_eq_mapAut_mapAut,
            show S.mapAut φ.val = T.val from congrArg Subtype.val φ.property, ← hψ,
            ← mapAut_mul_eq_mapAut_mapAut, inv_mul_cancel, mapAut_one_eq_self]⟩
        invFun := fun φ => ⟨ψ * φ.val, Subtype.ext (by
          change S.mapAut (ψ * φ.val) = T.val
          rw [mapAut_mul_eq_mapAut_mapAut, φ.property, hψ])⟩
        left_inv := fun φ => Subtype.ext (mul_inv_cancel_left ψ φ.val)
        right_inv := fun φ => Subtype.ext (inv_mul_cancel_left ψ φ.val) }
  rw [LinearMap.BilinForm.card_eq_sum_card_fiber f, sum_congr rfl fun T _ => hfib T, sum_const,
    card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card, mul_comm]

/-- `4^(i+1) - 1 = (2^(i+1) - 1) (2^(i+1) + 1)`. -/
theorem four_pow_sub_one (i : ℕ) : 4 ^ (i + 1) - 1 = (2 ^ (i + 1) - 1) * (2 ^ (i + 1) + 1) := by
  obtain ⟨b, hb⟩ : ∃ b, 2 ^ (i + 1) = b + 1 :=
    ⟨2 ^ (i + 1) - 1, by have := Nat.one_le_two_pow (n := i + 1); omega⟩
  rw [show (4 : ℕ) ^ (i + 1) = (2 ^ (i + 1)) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num,
    hb, Nat.add_sub_cancel, show (b + 1) ^ 2 = b * (b + 1 + 1) + 1 by ring, Nat.add_sub_cancel]

/-- The Clifford operations modulo phases that preserve a given stabilizer state on `n` qubits
(for instance `|0…0⟩`, with stabilizer generated by the `Z_j`) form a group of order
`2^(n² + n) ∏_{i = 1}^n (2^i - 1)`. On one qubit these are the `4` operations `I`, `Z` and the
two phase gates. -/
theorem card_fixer_of_rank_eq_card {S : StabCode ι} (hS : S.rank = Fintype.card ι) :
    Nat.card {φ : PauliAut ι // S.mapAut φ = S} =
      2 ^ (Fintype.card ι ^ 2 + Fintype.card ι) *
        ∏ i ∈ range (Fintype.card ι), (2 ^ (i + 1) - 1) := by
  have h := card_fixer_mul_card_rank_eq S
  rw [hS, card_rank_eq_card, PauliAut.card_eq_prod] at h
  have key : 2 ^ (Fintype.card ι ^ 2 + 2 * Fintype.card ι) *
      ∏ i ∈ range (Fintype.card ι), (4 ^ (i + 1) - 1) =
        (2 ^ (Fintype.card ι ^ 2 + Fintype.card ι) *
          ∏ i ∈ range (Fintype.card ι), (2 ^ (i + 1) - 1)) *
        (2 ^ Fintype.card ι * ∏ i ∈ range (Fintype.card ι), (2 ^ (i + 1) + 1)) := by
    rw [prod_congr rfl fun i _ => four_pow_sub_one i, prod_mul_distrib,
      show Fintype.card ι ^ 2 + 2 * Fintype.card ι =
        (Fintype.card ι ^ 2 + Fintype.card ι) + Fintype.card ι by ring, pow_add]
    ring
  exact Nat.eq_of_mul_eq_mul_right
    (Nat.mul_pos (Nat.two_pow_pos _) (prod_pos fun i _ => Nat.succ_pos _)) (h.trans key)

/-- On one qubit, `4` Clifford operations modulo phases fix a given stabilizer state. -/
theorem card_fixer_fin_one {S : StabCode (Fin 1)} (hS : S.rank = 1) :
    Nat.card {φ : PauliAut (Fin 1) // S.mapAut φ = S} = 4 := by
  rw [card_fixer_of_rank_eq_card (by rw [hS, Fintype.card_fin])]
  simp

/-! ### The number of codes for which an error is a logical operator: eq. (7.3) -/

/-- Every nontrivial class `v` of Pauli operators is a nontrivial logical operator, that is, lies
in `N̂(S) \ Ŝ`, for the same number `C` of `[[n, k]]` stabilizer codes, and
`(4^n - 1) C = N (2^(n+k) - 2^(n-k))`, where `N` is the number of `[[n, k]]` codes
(Gottesman, eq. (7.3), p. 110). -/
theorem card_sub_one_mul_card_logical {k : ℕ} (hk : k ≤ Fintype.card ι) {v : Symp ι F2}
    (hv : v ≠ 0) :
    (4 ^ Fintype.card ι - 1) *
        Nat.card {S : StabCode ι // S.numLogical = k ∧ v ∈ Symp.dual S.hat ∧ v ∉ S.hat} =
      Nat.card {S : StabCode ι // S.numLogical = k} *
        (2 ^ (Fintype.card ι + k) - 2 ^ (Fintype.card ι - k)) := by
  have h := LinearMap.BilinForm.card_sub_one_mul_card_orthogonal
    (Symp.form_nondegenerate (ι := ι)) (Symp.form_isAlt (K := F2)) hv (Fintype.card ι - k)
  rw [Symp.finrank_eq, Nat.card_zmod, show 2 * Fintype.card ι - (Fintype.card ι - k) =
    Fintype.card ι + k by omega, pow_mul, show (2 : ℕ) ^ 2 = 4 by norm_num] at h
  have h' : (4 ^ Fintype.card ι - 1) * Nat.card {W : Submodule F2 (Symp ι F2) //
        Symp.IsIsotropic W ∧ finrank F2 W = Fintype.card ι - k ∧ v ∈ Symp.dual W ∧ v ∉ W} =
      Nat.card {W : Submodule F2 (Symp ι F2) //
        Symp.IsIsotropic W ∧ finrank F2 W = Fintype.card ι - k} *
        (2 ^ (Fintype.card ι + k) - 2 ^ (Fintype.card ι - k)) := h
  have e1 : Nat.card {S : StabCode ι // S.numLogical = k ∧ v ∈ Symp.dual S.hat ∧ v ∉ S.hat} =
      2 ^ (Fintype.card ι - k) * Nat.card {W : Submodule F2 (Symp ι F2) //
        Symp.IsIsotropic W ∧ finrank F2 W = Fintype.card ι - k ∧ v ∈ Symp.dual W ∧ v ∉ W} := by
    rw [← card_rank_eq_and]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun S => by rw [numLogical_eq_iff hk])
  have e2 : Nat.card {S : StabCode ι // S.numLogical = k} =
      2 ^ (Fintype.card ι - k) * Nat.card {W : Submodule F2 (Symp ι F2) //
        Symp.IsIsotropic W ∧ finrank F2 W = Fintype.card ι - k} := by
    rw [← card_rank_eq]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun S => numLogical_eq_iff hk)
  rw [e1, e2, mul_left_comm, h']
  ring

/-! ### The sharp quantum Gilbert-Varshamov bound -/

/-- `2^(n+k) - 2^(n-k) = 2^(n-k) (4^k - 1)` for `k ≤ n`. -/
theorem two_pow_add_sub_two_pow_sub {n k : ℕ} (hk : k ≤ n) :
    2 ^ (n + k) - 2 ^ (n - k) = 2 ^ (n - k) * (4 ^ k - 1) := by
  rw [mul_tsub, mul_one, show n + k = (n - k) + 2 * k by omega, pow_add, pow_mul]
  norm_num

/-- The sharp quantum Gilbert-Varshamov bound: if
`2^(n-k) (B - 1) (4^k - 1) < 4^n - 1` with `B = ∑_{j < d} (n choose j) 3^j`, there is a
stabilizer code with parameters `[[n, k, d]]` (Gottesman, eq. (7.6), p. 110, "the tightest
version of the quantum Gilbert-Varshamov bound"). -/
theorem exists_distGE_of_gilbertVarshamov_sharp {k d : ℕ} (hk : k ≤ Fintype.card ι)
    (h : 2 ^ (Fintype.card ι - k) * (∑ j ∈ range d, (Fintype.card ι).choose j * 3 ^ j - 1) *
      (4 ^ k - 1) < 4 ^ Fintype.card ι - 1) :
    ∃ S : StabCode ι, S.numLogical = k ∧ S.DistGE d := by
  classical
  set n := Fintype.card ι
  set r := n - k
  set Bd := ∑ j ∈ range d, n.choose j * 3 ^ j
  have : Finite (Submodule F2 (Symp ι F2)) := Finite.of_injective _ SetLike.coe_injective
  let _ : Fintype (Submodule F2 (Symp ι F2)) := Fintype.ofFinite _
  -- the isotropic subspaces of dimension `r`
  let ℐ : Finset (Submodule F2 (Symp ι F2)) :=
    univ.filter fun V => Symp.form.IsTotallyIsotropic V ∧ finrank F2 V = r
  -- those for which `u` is a nontrivial logical operator
  let L : Symp ι F2 → Finset (Submodule F2 (Symp ι F2)) := fun u =>
    univ.filter fun V => Symp.form.IsTotallyIsotropic V ∧ finrank F2 V = r ∧
      u ∈ Symp.form.orthogonal V ∧ u ∉ V
  have hℐ : #ℐ = Nat.card {V : Submodule F2 (Symp ι F2) //
      Symp.form.IsTotallyIsotropic V ∧ finrank F2 V = r} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hL : ∀ u, #(L u) = Nat.card {V : Submodule F2 (Symp ι F2) //
      Symp.form.IsTotallyIsotropic V ∧ finrank F2 V = r ∧
        u ∈ Symp.form.orthogonal V ∧ u ∉ V} := fun u => by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  -- the count (7.3) for each nonzero `u`
  have hC : ∀ u : Symp ι F2, u ≠ 0 → (4 ^ n - 1) * #(L u) = #ℐ * (2 ^ r * (4 ^ k - 1)) := by
    intro u hu
    have h1 := LinearMap.BilinForm.card_sub_one_mul_card_orthogonal
      (Symp.form_nondegenerate (ι := ι)) (Symp.form_isAlt (K := F2)) hu r
    rw [Symp.finrank_eq, Nat.card_zmod, show 2 * n - r = n + k by omega, pow_mul,
      show (2 : ℕ) ^ 2 = 4 by norm_num, two_pow_add_sub_two_pow_sub hk] at h1
    rw [hL, hℐ]
    exact h1
  -- there are isotropic subspaces of dimension `r`
  have hℐpos : 0 < #ℐ := by
    have h1 := card_isIsotropic_mul_prod (ι := ι) r
    rw [hℐ]
    refine Nat.pos_of_ne_zero fun h0 => ?_
    rw [show Nat.card {V : Submodule F2 (Symp ι F2) // Symp.IsIsotropic V ∧ finrank F2 V = r} =
      0 from h0, zero_mul] at h1
    refine (prod_pos fun i hi => ?_).ne' h1.symm
    rw [mem_range] at hi
    exact Nat.sub_pos_of_lt (Nat.one_lt_pow (by omega) (by norm_num))
  -- the nonzero errors of weight less than `d`
  let E : Finset (Symp ι F2) := univ.filter fun u => u ≠ 0 ∧ Symp.weight u < d
  have hE : #E ≤ Bd - 1 := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · have : E = ∅ := by ext u; simp [E]
      rw [this, card_empty]
      exact Nat.zero_le _
    · have hEq : E = (univ.filter fun u : Symp ι F2 => Symp.weight u < d).erase 0 := by
        ext u
        simp [E, and_comm]
      have h0 : (0 : Symp ι F2) ∈ univ.filter fun u : Symp ι F2 => Symp.weight u < d := by
        simpa using hd
      rw [hEq, card_erase_of_mem h0, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
        Symp.card_weight_lt]
  -- the codes that fail
  let Bad : Finset (Submodule F2 (Symp ι F2)) := E.biUnion L
  have hBad : (4 ^ n - 1) * #Bad < (4 ^ n - 1) * #ℐ := by
    calc (4 ^ n - 1) * #Bad
        ≤ (4 ^ n - 1) * ∑ u ∈ E, #(L u) := Nat.mul_le_mul_left _ card_biUnion_le
      _ = ∑ u ∈ E, (4 ^ n - 1) * #(L u) := by rw [mul_sum]
      _ = ∑ _u ∈ E, #ℐ * (2 ^ r * (4 ^ k - 1)) :=
          sum_congr rfl fun u hu => hC u (mem_filter.1 hu).2.1
      _ = #E * (#ℐ * (2 ^ r * (4 ^ k - 1))) := by rw [sum_const, smul_eq_mul]
      _ ≤ (Bd - 1) * (#ℐ * (2 ^ r * (4 ^ k - 1))) := Nat.mul_le_mul_right _ hE
      _ = #ℐ * (2 ^ r * (Bd - 1) * (4 ^ k - 1)) := by ring
      _ < #ℐ * (4 ^ n - 1) := Nat.mul_lt_mul_of_pos_left h hℐpos
      _ = (4 ^ n - 1) * #ℐ := mul_comm _ _
  obtain ⟨V, hVℐ, hVBad⟩ := exists_mem_notMem_of_card_lt_card (lt_of_mul_lt_mul_left' hBad)
  simp only [ℐ, mem_filter, mem_univ, true_and] at hVℐ
  obtain ⟨S, hS⟩ := exists_hat_eq (ι := ι) hVℐ.1
  refine ⟨S, ?_, ?_⟩
  · rw [numLogical_eq_iff hk, rank, hS, hVℐ.2]
  · rw [distGE_iff_symp, hS]
    intro u hu hw
    by_contra huV
    have hu0 : u ≠ 0 := fun h0 => huV (h0 ▸ zero_mem V)
    exact hVBad (mem_biUnion.2 ⟨u, mem_filter.2 ⟨mem_univ _, hu0, hw⟩,
      mem_filter.2 ⟨mem_univ _, hVℐ.1, hVℐ.2, hu, huV⟩⟩)

/-- The usual form (7.1) of the quantum Gilbert-Varshamov bound implies the sharp form (7.6)
when `1 ≤ k ≤ n` (Gottesman, eqs. (7.7)-(7.8), p. 110). -/
theorem gilbertVarshamov_sharp_of_le {n k B : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ n)
    (h : 2 ^ k * B ≤ 2 ^ n) : 2 ^ (n - k) * (B - 1) * (4 ^ k - 1) < 4 ^ n - 1 := by
  set a := 2 ^ (n - k) with ha_def
  set b := 2 ^ k with hb_def
  have ha : 1 ≤ a := Nat.one_le_two_pow
  have hb : 2 ≤ b := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk1
  have hn : 2 ^ n = a * b := by rw [ha_def, hb_def, ← pow_add, Nat.sub_add_cancel hk]
  have h4k : 4 ^ k = b * b := by rw [hb_def, ← mul_pow]; norm_num
  have h4n : 4 ^ n = (a * b) * (a * b) := by rw [← hn, ← mul_pow]; norm_num
  rw [h4k, h4n]
  rw [hn] at h
  have hBa : B ≤ a := by
    rw [mul_comm a] at h
    exact Nat.le_of_mul_le_mul_left h (by omega)
  have hab1 : 2 ≤ a * b := by nlinarith
  have hbb : 4 ≤ b * b := Nat.mul_le_mul hb hb
  have hab : 4 ≤ (a * b) * (a * b) := Nat.mul_le_mul hab1 hab1
  obtain ⟨c, hc⟩ : ∃ c, b * b = c + 4 := ⟨b * b - 4, by omega⟩
  rw [hc]
  rcases Nat.eq_zero_or_pos B with rfl | hB
  · simp only [Nat.zero_sub, mul_zero, zero_mul]
    omega
  · obtain ⟨B', rfl⟩ : ∃ B', B = B' + 1 := ⟨B - 1, by omega⟩
    rw [Nat.add_sub_cancel, show c + 4 - 1 = c + 3 by omega]
    have h1 : a * B' * (c + 3) + 2 ≤ (a * b) * (a * b) - 1 + 1 := by
      rw [Nat.sub_add_cancel (by omega), show (a * b) * (a * b) = a * a * (b * b) by ring, hc]
      have h2 := Nat.mul_le_mul_right (a * (c + 3)) hBa
      nlinarith
    omega

/-- A `[[14, 1, 4]]` stabilizer code exists by the sharp quantum Gilbert-Varshamov bound (7.6),
while the usual form (7.1) does not apply: `2 * ∑_{j < 4} (14 choose j) 3^j = 21380 > 2^14`
(see `StabCode.not_gilbertVarshamov_fourteen_one_four`). -/
theorem exists_fourteen_one_four :
    ∃ S : StabCode (Fin 14), S.numLogical = 1 ∧ S.DistGE 4 := by
  refine exists_distGE_of_gilbertVarshamov_sharp (by simp) ?_
  simp only [Fintype.card_fin]
  decide

/-- The hypothesis of the usual quantum Gilbert-Varshamov bound (7.1) fails for `[[14, 1, 4]]`. -/
theorem not_gilbertVarshamov_fourteen_one_four :
    ¬ 2 ^ 1 * ∑ j ∈ range 4, (14 : ℕ).choose j * 3 ^ j ≤ 2 ^ 14 := by
  decide

/-- The entropy form of the quantum Gilbert-Varshamov bound, valid for every length: if
`d / n ≤ 3 / 4` and `k log 2 + n H_4(d / n) ≤ n log 2`, where `H_4(x) = x log 3 + h(x)` is the
quaternary entropy in natural units, there is an `[[n, k, d]]` stabilizer code (Gottesman,
eq. (7.2), p. 109: `k / n ≤ 1 - (d / n) log₂ 3 - h₂(d / n)`).

The two side conditions `k ≤ n` and `d / n ≤ 3 / 4` are convenient for the entropy estimate of
the Hamming ball here but follow from the inequality itself;
`StabCode.exists_distGE_of_qaryEntropy` and `StabCode.exists_distGE_of_rate_le`
(`FTQCLean.Stabilizer.GilbertVarshamovEntropy`) state eq. (7.2) without them, for every `n`. -/
theorem exists_distGE_of_gilbertVarshamov_entropy {k d : ℕ} (hk : k ≤ Fintype.card ι)
    (hd : d * 4 + Fintype.card ι ≤ Fintype.card ι * 4)
    (h : k * Real.log 2 + Fintype.card ι * Real.qaryEntropy 4 ((d : ℝ) / Fintype.card ι) ≤
      Fintype.card ι * Real.log 2) :
    ∃ S : StabCode ι, S.numLogical = k ∧ S.DistGE d := by
  set n := Fintype.card ι
  refine exists_distGE_of_gilbertVarshamov hk ?_
  have hball := hammingBallCard_le_exp_qaryEntropy (q := 4) (n := n) (t := d) (by norm_num) hd
  have hB : ∑ j ∈ range d, n.choose j * 3 ^ j ≤ hammingBallCard 4 n d := by
    unfold hammingBallCard
    calc ∑ j ∈ range d, n.choose j * 3 ^ j ≤ ∑ j ∈ range (d + 1), n.choose j * 3 ^ j :=
          sum_le_sum_of_subset (range_subset_range.2 (Nat.le_succ d))
      _ = ∑ j ∈ range (d + 1), (4 - 1) ^ j * n.choose j :=
          sum_congr rfl fun j _ => by rw [mul_comm]
  have hR : ((2 ^ k * hammingBallCard 4 n d : ℕ) : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := by
    push_cast
    calc (2 : ℝ) ^ k * hammingBallCard 4 n d
        ≤ 2 ^ k * Real.exp (n * Real.qaryEntropy 4 (d / n)) := by gcongr
      _ = Real.exp (k * Real.log 2 + n * Real.qaryEntropy 4 (d / n)) := by
          rw [Real.exp_add, ← Real.log_pow, Real.exp_log (by positivity)]
      _ ≤ Real.exp (n * Real.log 2) := Real.exp_le_exp.2 h
      _ = 2 ^ n := by rw [← Real.log_pow, Real.exp_log (by positivity)]
  exact le_trans (Nat.mul_le_mul_left _ hB) (by exact_mod_cast hR)

end StabCode
