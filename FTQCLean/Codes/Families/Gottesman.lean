/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Distance
import Mathlib.Tactic.LinearCombination

/-!
# Gottesman's family of `[[2^r, 2^r - r - 2, 3]]` stabilizer codes

Gottesman's codes saturate the quantum Hamming bound for one error on `2^r` qubits. The qubits
are indexed by the vectors `c ∈ F₂^r`. The stabilizer has `r + 2` generators: `X^{⊗ n}`,
`Z^{⊗ n}`, and for every coordinate `i < r` the operator with `Z` part `c ↦ c_i` and `X` part
`c ↦ (F c)_i`, for a linear map `F` of `F₂^r`. The syndrome of a one-qubit error at `c` is
`(0, 1, c)` for `X`, `(1, 0, F c)` for `Z` and `(1, 1, (1 + F) c)` for `Y`; these are all
nonzero and pairwise distinct exactly when `F` and `1 + F` have trivial kernel
(`Gottesman.IsAdmissible`). The generators commute once `r ≥ 3`, since every sum over `F₂^r` of
a product of two affine functions vanishes; this is the only use of `r ≥ 3`.

For every admissible `F` and `r ≥ 3` the code has `2^r - r - 2` logical qubits and distance
exactly `3` (a weight-`3` logical operator is `X` at `F e₀`, `Z` at `e₀` and `Y` at `0`). The
shift register `Gottesman.shiftMap r`, `c ↦ (c₁, …, c_{r-1}, c₀ + c₁)`, is admissible for every
`r ≥ 2`, which gives one code `Gottesman.shiftCode r` for every `r ≥ 3`.

Source: D. Gottesman, *A class of quantum error-correcting codes saturating the quantum Hamming
bound*, Phys. Rev. A 54, 1862 (1996), arXiv:quant-ph/9604038, Section III (the generators) and
Section IV (the distance). Error Correction Zoo:
<https://errorcorrectionzoo.org/c/quantum_hamming>.

**Scope restriction (choice of `F`):** the paper fixes one map `F` for each `r` and adds
`X^{⊗ n}` to some of the generators; here `F` is any admissible linear map, the constants are
dropped, and the codes of the paper are not identified with members of this family.

## Main definitions

* `Gottesman.IsAdmissible F`: `F` and `1 + F` have trivial kernel.
* `Gottesman.gen F`: the `r + 2` generators as symplectic vectors.
* `Gottesman.code F hr`: the stabilizer code on the qubits `Fin r → F2`.
* `Gottesman.shiftMap r`, `Gottesman.shiftCode r hr`: an admissible map for every `r ≥ 2` and its
  code.

## Main statements

* `Gottesman.sum_affine_mul_affine`: `∑_c (α + ℓ c) (β + m c) = 0` on `F₂^r`, `r ≥ 3`.
* `Gottesman.numLogical_code`: `k = 2^r - (r + 2)`.
* `Gottesman.distance_code`: `d = 3` for admissible `F`.
* `Gottesman.isAdmissible_shiftMap`, `Gottesman.numLogical_shiftCode`,
  `Gottesman.distance_shiftCode`: the parameters `[[2^r, 2^r - r - 2, 3]]` for every `r ≥ 3`.
-/

open Finset Module

namespace Gottesman

variable {r : ℕ}

/-! ### Sums of products of affine functions -/

/-- A function on a finite `F₂`-vector space that is invariant under translation by a nonzero
vector has sum zero: the translation pairs the points. -/
theorem sum_eq_zero_of_translate {V : Type*} [AddCommGroup V] [Fintype V] (f : V → F2) {t : V}
    (ht : t ≠ 0) (hf : ∀ c, f (c + t) = f c) (h2 : ∀ c : V, c + t + t = c) :
    ∑ c, f c = 0 := by
  refine Finset.sum_ninvolution (fun c => c + t) (fun c => ?_) (fun c _ h => ?_)
    (fun _ => Finset.mem_univ _) h2
  · rw [hf c]
    generalize f c = a
    revert a
    decide
  · exact ht (by simpa using h)

/-- **Sums of products of two affine functions** on `F₂^r` vanish when `r ≥ 3`: the two linear
parts have a common nonzero zero `t`, and the summand is invariant under translation by `t`
(Gottesman, arXiv:quant-ph/9604038, Section III, the commutation of the generators). -/
theorem sum_affine_mul_affine (hr : 3 ≤ r) (α β : F2) (ℓ m : (Fin r → F2) →ₗ[F2] F2) :
    ∑ c, (α + ℓ c) * (β + m c) = 0 := by
  have hker : LinearMap.ker (ℓ.prod m) ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simp; omega)
  obtain ⟨t, ht, ht0⟩ := (Submodule.ne_bot_iff _).1 hker
  rw [LinearMap.mem_ker] at ht
  have h1 : ℓ t = 0 := by simpa using congrArg Prod.fst ht
  have h2 : m t = 0 := by simpa using congrArg Prod.snd ht
  refine sum_eq_zero_of_translate _ ht0 (fun c => ?_) (fun c => ?_)
  · rw [map_add, map_add, h1, h2, add_zero, add_zero]
  · funext i
    simp only [Pi.add_apply, add_assoc]
    generalize t i = a
    generalize c i = b
    revert a b
    decide

/-! ### The generators -/

/-- The constant part of the `X` part of each generator: `1` for `X^{⊗ n}`, else `0`. -/
def xConst : Fin 2 ⊕ Fin r → F2 := Sum.elim ![1, 0] 0

/-- The constant part of the `Z` part of each generator: `1` for `Z^{⊗ n}`, else `0`. -/
def zConst : Fin 2 ⊕ Fin r → F2 := Sum.elim ![0, 1] 0

/-- The linear part of the `X` part of each generator: `c ↦ (F c)_i` for the generator `i`. -/
def xLin (F : (Fin r → F2) →ₗ[F2] (Fin r → F2)) : Fin 2 ⊕ Fin r → (Fin r → F2) →ₗ[F2] F2 :=
  Sum.elim 0 fun i => LinearMap.proj i ∘ₗ F

/-- The linear part of the `Z` part of each generator: `c ↦ c_i` for the generator `i`. -/
def zLin : Fin 2 ⊕ Fin r → (Fin r → F2) →ₗ[F2] F2 :=
  Sum.elim 0 fun i => LinearMap.proj i

/-- The generators of Gottesman's code as symplectic vectors on the qubits `F₂^r`: `X^{⊗ n}`,
`Z^{⊗ n}`, and for `i < r` the vector with `X` part `c ↦ (F c)_i` and `Z` part `c ↦ c_i`
(Gottesman, arXiv:quant-ph/9604038, Section III; Error Correction Zoo:
<https://errorcorrectionzoo.org/c/quantum_hamming>). -/
def gen (F : (Fin r → F2) →ₗ[F2] (Fin r → F2)) (a : Fin 2 ⊕ Fin r) : Symp (Fin r → F2) F2 :=
  Symp.mk (fun c => xConst a + xLin F a c) (fun c => zConst a + zLin a c)

/-- The generators commute for `r ≥ 3`. -/
theorem form_gen (F : (Fin r → F2) →ₗ[F2] (Fin r → F2)) (hr : 3 ≤ r) (a b : Fin 2 ⊕ Fin r) :
    Symp.form (gen F a) (gen F b) = 0 := by
  simp only [gen, Symp.form_mk, dotProduct]
  rw [sum_affine_mul_affine hr, sum_affine_mul_affine hr, sub_zero]

/-- The generators are linearly independent. -/
theorem linearIndependent_gen (F : (Fin r → F2) →ₗ[F2] (Fin r → F2)) :
    LinearIndependent F2 (gen F) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hz : ∀ c : Fin r → F2,
      g (Sum.inl 1) + ∑ i, g (Sum.inr i) * c i = 0 := by
    intro c
    have := congrFun hg (Sum.inr c)
    simpa [gen, Fintype.sum_sum_type, Fin.sum_univ_two, xConst, zConst, xLin, zLin] using this
  have hx : g (Sum.inl 0) + ∑ i, g (Sum.inr i) * (F 0) i = 0 := by
    have := congrFun hg (Sum.inl 0)
    simpa [gen, Fintype.sum_sum_type, Fin.sum_univ_two, xConst, zConst, xLin, zLin] using this
  have h1 : g (Sum.inl 1) = 0 := by simpa using hz 0
  have hi : ∀ i, g (Sum.inr i) = 0 := by
    intro i
    simpa [h1, Pi.single_apply] using hz (Pi.single i 1)
  have h0 : g (Sum.inl 0) = 0 := by simpa using hx
  rintro (j | i)
  · fin_cases j
    · exact h0
    · exact h1
  · exact hi i

/-! ### The code -/

/-- **Gottesman's code** of a linear map `F` of `F₂^r`, `r ≥ 3`: the stabilizer on the `2^r`
qubits `F₂^r` generated by `X^{⊗ n}`, `Z^{⊗ n}` and the `r` operators with `X` part
`c ↦ (F c)_i` and `Z` part `c ↦ c_i`, all with sign `+1` (Gottesman, arXiv:quant-ph/9604038,
Section III; Error Correction Zoo: <https://errorcorrectionzoo.org/c/quantum_hamming>). -/
def code (F : (Fin r → F2) →ₗ[F2] (Fin r → F2)) (hr : 3 ≤ r) : StabCode (Fin r → F2) :=
  StabCode.ofGenerators (fun a => Pauli.herm (gen F a)) (fun _ => Pauli.isHermitian_herm _)
    (fun a b => by
      rw [Pauli.commute_iff, Pauli.toSymp_herm, Pauli.toSymp_herm]
      exact form_gen F hr a b)
    (by
      rw [GenPauli.isIndependent_iff]
      simpa using linearIndependent_gen F)

/-- The generators form a basis of the stabilizer. -/
theorem isBasis_code (F : (Fin r → F2) →ₗ[F2] (Fin r → F2)) (hr : 3 ≤ r) :
    (code F hr).IsBasis fun a => Pauli.herm (gen F a) :=
  StabCode.ofGenerators_isBasis _ _ _ _

theorem hat_code (F : (Fin r → F2) →ₗ[F2] (Fin r → F2)) (hr : 3 ≤ r) :
    (code F hr).hat = Submodule.span F2 (Set.range (gen F)) := by
  rw [(isBasis_code F hr).isGeneratedBy.hat_eq]
  simp

/-- The code has `2^r` physical qubits. -/
theorem card_qubits : Fintype.card (Fin r → F2) = 2 ^ r := by
  simp

/-- **Number of logical qubits** (Gottesman, arXiv:quant-ph/9604038, Section III):
`k = 2^r - (r + 2)`. -/
theorem numLogical_code (F : (Fin r → F2) →ₗ[F2] (Fin r → F2)) (hr : 3 ≤ r) :
    (code F hr).numLogical = 2 ^ r - (r + 2) := by
  have h := (isBasis_code F hr).card_add_numLogical
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, card_qubits] at h
  omega

/-! ### The distance -/

/-- A linear map `F` of `F₂^r` is *admissible* when `F` and `1 + F` have trivial kernel: the
one-qubit errors then have nonzero and pairwise distinct syndromes (Gottesman,
arXiv:quant-ph/9604038, Section IV). -/
def IsAdmissible (F : (Fin r → F2) →ₗ[F2] (Fin r → F2)) : Prop :=
  (∀ c, F c = 0 → c = 0) ∧ ∀ c, F c = c → c = 0

/-- Membership in the dual of the stabilizer is orthogonality to the generators. -/
theorem mem_dual_hat_iff (F : (Fin r → F2) →ₗ[F2] (Fin r → F2)) (hr : 3 ≤ r)
    (v : Symp (Fin r → F2) F2) :
    v ∈ Symp.dual (code F hr).hat ↔ ∀ a, Symp.form (gen F a) v = 0 := by
  rw [hat_code, Symp.mem_dual]
  constructor
  · exact fun h a => h _ (Submodule.subset_span ⟨a, rfl⟩)
  · intro h w hw
    induction hw using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      exact h a
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, LinearMap.add_apply, hx, hy, add_zero]
    | smul c x _ hx => rw [map_smul, LinearMap.smul_apply, hx, smul_zero]

private theorem eq_of_add_eq_zero {a b : F2} (h : a + b = 0) : a = b := by
  revert a b; decide

/-- The pairing of a generator with a vector whose `X` and `Z` parts vanish outside `{p, q}`. -/
private theorem form_gen_of_support (F : (Fin r → F2) →ₗ[F2] (Fin r → F2)) {p q : Fin r → F2}
    (hpq : p ≠ q) (v : Symp (Fin r → F2) F2)
    (hv : ∀ c, c ≠ p ∧ c ≠ q → v (Sum.inl c) = 0 ∧ v (Sum.inr c) = 0) (a : Fin 2 ⊕ Fin r) :
    Symp.form (gen F a) v =
      (zConst a + zLin a p) * v (Sum.inl p) + (zConst a + zLin a q) * v (Sum.inl q) -
      ((xConst a + xLin F a p) * v (Sum.inr p) + (xConst a + xLin F a q) * v (Sum.inr q)) := by
  rw [Symp.form_apply]
  simp only [gen, dotProduct, Symp.x_apply, Symp.z_apply]
  rw [Finset.sum_eq_add p q hpq (fun c _ hc => by rw [(hv c hc).1, mul_zero]) (by simp)
    (by simp), Finset.sum_eq_add p q hpq (fun c _ hc => by rw [(hv c hc).2, mul_zero]) (by simp)
    (by simp)]
  rfl

/-- **Distance at least three** (Gottesman, arXiv:quant-ph/9604038, Section IV): for admissible
`F`, a nonzero vector orthogonal to all generators has weight at least `3`. -/
theorem eq_zero_of_mem_dual_of_weight_le_two {F : (Fin r → F2) →ₗ[F2] (Fin r → F2)}
    (hF : IsAdmissible F) (hr : 3 ≤ r) {v : Symp (Fin r → F2) F2}
    (hv : v ∈ Symp.dual (code F hr).hat) (hw : Symp.weight v ≤ 2) : v = 0 := by
  rw [mem_dual_hat_iff] at hv
  -- the support lies in a pair `{p, q}`
  obtain ⟨p, q, hsub⟩ : ∃ p q : Fin r → F2, Symp.support v ⊆ {p, q} := by
    by_cases hs : Symp.support v = ∅
    · exact ⟨0, 0, by simp [hs]⟩
    obtain ⟨p, hp⟩ := Finset.ne_empty_iff_nonempty.1 hs
    have hcard : ((Symp.support v).erase p).card ≤ 1 := by
      rw [Finset.card_erase_of_mem hp]
      exact Nat.sub_le_of_le_add (by simpa [Symp.weight] using hw)
    obtain ⟨q, hq⟩ := Finset.card_le_one_iff_subset_singleton.1 hcard
    refine ⟨p, q, fun c hc => ?_⟩
    by_cases hcp : c = p
    · simp [hcp]
    · have := hq (Finset.mem_erase.2 ⟨hcp, hc⟩)
      simp_all
  have hout : ∀ c, c ≠ p ∧ c ≠ q → v (Sum.inl c) = 0 ∧ v (Sum.inr c) = 0 := by
    intro c hc
    have hc' : c ∉ Symp.support v := fun h => by
      have := hsub h
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      tauto
    simpa [Symp.mem_support, not_or] using hc'
  by_cases hpq : p = q
  · subst hpq
    have hsx := hv (Sum.inl 1)
    have hsz := hv (Sum.inl 0)
    rw [Symp.form_apply] at hsx hsz
    simp only [gen, dotProduct, Symp.x_apply, Symp.z_apply] at hsx hsz
    rw [Finset.sum_eq_single p (fun c _ hc => by rw [(hout c ⟨hc, hc⟩).1, mul_zero]) (by simp),
      Finset.sum_eq_single p (fun c _ hc => by rw [(hout c ⟨hc, hc⟩).2, mul_zero]) (by simp)]
      at hsx hsz
    have hx0 : v (Sum.inl p) = 0 := by simpa [xConst, zConst, xLin, zLin] using hsx
    have hz0 : v (Sum.inr p) = 0 := by simpa [xConst, zConst, xLin, zLin] using hsz
    funext s
    rcases s with c | c <;> by_cases hc : c = p
    · subst hc; exact hx0
    · exact (hout c ⟨hc, hc⟩).1
    · subst hc; exact hz0
    · exact (hout c ⟨hc, hc⟩).2
  -- two points: the `X` parts at `p` and `q` agree, and so do the `Z` parts
  have hX := hv (Sum.inl 1)
  have hZ := hv (Sum.inl 0)
  rw [form_gen_of_support F hpq v hout] at hX hZ
  have hX' : v (Sum.inl p) + v (Sum.inl q) = 0 := by simpa [xConst, zConst, xLin, zLin] using hX
  have hZ' : v (Sum.inr q) + v (Sum.inr p) = 0 := by simpa [xConst, zConst, xLin, zLin] using hZ
  have hα := eq_of_add_eq_zero hX'
  have hβ : v (Sum.inr p) = v (Sum.inr q) := (eq_of_add_eq_zero hZ').symm
  have hlin : ∀ i, v (Sum.inl p) * (p + q) i = v (Sum.inr p) * (F (p + q)) i := by
    intro i
    have h := hv (Sum.inr i)
    rw [form_gen_of_support F hpq v hout] at h
    simp only [xConst, zConst, xLin, zLin, Sum.elim_inr, Pi.zero_apply, zero_add,
      LinearMap.coe_comp, LinearMap.coe_proj, Function.comp_apply, Function.eval] at h
    rw [← hα, ← hβ] at h
    rw [map_add, Pi.add_apply, Pi.add_apply]
    revert h
    generalize v (Sum.inl p) = α
    generalize v (Sum.inr p) = β
    generalize p i = a
    generalize q i = b
    generalize F p i = a'
    generalize F q i = b'
    revert α β a b a' b'
    decide
  have hne : p + q ≠ 0 := fun h => hpq (funext fun i => eq_of_add_eq_zero (congrFun h i))
  -- the four cases for the common values `α`, `β`
  have hab : v (Sum.inl p) = 0 ∧ v (Sum.inr p) = 0 := by
    generalize hA : v (Sum.inl p) = α at hlin
    generalize hB : v (Sum.inr p) = β at hlin
    have h01 : ∀ x : F2, x = 0 ∨ x = 1 := by decide
    obtain rfl | rfl := h01 α <;> obtain rfl | rfl := h01 β
    · exact ⟨rfl, rfl⟩
    · refine absurd (hF.1 _ (funext fun i => ?_)) hne
      have := hlin i
      rw [zero_mul, one_mul] at this
      exact this.symm
    · refine absurd (funext fun i => ?_) hne
      have := hlin i
      rw [zero_mul, one_mul] at this
      exact this
    · refine absurd (hF.2 _ (funext fun i => ?_)) hne
      have := hlin i
      rw [one_mul, one_mul] at this
      exact this.symm
  funext s
  rcases s with c | c
  · by_cases hcp : c = p
    · subst hcp; exact hab.1
    by_cases hcq : c = q
    · subst hcq; rw [← hα]; exact hab.1
    exact (hout c ⟨hcp, hcq⟩).1
  · by_cases hcp : c = p
    · subst hcp; exact hab.2
    by_cases hcq : c = q
    · subst hcq; rw [← hβ]; exact hab.2
    exact (hout c ⟨hcp, hcq⟩).2

/-- The second differences of the `Z` part of every element of the stabilizer vanish: the `Z`
parts of the generators are affine functions on `F₂^r`. -/
theorem z_affine_of_mem_hat {F : (Fin r → F2) →ₗ[F2] (Fin r → F2)} (hr : 3 ≤ r)
    {w : Symp (Fin r → F2) F2} (hw : w ∈ (code F hr).hat) (c d : Fin r → F2) :
    w (Sum.inr (c + d)) + w (Sum.inr c) + w (Sum.inr d) + w (Sum.inr 0) = 0 := by
  rw [hat_code] at hw
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    simp only [gen, Symp.mk_inr, map_add, map_zero]
    generalize zConst a = u
    generalize zLin a c = s
    generalize zLin a d = t
    revert u s t
    decide
  | zero => simp
  | add x y _ _ hx hy =>
    simp only [Pi.add_apply]
    linear_combination hx + hy
  | smul a x _ hx =>
    simp only [Pi.smul_apply, smul_eq_mul]
    linear_combination a * hx

/-- The vector `e₀` of `F₂^r`. -/
def e₀ (hr : 3 ≤ r) : Fin r → F2 := Pi.single ⟨0, by omega⟩ 1

/-- The weight-`3` logical operator: `X` at `F e₀`, `Z` at `e₀` and `Y` at `0` (Gottesman,
arXiv:quant-ph/9604038, Section IV, the distance is exactly `3`). -/
def logical (F : (Fin r → F2) →ₗ[F2] (Fin r → F2)) (hr : 3 ≤ r) : Symp (Fin r → F2) F2 :=
  Symp.mk (Pi.single (F (e₀ hr)) 1 + Pi.single 0 1) (Pi.single (e₀ hr) 1 + Pi.single 0 1)

theorem logical_mem_dual (F : (Fin r → F2) →ₗ[F2] (Fin r → F2)) (hr : 3 ≤ r) :
    logical F hr ∈ Symp.dual (code F hr).hat := by
  rw [mem_dual_hat_iff]
  intro a
  simp only [Symp.form_apply, logical, gen, Symp.x_mk, Symp.z_mk, dotProduct_add,
    dotProduct_single, mul_one, map_zero, add_zero]
  rcases a with j | i
  · have h11 : (1 : F2) + 1 = 0 := by decide
    fin_cases j <;> simp [xConst, zConst, xLin, zLin, h11]
  · simp [xConst, zConst, xLin, zLin]

theorem e₀_ne_zero (hr : 3 ≤ r) : e₀ hr ≠ 0 := fun h => by
  simpa [e₀] using congrFun h ⟨0, by omega⟩

theorem weight_logical {F : (Fin r → F2) →ₗ[F2] (Fin r → F2)} (hF : IsAdmissible F)
    (hr : 3 ≤ r) : Symp.weight (logical F hr) = 3 := by
  have he := e₀_ne_zero hr
  have hFe : F (e₀ hr) ≠ 0 := fun h => he (hF.1 _ h)
  have hFee : F (e₀ hr) ≠ e₀ hr := fun h => he (hF.2 _ h)
  have hsupp : Symp.support (logical F hr) = {F (e₀ hr), e₀ hr, 0} := by
    ext c
    simp only [Symp.mem_support, logical, Symp.mk_inl, Symp.mk_inr, Pi.add_apply,
      Pi.single_apply, Finset.mem_insert, Finset.mem_singleton]
    by_cases h1 : c = F (e₀ hr)
    · subst h1
      simp [hFe, hFee]
    by_cases h2 : c = e₀ hr
    · subst h2
      simp [h1, he]
    by_cases h3 : c = 0
    · subst h3
      simp [hFe.symm, he.symm]
    simp [h1, h2, h3]
  rw [Symp.weight, hsupp, Finset.card_eq_three]
  exact ⟨_, _, _, hFee, hFe, he, rfl⟩

theorem logical_notMem_hat (F : (Fin r → F2) →ₗ[F2] (Fin r → F2)) (hr : 3 ≤ r) :
    logical F hr ∉ (code F hr).hat := by
  intro h
  set e₁ : Fin r → F2 := Pi.single ⟨1, by omega⟩ 1
  set e₂ : Fin r → F2 := Pi.single ⟨2, by omega⟩ 1
  have key := z_affine_of_mem_hat hr h e₁ e₂
  have h12 : e₁ + e₂ ≠ e₀ hr := fun h => by
    simpa [e₁, e₂, e₀, Pi.single_apply, Fin.ext_iff] using congrFun h ⟨1, by omega⟩
  have h12' : e₁ + e₂ ≠ 0 := fun h => by
    simpa [e₁, e₂, Pi.single_apply, Fin.ext_iff] using congrFun h ⟨1, by omega⟩
  have h1 : e₁ ≠ e₀ hr := fun h => by
    simpa [e₁, e₀, Pi.single_apply, Fin.ext_iff] using congrFun h ⟨1, by omega⟩
  have h1' : e₁ ≠ 0 := fun h => by
    simpa [e₁, Pi.single_apply, Fin.ext_iff] using congrFun h ⟨1, by omega⟩
  have h2 : e₂ ≠ e₀ hr := fun h => by
    simpa [e₂, e₀, Pi.single_apply, Fin.ext_iff] using congrFun h ⟨2, by omega⟩
  have h2' : e₂ ≠ 0 := fun h => by
    simpa [e₂, Pi.single_apply, Fin.ext_iff] using congrFun h ⟨2, by omega⟩
  have h0 : (0 : Fin r → F2) ≠ e₀ hr := (e₀_ne_zero hr).symm
  simp [logical, h12, h12', h1, h1', h2, h2', h0] at key

/-- **Gottesman's codes have distance exactly `3`** (Gottesman, arXiv:quant-ph/9604038,
Section IV; Error Correction Zoo: <https://errorcorrectionzoo.org/c/quantum_hamming>), for every
admissible `F` and `r ≥ 3`. -/
theorem distance_code {F : (Fin r → F2) →ₗ[F2] (Fin r → F2)} (hF : IsAdmissible F)
    (hr : 3 ≤ r) : (code F hr).distance = 3 := by
  apply le_antisymm
  · have hle := iInf_le (fun w : {w : Symp (Fin r → F2) F2 //
      w ∈ Symp.dual (code F hr).hat ∧ w ∉ (code F hr).hat} => (Symp.weight w.val : ℕ∞))
      ⟨logical F hr, logical_mem_dual F hr, logical_notMem_hat F hr⟩
    rw [weight_logical hF hr] at hle
    exact hle
  · rw [show (3 : ℕ∞) = ((3 : ℕ) : ℕ∞) from rfl, StabCode.le_distance_iff,
      StabCode.distGE_iff_symp]
    intro v hv hw
    rw [eq_zero_of_mem_dual_of_weight_le_two hF hr hv (by omega)]
    exact zero_mem _

/-! ### One admissible map for every `r ≥ 2` -/

/-- The shift register `c ↦ (c₁, …, c_{r-1}, c₀ + c₁)` on `F₂^r`, the companion map of
`x^r + x + 1`. -/
def shiftMap (r : ℕ) : (Fin r → F2) →ₗ[F2] (Fin r → F2) :=
  LinearMap.pi fun i => if h : i.val + 1 < r then LinearMap.proj ⟨i.val + 1, h⟩ else
    ∑ j ∈ Finset.univ.filter (fun j : Fin r => j.val < 2), LinearMap.proj j

theorem shiftMap_apply (c : Fin r → F2) (i : Fin r) :
    shiftMap r c i = if h : i.val + 1 < r then c ⟨i.val + 1, h⟩ else
      ∑ j ∈ Finset.univ.filter (fun j : Fin r => j.val < 2), c j := by
  simp only [shiftMap, LinearMap.pi_apply]
  split_ifs <;> simp [LinearMap.sum_apply]

private theorem filter_lt_two (hr : 2 ≤ r) :
    Finset.univ.filter (fun j : Fin r => j.val < 2) = {⟨0, by omega⟩, ⟨1, by omega⟩} := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, Fin.ext_iff]
  omega

private theorem shiftMap_last (hr : 2 ≤ r) (c : Fin r → F2) :
    shiftMap r c ⟨r - 1, by omega⟩ = c ⟨0, by omega⟩ + c ⟨1, by omega⟩ := by
  have hn : ¬ (r - 1 + 1 < r) := by omega
  rw [shiftMap_apply]
  simp only [hn, ↓reduceDIte]
  rw [filter_lt_two hr, Finset.sum_pair (by simp [Fin.ext_iff])]

private theorem shiftMap_succ (c : Fin r → F2) (i : ℕ) (h : i + 1 < r) :
    shiftMap r c ⟨i, by omega⟩ = c ⟨i + 1, h⟩ := by
  rw [shiftMap_apply]
  simp only [h, ↓reduceDIte]

/-- **The shift register is admissible** for every `r ≥ 2`: it and `1 +` it have trivial
kernel (`x^r + x + 1` has no root in `F₂`). -/
theorem isAdmissible_shiftMap (hr : 2 ≤ r) : IsAdmissible (shiftMap r) := by
  constructor
  · intro c hc
    have hpos : ∀ j (hj : j < r), 0 < j → c ⟨j, hj⟩ = 0 := by
      intro j hj hj0
      have := congrFun hc ⟨j - 1, by omega⟩
      rw [shiftMap_succ c (j - 1) (by omega)] at this
      simpa [Nat.sub_add_cancel hj0] using this
    have hlast := congrFun hc ⟨r - 1, by omega⟩
    rw [shiftMap_last hr, hpos 1 (by omega) (by omega), add_zero] at hlast
    funext ⟨j, hj⟩
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · exact hlast
    · exact hpos j hj hj0
  · intro c hc
    have hconst : ∀ j (hj : j < r), c ⟨j, hj⟩ = c ⟨0, by omega⟩ := by
      intro j
      induction j with
      | zero => exact fun _ => rfl
      | succ j ih =>
        intro hj
        rw [← ih (by omega), ← shiftMap_succ c j hj, hc]
    have hlast := congrFun hc ⟨r - 1, by omega⟩
    rw [shiftMap_last hr, hconst (r - 1) (by omega), hconst 1 (by omega)] at hlast
    have h0 : c ⟨0, by omega⟩ = 0 := by
      revert hlast
      generalize c ⟨0, by omega⟩ = a
      revert a
      decide
    funext ⟨j, hj⟩
    rw [hconst j hj, h0]
    rfl

/-- Gottesman's code of the shift register, for every `r ≥ 3` (Gottesman,
arXiv:quant-ph/9604038; Error Correction Zoo: <https://errorcorrectionzoo.org/c/quantum_hamming>).
-/
def shiftCode (r : ℕ) (hr : 3 ≤ r) : StabCode (Fin r → F2) :=
  code (shiftMap r) hr

/-- `k = 2^r - r - 2` for the shift-register code. -/
theorem numLogical_shiftCode (hr : 3 ≤ r) : (shiftCode r hr).numLogical = 2 ^ r - (r + 2) :=
  numLogical_code _ hr

/-- `d = 3` for the shift-register code: the parameters `[[2^r, 2^r - r - 2, 3]]` for every
`r ≥ 3`. -/
theorem distance_shiftCode (hr : 3 ≤ r) : (shiftCode r hr).distance = 3 :=
  distance_code (isAdmissible_shiftMap (by omega)) hr

end Gottesman
