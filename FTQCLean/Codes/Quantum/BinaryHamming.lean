/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.InterleavedConcatenation
import FTQCLean.Stabilizer.ConcatenationRate
import FTQCLean.Classical.HammingCode
import FTQCLean.FT.Transversal
import FTQCLean.Codes.Quantum.Small
import FTQCLean.Codes.Quantum.CSSReindex

/-!
# The binary quantum Hamming codes and their concatenation

For `r ≥ 3` let `C_r` be the binary Hamming code with `r` checks, of length `n = 2^r - 1`, and
`C_r^⊥` its dual, the simplex code. Every nonzero word of the simplex code has weight `2^{r-1}`,
divisible by `4`, so `C_r^⊥` is self-orthogonal and the CSS code `Q_r = CSS(C_r^⊥, C_r^⊥)` with
both stabilizer codes equal to `C_r^⊥` is a `[[2^r - 1, 2^r - 1 - 2 r, 3]]` code.

Yamasaki and Koashi use logical operators `X̄_k = X^{u_k}` and `Z̄_k = Z^{u_k}` given by the
*same* bit strings `u_k`. This needs bit strings `u_k ∈ C_r` with `u_k ⬝ u_{k'} = δ_{k k'}`,
spanning `C_r` modulo `C_r^⊥`: a basis of `C_r / C_r^⊥` that is orthonormal for the dot
product. A nondegenerate symmetric bilinear form over `F₂` has an orthonormal basis as soon as
it is not alternating (`LinearMap.BilinForm.exists_orthonormal_of_not_isAlt`); the dot product
on `C_r / C_r^⊥` is not alternating because the all-ones word lies in `C_r` (every word of
`C_r^⊥` has even weight) and has odd weight `2^r - 1`. With such a basis, transversal Hadamard
acts as Hadamard on every logical qubit, and transversal CNOT between two blocks acts as CNOT
between corresponding logical qubits.

Iterating the interleaved concatenation of `CSSCode.ConcatData` with `r_l = l + 2` gives the
code `Q^{(L)}` of Yamasaki–Koashi: `[[∏ N_{r_l}, ∏ K_{r_l}, ≥ 3^L]]`, whose rate is bounded
below by the positive constant `∏_{l ≥ 1} K_{r_l} / N_{r_l}`.

Sources: A. M. Steane, *Simple quantum error-correcting codes*, Phys. Rev. A 54, 4741 (1996)
(the quantum Hamming codes); Yamasaki, Koashi, *Time-Efficient Constant-Space-Overhead
Fault-Tolerant Quantum Computation*, arXiv:2207.08826v3, Supplemental Information, Section
"Concatenated code constructed from a sequence of quantum Hamming codes" (eqs. `N_r`, `K_r`,
`kth_logical`, `n_L`, `k_L`, `rate`, and Theorem `general_rate`).

**Local fix (Yamasaki–Koashi, logical operators of `Q_r`):** the source takes `X̄_k` and `Z̄_k`
with the same bit string and leaves the existence of such strings to the citation; the
orthonormal basis is constructed here. The distance of `Q^{(L)}` is a lower bound `≥ 3^L`.
Documented in `docs/paper-gaps/yamasaki_koashi_general_rate.tex`.

## Main definitions

* `BinaryHamming.simplex r`: the simplex code, dual of the binary Hamming code.
* `BinaryHamming.css r hr`: the quantum Hamming code `Q_r`.
* `BinaryHamming.basis r hr`: a logical basis of `Q_r` with `lx = lz`.
* `BinaryHamming.concatData`, `BinaryHamming.ykCode L`: Yamasaki–Koashi's `Q^{(L)}`.

## Main statements

* `LinearMap.BilinForm.exists_orthonormal_of_not_isAlt`: orthonormal bases over `F₂`.
* `BinaryHamming.card_qubit`, `BinaryHamming.numLogical_css`, `BinaryHamming.distance_css`:
  the parameters `[[2^r - 1, 2^r - 1 - 2 r, 3]]`.
* `BinaryHamming.reindex_css_three`: `Q_3` is the Steane code.
* `BinaryHamming.transversalH_xbar`, `BinaryHamming.transversalCNOT_ofX_pair`, …: transversal
  Hadamard and CNOT act logically.
* `BinaryHamming.card_ykCode`, `BinaryHamming.numLogical_ykCode`,
  `BinaryHamming.distGE_ykCode`, `BinaryHamming.tprod_le_rate_ykCode`,
  `BinaryHamming.exists_pos_le_rate_ykCode`: Yamasaki–Koashi's concatenated Hamming code.
-/

open Finset Matrix Module

/-! ### Orthonormal bases over `F₂` -/

namespace LinearMap.BilinForm

open Submodule

variable {V : Type*} [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
  {B : LinearMap.BilinForm F2 V}

private theorem F2.eq_one_of_ne_zero {a : F2} (h : a ≠ 0) : a = 1 := by
  revert a h; decide

/-- In dimension at least two, a nondegenerate symmetric form over `F₂` that is not alternating
has a vector `v` with `B v v = 1` whose orthogonal complement is not alternating either. -/
private theorem exists_pair_of_two_le (hs : B.IsSymm) (hn : B.Nondegenerate)
    (ha : ∃ v, B v v ≠ 0) (h2 : 2 ≤ finrank F2 V) :
    ∃ v, B v v = 1 ∧ ∃ w ∈ B.orthogonal (F2 ∙ v), B w w = 1 := by
  obtain ⟨v₀, hv₀⟩ := ha
  have hv₀1 := F2.eq_one_of_ne_zero hv₀
  set W₀ := B.orthogonal (F2 ∙ v₀) with hW₀
  by_cases hW : ∃ w ∈ W₀, B w w ≠ 0
  · obtain ⟨w, hw, hww⟩ := hW
    exact ⟨v₀, hv₀1, w, hw, F2.eq_one_of_ne_zero hww⟩
  have hW' : ∀ w ∈ W₀, B w w = 0 := fun w hw => by
    by_contra h
    exact hW ⟨w, hw, h⟩
  have hdim : finrank F2 W₀ + 1 = finrank F2 V := by
    have := Submodule.finrank_add_eq_of_isCompl (isCompl_span_singleton_orthogonal hv₀)
    rw [finrank_span_singleton (ne_zero_of_not_isOrtho_self v₀ hv₀), ← hW₀] at this
    omega
  have hne : W₀ ≠ ⊥ := fun h => by
    rw [h, finrank_bot] at hdim
    omega
  obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hnd := B.restrict_nondegenerate_orthogonal_spanSingleton hn hs.isRefl hv₀
  obtain ⟨w, hw⟩ : ∃ w : W₀, B u w ≠ 0 := by
    by_contra h
    refine hu0 (congrArg Subtype.val (hnd.1 ⟨u, hu⟩ fun w => ?_))
    by_contra hw
    exact h ⟨w, hw⟩
  have hvu : B v₀ u = 0 := hu v₀ (mem_span_singleton_self v₀)
  have huv : B u v₀ = 0 := by rw [← hs.eq]; exact hvu
  have hvw : B v₀ w = 0 := w.property v₀ (mem_span_singleton_self v₀)
  have hwv : B w v₀ = 0 := by rw [← hs.eq]; exact hvw
  have huu : B u u = 0 := hW' u hu
  have hww : B w w = 0 := hW' w w.property
  have huw : B u w = 1 := F2.eq_one_of_ne_zero hw
  refine ⟨v₀ + u, ?_, v₀ + w, ?_, ?_⟩
  · simp only [map_add, LinearMap.add_apply, hv₀1, hvu, huv, huu, add_zero]
  · rw [mem_orthogonal_iff]
    intro n hn'
    obtain ⟨c, rfl⟩ := mem_span_singleton.1 hn'
    simp only [map_smul, LinearMap.smul_apply, map_add, LinearMap.add_apply, hv₀1, hvw, huv,
      huw, smul_eq_mul]
    rw [add_zero, zero_add, mul_one]
    exact CharTwo.add_self_eq_zero c
  · simp only [map_add, LinearMap.add_apply, hv₀1, hvw, hwv, hww, add_zero]

/-- **Orthonormal bases over `F₂`**: a nondegenerate symmetric bilinear form on a
finite-dimensional `F₂`-vector space that is not alternating (`B v v ≠ 0` for some `v`) has an
orthonormal basis, a family `e` of `dim V` vectors with `B (e i) (e j) = δ_{ij}`.
This is the step behind Yamasaki–Koashi's choice of the same bit string for `X̄_k` and `Z̄_k`
(arXiv:2207.08826v3, eq. `kth_logical`). -/
theorem exists_orthonormal_of_not_isAlt (hs : B.IsSymm) (hn : B.Nondegenerate)
    (ha : ∃ v, B v v ≠ 0) :
    ∃ e : Fin (finrank F2 V) → V, ∀ i j, B (e i) (e j) = if i = j then 1 else 0 := by
  suffices h : ∀ d, finrank F2 V = d →
      ∃ e : Fin d → V, ∀ i j, B (e i) (e j) = if i = j then 1 else 0 from h _ rfl
  intro d hd
  induction d generalizing V with
  | zero => exact ⟨Fin.elim0, fun i => i.elim0⟩
  | succ d ih =>
    obtain ⟨v, hv, hw⟩ : ∃ v, B v v = 1 ∧ (d = 0 ∨ ∃ w ∈ B.orthogonal (F2 ∙ v), B w w = 1) := by
      rcases Nat.eq_zero_or_pos d with h | h
      · obtain ⟨v, hv⟩ := ha
        exact ⟨v, F2.eq_one_of_ne_zero hv, Or.inl h⟩
      · obtain ⟨v, hv, w, hw, hww⟩ := exists_pair_of_two_le hs hn ha (by omega)
        exact ⟨v, hv, Or.inr ⟨w, hw, hww⟩⟩
    have hv0 : B v v ≠ 0 := by rw [hv]; exact one_ne_zero
    set W := B.orthogonal (F2 ∙ v) with hW
    have hdW : finrank F2 W = d := by
      have := Submodule.finrank_add_eq_of_isCompl (isCompl_span_singleton_orthogonal hv0)
      rw [finrank_span_singleton (ne_zero_of_not_isOrtho_self v hv0), ← hW] at this
      omega
    have horth : ∀ x ∈ W, B v x = 0 := fun x hx => hx v (mem_span_singleton_self v)
    rcases hw with hd0 | ⟨w, hwW, hww⟩
    · subst hd0
      refine ⟨fun _ => v, fun i j => ?_⟩
      fin_cases i; fin_cases j
      simp [hv]
    · obtain ⟨e', he'⟩ := ih (B := B.restrict W) (hs.restrict W)
        (B.restrict_nondegenerate_orthogonal_spanSingleton hn hs.isRefl hv0)
        ⟨⟨w, hwW⟩, by simp [hww]⟩ hdW
      refine ⟨Fin.cons v fun i => (e' i : V), fun i j => ?_⟩
      refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
      · simp [hv]
      · simp [horth _ (e' j).property, (Fin.succ_ne_zero j).symm]
      · rw [Fin.cons_succ, Fin.cons_zero, ← hs.eq]
        simp [horth _ (e' i).property, Fin.succ_ne_zero i]
      · simpa [Fin.succ_inj] using he' i j

end LinearMap.BilinForm

/-! ### Orthonormal logical bases of self-dual CSS codes -/

namespace CSSCode

variable {ι : Type*} [Fintype ι]

/-- The logical basis of the self-dual CSS code of a weakly self-dual code `S` given by a family
of words `e k ∈ S^⊥` that is orthonormal for the dot product, one for each logical qubit: the
logical operators `X̄_k = X^{e k}` and `Z̄_k = Z^{e k}` have the same bit string
(Yamasaki–Koashi, arXiv:2207.08826v3, eq. `kth_logical`). -/
def LogicalBasis.ofOrthonormal (S : LinearCode F2 ι) (h : S.IsWeaklySelfDual) {κ : Type*}
    [Fintype κ] [DecidableEq κ] (e : κ → ι → F2) (he : ∀ k, e k ∈ S.dual)
    (horth : ∀ k k', e k ⬝ᵥ e k' = if k = k' then 1 else 0)
    (hκ : Fintype.card κ = (ofWeaklySelfDual S h).toStabCode.numLogical) :
    (ofWeaklySelfDual S h).LogicalBasis κ where
  lx := e
  lz := e
  lx_mem := he
  lz_mem := he
  dotProduct_self k := by simp [horth]
  dotProduct_of_ne k k' hk := by simp [horth, hk]
  card_eq := hκ

/-- **Orthonormal logical bases.** If `S` is weakly self-dual and the dot product is not
alternating on `S^⊥` (some `x ∈ S^⊥` has `x ⬝ x ≠ 0`), then `S^⊥` contains words `e k`, one for
each logical qubit of the self-dual CSS code of `S`, with `e k ⬝ e k' = δ_{k k'}`. They span a
complement of `S` in `S^⊥` on which the dot product is nondegenerate and not alternating. -/
theorem exists_orthonormal_of_isWeaklySelfDual (S : LinearCode F2 ι) (h : S.IsWeaklySelfDual)
    (hS : ∃ x ∈ S.dual, x ⬝ᵥ x ≠ 0) {κ : Type*} [Fintype κ] [DecidableEq κ]
    (hκ : Fintype.card κ = (ofWeaklySelfDual S h).toStabCode.numLogical) :
    ∃ e : κ → ι → F2, (∀ k, e k ∈ S.dual) ∧ ∀ k k', e k ⬝ᵥ e k' = if k = k' then 1 else 0 := by
  classical
  obtain ⟨W', hW'⟩ := Submodule.exists_isCompl S
  set W : Submodule F2 (ι → F2) := W' ⊓ S.dual with hWdef
  have hsup : S ⊔ W = S.dual := by
    rw [hWdef, ← sup_inf_assoc_of_le W' h, hW'.sup_eq_top, top_inf_eq]
  have hinf : S ⊓ W = ⊥ := by
    refine eq_bot_iff.2 fun x hx => ?_
    rw [← hW'.inf_eq_bot]
    exact ⟨hx.1, hx.2.1⟩
  have hdim : finrank F2 W = (ofWeaklySelfDual S h).toStabCode.numLogical := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq S W
    rw [hsup, hinf, finrank_bot] at h1
    have h2 := LinearCode.finrank_dual_add_finrank S
    have h3 := numLogical_ofWeaklySelfDual_add S h
    omega
  let B : LinearMap.BilinForm F2 W :=
    LinearMap.BilinForm.restrict (dotProductBilin F2 F2) W
  have hB : ∀ x y : W, B x y = (x : ι → F2) ⬝ᵥ (y : ι → F2) := fun _ _ => rfl
  have hsep : ∀ x : W, (∀ y : W, (y : ι → F2) ⬝ᵥ (x : ι → F2) = 0) → x = 0 := by
    intro x hx
    have hxS : (x : ι → F2) ∈ S := by
      rw [← LinearCode.dual_dual S, LinearCode.mem_dual]
      intro v hv
      rw [← hsup] at hv
      obtain ⟨s, hs, w, hw, rfl⟩ := Submodule.mem_sup.1 hv
      rw [add_dotProduct, hx ⟨w, hw⟩, add_zero]
      exact LinearCode.mem_dual.1 x.property.2 s hs
    have hx' : (x : ι → F2) ∈ S ⊓ W := ⟨hxS, x.property⟩
    rw [hinf] at hx'
    exact Subtype.ext ((Submodule.mem_bot F2).1 hx')
  have hs : B.IsSymm := ⟨fun x y => by rw [hB, hB, dotProduct_comm]⟩
  have hn : B.Nondegenerate :=
    ⟨fun x hx => hsep x fun y => by rw [dotProduct_comm, ← hB]; exact hx y,
      fun x hx => hsep x fun y => by rw [← hB]; exact hx y⟩
  have ha : ∃ v, B v v ≠ 0 := by
    obtain ⟨x, hx, hxx⟩ := hS
    rw [← hsup] at hx
    obtain ⟨s, hs, w, hw, rfl⟩ := Submodule.mem_sup.1 hx
    refine ⟨⟨w, hw⟩, fun hww => hxx ?_⟩
    have hww' : w ⬝ᵥ w = 0 := hww
    have hss : s ⬝ᵥ s = 0 := LinearCode.mem_dual.1 (h hs) s hs
    have hsw : s ⬝ᵥ w = 0 := LinearCode.mem_dual.1 hw.2 s hs
    rw [add_dotProduct, dotProduct_add, dotProduct_add, hss, hsw, dotProduct_comm w s, hsw,
      hww']
    simp
  obtain ⟨e, he⟩ := LinearMap.BilinForm.exists_orthonormal_of_not_isAlt hs hn ha
  let σ : κ ≃ Fin (finrank F2 W) := Fintype.equivFinOfCardEq (hκ.trans hdim.symm)
  refine ⟨fun k => (e (σ k) : ι → F2), fun k => (e (σ k)).property.2, fun k k' => ?_⟩
  rw [← hB, he]
  simp only [σ.injective.eq_iff]

end CSSCode

/-! ### The quantum Hamming codes -/

namespace BinaryHamming

open ConcatRate

/-- The qubits of the binary quantum Hamming code with `r` checks: the nonzero vectors of
`F₂^r`, the columns of the binary Hamming matrix. -/
abbrev Qubit (r : ℕ) : Type := {v : Fin r → F2 // v ≠ 0}

variable (r : ℕ)

/-- The simplex code: the dual of the binary Hamming code with `r` checks, spanned by the rows
of the Hamming matrix (Steane, PRA 54, 4741 (1996); Yamasaki–Koashi, arXiv:2207.08826v3, the
code `C_r^⊥`).

Error Correction Zoo: <https://errorcorrectionzoo.org/c/simplex> -/
def simplex : LinearCode F2 (Qubit r) :=
  (binaryHammingCode (Fin r)).dual

theorem simplex_eq : simplex r = LinearCode.ofGenerator (binaryHammingMatrix (Fin r)) := by
  rw [simplex, binaryHammingCode, LinearCode.dual_ofCheck]

theorem dual_simplex : (simplex r).dual = binaryHammingCode (Fin r) :=
  LinearCode.dual_dual _

/-- The length `N_r = 2^r - 1` (Yamasaki–Koashi, arXiv:2207.08826v3, eq. `N_r`). -/
theorem card_qubit : Fintype.card (Qubit r) = hammingN r := by
  have h := (isHammingMatrix_binaryHammingMatrix (Fin r)).card
  simp only [ZMod.card, Fintype.card_fin] at h
  change (2 - 1) * Fintype.card (Qubit r) + 1 = 2 ^ r at h
  rw [hammingN]
  omega

theorem finrank_simplex : finrank F2 (simplex r) = r := by
  rw [simplex_eq, LinearCode.finrank_ofGenerator,
    (isHammingMatrix_binaryHammingMatrix (Fin r)).rank_eq_card, Fintype.card_fin]

variable {r}

/-- Every nonzero word of the simplex code has weight `2^{r-1}`. -/
theorem two_mul_hammingNorm_of_mem_simplex {x : Qubit r → F2} (hx : x ∈ simplex r)
    (hx0 : x ≠ 0) : 2 * hammingNorm x = 2 ^ r := by
  rw [simplex_eq, LinearCode.mem_ofGenerator] at hx
  obtain ⟨c, rfl⟩ := hx
  have hc : c ≠ 0 := by
    rintro rfl
    exact hx0 (zero_vecMul _)
  have h := (isHammingMatrix_binaryHammingMatrix (Fin r)).hammingNorm_vecMul hc
  simp only [ZMod.card, Fintype.card_fin] at h
  omega

/-- For `r ≥ 3` the weights of the simplex code are divisible by `4`. -/
theorem four_dvd_hammingNorm_of_mem_simplex (hr : 3 ≤ r) {x : Qubit r → F2}
    (hx : x ∈ simplex r) : 4 ∣ hammingNorm x := by
  by_cases hx0 : x = 0
  · simp [hx0]
  have h := two_mul_hammingNorm_of_mem_simplex hx hx0
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 3 := ⟨r - 3, by omega⟩
  have h8 : 2 ^ (m + 3) = 2 ^ m * 8 := by rw [pow_add]; norm_num
  exact ⟨2 ^ m, by omega⟩

/-- For `r ≥ 3` the simplex code is self-orthogonal (Steane, PRA 54, 4741 (1996)). -/
theorem isWeaklySelfDual_simplex (hr : 3 ≤ r) : (simplex r).IsWeaklySelfDual :=
  CSSCode.isWeaklySelfDual_of_four_dvd_hammingNorm fun _ hx =>
    four_dvd_hammingNorm_of_mem_simplex hr hx

variable (r) in
/-- The binary quantum Hamming code `Q_r = CSS(C_r^⊥, C_r^⊥)`, `r ≥ 3` (Steane, PRA 54, 4741
(1996); Yamasaki–Koashi, arXiv:2207.08826v3, Section "Concatenated code constructed from a
sequence of quantum Hamming codes").

Error Correction Zoo: <https://errorcorrectionzoo.org/c/quantum_hamming_css> -/
def css (hr : 3 ≤ r) : CSSCode (Qubit r) :=
  CSSCode.ofWeaklySelfDual (simplex r) (isWeaklySelfDual_simplex hr)

variable (hr : 3 ≤ r)
include hr

theorem isSelfDual_css : (css r hr).IsSelfDual :=
  CSSCode.isSelfDual_ofWeaklySelfDual _ _

/-- `Q_r` encodes `K_r = 2^r - 1 - 2 r` qubits (Yamasaki–Koashi, arXiv:2207.08826v3,
eq. `K_r`). -/
theorem numLogical_css : (css r hr).toStabCode.numLogical = hammingK r := by
  have h : (css r hr).toStabCode.numLogical + 2 * finrank F2 (simplex r) =
      Fintype.card (Qubit r) := CSSCode.numLogical_ofWeaklySelfDual_add _ _
  rw [finrank_simplex, card_qubit, hammingN] at h
  rw [hammingK]
  omega

theorem xDistGE_css : (css r hr).XDistGE 3 := by
  intro x hx hw
  by_contra hxC
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact hxC (Submodule.zero_mem _)
  have hx' : x ∈ LinearCode.ofCheck (binaryHammingMatrix (Fin r)) := by
    have hx'' : x ∈ (simplex r).dual := hx
    rwa [dual_simplex] at hx''
  have hle := LinearCode.minDist_le_hammingNorm _ hx' hx0
  rw [(isHammingMatrix_binaryHammingMatrix (Fin r)).minDist_ofCheck
    (by rw [Fintype.card_fin]; omega)] at hle
  have h3 : 3 ≤ hammingNorm x := by exact_mod_cast hle
  omega

/-- `Q_r` has distance at least `3`. -/
theorem distGE_css : (css r hr).toStabCode.DistGE 3 :=
  CSSCode.distGE_toStabCode_iff.2 ⟨xDistGE_css hr, xDistGE_css hr⟩

/-- `Q_r` has distance `3`: it is a `[[2^r - 1, 2^r - 1 - 2 r, 3]]` code (Steane, PRA 54, 4741
(1996); Yamasaki–Koashi, arXiv:2207.08826v3, eqs. `N_r`, `K_r`). -/
theorem distance_css : (css r hr).toStabCode.distance = 3 := by
  rw [(isSelfDual_css hr).distance_toStabCode]
  have hmin := (isHammingMatrix_binaryHammingMatrix (Fin r)).minDist_ofCheck
    (by rw [Fintype.card_fin]; omega)
  have hne : LinearCode.ofCheck (binaryHammingMatrix (Fin r)) ≠ ⊥ := by
    intro h
    rw [h, LinearCode.minDist_bot] at hmin
    exact (by simp : (⊤ : ℕ∞) ≠ 3) hmin
  obtain ⟨x, hx, -, hxw⟩ := LinearCode.exists_hammingNorm_eq_minDist _ hne
  rw [hmin] at hxw
  have hw : hammingNorm x = 3 := by exact_mod_cast hxw.symm
  have hxd : x ∈ (css r hr).C_Z.dual := by
    change x ∈ (simplex r).dual
    rw [dual_simplex]
    exact hx
  have hnot : x ∉ (css r hr).C_X := fun h => by
    have := four_dvd_hammingNorm_of_mem_simplex hr (show x ∈ simplex r from h)
    omega
  refine le_antisymm ?_ ?_
  · rw [CSSCode.xDistance]
    refine (iInf_le _ ⟨x, hxd, hnot⟩).trans_eq ?_
    change ((hammingNorm x : ℕ) : ℕ∞) = 3
    rw [hw]
    rfl
  · exact_mod_cast CSSCode.le_xDistance_iff.2 (xDistGE_css hr)

omit hr in
/-- Over `F₂`, the dot product with the all-ones word is the weight modulo `2`. -/
theorem dotProduct_one_eq {ι : Type*} [Fintype ι] (x : ι → F2) :
    x ⬝ᵥ 1 = (hammingNorm x : F2) := by
  classical
  rw [dotProduct, hammingNorm, card_filter, Nat.cast_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Pi.one_apply]
  generalize x i = a
  revert a
  decide

/-- The all-ones word lies in the Hamming code `C_r = (C_r^⊥)^⊥`: every word of the simplex code
has even weight. -/
theorem one_mem_dual_simplex : (1 : Qubit r → F2) ∈ (simplex r).dual := by
  rw [LinearCode.mem_dual]
  intro x hx
  rw [dotProduct_one_eq]
  obtain ⟨k, hk⟩ := four_dvd_hammingNorm_of_mem_simplex hr hx
  rw [hk, Nat.cast_mul]
  have h4 : ((4 : ℕ) : F2) = 0 := by decide
  rw [h4, zero_mul]

omit hr in
/-- The all-ones word has odd weight `2^r - 1`, so the dot product on `C_r / C_r^⊥` is not
alternating. -/
theorem one_dotProduct_one (hr : 1 ≤ r) : (1 : Qubit r → F2) ⬝ᵥ 1 ≠ 0 := by
  rw [dotProduct_one_eq]
  have h1 : hammingNorm (1 : Qubit r → F2) = Fintype.card (Qubit r) := by
    simp [hammingNorm]
  rw [h1, card_qubit, hammingN]
  have hodd : Odd (2 ^ r - 1) :=
    Nat.Even.sub_odd Nat.one_le_two_pow (Nat.even_pow.2 ⟨even_two, by omega⟩) odd_one
  rw [(ZMod.natCast_eq_one_iff_odd).2 hodd]
  exact one_ne_zero

theorem exists_orthonormal :
    ∃ e : Fin (hammingK r) → Qubit r → F2,
      (∀ k, e k ∈ (simplex r).dual) ∧ ∀ k k', e k ⬝ᵥ e k' = if k = k' then 1 else 0 :=
  CSSCode.exists_orthonormal_of_isWeaklySelfDual _ (isWeaklySelfDual_simplex hr)
    ⟨1, one_mem_dual_simplex hr, one_dotProduct_one (by omega)⟩
    (by rw [Fintype.card_fin]; exact (numLogical_css hr).symm)

omit hr in
/-- A logical basis of `Q_r` in which `X̄_k` and `Z̄_k` have the same bit string `u_k`, with
`u_k ⬝ u_{k'} = δ_{k k'}` (Yamasaki–Koashi, arXiv:2207.08826v3, eq. `kth_logical`). -/
noncomputable def basis (hr : 3 ≤ r) : (css r hr).LogicalBasis (Fin (hammingK r)) :=
  CSSCode.LogicalBasis.ofOrthonormal _ _ (exists_orthonormal hr).choose
    (exists_orthonormal hr).choose_spec.1 (exists_orthonormal hr).choose_spec.2
    (by rw [Fintype.card_fin]; exact (numLogical_css hr).symm)

/-- `X̄_k` and `Z̄_k` have the same bit string. -/
theorem basis_lx_eq_lz : (basis hr).lx = (basis hr).lz :=
  rfl

/-! ### Transversal gates -/

/-- Transversal Hadamard preserves the stabilizer of `Q_r`. -/
theorem mapAut_transversalH :
    (css r hr).toStabCode.mapAut (PauliAut.transversalH (Qubit r)) = (css r hr).toStabCode :=
  (isSelfDual_css hr).mapAut_transversalH

/-- **Transversal Hadamard is logical Hadamard on every logical qubit**: `H^{⊗n}` maps
`X̄_k ↦ Z̄_k` (Yamasaki–Koashi, arXiv:2207.08826v3, eq. `kth_logical` and the transversal
gates of `Q_r`). -/
theorem transversalH_xbar (k : Fin (hammingK r)) :
    PauliAut.transversalH (Qubit r) ((basis hr).toLogicalFrame.xbar k) =
      (basis hr).toLogicalFrame.zbar k := by
  rw [CSSCode.LogicalBasis.toLogicalFrame_xbar, CSSCode.LogicalBasis.toLogicalFrame_zbar,
    PauliAut.transversalH_ofX, basis_lx_eq_lz]

/-- Transversal Hadamard maps `Z̄_k ↦ X̄_k`. -/
theorem transversalH_zbar (k : Fin (hammingK r)) :
    PauliAut.transversalH (Qubit r) ((basis hr).toLogicalFrame.zbar k) =
      (basis hr).toLogicalFrame.xbar k := by
  rw [CSSCode.LogicalBasis.toLogicalFrame_xbar, CSSCode.LogicalBasis.toLogicalFrame_zbar,
    PauliAut.transversalH_ofZ, basis_lx_eq_lz]

end BinaryHamming

namespace CSSCode

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The bit string on two blocks with `u` on the control block `false` and `v` on the target
block `true`. -/
def pair (u v : ι → F2) : Bool × ι → F2 :=
  fun p => if p.1 then v p.2 else u p.2

/-- Transversal CNOT maps `X^u ⊗ X^v ↦ X^u ⊗ X^{u + v}`. -/
theorem transversalCNOT_ofX_pair (u v : ι → F2) :
    PauliAut.transversalCNOT ι (Pauli.ofX (pair u v)) = Pauli.ofX (pair u (v + u)) := by
  rw [PauliAut.transversalCNOT_apply]
  ext1
  · funext p
    rcases p with ⟨_ | _, i⟩ <;> simp [Pauli.transversalCNOTFun, pair]
  · funext p
    rcases p with ⟨_ | _, i⟩ <;> simp [Pauli.transversalCNOTFun, pair]
  · rfl

/-- Transversal CNOT maps `Z^u ⊗ Z^v ↦ Z^{u + v} ⊗ Z^v`. -/
theorem transversalCNOT_ofZ_pair (u v : ι → F2) :
    PauliAut.transversalCNOT ι (Pauli.ofZ (pair u v)) = Pauli.ofZ (pair (u + v) v) := by
  rw [PauliAut.transversalCNOT_apply]
  ext1
  · funext p
    rcases p with ⟨_ | _, i⟩ <;> simp [Pauli.transversalCNOTFun, pair]
  · funext p
    rcases p with ⟨_ | _, i⟩ <;> simp [Pauli.transversalCNOTFun, pair]
  · rfl

/-- **Transversal CNOT is logical CNOT between corresponding logical qubits** of two blocks of a
CSS code with a logical basis: `X̄_k ⊗ 1 ↦ X̄_k ⊗ X̄_k`, `1 ⊗ X̄_k ↦ 1 ⊗ X̄_k`,
`Z̄_k ⊗ 1 ↦ Z̄_k ⊗ 1`, `1 ⊗ Z̄_k ↦ Z̄_k ⊗ Z̄_k` (Yamasaki–Koashi, arXiv:2207.08826v3, the
transversal gates of `Q_r`; Gottesman, Section 11.4, Theorem 11.5). It preserves the stabilizer
of the two blocks by `CSSCode.mapAut_transversalCNOT`. -/
theorem LogicalBasis.transversalCNOT {C : CSSCode ι} {κ : Type*} [Fintype κ]
    (b : C.LogicalBasis κ) (k : κ) :
    PauliAut.transversalCNOT ι (Pauli.ofX (pair (b.lx k) 0)) =
        Pauli.ofX (pair (b.lx k) (b.lx k)) ∧
      PauliAut.transversalCNOT ι (Pauli.ofX (pair 0 (b.lx k))) =
        Pauli.ofX (pair 0 (b.lx k)) ∧
      PauliAut.transversalCNOT ι (Pauli.ofZ (pair (b.lz k) 0)) =
        Pauli.ofZ (pair (b.lz k) 0) ∧
      PauliAut.transversalCNOT ι (Pauli.ofZ (pair 0 (b.lz k))) =
        Pauli.ofZ (pair (b.lz k) (b.lz k)) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [transversalCNOT_ofX_pair, transversalCNOT_ofZ_pair, zero_add, add_zero]

end CSSCode

namespace BinaryHamming

open ConcatRate

/-! ### `Q_3` is the Steane code -/

/-- The column `j` of the parity-check matrix of the `[7, 4, 3]` Hamming code. -/
def steaneCol (j : Fin 7) : Qubit 3 :=
  ⟨fun i => Hamming743.checkMatrix i j, Hamming743.isHammingMatrix_checkMatrix.col_ne_zero j⟩

theorem steaneCol_bijective : Function.Bijective steaneCol := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨?_, ?_⟩
  · have h : ∀ j j' : Fin 7, steaneCol j = steaneCol j' → j = j' := by decide
    exact fun j j' => h j j'
  · rw [card_qubit, Fintype.card_fin]
    rfl

/-- The identification of the qubits of the Steane code with the nonzero vectors of `F₂^3`,
along the columns of the parity-check matrix. -/
noncomputable def steaneEquiv : Fin 7 ≃ Qubit 3 :=
  Equiv.ofBijective steaneCol steaneCol_bijective

/-- **`Q_3` is the Steane code**: relabelled along the columns of the parity-check matrix of the
`[7, 4, 3]` Hamming code, the quantum Hamming code `Q_3` is `Steane713.css`. -/
theorem reindex_css_three : (css 3 le_rfl).reindex steaneEquiv.symm = Steane713.css := by
  have key : ∀ y : Fin 7 → F2, y ∘ steaneEquiv.symm ∈ simplex 3 ↔ y ∈ Hamming743.code.dual := by
    intro y
    have hH : Hamming743.checkMatrix =
        (binaryHammingMatrix (Fin 3)).submatrix (Equiv.refl _) steaneEquiv := by
      ext i j
      rfl
    rw [Hamming743.dual_code, simplex_eq, hH, LinearCode.mem_ofGenerator_submatrix]
  exact CSSCode.ext (Submodule.ext key) (Submodule.ext key)

/-! ### Yamasaki–Koashi's concatenated quantum Hamming code -/

/-- `Q_r` with its logical basis, as an input to interleaved concatenation. -/
noncomputable def concatData (r : ℕ) (hr : 3 ≤ r) : CSSCode.ConcatData :=
  ⟨Qubit r, Fin (hammingK r), css r hr, basis hr⟩

/-- The code of level `l + 1`: `Q_{r_{l+1}}` with `r_{l+1} = l + 3`, i.e. `r_l = l + 2`
(Yamasaki–Koashi, arXiv:2207.08826v3, eq. `rate`). -/
noncomputable def ykLevel (l : ℕ) : CSSCode.ConcatData :=
  concatData (l + 1 + 2) (by omega)

/-- Yamasaki–Koashi's concatenated quantum Hamming code `Q^{(L)}`: the interleaved concatenation
of `Q_{r_1}, …, Q_{r_L}` with `r_l = l + 2` (arXiv:2207.08826v3, Section "Concatenated code
constructed from a sequence of quantum Hamming codes").

Error Correction Zoo: <https://errorcorrectionzoo.org/c/qubit_concatenated> -/
noncomputable def ykCode (L : ℕ) : CSSCode.ConcatData :=
  CSSCode.ConcatData.iterate ykLevel L

/-- `Q^{(L)}` has `N^{(L)} = ∏_{l=1}^{L} N_{r_l}` qubits (Yamasaki–Koashi, arXiv:2207.08826v3,
eq. `n_L`). -/
theorem card_ykCode (L : ℕ) :
    Fintype.card (ykCode L).Q = ∏ l ∈ range L, hammingN (l + 1 + 2) := by
  rw [ykCode, CSSCode.ConcatData.card_iterate]
  exact prod_congr rfl fun l _ => card_qubit (l + 1 + 2)

/-- `Q^{(L)}` encodes `K^{(L)} = ∏_{l=1}^{L} K_{r_l}` qubits (Yamasaki–Koashi,
arXiv:2207.08826v3, eq. `k_L`). -/
theorem numLogical_ykCode (L : ℕ) :
    (ykCode L).code.toStabCode.numLogical = ∏ l ∈ range L, hammingK (l + 1 + 2) := by
  rw [ykCode, CSSCode.ConcatData.numLogical_iterate]
  exact prod_congr rfl fun l _ => numLogical_css (by omega)

/-- `Q^{(L)}` has distance at least `3^L` (Yamasaki–Koashi, arXiv:2207.08826v3, Theorem
`general_rate`, first statement, with the distance as a lower bound). -/
theorem distGE_ykCode (L : ℕ) : (ykCode L).code.toStabCode.DistGE (3 ^ L) := by
  have h := CSSCode.ConcatData.distGE_iterate ykLevel (d := fun _ => 3)
    (fun l => distGE_css (r := l + 1 + 2) (by omega)) L
  rwa [prod_const, card_range] at h

/-- The rate `K^{(L)} / N^{(L)}` of `Q^{(L)}` is the product `∏_{l=1}^{L} K_{r_l} / N_{r_l}`
(Yamasaki–Koashi, arXiv:2207.08826v3, eq. `rate`). -/
theorem rate_ykCode (L : ℕ) :
    ((ykCode L).code.toStabCode.numLogical : ℝ) / Fintype.card (ykCode L).Q =
      rate (fun l => hammingN (l + 2)) (fun l => hammingK (l + 2)) L := by
  rw [numLogical_ykCode, card_ykCode, rate, Nat.cast_prod, Nat.cast_prod, ← prod_div_distrib]

/-- **The concatenated quantum Hamming code has rate bounded below by a positive constant**
(Yamasaki–Koashi, arXiv:2207.08826v3, Theorem `general_rate` and eq. `rate`): for every number
`L` of levels, `K^{(L)} / N^{(L)} ≥ ∏_{l ≥ 1} K_{r_l} / N_{r_l} > 0`. -/
theorem tprod_le_rate_ykCode (L : ℕ) :
    ∏' l : ℕ, (hammingK (l + 1 + 2) : ℝ) / hammingN (l + 1 + 2) ≤
      ((ykCode L).code.toStabCode.numLogical : ℝ) / Fintype.card (ykCode L).Q := by
  rw [rate_ykCode]
  exact hamming_tprod_le_rate L

/-- **Yamasaki–Koashi's family**: `Q^{(L)}` is an `[[N_L, K_L, ≥ 3^L]]` code with
`K_L / N_L ≥ c` for one constant `c > 0` independent of `L` (arXiv:2207.08826v3, Section
"Concatenated code constructed from a sequence of quantum Hamming codes", eq. `rate`). -/
theorem exists_pos_le_rate_ykCode :
    ∃ c : ℝ, 0 < c ∧ ∀ L, (ykCode L).code.toStabCode.DistGE (3 ^ L) ∧
      c ≤ ((ykCode L).code.toStabCode.numLogical : ℝ) / Fintype.card (ykCode L).Q :=
  ⟨_, hamming_tprod_pos, fun L => ⟨distGE_ykCode L, tprod_le_rate_ykCode L⟩⟩

end BinaryHamming
