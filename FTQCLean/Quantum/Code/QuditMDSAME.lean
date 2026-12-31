/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.QuditAMEExistence
import FTQCLean.Classical.ReedSolomon
import Mathlib.Data.Nat.Factorization.Induction

/-!
# Classical-MDS and Extended Reed–Solomon `AME(n, d)` States for Arbitrary Length `n`

This module establishes the general bridge from classical maximum-distance-separable (MDS) codes
(equivalently orthogonal arrays of index unity `OA(d^k, n, d, k)`) to absolutely maximally
entangled qudit states `AME(n, d)` (`((n, 1, ⌊n/2⌋ + 1))_d`), and applies extended Reed–Solomon
codes together with tensor-product closure (`QCode.exists_isQuditPure_mul`) to construct `AME(n, d)`
for every number of parties `n` and every prime power `q ≥ n - 1` (and every composite `d` whose
prime-power factors all satisfy `p ^ e ≥ n - 1`).

## Main results

* `QCode.exists_isQuditPure_of_classicalMDS`: any classical MDS code `C : Finset (Fin n → α)` over
  an alphabet `α` of size `d` with `#C = d ^ k`, `2 * k ≤ n`, and pairwise Hamming distance at
  least `n - k + 1` yields a pure `((n, 1, k + 1))_d` quantum code via the uniform superposition
  `|ψ_C⟩ = d^{-k/2} ∑_{c ∈ C} |c⟩`.
* `QCode.exists_ame_of_primePow_ge`: **Helwig–Cui (2013) Theorem 1 / Huber–Grassl (2020)
  Proposition 3** — for every `n : ℕ` and every prime power `q = p ^ e` with `n ≤ q + 1`
  (i.e. `q ≥ n - 1`), an `AME(n, q)` state (`((n, 1, n / 2 + 1))_q`) exists, constructed from the
  extended Reed–Solomon `[n, ⌊n/2⌋, n - ⌊n/2⌋ + 1]_q` code over `GaloisField p e`.
* `QCode.exists_ame_of_primePow_factors_ge` and `QCode.exists_ame_of_minFac_ge`: MacNeish-type
  universal existence for composite local dimensions — `AME(n, d)` exists for every `d ≥ 1` whose
  prime-power factors `p ^ e ∥ d` all satisfy `n ≤ p ^ e + 1` (in particular, every `d ≥ 1` with
  all prime factors `p ≥ n - 1`).
* `QCode.exists_ame_eight_of_primePow_factors_ge_seven`: in particular, `AME(8, d)` exists for
  every `d ≥ 7` whose prime-power factors are all `≥ 7` (`7, 8, 9, 11, 13, 16, ...`), complementing
  the shadow lower bound `4 ≤ d` (`QCode.four_le_dim_of_ame_eight`).

## References

* A. J. Scott, *Multipartite entanglement, quantum-error-correcting codes, and entangling power of
  quantum evolutions*, Phys. Rev. A 69, 052330 (2004), quant-ph/0310137, §V.
* W. Helwig and W. Cui, *Absolutely maximally entangled states: existence and applications*,
  arXiv:1306.2536 (2013), Theorem 1.
* F. Huber and M. Grassl, *Quantum Codes of Maximal Distance and Highly Entangled Subspaces*,
  Quantum 4, 284 (2020), arXiv:1907.07733, Proposition 3.
-/

open Finset Function Module Polynomial
open scoped BigOperators

namespace QCode

/-! ### Classical MDS codes → pure `((n, 1, k + 1))_d` quantum codes (`AME(n, d)`) -/

section ClassicalMDS

/-- **Classical-MDS to quantum-AME bridge:**
if `C : Finset (Fin n → α)` is a classical MDS code of size `d ^ k` over a `d`-element alphabet
`α` with `2 * k ≤ n` such that any two distinct codewords agree in fewer than `k` coordinates
(equivalently `hammingDist c c' ≥ n - k + 1`), then the uniform superposition
`|ψ_C⟩ = d^{-k/2} ∑_{c ∈ C} |c⟩` spans a pure `((n, 1, k + 1))_d` quantum code. -/
theorem exists_isQuditPure_of_classicalMDS {n d k : ℕ} [NeZero d]
    {α : Type*} [Fintype α] [DecidableEq α] (hα : Fintype.card α = d)
    (C : Finset (Fin n → α)) (hcard : #C = d ^ k) (h2k : 2 * k ≤ n)
    (hagree : ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → #{i : Fin n | c i = c' i} < k) :
    ∃ Q : QCode (Fin n → ZMod d), finrank ℂ Q = 1 ∧ Q.IsQuditPure (k + 1) := by
  classical
  let e : ZMod d ≃ α := Fintype.equivOfCardEq (by rw [ZMod.card, hα])
  let norm : ℂ := (((Real.sqrt (d : ℝ)) ^ k : ℝ) : ℂ)⁻¹
  have hnorm_sq : norm * star norm = ((d : ℂ) ^ k)⁻¹ := by
    dsimp only [norm]
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
      ← mul_pow, Real.mul_self_sqrt (Nat.cast_nonneg d), Complex.ofReal_pow,
      Complex.ofReal_natCast]
  let liftCfg (x : Fin n → ZMod d) : Fin n → α := fun i => e (x i)
  let ψ : (Fin n → ZMod d) → ℂ := fun x => if liftCfg x ∈ C then norm else 0
  have hMargK : ∀ (S : Finset (Fin n)), S.card = k → IsUniformMarginal ψ S := by
    intro S hScard
    -- Restriction `C → ({i // i ∈ S} → α)` is injective (agreeing on `S` gives `≥ k` agreements).
    let res : {c // c ∈ C} → ({i // i ∈ S} → α) := fun c i => c.val i.val
    have hres_inj : Injective res := by
      rintro ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ hres
      apply Subtype.ext
      by_contra hne
      have hsub : S ⊆ univ.filter (fun i : Fin n => c₁ i = c₂ i) := by
        intro i hi
        exact mem_filter.2 ⟨mem_univ i, congrFun hres ⟨i, hi⟩⟩
      have hle : S.card ≤ #{i : Fin n | c₁ i = c₂ i} := card_le_card hsub
      have hlt := hagree c₁ hc₁ c₂ hc₂ hne
      omega
    have hres_card : Fintype.card {c // c ∈ C} = Fintype.card ({i // i ∈ S} → α) := by
      rw [Fintype.card_coe, hcard, Fintype.card_fun, hα, Fintype.card_coe, hScard]
    have hres_bij : Bijective res := (Fintype.bijective_iff_injective_and_card res).2
      ⟨hres_inj, hres_card⟩
    intro r r'
    -- Unique codeword `c₀ ∈ C` whose restriction to `S` is `e ∘ r`.
    obtain ⟨⟨c₀, hc₀⟩, hc₀_res⟩ := hres_bij.2 (fun i => e (r i))
    let ext₀ : {i // i ∉ S} → ZMod d := fun i => e.symm (c₀ i.val)
    have hmerge₀ : liftCfg (mergeCfg S r ext₀) = c₀ := by
      funext i
      by_cases hi : i ∈ S
      · simp only [liftCfg, mergeCfg, hi, ↓reduceDIte]
        exact (congrFun hc₀_res ⟨i, hi⟩).symm
      · simp only [liftCfg, mergeCfg, hi, ↓reduceDIte, ext₀, e.apply_symm_apply]
    -- Every `ext ≠ ext₀` has `liftCfg (mergeCfg S r ext) ∉ C`.
    rw [sum_eq_single ext₀]
    · by_cases hrr : r = r'
      · subst hrr
        simp only [ψ, hmerge₀, hc₀, ↓reduceIte, hnorm_sq, hScard]
      · have hnot : liftCfg (mergeCfg S r' ext₀) ∉ C := by
          intro hc'
          have hne : c₀ ≠ liftCfg (mergeCfg S r' ext₀) := by
            intro heq
            apply hrr
            funext i
            have hi := congrFun heq i.val
            simp only [liftCfg, mergeCfg, i.property, ↓reduceDIte] at hi
            have h1 : c₀ i.val = e (r i) := congrFun hc₀_res i
            exact e.injective (h1.symm.trans hi)
          have hsub :
              Sᶜ ⊆ univ.filter (fun i : Fin n => c₀ i = liftCfg (mergeCfg S r' ext₀) i) := by
            intro i hi
            have hni : i ∉ S := mem_compl.1 hi
            refine mem_filter.2 ⟨mem_univ i, ?_⟩
            simp only [liftCfg, mergeCfg, hni, ↓reduceDIte, ext₀, e.apply_symm_apply]
          have hle : Sᶜ.card ≤ #{i : Fin n | c₀ i = liftCfg (mergeCfg S r' ext₀) i} :=
            card_le_card hsub
          have hcompl : Sᶜ.card = n - k := by
            rw [card_compl, Fintype.card_fin, hScard]
          have hlt := hagree c₀ hc₀ _ hc' hne
          omega
        simp [ψ, hmerge₀, hc₀, hnot, hrr]
    · intro ext _ hext
      have hnot : liftCfg (mergeCfg S r ext) ∉ C := by
        intro hc
        have heq_sub : (⟨liftCfg (mergeCfg S r ext), hc⟩ : {c // c ∈ C}) = ⟨c₀, hc₀⟩ := by
          apply hres_inj
          funext i
          have h1 : c₀ i.val = e (r i) := congrFun hc₀_res i
          simp only [res, liftCfg, mergeCfg, i.property, ↓reduceDIte, h1]
        have heq : liftCfg (mergeCfg S r ext) = c₀ := congrArg Subtype.val heq_sub
        apply hext
        funext i
        have hi := congrFun heq i.val
        simp only [liftCfg, mergeCfg, i.property, ↓reduceDIte] at hi
        exact e.injective (by simpa [ext₀] using hi)
      simp [ψ, hnot]
    · simp
  have hMargAll : ∀ S' : Finset (Fin n), S'.card < k + 1 → IsUniformMarginal ψ S' := by
    intro S' hS'
    have hle : S'.card ≤ k := Nat.lt_succ_iff.1 hS'
    have hkn : k ≤ Fintype.card (Fin n) := by simp; omega
    obtain ⟨T, hST, hTcard⟩ := exists_superset_card_eq hle hkn
    exact isUniformMarginal_of_subset hST (hMargK T hTcard)
  have hnorm1 : star ψ ⬝ᵥ ψ = 1 := norm_eq_one_of_isUniformMarginal (hMargAll ∅ (by simp))
  refine ⟨Submodule.span ℂ {ψ}, ?_, ?_⟩
  · have hne : ψ ≠ 0 := fun h0 => by simp [h0] at hnorm1
    exact finrank_span_singleton hne
  · exact (isQuditPure_span_singleton_iff_isUniformMarginal hnorm1).2 hMargAll

end ClassicalMDS

/-! ### Extended Reed–Solomon `AME(n, q)` for every prime power `q ≥ n - 1` -/

section ExtendedReedSolomonAME

/-- Extended Reed–Solomon encoding of a polynomial `f` of degree `< k` over `F` at length `n ≥ 2`:
evaluates `f` at `n - 1` distinct points `α 0, …, α (n - 2)` and appends the degree-`(k - 1)`
coefficient `f.coeff (k - 1)` at the last coordinate. -/
private def extRSEncode {F : Type*} [Field F] {n : ℕ} (k : ℕ)
    (α : Fin (n - 1) ↪ F) (f : F[X]) : Fin n → F :=
  fun i => if h : i.val < n - 1 then f.eval (α ⟨i.val, h⟩) else f.coeff (k - 1)

private theorem extRSEncode_sub {F : Type*} [Field F] {n : ℕ} (k : ℕ)
    (α : Fin (n - 1) ↪ F) (f g : F[X]) (i : Fin n) :
    extRSEncode k α (f - g) i = extRSEncode k α f i - extRSEncode k α g i := by
  dsimp only [extRSEncode]
  split_ifs <;> simp

private theorem card_agree_extRSEncode_lt {F : Type*} [Field F] [DecidableEq F]
    {n : ℕ} (hn : 2 ≤ n) {k : ℕ} (hk : 1 ≤ k) (α : Fin (n - 1) ↪ F)
    {f g : F[X]} (hf : f ∈ Polynomial.degreeLT F k) (hg : g ∈ Polynomial.degreeLT F k)
    (hne : f ≠ g) :
    #{i : Fin n | extRSEncode k α f i = extRSEncode k α g i} < k := by
  set h : F[X] := f - g
  have hh0 : h ≠ 0 := sub_ne_zero.2 hne
  have hh_mem : h ∈ Polynomial.degreeLT F k := Submodule.sub_mem _ hf hg
  have hh_deg : h.natDegree < k := (natDegree_lt_iff_degree_lt hh0).2 (mem_degreeLT.1 hh_mem)
  have hiff : ∀ i : Fin n,
      (extRSEncode k α f i = extRSEncode k α g i) ↔ extRSEncode k α h i = 0 := by
    intro i
    rw [extRSEncode_sub, sub_eq_zero]
  let last : Fin n := ⟨n - 1, by omega⟩
  let emb : Fin (n - 1) ↪ Fin n :=
    ⟨fun j => ⟨j.val, by omega⟩, fun a b hab => Fin.ext (Fin.mk.inj hab)⟩
  have hroots : #{j : Fin (n - 1) | h.eval (α j) = 0} ≤ h.natDegree :=
    card_filter_eval_eq_zero_le_natDegree α.injective hh0
  have hfilt_eq : univ.filter (fun i : Fin n => extRSEncode k α f i = extRSEncode k α g i) =
      univ.filter (fun i : Fin n => extRSEncode k α h i = 0) := by
    ext i; simp [hiff]
  rw [hfilt_eq]
  have hsub : univ.filter (fun i : Fin n => extRSEncode k α h i = 0) ⊆
      (if h.coeff (k - 1) = 0 then {last} else ∅) ∪
      (univ.filter (fun j : Fin (n - 1) => h.eval (α j) = 0)).map emb := by
    intro i hi
    have hzi : extRSEncode k α h i = 0 := (mem_filter.1 hi).2
    by_cases hlt : i.val < n - 1
    · apply mem_union_right
      rw [mem_map]
      refine ⟨⟨i.val, hlt⟩, mem_filter.2 ⟨mem_univ _, ?_⟩, Fin.ext rfl⟩
      simpa [extRSEncode, hlt] using hzi
    · apply mem_union_left
      have hilast : i = last := Fin.ext (by dsimp only [last]; omega)
      have hcoeff0 : h.coeff (k - 1) = 0 := by simpa [extRSEncode, hlt] using hzi
      simp [hcoeff0, hilast]
  have hcard_le : #{i : Fin n | extRSEncode k α h i = 0} ≤
      (if h.coeff (k - 1) = 0 then 1 else 0) + #{j : Fin (n - 1) | h.eval (α j) = 0} := by
    calc #{i : Fin n | extRSEncode k α h i = 0}
        ≤ #((if h.coeff (k - 1) = 0 then {last} else ∅) ∪
            (univ.filter (fun j : Fin (n - 1) => h.eval (α j) = 0)).map emb) := card_le_card hsub
      _ ≤ #(if h.coeff (k - 1) = 0 then ({last} : Finset (Fin n)) else ∅) +
          #((univ.filter (fun j : Fin (n - 1) => h.eval (α j) = 0)).map emb) := card_union_le _ _
      _ = (if h.coeff (k - 1) = 0 then 1 else 0) + #{j : Fin (n - 1) | h.eval (α j) = 0} := by
          rw [card_map]
          split_ifs <;> simp
  by_cases hc : h.coeff (k - 1) = 0
  · have hdeg_lt : h.natDegree < k - 1 := by
      have hne_deg : h.natDegree ≠ k - 1 := by
        intro heq
        exact leadingCoeff_ne_zero.2 hh0 (by rw [leadingCoeff, heq, hc])
      omega
    simp only [hc, ↓reduceIte] at hcard_le
    omega
  · simp only [hc, ↓reduceIte, zero_add] at hcard_le
    omega

/-- **Extended Reed–Solomon `AME(n, q)` for every `n` and every prime power `q = p ^ e ≥ n - 1`**
(Helwig–Cui arXiv:1306.2536, Theorem 1; Huber–Grassl, Quantum 4, 284 (2020), Proposition 3). -/
theorem exists_ame_of_primePow_ge {n p e : ℕ} (hp : p.Prime) (he : 0 < e)
    (hle : n ≤ p ^ e + 1) [NeZero (p ^ e)] :
    ∃ Q : QCode (Fin n → ZMod (p ^ e)), finrank ℂ Q = 1 ∧ Q.IsQuditPure (n / 2 + 1) := by
  classical
  by_cases hn2 : n < 2
  · have hk0 : n / 2 = 0 := by omega
    rw [hk0]
    refine exists_isQuditPure_of_classicalMDS (α := ZMod (p ^ e)) (ZMod.card (p ^ e))
      ({(fun _ => 0)} : Finset (Fin n → ZMod (p ^ e))) (by simp) (by omega) ?_
    intro c hc c' hc' hne
    rw [mem_singleton.1 hc, mem_singleton.1 hc'] at hne
    exact absurd rfl hne
  · push Not at hn2
    set k := n / 2
    have hk1 : 1 ≤ k := by omega
    have h2k : 2 * k ≤ n := by omega
    have : Fact p.Prime := ⟨hp⟩
    let F := GaloisField p e
    have hcardF_nat : Nat.card F = p ^ e := GaloisField.card p e he.ne'
    have hfinF : Finite F := Nat.finite_of_card_ne_zero (by rw [hcardF_nat]; exact NeZero.ne _)
    let : Fintype F := Fintype.ofFinite F
    have hcardF : Fintype.card F = p ^ e := by rwa [← Nat.card_eq_fintype_card]
    have hnm1 : n - 1 ≤ p ^ e := by omega
    let α : Fin (n - 1) ↪ F :=
      (Fin.castLEEmb hnm1).trans (Fintype.equivFinOfCardEq hcardF).symm.toEmbedding
    let polyOf : (Fin k → F) → F[X] := fun u => ((degreeLTEquiv F k).symm u).val
    have hpoly_mem : ∀ u, polyOf u ∈ Polynomial.degreeLT F k := fun u =>
      ((degreeLTEquiv F k).symm u).property
    let enc : (Fin k → F) → (Fin n → F) := fun u => extRSEncode k α (polyOf u)
    have henc_inj : Injective enc := by
      intro u v huv
      by_contra hne
      have hpne : polyOf u ≠ polyOf v := fun h => hne ((degreeLTEquiv F k).symm.injective
        (Subtype.ext h))
      have hlt := card_agree_extRSEncode_lt hn2 hk1 α (hpoly_mem u) (hpoly_mem v) hpne
      have hall : #{i : Fin n | enc u i = enc v i} = n := by
        have : univ.filter (fun i : Fin n => enc u i = enc v i) = univ := by
          ext i; simp [huv]
        rw [this, card_univ, Fintype.card_fin]
      change #{i : Fin n | enc u i = enc v i} < k at hlt
      omega
    let C : Finset (Fin n → F) := univ.image enc
    have hCcard : #C = (p ^ e) ^ k := by
      rw [card_image_of_injective _ henc_inj, card_univ, Fintype.card_fun, hcardF, Fintype.card_fin]
    refine exists_isQuditPure_of_classicalMDS hcardF C hCcard h2k ?_
    intro c hc c' hc' hne
    obtain ⟨u, -, rfl⟩ := mem_image.1 hc
    obtain ⟨v, -, rfl⟩ := mem_image.1 hc'
    have hpne : polyOf u ≠ polyOf v := fun h => hne (by simp [enc, h])
    exact card_agree_extRSEncode_lt hn2 hk1 α (hpoly_mem u) (hpoly_mem v) hpne

private theorem exists_ame_cast {n d₁ d₂ : ℕ} [NeZero d₁] [NeZero d₂] (h : d₁ = d₂)
    (hQ : ∃ Q : QCode (Fin n → ZMod d₁), finrank ℂ Q = 1 ∧ Q.IsQuditPure (n / 2 + 1)) :
    ∃ Q : QCode (Fin n → ZMod d₂), finrank ℂ Q = 1 ∧ Q.IsQuditPure (n / 2 + 1) := by
  subst h; exact hQ

private theorem exists_ame_dim_one (n : ℕ) :
    ∃ Q : QCode (Fin n → ZMod 1), finrank ℂ Q = 1 ∧ Q.IsQuditPure (n / 2 + 1) := by
  classical
  refine exists_isQuditPure_of_classicalMDS (α := ZMod 1) (ZMod.card 1)
    ({(fun _ => 0)} : Finset (Fin n → ZMod 1)) (by simp) (by omega) ?_
  intro c hc c' hc' hne
  rw [mem_singleton.1 hc, mem_singleton.1 hc'] at hne
  exact absurd rfl hne

private theorem exists_ame_of_primePow_factors_ge_aux (n d : ℕ) :
    ∀ [NeZero d],
      (∀ p : ℕ, p.Prime → p ∣ d → n ≤ p ^ (d.factorization p) + 1) →
      ∃ Q : QCode (Fin n → ZMod d), finrank ℂ Q = 1 ∧ Q.IsQuditPure (n / 2 + 1) := by
  induction d using Nat.recOnPrimeCoprime with
  | zero =>
    intro h0 _
    exact absurd rfl (NeZero.ne 0)
  | prime_pow p e hp =>
    intro hpe hfac
    rcases Nat.eq_zero_or_pos e with rfl | he
    · exact exists_ame_cast (pow_zero p).symm (exists_ame_dim_one n)
    · have hdvd : p ∣ p ^ e := dvd_pow_self p he.ne'
      have hle : n ≤ p ^ e + 1 := by
        have h := hfac p hp hdvd
        rwa [hp.factorization_pow, Finsupp.single_eq_same] at h
      exact exists_ame_of_primePow_ge hp he hle
  | coprime a b ha hb hab iha ihb =>
    intro _ hfac
    have ha0 : a ≠ 0 := by omega
    have hb0 : b ≠ 0 := by omega
    have : NeZero a := ⟨ha0⟩
    have : NeZero b := ⟨hb0⟩
    have hfa : ∀ p : ℕ, p.Prime → p ∣ a → n ≤ p ^ (a.factorization p) + 1 := by
      intro p hp hpa
      have h := hfac p hp (dvd_mul_of_dvd_left hpa b)
      have hnotb : ¬ p ∣ b := fun hpb => hp.not_dvd_one (hab ▸ Nat.dvd_gcd hpa hpb)
      have hfb0 : b.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hnotb
      rw [Nat.factorization_mul ha0 hb0, Finsupp.add_apply, hfb0, add_zero] at h
      exact h
    have hfb : ∀ p : ℕ, p.Prime → p ∣ b → n ≤ p ^ (b.factorization p) + 1 := by
      intro p hp hpb
      have h := hfac p hp (dvd_mul_of_dvd_right hpb a)
      have hnota : ¬ p ∣ a := fun hpa => hp.not_dvd_one (hab ▸ Nat.dvd_gcd hpa hpb)
      have hfa0 : a.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hnota
      rw [Nat.factorization_mul ha0 hb0, Finsupp.add_apply, hfa0, zero_add] at h
      exact h
    exact exists_isQuditPure_mul (iha hfa) (ihb hfb)

/-- **MacNeish-type universal `AME(n, d)` existence for composite local dimensions:**
for every `n : ℕ` and every `d ≥ 1` whose prime-power factors `p ^ e ∥ d` all satisfy
`n ≤ p ^ e + 1` (i.e., `p ^ e ≥ n - 1`), an `AME(n, d)` state (`((n, 1, n / 2 + 1))_d`) exists,
combining extended Reed–Solomon `AME(n, q)` with general tensor-product closure
(`QCode.exists_isQuditPure_mul`). -/
theorem exists_ame_of_primePow_factors_ge {n d : ℕ} [NeZero d]
    (hfac : ∀ p : ℕ, p.Prime → p ∣ d → n ≤ p ^ (d.factorization p) + 1) :
    ∃ Q : QCode (Fin n → ZMod d), finrank ℂ Q = 1 ∧ Q.IsQuditPure (n / 2 + 1) :=
  exists_ame_of_primePow_factors_ge_aux n d hfac

/-- **`AME(n, d)` exists for every `(n - 1)`-rough local dimension `d ≥ 1`:**
if every prime factor `p` of `d` satisfies `n ≤ p + 1`, then `AME(n, d)` exists. -/
theorem exists_ame_of_all_prime_ge {n d : ℕ} [NeZero d]
    (hprime : ∀ p : ℕ, p.Prime → p ∣ d → n ≤ p + 1) :
    ∃ Q : QCode (Fin n → ZMod d), finrank ℂ Q = 1 ∧ Q.IsQuditPure (n / 2 + 1) := by
  refine exists_ame_of_primePow_factors_ge fun p hp hpd => ?_
  have h1 := hprime p hp hpd
  have hpos : 0 < d.factorization p :=
    Nat.Prime.factorization_pos_of_dvd hp (NeZero.ne d) hpd
  have hpow : p ≤ p ^ (d.factorization p) := Nat.le_self_pow hpos.ne' p
  omega

/-- **Universal asymptotic existence of `AME(n, d)`:** for every `n : ℕ`, there exist arbitrarily
large local dimensions `d` (in fact every prime `p ≥ n - 1`) admitting an `AME(n, d)` state. -/
theorem exists_ame_ge (n N : ℕ) :
    ∃ (d : ℕ) (_ : NeZero d), N ≤ d ∧
      ∃ Q : QCode (Fin n → ZMod d), finrank ℂ Q = 1 ∧ Q.IsQuditPure (n / 2 + 1) := by
  obtain ⟨p, hge, hp⟩ := Nat.exists_infinite_primes (max N (max 2 n))
  have : NeZero p := ⟨hp.ne_zero⟩
  refine ⟨p, inferInstance, le_trans (le_max_left _ _) hge, ?_⟩
  have hnp : n ≤ p + 1 := by
    have : n ≤ p := le_trans (le_trans (le_max_right 2 n) (le_max_right N _)) hge
    omega
  exact exists_ame_cast (pow_one p)
    (exists_ame_of_primePow_ge (e := 1) hp (by omega) (by simpa using hnp))

/-- **`AME(8, d)` exists for every `d ≥ 1` whose prime-power factors are all `≥ 7`**
(including `d = 7, 8, 9, 11, 13, 16, 17, 19, 23, 25, 27, 49, 56, 63, ...`), complementing the
shadow lower bound `4 ≤ d` (`QCode.four_le_dim_of_ame_eight`). -/
theorem exists_ame_eight_of_primePow_factors_ge_seven {d : ℕ} [NeZero d]
    (hfac : ∀ p : ℕ, p.Prime → p ∣ d → 7 ≤ p ^ (d.factorization p)) :
    ∃ Q : QCode (Fin 8 → ZMod d), finrank ℂ Q = 1 ∧ Q.IsQuditPure 5 :=
  exists_ame_of_primePow_factors_ge (n := 8) fun p hp hpd => by
    have := hfac p hp hpd; omega

end ExtendedReedSolomonAME

end QCode
