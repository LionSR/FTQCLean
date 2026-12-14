/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.CompilingRegisterBudget
import FTQCLean.FT.ExactSynthesis.ZRotation

/-!
# Compiling circuits of small gates on large registers

Gottesman's Section 15.1.2 compiles a circuit of 2- and 3-qubit gates acting on an `n`-qubit
computer: each gate is written exactly with a bounded number of `CNOT`s and single-qubit gates,
and each single-qubit gate is approximated with Clifford + `T`. The library had the compiler for
a gate on the *whole* register `ι` (`CompilingMultiQubit.exists_register_compile`), whose
constant depends on `|ι|`, and the logarithmic compiler only from an abstract single-qubit
hypothesis `hsingle`. This file closes both gaps.

1. **Theorem 15.2 as a single-qubit compiler, from the norm equation**
   (`exists_single_compile_log_of_normEquationHyp`). The hypothesis
   `CliffordTExact.NormEquationHyp A B` (the arithmetic content of Theorem 15.2, see
   `FTQCLean.FT.ExactSynthesis.ZRotation`) gives a constant `A'` such that every
   `u ∈ U(2)` is within `δ`, up to a global phase, of a word over `{H, H†, T, T†}` of length at
   most `A' log (1/δ)`: this is the hypothesis `hsingle` of
   `CompilingMultiQubit.exists_register_compile_log`, which is therefore conditional only on
   `NormEquationHyp` (`exists_register_compile_log_of_normEquationHyp`).

2. **Embedding gates on `κ` qubits into a register `ι`** (`embMat`). For an injective
   `e : κ → ι` the matrix `embMat e M` acts as `M` on the qubits `e κ` and as the identity on
   the others. It is a star algebra homomorphism (`embStarAlgHom`), hence does not increase the
   operator norm (`norm_embMat_le`, the analogue of `CompilingMultiQubit.norm_onSite_le`), maps
   `onSite j K` to `onSite (e j) K` and `CNOT c t` to `CNOT (e c) (e t)`
   (`embMat_onSite`, `embMat_cnot`), hence Clifford + `T` register gates to Clifford + `T`
   register gates. A compiled circuit of a `κ`-qubit gate is moved into `ι` gate by gate
   with the same length and accuracy (`exists_embedded_compile`).

3. **The compiling budget for circuits of small gates on any register.** For every finite
   `κ` (in particular `Fin 2`, `Fin 3`) there is a constant `K` — independent of the register
   `ι` and of the circuit — such that every circuit of `T` gates, each a `κ`-qubit unitary on
   some `|κ|` qubits of `ι`, is compiled into Clifford + `T` register circuits of at most
   `K log^κ (2T/ε)` gates each (`κ = log 5 / log (3/2)`, Solovay–Kitaev, unconditional:
   `embedded_compiled_statDist_lt`), or `K log (2T/ε)` gates each under `NormEquationHyp`
   (`embedded_compiled_statDist_lt_log`), with output distribution within `ε / 2` of the ideal
   one, and with the budget `q ≤ p_l ∑ |w_i|`, `p_l T K log^κ (2T/ε) < ε / 2` giving an output
   distribution within `ε`.

## Main statements

* `CompilingEmbedded.exists_single_compile_log_of_normEquationHyp`,
  `CompilingEmbedded.exists_register_compile_log_of_normEquationHyp`.
* `CompilingEmbedded.embMat`, `CompilingEmbedded.embStarAlgHom`,
  `CompilingEmbedded.norm_embMat_le`, `CompilingEmbedded.embMat_onSite`,
  `CompilingEmbedded.embMat_cnot`, `CompilingEmbedded.exists_embedded_compile`.
* `CompilingEmbedded.compiled_budget`: the budget from any gate-by-gate compiler.
* `CompilingEmbedded.embedded_compiled_statDist_lt`,
  `CompilingEmbedded.embedded_compiled_statDist_lt_log`.

## Restrictions

* `NormEquationHyp` (the solvability of the norm equations of Ross–Selinger at logarithmic
  exponents) is a hypothesis; see `FTQCLean.FT.ExactSynthesis.ZRotation`. The polylogarithmic
  statements are unconditional.
* The failure probability `q ≤ p_l ∑ |w_i|` of the fault-tolerant simulation remains a
  hypothesis here; `FTQCLean.FT.Tower.MagicCompiled` composes the budget with the magic-state
  tower `MTower`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft),
Section 15.1.2 (Theorem 15.2 and the paragraph after it).
-/

open Matrix Finset CompilingMultiQubit CompilingRegisterBudget CompilingBudget SolovayKitaev
open scoped Matrix.Norms.L2Operator

namespace CompilingEmbedded

local notation "SU[" n "]" => Matrix.specialUnitaryGroup n ℂ

/-! ### Theorem 15.2 as a single-qubit compiler -/

theorem log_two_le_log_one_div {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) :
    Real.log 2 ≤ Real.log (1 / δ) :=
  Real.log_le_log (by norm_num) (by rw [le_one_div (by norm_num) hδ]; linarith)

/-- **Theorem 15.2 from the norm equation, as the single-qubit compiler `hsingle`**: under
`NormEquationHyp A B` there is `A'` such that every `u ∈ U(2)` is within `δ ∈ (0, 1/2]`, up to a
global phase, of a word over `{H, H†, T, T†}` of length at most `A' log (1/δ)`. -/
theorem exists_single_compile_log_of_normEquationHyp {A B : ℝ}
    (h : CliffordTExact.NormEquationHyp A B) :
    ∃ A' : ℝ, ∀ (u : Matrix.unitaryGroup F2 ℂ) (δ : ℝ), 0 < δ → δ ≤ 1 / 2 →
      ∃ (μ : ℂ) (w : List SU[F2]), ‖μ‖ = 1 ∧ IsWord cliffordTGateSet w ∧
        ‖μ • ((w.prod : SU[F2]) : Matrix F2 F2 ℂ) - u‖ < δ ∧
        (w.length : ℝ) ≤ A' * Real.log (1 / δ) := by
  set A₁ := max A 0
  set c := 216 * (3 * (A * Real.log 3 + B) + 2) + 353
  set c₁ := max c 0
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hA₁ : 0 ≤ A₁ := le_max_right _ _
  have hc₁ : 0 ≤ c₁ := le_max_right _ _
  set X := 648 * A₁ * Real.log 2 + c₁ with hX
  have hX0 : 0 ≤ X := by positivity
  refine ⟨648 * A₁ + X / Real.log 2, fun u δ hδ hδ2 => ?_⟩
  have hε : 0 < δ / 2 := by positivity
  have hε2 : δ / 2 ≤ 1 / 2 := by linarith
  obtain ⟨L, hL, hnet⟩ := CliffordTExact.isNet_log_of_normEquationHyp h hε hε2
  obtain ⟨μ, hμ, hμU⟩ := exists_phase_mem_specialUnitaryGroup u
  obtain ⟨l, hl, hlen, hdist⟩ := hnet ⟨_, hμU⟩
  have hμ0 : μ ≠ 0 := fun h => by simp [h] at hμ
  refine ⟨μ, l, hμ, hl, ?_, ?_⟩
  · have hsub : μ • ((l.prod : SU[F2]) : Matrix F2 F2 ℂ) - u =
        μ • (((l.prod : SU[F2]) : Matrix F2 F2 ℂ) - μ⁻¹ • (u : Matrix F2 F2 ℂ)) := by
      rw [smul_sub, smul_smul, mul_inv_cancel₀ hμ0, one_smul]
    rw [hsub, norm_smul, hμ, one_mul]
    exact hdist.trans_lt (by linarith)
  · have hlog : Real.log (1 / (δ / 2)) = Real.log 2 + Real.log (1 / δ) := by
      rw [show 1 / (δ / 2) = 2 * (1 / δ) by field_simp,
        Real.log_mul (by norm_num) (by positivity)]
    have hℓ := log_two_le_log_one_div hδ hδ2
    set ℓ := Real.log (1 / δ)
    have hA : A * Real.log (1 / (δ / 2)) ≤ A₁ * (Real.log 2 + ℓ) := by
      rw [hlog]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
    have hLl : (l.length : ℝ) ≤ L := by exact_mod_cast hlen
    have hc : c ≤ c₁ := le_max_left _ _
    have hlen' : (l.length : ℝ) ≤ 648 * A₁ * ℓ + X := by
      rw [hX]
      have : (L : ℝ) ≤ 648 * (A * Real.log (1 / (δ / 2))) + c := by linarith
      nlinarith
    have key : X ≤ X / Real.log 2 * ℓ :=
      calc X = X / Real.log 2 * Real.log 2 := by field_simp
        _ ≤ X / Real.log 2 * ℓ := mul_le_mul_of_nonneg_left hℓ (div_nonneg hX0 hl2.le)
    nlinarith

/-- **The `O(log 1/δ)` multi-qubit compiler, conditional only on `NormEquationHyp`**
(Gottesman, Section 15.1.2, with Theorem 15.2 reduced to the norm equation): every
`U ∈ U(2^n)` is within `δ`, up to a global phase, of at most `K log (1/δ)` single-qubit
Clifford + `T` gates and `CNOT`s. -/
theorem exists_register_compile_log_of_normEquationHyp (ι : Type) [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {A B : ℝ} (h : CliffordTExact.NormEquationHyp A B) :
    ∃ K : ℝ, ∀ (U : Matrix.unitaryGroup (ι → F2) ℂ) (δ : ℝ), 0 < δ → δ ≤ 1 / 2 →
      ∃ (μ : ℂ) (l : List (Matrix (ι → F2) (ι → F2) ℂ)), ‖μ‖ = 1 ∧
        (∀ M ∈ l, M ∈ cliffordTRegisterGates ι) ∧
        ‖μ • l.prod - (U : Matrix (ι → F2) (ι → F2) ℂ)‖ < δ ∧
        (l.length : ℝ) ≤ K * Real.log (1 / δ) := by
  obtain ⟨A', hA'⟩ := exists_single_compile_log_of_normEquationHyp h
  exact exists_register_compile_log ι hA'

/-! ### Embedding gates on a few qubits into a register -/

section Embed

variable {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]

/-- **A gate on the qubits `κ` placed on the qubits `e κ` of the register `ι`**: the entry at
`(t, s)` is `M (t ∘ e) (s ∘ e)` if `t` and `s` agree off the image of `e`, and `0` otherwise. -/
noncomputable def embMat (e : κ → ι) (M : Matrix (κ → F2) (κ → F2) ℂ) :
    Matrix (ι → F2) (ι → F2) ℂ :=
  Matrix.of fun t s => if ∀ i, (∀ k, e k ≠ i) → t i = s i then M (t ∘ e) (s ∘ e) else 0

omit [DecidableEq κ] in
theorem embMat_apply (e : κ → ι) (M : Matrix (κ → F2) (κ → F2) ℂ) (t s : ι → F2) :
    embMat e M t s = if ∀ i, (∀ k, e k ≠ i) → t i = s i then M (t ∘ e) (s ∘ e) else 0 :=
  rfl

/-- The basis vectors agreeing with `s` off the image of `e` are parametrised by their values
on `κ`. -/
theorem sum_agree {e : κ → ι} (he : Function.Injective e) (s : ι → F2) (f : (κ → F2) → ℂ) :
    (∑ u : ι → F2, if ∀ i, (∀ k, e k ≠ i) → u i = s i then f (u ∘ e) else 0) = ∑ v, f v := by
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (fun u => u ∘ e) (fun v => Function.extend e v s)
    (fun _ _ => Finset.mem_univ _) (fun v _ => ?_) (fun u hu => ?_) (fun v _ => ?_)
    (fun _ _ => rfl)
  · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => ?_⟩
    exact Function.extend_apply' _ _ _ fun ⟨k, hk⟩ => hi k hk
  · have hu' := (Finset.mem_filter.mp hu).2
    funext i
    by_cases h : ∃ k, e k = i
    · obtain ⟨k, rfl⟩ := h
      exact he.extend_apply _ _ k
    · rw [Function.extend_apply' _ _ _ h]
      exact (hu' i fun k hk => h ⟨k, hk⟩).symm
  · funext k
    exact he.extend_apply v s k

theorem embMat_mul {e : κ → ι} (he : Function.Injective e) (M N : Matrix (κ → F2) (κ → F2) ℂ) :
    embMat e (M * N) = embMat e M * embMat e N := by
  ext t s
  simp only [embMat_apply, Matrix.mul_apply]
  by_cases hts : ∀ i, (∀ k, e k ≠ i) → t i = s i
  · rw [ite_eq_left hts, ← sum_agree he s fun v => M (t ∘ e) v * N v (s ∘ e)]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hus : ∀ i, (∀ k, e k ≠ i) → u i = s i
    · have htu : ∀ i, (∀ k, e k ≠ i) → t i = u i := fun i hi =>
        (hts i hi).trans (hus i hi).symm
      rw [ite_eq_left htu, ite_eq_left hus, ite_eq_left hus]
    · rw [ite_eq_right hus, ite_eq_right hus, mul_zero]
  · rw [ite_eq_right hts]
    symm
    refine Finset.sum_eq_zero fun u _ => ?_
    by_cases htu : ∀ i, (∀ k, e k ≠ i) → t i = u i
    · by_cases hus : ∀ i, (∀ k, e k ≠ i) → u i = s i
      · exact absurd (fun i hi => (htu i hi).trans (hus i hi)) hts
      · rw [ite_eq_right hus, mul_zero]
    · rw [ite_eq_right htu, zero_mul]

omit [DecidableEq κ] in
theorem embMat_one {e : κ → ι} : embMat e (1 : Matrix (κ → F2) (κ → F2) ℂ) = 1 := by
  ext t s
  rw [embMat_apply, Matrix.one_apply, Matrix.one_apply]
  by_cases hts : t = s
  · subst hts
    simp
  · rw [ite_eq_right hts]
    split_ifs with h1 h2
    · refine absurd (funext fun i => ?_) hts
      by_cases h : ∃ k, e k = i
      · obtain ⟨k, rfl⟩ := h
        exact congrFun h2 k
      · exact h1 i fun k hk => h ⟨k, hk⟩
    · rfl
    · rfl

omit [DecidableEq κ] in
theorem embMat_conjTranspose (e : κ → ι) (M : Matrix (κ → F2) (κ → F2) ℂ) :
    (embMat e M)ᴴ = embMat e Mᴴ := by
  ext t s
  rw [Matrix.conjTranspose_apply, embMat_apply, embMat_apply, Matrix.conjTranspose_apply]
  have hiff : (∀ i, (∀ k, e k ≠ i) → s i = t i) ↔ ∀ i, (∀ k, e k ≠ i) → t i = s i :=
    ⟨fun h i hi => (h i hi).symm, fun h i hi => (h i hi).symm⟩
  by_cases h : ∀ i, (∀ k, e k ≠ i) → t i = s i
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
  · rw [ite_eq_right (fun h' => h (hiff.mp h')), ite_eq_right h, star_zero]

omit [DecidableEq κ] in
theorem embMat_add (e : κ → ι) (M N : Matrix (κ → F2) (κ → F2) ℂ) :
    embMat e (M + N) = embMat e M + embMat e N := by
  ext t s
  simp only [embMat_apply, Matrix.add_apply]
  split_ifs <;> simp

omit [DecidableEq κ] in
theorem embMat_smul (e : κ → ι) (c : ℂ) (M : Matrix (κ → F2) (κ → F2) ℂ) :
    embMat e (c • M) = c • embMat e M := by
  ext t s
  simp only [embMat_apply, Matrix.smul_apply]
  split_ifs <;> simp

omit [DecidableEq κ] in
theorem embMat_zero (e : κ → ι) : embMat e (0 : Matrix (κ → F2) (κ → F2) ℂ) = 0 := by
  ext t s
  simp [embMat_apply]

/-- `embMat e` as a star algebra homomorphism. -/
noncomputable def embStarAlgHom {e : κ → ι} (he : Function.Injective e) :
    Matrix (κ → F2) (κ → F2) ℂ →⋆ₙₐ[ℂ] Matrix (ι → F2) (ι → F2) ℂ where
  toFun := embMat e
  map_smul' := embMat_smul e
  map_zero' := embMat_zero e
  map_add' := embMat_add e
  map_mul' := embMat_mul he
  map_star' M := (embMat_conjTranspose e M).symm

/-- **Norm transfer**: `‖embMat e M‖ ≤ ‖M‖` in the `L²` operator norm. -/
theorem norm_embMat_le {e : κ → ι} (he : Function.Injective e)
    (M : Matrix (κ → F2) (κ → F2) ℂ) : ‖embMat e M‖ ≤ ‖M‖ :=
  NonUnitalStarAlgHom.norm_apply_le (embStarAlgHom he) M

omit [DecidableEq κ] in
theorem embMat_sub (e : κ → ι) (M N : Matrix (κ → F2) (κ → F2) ℂ) :
    embMat e (M - N) = embMat e M - embMat e N := by
  ext t s
  simp only [embMat_apply, Matrix.sub_apply]
  split_ifs <;> simp

theorem embMat_list_prod {e : κ → ι} (he : Function.Injective e) :
    ∀ l : List (Matrix (κ → F2) (κ → F2) ℂ), embMat e l.prod = (l.map (embMat e)).prod
  | [] => by simp [embMat_one]
  | M :: l => by rw [List.prod_cons, embMat_mul he, embMat_list_prod he l, List.map_cons,
      List.prod_cons]

theorem embMat_mem_unitary {e : κ → ι} (he : Function.Injective e)
    {U : Matrix (κ → F2) (κ → F2) ℂ} (hU : U ∈ unitary (Matrix (κ → F2) (κ → F2) ℂ)) :
    embMat e U ∈ unitary (Matrix (ι → F2) (ι → F2) ℂ) := by
  rw [Unitary.mem_iff]
  have hs : star (embMat e U) = embMat e (star U) := embMat_conjTranspose e U
  rw [hs, ← embMat_mul he, ← embMat_mul he, Unitary.star_mul_self_of_mem hU,
    Unitary.mul_star_self_of_mem hU, embMat_one]
  exact ⟨rfl, rfl⟩

/-- A `κ`-qubit unitary placed on the qubits `e κ` of the register. -/
noncomputable def embU {e : κ → ι} (he : Function.Injective e)
    (U : Matrix.unitaryGroup (κ → F2) ℂ) : Matrix.unitaryGroup (ι → F2) ℂ :=
  ⟨embMat e U, embMat_mem_unitary he U.property⟩

theorem onSite_apply_entry' {ν : Type*} [Fintype ν] [DecidableEq ν] (j : ν)
    (K : Matrix F2 F2 ℂ) (t s : ν → F2) :
    Qubit.onSite j K t s = if ∀ i ≠ j, t i = s i then K (t j) (s j) else 0 := by
  simp only [Qubit.onSite_eq_piKronecker]
  rw [Matrix.piKronecker_update_apply]
  simp only [Matrix.one_apply, Finset.prod_ite_zero, Finset.prod_const_one, Finset.mem_compl,
    Finset.mem_singleton, mul_ite, mul_one, mul_zero]

/-- **A single-qubit gate on `j` is moved to the qubit `e j`.** -/
theorem embMat_onSite {e : κ → ι} (he : Function.Injective e) (j : κ) (K : Matrix F2 F2 ℂ) :
    embMat e (Qubit.onSite j K) = Qubit.onSite (e j) K := by
  ext t s
  rw [embMat_apply, onSite_apply_entry', onSite_apply_entry']
  simp only [Function.comp_apply]
  have hiff : ((∀ i, (∀ k, e k ≠ i) → t i = s i) ∧ ∀ k ≠ j, t (e k) = s (e k)) ↔
      ∀ i ≠ e j, t i = s i := by
    constructor
    · rintro ⟨h1, h2⟩ i hi
      by_cases h : ∃ k, e k = i
      · obtain ⟨k, rfl⟩ := h
        exact h2 k fun hk => hi (hk ▸ rfl)
      · exact h1 i fun k hk => h ⟨k, hk⟩
    · intro h
      exact ⟨fun i hi => h i fun hij => hi j hij.symm, fun k hk => h (e k) (he.ne hk)⟩
  by_cases h : ∀ i ≠ e j, t i = s i
  · obtain ⟨h1, h2⟩ := hiff.mpr h
    rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left h]
  · rw [ite_eq_right h]
    split_ifs with h1 h2
    · exact absurd (hiff.mp ⟨h1, h2⟩) h
    · rfl
    · rfl

/-- **A `CNOT` on `(c, t)` is moved to the qubits `(e c, e t)`.** -/
theorem embMat_cnot {e : κ → ι} (he : Function.Injective e) (c t : κ) :
    embMat e (Clifford.cnot c t) = Clifford.cnot (e c) (e t) := by
  ext s' s
  rw [embMat_apply]
  simp only [Clifford.cnot, Matrix.of_apply, Function.comp_apply]
  have hiff : ((∀ i, (∀ k, e k ≠ i) → s' i = s i) ∧
      s' ∘ e = Function.update (s ∘ e) t (s (e t) + s (e c))) ↔
      s' = Function.update s (e t) (s (e t) + s (e c)) := by
    constructor
    · rintro ⟨h1, h2⟩
      funext i
      by_cases h : ∃ k, e k = i
      · obtain ⟨k, rfl⟩ := h
        have := congrFun h2 k
        simp only [Function.comp_apply, Function.update_apply, he.eq_iff] at this ⊢
        exact this
      · rw [Function.update_of_ne (fun hi => h ⟨t, hi.symm⟩)]
        exact h1 i fun k hk => h ⟨k, hk⟩
    · rintro rfl
      refine ⟨fun i hi => Function.update_of_ne (fun h => hi t h.symm) _ _, funext fun k => ?_⟩
      simp only [Function.comp_apply, Function.update_apply, he.eq_iff]
  by_cases h : s' = Function.update s (e t) (s (e t) + s (e c))
  · obtain ⟨h1, h2⟩ := hiff.mpr h
    rw [ite_eq_left h1, ite_eq_left h, ite_eq_left]
    simpa only [Function.comp_def] using h2
  · rw [ite_eq_right h]
    split_ifs with h1 h2
    · exact absurd (hiff.mp ⟨h1, by simpa only [Function.comp_def] using h2⟩) h
    · rfl
    · rfl

/-- **Clifford + `T` register gates on `κ` are moved to Clifford + `T` register gates on `ι`.** -/
theorem embMat_mem_cliffordTRegisterGates {e : κ → ι} (he : Function.Injective e)
    {M : Matrix (κ → F2) (κ → F2) ℂ} (hM : M ∈ cliffordTRegisterGates κ) :
    embMat e M ∈ cliffordTRegisterGates ι := by
  rcases hM with ⟨j, g, hg, rfl⟩ | ⟨c, t, hct, rfl⟩
  · exact Or.inl ⟨e j, g, hg, embMat_onSite he j _⟩
  · exact Or.inr ⟨e c, e t, he.ne hct, embMat_cnot he c t⟩

/-- **A compiler for `κ`-qubit gates compiles them on every register**, with the same lengths
and accuracies: a compiled circuit is moved into the register gate by gate. -/
theorem exists_embedded_compile {f : ℝ → ℝ}
    (hreg : ∀ (U : Matrix.unitaryGroup (κ → F2) ℂ) (δ : ℝ), 0 < δ → δ ≤ 1 / 2 →
      ∃ (μ : ℂ) (l : List (Matrix (κ → F2) (κ → F2) ℂ)), ‖μ‖ = 1 ∧
        (∀ M ∈ l, M ∈ cliffordTRegisterGates κ) ∧
        ‖μ • l.prod - (U : Matrix (κ → F2) (κ → F2) ℂ)‖ < δ ∧ (l.length : ℝ) ≤ f δ)
    {e : κ → ι} (he : Function.Injective e) (U : Matrix.unitaryGroup (κ → F2) ℂ) {δ : ℝ}
    (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) :
    ∃ (μ : ℂ) (l : List (Matrix (ι → F2) (ι → F2) ℂ)), ‖μ‖ = 1 ∧
      (∀ M ∈ l, M ∈ cliffordTRegisterGates ι) ∧
      ‖μ • l.prod - ((embU he U : Matrix.unitaryGroup (ι → F2) ℂ) :
        Matrix (ι → F2) (ι → F2) ℂ)‖ < δ ∧ (l.length : ℝ) ≤ f δ := by
  obtain ⟨μ, l, hμ, hl, hd, hlen⟩ := hreg U δ hδ hδ2
  refine ⟨μ, l.map (embMat e), hμ, fun M hM => ?_, ?_, by rwa [List.length_map]⟩
  · obtain ⟨M', hM', rfl⟩ := List.mem_map.mp hM
    exact embMat_mem_cliffordTRegisterGates he (hl M' hM')
  · change ‖μ • (l.map (embMat e)).prod - embMat e (U : Matrix (κ → F2) (κ → F2) ℂ)‖ < δ
    rw [← embMat_list_prod he, ← embMat_smul, ← embMat_sub e]
    exact (norm_embMat_le he _).trans_lt hd

end Embed

/-! ### The compiling budget -/

section Budget

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **The compiling budget from any gate-by-gate compiler** (Gottesman, Section 15.1.1): if every
gate `U i` of a circuit of `T ≥ 1` gates has, up to a phase, a Clifford + `T` register circuit
within `ε / (2T)` of at most `g` gates, then the compiled circuit (at most `T g` gates) has an
output distribution within `ε / 2` of the ideal one, and every fault-tolerant simulation of it
failing with probability `q ≤ p_l ∑ |w_i|`, `p_l T g < ε / 2`, is within `ε`. -/
theorem compiled_budget {T : ℕ} (hT : 0 < T) (U : Fin T → Matrix.unitaryGroup (ι → F2) ℂ)
    {ε g : ℝ} (hε : 0 < ε)
    (hcomp : ∀ i, ∃ (μ : ℂ) (l : List (Matrix (ι → F2) (ι → F2) ℂ)), ‖μ‖ = 1 ∧
      (∀ M ∈ l, M ∈ cliffordTRegisterGates ι) ∧
      ‖μ • l.prod - (U i : Matrix (ι → F2) (ι → F2) ℂ)‖ < ε / (2 * T) ∧
      (l.length : ℝ) ≤ g) :
    ∃ w : Fin T → List (Matrix (ι → F2) (ι → F2) ℂ),
      (∀ i, ∀ M ∈ w i, M ∈ cliffordTRegisterGates ι) ∧ (∀ i, ((w i).length : ℝ) ≤ g) ∧
      (∑ i, ((w i).length : ℝ) ≤ T * g) ∧
      ∀ ψ : EuclideanSpace ℂ (ι → F2), ‖ψ‖ = 1 →
        totalVariationDistance (born (circuitOut (List.ofFn fun i => (w i).prod).prod ψ))
            (born (circuitOut (List.ofFn fun i =>
              (U i : Matrix (ι → F2) (ι → F2) ℂ)).prod ψ)) < ε / 2 ∧
        ∀ (D' : (ι → F2) → ℝ) (q pl : ℝ), IsProbDist D' → 0 ≤ q → q ≤ 1 →
          q ≤ pl * ∑ i, ((w i).length : ℝ) → pl * (T * g) < ε / 2 →
          totalVariationDistance (fun x => q * D' x +
              (1 - q) * born (circuitOut (List.ofFn fun i => (w i).prod).prod ψ) x)
            (born (circuitOut (List.ofFn fun i =>
              (U i : Matrix (ι → F2) (ι → F2) ℂ)).prod ψ)) < ε := by
  choose μ w hμ hw hdist hlen using hcomp
  have hsum : ∑ i, ((w i).length : ℝ) ≤ T * g := by
    calc ∑ i, ((w i).length : ℝ) ≤ ∑ _i : Fin T, g := sum_le_sum fun i _ => hlen i
      _ = T * g := by simp
  refine ⟨w, hw, hlen, hsum, fun ψ hψ => ?_⟩
  have hdist' := statDist_born_compiled_lt hT U μ w hμ hw hdist hψ
  have hTδ : (T : ℝ) * (ε / (2 * T)) = ε / 2 := by
    have : (T : ℝ) ≠ 0 := by exact_mod_cast hT.ne'
    field_simp
  rw [hTδ] at hdist'
  refine ⟨hdist', fun D' q pl hD' hq0 hq1 hq hpl => ?_⟩
  have hU : (List.ofFn fun i => (U i : Matrix (ι → F2) (ι → F2) ℂ)).prod ∈
      unitary (Matrix (ι → F2) (ι → F2) ℂ) :=
    SolovayKitaev.list_prod_ofFn_mem_unitary fun i => (U i).property
  have hideal := isProbDist_born (n := ι → F2)
    (ψ := circuitOut (List.ofFn fun i => (U i : Matrix (ι → F2) (ι → F2) ℂ)).prod ψ)
    (by rw [norm_circuitOut_of_unitary hU, hψ])
  have hqlt : q < ε / 2 := by
    rcases le_or_gt 0 pl with hpl0 | hpl0
    · calc q ≤ pl * ∑ i, ((w i).length : ℝ) := hq
        _ ≤ pl * (T * g) := by gcongr
        _ < ε / 2 := hpl
    · have h0 : pl * ∑ i, ((w i).length : ℝ) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hpl0.le (sum_nonneg fun _ _ => Nat.cast_nonneg _)
      linarith
  refine (statDist_mixture_two_le hideal hD' hq0 hq1).trans_lt ?_
  linarith

theorem div_two_mul_le_half {T : ℕ} (hT : 0 < T) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    0 < ε / (2 * T) ∧ ε / (2 * T) ≤ 1 / 2 ∧
      Real.log (1 / (ε / (2 * T))) = Real.log (2 * T / ε) := by
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  refine ⟨by positivity, ?_, by rw [one_div_div]⟩
  rw [div_le_iff₀ (by positivity)]
  nlinarith

end Budget

/-! ### Circuits of small gates on any register -/

section Small

variable (κ : Type) [Fintype κ] [DecidableEq κ] [Nonempty κ]

omit [Nonempty κ] in
/-- **The compiling budget for circuits of `κ`-qubit gates, from any compiler of `κ`-qubit
gates**: the lengths and the accuracy of the compiler on `κ` carry over to every register. -/
theorem embedded_budget_of_compiler {f : ℝ → ℝ}
    (hreg : ∀ (U : Matrix.unitaryGroup (κ → F2) ℂ) (δ : ℝ), 0 < δ → δ ≤ 1 / 2 →
      ∃ (μ : ℂ) (l : List (Matrix (κ → F2) (κ → F2) ℂ)), ‖μ‖ = 1 ∧
        (∀ M ∈ l, M ∈ cliffordTRegisterGates κ) ∧
        ‖μ • l.prod - (U : Matrix (κ → F2) (κ → F2) ℂ)‖ < δ ∧ (l.length : ℝ) ≤ f δ)
    (ι : Type) [Fintype ι] [DecidableEq ι] {T : ℕ} (e : Fin T → κ → ι)
    (he : ∀ i, Function.Injective (e i)) (V : Fin T → Matrix.unitaryGroup (κ → F2) ℂ) {ε : ℝ}
    (hT : 0 < T) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ w : Fin T → List (Matrix (ι → F2) (ι → F2) ℂ),
      (∀ i, ∀ M ∈ w i, M ∈ cliffordTRegisterGates ι) ∧
      (∀ i, ((w i).length : ℝ) ≤ f (ε / (2 * T))) ∧
      (∑ i, ((w i).length : ℝ) ≤ T * f (ε / (2 * T))) ∧
      ∀ ψ : EuclideanSpace ℂ (ι → F2), ‖ψ‖ = 1 →
        totalVariationDistance (born (circuitOut (List.ofFn fun i => (w i).prod).prod ψ))
            (born (circuitOut (List.ofFn fun i =>
              ((embU (he i) (V i) : Matrix.unitaryGroup (ι → F2) ℂ) :
                Matrix (ι → F2) (ι → F2) ℂ)).prod ψ)) < ε / 2 ∧
        ∀ (D' : (ι → F2) → ℝ) (q pl : ℝ), IsProbDist D' → 0 ≤ q → q ≤ 1 →
          q ≤ pl * ∑ i, ((w i).length : ℝ) → pl * (T * f (ε / (2 * T))) < ε / 2 →
          totalVariationDistance (fun x => q * D' x +
              (1 - q) * born (circuitOut (List.ofFn fun i => (w i).prod).prod ψ) x)
            (born (circuitOut (List.ofFn fun i =>
              ((embU (he i) (V i) : Matrix.unitaryGroup (ι → F2) ℂ) :
                Matrix (ι → F2) (ι → F2) ℂ)).prod ψ)) < ε := by
  obtain ⟨hδ, hδ2, -⟩ := div_two_mul_le_half hT hε hε1
  exact compiled_budget hT (fun i => embU (he i) (V i)) hε fun i =>
    exists_embedded_compile hreg (he i) (V i) hδ hδ2

/-- **The compiling budget for circuits of small gates on any register, unconditionally**
(Gottesman, Sections 15.1.1–15.1.2, with Solovay–Kitaev). For every finite nonempty `κ` (the
2- and 3-qubit gates of the book are `κ = Fin 2`, `Fin 3`) there is `K` such that for **every**
register `ι` and every circuit of `T ≥ 1` gates `V i ∈ U(2^|κ|)` placed on the qubits
`e i κ` of `ι`, and every `ε ∈ (0, 1]`, there are Clifford + `T` register circuits `w i` of at
most `K log^κ (2T/ε)` gates each, whose output distribution is within `ε / 2` of the ideal one,
and within `ε` for every simulation failing with probability `q ≤ p_l ∑ |w i|`,
`p_l T K log^κ (2T/ε) < ε / 2`. The constant `K` does not depend on `ι`. -/
theorem embedded_compiled_statDist_lt :
    ∃ K : ℝ, ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (T : ℕ) (e : Fin T → κ → ι)
      (he : ∀ i, Function.Injective (e i)) (V : Fin T → Matrix.unitaryGroup (κ → F2) ℂ)
      (ε : ℝ), 0 < T → 0 < ε → ε ≤ 1 →
      ∃ w : Fin T → List (Matrix (ι → F2) (ι → F2) ℂ),
        (∀ i, ∀ M ∈ w i, M ∈ cliffordTRegisterGates ι) ∧
        (∀ i, ((w i).length : ℝ) ≤ K * Real.log (2 * T / ε) ^ skExponent) ∧
        (∑ i, ((w i).length : ℝ) ≤ T * (K * Real.log (2 * T / ε) ^ skExponent)) ∧
        ∀ ψ : EuclideanSpace ℂ (ι → F2), ‖ψ‖ = 1 →
          totalVariationDistance (born (circuitOut (List.ofFn fun i => (w i).prod).prod ψ))
              (born (circuitOut (List.ofFn fun i =>
                ((embU (he i) (V i) : Matrix.unitaryGroup (ι → F2) ℂ) :
                  Matrix (ι → F2) (ι → F2) ℂ)).prod ψ)) < ε / 2 ∧
          ∀ (D' : (ι → F2) → ℝ) (q pl : ℝ), IsProbDist D' → 0 ≤ q → q ≤ 1 →
            q ≤ pl * ∑ i, ((w i).length : ℝ) →
            pl * (T * (K * Real.log (2 * T / ε) ^ skExponent)) < ε / 2 →
            totalVariationDistance (fun x => q * D' x +
                (1 - q) * born (circuitOut (List.ofFn fun i => (w i).prod).prod ψ) x)
              (born (circuitOut (List.ofFn fun i =>
                ((embU (he i) (V i) : Matrix.unitaryGroup (ι → F2) ℂ) :
                  Matrix (ι → F2) (ι → F2) ℂ)).prod ψ)) < ε := by
  obtain ⟨K, hK⟩ := exists_cliffordT_register_approx κ
  refine ⟨K, fun ι _ _ T e he V ε hT hε hε1 => ?_⟩
  obtain ⟨-, -, hlog⟩ := div_two_mul_le_half hT hε hε1
  have h := embedded_budget_of_compiler κ (f := fun δ => K * Real.log (1 / δ) ^ skExponent) hK
    ι e he V hT hε hε1
  simp only [hlog] at h
  exact h

/-- **The compiling budget for circuits of small gates in `O(log 1/ε)`, conditional only on
`NormEquationHyp`** (Gottesman, Section 15.1.2 with Theorem 15.2): as
`embedded_compiled_statDist_lt`, with at most `K log (2T/ε)` gates per compiled gate. -/
theorem embedded_compiled_statDist_lt_log {A B : ℝ} (h : CliffordTExact.NormEquationHyp A B) :
    ∃ K : ℝ, ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (T : ℕ) (e : Fin T → κ → ι)
      (he : ∀ i, Function.Injective (e i)) (V : Fin T → Matrix.unitaryGroup (κ → F2) ℂ)
      (ε : ℝ), 0 < T → 0 < ε → ε ≤ 1 →
      ∃ w : Fin T → List (Matrix (ι → F2) (ι → F2) ℂ),
        (∀ i, ∀ M ∈ w i, M ∈ cliffordTRegisterGates ι) ∧
        (∀ i, ((w i).length : ℝ) ≤ K * Real.log (2 * T / ε)) ∧
        (∑ i, ((w i).length : ℝ) ≤ T * (K * Real.log (2 * T / ε))) ∧
        ∀ ψ : EuclideanSpace ℂ (ι → F2), ‖ψ‖ = 1 →
          totalVariationDistance (born (circuitOut (List.ofFn fun i => (w i).prod).prod ψ))
              (born (circuitOut (List.ofFn fun i =>
                ((embU (he i) (V i) : Matrix.unitaryGroup (ι → F2) ℂ) :
                  Matrix (ι → F2) (ι → F2) ℂ)).prod ψ)) < ε / 2 ∧
          ∀ (D' : (ι → F2) → ℝ) (q pl : ℝ), IsProbDist D' → 0 ≤ q → q ≤ 1 →
            q ≤ pl * ∑ i, ((w i).length : ℝ) →
            pl * (T * (K * Real.log (2 * T / ε))) < ε / 2 →
            totalVariationDistance (fun x => q * D' x +
                (1 - q) * born (circuitOut (List.ofFn fun i => (w i).prod).prod ψ) x)
              (born (circuitOut (List.ofFn fun i =>
                ((embU (he i) (V i) : Matrix.unitaryGroup (ι → F2) ℂ) :
                  Matrix (ι → F2) (ι → F2) ℂ)).prod ψ)) < ε := by
  obtain ⟨K, hK⟩ := exists_register_compile_log_of_normEquationHyp κ h
  refine ⟨K, fun ι _ _ T e he V ε hT hε hε1 => ?_⟩
  obtain ⟨-, -, hlog⟩ := div_two_mul_le_half hT hε hε1
  have h := embedded_budget_of_compiler κ (f := fun δ => K * Real.log (1 / δ)) hK
    ι e he V hT hε hε1
  simp only [hlog] at h
  exact h

end Small

end CompilingEmbedded
