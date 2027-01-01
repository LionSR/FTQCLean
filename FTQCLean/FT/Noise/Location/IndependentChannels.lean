/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Crypto.AuthenticationKeyLength
import FTQCLean.FT.Hamiltonian.FaultPaths.SignedNoise

/-!
# Independent general channels at the locations of a circuit

Every location `l` of a circuit has a channel with Kraus operators `∑ x, a l j x • P x`, where `P 0`
is the identity. The circuit with the operators `P (ω l)` at the locations takes the input state to
the vector `x ω r` if the outcome is `r`. With the channels, the output for the choice `j` of Kraus
operators is `out x (fun l => a l (j l)) r`, a superposition of these vectors.

* `gram`: the matrix `∑ j, a l j x * conj (a l j x')` of a channel in the basis of the `P x`. It is
  the matrix unit at `(0, 0)` for the identity channel.
* `norm_form_le`: if at the locations `l ∈ S` the channel is replaced by its difference to the
  identity, all expectation values are at most `p ^ #S`, where `p` bounds the entries of the
  differences.
* `form_eq_of_good`: if the circuit restores the input `ψ` for all faults in `Φ`, the contribution
  of `Φ` is a multiple of `ψ`.
* `traceDistance_le_of_expands`: **if the event that `Φ` is bad has an expansion of weight `ε`, the
  output has trace distance at most `2 ε` to the input.** The channels may be coherent.
-/

open Finset Matrix SignedNoise

namespace LocationChannels

variable {Loc Lab J R N : Type} [Fintype Loc] [DecidableEq Loc] [Fintype Lab] [DecidableEq Lab]
  [Zero Lab] [Fintype J] [Fintype R] [Fintype N]

/-- The output vector for the operators with coefficients `v`. -/
def out (x : (Loc → Lab) → R → N → ℂ) (v : Loc → Lab → ℂ) (r : R) : N → ℂ :=
  ∑ ω, (∏ l, v l (ω l)) • x ω r

/-- The matrix of two families of operators in the basis of the operators `P x`. -/
def gram (a b : J → Lab → ℂ) (q : Lab × Lab) : ℂ := ∑ j, a j q.1 * star (b j q.2)

/-- The matrix of the identity channel. -/
def idGram (q : Lab × Lab) : ℂ := if q = 0 then 1 else 0

/-- The expectation value of `H` in the output, if the locations have the matrices `c`. -/
def form (x : (Loc → Lab) → R → N → ℂ) (H : Matrix N N ℂ) (c : Loc → Lab × Lab → ℂ) : ℂ :=
  ∑ ω, ∑ ω', (∏ l, c l (ω l, ω' l)) * ∑ r, star (x ω' r) ⬝ᵥ H *ᵥ x ω r

variable {x : (Loc → Lab) → R → N → ℂ} {H : Matrix N N ℂ}

omit [Zero Lab] [DecidableEq Lab] in
/-- The expectation value for channels. -/
theorem form_gram (a b : Loc → J → Lab → ℂ) :
    form x H (fun l => gram (a l) (b l)) =
      ∑ j : Loc → J, ∑ r, star (out x (fun l => b l (j l)) r) ⬝ᵥ
        H *ᵥ out x (fun l => a l (j l)) r := by
  have h1 : ∀ (j : Loc → J) r, star (out x (fun l => b l (j l)) r) ⬝ᵥ
      H *ᵥ out x (fun l => a l (j l)) r = ∑ ω, ∑ ω' : Loc → Lab,
        (∏ l, a l (j l) (ω l) * star (b l (j l) (ω' l))) * (star (x ω' r) ⬝ᵥ H *ᵥ x ω r) := by
    intro j r
    unfold out
    rw [mulVec_sum, dotProduct_sum]
    refine sum_congr rfl fun ω _ => ?_
    rw [star_sum, sum_dotProduct]
    refine sum_congr rfl fun ω' _ => ?_
    rw [star_smul, mulVec_smul, smul_dotProduct, dotProduct_smul, prod_mul_distrib, star_prod]
    simp only [smul_eq_mul]
    ring
  unfold form gram
  simp only [h1]
  have h2 : ∀ j : Loc → J, ∑ r, ∑ ω, ∑ ω' : Loc → Lab,
      (∏ l, a l (j l) (ω l) * star (b l (j l) (ω' l))) * (star (x ω' r) ⬝ᵥ H *ᵥ x ω r) =
      ∑ ω, ∑ ω' : Loc → Lab, (∏ l, a l (j l) (ω l) * star (b l (j l) (ω' l))) *
        ∑ r, star (x ω' r) ⬝ᵥ H *ᵥ x ω r := by
    intro j
    rw [sum_comm]
    refine sum_congr rfl fun ω _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun ω' _ => (mul_sum _ _ _).symm
  simp only [h2]
  symm
  rw [sum_comm]
  refine sum_congr rfl fun ω _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun ω' _ => ?_
  rw [← sum_mul, prod_univ_sum, Fintype.piFinset_univ]

/-- `H` is a contraction, in the form that is needed. -/
def Contracts (H : Matrix N N ℂ) : Prop :=
  ∀ u w : N → ℂ, ‖star w ⬝ᵥ H *ᵥ u‖ ≤ ((star u ⬝ᵥ u).re + (star w ⬝ᵥ w).re) / 2

/-- The operators for all choices and outcomes form a channel on the input. -/
def Normalized (x : (Loc → Lab) → R → N → ℂ) (a : Loc → J → Lab → ℂ) : Prop :=
  ∑ j : Loc → J, ∑ r, star (out x (fun l => a l (j l)) r) ⬝ᵥ out x (fun l => a l (j l)) r = 1

/-- The total output probability on the input is at most one. This permits selecting any
set of the reported outcomes. -/
def Subnormalized (x : (Loc → Lab) → R → N → ℂ) (a : Loc → J → Lab → ℂ) : Prop :=
  (∑ j : Loc → J, ∑ r, star (out x (fun l => a l (j l)) r) ⬝ᵥ
    out x (fun l => a l (j l)) r).re ≤ 1

omit [Zero Lab] [DecidableEq Lab] in
theorem Normalized.subnormalized {a : Loc → J → Lab → ℂ} (h : Normalized x a) :
    Subnormalized x a := by rw [Subnormalized, h, Complex.one_re]

omit [Zero Lab] [DecidableEq Lab] in
theorem norm_form_gram_le_of_subnormalized (hH : Contracts H) {a b : Loc → J → Lab → ℂ}
    (ha : Subnormalized x a) (hb : Subnormalized x b) :
    ‖form x H (fun l => gram (a l) (b l))‖ ≤ 1 := by
  rw [form_gram]
  simp only [Subnormalized, Complex.re_sum] at ha hb
  calc _ ≤ ∑ j : Loc → J, ∑ r, ((star (out x (fun l => a l (j l)) r) ⬝ᵥ
          out x (fun l => a l (j l)) r).re + (star (out x (fun l => b l (j l)) r) ⬝ᵥ
            out x (fun l => b l (j l)) r).re) / 2 :=
        (norm_sum_le _ _).trans (sum_le_sum fun j _ => (norm_sum_le _ _).trans
          (sum_le_sum fun r _ => hH _ _))
    _ ≤ 1 := by
        simp only [← sum_div, sum_add_distrib]
        linarith

omit [Zero Lab] [DecidableEq Lab] in
theorem norm_form_gram_le (hH : Contracts H) {a b : Loc → J → Lab → ℂ}
    (ha : Normalized x a) (hb : Normalized x b) :
    ‖form x H (fun l => gram (a l) (b l))‖ ≤ 1 :=
  norm_form_gram_le_of_subnormalized hH ha.subnormalized hb.subnormalized

/-- The family with the single operator `P y`. -/
def pauliFamily [DecidableEq J] (j₀ : J) (y : Lab) : J → Lab → ℂ :=
  fun j => if j = j₀ then Pi.single y 1 else 0

omit [Fintype Lab] [Zero Lab] in
theorem gram_pauliFamily [DecidableEq J] (j₀ : J) (y y' : Lab) (q : Lab × Lab) :
    gram (pauliFamily j₀ y) (pauliFamily j₀ y') q = if q = (y, y') then 1 else 0 := by
  unfold gram pauliFamily
  rw [sum_eq_single_of_mem j₀ (mem_univ _) fun j _ hj => by simp [hj]]
  obtain ⟨q1, q2⟩ := q
  by_cases h1 : q1 = y <;> by_cases h2 : q2 = y' <;> simp [h1, h2]

/-- Bound an arbitrary replacement of the local Gram matrices on `S`. All the other
locations and all retained outcomes are summed before taking the norm. -/
theorem norm_form_le_of_replacements [DecidableEq J] (j₀ : J) (hH : Contracts H)
    {a : Loc → J → Lab → ℂ} (S : Finset Loc)
    (hnorm : ∀ y : Loc → Lab,
      Subnormalized x fun l => if l ∈ S then pauliFamily j₀ (y l) else a l)
    (c : Loc → Lab × Lab → ℂ) :
    ‖form x H (fun l q => if l ∈ S then c l q else gram (a l) (a l) q)‖ ≤
      ∏ l ∈ S, ∑ q, ‖c l q‖ := by
  set e : Loc → Lab × Lab → ℂ := fun l q =>
    if l ∈ S then c l q else idGram q with he
  let F : (Loc → Lab) → Loc → J → Lab → ℂ := fun y l => if l ∈ S then pauliFamily j₀ (y l) else a l
  have h1 : ∀ l q, (if l ∈ S then c l q else gram (a l) (a l) q) =
      ∑ y : Lab × Lab, e l y *
        gram (if l ∈ S then pauliFamily j₀ y.1 else a l)
          (if l ∈ S then pauliFamily j₀ y.2 else a l) q := by
    intro l q
    by_cases hl : l ∈ S
    · simp only [hl, ite_true, he, gram_pauliFamily]
      rw [sum_eq_single_of_mem q (mem_univ _) fun y _ hy => by simp [Ne.symm hy]]
      simp
    · simp only [hl, ite_false, he, idGram]
      rw [sum_eq_single_of_mem 0 (mem_univ _) fun y _ hy => by simp [hy]]
      simp
  have h2 : form x H (fun l q => if l ∈ S then c l q
      else gram (a l) (a l) q) = ∑ y : Loc → Lab × Lab, (∏ l, e l (y l)) *
        form x H (fun l => gram (F (fun l => (y l).1) l) (F (fun l => (y l).2) l)) := by
    unfold form
    have h3 : ∀ ω ω' : Loc → Lab, (∏ l, (if l ∈ S then c l (ω l, ω' l)
        else gram (a l) (a l) (ω l, ω' l))) *
          ∑ r, star (x ω' r) ⬝ᵥ H *ᵥ x ω r = ∑ y : Loc → Lab × Lab, (∏ l, e l (y l)) *
            ((∏ l, gram (F (fun l => (y l).1) l) (F (fun l => (y l).2) l) (ω l, ω' l)) *
              ∑ r, star (x ω' r) ⬝ᵥ H *ᵥ x ω r) := by
      intro ω ω'
      rw [prod_congr rfl fun l _ => h1 l (ω l, ω' l), prod_univ_sum, Fintype.piFinset_univ,
        sum_mul]
      refine sum_congr rfl fun y _ => ?_
      rw [prod_mul_distrib, mul_assoc]
    simp only [h3]
    refine ((sum_congr rfl fun ω _ => sum_comm).trans sum_comm).trans ?_
    refine sum_congr rfl fun y _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun ω _ => (mul_sum _ _ _).symm
  rw [h2]
  calc _ ≤ ∑ y : Loc → Lab × Lab, ∏ l, ‖e l (y l)‖ := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun y _ => ?_)
        rw [norm_mul, norm_prod]
        exact mul_le_of_le_one_right (prod_nonneg fun _ _ => norm_nonneg _)
          (norm_form_gram_le_of_subnormalized hH (hnorm _) (hnorm _))
    _ = ∏ l, ∑ q, ‖e l q‖ := by rw [prod_univ_sum, Fintype.piFinset_univ]
    _ = ∏ l ∈ S, ∑ q, ‖c l q‖ := by
        refine (prod_subset (subset_univ S) (f := fun l => ∑ q, ‖e l q‖) ?_).symm.trans ?_
        · intro l _ hl
          simp only [he, hl, ite_false, idGram]
          rw [sum_eq_single_of_mem 0 (mem_univ _) fun y _ hy => by simp [hy]]
          simp
        · exact prod_congr rfl fun l hl => by simp [he, hl]

/-- **Differences to the identity**: if at the locations in `S` the channel is replaced by its
difference to the identity, expectation values are at most `p ^ #S`. -/
theorem norm_form_le [DecidableEq J] (j₀ : J) (hH : Contracts H) {a : Loc → J → Lab → ℂ}
    (hnorm : ∀ (S : Finset Loc) (y : Loc → Lab),
      Normalized x fun l => if l ∈ S then pauliFamily j₀ (y l) else a l) {p : ℝ}
    (hp : ∀ l, ∑ q, ‖gram (a l) (a l) q - idGram q‖ ≤ p) (S : Finset Loc) :
    ‖form x H (fun l q => if l ∈ S then gram (a l) (a l) q - idGram q else gram (a l) (a l) q)‖ ≤
      p ^ #S := by
  refine (norm_form_le_of_replacements j₀ hH S (fun y => (hnorm S y).subnormalized)
    (fun l q => gram (a l) (a l) q - idGram q)).trans ?_
  rw [← prod_const]
  exact prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => norm_nonneg _) fun l _ => hp l

/-! ### Fault paths -/

/-- The contribution of the fault path `Φ`: at the locations in `Φ` the difference of the channel
to the identity, at the others the identity. -/
def pathForm (x : (Loc → Lab) → R → N → ℂ) (H : Matrix N N ℂ) (a : Loc → J → Lab → ℂ)
    (Φ : Finset Loc) : ℂ :=
  form x H fun l q => if l ∈ Φ then gram (a l) (a l) q - idGram q else idGram q

omit [Fintype Lab] [DecidableEq Lab] [Zero Lab] in
theorem sum_superset_prod (S : Finset Loc) (e d : Loc → ℂ) :
    ∑ Φ with S ⊆ Φ, ∏ l, (if l ∈ Φ then e l else d l) =
      ∏ l, if l ∈ S then e l else e l + d l := by
  have h1 : ∀ l, (if l ∈ S then e l else e l + d l) = e l + if l ∈ S then 0 else d l := by
    intro l; by_cases h : l ∈ S <;> simp [h]
  simp only [h1]
  rw [prod_add, powerset_univ, sum_filter]
  refine sum_congr rfl fun Φ _ => ?_
  by_cases h : S ⊆ Φ
  · rw [ite_eq_left h, ← prod_mul_prod_compl Φ, ← compl_eq_univ_sdiff]
    congr 1
    · exact prod_congr rfl fun l hl => ite_eq_left hl
    · refine prod_congr rfl fun l hl => ?_
      have hl' := mem_compl.1 hl
      rw [ite_eq_right hl', ite_eq_right fun hS => hl' (h hS)]
  · rw [ite_eq_right h]
    obtain ⟨l, hl, hl'⟩ := not_subset.1 h
    have h0 : ∏ l ∈ univ \ Φ, (if l ∈ S then 0 else d l) = 0 :=
      prod_eq_zero (mem_sdiff.2 ⟨mem_univ _, hl'⟩) (ite_eq_left hl)
    rw [h0, mul_zero]

/-- The sum over all fault paths that contain `S`. -/
theorem sum_superset_pathForm (a : Loc → J → Lab → ℂ) (S : Finset Loc) :
    ∑ Φ with S ⊆ Φ, pathForm x H a Φ = form x H (fun l q =>
      if l ∈ S then gram (a l) (a l) q - idGram q else gram (a l) (a l) q) := by
  unfold pathForm form
  rw [sum_comm]
  refine sum_congr rfl fun ω _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun ω' _ => ?_
  rw [← sum_mul, sum_superset_prod S]
  simp only [sub_add_cancel]

/-- **Good fault paths restore the input**: their contribution is a multiple of `ψ`. -/
theorem form_eq_of_good {ψ : N → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) (a : Loc → J → Lab → ℂ)
    [DecidableEq N] {Φ : Finset Loc}
    (h : ∀ ω : Loc → Lab, (∀ l ∉ Φ, ω l = 0) → ∀ r, ∃ c : ℂ, x ω r = c • ψ) :
    pathForm x H a Φ = pathForm x 1 a Φ * (star ψ ⬝ᵥ H *ᵥ ψ) := by
  unfold pathForm form
  rw [sum_mul]
  refine sum_congr rfl fun ω _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun ω' _ => ?_
  by_cases hω : (∀ l ∉ Φ, ω l = 0) ∧ ∀ l ∉ Φ, ω' l = 0
  · choose c hc using h ω hω.1
    choose c' hc' using h ω' hω.2
    rw [mul_assoc, sum_mul]
    congr 1
    refine sum_congr rfl fun r _ => ?_
    rw [hc, hc', star_smul, mulVec_smul, mulVec_smul, one_mulVec]
    simp only [smul_dotProduct, dotProduct_smul, hψ, smul_eq_mul]
    ring
  · have h0 : ∏ l, (if l ∈ Φ then gram (a l) (a l) (ω l, ω' l) - idGram (ω l, ω' l)
        else idGram (ω l, ω' l)) = 0 := by
      obtain ⟨l, hl, hne⟩ : ∃ l ∉ Φ, (ω l, ω' l) ≠ 0 := by
        by_contra hno
        push Not at hno
        exact hω ⟨fun l hl => congrArg Prod.fst (hno l hl),
          fun l hl => congrArg Prod.snd (hno l hl)⟩
      refine prod_eq_zero (mem_univ l) ?_
      rw [ite_eq_right hl]
      exact ite_eq_right hne
    rw [h0, zero_mul, zero_mul, zero_mul]

/-- **The expectation values in the output** differ from those in the input by at most `2 ε`. -/
theorem norm_sub_le_of_expands [DecidableEq N] [DecidableEq J] (j₀ : J) {ψ : N → ℂ}
    (hψ : star ψ ⬝ᵥ ψ = 1) (hH : Contracts H) (h1' : Contracts (1 : Matrix N N ℂ))
    {a : Loc → J → Lab → ℂ}
    (hnorm : ∀ (S : Finset Loc) (y : Loc → Lab),
      Normalized x fun l => if l ∈ S then pauliFamily j₀ (y l) else a l) {p : ℝ}
    (hp : ∀ l, ∑ q, ‖gram (a l) (a l) q - idGram q‖ ≤ p)
    {Bad : Finset Loc → Prop} {ε : ℝ} (hbad : Expands p Set.univ (fun Φ => ind (Bad Φ)) ε)
    (hgood : ∀ Φ, ¬ Bad Φ → ∀ ω : Loc → Lab, (∀ l ∉ Φ, ω l = 0) → ∀ r, ∃ c : ℂ, x ω r = c • ψ) :
    ‖star ψ ⬝ᵥ H *ᵥ ψ - form x H (fun l => gram (a l) (a l))‖ ≤ 2 * ε := by
  classical
  set h := star ψ ⬝ᵥ H *ᵥ ψ with hh
  have hloc : ∀ {K : Matrix N N ℂ}, Contracts K → IsLocalBounded (pathForm x K a) 1 p := by
    intro K hK S
    rw [sum_superset_pathForm, one_mul]
    exact norm_form_le j₀ hK hnorm hp S
  have hall : ∀ K : Matrix N N ℂ, form x K (fun l => gram (a l) (a l)) =
      ∑ Φ, pathForm x K a Φ := by
    intro K
    have := sum_superset_pathForm (x := x) (H := K) a ∅
    simpa using this.symm
  have hb1 := hbad.norm_sum_le (hloc h1') zero_le_one
  have hbH := hbad.norm_sum_le (hloc hH) zero_le_one
  rw [one_mul] at hb1 hbH
  have hsplit : ∀ Φ, pathForm x H a Φ = pathForm x 1 a Φ * h -
      (ind (Bad Φ) • pathForm x 1 a Φ) * h + ind (Bad Φ) • pathForm x H a Φ := by
    intro Φ
    by_cases hB : Bad Φ
    · rw [ind_true hB, one_smul, one_smul]; ring
    · rw [ind_false hB, zero_smul, zero_smul, form_eq_of_good hψ a (hgood Φ hB)]; ring
  have hone : ∑ Φ, pathForm x 1 a Φ = 1 := by
    have h2 := hnorm ∅ 0
    simp only [notMem_empty, ite_false] at h2
    rw [← hall, form_gram]
    simp only [one_mulVec]
    exact h2
  have key : h - form x H (fun l => gram (a l) (a l)) =
      (∑ Φ, ind (Bad Φ) • pathForm x 1 a Φ) * h - ∑ Φ, ind (Bad Φ) • pathForm x H a Φ := by
    rw [hall, sum_congr rfl fun Φ _ => hsplit Φ, sum_add_distrib, sum_sub_distrib, ← sum_mul,
      ← sum_mul, hone]
    ring
  have hh1 : ‖h‖ ≤ 1 := by
    refine (hH ψ ψ).trans (le_of_eq ?_)
    rw [hψ, Complex.one_re]; norm_num
  rw [key]
  calc _ ≤ ‖∑ Φ, ind (Bad Φ) • pathForm x 1 a Φ‖ * ‖h‖ + ‖∑ Φ, ind (Bad Φ) • pathForm x H a Φ‖ :=
        (norm_sub_le _ _).trans (by rw [norm_mul])
    _ ≤ ε * 1 + ε := by
        refine add_le_add (mul_le_mul hb1 hh1 (norm_nonneg _) ((norm_nonneg _).trans hb1)) hbH
    _ = 2 * ε := by ring

/-! ### The trace distance -/

section Trace

open scoped ComplexOrder MatrixOrder

variable [DecidableEq N]

/-- Matrices between `0` and `1` are contractions. -/
theorem contracts_of_effect {P : Matrix N N ℂ} (h0 : 0 ≤ P) (h1 : P ≤ 1) : Contracts P := by
  intro u w
  have hP := nonneg_iff_posSemidef.1 h0
  have hP' := nonneg_iff_posSemidef.1 (sub_nonneg.2 h1)
  have hle : ∀ v : N → ℂ, (star v ⬝ᵥ P *ᵥ v).re ≤ (star v ⬝ᵥ v).re := by
    intro v
    have h2 := (Complex.nonneg_iff.1 (hP'.dotProduct_mulVec_nonneg v)).1
    rw [sub_mulVec, one_mulVec, dotProduct_sub, Complex.sub_re] at h2
    linarith
  set z := star w ⬝ᵥ P *ᵥ u with hz
  have hconj : star u ⬝ᵥ P *ᵥ w = star z := by
    rw [hz, star_dotProduct, star_mulVec, hP.isHermitian.eq, ← dotProduct_mulVec]
  -- a phase that makes the mixed term real
  obtain ⟨θ, hθ, hθz⟩ : ∃ θ : ℂ, star θ * θ = 1 ∧ star θ * z = ‖z‖ := by
    by_cases h : z = 0
    · exact ⟨1, by simp, by simp [h]⟩
    · have hn : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 h
      have hzz : star z * z = (‖z‖ : ℂ) * ‖z‖ := by
        change (starRingEnd ℂ) z * z = _
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
      have hs : star (‖z‖ : ℂ) = ‖z‖ := Complex.conj_ofReal _
      refine ⟨z / ‖z‖, ?_, ?_⟩
      · rw [star_div₀, hs, div_mul_div_comm, hzz, div_self (mul_ne_zero hn hn)]
      · rw [star_div₀, hs, div_mul_eq_mul_div, hzz, mul_div_assoc, div_self hn, mul_one]
  have h3 := (Complex.nonneg_iff.1 (hP.dotProduct_mulVec_nonneg (u - θ • w))).1
  have h4 : star (u - θ • w) ⬝ᵥ P *ᵥ (u - θ • w) = star u ⬝ᵥ P *ᵥ u + star w ⬝ᵥ P *ᵥ w -
      2 * ‖z‖ := by
    have h5 : θ * star z = ‖z‖ := by
      have := congrArg star hθz
      rw [star_mul', star_star] at this
      exact this.trans (Complex.conj_ofReal _)
    rw [star_sub, star_smul, mulVec_sub, mulVec_smul]
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [hconj, ← hz]
    linear_combination -h5 - hθz + (star w ⬝ᵥ P *ᵥ w) * hθ
  rw [h4] at h3
  simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at h3
  have := hle u
  have := hle w
  linarith

/-- The output state of the circuit with the channels `a`. -/
noncomputable def outState [DecidableEq J] (x : (Loc → Lab) → R → N → ℂ)
    (a : Loc → J → Lab → ℂ) : Matrix N N ℂ :=
  ∑ j : Loc → J, ∑ r, vecMulVec (out x (fun l => a l (j l)) r)
    (star (out x (fun l => a l (j l)) r))

/-- Subtracting the expectation of an effect from it leaves a contraction. -/
theorem contracts_centered_of_effect {P : Matrix N N ℂ} (h0 : 0 ≤ P) (h1 : P ≤ 1)
    {ψ : N → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) :
    Contracts (P - (star ψ ⬝ᵥ P *ᵥ ψ) • (1 : Matrix N N ℂ)) := by
  let c := star ψ ⬝ᵥ P *ᵥ ψ
  have hc : 0 ≤ c := (nonneg_iff_posSemidef.1 h0).dotProduct_mulVec_nonneg _
  have hc' : 0 ≤ 1 - c := by
    have hh := (nonneg_iff_posSemidef.1 (sub_nonneg.2 h1)).dotProduct_mulVec_nonneg ψ
    rwa [sub_mulVec, one_mulVec, dotProduct_sub, hψ] at hh
  have hsum : ‖1 - c‖ + ‖c‖ = 1 := by
    have h' := congrArg Complex.re (Complex.norm_of_nonneg' hc')
    have h := congrArg Complex.re (Complex.norm_of_nonneg' hc)
    simp only [Complex.ofReal_re, Complex.sub_re, Complex.one_re] at h h'
    linarith
  have hP := contracts_of_effect h0 h1
  have hQ := contracts_of_effect (sub_nonneg.2 h1) (sub_le_self _ h0)
  intro u w
  change ‖star w ⬝ᵥ (P - c • 1) *ᵥ u‖ ≤ _
  have heq : P - c • 1 = (1 - c) • P - c • (1 - P) := by
    rw [sub_smul, one_smul, smul_sub]
    abel
  rw [heq, sub_mulVec, smul_mulVec, smul_mulVec, dotProduct_sub,
    dotProduct_smul, dotProduct_smul]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_smul]
  refine (add_le_add (mul_le_mul_of_nonneg_left (hP u w) (norm_nonneg _))
    (mul_le_mul_of_nonneg_left (hQ u w) (norm_nonneg _))).trans ?_
  rw [← add_mul, hsum, one_mul]

/-- Centered tests suffice for any trace-one Hermitian output. This also
applies when the circuit has a joint bath across many locations. -/
theorem traceDistance_le_of_centered_test {ψ : N → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1)
    {ρ : Matrix N N ℂ} (hρ : ρ.IsHermitian) (htr : ρ.trace = 1) {ε : ℝ}
    (hbound : ∀ H, Contracts H → star ψ ⬝ᵥ H *ᵥ ψ = 0 → ‖(H * ρ).trace‖ ≤ ε) :
    traceDistance (vecMulVec ψ (star ψ)) ρ ≤ ε := by
  have hpure (P : Matrix N N ℂ) : (P * vecMulVec ψ (star ψ)).trace =
      star ψ ⬝ᵥ P *ᵥ ψ := by
    rw [mul_vecMulVec, trace_vecMulVec, dotProduct_comm]
  have hherm := (posSemidef_vecMulVec_self_star ψ).isHermitian
  have ht : (vecMulVec ψ (star ψ)).trace = ρ.trace := by
    rw [trace_vecMulVec, dotProduct_comm, hψ, htr]
  have hY := hherm.sub hρ
  set P := hY.posPartSupportProj
  let c := star ψ ⬝ᵥ P *ᵥ ψ
  have hP := contracts_centered_of_effect (nonneg_iff_posSemidef.2 hY.posPartSupportProj_posSemidef)
    hY.posPartSupportProj_le_one hψ
  have hz : star ψ ⬝ᵥ (P - c • 1) *ᵥ ψ = 0 := by
    rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, hψ, smul_eq_mul,
      mul_one, sub_self]
  have h5 := hbound _ hP hz
  rw [sub_mul, smul_mul, Matrix.one_mul, trace_sub, trace_smul, htr, smul_eq_mul,
    mul_one, norm_sub_rev] at h5
  rw [← hpure, ← trace_sub, ← Matrix.mul_sub] at h5
  rw [← (re_trace_posPart_eq_traceDistance hherm hρ ht).1, ← hY.posPartSupportProj_mul_self]
  exact (Complex.re_le_norm _).trans h5

omit [Zero Lab] [DecidableEq Lab] in
/-- To bound the trace distance it suffices to test contractions of zero expectation in
the input. Centering the optimal effect avoids a factor of two in bad-path estimates. -/
theorem traceDistance_le_of_centered_form [DecidableEq J] {ψ : N → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1)
    {a : Loc → J → Lab → ℂ} (hn : Normalized x a) {ε : ℝ}
    (hbound : ∀ H, Contracts H → star ψ ⬝ᵥ H *ᵥ ψ = 0 →
      ‖form x H (fun l => gram (a l) (a l))‖ ≤ ε) :
    traceDistance (vecMulVec ψ (star ψ)) (outState x a) ≤ ε := by
  have hpure : ∀ (P : Matrix N N ℂ) (φ : N → ℂ), (P * vecMulVec φ (star φ)).trace =
      star φ ⬝ᵥ P *ᵥ φ := by
    intro P φ
    rw [mul_vecMulVec, trace_vecMulVec, dotProduct_comm]
  have hherm : ∀ φ : N → ℂ, (vecMulVec φ (star φ)).IsHermitian := fun φ =>
    (posSemidef_vecMulVec_self_star φ).isHermitian
  have hform : ∀ P : Matrix N N ℂ, (P * outState x a).trace =
      form x P (fun l => gram (a l) (a l)) := by
    intro P
    rw [form_gram, outState, Matrix.mul_sum, trace_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_sum, trace_sum]
    exact sum_congr rfl fun r _ => hpure P _
  have hρ : (outState x a).IsHermitian := by
    unfold outState Matrix.IsHermitian
    simp only [conjTranspose_sum]
    exact sum_congr rfl fun j _ => sum_congr rfl fun r _ => hherm _
  have ht : (outState x a).trace = 1 := by
    have h1 := hform 1
    rw [Matrix.one_mul, form_gram] at h1
    rw [h1]
    simp only [one_mulVec]
    exact hn
  apply traceDistance_le_of_centered_test hψ hρ ht
  intro H hH hz
  rw [hform]
  exact hbound _ hH hz

/-- **The output is close to the input**, if the event that a set of faults is bad has an expansion
of weight `ε`. -/
theorem traceDistance_le_of_expands [DecidableEq J] (j₀ : J) {ψ : N → ℂ}
    (hψ : star ψ ⬝ᵥ ψ = 1) {a : Loc → J → Lab → ℂ}
    (hnorm : ∀ (S : Finset Loc) (y : Loc → Lab),
      Normalized x fun l => if l ∈ S then pauliFamily j₀ (y l) else a l) {p : ℝ}
    (hp : ∀ l, ∑ q, ‖gram (a l) (a l) q - idGram q‖ ≤ p)
    {Bad : Finset Loc → Prop} {ε : ℝ} (hbad : Expands p Set.univ (fun Φ => ind (Bad Φ)) ε)
    (hgood : ∀ Φ, ¬ Bad Φ → ∀ ω : Loc → Lab, (∀ l ∉ Φ, ω l = 0) → ∀ r, ∃ c : ℂ, x ω r = c • ψ) :
    traceDistance (vecMulVec ψ (star ψ)) (outState x a) ≤ 2 * ε := by
  have hn := hnorm ∅ 0
  simp only [notMem_empty, ite_false] at hn
  refine traceDistance_le_of_centered_form hψ hn fun _ hP hz => ?_
  have hc1 : Contracts (1 : Matrix N N ℂ) :=
    contracts_of_effect (nonneg_iff_posSemidef.2 PosSemidef.one) le_rfl
  simpa only [hz, zero_sub, norm_neg] using
    norm_sub_le_of_expands j₀ hψ hP hc1 hnorm hp hbad hgood

end Trace

end LocationChannels
