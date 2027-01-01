/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import QICLean.Circuit.Compile.Universality

/-!
# Every unitary from one-site and singly controlled one-site unitaries, on any sites

A submonoid of the matrices on a register of sites `S` with arbitrary finite local bases `X s`
that contains every one-site unitary, every one-site unitary controlled by the configuration of
one other site, and every phase `μ · 1`, contains every unitary
(`QuantumCircuit.unitary_mem_of_ctrlOp_mem`).

The proof is the exact decomposition of QICLean `QICLean/Circuit/Compile/Universality.lean`
(Givens decomposition into two-level rotations and phases, Gray-code conjugation by quarter
turns, removal of controls by group commutators), with membership in a submonoid in place of a
gate count, and with hypotheses on the singly controlled one-site unitaries only. That file
states the decomposition for products of gates of a geometry in which every two-site unitary is
available.

For qubits, `FTQCLean.FT.Synthesis.Universality.CliffordT` proves the corresponding exact synthesis
from `CNOT`, single-qubit unitaries and phases
(`Universality.unitary_mem_cnotSinglePhase_of_sitesAndPairs`) and the density of Clifford + `T`; the
statement here is the one for registers of qudits of arbitrary, site-dependent dimension, which
`FTQCLean.FT.Synthesis.Universality.CliffordT` does not cover.

Source: Nielsen and Chuang, Section 4.5.1 (two-level unitaries and Gray codes); Barenco et al.,
Phys. Rev. A 52 (1995) 3457, Lemmas 5.1 and 7.1; quoted in Trivedi, NAT3045 (2026), Part 3.

## Main statements

* `QuantumCircuit.unitary_mem_of_ctrlOp_mem`: one-site and singly controlled one-site unitaries
  and phases give every unitary (generic; a candidate for QICLean).
-/

open Matrix ManyBody


namespace QuantumCircuit

variable {S : Type} [Fintype S] [DecidableEq S] {X : S → Type}
  [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]

/-- Entries of a one-site operation controlled by one site: `u` at `t` on the configurations
agreeing with `c` at `s`, the identity elsewhere. -/
theorem ctrlOp_singleton_apply {s t : S} (c : Config X) (u : Matrix (X t) (X t) ℂ)
    (x y : Config X) :
    ctrlOp {s} c t u x y = if x s = c s then placeAt t u x y else (1 : Matrix _ _ ℂ) x y := by
  simp only [ctrlOp, ctrlElem, ctrlProj, Matrix.add_apply, Matrix.sub_apply, diagonal_mul,
    Finset.mem_singleton, forall_eq, diagonal_apply, Matrix.one_apply]
  by_cases hxy : x = y
  · subst hxy; by_cases hxs : x s = c s <;> simp [hxs]
  · simp [hxy]

/-- Conjugating a controlled operation at `t` by an operation at `t` conjugates the controlled
matrix. -/
theorem placeAt_mul_ctrlOp_mul {R : Finset S} {t : S} (ht : t ∉ R) (c : Config X)
    {V V' : Matrix (X t) (X t) ℂ} (hV : V * V' = 1) (u : Matrix (X t) (X t) ℂ) :
    placeAt t V * ctrlOp R c t u * placeAt t V' = ctrlOp R c t (V * u * V') := by
  have hc : ∀ w, Commute (ctrlProj R c) (placeAt t w) := commute_ctrlProj_placeAt ht c
  have hVV : placeAt t V * placeAt t V' = 1 := by rw [← placeAt_mul, hV, placeAt_one]
  rw [ctrlOp, ctrlOp, ctrlElem, ctrlElem, placeAt_mul, placeAt_mul, mul_add, add_mul,
    mul_sub, sub_mul, Matrix.mul_one, hVV, ← Matrix.mul_assoc, (hc V).symm.eq,
    Matrix.mul_assoc _ (placeAt t V) (placeAt t V'), hVV, Matrix.mul_one]
  simp only [Matrix.mul_assoc]

/-- A phase controlled by one site is a diagonal operation at the control site. -/
theorem ctrlOp_smul_one {s t : S} (c : Config X) (μ : ℂ) :
    ctrlOp {s} c t (μ • (1 : Matrix (X t) (X t) ℂ)) =
      placeAt s (diagonal fun b ↦ if b = c s then μ else 1) := by
  ext x y
  rw [ctrlOp_singleton_apply, placeAt_diagonal, diagonal_apply, placeAt_smul, placeAt_one,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hxs : x s = c s <;> by_cases hxy : x = y <;> simp [hxs, hxy]

/-- **Controlled two-level operations in a submonoid.** A submonoid containing every one-site
unitary and every one-site unitary controlled by one other site contains every one-site
two-level rotation or phase controlled by any set of other sites (Nielsen and Chuang,
Section 4.5.1; Barenco et al. (1995), Lemma 7.1; the induction of QICLean
`QuantumCircuit.isGateProduct_ctrlOp_twoLevel`). -/
theorem ctrlOp_twoLevel_mem (M : Submonoid (Matrix (Config X) (Config X) ℂ))
    (hplace : ∀ t, ∀ u ∈ unitaryGroup (X t) ℂ, placeAt t u ∈ M)
    (hctrl : ∀ s t, s ≠ t → ∀ c : Config X, ∀ u ∈ unitaryGroup (X t) ℂ, ctrlOp {s} c t u ∈ M)
    {t : S} (c : Config X) {α β : X t} (hαβ : α ≠ β) (R : Finset S) (ht : t ∉ R)
    {g : Matrix (Fin 2) (Fin 2) ℂ} (hg : IsSpecialTwo g) :
    ctrlOp R c t (twoLevel α β g) ∈ M := by
  induction R using Finset.induction_on generalizing g with
  | empty =>
    rw [ctrlOp_empty]
    exact hplace t _ (twoLevel_mem_unitary hαβ hg.mem_unitary)
  | insert s R hs ih =>
    have htR : t ∉ R := fun h ↦ ht (Finset.mem_insert_of_mem h)
    have hst : s ≠ t := fun h ↦ ht (h ▸ Finset.mem_insert_self s R)
    obtain ⟨g₁, g₂, hg₁, hg₂, rfl⟩ := hg.exists_commutator
    have hV := twoLevel_mem_unitary hαβ hg₁.mem_unitary
    have hW := twoLevel_mem_unitary (ι := X t) hαβ hg₂
    have heq : twoLevel α β (g₁ * g₂ * star g₁ * star g₂) =
        twoLevel α β g₁ * twoLevel α β g₂ * star (twoLevel α β g₁) *
          star (twoLevel α β g₂) := by
      rw [star_eq_conjTranspose (twoLevel α β g₁), star_eq_conjTranspose (twoLevel α β g₂),
        twoLevel_conjTranspose, twoLevel_conjTranspose, twoLevel_mul hαβ, twoLevel_mul hαβ,
        twoLevel_mul hαβ]
      rfl
    rw [heq, ctrlOp_insert_commutator htR hst c hV hW]
    have h2 : ctrlOp R c t (star (twoLevel α β g₁)) ∈ M := by
      rw [star_eq_conjTranspose, twoLevel_conjTranspose]
      exact ih htR hg₁.conjTranspose
    exact M.mul_mem (M.mul_mem (M.mul_mem (ih htR hg₁) (hctrl s t hst c _ hW)) h2)
      (hctrl s t hst c _ (Unitary.star_mem hW))

/-- **Two-level operators in a submonoid.** A submonoid containing every one-site unitary and
every singly controlled one-site unitary contains every two-level rotation or phase between two
distinct configurations (Nielsen and Chuang, Section 4.5.1, the Gray-code argument; the
induction on the Hamming distance of QICLean `QuantumCircuit.isGateProduct_twoLevel`). -/
theorem twoLevel_mem (M : Submonoid (Matrix (Config X) (Config X) ℂ))
    (hplace : ∀ t, ∀ u ∈ unitaryGroup (X t) ℂ, placeAt t u ∈ M)
    (hctrl : ∀ s t, s ≠ t → ∀ c : Config X, ∀ u ∈ unitaryGroup (X t) ℂ, ctrlOp {s} c t u ∈ M)
    {a b : Config X} (hab : a ≠ b) {g : Matrix (Fin 2) (Fin 2) ℂ} (hg : IsSpecialTwo g) :
    twoLevel a b g ∈ M := by
  -- configurations differing at exactly one site
  have hone : ∀ (a : Config X) (t : S) (β : X t), β ≠ a t → ∀ g, IsSpecialTwo g →
      twoLevel a (Function.update a t β) g ∈ M := by
    intro a t β hβ g hg
    rw [twoLevel_update_eq_ctrlOp a t hβ g]
    exact ctrlOp_twoLevel_mem M hplace hctrl a (Ne.symm hβ) _
      (Finset.notMem_erase t Finset.univ) hg
  have key : ∀ h : ℕ, ∀ a b : Config X, hammingDist a b = h + 1 → ∀ g, IsSpecialTwo g →
      twoLevel a b g ∈ M := by
    intro h
    induction h with
    | zero =>
      intro a b hab g hg
      obtain ⟨t, ht⟩ := Finset.card_eq_one.mp hab
      have hb : b = Function.update a t (b t) := by
        funext i
        by_cases hi : i = t
        · subst hi; simp
        · rw [Function.update_of_ne hi]
          by_contra h'
          have : i ∈ Finset.univ.filter fun i ↦ a i ≠ b i := by simp [Ne.symm h']
          rw [ht] at this
          exact hi (Finset.mem_singleton.mp this)
      have hbt : b t ≠ a t := by
        have : t ∈ Finset.univ.filter fun i ↦ a i ≠ b i := by rw [ht]; simp
        simpa [eq_comm] using this
      rw [hb]
      exact hone a t (b t) hbt g hg
    | succ h ih =>
      intro a b hab g hg
      obtain ⟨t, ht⟩ : (Finset.univ.filter fun i ↦ a i ≠ b i).Nonempty :=
        Finset.card_pos.mp (by unfold hammingDist at hab; omega)
      have hat : a t ≠ b t := (Finset.mem_filter.mp ht).2
      set c := Function.update b t (a t) with hc
      have hfilter : (Finset.univ.filter fun i ↦ a i ≠ c i) =
          (Finset.univ.filter fun i ↦ a i ≠ b i).erase t := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, hc]
        by_cases hi : i = t
        · subst hi; simp
        · simp [hi]
      have hac' : hammingDist a c = h + 1 := by
        unfold hammingDist
        rw [hfilter, Finset.card_erase_of_mem ht]
        unfold hammingDist at hab
        omega
      have hac : a ≠ c := hammingDist_pos.mp (by omega)
      have hbc : b ≠ c := fun h' ↦ by
        have := congrFun h' t
        rw [hc, Function.update_self] at this
        exact hat this.symm
      have hab' : a ≠ b := fun h' ↦ by rw [h'] at hat; exact hat rfl
      have hcb : b = Function.update c t (b t) := by
        rw [hc, Function.update_idem, Function.update_eq_self]
      have hbt : b t ≠ c t := by rw [hc, Function.update_self]; exact Ne.symm hat
      have hT : twoLevel c b quarterTwo ∈ M := by
        rw [hcb]; exact hone c t (b t) hbt _ quarterTwo_isSpecialTwo
      have hT' : (twoLevel c b quarterTwo)ᴴ ∈ M := by
        rw [twoLevel_conjTranspose, hcb]
        exact hone c t (b t) hbt _ quarterTwo_isSpecialTwo.conjTranspose
      rw [twoLevel_conj_quarterTwo hab' hac hbc g]
      exact M.mul_mem (M.mul_mem hT' (ih a c hac' g hg)) hT
  obtain ⟨h, hh⟩ : ∃ h, hammingDist a b = h + 1 :=
    ⟨hammingDist a b - 1, by have := hammingDist_pos.mpr hab; omega⟩
  exact key h a b hh g hg

/-- **Universality from one-site and singly controlled one-site unitaries.** A submonoid of the
matrices on a register of sites that contains every one-site unitary, every one-site unitary
controlled by the configuration of one other site, and every phase `μ · 1`, contains every
unitary (Nielsen and Chuang, Section 4.5.1; Barenco et al. (1995); the decomposition of QICLean
`QuantumCircuit.isGateProduct_unitaryGateCount`). -/
theorem unitary_mem_of_ctrlOp_mem (M : Submonoid (Matrix (Config X) (Config X) ℂ))
    (hplace : ∀ t, ∀ u ∈ unitaryGroup (X t) ℂ, placeAt t u ∈ M)
    (hctrl : ∀ s t, s ≠ t → ∀ c : Config X, ∀ u ∈ unitaryGroup (X t) ℂ, ctrlOp {s} c t u ∈ M)
    (hph : ∀ μ : ℂ, ‖μ‖ = 1 → μ • (1 : Matrix (Config X) (Config X) ℂ) ∈ M)
    {U : Matrix (Config X) (Config X) ℂ} (hU : U ∈ unitaryGroup (Config X) ℂ) : U ∈ M := by
  set m := Fintype.card (Config X)
  rcases Nat.eq_zero_or_pos m with hm | hm
  · have : IsEmpty (Config X) := Fintype.card_eq_zero_iff.mp hm
    rw [Subsingleton.elim U 1]
    exact M.one_mem
  obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_pow_nat_eq U.det hm
  have hdetn : ‖U.det‖ = 1 := by
    have h := congrArg det (mem_unitaryGroup_iff'.mp hU)
    rw [det_mul, det_one, star_eq_conjTranspose, det_conjTranspose, Complex.star_def,
      Complex.conj_mul'] at h
    exact_mod_cast (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp
      (by exact_mod_cast h)
  have hμn : ‖μ‖ = 1 := by
    have h : ‖μ‖ ^ m = 1 := by rw [← norm_pow, hμ, hdetn]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hm.ne').mp h
  have hμ0 : μ ≠ 0 := fun h ↦ by simp [h] at hμn
  set U' := μ⁻¹ • U with hU'
  have hU'u : U' ∈ unitaryGroup (Config X) ℂ := by
    have hu : μ⁻¹ • (1 : Matrix (Config X) (Config X) ℂ) ∈ unitaryGroup (Config X) ℂ := by
      rw [mem_unitaryGroup_iff, star_smul, star_one, smul_mul_smul, Matrix.one_mul,
        Complex.star_def, map_inv₀, ← mul_inv, Complex.mul_conj', hμn]
      simp
    have : U' = (μ⁻¹ • (1 : Matrix (Config X) (Config X) ℂ)) * U := by
      rw [hU', smul_mul_assoc, Matrix.one_mul]
    rw [this]
    exact Submonoid.mul_mem _ hu hU
  have hU'det : U'.det = 1 := by
    rw [hU', det_smul, inv_pow, hμ, inv_mul_cancel₀]
    intro h; rw [h] at hdetn; simp at hdetn
  obtain ⟨l, -, hlg, hlU⟩ := isTwoLevelWord_of_det_eq_one hU'u hU'det
  have hprod : (l.map fun p ↦ twoLevel p.1 p.2.1 p.2.2).prod ∈ M := by
    refine Submonoid.list_prod_mem M fun Y hY ↦ ?_
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hY
    exact twoLevel_mem M hplace hctrl (hlg p hp).1 (hlg p hp).2
  have hUeq : U = (μ • (1 : Matrix (Config X) (Config X) ℂ)) * U' := by
    rw [hU', smul_mul_assoc, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hμ0, one_smul]
  rw [hUeq, hlU]
  exact M.mul_mem (hph μ hμn) hprod

end QuantumCircuit
