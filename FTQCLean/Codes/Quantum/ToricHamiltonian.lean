/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.ClosedSurfaceCodes
import FTQCLean.Codes.Quantum.ToricDefects
import FTQCLean.Codes.Quantum.ToricPauliDecoding
import FTQCLean.Stabilizer.MLDecoding

/-!
# The toric-code Hamiltonian: redundancy, ground space, defect pairing, random-bond Ising model

This file completes the physical picture of the toric code in §17.1.2–§17.1.3 and §17.4 of
Gottesman's book, on top of `FTQCLean.Codes.Quantum.ToricGeometry`,
`FTQCLean.Codes.Quantum.ToricDual` and `FTQCLean.Codes.Quantum.ToricDefects`.

## Main results

* `Toric.faceBoundary_eq_zero_iff`, `Toric.starChain_eq_zero_iff`, `Toric.rank_zChecks`,
  `Toric.rank_xChecks`: **Eq. (17.3)**. `∏_f Z_f = I`, and no other nonempty product of face
  operators is trivial; likewise for the star operators. So `L² - 1` of the faces and `L² - 1`
  of the stars are independent generators.
* `Toric.hamiltonian_mulVec_of_mem_sector`: the Hamiltonian (17.5) acts on the syndrome sector
  `s` as the number of defects `|s|`.
* `Toric.hamiltonian_mulVec_eq_zero_iff`: **the ground space of Eq. (17.5) is the code space**.
* `Toric.hamiltonian_eigenvalue`: every eigenvalue of (17.5) is an even natural number, since
  the defects of each type come in pairs (`Toric.sum_faces_eq_zero_of_mem_sector`,
  `Toric.sum_stars_eq_zero_of_mem_sector`).
* `Toric.generatorHamiltonian_mulVec_eq_zero_iff`,
  `Toric.exists_unpaired_defect`, `Toric.hamiltonian_mulVec_ne_self`: the Hamiltonian summed
  only over generators, one face `f₀` and one star `v₀` omitted, has the same ground space, but
  it has an eigenstate of energy `1` with a single star defect, the omitted star acting as its
  partner; the full Hamiltonian has no such state (§17.1.3, p. 333).
* `Toric.cosetProb_eq_rbimPartition`, `Toric.cosetProb_le_cosetProb_iff`: **random-bond Ising
  model** (§17.4, p. 358). With independent phase flips of rate `p` and perfect syndromes, the
  probability of the error class `e + C_Z` is `½ (p (1-p))^{n/2}` times the partition function
  of an Ising model with spins on the faces (the vertices of the dual lattice) and couplings
  `(-1)^{e_q}` on the edges, on the Nishimori line `e^{-2β} = p / (1-p)`. Maximum-likelihood
  decoding compares these partition functions.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft),
§17.1.2 (Eq. (17.3)), §17.1.3 (Eq. (17.5), pp. 330–333), §17.4 (p. 358).
-/

open Matrix Finset

namespace Toric

variable {L : ℕ}

/-! ### Eq. (17.3): the only relations among faces and among stars -/

private theorem rotate_val (i : Fin L) : (finRotate L i).val = (i.val + 1) % L := by
  have := i.neZero
  rw [finRotate_apply]
  simp [Fin.val_add, Nat.add_mod_mod]

/-- A function on the cycle `Fin L` invariant under the rotation is constant. -/
theorem eq_of_rotate_invariant {β : Type*} (g : Fin L → β) (hg : ∀ j, g (finRotate L j) = g j)
    (j j' : Fin L) : g j = g j' := by
  have key : ∀ (k : ℕ) (hk : k < L), g ⟨k, hk⟩ = g ⟨0, by omega⟩ := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      have h : (⟨k + 1, hk⟩ : Fin L) = finRotate L ⟨k, by omega⟩ :=
        Fin.ext (by rw [rotate_val, Nat.mod_eq_of_lt hk])
      rw [h, hg, ih]
  exact (key j.val j.isLt).trans (key j'.val j'.isLt).symm

theorem faceBoundary_add (a b : Site L → F2) :
    faceBoundary (a + b) = faceBoundary a + faceBoundary b := by
  funext q
  rcases q with ⟨i, j⟩ | ⟨i, j⟩ <;> simp only [faceBoundary, Pi.add_apply] <;> abel

/-- **Eq. (17.3).** A product of face operators `Z_f` over a set `a` of faces is the identity
exactly when `a` is empty or contains every face. -/
theorem faceBoundary_eq_zero_iff (a : Site L → F2) : faceBoundary a = 0 ↔ a = 0 ∨ a = 1 := by
  constructor
  · intro h
    have hj : ∀ i j, a (i, finRotate L j) = a (i, j) := by
      intro i j
      have h' := congrFun h (.inl (i, finRotate L j))
      simp only [faceBoundary, Equiv.symm_apply_apply, Pi.zero_apply, CharTwo.add_eq_zero] at h'
      exact h'
    have hi : ∀ i j, a (finRotate L i, j) = a (i, j) := by
      intro i j
      have h' := congrFun h (.inr (i, j))
      simp only [faceBoundary, Pi.zero_apply, CharTwo.add_eq_zero] at h'
      exact h'.symm
    have hconst : ∀ x y : Site L, a x = a y := by
      rintro ⟨i, j⟩ ⟨i', j'⟩
      calc a (i, j) = a (i, j') := eq_of_rotate_invariant (fun j => a (i, j)) (hj i) j j'
        _ = a (i', j') := eq_of_rotate_invariant (fun i => a (i, j')) (fun i => hi i j') i i'
    by_cases h0 : ∀ x, a x = 0
    · exact Or.inl (funext h0)
    · simp only [not_forall] at h0
      obtain ⟨x₀, hx₀⟩ := h0
      exact Or.inr (funext fun x => (hconst x x₀).trans (F2.eq_one_of_ne_zero hx₀))
  · rintro (rfl | rfl) <;> funext q <;> rcases q with ⟨i, j⟩ | ⟨i, j⟩ <;>
      simp [faceBoundary, F2.add_self]

private theorem comp_swap_eq_iff (a b : Site L → F2) : a ∘ Prod.swap = b ↔ a = b ∘ Prod.swap := by
  constructor
  · rintro rfl
    rfl
  · rintro rfl
    rfl

/-- **Eq. (17.3) for the stars.** `∏_v X_v = I`, and no other nonempty product of star
operators is trivial. -/
theorem starChain_eq_zero_iff (hL : 2 ≤ L) (a : Site L → F2) :
    starChain hL a = 0 ↔ a = 0 ∨ a = 1 := by
  rw [starChain, vecMul_xChecks_eq_dualFaceBoundary]
  have hd : dualChain (faceBoundary (a ∘ Prod.swap)) = 0 ↔ faceBoundary (a ∘ Prod.swap) = 0 :=
    ⟨fun h => by rw [← dualChain_dualChain (faceBoundary _), h]; rfl, fun h => by rw [h]; rfl⟩
  rw [hd, faceBoundary_eq_zero_iff, comp_swap_eq_iff, comp_swap_eq_iff]
  rfl

/-- The product of all face operators is the identity (Eq. (17.3)). -/
theorem ofZ_faceBoundary_one :
    (Pauli.ofZ (faceBoundary (1 : Site L → F2)) : Pauli (Edge L)) = 1 := by
  rw [(faceBoundary_eq_zero_iff 1).2 (Or.inr rfl), GenPauli.ofZ_zero]

/-- The product of all star operators is the identity. -/
theorem ofX_starChain_one (hL : 2 ≤ L) :
    (Pauli.ofX (starChain hL (1 : Site L → F2)) : Pauli (Edge L)) = 1 := by
  rw [(starChain_eq_zero_iff hL 1).2 (Or.inr rfl), GenPauli.ofX_zero]

/-- All faces but one are independent: the `Z`-check matrix has rank `L² - 1`. -/
theorem rank_zChecks (hL : 2 ≤ L) :
    (hgpHZ (ringRepCheck L hL) (ringRepCheck L hL)).rank = L ^ 2 - 1 := by
  have : Nonempty (Site L) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
  rw [SurfaceCode.rank_eq_card_sub_one _ fun a => by
    rw [vecMul_checks_eq_faceBoundary hL, faceBoundary_eq_zero_iff]]
  simp [sq]

/-- All stars but one are independent: the `X`-check matrix has rank `L² - 1`. -/
theorem rank_xChecks (hL : 2 ≤ L) :
    (hgpHX (ringRepCheck L hL) (ringRepCheck L hL)).rank = L ^ 2 - 1 := by
  have : Nonempty (Site L) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
  rw [SurfaceCode.rank_eq_card_sub_one _ fun a => starChain_eq_zero_iff hL a]
  simp [sq]

/-! ### Syndrome sectors of the stars and faces -/

/-! The star operators `X_v` (left) and the face operators `Z_f` (right) are `Toric.checks`
from `ToricPauliDecoding`. -/

theorem isGeneratedBy_checks (hL : 2 ≤ L) :
    (toricCode L hL).toStabCode.IsGeneratedBy (checks hL) :=
  checks_generate hL

theorem checks_inl (hL : 2 ≤ L) (v : Site L) :
    checks hL (.inl v) = Pauli.ofX (starChain hL (Pi.single v 1)) := by
  rw [checks, CSSCode.checkGenerators_inl, starChain, single_one_vecMul]

theorem checks_inr (hL : 2 ≤ L) (f : Site L) :
    checks hL (.inr f) = Pauli.ofZ (faceBoundary (Pi.single f 1)) := by
  rw [checks, CSSCode.checkGenerators_inr, ← vecMul_checks_eq_faceBoundary hL, single_one_vecMul]

/-- The syndrome sector `s`: the states on which the star `X_v` has eigenvalue
`(-1) ^ s (inl v)` and the face `Z_f` has eigenvalue `(-1) ^ s (inr f)`. -/
abbrev sector (hL : 2 ≤ L) (s : Site L ⊕ Site L → F2) : QCode (Edge L → F2) :=
  Pauli.syndromeSpace (checks hL) s

/-- The defect-free sector is the code space. -/
theorem sector_zero (hL : 2 ≤ L) : sector hL 0 = (toricCode L hL).toStabCode.codeSpace :=
  (isGeneratedBy_checks hL).syndromeSpace_zero

/-- Every state is a sum of components in the syndrome sectors. -/
theorem exists_sector_sum (hL : 2 ≤ L) (ψ : (Edge L → F2) → ℂ) :
    ∃ μ : ∀ s, sector hL s, ∑ s, (μ s : (Edge L → F2) → ℂ) = ψ := by
  have h : ψ ∈ ⨆ s ∈ (univ : Finset (Site L ⊕ Site L → F2)), sector hL s := by
    simp only [Finset.mem_univ, iSup_pos]
    rw [Pauli.iSup_syndromeSpace (isGeneratedBy_checks hL).isHermitian
      (isGeneratedBy_checks hL).commute]
    trivial
  exact (Submodule.mem_iSup_finset_iff_exists_sum _ _).1 h

/-- If `H` acts on every sector `s` as the scalar `en s`, the sector components of an eigenvector
of `H` with eigenvalue `E` vanish outside the sectors with `en s = E`. -/
theorem sector_component_eq_zero (hL : 2 ≤ L) {H : Matrix (Edge L → F2) (Edge L → F2) ℂ}
    (en : (Site L ⊕ Site L → F2) → ℂ)
    (hen : ∀ s φ, φ ∈ sector hL s → H *ᵥ φ = en s • φ) {ψ : (Edge L → F2) → ℂ} {E : ℂ}
    (h : H *ᵥ ψ = E • ψ) (μ : ∀ s, sector hL s) (hμ : ∑ s, (μ s : (Edge L → F2) → ℂ) = ψ)
    (s : Site L ⊕ Site L → F2) : (en s - E) • (μ s : (Edge L → F2) → ℂ) = 0 := by
  have hind := Pauli.iSupIndep_syndromeSpace (checks hL)
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero] at hind
  refine hind univ (fun s => (en s - E) • (μ s : (Edge L → F2) → ℂ))
    (fun s _ => Submodule.smul_mem _ _ (μ s).property) ?_ s (mem_univ s)
  have hH : ∑ s, en s • (μ s : (Edge L → F2) → ℂ) = E • ψ := by
    rw [← h, ← hμ, Matrix.mulVec_sum]
    exact Finset.sum_congr rfl fun s _ => (hen s _ (μ s).property).symm
  simp only [sub_smul, Finset.sum_sub_distrib, hH, ← Finset.smul_sum, hμ, sub_self]

/-! ### Defects come in pairs -/

private theorem sign_add (a b : F2) :
    (-1 : ℂ) ^ (a + b).val = (-1 : ℂ) ^ a.val * (-1 : ℂ) ^ b.val := by
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;> rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
    simp [show (1 + 1 : F2) = 0 from rfl, show (1 : F2).val = 1 from rfl]

/-- A product of commuting checks acts on a joint eigenvector as the product of the signs. -/
private theorem mulVec_sum_sign {κ : Type*} {Q : (Edge L → F2) → Pauli (Edge L)}
    (hQ0 : Q 0 = 1) (hQ : ∀ a b, Q (a + b) = Q a * Q b) (R : κ → Edge L → F2) (c : κ → F2)
    {ψ : (Edge L → F2) → ℂ} (hR : ∀ j, Pauli.toMatrix (Q (R j)) *ᵥ ψ = (-1 : ℂ) ^ (c j).val • ψ)
    (t : Finset κ) :
    Pauli.toMatrix (Q (∑ j ∈ t, R j)) *ᵥ ψ = (-1 : ℂ) ^ (∑ j ∈ t, c j).val • ψ := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [hQ0]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, hQ, map_mul, ← mulVec_mulVec, ih,
      mulVec_smul, hR, smul_smul, sign_add, mul_comm]

private theorem eq_zero_of_sign_smul {ψ : (Edge L → F2) → ℂ} (hψ : ψ ≠ 0) {c : F2}
    (h : ψ = (-1 : ℂ) ^ c.val • ψ) : c = 0 := by
  rcases F2.eq_zero_or_eq_one c with rfl | rfl
  · rfl
  · exfalso
    apply hψ
    have h2 : (2 : ℂ) • ψ = 0 := by
      rw [two_smul]
      nth_rewrite 2 [h]
      simp [show (1 : F2).val = 1 from rfl]
    exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

private theorem sum_rows_zChecks (hL : 2 ≤ L) :
    ∑ f, (hgpHZ (ringRepCheck L hL) (ringRepCheck L hL)).row f = 0 := by
  have h : ∑ f, (hgpHZ (ringRepCheck L hL) (ringRepCheck L hL)).row f =
      (1 : Site L → F2) ᵥ* hgpHZ (ringRepCheck L hL) (ringRepCheck L hL) := by
    funext q
    rw [Finset.sum_apply]
    simp [vecMul, dotProduct, Matrix.row]
  rw [h, vecMul_checks_eq_faceBoundary hL, (faceBoundary_eq_zero_iff 1).2 (Or.inr rfl)]

private theorem sum_rows_xChecks (hL : 2 ≤ L) :
    ∑ v, (hgpHX (ringRepCheck L hL) (ringRepCheck L hL)).row v = 0 := by
  have h : ∑ v, (hgpHX (ringRepCheck L hL) (ringRepCheck L hL)).row v =
      starChain hL (1 : Site L → F2) := by
    funext q
    rw [Finset.sum_apply]
    simp [starChain, vecMul, dotProduct, Matrix.row]
  rw [h, (starChain_eq_zero_iff hL 1).2 (Or.inr rfl)]

/-- **Primal defects come in pairs.** In a nonzero state of the sector `s`, the number of faces
with eigenvalue `-1` is even, because `∏_f Z_f = I`. -/
theorem sum_faces_eq_zero_of_mem_sector (hL : 2 ≤ L) {s : Site L ⊕ Site L → F2}
    {φ : (Edge L → F2) → ℂ} (hφ : φ ∈ sector hL s) (h0 : φ ≠ 0) : ∑ f, s (.inr f) = 0 := by
  have h := mulVec_sum_sign (Q := Pauli.ofZ) GenPauli.ofZ_zero GenPauli.ofZ_add
    (fun f => (hgpHZ (ringRepCheck L hL) (ringRepCheck L hL)).row f) (fun f => s (.inr f))
    (fun f => Pauli.mem_syndromeSpace.1 hφ (.inr f)) univ
  rw [sum_rows_zChecks, GenPauli.ofZ_zero, map_one, one_mulVec] at h
  exact eq_zero_of_sign_smul h0 h

/-- **Dual defects come in pairs.** In a nonzero state of the sector `s`, the number of stars
with eigenvalue `-1` is even, because `∏_v X_v = I`. -/
theorem sum_stars_eq_zero_of_mem_sector (hL : 2 ≤ L) {s : Site L ⊕ Site L → F2}
    {φ : (Edge L → F2) → ℂ} (hφ : φ ∈ sector hL s) (h0 : φ ≠ 0) : ∑ v, s (.inl v) = 0 := by
  have h := mulVec_sum_sign (Q := Pauli.ofX) GenPauli.ofX_zero GenPauli.ofX_add
    (fun v => (hgpHX (ringRepCheck L hL) (ringRepCheck L hL)).row v) (fun v => s (.inl v))
    (fun v => Pauli.mem_syndromeSpace.1 hφ (.inl v)) univ
  rw [sum_rows_xChecks, GenPauli.ofX_zero, map_one, one_mulVec] at h
  exact eq_zero_of_sign_smul h0 h

private theorem natCast_hammingNorm {α : Type*} [Fintype α] (x : α → F2) :
    ((hammingNorm x : ℕ) : F2) = ∑ i, x i := by
  rw [hammingNorm, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases F2.eq_zero_or_eq_one (x i) with h | h <;> simp [h]

private theorem even_hammingNorm {α : Type*} [Fintype α] (x : α → F2) (h : ∑ i, x i = 0) :
    Even (hammingNorm x) := by
  rw [← ZMod.natCast_eq_zero_iff_even, natCast_hammingNorm, h]

private theorem hammingNorm_sum_type (s : Site L ⊕ Site L → F2) :
    hammingNorm s = hammingNorm (fun v => s (.inl v)) + hammingNorm (fun f => s (.inr f)) := by
  simp only [hammingNorm, Finset.card_filter, Fintype.sum_sum_type]

/-- A nonempty sector has an even number of defects. -/
theorem even_hammingNorm_of_mem_sector (hL : 2 ≤ L) {s : Site L ⊕ Site L → F2}
    {φ : (Edge L → F2) → ℂ} (hφ : φ ∈ sector hL s) (h0 : φ ≠ 0) : Even (hammingNorm s) := by
  rw [hammingNorm_sum_type]
  exact (even_hammingNorm _ (sum_stars_eq_zero_of_mem_sector hL hφ h0)).add
    (even_hammingNorm _ (sum_faces_eq_zero_of_mem_sector hL hφ h0))

/-! ### The Hamiltonian of Eq. (17.5) -/

private theorem half_sub_sign {ι : Type*} (c : F2) (φ : ι → ℂ) :
    (1 / 2 : ℂ) • (φ - ((-1 : ℂ) ^ c.val) • φ) = (c.val : ℂ) • φ := by
  rcases F2.eq_zero_or_eq_one c with rfl | rfl
  · simp
  · ext t
    simp [show (1 : F2).val = 1 from rfl]
    ring

private theorem sum_val_eq_hammingNorm {α : Type*} [Fintype α] (p : α → F2) :
    ∑ i, ((p i).val : ℂ) = (hammingNorm p : ℂ) := by
  rw [hammingNorm, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases F2.eq_zero_or_eq_one (p i) with h | h <;> simp [h, show (1 : F2).val = 1 from rfl]

theorem hamiltonian_eq (hL : 2 ≤ L) : hamiltonian hL =
    ∑ f : Site L, (1 / 2 : ℂ) • (1 - Pauli.toMatrix (checks hL (.inr f))) +
      ∑ v : Site L, (1 / 2 : ℂ) • (1 - Pauli.toMatrix (checks hL (.inl v))) := by
  simp only [hamiltonian, checks_inl, checks_inr]

/-- **Energy of a syndrome sector.** The Hamiltonian (17.5) acts on the sector `s` as the number
`|s|` of defects. -/
theorem hamiltonian_mulVec_of_mem_sector (hL : 2 ≤ L) {s : Site L ⊕ Site L → F2}
    {ψ : (Edge L → F2) → ℂ} (hψ : ψ ∈ sector hL s) :
    hamiltonian hL *ᵥ ψ = (hammingNorm s : ℂ) • ψ := by
  rw [hamiltonian_eq, add_mulVec, sum_mulVec, sum_mulVec]
  simp only [smul_mulVec, sub_mulVec, one_mulVec, Pauli.mem_syndromeSpace.1 hψ, half_sub_sign]
  rw [← Finset.sum_smul, ← Finset.sum_smul, ← add_smul, ← sum_val_eq_hammingNorm s,
    Fintype.sum_sum_type, add_comm]

/-- **Eq. (17.5): the ground space is the code space.** A state has energy `0` for the
Hamiltonian (17.5) exactly when it lies in the code space of the toric code. -/
theorem hamiltonian_mulVec_eq_zero_iff (hL : 2 ≤ L) (ψ : (Edge L → F2) → ℂ) :
    hamiltonian hL *ᵥ ψ = 0 ↔ ψ ∈ (toricCode L hL).toStabCode.codeSpace := by
  constructor
  · intro h
    obtain ⟨μ, hμ⟩ := exists_sector_sum hL ψ
    have h' : hamiltonian hL *ᵥ ψ = (0 : ℂ) • ψ := by rw [h, zero_smul]
    have hz : ∀ s, s ≠ 0 → (μ s : (Edge L → F2) → ℂ) = 0 := by
      intro s hs
      have hc := sector_component_eq_zero hL _
        (fun s _ hφ => hamiltonian_mulVec_of_mem_sector hL hφ) h' μ hμ s
      rw [sub_zero, smul_eq_zero] at hc
      refine hc.resolve_left ?_
      exact_mod_cast hammingNorm_ne_zero_iff.2 hs
    rw [← sector_zero, ← hμ, Finset.sum_eq_single 0 (fun s _ hs => hz s hs) (by simp)]
    exact (μ 0).property
  · intro h
    rw [← sector_zero] at h
    rw [hamiltonian_mulVec_of_mem_sector hL h, hammingNorm_zero, Nat.cast_zero, zero_smul]

/-- **The spectrum of Eq. (17.5).** Every eigenvalue is the number of defects of some nonempty
syndrome sector, hence an even natural number. In particular the ground energy is `0`. -/
theorem hamiltonian_eigenvalue (hL : 2 ≤ L) {ψ : (Edge L → F2) → ℂ} {E : ℂ}
    (h : hamiltonian hL *ᵥ ψ = E • ψ) (hψ : ψ ≠ 0) : ∃ m : ℕ, E = 2 * m := by
  obtain ⟨μ, hμ⟩ := exists_sector_sum hL ψ
  obtain ⟨s, hs⟩ : ∃ s, (μ s : (Edge L → F2) → ℂ) ≠ 0 := by
    by_contra hall
    simp only [not_exists, not_not] at hall
    apply hψ
    rw [← hμ]
    exact Finset.sum_eq_zero fun s _ => hall s
  have hc := sector_component_eq_zero hL _
    (fun s _ hφ => hamiltonian_mulVec_of_mem_sector hL hφ) h μ hμ s
  have hE : E = hammingNorm s := (sub_eq_zero.1 ((smul_eq_zero.1 hc).resolve_right hs)).symm
  obtain ⟨m, hm⟩ := even_hammingNorm_of_mem_sector hL (μ s).property hs
  exact ⟨m, by rw [hE, hm]; push_cast; ring⟩

/-- The Hamiltonian (17.5) has no eigenstate of energy `1`: a single defect is impossible. -/
theorem hamiltonian_mulVec_ne_self (hL : 2 ≤ L) {ψ : (Edge L → F2) → ℂ} (hψ : ψ ≠ 0) :
    hamiltonian hL *ᵥ ψ ≠ ψ := by
  intro h
  obtain ⟨m, hm⟩ := hamiltonian_eigenvalue hL (E := 1) (by rw [one_smul]; exact h) hψ
  have : (1 : ℕ) = 2 * m := by exact_mod_cast hm
  omega

/-! ### The Hamiltonian over generators only (§17.1.3, p. 333) -/

/-- The Hamiltonian (17.5) summed only over the generators of the stabilizer: the face `f₀` and
the star `v₀` are omitted. -/
noncomputable def generatorHamiltonian (hL : 2 ≤ L) (f₀ v₀ : Site L) :
    Matrix (Edge L → F2) (Edge L → F2) ℂ :=
  ∑ f ∈ univ.erase f₀,
      (1 / 2 : ℂ) • (1 - Pauli.toMatrix (Pauli.ofZ (faceBoundary (Pi.single f 1)))) +
    ∑ v ∈ univ.erase v₀,
      (1 / 2 : ℂ) • (1 - Pauli.toMatrix (Pauli.ofX (starChain hL (Pi.single v 1))))

/-- The number of defects seen by the generators: the omitted face and star do not count. -/
def generatorEnergy (f₀ v₀ : Site L) (s : Site L ⊕ Site L → F2) : ℕ :=
  ∑ f ∈ univ.erase f₀, (s (.inr f)).val + ∑ v ∈ univ.erase v₀, (s (.inl v)).val

theorem generatorHamiltonian_eq (hL : 2 ≤ L) (f₀ v₀ : Site L) : generatorHamiltonian hL f₀ v₀ =
    ∑ f ∈ univ.erase f₀, (1 / 2 : ℂ) • (1 - Pauli.toMatrix (checks hL (.inr f))) +
      ∑ v ∈ univ.erase v₀, (1 / 2 : ℂ) • (1 - Pauli.toMatrix (checks hL (.inl v))) := by
  simp only [generatorHamiltonian, checks_inl, checks_inr]

theorem generatorHamiltonian_mulVec_of_mem_sector (hL : 2 ≤ L) (f₀ v₀ : Site L)
    {s : Site L ⊕ Site L → F2} {ψ : (Edge L → F2) → ℂ} (hψ : ψ ∈ sector hL s) :
    generatorHamiltonian hL f₀ v₀ *ᵥ ψ = (generatorEnergy f₀ v₀ s : ℂ) • ψ := by
  rw [generatorHamiltonian_eq, add_mulVec, sum_mulVec, sum_mulVec]
  simp only [smul_mulVec, sub_mulVec, one_mulVec, Pauli.mem_syndromeSpace.1 hψ, half_sub_sign]
  rw [← Finset.sum_smul, ← Finset.sum_smul, ← add_smul, generatorEnergy]
  push_cast
  rfl

/-- The generator-only Hamiltonian has the same ground space, the code space (§17.1.3). -/
theorem generatorHamiltonian_mulVec_eq_zero_iff (hL : 2 ≤ L) (f₀ v₀ : Site L)
    (ψ : (Edge L → F2) → ℂ) :
    generatorHamiltonian hL f₀ v₀ *ᵥ ψ = 0 ↔ ψ ∈ (toricCode L hL).toStabCode.codeSpace := by
  constructor
  · intro h
    obtain ⟨μ, hμ⟩ := exists_sector_sum hL ψ
    have h' : generatorHamiltonian hL f₀ v₀ *ᵥ ψ = (0 : ℂ) • ψ := by rw [h, zero_smul]
    have hz : ∀ s, s ≠ 0 → (μ s : (Edge L → F2) → ℂ) = 0 := by
      intro s hs
      by_contra hne
      have hc := sector_component_eq_zero hL _
        (fun s _ hφ => generatorHamiltonian_mulVec_of_mem_sector hL f₀ v₀ hφ) h' μ hμ s
      rw [sub_zero, smul_eq_zero] at hc
      have hE : generatorEnergy f₀ v₀ s = 0 := by
        exact_mod_cast hc.resolve_right hne
      rw [generatorEnergy, Nat.add_eq_zero_iff, Finset.sum_eq_zero_iff, Finset.sum_eq_zero_iff]
        at hE
      have hF : ∀ f, f ≠ f₀ → s (.inr f) = 0 := fun f hf =>
        (ZMod.val_eq_zero _).1 (hE.1 f (Finset.mem_erase.2 ⟨hf, mem_univ _⟩))
      have hV : ∀ v, v ≠ v₀ → s (.inl v) = 0 := fun v hv =>
        (ZMod.val_eq_zero _).1 (hE.2 v (Finset.mem_erase.2 ⟨hv, mem_univ _⟩))
      have hF₀ : s (.inr f₀) = 0 := by
        have hsum := sum_faces_eq_zero_of_mem_sector hL (μ s).property hne
        rwa [Finset.sum_eq_single f₀ (fun f _ hf => hF f hf) (by simp)] at hsum
      have hV₀ : s (.inl v₀) = 0 := by
        have hsum := sum_stars_eq_zero_of_mem_sector hL (μ s).property hne
        rwa [Finset.sum_eq_single v₀ (fun v _ hv => hV v hv) (by simp)] at hsum
      apply hs
      funext i
      rcases i with v | f
      · by_cases hv : v = v₀
        · rw [hv, hV₀]; rfl
        · rw [hV v hv]; rfl
      · by_cases hf : f = f₀
        · rw [hf, hF₀]; rfl
        · rw [hF f hf]; rfl
    rw [← sector_zero, ← hμ, Finset.sum_eq_single 0 (fun s _ hs => hz s hs) (by simp)]
    exact (μ 0).property
  · intro h
    rw [← sector_zero] at h
    rw [generatorHamiltonian_mulVec_of_mem_sector hL f₀ v₀ h]
    simp [generatorEnergy]

private theorem exists_ne_zero_codeSpace (hL : 2 ≤ L) :
    ∃ ψ ∈ (toricCode L hL).toStabCode.codeSpace, ψ ≠ 0 := by
  apply Submodule.exists_mem_ne_zero_of_ne_bot
  intro hbot
  have h := StabCode.finrank_codeSpace (toricCode L hL).toStabCode
  rw [hbot, finrank_bot, numLogical_toricCode] at h
  norm_num at h

/-- **Unpaired defects (§17.1.3, p. 333).** For the generator-only Hamiltonian there is an
eigenstate of energy `1`: a single defect at a star `v₁`, its partner hidden at the omitted star
`v₀`, which acts as a source. By `hamiltonian_mulVec_ne_self` the full Hamiltonian (17.5) has
no such state. -/
theorem exists_unpaired_defect (hL : 2 ≤ L) (f₀ v₀ : Site L) :
    ∃ v₁ ≠ v₀, ∃ φ ∈ sector hL (Sum.elim (Pi.single v₀ 1 + Pi.single v₁ 1) (0 : Site L → F2)),
      φ ≠ 0 ∧
      generatorHamiltonian hL f₀ v₀ *ᵥ φ = φ := by
  have : NeZero L := ⟨by omega⟩
  obtain ⟨v₁, hv₁⟩ : ∃ v₁ : Site L, v₁ ≠ v₀ := by
    refine ⟨(finRotate L v₀.1, v₀.2), fun h => ?_⟩
    have h1 := congrArg (fun x : Site L => (x.1 : ℕ)) h
    simp only [rotate_val] at h1
    rcases Nat.lt_or_ge (v₀.1.val + 1) L with hlt | hge
    · rw [Nat.mod_eq_of_lt hlt] at h1
      omega
    · have : v₀.1.val + 1 = L := by have := v₀.1.isLt; omega
      rw [this, Nat.mod_self] at h1
      omega
  obtain ⟨z, hz⟩ := (exists_boundary_iff (Pi.single v₀ 1 + Pi.single v₁ 1)).2 (by
    simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ,
      ite_true]
    exact F2.add_self 1)
  obtain ⟨ψ, hψ, hψ0⟩ := exists_ne_zero_codeSpace hL
  rw [← sector_zero] at hψ
  have hsyn : Pauli.syndrome (checks hL) (Pauli.ofZ z) =
      Sum.elim (Pi.single v₀ 1 + Pi.single v₁ 1) (0 : Site L → F2) := by
    funext i
    rcases i with v | f
    · rw [Pauli.syndrome_apply, checks_inl, form_ofX_ofZ, starChain_dotProduct hL,
        single_one_dotProduct, hz]
      rfl
    · simp [checks_inr, GenPauli.toSymp_ofZ]
  refine ⟨v₁, hv₁, Pauli.toMatrix (Pauli.ofZ z) *ᵥ ψ, ?_, ?_, ?_⟩
  · have hmem := Pauli.toMatrix_mulVec_mem_syndromeSpace (Pauli.ofZ z) hψ
    rwa [zero_add, hsyn] at hmem
  · intro h0
    apply hψ0
    have hsq :
        Pauli.toMatrix (Pauli.ofZ z : Pauli (Edge L)) * Pauli.toMatrix (Pauli.ofZ z) = 1 := by
      rw [← map_mul, ← GenPauli.ofZ_add, F2.vec_add_self, GenPauli.ofZ_zero, map_one]
    rw [← one_mulVec ψ, ← hsq, ← mulVec_mulVec, h0, mulVec_zero]
  · have hmem := Pauli.toMatrix_mulVec_mem_syndromeSpace (Pauli.ofZ z) hψ
    rw [zero_add, hsyn] at hmem
    rw [generatorHamiltonian_mulVec_of_mem_sector hL f₀ v₀ hmem]
    have hE : generatorEnergy f₀ v₀
        (Sum.elim (Pi.single v₀ 1 + Pi.single v₁ 1) (0 : Site L → F2)) = 1 := by
      rw [generatorEnergy]
      simp only [Sum.elim_inr, Pi.zero_apply, ZMod.val_zero, Finset.sum_const_zero, zero_add,
        Sum.elim_inl, Pi.add_apply]
      rw [Finset.sum_eq_single v₁]
      · simp [hv₁, show (1 : F2).val = 1 from rfl]
      · intro v hv hne
        simp [hne, (Finset.mem_erase.1 hv).1]
      · intro h
        exact absurd (Finset.mem_erase.2 ⟨hv₁, mem_univ _⟩) h
    rw [hE, Nat.cast_one, one_smul]

/-! ### §17.4: perfect syndromes and the random-bond Ising model -/

/-- The two faces on either side of an edge: the two vertices of the dual lattice joined by the
dual edge. -/
def edgeFaces : Edge L → Site L × Site L
  | .inl (i, j) => ((i, j), (i, (finRotate L).symm j))
  | .inr (i, j) => ((i, j), (finRotate L i, j))

theorem faceBoundary_apply (a : Site L → F2) (q : Edge L) :
    faceBoundary a q = a (edgeFaces q).1 + a (edgeFaces q).2 := by
  rcases q with ⟨i, j⟩ | ⟨i, j⟩ <;> rfl

/-- The probability of the phase-flip pattern `e` when each qubit fails independently with
probability `p`. -/
noncomputable def errorProb (p : ℝ) (e : Edge L → F2) : ℝ :=
  ∏ q, if e q = 1 then p else 1 - p

/-- The inverse temperature of the Nishimori line, `e^{-2β} = p / (1 - p)`. -/
noncomputable def nishimoriBeta (p : ℝ) : ℝ := Real.log ((1 - p) / p) / 2

/-- **The random-bond Ising model on the dual lattice.** Spins `(-1)^{σ_f}` sit on the faces,
the vertices of the dual lattice; the edge `q` couples the two faces on either side of it with
the random sign `J_q = (-1)^{e_q}`. -/
noncomputable def rbimPartition (β : ℝ) (e : Edge L → F2) : ℝ :=
  ∑ σ : Site L → F2,
    Real.exp (β * ∑ q, (-1 : ℝ) ^ (e q + σ (edgeFaces q).1 + σ (edgeFaces q).2).val)

theorem exp_neg_two_mul_nishimoriBeta {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    Real.exp (-2 * nishimoriBeta p) = p / (1 - p) := by
  rw [nishimoriBeta, show -2 * (Real.log ((1 - p) / p) / 2) = -Real.log ((1 - p) / p) by ring,
    Real.exp_neg, Real.exp_log (div_pos (by linarith) hp0), inv_div]

/-- The weight of one qubit is `√(p (1-p)) e^{β J}` on the Nishimori line. -/
private theorem bond_weight {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (x : F2) :
    (if x = 1 then p else 1 - p) =
      Real.sqrt (p * (1 - p)) * Real.exp (nishimoriBeta p * (-1 : ℝ) ^ x.val) := by
  have hq : 0 < 1 - p := by linarith
  have hs : Real.sqrt (p * (1 - p)) ^ 2 = p * (1 - p) := Real.sq_sqrt (by positivity)
  have he : Real.exp (nishimoriBeta p) ^ 2 = (1 - p) / p := by
    rw [← Real.exp_natCast_mul, show ((2 : ℕ) : ℝ) * nishimoriBeta p =
      Real.log ((1 - p) / p) by rw [nishimoriBeta]; push_cast; ring,
      Real.exp_log (div_pos hq hp0)]
  have hpos : 0 < Real.exp (nishimoriBeta p) := Real.exp_pos _
  rcases F2.eq_zero_or_eq_one x with rfl | rfl
  · simp only [show (0 : F2) ≠ 1 from by decide, ite_false, ZMod.val_zero, pow_zero, mul_one]
    refine (pow_left_inj₀ hq.le (by positivity) two_ne_zero).1 ?_
    rw [mul_pow, hs, he]
    field_simp
  · simp only [ite_true, show (1 : F2).val = 1 from rfl, pow_one, mul_neg, mul_one,
      Real.exp_neg]
    refine (pow_left_inj₀ hp0.le (by positivity) two_ne_zero).1 ?_
    rw [mul_pow, inv_pow, hs, he]
    field_simp

/-- On the Nishimori line the error probability is a Boltzmann weight of the couplings. -/
theorem errorProb_eq {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (c : Edge L → F2) :
    errorProb p c = Real.sqrt (p * (1 - p)) ^ (2 * L ^ 2) *
      Real.exp (nishimoriBeta p * ∑ q, (-1 : ℝ) ^ (c q).val) := by
  rw [errorProb, Finset.prod_congr rfl fun q _ => bond_weight hp0 hp1 (c q),
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, card_qubits_toricCode,
    ← Real.exp_sum, Finset.mul_sum]

/-- Each class `c + C_Z` is hit twice by `a ↦ ∂a`: the kernel is `{0, 1}` by Eq. (17.3). -/
private theorem sum_faceBoundary (hL : 2 ≤ L) (g : (Edge L → F2) → ℝ) :
    ∑ a : Site L → F2, g (faceBoundary a) =
      2 * ∑ c, if ∃ a, faceBoundary a = c then g c else 0 := by
  classical
  have hcount : ∀ c, (∑ a : Site L → F2, if faceBoundary a = c then (1 : ℝ) else 0) =
      if ∃ a, faceBoundary a = c then 2 else 0 := by
    intro c
    by_cases hc : ∃ a, faceBoundary a = c
    · obtain ⟨a₀, rfl⟩ := hc
      simp only [show ∃ a, faceBoundary a = faceBoundary a₀ from ⟨a₀, rfl⟩, ↓reduceIte]
      rw [← Equiv.sum_comp (Equiv.addRight a₀)]
      have hiff : ∀ a, faceBoundary ((Equiv.addRight a₀) a) = faceBoundary a₀ ↔
          a = 0 ∨ a = 1 := by
        intro a
        rw [Equiv.coe_addRight, faceBoundary_add, add_eq_right, faceBoundary_eq_zero_iff]
      simp only [hiff]
      have h01 : (0 : Site L → F2) ≠ 1 := by
        intro h
        have := congrFun h (⟨0, by omega⟩, ⟨0, by omega⟩)
        exact zero_ne_one this
      rw [Finset.sum_boole, show (univ.filter fun a : Site L → F2 => a = 0 ∨ a = 1) = {0, 1} by
        ext a; simp, Finset.card_pair h01]
      norm_num
    · simp only [hc, ↓reduceIte]
      refine Finset.sum_eq_zero fun a _ => ?_
      have hn : faceBoundary a ≠ c := fun h => hc ⟨a, h⟩
      simp only [hn, ↓reduceIte]
  calc ∑ a : Site L → F2, g (faceBoundary a)
      = ∑ a : Site L → F2, ∑ c, if faceBoundary a = c then g c else 0 := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_ite_eq]
        simp
    _ = ∑ c, (∑ a : Site L → F2, if faceBoundary a = c then (1 : ℝ) else 0) * g c := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        split_ifs <;> simp
    _ = 2 * ∑ c, if ∃ a, faceBoundary a = c then g c else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [hcount]
        split_ifs <;> simp

/-- **The random-bond Ising model (§17.4, p. 358).** With independent phase flips of
probability `0 < p < 1` and perfect syndromes, the probability of the class `e + C_Z` of errors
equivalent to `e` up to face stabilizers is `½ (p (1-p))^{n/2}` times the partition function of
the random-bond Ising model on the dual lattice with couplings `(-1)^{e_q}`, on the Nishimori
line `e^{-2β} = p / (1 - p)`. -/
theorem cosetProb_eq_rbimPartition (hL : 2 ≤ L) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (e : Edge L → F2) :
    CosetDecoding.cosetProb (toricCode L hL).C_Z.toAddSubgroup (errorProb p) e =
      Real.sqrt (p * (1 - p)) ^ (2 * L ^ 2) / 2 * rbimPartition (nishimoriBeta p) e := by
  classical
  have h1 := sum_faceBoundary hL (fun b => errorProb p (e + b))
  have h2 : CosetDecoding.cosetProb (toricCode L hL).C_Z.toAddSubgroup (errorProb p) e =
      ∑ c, if ∃ a, faceBoundary a = c then errorProb p (e + c) else 0 := by
    rw [CosetDecoding.cosetProb, ← Equiv.sum_comp (Equiv.addLeft e)
      (fun c => if c - e ∈ (toricCode L hL).C_Z.toAddSubgroup then errorProb p c else 0)]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hmem : e + c - e ∈ (toricCode L hL).C_Z.toAddSubgroup ↔ ∃ a, faceBoundary a = c := by
      rw [add_sub_cancel_left, Submodule.mem_toAddSubgroup, mem_zStabilizers_iff hL]
    simp only [Equiv.coe_addLeft]
    by_cases hc : ∃ a, faceBoundary a = c
    · simp only [hc, hmem.2 hc, ↓reduceIte]
    · have hn : e + c - e ∉ (toricCode L hL).C_Z.toAddSubgroup := fun h => hc (hmem.1 h)
      simp only [hc, hn, ↓reduceIte]
  have h3 : ∑ a : Site L → F2, errorProb p (e + faceBoundary a) =
      Real.sqrt (p * (1 - p)) ^ (2 * L ^ 2) * rbimPartition (nishimoriBeta p) e := by
    rw [rbimPartition, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [errorProb_eq hp0 hp1]
    congr 3
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Pi.add_apply, faceBoundary_apply, add_assoc]
  rw [h2]
  linarith

/-- **Maximum-likelihood decoding is a comparison of partition functions.** Two error classes
compare in probability exactly as the random-bond Ising partition functions with the
corresponding couplings. -/
theorem cosetProb_le_cosetProb_iff (hL : 2 ≤ L) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (e e' : Edge L → F2) :
    CosetDecoding.cosetProb (toricCode L hL).C_Z.toAddSubgroup (errorProb p) e ≤
        CosetDecoding.cosetProb (toricCode L hL).C_Z.toAddSubgroup (errorProb p) e' ↔
      rbimPartition (nishimoriBeta p) e ≤ rbimPartition (nishimoriBeta p) e' := by
  rw [cosetProb_eq_rbimPartition hL hp0 hp1, cosetProb_eq_rbimPartition hL hp0 hp1]
  have hpos : 0 < Real.sqrt (p * (1 - p)) ^ (2 * L ^ 2) / 2 := by
    have : 0 < p * (1 - p) := mul_pos hp0 (by linarith)
    positivity
  exact mul_le_mul_iff_of_pos_left hpos

end Toric
