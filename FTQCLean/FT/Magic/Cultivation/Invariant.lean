/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Magic.Cultivation.Circuit

/-!
# What faults do to a check with a verified cat

We follow the state of the check of `FTQCLean.FT.Magic.Cultivation.Circuit` through its locations.
Let `W` be the set of qubits charged for the faults and `C` a set of data qubits off `W`. While the
verification and the coupling run, the cat qubits off `W` only control CNOT gates, so their
values in the `Z` basis do not change. For fixed values `x₀` the state has the following form
(`VerifiedCat.Inv`): for every value of the cat qubits and ancillas, the data vector is an operator
on `Cᶜ` applied to `(∏_{q ∈ C} g_q) ψ`, where `g_q` is the product of the gates that the data qubit
`q` has undergone, and a verified parity of two qubits off `W` has the value that `x₀` gives it.

## Main definitions

* `VerifiedCat.reach`: the vectors `O v` with `O` supported on a set `S`.
* `VerifiedCat.Inv`: the invariant.

## Main statements

* `VerifiedCat.Inv.mulVec`: operators on charged qubits preserve the invariant.
* `VerifiedCat.Inv.op`: the locations of `main` without faults preserve the invariant.
-/

open Matrix

namespace VerifiedCat

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [Fintype E] [DecidableEq E]

/-! ### Operators and slices -/

/-- The operator on the data between two values of the other qubits. -/
def block (A : Matrix (Site ι E → F2) (Site ι E → F2) ℂ) (m m' : ι ⊕ E → F2) :
    Matrix (ι → F2) (ι → F2) ℂ :=
  Matrix.of fun d d' => A (Sum.elim d m) (Sum.elim d' m')

theorem slice_mulVec (A : Matrix (Site ι E → F2) (Site ι E → F2) ℂ) (Φ : (Site ι E → F2) → ℂ)
    (m : ι ⊕ E → F2) : slice (A *ᵥ Φ) m = ∑ m', block A m m' *ᵥ slice Φ m' := by
  funext d
  rw [Finset.sum_apply]
  simp only [slice, block, Matrix.mulVec, dotProduct, Matrix.of_apply]
  rw [Finset.sum_comm, ← Fintype.sum_prod_type',
    ← (Equiv.sumArrowEquivProdArrow ι (ι ⊕ E) F2).symm.sum_comp]
  rfl

variable {T : Finset (Site ι E)} {A : Matrix (Site ι E → F2) (Site ι E → F2) ℂ}

omit [Fintype ι] [Fintype E] [DecidableEq ι] [DecidableEq E] in
theorem block_isSupportedOn (hA : A.IsSupportedOn (X := fun _ : Site ι E => F2) T) {S : Finset ι}
    (hT : ∀ q, data q ∈ T → q ∈ S) (m m' : ι ⊕ E → F2) :
    (block A m m').IsSupportedOn (X := fun _ : ι => F2) S := by
  refine ⟨fun σ τ ⟨v, hv, hne⟩ => hA.1 _ _ ⟨data v, fun h => hv (hT v h), hne⟩,
    fun σ τ σ' τ' h1 h2 h3 h4 => ?_⟩
  refine hA.apply_eq (X := fun _ : Site ι E => F2) ?_ ?_ ?_
  · rintro (q | j) h
    · exact h1 q (hT q h)
    · rfl
  · rintro (q | j) h
    · exact h2 q (hT q h)
    · rfl
  · rintro (q | j) _
    · by_cases hq : q ∈ S
      · change σ q = τ q ↔ σ' q = τ' q
        rw [h1 q hq, h2 q hq]
      · change σ q = τ q ↔ σ' q = τ' q
        exact iff_of_true (h3 q hq) (h4 q hq)
    · rfl

omit [Fintype ι] [Fintype E] [DecidableEq ι] [DecidableEq E] in
theorem block_eq_zero (hA : A.IsSupportedOn (X := fun _ : Site ι E => F2) T) {j : ι ⊕ E}
    (hj : (Sum.inr j : Site ι E) ∉ T) {m m' : ι ⊕ E → F2} (hne : m j ≠ m' j) :
    block A m m' = 0 := by
  ext d d'
  exact hA.1 _ _ ⟨Sum.inr j, hj, hne⟩

omit [DecidableEq E] in
/-- An operator commutes with a product operator that is trivial on its support. -/
theorem mul_piKron_comm {S : Finset ι} {O : Matrix (ι → F2) (ι → F2) ℂ}
    (hO : O.IsSupportedOn (X := fun _ : ι => F2) S) {h : ι → Matrix F2 F2 ℂ}
    (hh : ∀ q ∈ S, h q = 1) : O * piKron h = piKron h * O := by
  have hmem : O ∈ Subalgebra.toSubmodule (supportedOperators (fun _ : ι => F2) S).toSubalgebra :=
    hO
  rw [supportedOperators_eq_span_piKron] at hmem
  clear hO
  induction hmem using Submodule.span_induction with
  | mem B hB =>
    obtain ⟨K, rfl⟩ := hB
    rw [piKron_mul, piKron_mul]
    congr 1
    funext q
    by_cases hq : q ∈ S
    · rw [hh q hq, Matrix.mul_one, Matrix.one_mul]
    · rw [ite_eq_right hq, Matrix.mul_one, Matrix.one_mul]
  | zero => rw [Matrix.zero_mul, Matrix.mul_zero]
  | add x y _ _ hx hy => rw [Matrix.add_mul, Matrix.mul_add, hx, hy]
  | smul c x _ hx => rw [Matrix.smul_mul, Matrix.mul_smul, hx]

/-! ### Slices of the correct operations -/

omit [Fintype ι] [Fintype E] in
theorem update_elim_data (d : ι → F2) (m : ι ⊕ E → F2) (q : ι) (b : F2) :
    Function.update (Sum.elim d m : Site ι E → F2) (data q) b =
      Sum.elim (Function.update d q b) m := by
  funext r
  rcases r with r | r
  · by_cases h : r = q
    · subst h; simp
    · simp [h]
  · simp

omit [Fintype ι] [Fintype E] in
theorem update_elim_other (d : ι → F2) (m : ι ⊕ E → F2) (j : ι ⊕ E) (b : F2) :
    Function.update (Sum.elim d m : Site ι E → F2) (Sum.inr j) b =
      Sum.elim d (Function.update m j b) := by
  funext r
  rcases r with r | r
  · simp
  · by_cases h : r = j
    · subst h; simp
    · simp [h]

theorem slice_single_data (q : ι) (u : Matrix F2 F2 ℂ) (Φ : (Site ι E → F2) → ℂ)
    (m : ι ⊕ E → F2) :
    slice (single (data q) u *ᵥ Φ) m = single q u *ᵥ slice Φ m := by
  funext d
  rw [slice, single_mulVec, single_mulVec]
  simp only [update_elim_data]
  rfl

theorem slice_single_other (j : ι ⊕ E) (u : Matrix F2 F2 ℂ) (Φ : (Site ι E → F2) → ℂ)
    (m : ι ⊕ E → F2) :
    slice (single (Sum.inr j) u *ᵥ Φ) m =
      ∑ b, u (m j) b • slice Φ (Function.update m j b) := by
  funext d
  rw [slice, single_mulVec, Finset.sum_apply]
  simp only [update_elim_other]
  rfl

theorem slice_cnot_data (q : ι) (Φ : (Site ι E → F2) → ℂ) (m : ι ⊕ E → F2) :
    slice (cnot (cat q) (data q) *ᵥ Φ) m =
      single q (xpow (m (Sum.inl q))) *ᵥ slice Φ m := by
  funext d
  rw [slice, cnot_mulVec, single_mulVec, update_elim_data,
    Finset.sum_eq_single (d q + m (Sum.inl q))]
  · change slice Φ m _ = xpow (m (Sum.inl q)) (d q) (d q + m (Sum.inl q)) * _
    rw [show xpow (m (Sum.inl q)) (d q) (d q + m (Sum.inl q)) = 1 from ite_eq_left rfl, one_mul]
    rfl
  · intro b _ hb
    rw [show xpow (m (Sum.inl q)) (d q) b = 0 from ite_eq_right hb, zero_mul]
  · exact fun h => absurd (Finset.mem_univ _) h

theorem slice_cnot_other (i j : ι ⊕ E) (Φ : (Site ι E → F2) → ℂ) (m : ι ⊕ E → F2) :
    slice (cnot (Sum.inr i) (Sum.inr j) *ᵥ Φ) m =
      slice Φ (Function.update m j (m j + m i)) := by
  funext d
  rw [slice, cnot_mulVec, update_elim_other]
  rfl

/-! ### The invariant -/

/-- The vectors `O v` with `O` supported on `S`. -/
def reach (S : Finset ι) (v : (ι → F2) → ℂ) : Submodule ℂ ((ι → F2) → ℂ) where
  carrier := {w | ∃ O : Matrix (ι → F2) (ι → F2) ℂ,
    O.IsSupportedOn (X := fun _ : ι => F2) S ∧ w = O *ᵥ v}
  zero_mem' := ⟨0, Matrix.IsSupportedOn.zero S, (Matrix.zero_mulVec v).symm⟩
  add_mem' := by
    rintro _ _ ⟨O, hO, rfl⟩ ⟨O', hO', rfl⟩
    exact ⟨O + O', hO.add hO', (Matrix.add_mulVec _ _ _).symm⟩
  smul_mem' := by
    rintro c _ ⟨O, hO, rfl⟩
    exact ⟨c • O, hO.smul c, (Matrix.smul_mulVec _ _ _).symm⟩

theorem self_mem_reach (S : Finset ι) (v : (ι → F2) → ℂ) : v ∈ reach S v :=
  ⟨1, Matrix.isSupportedOn_one S, (Matrix.one_mulVec v).symm⟩

theorem mulVec_mem_reach {S : Finset ι} {v w : (ι → F2) → ℂ} {O : Matrix (ι → F2) (ι → F2) ℂ}
    (hO : O.IsSupportedOn (X := fun _ : ι => F2) S) (hw : w ∈ reach S v) :
    O *ᵥ w ∈ reach S v := by
  obtain ⟨O', hO', rfl⟩ := hw
  exact ⟨O * O', hO.mul hO', Matrix.mulVec_mulVec _ _ _⟩

/-- The product of the factors `g q` over `q ∈ C`. -/
def prodOn (C : Finset ι) (g : ι → Matrix F2 F2 ℂ) : Matrix (ι → F2) (ι → F2) ℂ :=
  piKron fun q => if q ∈ C then g q else 1

omit [DecidableEq E] in
theorem single_mulVec_mem_reach {C : Finset ι} {g g' : ι → Matrix F2 F2 ℂ} {q : ι}
    {u : Matrix F2 F2 ℂ} {v w : (ι → F2) → ℂ} (hw : w ∈ reach Cᶜ (prodOn C g *ᵥ v))
    (hq : g' q = u * g q) (hne : ∀ q', q' ≠ q → g' q' = g q') :
    single q u *ᵥ w ∈ reach Cᶜ (prodOn C g' *ᵥ v) := by
  by_cases hC : q ∈ C
  · obtain ⟨O, hO, rfl⟩ := hw
    refine ⟨O, hO, ?_⟩
    have h1 : O * single q u = single q u * O := by
      refine mul_piKron_comm hO fun q' hq' => ite_eq_right ?_
      rw [Finset.mem_singleton]
      rintro rfl
      exact Finset.mem_compl.1 hq' hC
    have h2 : single q u * prodOn C g = prodOn C g' := by
      rw [single, prodOn, prodOn, piKron_mul]
      congr 1
      funext q'
      by_cases h : q' = q
      · subst h
        simp [hC, hq]
      · simp [h, hne q' h]
    rw [Matrix.mulVec_mulVec, ← h1, ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec _ (single q u),
      h2]
  · have h2 : prodOn C g' = prodOn C g := by
      rw [prodOn, prodOn]
      congr 1
      funext q'
      by_cases h : q' = q
      · subst h
        simp [hC]
      · rw [hne q' h]
    rw [h2]
    exact mulVec_mem_reach ((isSupportedOn_single q u).mono
      (Finset.singleton_subset_iff.2 (Finset.mem_compl.2 hC))) hw

/-- The invariant of the verification and the coupling. For the values `x₀` of the cat qubits, the
gates `g q` undergone by the data qubits and the values `y e` of the ancillas (`none` after an
outcome `1`), every slice is an operator on `Cᶜ` applied to `(∏_{q ∈ C} g q) ψ`, and nonzero slices
have the values `x₀` and `y` off `W`. -/
structure Inv (C W : Finset ι) (ends : E → ι × ι) (x₀ : ι → F2) (ψ : (ι → F2) → ℂ)
    (g : ι → Matrix F2 F2 ℂ) (y : E → Option F2) (Φ : (Site ι E → F2) → ℂ) : Prop where
  mem : ∀ m, slice Φ m ∈ reach Cᶜ (prodOn C g *ᵥ ψ)
  cat : ∀ m, slice Φ m ≠ 0 → ∀ q ∉ W, m (Sum.inl q) = x₀ q
  anc : ∀ m, slice Φ m ≠ 0 → ∀ e, (ends e).1 ∉ W → (ends e).2 ∉ W → y e = some (m (Sum.inr e))

section

variable {C W : Finset ι} {ends : E → ι × ι} {x₀ : ι → F2} {ψ : (ι → F2) → ℂ}
  {g g' : ι → Matrix F2 F2 ℂ} {y y' : E → Option F2} {Φ : (Site ι E → F2) → ℂ}

omit [DecidableEq E] [Fintype E] in
theorem Inv.congr (h : Inv C W ends x₀ ψ g y Φ) (hg : ∀ q ∈ C, g' q = g q)
    (hy : ∀ e, (ends e).1 ∉ W → (ends e).2 ∉ W → y' e = y e) : Inv C W ends x₀ ψ g' y' Φ := by
  have h1 : prodOn C g' = prodOn C g := by
    rw [prodOn, prodOn]
    congr 1
    funext q
    by_cases hq : q ∈ C
    · rw [hg q hq]
    · simp [hq]
  exact ⟨fun m => h1 ▸ h.mem m, h.cat, fun m hm e h1 h2 => (hy e h1 h2).trans (h.anc m hm e h1 h2)⟩

/-- **Operators on charged qubits preserve the invariant.** -/
theorem Inv.mulVec (h : Inv C W ends x₀ ψ g y Φ)
    (hA : A.IsSupportedOn (X := fun _ : Site ι E => F2) T) (hd : ∀ q, data q ∈ T → q ∉ C)
    (hc : ∀ q, VerifiedCat.cat q ∈ T → q ∈ W)
    (ha : ∀ e, VerifiedCat.anc e ∈ T → (ends e).1 ∈ W ∨ (ends e).2 ∈ W) :
    Inv C W ends x₀ ψ g y (A *ᵥ Φ) := by
  have hex : ∀ m, slice (A *ᵥ Φ) m ≠ 0 → ∃ m', block A m m' ≠ 0 ∧ slice Φ m' ≠ 0 := by
    intro m hm
    by_contra hcon
    push Not at hcon
    refine hm ?_
    rw [slice_mulVec]
    refine Finset.sum_eq_zero fun m' _ => ?_
    by_cases hb : block A m m' = 0
    · rw [hb, Matrix.zero_mulVec]
    · rw [hcon m' hb, Matrix.mulVec_zero]
  refine ⟨fun m => ?_, fun m hm q hq => ?_, fun m hm e h1 h2 => ?_⟩
  · rw [slice_mulVec]
    exact Submodule.sum_mem _ fun m' _ => mulVec_mem_reach
      (block_isSupportedOn hA (fun q hq => Finset.mem_compl.2 (hd q hq)) m m') (h.mem m')
  · obtain ⟨m', hb, hs⟩ := hex m hm
    rw [← h.cat m' hs q hq]
    by_contra hne
    exact hb (block_eq_zero hA (fun hT => hq (hc q hT)) hne)
  · obtain ⟨m', hb, hs⟩ := hex m hm
    rw [h.anc m' hs e h1 h2]
    by_contra hne
    exact hb (block_eq_zero hA (fun hT => (ha e hT).elim h1 h2) fun h => hne (by rw [h]))

end

/-! ### The steps of a check -/

/-- The effect of a location on the product of the gates undergone by the data qubit `q`. -/
noncomputable def siteStep (c : Check ι E) (x₀ : ι → F2) (q : ι) (M : Matrix F2 F2 ℂ) :
    Loc ι E → Matrix F2 F2 ℂ
  | .opening q' => if q' = q then (c.U q)ᴴ * M else M
  | .couple q' => if q' = q then xpow (x₀ q) * M else M
  | .closing q' => if q' = q then c.U q * M else M
  | _ => M

/-- The effect of a location on the value of the ancilla `e`. -/
def ancStep (c : Check ι E) (x₀ : ι → F2) (e : E) (y : Option F2) : Loc ι E → Option F2
  | .copy e' b => if e' = e then y.map (· + x₀ (c.endpt e b)) else y
  | .verify e' => if e' = e then (if y = some 0 then some 0 else none) else y
  | _ => y

/-- The qubit charged for a fault of a location. -/
def charge (c : Check ι E) : Loc ι E → ι
  | .idle (Sum.inl q) => q
  | .idle (Sum.inr (Sum.inl q)) => q
  | .idle (Sum.inr (Sum.inr e)) => (c.ends e).1
  | .root q => q
  | .grow p _ => p
  | .copy e b => c.endpt e b
  | .verify e => (c.ends e).1
  | .opening q => q
  | .couple q => q
  | .closing q => q
  | .read q => q

/-- The locations of the verification and the coupling. -/
def IsMain (ℓ : Loc ι E) : Prop :=
  (∃ r, ℓ = .idle r) ∨ (∃ e b, ℓ = .copy e b) ∨ (∃ e, ℓ = .verify e) ∨
    (∃ q, ℓ = .opening q) ∨ (∃ q, ℓ = .couple q) ∨ ∃ q, ℓ = .closing q

variable {C W : Finset ι} {x₀ : ι → F2} {ψ : (ι → F2) → ℂ} {g : ι → Matrix F2 F2 ℂ}
  {y : E → Option F2} {Φ : (Site ι E → F2) → ℂ}

/-- **Faults preserve the invariant** if the qubit charged for them is in `W`. -/
theorem Inv.fault (c : Check ι E) (hCW : Disjoint C W) (h : Inv C W c.ends x₀ ψ g y Φ)
    {ℓ : Loc ι E} (hℓ : IsMain ℓ) (hW : charge c ℓ ∈ W)
    (hA : A.IsSupportedOn (X := fun _ : Site ι E => F2) (c.support ℓ)) :
    Inv C W c.ends x₀ ψ (fun q => siteStep c x₀ q (g q) ℓ) (fun e => ancStep c x₀ e (y e) ℓ)
      (A *ᵥ Φ) := by
  have hWC : ∀ q ∈ W, q ∉ C := fun q hq hq' => Finset.disjoint_left.1 hCW hq' hq
  have hend : ∀ e b, c.endpt e b ∈ W → (c.ends e).1 ∈ W ∨ (c.ends e).2 ∈ W := by
    rintro e (_ | _) h
    · exact Or.inl h
    · exact Or.inr h
  rcases hℓ with ⟨r, rfl⟩ | ⟨e, b, rfl⟩ | ⟨e, rfl⟩ | ⟨q, rfl⟩ | ⟨q, rfl⟩ | ⟨q, rfl⟩
  · refine h.mulVec hA ?_ ?_ ?_ <;> rcases r with r | r | r <;>
      simp_all [Check.support, charge]
  · refine (h.mulVec hA ?_ ?_ ?_).congr (fun _ _ => rfl) fun e' h1 h2 => ?_
    · simp [Check.support]
    · simpa [Check.support, charge] using hW
    · simpa [Check.support] using hend e b hW
    · refine ite_eq_right ?_
      rintro rfl
      exact (hend _ b hW).elim h1 h2
  · refine (h.mulVec hA ?_ ?_ ?_).congr (fun _ _ => rfl) fun e' h1 h2 => ?_
    · simp [Check.support]
    · simp [Check.support]
    · simpa [Check.support] using (Or.inl hW : (c.ends e).1 ∈ W ∨ (c.ends e).2 ∈ W)
    · refine ite_eq_right ?_
      rintro rfl
      exact h1 hW
  all_goals
    refine (h.mulVec hA ?_ ?_ ?_).congr (fun q' hq' => ite_eq_right ?_) fun _ _ _ => rfl
    · simpa [Check.support] using hWC q hW
    · intro q' hq'
      simp_all [Check.support, charge]
    · simp [Check.support]
    · rintro rfl
      exact hWC _ hW hq'

/-- **The locations of the verification and the coupling preserve the invariant.** -/
theorem Inv.op (c : Check ι E) (hCW : Disjoint C W) (h : Inv C W c.ends x₀ ψ g y Φ)
    {ℓ : Loc ι E} (hℓ : IsMain ℓ) :
    Inv C W c.ends x₀ ψ (fun q => siteStep c x₀ q (g q) ℓ) (fun e => ancStep c x₀ e (y e) ℓ)
      (c.op ℓ *ᵥ Φ) := by
  rcases hℓ with ⟨r, rfl⟩ | ⟨e, b, rfl⟩ | ⟨e, rfl⟩ | ⟨q, rfl⟩ | ⟨q, rfl⟩ | ⟨q, rfl⟩
  · rw [Check.op, Matrix.one_mulVec]
    exact h
  · -- a parity is copied
    have hs : ∀ m, slice (c.op (.copy e b) *ᵥ Φ) m = slice Φ
        (Function.update m (Sum.inr e) (m (Sum.inr e) + m (Sum.inl (c.endpt e b)))) :=
      fun m => slice_cnot_other _ _ Φ m
    refine ⟨fun m => hs m ▸ h.mem _, fun m hm q hq => ?_, fun m hm e' h1 h2 => ?_⟩
    · have := h.cat _ (hs m ▸ hm) q hq
      simpa using this
    · have hcat := h.cat _ (hs m ▸ hm)
      have hanc := h.anc _ (hs m ▸ hm) e' h1 h2
      by_cases he : e = e'
      · subst he
        have hend : c.endpt e b ∉ W := by cases b <;> assumption
        have h3 := hcat _ hend
        rw [Function.update_of_ne (by simp)] at h3
        simp only [ancStep, ↓reduceIte, hanc, Function.update_self, Option.map_some, h3]
        rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
      · have he' : e' ≠ e := fun h => he h.symm
        simpa [ancStep, he, he'] using hanc
  · -- an ancilla is measured
    have hs : ∀ m, slice (c.op (.verify e) *ᵥ Φ) m =
        if m (Sum.inr e) = 0 then slice Φ m else 0 := by
      intro m
      rw [Check.op, slice_single_other, Finset.sum_eq_single 0]
      · by_cases hm : m (Sum.inr e) = 0
        · have : Function.update m (Sum.inr e) 0 = m := by
            rw [← hm, Function.update_eq_self]
          simp [projZero, hm, this]
        · simp [projZero, hm]
      · intro b _ hb
        simp [projZero, hb]
      · simp
    have hs' : ∀ m, slice (c.op (.verify e) *ᵥ Φ) m ≠ 0 →
        m (Sum.inr e) = 0 ∧ slice Φ m ≠ 0 := by
      intro m hm
      rw [hs] at hm
      by_cases h0 : m (Sum.inr e) = 0
      · exact ⟨h0, by simpa [h0] using hm⟩
      · simp [h0] at hm
    refine ⟨fun m => ?_, fun m hm => h.cat m (hs' m hm).2, fun m hm e' h1 h2 => ?_⟩
    · rw [hs]
      split_ifs
      · exact h.mem m
      · exact Submodule.zero_mem _
    · have hanc := h.anc m (hs' m hm).2 e' h1 h2
      by_cases he : e = e'
      · subst he
        simp [ancStep, hanc, (hs' m hm).1]
      · simpa [ancStep, he] using hanc
  · -- the gate `U†`
    have hs : ∀ m, slice (c.op (.opening q) *ᵥ Φ) m = single q (c.U q)ᴴ *ᵥ slice Φ m :=
      fun m => slice_single_data q _ Φ m
    have hs' : ∀ m, slice (c.op (.opening q) *ᵥ Φ) m ≠ 0 → slice Φ m ≠ 0 := fun m hm h0 =>
      hm (by rw [hs, h0, Matrix.mulVec_zero])
    refine ⟨fun m => ?_, fun m hm => h.cat m (hs' m hm), fun m hm => h.anc m (hs' m hm)⟩
    rw [hs]
    exact single_mulVec_mem_reach (h.mem m) (by simp [siteStep])
      fun q' hq' => ite_eq_right fun h => hq' h.symm
  · -- the coupling
    have hs : ∀ m, slice (c.op (.couple q) *ᵥ Φ) m =
        single q (xpow (m (Sum.inl q))) *ᵥ slice Φ m := fun m => slice_cnot_data q Φ m
    have hs' : ∀ m, slice (c.op (.couple q) *ᵥ Φ) m ≠ 0 → slice Φ m ≠ 0 := fun m hm h0 =>
      hm (by rw [hs, h0, Matrix.mulVec_zero])
    refine ⟨fun m => ?_, fun m hm => h.cat m (hs' m hm), fun m hm => h.anc m (hs' m hm)⟩
    by_cases h0 : slice Φ m = 0
    · rw [hs, h0, Matrix.mulVec_zero]
      exact Submodule.zero_mem _
    · by_cases hq : q ∈ W
      · have hqC : q ∉ C := fun hq' => Finset.disjoint_left.1 hCW hq' hq
        have h1 := h.congr (g' := fun q' => siteStep c x₀ q' (g q') (.couple q)) (y' := y)
          (fun q' hq' => ite_eq_right (by rintro rfl; exact hqC hq')) fun _ _ _ => rfl
        rw [hs]
        exact mulVec_mem_reach ((isSupportedOn_single q _).mono
          (Finset.singleton_subset_iff.2 (Finset.mem_compl.2 hqC))) (h1.mem m)
      · rw [hs, h.cat m h0 q hq]
        exact single_mulVec_mem_reach (h.mem m) (by simp [siteStep])
          fun q' hq' => ite_eq_right fun h => hq' h.symm
  · -- the gate `U`
    have hs : ∀ m, slice (c.op (.closing q) *ᵥ Φ) m = single q (c.U q) *ᵥ slice Φ m :=
      fun m => slice_single_data q _ Φ m
    have hs' : ∀ m, slice (c.op (.closing q) *ᵥ Φ) m ≠ 0 → slice Φ m ≠ 0 := fun m hm h0 =>
      hm (by rw [hs, h0, Matrix.mulVec_zero])
    refine ⟨fun m => ?_, fun m hm => h.cat m (hs' m hm), fun m hm => h.anc m (hs' m hm)⟩
    rw [hs]
    exact single_mulVec_mem_reach (h.mem m) (by simp [siteStep])
      fun q' hq' => ite_eq_right fun h => hq' h.symm

end VerifiedCat
