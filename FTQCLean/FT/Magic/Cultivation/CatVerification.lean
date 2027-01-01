/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Magic.Cultivation.Invariant

/-!
# One verification of the cat keeps the full distance

A check of magic state cultivation measures a logical operator `M = ∏ U_q X_q U_q†` with `T` or
`T†` gates `U_q` on the physical qubits. With a cat state that is not verified, a single fault can
spread `X` errors over many data qubits, and with real `T` gates the check loses distance (Chan et
al.; Balada Gaggioli and Mareček, arXiv:2611.24852, Corollary 6). The known remedy at every
distance `d` verifies the cat `d - 1` times (loc. cit., Corollary 37).

We prove that **one verification is enough, at every distance**, if it measures the parities of the
right pairs: all pairs of qubits that lie in a common stabilizer generator. For a code with
bounded generators this is a bounded number of parities for each qubit, whatever the distance.
The statement holds for every stabilizer code with one logical qubit, all single-qubit unitaries
`U_q`, all schedules, and faults that are arbitrary operators on the qubits of a location, and for
any sequence of such checks and of stabilizer measurements with the same gadget
(`VerifiedCat.full_distance`).

The proof charges each fault to one data qubit. Off the set `W` of charged qubits, the values of
the cat qubits agree on every verified pair. By `StabCode.exists_logicalRegion` they are then
constant on a region `C` whose complement is correctable. If the constant is `0`, the check acts on
the data as an operator on `Cᶜ`, and if it is `1`, as such an operator times `M`; the code detects
both. In particular many `X` errors may be left on the data, much more than the number of faults,
so the gadget is not fault tolerant in the sense of Shor. What the verification guarantees is that
such a spread is harmless for the code.

The circuits of loc. cit., Proposition 12, which verify a cat once and are certified by an integer
program at distances up to nine, use other parities. Whether they keep the full distance at every
distance is not decided here.

## Main statements

* `VerifiedCat.Check.slice_mem_reach`: one check.
* `VerifiedCat.full_distance`: the distance of a sequence of checks.
-/

open Matrix

namespace VerifiedCat

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [Fintype E] [DecidableEq E]

/-! ### Charging faults -/

/-- A run in which every fault is charged to a qubit of `W`. -/
inductive RunOn (c : Check ι E) (W : Finset ι) :
    List (Loc ι E) → Matrix (Site ι E → F2) (Site ι E → F2) ℂ → Prop
  | nil : RunOn c W [] 1
  | ok {l K} (ℓ : Loc ι E) : RunOn c W l K → RunOn c W (ℓ :: l) (K * c.op ℓ)
  | fault {l K} (ℓ : Loc ι E) (A : Matrix (Site ι E → F2) (Site ι E → F2) ℂ) :
      charge c ℓ ∈ W → A.IsSupportedOn (X := fun _ : Site ι E => F2) (c.support ℓ) →
        RunOn c W l K → RunOn c W (ℓ :: l) (K * A)

theorem RunOn.mono {c : Check ι E} {W W' : Finset ι} (hW : W ⊆ W') {l : List (Loc ι E)}
    {K : Matrix (Site ι E → F2) (Site ι E → F2) ℂ} (h : RunOn c W l K) : RunOn c W' l K := by
  induction h with
  | nil => exact .nil
  | ok ℓ _ ih => exact .ok ℓ ih
  | fault ℓ A hℓ hA _ ih => exact .fault ℓ A (hW hℓ) hA ih

/-- The faults of a run are charged to at most as many qubits as there are faults. -/
theorem Check.Run.exists_runOn {c : Check ι E} {l : List (Loc ι E)} {s : ℕ}
    {K : Matrix (Site ι E → F2) (Site ι E → F2) ℂ} (h : c.Run l s K) :
    ∃ W : Finset ι, W.card ≤ s ∧ RunOn c W l K := by
  induction h with
  | nil => exact ⟨∅, le_rfl, .nil⟩
  | ok ℓ _ ih =>
    obtain ⟨W, hW, hl⟩ := ih
    exact ⟨W, hW, .ok ℓ hl⟩
  | fault ℓ A hA _ ih =>
    obtain ⟨W, hW, hl⟩ := ih
    exact ⟨insert (charge c ℓ) W, (Finset.card_insert_le _ _).trans (by omega),
      .fault ℓ A (Finset.mem_insert_self _ _) hA (hl.mono (Finset.subset_insert _ _))⟩

theorem RunOn.exists_append {c : Check ι E} {W : Finset ι} {l l' : List (Loc ι E)}
    {K : Matrix (Site ι E → F2) (Site ι E → F2) ℂ} (h : RunOn c W (l ++ l') K) :
    ∃ K₁ K₂, RunOn c W l K₁ ∧ RunOn c W l' K₂ ∧ K = K₂ * K₁ := by
  induction l generalizing K with
  | nil => exact ⟨1, K, .nil, h, (Matrix.mul_one K).symm⟩
  | cons ℓ l ih =>
    cases h with
    | ok _ h =>
      obtain ⟨K₁, K₂, h1, h2, rfl⟩ := ih h
      exact ⟨_, _, .ok ℓ h1, h2, Matrix.mul_assoc _ _ _⟩
    | fault _ A hℓ hA h =>
      obtain ⟨K₁, K₂, h1, h2, rfl⟩ := ih h
      exact ⟨_, _, .fault ℓ A hℓ hA h1, h2, Matrix.mul_assoc _ _ _⟩

/-! ### The verification and the coupling -/

theorem foldl_filter_of_forall {α β : Type*} (f : β → α → β) (p : α → Bool)
    (hp : ∀ b a, p a = false → f b a = b) (l : List α) (b : β) :
    l.foldl f b = (l.filter p).foldl f b := by
  induction l generalizing b with
  | nil => rfl
  | cons a l ih =>
    cases h : p a with
    | true => rw [List.filter_cons_of_pos h, List.foldl_cons, List.foldl_cons, ih]
    | false => rw [List.filter_cons_of_neg (by simp [h]), List.foldl_cons, hp b a h, ih]

variable {C W : Finset ι} {x₀ : ι → F2} {ψ : (ι → F2) → ℂ}

theorem RunOn.inv (c : Check ι E) (hCW : Disjoint C W) {l : List (Loc ι E)}
    {K : Matrix (Site ι E → F2) (Site ι E → F2) ℂ} (hK : RunOn c W l K)
    (hl : ∀ ℓ ∈ l, IsMain ℓ) {g : ι → Matrix F2 F2 ℂ} {y : E → Option F2}
    {Φ : (Site ι E → F2) → ℂ} (h : Inv C W c.ends x₀ ψ g y Φ) :
    Inv C W c.ends x₀ ψ (fun q => l.foldl (siteStep c x₀ q) (g q))
      (fun e => l.foldl (ancStep c x₀ e) (y e)) (K *ᵥ Φ) := by
  induction hK generalizing g y Φ with
  | nil => rwa [Matrix.one_mulVec]
  | ok ℓ _ ih =>
    rw [← Matrix.mulVec_mulVec]
    exact ih (fun ℓ' h' => hl ℓ' (List.mem_cons_of_mem _ h')) (h.op c hCW (hl ℓ List.mem_cons_self))
  | fault ℓ A hℓ hA _ ih =>
    rw [← Matrix.mulVec_mulVec]
    exact ih (fun ℓ' h' => hl ℓ' (List.mem_cons_of_mem _ h'))
      (h.fault c hCW (hl ℓ List.mem_cons_self) hℓ hA)

omit [Fintype ι] [Fintype E] in
/-- The gates undergone by a data qubit in the verification and the coupling. -/
theorem foldl_siteStep_main (c : Check ι E) (x₀ : ι → F2) (q : ι) :
    c.main.foldl (siteStep c x₀ q) 1 =
      if q ∈ c.supp then c.U q * xpow (x₀ q) * (c.U q)ᴴ else 1 := by
  rw [foldl_filter_of_forall _ _ ?_ c.main, c.data_order q]
  · split_ifs
    · simp [siteStep, Matrix.mul_assoc]
    · rfl
  · intro M ℓ hℓ
    cases ℓ <;> simp_all [siteStep, Loc.onData]

omit [Fintype ι] [Fintype E] in
/-- The value of an ancilla after its measurement. -/
theorem foldl_ancStep_main (c : Check ι E) (x₀ : ι → F2) (e : E) :
    c.main.foldl (ancStep c x₀ e) (some 0) =
      if x₀ (c.ends e).1 = x₀ (c.ends e).2 then some 0 else none := by
  rw [foldl_filter_of_forall _ _ ?_ c.main, c.anc_order e]
  · have : x₀ (c.ends e).1 + x₀ (c.ends e).2 = 0 ↔ x₀ (c.ends e).1 = x₀ (c.ends e).2 :=
      CharTwo.add_eq_zero
    simp [ancStep, Check.endpt, this]
  · intro y ℓ hℓ
    cases ℓ <;> simp_all [ancStep, Loc.onAnc]

/-! ### The growth and the readout -/

/-- The states before the verification and after the coupling: every slice is an operator on `Cᶜ`
applied to `ψ`. -/
theorem slice_mem_reach_of_mulVec {T : Finset (Site ι E)}
    {A : Matrix (Site ι E → F2) (Site ι E → F2) ℂ} {Φ : (Site ι E → F2) → ℂ}
    (hA : A.IsSupportedOn (X := fun _ : Site ι E => F2) T) (hT : ∀ q, data q ∈ T → q ∈ Cᶜ)
    (h : ∀ m, slice Φ m ∈ reach Cᶜ ψ) (m : ι ⊕ E → F2) : slice (A *ᵥ Φ) m ∈ reach Cᶜ ψ := by
  rw [slice_mulVec]
  exact Submodule.sum_mem _ fun m' _ => mulVec_mem_reach (block_isSupportedOn hA hT m m') (h m')

theorem RunOn.slice_mem_reach (c : Check ι E) (hCW : Disjoint C W) {l : List (Loc ι E)}
    {K : Matrix (Site ι E → F2) (Site ι E → F2) ℂ} (hK : RunOn c W l K)
    (hl : ∀ ℓ ∈ l, (∃ r, ℓ = .idle r) ∨ ∀ q, data q ∉ c.support ℓ) {Φ : (Site ι E → F2) → ℂ}
    (h : ∀ m, slice Φ m ∈ reach Cᶜ ψ) : ∀ m, slice (K *ᵥ Φ) m ∈ reach Cᶜ ψ := by
  induction hK generalizing Φ with
  | nil => rwa [Matrix.one_mulVec]
  | ok ℓ _ ih =>
    rw [← Matrix.mulVec_mulVec]
    refine ih (fun ℓ' h' => hl ℓ' (List.mem_cons_of_mem _ h')) ?_
    rcases hl ℓ List.mem_cons_self with ⟨r, rfl⟩ | hq
    · rw [Check.op, Matrix.one_mulVec]
      exact h
    · exact slice_mem_reach_of_mulVec (c.isSupportedOn_op ℓ) (fun q hq' => absurd hq' (hq q)) h
  | fault ℓ A hℓ hA _ ih =>
    rw [← Matrix.mulVec_mulVec]
    refine ih (fun ℓ' h' => hl ℓ' (List.mem_cons_of_mem _ h')) ?_
    refine slice_mem_reach_of_mulVec hA (fun q hq => ?_) h
    rcases hl ℓ List.mem_cons_self with ⟨r, rfl⟩ | hq'
    · have : data q = r := by simpa [Check.support] using hq
      subst this
      exact Finset.mem_compl.2 fun hC => Finset.disjoint_left.1 hCW hC hℓ
    · exact absurd hq (hq' q)

/-- Before the verification the ancillas of the parities off `W` are in `|0⟩`. -/
theorem RunOn.anc_eq_zero (c : Check ι E) {l : List (Loc ι E)}
    {K : Matrix (Site ι E → F2) (Site ι E → F2) ℂ} (hK : RunOn c W l K)
    (hl : ∀ ℓ ∈ l, (∃ r, ℓ = .idle r) ∨ ∀ e, anc e ∉ c.support ℓ) {Φ : (Site ι E → F2) → ℂ}
    {e : E} (he : (c.ends e).1 ∉ W) (h : ∀ m, slice Φ m ≠ 0 → m (Sum.inr e) = 0) :
    ∀ m, slice (K *ᵥ Φ) m ≠ 0 → m (Sum.inr e) = 0 := by
  have key : ∀ {T : Finset (Site ι E)} {A : Matrix (Site ι E → F2) (Site ι E → F2) ℂ}
      {Φ : (Site ι E → F2) → ℂ}, anc e ∉ T →
      A.IsSupportedOn (X := fun _ : Site ι E => F2) T →
      (∀ m, slice Φ m ≠ 0 → m (Sum.inr e) = 0) →
      ∀ m, slice (A *ᵥ Φ) m ≠ 0 → m (Sum.inr e) = 0 := by
    intro T A Φ hT hA hΦ m hm
    by_contra hne
    refine hm ?_
    rw [slice_mulVec]
    refine Finset.sum_eq_zero fun m' _ => ?_
    by_cases hm' : slice Φ m' = 0
    · rw [hm', Matrix.mulVec_zero]
    · rw [block_eq_zero hA hT (fun h => hne (h.trans (hΦ m' hm'))), Matrix.zero_mulVec]
  induction hK generalizing Φ with
  | nil => rwa [Matrix.one_mulVec]
  | ok ℓ _ ih =>
    rw [← Matrix.mulVec_mulVec]
    refine ih (fun ℓ' h' => hl ℓ' (List.mem_cons_of_mem _ h')) ?_
    rcases hl ℓ List.mem_cons_self with ⟨r, rfl⟩ | hℓ
    · rwa [Check.op, Matrix.one_mulVec]
    · exact key (hℓ e) (c.isSupportedOn_op ℓ) h
  | fault ℓ A hW hA _ ih =>
    rw [← Matrix.mulVec_mulVec]
    refine ih (fun ℓ' h' => hl ℓ' (List.mem_cons_of_mem _ h')) (key ?_ hA h)
    rcases hl ℓ List.mem_cons_self with ⟨r, rfl⟩ | hℓ
    · intro hr
      have : anc e = r := by simpa [Check.support] using hr
      subst this
      exact he hW
    · exact hℓ e

/-! ### One check -/

omit [Fintype ι] [Fintype E] in
theorem Check.factor_mul_self (c : Check ι E) (q : ι) : c.factor q * c.factor q = 1 := by
  have hU : (c.U q)ᴴ * c.U q = 1 := mul_eq_one_comm.1 (c.unitary q)
  rw [Check.factor]
  split_ifs
  · calc c.U q * xpow 1 * (c.U q)ᴴ * (c.U q * xpow 1 * (c.U q)ᴴ)
        = c.U q * (xpow 1 * ((c.U q)ᴴ * c.U q) * xpow 1) * (c.U q)ᴴ := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hU, Matrix.mul_one, xpow_mul_self, Matrix.mul_one, c.unitary q]
  · exact Matrix.one_mul 1

omit [Fintype ι] [Fintype E] [DecidableEq ι] [DecidableEq E] in
theorem slice_input [DecidableEq (ι ⊕ E → F2)] (v : (ι → F2) → ℂ) (m : ι ⊕ E → F2) :
    slice (input v) m = if m = 0 then v else 0 := by
  funext d
  by_cases h : m = 0 <;> simp [slice, input, Sum.elim_comp_inr, Sum.elim_comp_inl, h]

/-- **One check.** Let the faults be charged to `W`, let `C` be disjoint from `W`, and suppose that
values of the cat qubits that agree on every verified pair off `W` are constant on the qubits of `C`
that the measured operator `M` touches. If `ψ` is an eigenvector of `M` and the data enter the check
as an operator on `Cᶜ` applied to `ψ`, they leave it in this form, for all outcomes. -/
theorem Check.slice_mem_reach (c : Check ι E) (hCW : Disjoint C W)
    {K : Matrix (Site ι E → F2) (Site ι E → F2) ℂ} (hK : RunOn c W c.circuit K)
    (hC : ∀ x : ι → F2, (∀ e, (c.ends e).1 ∉ W → (c.ends e).2 ∉ W →
      x (c.ends e).1 = x (c.ends e).2) → ∃ β, ∀ q ∈ C, q ∈ c.supp → x q = β)
    {z : ℂ} (hψ : c.measured *ᵥ ψ = z • ψ) {v : (ι → F2) → ℂ} (hv : v ∈ reach Cᶜ ψ) :
    ∀ m, slice (K *ᵥ input v) m ∈ reach Cᶜ ψ := by
  obtain ⟨K₁₂, K₃, hK₁₂, hK₃, rfl⟩ := hK.exists_append
  obtain ⟨K₁, K₂, hK₁, hK₂, rfl⟩ := hK₁₂.exists_append
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  -- the readout
  refine RunOn.slice_mem_reach c hCW hK₃ (fun ℓ hℓ => ?_) ?_
  · rcases c.readout_mem ℓ hℓ with h | ⟨q, rfl⟩
    · exact Or.inl h
    · exact Or.inr (by simp [Check.support])
  -- the growth
  have hin : ∀ m : ι ⊕ E → F2, slice (input v) m ∈ reach Cᶜ ψ := fun m => by
    classical
    rw [slice_input]
    split_ifs
    · exact hv
    · exact Submodule.zero_mem _
  have h1 := hK₁.slice_mem_reach c hCW (fun ℓ hℓ => by
    rcases c.prep_mem ℓ hℓ with h | ⟨q, rfl⟩ | ⟨p, q, rfl⟩
    · exact Or.inl h
    · exact Or.inr (by simp [Check.support])
    · exact Or.inr (by simp [Check.support])) hin
  have h2 : ∀ e, (c.ends e).1 ∉ W →
      ∀ m, slice (K₁ *ᵥ input v) m ≠ 0 → m (Sum.inr e) = 0 := fun e he =>
    hK₁.anc_eq_zero c (fun ℓ hℓ => by
      rcases c.prep_mem ℓ hℓ with h | ⟨q, rfl⟩ | ⟨p, q, rfl⟩
      · exact Or.inl h
      · exact Or.inr (by simp [Check.support])
      · exact Or.inr (by simp [Check.support])) he fun m hm => by
        rw [slice_input] at hm
        by_cases h : m = 0
        · rw [h]; rfl
        · simp [h] at hm
  generalize K₁ *ᵥ input v = Φ at h1 h2
  -- decompose according to the values of the cat qubits
  let R : (ι → F2) → (Site ι E → F2) → ℂ := fun x σ => if (fun q => σ (cat q)) = x then Φ σ else 0
  have hR : ∀ x m, slice (R x) m = if (fun q => m (Sum.inl q)) = x then slice Φ m else 0 := by
    intro x m
    funext d
    by_cases h : (fun q => m (Sum.inl q)) = x <;> simp [slice, R, h]
  have hsum : Φ = ∑ x, R x := by
    funext σ
    rw [Finset.sum_apply]
    simp [R]
  intro m
  rw [hsum, Matrix.mulVec_sum]
  have hslice : slice (∑ x, K₂ *ᵥ R x) m = ∑ x, slice (K₂ *ᵥ R x) m := by
    funext d
    simp [slice, Finset.sum_apply]
  rw [hslice]
  refine Submodule.sum_mem _ fun x _ => ?_
  -- the invariant for the values `x`
  have hinv : Inv C W c.ends x ψ (fun _ => 1) (fun _ => some 0) (R x) := by
    have hne : ∀ m, slice (R x) m ≠ 0 → (fun q => m (Sum.inl q)) = x ∧ slice Φ m ≠ 0 := by
      intro m hm
      rw [hR] at hm
      by_cases h : (fun q => m (Sum.inl q)) = x
      · exact ⟨h, by simpa [h] using hm⟩
      · simp [h] at hm
    refine ⟨fun m => ?_, fun m hm q _ => congrFun (hne m hm).1 q, fun m hm e he _ => ?_⟩
    · have : prodOn C (fun _ => (1 : Matrix F2 F2 ℂ)) = 1 := by
        simp only [prodOn, ite_self]
        exact piKron_one
      rw [this, Matrix.one_mulVec, hR]
      split_ifs
      · exact h1 m
      · exact Submodule.zero_mem _
    · rw [h2 e he m (hne m hm).2]
  have hfin := hK₂.inv c hCW c.main_mem hinv
  simp only [foldl_siteStep_main, foldl_ancStep_main] at hfin
  by_cases hx : ∀ e, (c.ends e).1 ∉ W → (c.ends e).2 ∉ W → x (c.ends e).1 = x (c.ends e).2
  · -- the cat qubits are constant on `C`
    obtain ⟨β, hβ⟩ := hC x hx
    have hmem := hfin.mem m
    have hprod : prodOn C (fun q => if q ∈ c.supp then c.U q * xpow (x q) * (c.U q)ᴴ else 1) =
        prodOn C (fun q => if β = 1 then c.factor q else 1) := by
      rw [prodOn, prodOn]
      congr 1
      funext q
      by_cases hq : q ∈ C
      · rw [ite_eq_left hq, ite_eq_left hq, Check.factor]
        by_cases hs : q ∈ c.supp
        · rw [ite_eq_left hs, ite_eq_left hs, hβ q hq hs]
          rcases F2.eq_zero_or_eq_one β with rfl | rfl
          · simp [xpow_zero, c.unitary q]
          · simp
        · simp [hs]
      · simp [hq]
    rw [hprod] at hmem
    obtain ⟨O, hO, hOv⟩ := hmem
    rw [hOv]
    refine mulVec_mem_reach hO ?_
    rcases F2.eq_zero_or_eq_one β with rfl | rfl
    · have : prodOn C (fun q => if (0 : F2) = 1 then c.factor q else 1) = 1 := by
        simp only [prodOn, zero_ne_one, ↓reduceIte, ite_self]
        exact piKron_one
      rw [this, Matrix.one_mulVec]
      exact self_mem_reach _ _
    · have : prodOn C (fun q => if (1 : F2) = 1 then c.factor q else 1) =
          prodOn Cᶜ c.factor * c.measured := by
        rw [prodOn, prodOn, Check.measured, piKron_mul]
        congr 1
        funext q
        by_cases hq : q ∈ C
        · simp [hq]
        · simp [hq, c.factor_mul_self q]
      rw [this, ← Matrix.mulVec_mulVec, hψ, Matrix.mulVec_smul]
      exact Submodule.smul_mem _ _ (mulVec_mem_reach
        (Matrix.isSupportedOn_piKron_ite (X := fun _ : ι => F2) Cᶜ c.factor) (self_mem_reach _ _))
  · -- some parity is wrong and the outcome is rejected
    push Not at hx
    obtain ⟨e, he1, he2, hne⟩ := hx
    by_contra hm
    have h0 : slice (K₂ *ᵥ R x) m ≠ 0 := fun h => hm (h ▸ Submodule.zero_mem _)
    have := hfin.anc m h0 e he1 he2
    rw [ite_eq_right hne] at this
    exact absurd this (by simp)

/-! ### The distance of a sequence of checks -/

/-- The parity of the cat qubits `u` and `v` is verified. -/
def Check.Paired (c : Check ι E) (u v : ι) : Prop := ∃ e, c.ends e = (u, v) ∨ c.ends e = (v, u)

/-- The parities that a check verifies are enough for the stabilizer generators `gens`: either all
pairs in a common generator are verified, or all pairs on the support of the measured operator. The
first condition is for a logical operator, the second for a stabilizer generator. -/
def Check.VerifiedFor (c : Check ι E) (gens : Set (Symp ι F2)) : Prop :=
  (∀ g ∈ gens, ∀ u ∈ Symp.support g, ∀ v ∈ Symp.support g, u ≠ v → c.Paired u v) ∨
    ∀ u ∈ c.supp, ∀ v ∈ c.supp, u ≠ v → c.Paired u v

/-- `Runs cs s v w`: when the checks `cs` run one after the other on data in the state `v`, with
`s` faulty locations in all, some outcome of the measurements leaves the data in the state `w` (not
normalized). Every check uses fresh cat qubits and ancillas. -/
inductive Runs : List (Check ι E) → ℕ → ((ι → F2) → ℂ) → ((ι → F2) → ℂ) → Prop
  | nil (v) : Runs [] 0 v v
  | cons {c : Check ι E} {cs s s' K v w} (m : ι ⊕ E → F2) : c.Run c.circuit s K →
      Runs cs s' (slice (K *ᵥ input v) m) w → Runs (c :: cs) (s + s') v w

/-- **The full distance with one verification.** Let a stabilizer code with one logical qubit have
distance at least `d` and generators `gens`, and let `ψ` be a code state. Run any sequence of checks
of operators of which `ψ` is an eigenvector, such as `∏ T_q X_q T_q†` for an encoded `T` state and
stabilizer generators, with verified cats (`VerifiedCat.Check.VerifiedFor`: one measurement for each
pair of qubits in a common generator). If fewer than `d` locations are faulty, then for every
outcome of the measurements the data that pass the ideal decoder are in the state `ψ`: the
projection of the final data state onto the code space is a multiple of `ψ`.

Stronger than Corollary 37 of arXiv:2611.24852, which verifies the cat `d - 1` times. The faults are
arbitrary operators on the qubits of a location. The input `ψ` has no error, as in loc. cit. -/
theorem full_distance {ι : Type} [Fintype ι] [DecidableEq ι] {S : StabCode ι}
    (hk : S.numLogical = 1) {d : ℕ} (hd : S.DistGE d) {gens : Set (Symp ι F2)}
    (hgens : S.hat = Submodule.span F2 gens) {cs : List (Check ι E)}
    (hcs : ∀ c ∈ cs, c.VerifiedFor gens) {ψ w : (ι → F2) → ℂ} (hψ : ψ ∈ S.codeSpace)
    (heig : ∀ c ∈ cs, ∃ z : ℂ, c.measured *ᵥ ψ = z • ψ) {s : ℕ} (hs : s < d)
    (hrun : Runs cs s ψ w) :
    ∃ z : ℂ, ∀ φ ∈ S.codeSpace, star φ ⬝ᵥ w = z * (star φ ⬝ᵥ ψ) := by
  -- the charged qubits
  have hW : ∀ {cs : List (Check ι E)} {s : ℕ} {v w : (ι → F2) → ℂ}, Runs cs s v w →
      (∀ c ∈ cs, c.VerifiedFor gens) → (∀ c ∈ cs, ∃ z : ℂ, c.measured *ᵥ ψ = z • ψ) →
      ∃ W : Finset ι, W.card ≤ s ∧ ∀ W', W ⊆ W' → ∀ C : Finset ι, Disjoint C W' →
        (∀ x : ι → F2, (∀ u v, u ∉ W' → v ∉ W' →
          (∃ g ∈ gens, u ∈ Symp.support g ∧ v ∈ Symp.support g ∧ u ≠ v) → x u = x v) →
            ∃ β, ∀ q ∈ C, x q = β) → v ∈ reach Cᶜ ψ → w ∈ reach Cᶜ ψ := by
    intro cs s v w hrun
    induction hrun with
    | nil v => exact fun _ _ => ⟨∅, le_rfl, fun _ _ _ _ _ h => h⟩
    | @cons c cs s s' K v w m hK _ ih =>
      intro hver heig
      obtain ⟨W₁, hW₁, hK₁⟩ := hK.exists_runOn
      obtain ⟨W₂, hW₂, h₂⟩ := ih (fun c' h => hver c' (List.mem_cons_of_mem _ h))
        fun c' h => heig c' (List.mem_cons_of_mem _ h)
      obtain ⟨z, hz⟩ := heig c List.mem_cons_self
      refine ⟨W₁ ∪ W₂, (Finset.card_union_le _ _).trans (by omega), fun W' hW' C hCW hC hv => ?_⟩
      refine h₂ W' (Finset.union_subset_right hW') C hCW hC ?_
      refine c.slice_mem_reach hCW (hK₁.mono (Finset.union_subset_left hW')) (fun x hx => ?_) hz
        hv m
      have hpair : ∀ u v, u ∉ W' → v ∉ W' → c.Paired u v → x u = x v := by
        rintro u v hu hv ⟨e, he | he⟩
        · simpa [he] using hx e (by simpa [he] using hu) (by simpa [he] using hv)
        · simpa [he] using (hx e (by simpa [he] using hv) (by simpa [he] using hu)).symm
      rcases hver c List.mem_cons_self with h | h
      · obtain ⟨β, hβ⟩ := hC x fun u v hu hv ⟨g, hg, hug, hvg, hne⟩ =>
          hpair u v hu hv (h g hg u hug v hvg hne)
        exact ⟨β, fun q hq _ => hβ q hq⟩
      · by_cases hne : ∃ q₀ ∈ C, q₀ ∈ c.supp
        · obtain ⟨q₀, hq₀, hs₀⟩ := hne
          refine ⟨x q₀, fun q hq hqs => ?_⟩
          by_cases hqq : q = q₀
          · rw [hqq]
          · exact hpair q q₀ (Finset.disjoint_left.1 hCW hq) (Finset.disjoint_left.1 hCW hq₀)
              (h q hqs q₀ hs₀ hqq)
        · exact ⟨0, fun q hq hqs => absurd ⟨q, hq, hqs⟩ hne⟩
  obtain ⟨W, hWs, hW⟩ := hW hrun hcs heig
  obtain ⟨C, hCW, hCe, hC⟩ := StabCode.exists_logicalRegion hk hgens
    (G := fun u v => ∃ g ∈ gens, u ∈ Symp.support g ∧ v ∈ Symp.support g ∧ u ≠ v)
    (fun g hg u hu v hv hne => ⟨g, hg, hu, hv, hne⟩)
    (StabCode.correctsErasure_of_card_lt hd (hWs.trans_lt hs))
  obtain ⟨O, hO, rfl⟩ := hW W subset_rfl C hCW hC (self_mem_reach _ _)
  have hdet : QCode.Detects S.codeSpace (supportedOperators (fun _ : ι => F2) Cᶜ) :=
    StabCode.detects_supportedOperators_codeSpace fun v hv hvD =>
      StabCode.correctsErasure_iff_symp.1 hCe
        ⟨hvD, Symp.mem_supported_iff.2 (Finset.coe_subset.2 hv)⟩
  obtain ⟨z, hz⟩ := hdet hO
  exact ⟨z, fun φ hφ => hz φ hφ ψ hψ⟩

end VerifiedCat
