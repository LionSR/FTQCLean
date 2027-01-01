/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Magic.Cultivation.CatVerification

/-!
# The check without faults, and an explicit circuit

`VerifiedCat.Check.std` is an explicit check: the cat is grown from a root by one CNOT gate for each
further cat qubit, each parity is copied onto its ancilla and measured, each data qubit of the
support is coupled, and the cat is read out in the `X` basis. We prove that without faults it
measures the operator `M`: for every outcome that is accepted, the data are left in a nonzero
multiple of `(1 ± M) v`, with the sign given by the parity of the readout
(`VerifiedCat.Check.std_ideal`).

## Main definitions

* `VerifiedCat.Check.std`: the explicit check.
* `VerifiedCat.Check.ideal`: the operator of a list of locations without faults.
* `VerifiedCat.ket`: the data next to the other qubits in a state of the `Z` basis.

## Main statements

* `VerifiedCat.Check.std_ideal`: the check without faults projects onto an eigenspace of `M`.
-/

open Matrix

namespace VerifiedCat

variable {ι E : Type*} [DecidableEq ι] [DecidableEq E]

/-! ### The explicit check -/

/-- The verification of the parity `e`: the ancilla is prepared, receives the two values and is
measured. -/
def verifyLocs (e : E) : List (Loc ι E) :=
  [.idle (anc e), .copy e false, .copy e true, .verify e]

/-- The coupling of the data qubit `q`. -/
def coupleLocs (q : ι) : List (Loc ι E) := [.opening q, .couple q, .closing q]

/-- The explicit check, for a cat on the qubits `r :: l`, the parities `es` and the operator
`∏_{q ∈ supp} U_q X_q U_q†`. -/
def Check.std (U : ι → Matrix F2 F2 ℂ) (hU : ∀ q, U q * (U q)ᴴ = 1) (ends : E → ι × ι)
    (sign : ι → F2) (r : ι) (l : List ι) (hl : (r :: l).Nodup) (supp : Finset ι)
    (hsupp : ∀ q ∈ supp, q ∈ r :: l) (es : List E) (hes : es.Nodup) (hall : ∀ e, e ∈ es) :
    Check ι E where
  U := U
  unitary := hU
  supp := supp
  ends := ends
  sign := sign
  prep := .root r :: l.map (.grow r)
  main := es.flatMap verifyLocs ++ ((r :: l).filter (· ∈ supp)).flatMap coupleLocs
  readout := (r :: l).map .read
  prep_mem := by
    intro ℓ hℓ
    simp only [List.mem_cons, List.mem_map] at hℓ
    rcases hℓ with rfl | ⟨q, _, rfl⟩ <;> simp
  main_mem := by
    intro ℓ hℓ
    simp only [verifyLocs, coupleLocs, List.mem_append, List.mem_flatMap, List.mem_cons,
      List.not_mem_nil, or_false] at hℓ
    rcases hℓ with ⟨e, _, rfl | rfl | rfl | rfl⟩ | ⟨q, _, rfl | rfl | rfl⟩ <;> simp
  readout_mem := by
    intro ℓ hℓ
    simp only [List.mem_map] at hℓ
    obtain ⟨q, _, rfl⟩ := hℓ
    simp
  anc_order := by
    intro e
    rw [List.filter_append, List.filter_flatMap, List.filter_flatMap]
    have h1 : ∀ q : ι, (coupleLocs q : List (Loc ι E)).filter (Loc.onAnc e) = [] :=
        fun q => by
      simp [coupleLocs, Loc.onAnc]
    have h2 : ∀ e' : E, (verifyLocs e' : List (Loc ι E)).filter (Loc.onAnc e) =
        if e' = e then [.copy e false, .copy e true, .verify e] else [] := by
      intro e'
      by_cases h : e' = e
      · subst h; simp [verifyLocs, Loc.onAnc]
      · simp [verifyLocs, Loc.onAnc, h]
    simp only [h1, h2]
    have h3 : ∀ es : List E, es.Nodup → e ∈ es →
        es.flatMap (fun e' => if e' = e then [Loc.copy e false, .copy e true, .verify e] else []) =
          ([.copy e false, .copy e true, .verify e] : List (Loc ι E)) := by
      intro es
      induction es with
      | nil => simp
      | cons a es ih =>
        intro hnd hmem
        rw [List.nodup_cons] at hnd
        by_cases ha : a = e
        · subst ha
          have : es.flatMap (fun e' => if e' = a then
              [Loc.copy a false, .copy a true, .verify a] else []) = ([] : List (Loc ι E)) := by
            rw [List.flatMap_eq_nil_iff]
            intro e' he'
            refine ite_eq_right ?_
            rintro rfl
            exact hnd.1 he'
          simp [this]
        · have := ih hnd.2 ((List.mem_cons.1 hmem).resolve_left fun h => ha h.symm)
          simp [ha, this]
    rw [h3 es hes (hall e)]
    simp
  data_order := by
    intro q
    rw [List.filter_append, List.filter_flatMap, List.filter_flatMap]
    have h1 : ∀ e : E, (verifyLocs e : List (Loc ι E)).filter (Loc.onData q) = [] :=
        fun e => by
      simp [verifyLocs, Loc.onData]
    have h2 : ∀ q' : ι, (coupleLocs q' : List (Loc ι E)).filter (Loc.onData q) =
        if q' = q then [.opening q, .couple q, .closing q] else [] := by
      intro q'
      by_cases h : q' = q
      · subst h; simp [coupleLocs, Loc.onData]
      · simp [coupleLocs, Loc.onData, h]
    simp only [h1, h2]
    have h3 : ∀ l : List ι, l.Nodup →
        l.flatMap (fun q' => if q' = q then [Loc.opening q, .couple q, .closing q] else []) =
          if q ∈ l then ([.opening q, .couple q, .closing q] : List (Loc ι E)) else [] := by
      intro l
      induction l with
      | nil => simp
      | cons a l ih =>
        intro hnd
        rw [List.nodup_cons] at hnd
        rw [List.flatMap_cons, ih hnd.2]
        by_cases ha : a = q
        · subst ha
          simp [hnd.1]
        · have ha' : q ≠ a := fun h => ha h.symm
          simp [ha, ha']
    rw [h3 _ (hl.filter _)]
    by_cases hq : q ∈ supp
    · have := hsupp q hq
      simp [hq, List.mem_filter, List.mem_cons.1 this]
    · simp [hq, List.mem_filter]

/-! ### Basis states of the cat qubits and ancillas -/

variable [Fintype ι] [Fintype E]

/-- The operator of the locations `l` without faults. -/
noncomputable def Check.ideal (c : Check ι E) :
    List (Loc ι E) → Matrix (Site ι E → F2) (Site ι E → F2) ℂ
  | [] => 1
  | ℓ :: l => c.ideal l * c.op ℓ

theorem Check.run_ideal (c : Check ι E) : ∀ l, c.Run l 0 (c.ideal l)
  | [] => .nil
  | ℓ :: l => .ok ℓ (c.run_ideal l)

theorem Check.ideal_append (c : Check ι E) (l l' : List (Loc ι E)) :
    c.ideal (l ++ l') = c.ideal l' * c.ideal l := by
  induction l with
  | nil => exact (Matrix.mul_one _).symm
  | cons ℓ l ih => rw [List.cons_append, Check.ideal, ih, Check.ideal, Matrix.mul_assoc]

/-- The data in the state `v` and the other qubits in the basis state `m₀`. -/
def ket (m₀ : ι ⊕ E → F2) (v : (ι → F2) → ℂ) : (Site ι E → F2) → ℂ := fun σ =>
  if (fun j => σ (Sum.inr j)) = m₀ then v (fun q => σ (data q)) else 0

omit [DecidableEq ι] [DecidableEq E] [Fintype ι] [Fintype E] in
theorem ext_slice {Φ Φ' : (Site ι E → F2) → ℂ} (h : ∀ m, slice Φ m = slice Φ' m) : Φ = Φ' := by
  funext σ
  have := congrFun (h (σ ∘ Sum.inr)) (σ ∘ Sum.inl)
  simpa [slice] using this

omit [DecidableEq ι] [DecidableEq E] in
theorem slice_ket (m₀ : ι ⊕ E → F2) (v : (ι → F2) → ℂ) (m : ι ⊕ E → F2) :
    slice (ket m₀ v) m = if m = m₀ then v else 0 := by
  funext d
  by_cases h : m = m₀ <;> simp [slice, ket, h]

omit [DecidableEq ι] [DecidableEq E] in
theorem input_eq_ket (v : (ι → F2) → ℂ) : (input v : (Site ι E → F2) → ℂ) = ket 0 v :=
  ext_slice fun m => by rw [slice_input, slice_ket]

omit [DecidableEq ι] [DecidableEq E] [Fintype ι] [Fintype E] in
theorem slice_add (Φ Φ' : (Site ι E → F2) → ℂ) (m : ι ⊕ E → F2) :
    slice (Φ + Φ') m = slice Φ m + slice Φ' m := rfl

omit [DecidableEq ι] [DecidableEq E] [Fintype ι] [Fintype E] in
theorem slice_smul (a : ℂ) (Φ : (Site ι E → F2) → ℂ) (m : ι ⊕ E → F2) :
    slice (a • Φ) m = a • slice Φ m := rfl

theorem single_data_ket (q : ι) (u : Matrix F2 F2 ℂ) (m₀ : ι ⊕ E → F2) (v : (ι → F2) → ℂ) :
    single (data q) u *ᵥ ket m₀ v = ket m₀ (single q u *ᵥ v) :=
  ext_slice fun m => by
    rw [slice_single_data, slice_ket, slice_ket]
    split_ifs
    · rfl
    · exact Matrix.mulVec_zero _

theorem cnot_data_ket (q : ι) (m₀ : ι ⊕ E → F2) (v : (ι → F2) → ℂ) :
    cnot (cat q) (data q) *ᵥ ket m₀ v = ket m₀ (single q (xpow (m₀ (Sum.inl q))) *ᵥ v) :=
  ext_slice fun m => by
    rw [slice_cnot_data, slice_ket, slice_ket]
    split_ifs with h
    · rw [h]
    · exact Matrix.mulVec_zero _

omit [Fintype ι] [Fintype E] in
theorem update_add_eq_iff {i j : ι ⊕ E} (hij : i ≠ j) (m m₀ : ι ⊕ E → F2) :
    Function.update m j (m j + m i) = m₀ ↔ m = Function.update m₀ j (m₀ j + m₀ i) := by
  constructor
  · rintro rfl
    funext k
    by_cases hk : k = j
    · subst hk
      rw [Function.update_self, Function.update_self, Function.update_of_ne hij, add_assoc,
        CharTwo.add_self_eq_zero, add_zero]
    · rw [Function.update_of_ne hk, Function.update_of_ne hk]
  · rintro rfl
    funext k
    by_cases hk : k = j
    · subst hk
      rw [Function.update_self, Function.update_self, Function.update_of_ne hij, add_assoc,
        CharTwo.add_self_eq_zero, add_zero]
    · rw [Function.update_of_ne hk, Function.update_of_ne hk]

theorem cnot_other_ket {i j : ι ⊕ E} (hij : i ≠ j) (m₀ : ι ⊕ E → F2) (v : (ι → F2) → ℂ) :
    cnot (Sum.inr i) (Sum.inr j) *ᵥ ket m₀ v =
      ket (Function.update m₀ j (m₀ j + m₀ i)) v :=
  ext_slice fun m => by
    rw [slice_cnot_other, slice_ket, slice_ket]
    simp only [update_add_eq_iff hij]

theorem single_other_ket (j : ι ⊕ E) (u : Matrix F2 F2 ℂ) (m₀ : ι ⊕ E → F2)
    (v : (ι → F2) → ℂ) :
    single (Sum.inr j) u *ᵥ ket m₀ v =
      u 0 (m₀ j) • ket (Function.update m₀ j 0) v +
        u 1 (m₀ j) • ket (Function.update m₀ j 1) v :=
  ext_slice fun m => by
    rw [slice_single_other, slice_add, slice_smul, slice_smul, slice_ket, slice_ket]
    simp only [slice_ket]
    have key : ∀ b, (m = Function.update m₀ j b) ↔
        (Function.update m j (m₀ j) = m₀ ∧ m j = b) := by
      intro b
      constructor
      · rintro rfl
        simp
      · rintro ⟨h, rfl⟩
        funext k
        by_cases hk : k = j
        · subst hk; simp
        · have := congrFun h k
          rw [Function.update_of_ne hk] at this
          rw [Function.update_of_ne hk, this]
    rw [Finset.sum_eq_single (m₀ j)]
    · rcases F2.eq_zero_or_eq_one (m j) with h | h <;> by_cases h' : Function.update m j (m₀ j) = m₀
        <;> simp [key, h, h']
    · intro b _ hb
      rw [ite_eq_right, smul_zero]
      intro h
      exact hb (by rw [← h, Function.update_self])
    · simp

/-! ### The explicit check without faults -/

/-- The value `β` on the cat qubits of `T` and `0` elsewhere. -/
def pat (T : Finset ι) (β : F2) : ι ⊕ E → F2 := Sum.elim (fun q => if q ∈ T then β else 0) 0

variable (c : Check ι E)

/-- The growth of the cat along the branches `r → q`. -/
theorem Check.ideal_grow (r : ι) (v : (ι → F2) → ℂ) (β : F2) (l : List ι) :
    ∀ T : Finset ι, r ∈ T → l.Nodup → (∀ q ∈ l, q ∉ T) →
      c.ideal (l.map (.grow r)) *ᵥ ket (pat T β) v = ket (pat (T ∪ l.toFinset) β) v := by
  induction l with
  | nil => intro T _ _ _; simp [Check.ideal]
  | cons q l ih =>
    intro T hr hnd hT
    rw [List.nodup_cons] at hnd
    have hq : q ∉ T := hT q List.mem_cons_self
    have hrq : r ≠ q := by rintro rfl; exact hq hr
    have h1 : c.op (.grow r q) *ᵥ ket (pat T β) v = ket (pat (insert q T) β) v := by
      rw [Check.op, cnot_other_ket (by simpa using hrq)]
      congr 1
      funext k
      rcases k with k | e
      · by_cases hk : k = q
        · subst hk; simp [pat, hq, hr]
        · simp [pat, hk]
      · simp [pat]
    rw [List.map_cons, Check.ideal, ← Matrix.mulVec_mulVec, h1,
      ih (insert q T) (Finset.mem_insert_of_mem hr) hnd.2]
    · congr 2
      ext k
      simp only [Finset.mem_union, Finset.mem_insert, List.toFinset_cons]
      tauto
    · intro q' hq' h
      rcases Finset.mem_insert.1 h with rfl | h
      · exact hnd.1 hq'
      · exact hT q' (List.mem_cons_of_mem _ hq') h

/-- The verification does not change a cat state. -/
theorem Check.ideal_verify (T : Finset ι) (β : F2) (v : (ι → F2) → ℂ)
    (hT : ∀ e, (c.ends e).1 ∈ T ∧ (c.ends e).2 ∈ T) (es : List E) :
    c.ideal (es.flatMap verifyLocs) *ᵥ ket (pat T β) v = ket (pat T β) v := by
  induction es with
  | nil => simp [Check.ideal]
  | cons e es ih =>
    have h1 : c.ideal (verifyLocs e) *ᵥ ket (pat T β) v = ket (pat T β) v := by
      have h2 : c.op (.copy e false) *ᵥ ket (pat T β) v =
          ket (Function.update (pat T β) (Sum.inr e) β) v := by
        rw [Check.op, cnot_other_ket (by simp)]
        congr 2
        simp [pat, Check.endpt, (hT e).1]
      have h3 : c.op (.copy e true) *ᵥ ket (Function.update (pat T β) (Sum.inr e) β) v =
          ket (pat T β) v := by
        rw [Check.op, cnot_other_ket (by simp)]
        congr 1
        rw [Function.update_idem, Function.update_self, Function.update_of_ne (by simp)]
        have : (pat T β : ι ⊕ E → F2) (Sum.inl (c.endpt e true)) = β := by
          simp [pat, Check.endpt, (hT e).2]
        rw [this, CharTwo.add_self_eq_zero]
        exact Function.update_eq_self_iff.2 rfl
      have h4 : c.op (.verify e) *ᵥ ket (pat T β) v = ket (pat T β) v := by
        have h0 : (pat T β : ι ⊕ E → F2) (Sum.inr e) = 0 := rfl
        rw [Check.op, single_other_ket, h0, Function.update_eq_self_iff.2 h0.symm]
        simp [projZero]
      simp only [verifyLocs, Check.ideal, Check.op, Matrix.one_mul, Matrix.mul_one,
        ← Matrix.mulVec_mulVec]
      simp only [Check.op] at h2 h3 h4
      rw [h2, h3, h4]
    rw [List.flatMap_cons, Check.ideal_append, ← Matrix.mulVec_mulVec, h1, ih]

/-- The product of the factors of `M` over a list of qubits, one after the other. -/
theorem prod_single_factor (l : List ι) (hl : l.Nodup) (f : ι → Matrix F2 F2 ℂ)
    (v : (ι → F2) → ℂ) :
    l.foldl (fun w q => single q (f q) *ᵥ w) v = prodOn l.toFinset f *ᵥ v := by
  induction l generalizing v with
  | nil =>
    have : prodOn (∅ : Finset ι) f = 1 := by
      simp only [prodOn, Finset.notMem_empty, ↓reduceIte]
      exact piKron_one
    simp [this]
  | cons q l ih =>
    rw [List.nodup_cons] at hl
    rw [List.foldl_cons, ih hl.2, Matrix.mulVec_mulVec, prodOn, single, piKron_mul, prodOn]
    congr 2
    funext q'
    by_cases h : q' = q
    · subst h; simp [hl.1]
    · simp [h]

theorem Check.ideal_couple (T : Finset ι) (β : F2) (l : List ι) (hl : ∀ q ∈ l, q ∈ T)
    (v : (ι → F2) → ℂ) :
    c.ideal (l.flatMap coupleLocs) *ᵥ ket (pat T β) v =
      ket (pat T β) (l.foldl (fun w q => single q (c.U q * xpow β * (c.U q)ᴴ) *ᵥ w) v) := by
  induction l generalizing v with
  | nil => simp [Check.ideal]
  | cons q l ih =>
    have hq : (pat T β : ι ⊕ E → F2) (Sum.inl q) = β := by simp [pat, hl q List.mem_cons_self]
    have h1 : c.ideal (coupleLocs q) *ᵥ ket (pat T β) v =
        ket (pat T β) (single q (c.U q * xpow β * (c.U q)ᴴ) *ᵥ v) := by
      simp only [coupleLocs, Check.ideal, Check.op, Matrix.one_mul, ← Matrix.mulVec_mulVec]
      rw [single_data_ket, cnot_data_ket, hq, single_data_ket, Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec]
      congr 2
      rw [single, single, single, single, piKron_mul, piKron_mul]
      congr 1
      funext q'
      by_cases h : q' = q
      · simp [h, Matrix.mul_assoc]
      · simp [h]
    rw [List.flatMap_cons, Check.ideal_append, ← Matrix.mulVec_mulVec, h1,
      ih (fun q' hq' => hl q' (List.mem_cons_of_mem _ hq')), List.foldl_cons]

/-- The readout of the cat qubits `l`. -/
theorem Check.ideal_read (l : List ι) (hl : l.Nodup) (m₀ : ι ⊕ E → F2) (v : (ι → F2) → ℂ)
    (m : ι ⊕ E → F2) :
    slice (c.ideal (l.map .read) *ᵥ ket m₀ v) m =
      (if ∀ j, (∀ q ∈ l, j ≠ Sum.inl q) → m j = m₀ j then
        ∏ q ∈ l.toFinset, projX (c.sign q) (m (Sum.inl q)) (m₀ (Sum.inl q)) else 0) • v := by
  induction l generalizing m₀ with
  | nil =>
    simp only [List.map_nil, Check.ideal, Matrix.one_mulVec, slice_ket, List.not_mem_nil,
      IsEmpty.forall_iff, implies_true, forall_const, List.toFinset_nil, Finset.prod_empty,
      ← funext_iff]
    split_ifs
    · rw [one_smul]
    · rw [zero_smul]
  | cons q l ih =>
    rw [List.nodup_cons] at hl
    have hprod : ∀ b, ∏ q' ∈ l.toFinset, projX (c.sign q') (m (Sum.inl q'))
        (Function.update m₀ (Sum.inl q) b (Sum.inl q')) =
          ∏ q' ∈ l.toFinset, projX (c.sign q') (m (Sum.inl q')) (m₀ (Sum.inl q')) := by
      intro b
      refine Finset.prod_congr rfl fun q' hq' => ?_
      have hne : (Sum.inl q' : ι ⊕ E) ≠ Sum.inl q := by
        rintro h
        rw [Sum.inl.injEq] at h
        exact hl.1 (h ▸ List.mem_toFinset.1 hq')
      rw [Function.update_of_ne hne]
    have hcond : ∀ b, (∀ j, (∀ q' ∈ l, j ≠ Sum.inl q') →
          m j = Function.update m₀ (Sum.inl q) b j) ↔
        ((∀ j, (∀ q' ∈ q :: l, j ≠ Sum.inl q') → m j = m₀ j) ∧ m (Sum.inl q) = b) := by
      intro b
      constructor
      · intro h
        refine ⟨fun j hj => ?_, ?_⟩
        · rw [h j fun q' hq' => hj q' (List.mem_cons_of_mem _ hq'),
            Function.update_of_ne (hj q List.mem_cons_self)]
        · rw [h (Sum.inl q) fun q' hq' h' => hl.1 (by rw [Sum.inl.injEq] at h'; exact h' ▸ hq'),
            Function.update_self]
      · rintro ⟨h, rfl⟩ j hj
        by_cases hjq : j = Sum.inl q
        · subst hjq; simp
        · rw [Function.update_of_ne hjq]
          refine h j fun q' hq' => ?_
          rcases List.mem_cons.1 hq' with rfl | hq'
          · exact hjq
          · exact hj q' hq'
    rw [List.map_cons, Check.ideal, ← Matrix.mulVec_mulVec, Check.op, single_other_ket,
      Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, slice_add, slice_smul, slice_smul,
      ih hl.2, ih hl.2, hprod, hprod, List.toFinset_cons,
      Finset.prod_insert (fun h => hl.1 (List.mem_toFinset.1 h))]
    simp only [hcond]
    by_cases h : ∀ j, (∀ q' ∈ q :: l, j ≠ Sum.inl q') → m j = m₀ j
    · rcases F2.eq_zero_or_eq_one (m (Sum.inl q)) with h' | h' <;>
        simp only [eq_true h, h', true_and, zero_ne_one, one_ne_zero, ↓reduceIte, zero_smul,
          smul_zero, add_zero, zero_add, smul_smul]
    · simp only [eq_false h, false_and, ↓reduceIte, zero_smul, smul_zero, add_zero]

/-- **The explicit check without faults measures `M`.** For the outcomes `m` of the readout, with
the ancillas in `|0⟩`, the data in the state `v` are left in a nonzero multiple of `v ± M v`, with
the sign `(-1)^{∑ sign}`. (The values `m` are those of the cat qubits after their projection onto
`|±⟩`; they enter only through the prefactor.) -/
theorem Check.std_ideal (U : ι → Matrix F2 F2 ℂ) (hU : ∀ q, U q * (U q)ᴴ = 1) (ends : E → ι × ι)
    (sign : ι → F2) (r : ι) (l : List ι) (hl : (r :: l).Nodup) (supp : Finset ι)
    (hsupp : ∀ q ∈ supp, q ∈ r :: l) (es : List E) (hes : es.Nodup) (hall : ∀ e, e ∈ es)
    (hends : ∀ e, (ends e).1 ∈ r :: l ∧ (ends e).2 ∈ r :: l) :
    ∃ a : (ι ⊕ E → F2) → ℂ, (∀ m, (∀ j, (∀ q ∈ r :: l, j ≠ Sum.inl q) → m j = 0) → a m ≠ 0) ∧
      ∀ v m, slice ((Check.std U hU ends sign r l hl supp hsupp es hes hall).ideal
        (Check.std U hU ends sign r l hl supp hsupp es hes hall).circuit *ᵥ input v) m =
        (if ∀ j, (∀ q ∈ r :: l, j ≠ Sum.inl q) → m j = 0 then a m else 0) •
          (v + (∏ q ∈ (r :: l).toFinset, if sign q = 0 then (1 : ℂ) else -1) •
            ((Check.std U hU ends sign r l hl supp hsupp es hes hall).measured *ᵥ v)) := by
  set c := Check.std U hU ends sign r l hl supp hsupp es hes hall with hc
  set T : Finset ι := (r :: l).toFinset with hT
  have hprep : c.prep = .root r :: l.map (.grow r) := rfl
  have hmain : c.main = es.flatMap verifyLocs ++
    ((r :: l).filter (· ∈ supp)).flatMap coupleLocs := rfl
  have hread : c.readout = (r :: l).map .read := rfl
  have hsq : (√2 : ℂ) ≠ 0 := by
    rw [Ne, Complex.ofReal_eq_zero]
    positivity
  have hproj : ∀ s i, projX s i 0 ≠ 0 := by
    intro s i
    simp only [projX, Matrix.of_apply]
    split_ifs <;> norm_num
  have hproj1 : ∀ s i, projX s i 1 = (if s = 0 then (1 : ℂ) else -1) * projX s i 0 := by
    intro s i
    rcases F2.eq_zero_or_eq_one s with rfl | rfl <;>
      rcases F2.eq_zero_or_eq_one i with rfl | rfl <;> simp [projX]
  refine ⟨fun m => (√2 : ℂ)⁻¹ * ∏ q ∈ T, projX (sign q) (m (Sum.inl q)) 0, fun m _ =>
    mul_ne_zero (inv_ne_zero hsq) (Finset.prod_ne_zero_iff.2 fun q _ => hproj _ _), fun v m => ?_⟩
  -- the growth
  have hroot : c.op (.root r) *ᵥ (ket 0 v : (Site ι E → F2) → ℂ) =
      (√2 : ℂ)⁻¹ • ket (pat {r} 0) v + (√2 : ℂ)⁻¹ • ket (pat {r} 1) v := by
    have hp : ∀ β, Function.update (0 : ι ⊕ E → F2) (Sum.inl r) β = pat {r} β := by
      intro β
      funext k
      rcases k with k | e
      · by_cases hk : k = r
        · subst hk; simp [pat]
        · simp [pat, hk]
      · simp [pat]
    rw [Check.op, single_other_ket, hp, hp]
    simp [hadamard]
  have hTl : {r} ∪ l.toFinset = T := by rw [hT, List.toFinset_cons, Finset.insert_eq]
  have hnd := List.nodup_cons.1 hl
  have hgrow : ∀ β, c.ideal (l.map (.grow r)) *ᵥ ket (pat {r} β) v = ket (pat T β) v := by
    intro β
    rw [c.ideal_grow r v β l {r} (Finset.mem_singleton_self r) hnd.2, hTl]
    intro q hq h
    rw [Finset.mem_singleton] at h
    exact hnd.1 (h ▸ hq)
  -- the coupling
  have hfilter : ((r :: l).filter (· ∈ supp)).toFinset = supp := by
    ext q
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨hsupp q h, h⟩⟩
  have hcoup : ∀ β, c.ideal c.main *ᵥ ket (pat T β) v =
      ket (pat T β) (prodOn supp (fun q => U q * xpow β * (U q)ᴴ) *ᵥ v) := by
    intro β
    rw [hmain, Check.ideal_append, ← Matrix.mulVec_mulVec, c.ideal_verify T β v
      (fun e => ⟨List.mem_toFinset.2 (hends e).1, List.mem_toFinset.2 (hends e).2⟩) es,
      c.ideal_couple T β _ (fun q hq => List.mem_toFinset.2 (List.mem_filter.1 hq).1) v,
      prod_single_factor _ (hl.filter _), hfilter]
    rfl
  have hM0 : prodOn supp (fun q => U q * xpow 0 * (U q)ᴴ) = 1 := by
    simp only [prodOn, xpow_zero, Matrix.mul_one, hU, ite_self]
    exact piKron_one
  have hM1 : prodOn supp (fun q => U q * xpow 1 * (U q)ᴴ) = c.measured := rfl
  have hpat : ∀ β, ∀ j, (∀ q ∈ r :: l, j ≠ Sum.inl q) → (pat T β : ι ⊕ E → F2) j = 0 := by
    intro β j hj
    rcases j with q | e
    · have : q ∉ T := fun h => hj q (List.mem_toFinset.1 h) rfl
      simp [pat, this]
    · rfl
  -- the readout
  have hfin : ∀ β w, slice (c.ideal c.readout *ᵥ ket (pat T β) w) m =
      (if ∀ j, (∀ q ∈ r :: l, j ≠ Sum.inl q) → m j = 0 then
        ∏ q ∈ T, projX (sign q) (m (Sum.inl q)) β else 0) • w := by
    intro β w
    rw [hread, c.ideal_read _ hl]
    have h1 : (∀ j, (∀ q ∈ r :: l, j ≠ Sum.inl q) → m j = (pat T β : ι ⊕ E → F2) j) ↔
        ∀ j, (∀ q ∈ r :: l, j ≠ Sum.inl q) → m j = 0 :=
      forall_congr' fun j => forall_congr' fun hj => by rw [hpat β j hj]
    have h2 : ∏ q ∈ T, projX (c.sign q) (m (Sum.inl q)) ((pat T β : ι ⊕ E → F2) (Sum.inl q)) =
        ∏ q ∈ T, projX (sign q) (m (Sum.inl q)) β :=
      Finset.prod_congr rfl fun q hq => by simp [pat, hq, hc, Check.std]
    simp only [h1]
    rw [← h2]
  rw [Check.circuit, Check.ideal_append, Check.ideal_append, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, hprep, Check.ideal, ← Matrix.mulVec_mulVec, input_eq_ket, hroot]
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, hgrow, hcoup, hM0, hM1, Matrix.one_mulVec,
    slice_add, slice_smul, hfin]
  by_cases h : ∀ j, (∀ q ∈ r :: l, j ≠ Sum.inl q) → m j = 0
  · simp only [eq_true h, ↓reduceIte, hproj1, Finset.prod_mul_distrib, smul_add, smul_smul]
    congr 2
    ring
  · simp only [eq_false h, ↓reduceIte, zero_smul, smul_zero, add_zero]

end VerifiedCat
