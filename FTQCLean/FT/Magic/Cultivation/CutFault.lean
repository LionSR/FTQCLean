/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Magic.Cultivation.TreeCheck

/-!
# A cut of the cat and its masked parities

A fault on one CNOT gate of the growth of the cat may flip the cat qubit it creates; the flip
spreads to the whole subtree `S` grown from it. The parities with one end in `S` and one outside
then give `1`; a fault on the measurement of each of them may make it read `0`. With these faults,
`1 + (the number of masked measurements)` in all, the check couples `U X U†` to the data of `S`
when the cat is `|0…0⟩` and to the other data qubits when it is `|1…1⟩`
(`VerifiedCat.Check.tree_cut`).

## Main definitions

* `VerifiedCat.Check.faulty`: the operator of a list of locations with some of them replaced.

## Main statements

* `VerifiedCat.Check.run_faulty`, `VerifiedCat.Check.tree_cut`.
-/

open Matrix

namespace VerifiedCat

variable {ι E : Type*} [DecidableEq ι] [DecidableEq E] [Fintype ι] [Fintype E]

/-- The operator of the locations `l` with the locations `ℓ` with `F ℓ = some A` replaced by `A`. -/
noncomputable def Check.faulty (c : Check ι E)
    (F : Loc ι E → Option (Matrix (Site ι E → F2) (Site ι E → F2) ℂ)) :
    List (Loc ι E) → Matrix (Site ι E → F2) (Site ι E → F2) ℂ
  | [] => 1
  | ℓ :: l => c.faulty F l * (F ℓ).getD (c.op ℓ)

variable {c : Check ι E}

/-- The replaced locations are faults. -/
theorem Check.run_faulty {F : Loc ι E → Option (Matrix (Site ι E → F2) (Site ι E → F2) ℂ)}
    (hF : ∀ ℓ A, F ℓ = some A → A.IsSupportedOn (X := fun _ : Site ι E => F2) (c.support ℓ)) :
    ∀ l, c.Run l (l.countP fun ℓ => (F ℓ).isSome) (c.faulty F l)
  | [] => .nil
  | ℓ :: l => by
    rcases h : F ℓ with _ | A
    · have := (Check.run_faulty hF l).ok ℓ
      simp only [Check.faulty, h, Option.getD_none]
      rwa [List.countP_cons_of_neg (by simp [h])]
    · have := (Check.run_faulty hF l).fault ℓ A (hF ℓ A h)
      simp only [Check.faulty, h, Option.getD_some]
      rwa [List.countP_cons_of_pos (by simp [h])]

theorem Check.faulty_append (F : Loc ι E → Option (Matrix (Site ι E → F2) (Site ι E → F2) ℂ))
    (l l' : List (Loc ι E)) : c.faulty F (l ++ l') = c.faulty F l' * c.faulty F l := by
  induction l with
  | nil => exact (Matrix.mul_one _).symm
  | cons ℓ l ih => rw [List.cons_append, Check.faulty, ih, Check.faulty, Matrix.mul_assoc]

theorem Check.faulty_eq_ideal {F : Loc ι E → Option (Matrix (Site ι E → F2) (Site ι E → F2) ℂ)} :
    ∀ l : List (Loc ι E), (∀ ℓ ∈ l, F ℓ = none) → c.faulty F l = c.ideal l
  | [], _ => rfl
  | ℓ :: l, h => by
    rw [Check.faulty, Check.ideal, h ℓ List.mem_cons_self, Option.getD_none,
      Check.faulty_eq_ideal l fun ℓ' h' => h ℓ' (List.mem_cons_of_mem _ h')]

/-! ### The faults -/

/-- The faults of a cut: the CNOT gate `pq₀` of the growth followed by a flip of the qubit it
creates, and the measurements of the parities `X` preceded by a flip of their ancillas. -/
noncomputable def cutFaults (pq₀ : ι × ι) (X : Finset E) :
    Loc ι E → Option (Matrix (Site ι E → F2) (Site ι E → F2) ℂ)
  | .grow p q => if (p, q) = pq₀ then some (single (cat q) (xpow 1) * cnot (cat p) (cat q))
      else none
  | .verify e => if e ∈ X then some (single (anc e) (projZero * xpow 1)) else none
  | _ => none

theorem cutFaults_supported (pq₀ : ι × ι) (X : Finset E) (ℓ : Loc ι E) (A : Matrix _ _ ℂ)
    (h : cutFaults pq₀ X ℓ = some A) :
    A.IsSupportedOn (X := fun _ : Site ι E => F2) (c.support ℓ) := by
  cases ℓ with
  | grow p q =>
    simp only [cutFaults] at h
    split_ifs at h
    obtain rfl := Option.some.inj h
    exact ((isSupportedOn_single _ _).mono (by simp [Check.support])).mul
      ((isSupportedOn_cnot _ _).mono (by simp [Check.support]))
  | verify e =>
    simp only [cutFaults] at h
    split_ifs at h
    obtain rfl := Option.some.inj h
    exact (isSupportedOn_single _ _).mono (by simp [Check.support])
  | _ => simp [cutFaults] at h

/-! ### Basis states -/

theorem ket_flip (j : ι ⊕ E) (m₀ : ι ⊕ E → F2) (v : (ι → F2) → ℂ) :
    single (Sum.inr j) (xpow 1) *ᵥ ket m₀ v = ket (Function.update m₀ j (m₀ j + 1)) v := by
  rw [single_other_ket]
  rcases F2.eq_zero_or_eq_one (m₀ j) with h | h <;>
    simp [xpow, h, show (1 : F2) + 1 = 0 from rfl]

theorem ket_mask (j : ι ⊕ E) (m₀ : ι ⊕ E → F2) (v : (ι → F2) → ℂ) (h : m₀ j = 1) :
    single (Sum.inr j) (projZero * xpow 1) *ᵥ ket m₀ v = ket (Function.update m₀ j 0) v := by
  rw [single_other_ket, h]
  have h0 : (projZero * xpow 1 : Matrix F2 F2 ℂ) 0 1 = 1 := by
    simp [Matrix.mul_apply, projZero, xpow]
  have h1 : (projZero * xpow 1 : Matrix F2 F2 ℂ) 1 1 = 0 := by
    simp [Matrix.mul_apply, projZero, xpow]
  rw [h0, h1, one_smul, zero_smul, add_zero]

theorem ket_projZero (j : ι ⊕ E) (m₀ : ι ⊕ E → F2) (v : (ι → F2) → ℂ) (h : m₀ j = 0) :
    single (Sum.inr j) projZero *ᵥ ket m₀ v = ket m₀ v := by
  rw [single_other_ket, h, Function.update_eq_self_iff.2 h.symm]
  simp [projZero]

/-- The cat qubits of `T` with the value `β`, flipped on `S`; all else `0`. -/
def valOn (S T : Finset ι) (β : F2) : ι ⊕ E → F2 :=
  Sum.elim (fun q => if q ∈ T then β + F2.indicator S q else 0) 0

/-- **The growth of the cat with the cut.** -/
theorem Check.faulty_grow (S : Finset ι) (pq₀ : ι × ι) (X : Finset E) (β : F2)
    (v : (ι → F2) → ℂ) : ∀ (gs : List (ι × ι)) (T : Finset ι), IsTreeFrom T gs →
      (∀ pq ∈ gs, F2.indicator S pq.2 = F2.indicator S pq.1 + if pq = pq₀ then 1 else 0) →
      c.faulty (cutFaults pq₀ X) (gs.map fun pq => .grow pq.1 pq.2) *ᵥ
          ket (valOn (E := E) S T β) v =
        ket (valOn (E := E) S (T ∪ (gs.map Prod.snd).toFinset) β) v
  | [], T, _, _ => by simp [Check.faulty]
  | pq :: gs, T, ⟨hp, hq, ht⟩, hS => by
    have hpq : pq.1 ≠ pq.2 := by rintro h; exact hq (h ▸ hp)
    have hne : (Sum.inl pq.1 : ι ⊕ E) ≠ Sum.inl pq.2 := fun h => hpq (Sum.inl.inj h)
    have h1 : (cutFaults pq₀ X (.grow pq.1 pq.2)).getD (c.op (.grow pq.1 pq.2)) *ᵥ
        ket (valOn (E := E) S T β) v = ket (valOn (E := E) S (insert pq.2 T) β) v := by
      have hval : valOn (E := E) S (insert pq.2 T) β = Function.update (valOn S T β)
          (Sum.inl pq.2) ((valOn (E := E) S T β) (Sum.inl pq.2) + (valOn (E := E) S T β)
            (Sum.inl pq.1) +
            if pq = pq₀ then 1 else 0) := by
        funext j
        rcases j with q | e
        · by_cases hqj : q = pq.2
          · subst hqj
            simp only [valOn, Sum.elim_inl, Function.update_self, Finset.mem_insert, true_or,
              ↓reduceIte, hq, hp, zero_add, hS pq List.mem_cons_self, add_assoc]
          · simp [valOn, hqj]
        · simp [valOn]
      rw [hval]
      by_cases h0 : pq = pq₀
      · simp only [cutFaults, h0, ↓reduceIte, Option.getD_some]
        subst h0
        rw [← Matrix.mulVec_mulVec]
        change single (Sum.inr (Sum.inl pq.2)) (xpow 1) *ᵥ (cnot (Sum.inr (Sum.inl pq.1))
          (Sum.inr (Sum.inl pq.2)) *ᵥ ket (valOn S T β) v) = _
        rw [cnot_other_ket hne, ket_flip, Function.update_idem, Function.update_self]
      · simp only [cutFaults, h0, ↓reduceIte, Option.getD_none, add_zero]
        rw [Check.op, cnot_other_ket hne]
    rw [List.map_cons, Check.faulty, ← Matrix.mulVec_mulVec, h1,
      Check.faulty_grow S pq₀ X β v gs _ ht fun pq' h' => hS pq' (List.mem_cons_of_mem _ h')]
    congr 2
    ext k
    simp only [Finset.mem_union, Finset.mem_insert, List.toFinset_cons, List.map_cons]
    tauto

/-- **The verification with the masked parities** leaves the state alone. -/
theorem Check.faulty_verify (pq₀ : ι × ι) (X : Finset E) (m₀ : ι ⊕ E → F2)
    (v : (ι → F2) → ℂ) (h0 : ∀ e, m₀ (Sum.inr e) = 0)
    (hX : ∀ e, m₀ (Sum.inl (c.ends e).1) + m₀ (Sum.inl (c.ends e).2) = if e ∈ X then 1 else 0) :
    ∀ es : List E, c.faulty (cutFaults pq₀ X) (es.flatMap verifyLocs) *ᵥ ket m₀ v = ket m₀ v
  | [] => by simp [Check.faulty]
  | e :: es => by
    have hne1 : (Sum.inl (c.endpt e false) : ι ⊕ E) ≠ Sum.inr e := Sum.inl_ne_inr
    have hne2 : (Sum.inl (c.endpt e true) : ι ⊕ E) ≠ Sum.inr e := Sum.inl_ne_inr
    have e1 : (Sum.inl (c.ends e).1 : ι ⊕ E) ≠ Sum.inr e := Sum.inl_ne_inr
    have e2 : (Sum.inl (c.ends e).2 : ι ⊕ E) ≠ Sum.inr e := Sum.inl_ne_inr
    have h1 : c.faulty (cutFaults pq₀ X) (verifyLocs e) *ᵥ ket m₀ v = ket m₀ v := by
      simp only [verifyLocs, Check.faulty, cutFaults, Option.getD_none, Matrix.one_mul,
        ← Matrix.mulVec_mulVec, Check.op, Matrix.one_mulVec, Check.endpt, Bool.false_eq_true,
        ↓reduceIte]
      rw [cnot_other_ket e1, cnot_other_ket e2, Function.update_idem, Function.update_self,
        Function.update_of_ne e2, h0, zero_add, hX e]
      split_ifs with he
      · simp only [Option.getD_some]
        rw [ket_mask _ _ _ (Function.update_self _ _ _), Function.update_idem,
          Function.update_eq_self_iff.2 (h0 e).symm]
      · simp only [Option.getD_none]
        rw [ket_projZero _ _ _ (Function.update_self _ _ _)]
        exact congrArg (ket · v) (Function.update_eq_self_iff.2 (h0 e).symm)
    rw [List.flatMap_cons, Check.faulty_append, ← Matrix.mulVec_mulVec, h1,
      Check.faulty_verify pq₀ X m₀ v h0 hX es]

/-- The coupling on any basis state of the cat. -/
theorem Check.ideal_couple_ket (m₀ : ι ⊕ E → F2) (l : List ι) (v : (ι → F2) → ℂ) :
    c.ideal (l.flatMap coupleLocs) *ᵥ ket m₀ v =
      ket m₀ (l.foldl (fun w q => single q (c.U q * xpow (m₀ (Sum.inl q)) * (c.U q)ᴴ) *ᵥ w)
        v) := by
  induction l generalizing v with
  | nil => simp [Check.ideal]
  | cons q l ih =>
    have h1 : c.ideal (coupleLocs q) *ᵥ ket m₀ v =
        ket m₀ (single q (c.U q * xpow (m₀ (Sum.inl q)) * (c.U q)ᴴ) *ᵥ v) := by
      simp only [coupleLocs, Check.ideal, Check.op, Matrix.one_mul, ← Matrix.mulVec_mulVec]
      rw [single_data_ket, cnot_data_ket, single_data_ket, Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec]
      congr 2
      rw [single, single, single, single, piKron_mul, piKron_mul]
      congr 1
      funext q'
      by_cases h : q' = q
      · simp [h, Matrix.mul_assoc]
      · simp [h]
    rw [List.flatMap_cons, Check.ideal_append, ← Matrix.mulVec_mulVec, h1, ih, List.foldl_cons]

theorem projX_zero (i j : F2) : projX 0 i j = 2⁻¹ := by simp [projX]

/-- **The state after a check with a cut and its masked parities.** For the outcomes `m` with the
ancillas in `|0⟩`, the data in the state `v` are left in a multiple of `E₀ v + E₁ v`, where `E₀`
applies `U X U†` to the data qubits of the support in `S` and `E₁` to those outside `S`. -/
theorem Check.tree_cut_state (U : ι → Matrix F2 F2 ℂ) (hU : ∀ q, U q * (U q)ᴴ = 1)
    (ends : E → ι × ι) (r : ι) (gs : List (ι × ι)) (hl : (r :: gs.map Prod.snd).Nodup)
    (supp : Finset ι) (hsupp : ∀ q ∈ supp, q ∈ r :: gs.map Prod.snd) (es : List E)
    (hes : es.Nodup) (hall : ∀ e, e ∈ es)
    (hends : ∀ e, (ends e).1 ∈ r :: gs.map Prod.snd ∧ (ends e).2 ∈ r :: gs.map Prod.snd)
    (htree : IsTreeFrom {r} gs) (S : Finset ι) (pq₀ : ι × ι)
    (hS : ∀ pq ∈ gs, F2.indicator S pq.2 = F2.indicator S pq.1 + if pq = pq₀ then 1 else 0) (hr
        : r ∉ S)
    (X : Finset E)
    (hX : ∀ e, (if e ∈ X then (1 : F2) else 0) = F2.indicator S (ends e).1 + F2.indicator S
        (ends e).2)
    (v : (ι → F2) → ℂ) (m : ι ⊕ E → F2) :
    slice ((Check.tree U hU ends 0 r gs hl supp hsupp es hes hall).faulty (cutFaults pq₀ X)
      (Check.tree U hU ends 0 r gs hl supp hsupp es hes hall).circuit *ᵥ input v) m =
      (if ∀ j, (∀ q ∈ r :: gs.map Prod.snd, j ≠ Sum.inl q) → m j = 0 then
        (√2 : ℂ)⁻¹ * (2⁻¹) ^ (r :: gs.map Prod.snd).toFinset.card else 0) •
        (prodOn supp (fun q => U q * xpow (F2.indicator S q) * (U q)ᴴ) *ᵥ v +
          prodOn supp (fun q => U q * xpow (1 + F2.indicator S q) * (U q)ᴴ) *ᵥ v) := by
  set c := Check.tree U hU ends 0 r gs hl supp hsupp es hes hall with hc
  set T : Finset ι := (r :: gs.map Prod.snd).toFinset with hT
  have hprep : c.prep = .root r :: gs.map (fun pq => .grow pq.1 pq.2) := rfl
  have hmain : c.main = es.flatMap verifyLocs ++
    ((r :: gs.map Prod.snd).filter (· ∈ supp)).flatMap coupleLocs := rfl
  have hread : c.readout = (r :: gs.map Prod.snd).map .read := rfl
  -- the root
  have hroot : c.op (.root r) *ᵥ (ket 0 v : (Site ι E → F2) → ℂ) =
      (√2 : ℂ)⁻¹ • ket (valOn (E := E) S {r} 0) v +
        (√2 : ℂ)⁻¹ • ket (valOn (E := E) S {r} 1) v := by
    have hp : ∀ β, Function.update (0 : ι ⊕ E → F2) (Sum.inl r) β = valOn S {r} β := by
      intro β
      funext k
      rcases k with k | e
      · by_cases hk : k = r
        · subst hk; simp [valOn, F2.indicator, hr]
        · simp [valOn, hk]
      · simp [valOn]
    rw [Check.op, single_other_ket, hp, hp]
    simp [hadamard]
  -- the growth
  have hgrow : ∀ β, c.faulty (cutFaults pq₀ X) (gs.map fun pq => .grow pq.1 pq.2) *ᵥ
      ket (valOn (E := E) S {r} β) v = ket (valOn (E := E) S T β) v := by
    intro β
    rw [c.faulty_grow S pq₀ X β v gs {r} htree hS]
    congr 2
    rw [hT, List.toFinset_cons, Finset.insert_eq]
  -- the main part
  have hfilter : ((r :: gs.map Prod.snd).filter (· ∈ supp)).toFinset = supp := by
    ext q
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨hsupp q h, h⟩⟩
  have hmainβ : ∀ β, c.faulty (cutFaults pq₀ X) c.main *ᵥ ket (valOn (E := E) S T β) v =
      ket (valOn S T β)
          (prodOn supp (fun q => U q * xpow (β + F2.indicator S q) * (U q)ᴴ) *ᵥ v) := by
    intro β
    rw [hmain, Check.faulty_append, ← Matrix.mulVec_mulVec,
      c.faulty_verify pq₀ X _ v (fun e => rfl) (fun e => by
        have h1 : (ends e).1 ∈ T := List.mem_toFinset.2 (hends e).1
        have h2 : (ends e).2 ∈ T := List.mem_toFinset.2 (hends e).2
        change (valOn S T β) (Sum.inl (ends e).1) + (valOn S T β) (Sum.inl (ends e).2) = _
        rw [hX e]
        simp only [valOn, Sum.elim_inl, h1, h2, ↓reduceIte]
        linear_combination CharTwo.add_self_eq_zero β) es,
      Check.faulty_eq_ideal _ (fun ℓ hℓ => by
        obtain ⟨q, -, hq⟩ := List.mem_flatMap.1 hℓ
        simp only [coupleLocs, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl <;> rfl),
      c.ideal_couple_ket, prod_single_factor _ (hl.filter _), hfilter]
    have hP : prodOn supp (fun q => c.U q * xpow ((valOn (E := E) S T β) (Sum.inl q)) *
        (c.U q)ᴴ) = prodOn supp (fun q => U q * xpow (β + F2.indicator S q) * (U q)ᴴ) := by
      unfold prodOn
      refine congrArg piKron (funext fun q => ?_)
      by_cases hq : q ∈ supp
      · have : q ∈ T := List.mem_toFinset.2 (hsupp q hq)
        simp only [hq, ↓reduceIte, valOn, Sum.elim_inl, this]
        rfl
      · simp only [hq, ↓reduceIte]
    rw [hP]
  -- the readout
  have hpat : ∀ β, ∀ j, (∀ q ∈ r :: gs.map Prod.snd, j ≠ Sum.inl q) →
      (valOn S T β : ι ⊕ E → F2) j = 0 := by
    intro β j hj
    rcases j with q | e
    · have : q ∉ T := fun h => hj q (List.mem_toFinset.1 h) rfl
      simp [valOn, this]
    · rfl
  have hfin : ∀ β w, slice (c.faulty (cutFaults pq₀ X) c.readout *ᵥ
      ket (valOn (E := E) S T β) w) m =
      (if ∀ j, (∀ q ∈ r :: gs.map Prod.snd, j ≠ Sum.inl q) → m j = 0 then
        (2⁻¹ : ℂ) ^ T.card else 0) • w := by
    intro β w
    rw [Check.faulty_eq_ideal _ (fun ℓ hℓ => by
        rw [hread] at hℓ
        obtain ⟨q, -, rfl⟩ := List.mem_map.1 hℓ
        rfl), hread, c.ideal_read _ hl]
    have h1 : (∀ j, (∀ q ∈ r :: gs.map Prod.snd, j ≠ Sum.inl q) →
        m j = (valOn S T β : ι ⊕ E → F2) j) ↔
        ∀ j, (∀ q ∈ r :: gs.map Prod.snd, j ≠ Sum.inl q) → m j = 0 :=
      forall_congr' fun j => forall_congr' fun hj => by rw [hpat β j hj]
    have h2 : ∏ q ∈ T, projX (c.sign q) (m (Sum.inl q)) ((valOn S T β : ι ⊕ E → F2)
        (Sum.inl q)) = (2⁻¹ : ℂ) ^ T.card := by
      exact Finset.prod_eq_pow_card fun q _ => projX_zero _ _
    simp only [h1]
    rw [← hT, h2]
  rw [Check.circuit, Check.faulty_append, Check.faulty_append, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, hprep, Check.faulty, ← Matrix.mulVec_mulVec, input_eq_ket]
  have hr0 : (cutFaults (E := E) pq₀ X (.root r)).getD (c.op (.root r)) = c.op (.root r) := rfl
  rw [hr0, hroot]
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, hgrow, hmainβ, slice_add, slice_smul, hfin,
    zero_add]
  by_cases h : ∀ j, (∀ q ∈ r :: gs.map Prod.snd, j ≠ Sum.inl q) → m j = 0
  · simp only [eq_true h, ↓reduceIte, smul_smul, smul_add]
  · simp only [eq_false h, ↓reduceIte, zero_smul, smul_zero, add_zero]

/-- **The cut and its masked parities are `1 + |X|` faults.** -/
theorem Check.tree_cut_run (U : ι → Matrix F2 F2 ℂ) (hU : ∀ q, U q * (U q)ᴴ = 1)
    (ends : E → ι × ι) (r : ι) (gs : List (ι × ι)) (hl : (r :: gs.map Prod.snd).Nodup)
    (supp : Finset ι) (hsupp : ∀ q ∈ supp, q ∈ r :: gs.map Prod.snd) (es : List E)
    (hes : es.Nodup) (hall : ∀ e, e ∈ es) (pq₀ : ι × ι) (hpq₀ : pq₀ ∈ gs) (X : Finset E) :
    (Check.tree U hU ends 0 r gs hl supp hsupp es hes hall).Run
      (Check.tree U hU ends 0 r gs hl supp hsupp es hes hall).circuit (1 + X.card)
      ((Check.tree U hU ends 0 r gs hl supp hsupp es hes hall).faulty (cutFaults pq₀ X)
        (Check.tree U hU ends 0 r gs hl supp hsupp es hes hall).circuit) := by
  set c := Check.tree U hU ends 0 r gs hl supp hsupp es hes hall with hc
  have h := c.run_faulty (cutFaults_supported (c := c) pq₀ X) c.circuit
  convert h using 1
  have hgs : gs.Nodup := (List.nodup_cons.1 hl).2.of_map _
  have h1 : (gs.map fun pq => (Loc.grow pq.1 pq.2 : Loc ι E)).countP
      (fun ℓ => (cutFaults pq₀ X ℓ).isSome) = 1 := by
    rw [List.countP_map]
    have : (gs.countP ((fun ℓ => (cutFaults pq₀ X ℓ).isSome) ∘
        fun pq => (Loc.grow pq.1 pq.2 : Loc ι E))) = gs.count pq₀ := by
      rw [List.count]
      congr 1
      funext pq
      by_cases hp : pq = pq₀ <;> simp [cutFaults, hp]
    rw [this, List.count_eq_one_of_mem hgs hpq₀]
  have h2 : (es.flatMap (verifyLocs (ι := ι))).countP (fun ℓ => (cutFaults pq₀ X ℓ).isSome) =
      X.card := by
    have : ∀ e, (verifyLocs (ι := ι) e).countP (fun ℓ => (cutFaults pq₀ X ℓ).isSome) =
        if e ∈ X then 1 else 0 := fun e => by
      by_cases he : e ∈ X <;> simp [verifyLocs, cutFaults, he]
    have hind : ∀ l : List E, (l.flatMap (verifyLocs (ι := ι))).countP
        (fun ℓ => (cutFaults pq₀ X ℓ).isSome) = l.countP (· ∈ X) := by
      intro l
      induction l with
      | nil => rfl
      | cons e l ih =>
        rw [List.flatMap_cons, List.countP_append, ih, this, List.countP_cons]
        by_cases he : e ∈ X <;> simp [he, add_comm]
    rw [hind, List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hes.filter _)]
    congr 1
    ext e
    simp [hall e]
  have h3 : (((r :: gs.map Prod.snd).filter (· ∈ supp)).flatMap (coupleLocs (E := E))).countP
      (fun ℓ => (cutFaults pq₀ X ℓ).isSome) = 0 := by
    rw [List.countP_eq_zero]
    intro ℓ hℓ
    obtain ⟨q, -, hq⟩ := List.mem_flatMap.1 hℓ
    simp only [coupleLocs, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> simp [cutFaults]
  have h4 : ((r :: gs.map Prod.snd).map (Loc.read (E := E))).countP
      (fun ℓ => (cutFaults pq₀ X ℓ).isSome) = 0 := by
    rw [List.countP_eq_zero]
    intro ℓ hℓ
    obtain ⟨q, -, rfl⟩ := List.mem_map.1 hℓ
    simp [cutFaults]
  change 1 + X.card = ((Loc.root r :: gs.map fun pq : ι × ι => Loc.grow pq.1 pq.2) ++
    (es.flatMap verifyLocs ++ ((r :: gs.map Prod.snd).filter (· ∈ supp)).flatMap coupleLocs) ++
    (r :: gs.map Prod.snd).map Loc.read).countP (fun ℓ => (cutFaults pq₀ X ℓ).isSome)
  rw [List.countP_append, List.countP_append, List.countP_append, List.countP_cons_of_neg
    (by simp [cutFaults]), h1, h2, h3, h4]
  ring

end VerifiedCat
