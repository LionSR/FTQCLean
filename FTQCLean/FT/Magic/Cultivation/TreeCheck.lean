/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Magic.Cultivation.Ideal

/-!
# Checks whose cat grows along a tree

`VerifiedCat.Check.std` grows the cat from its root by one CNOT gate from the root to each further
cat qubit. `VerifiedCat.Check.tree` grows it along a tree: each CNOT goes from a cat qubit that is
already in the cat to a new one. This is what a layout with nearest-neighbour gates needs. Without
faults the check still measures `M` (`VerifiedCat.Check.tree_ideal`).

## Main definitions

* `VerifiedCat.IsTreeFrom`: a list of CNOT gates grows a set of qubits along a tree.
* `VerifiedCat.Check.tree`: the check.

## Main statements

* `VerifiedCat.Check.ideal_growTree`, `VerifiedCat.Check.tree_ideal`.
-/

open Matrix

namespace VerifiedCat

variable {ι E : Type*} [DecidableEq ι] [DecidableEq E]

/-- The CNOT gates `gs` grow a cat from the qubits `T` along a tree: each gate goes from a qubit
that is already in the cat to one that is not. -/
def IsTreeFrom : Finset ι → List (ι × ι) → Prop
  | _, [] => True
  | T, pq :: gs => pq.1 ∈ T ∧ pq.2 ∉ T ∧ IsTreeFrom (insert pq.2 T) gs

/-- The check of `VerifiedCat.Check.std` with the cat grown along the tree `gs` from `r`. -/
def Check.tree (U : ι → Matrix F2 F2 ℂ) (hU : ∀ q, U q * (U q)ᴴ = 1) (ends : E → ι × ι)
    (sign : ι → F2) (r : ι) (gs : List (ι × ι)) (hl : (r :: gs.map Prod.snd).Nodup)
    (supp : Finset ι) (hsupp : ∀ q ∈ supp, q ∈ r :: gs.map Prod.snd) (es : List E)
    (hes : es.Nodup) (hall : ∀ e, e ∈ es) : Check ι E :=
  { Check.std U hU ends sign r (gs.map Prod.snd) hl supp hsupp es hes hall with
    prep := .root r :: gs.map fun pq => .grow pq.1 pq.2
    prep_mem := by
      intro ℓ hℓ
      simp only [List.mem_cons, List.mem_map] at hℓ
      rcases hℓ with rfl | ⟨pq, _, rfl⟩ <;> simp }

variable [Fintype ι] [Fintype E] (c : Check ι E)

/-- The growth of the cat along a tree. -/
theorem Check.ideal_growTree (v : (ι → F2) → ℂ) (β : F2) :
    ∀ (gs : List (ι × ι)) (T : Finset ι), IsTreeFrom T gs →
      c.ideal (gs.map fun pq => .grow pq.1 pq.2) *ᵥ ket (pat T β) v =
        ket (pat (T ∪ (gs.map Prod.snd).toFinset) β) v
  | [], T, _ => by simp [Check.ideal]
  | pq :: gs, T, ⟨hp, hq, ht⟩ => by
    have hpq : pq.1 ≠ pq.2 := by rintro h; exact hq (h ▸ hp)
    have h1 : c.op (.grow pq.1 pq.2) *ᵥ ket (pat T β) v = ket (pat (insert pq.2 T) β) v := by
      rw [Check.op, cnot_other_ket (by simpa using hpq)]
      congr 1
      funext k
      rcases k with k | e
      · by_cases hk : k = pq.2
        · subst hk; simp [pat, hq, hp]
        · simp [pat, hk]
      · simp [pat]
    rw [List.map_cons, Check.ideal, ← Matrix.mulVec_mulVec, h1,
      Check.ideal_growTree v β gs (insert pq.2 T) ht]
    congr 2
    ext k
    simp only [Finset.mem_union, Finset.mem_insert, List.map_cons, List.toFinset_cons]
    tauto

/-- **The check with a tree without faults measures `M`.** For the outcomes `m` of the readout, with
the ancillas in `|0⟩`, the data in the state `v` are left in a nonzero multiple of `v ± M v`, with
the sign `(-1)^{∑ sign}`. (The values `m` are those of the cat qubits after their projection onto
`|±⟩`; they enter only through the prefactor.) -/
theorem Check.tree_ideal (U : ι → Matrix F2 F2 ℂ) (hU : ∀ q, U q * (U q)ᴴ = 1) (ends : E → ι × ι)
    (sign : ι → F2) (r : ι) (gs : List (ι × ι)) (hl : (r :: gs.map Prod.snd).Nodup)
    (supp : Finset ι) (hsupp : ∀ q ∈ supp, q ∈ r :: gs.map Prod.snd) (es : List E)
    (hes : es.Nodup) (hall : ∀ e, e ∈ es)
    (hends : ∀ e, (ends e).1 ∈ r :: gs.map Prod.snd ∧ (ends e).2 ∈ r :: gs.map Prod.snd)
    (htree : IsTreeFrom {r} gs) :
    ∃ a : (ι ⊕ E → F2) → ℂ,
      (∀ m, (∀ j, (∀ q ∈ r :: gs.map Prod.snd, j ≠ Sum.inl q) → m j = 0) → a m ≠ 0) ∧
      ∀ v m, slice ((Check.tree U hU ends sign r gs hl supp hsupp es hes hall).ideal
        (Check.tree U hU ends sign r gs hl supp hsupp es hes hall).circuit *ᵥ input v) m =
        (if ∀ j, (∀ q ∈ r :: gs.map Prod.snd, j ≠ Sum.inl q) → m j = 0 then a m else 0) •
          (v + (∏ q ∈ (r :: gs.map Prod.snd).toFinset, if sign q = 0 then (1 : ℂ) else -1) •
            ((Check.tree U hU ends sign r gs hl supp hsupp es hes hall).measured *ᵥ v)) := by
  set c := Check.tree U hU ends sign r gs hl supp hsupp es hes hall with hc
  set T : Finset ι := (r :: gs.map Prod.snd).toFinset with hT
  have hprep : c.prep = .root r :: gs.map (fun pq => .grow pq.1 pq.2) := rfl
  have hmain : c.main = es.flatMap verifyLocs ++
    ((r :: gs.map Prod.snd).filter (· ∈ supp)).flatMap coupleLocs := rfl
  have hread : c.readout = (r :: gs.map Prod.snd).map .read := rfl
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
  have hgrow : ∀ β, c.ideal (gs.map fun pq => .grow pq.1 pq.2) *ᵥ ket (pat {r} β) v =
      ket (pat T β) v := by
    intro β
    rw [c.ideal_growTree v β gs {r} htree]
    congr 2
    rw [hT, List.toFinset_cons, Finset.insert_eq]
  -- the coupling
  have hfilter : ((r :: gs.map Prod.snd).filter (· ∈ supp)).toFinset = supp := by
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
  have hpat : ∀ β, ∀ j, (∀ q ∈ r :: gs.map Prod.snd, j ≠ Sum.inl q) →
      (pat T β : ι ⊕ E → F2) j = 0 := by
    intro β j hj
    rcases j with q | e
    · have : q ∉ T := fun h => hj q (List.mem_toFinset.1 h) rfl
      simp [pat, this]
    · rfl
  -- the readout
  have hfin : ∀ β w, slice (c.ideal c.readout *ᵥ ket (pat T β) w) m =
      (if ∀ j, (∀ q ∈ r :: gs.map Prod.snd, j ≠ Sum.inl q) → m j = 0 then
        ∏ q ∈ T, projX (sign q) (m (Sum.inl q)) β else 0) • w := by
    intro β w
    rw [hread, c.ideal_read _ hl]
    have h1 : (∀ j, (∀ q ∈ r :: gs.map Prod.snd, j ≠ Sum.inl q) → m j = (pat T β : ι ⊕ E → F2) j) ↔
        ∀ j, (∀ q ∈ r :: gs.map Prod.snd, j ≠ Sum.inl q) → m j = 0 :=
      forall_congr' fun j => forall_congr' fun hj => by rw [hpat β j hj]
    have h2 : ∏ q ∈ T, projX (c.sign q) (m (Sum.inl q)) ((pat T β : ι ⊕ E → F2) (Sum.inl q)) =
        ∏ q ∈ T, projX (sign q) (m (Sum.inl q)) β :=
      Finset.prod_congr rfl fun q hq => by simp [pat, hq, hc, Check.tree, Check.std]
    simp only [h1]
    rw [← h2]
  rw [Check.circuit, Check.ideal_append, Check.ideal_append, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, hprep, Check.ideal, ← Matrix.mulVec_mulVec, input_eq_ket, hroot]
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, hgrow, hcoup, hM0, hM1, Matrix.one_mulVec,
    slice_add, slice_smul, hfin]
  by_cases h : ∀ j, (∀ q ∈ r :: gs.map Prod.snd, j ≠ Sum.inl q) → m j = 0
  · simp only [eq_true h, ↓reduceIte, hproj1, Finset.prod_mul_distrib, smul_add, smul_smul]
    congr 2
    ring
  · simp only [eq_false h, ↓reduceIte, zero_smul, smul_zero, add_zero]

/-- The check without faults, with its prefactor. -/
theorem Check.tree_ideal_eq (U : ι → Matrix F2 F2 ℂ) (hU : ∀ q, U q * (U q)ᴴ = 1) (ends : E → ι × ι)
    (sign : ι → F2) (r : ι) (gs : List (ι × ι)) (hl : (r :: gs.map Prod.snd).Nodup)
    (supp : Finset ι) (hsupp : ∀ q ∈ supp, q ∈ r :: gs.map Prod.snd) (es : List E)
    (hes : es.Nodup) (hall : ∀ e, e ∈ es)
    (hends : ∀ e, (ends e).1 ∈ r :: gs.map Prod.snd ∧ (ends e).2 ∈ r :: gs.map Prod.snd)
    (htree : IsTreeFrom {r} gs) :
    ∀ v m, slice ((Check.tree U hU ends sign r gs hl supp hsupp es hes hall).ideal
        (Check.tree U hU ends sign r gs hl supp hsupp es hes hall).circuit *ᵥ input v) m =
        (if ∀ j, (∀ q ∈ r :: gs.map Prod.snd, j ≠ Sum.inl q) → m j = 0 then
          (√2 : ℂ)⁻¹ * ∏ q ∈ (r :: gs.map Prod.snd).toFinset, projX (sign q) (m (Sum.inl q)) 0
          else 0) •
          (v + (∏ q ∈ (r :: gs.map Prod.snd).toFinset, if sign q = 0 then (1 : ℂ) else -1) •
            ((Check.tree U hU ends sign r gs hl supp hsupp es hes hall).measured *ᵥ v)) := by
  set c := Check.tree U hU ends sign r gs hl supp hsupp es hes hall with hc
  set T : Finset ι := (r :: gs.map Prod.snd).toFinset with hT
  have hprep : c.prep = .root r :: gs.map (fun pq => .grow pq.1 pq.2) := rfl
  have hmain : c.main = es.flatMap verifyLocs ++
    ((r :: gs.map Prod.snd).filter (· ∈ supp)).flatMap coupleLocs := rfl
  have hread : c.readout = (r :: gs.map Prod.snd).map .read := rfl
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
  intro v m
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
  have hgrow : ∀ β, c.ideal (gs.map fun pq => .grow pq.1 pq.2) *ᵥ ket (pat {r} β) v =
      ket (pat T β) v := by
    intro β
    rw [c.ideal_growTree v β gs {r} htree]
    congr 2
    rw [hT, List.toFinset_cons, Finset.insert_eq]
  -- the coupling
  have hfilter : ((r :: gs.map Prod.snd).filter (· ∈ supp)).toFinset = supp := by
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
  have hpat : ∀ β, ∀ j, (∀ q ∈ r :: gs.map Prod.snd, j ≠ Sum.inl q) →
      (pat T β : ι ⊕ E → F2) j = 0 := by
    intro β j hj
    rcases j with q | e
    · have : q ∉ T := fun h => hj q (List.mem_toFinset.1 h) rfl
      simp [pat, this]
    · rfl
  -- the readout
  have hfin : ∀ β w, slice (c.ideal c.readout *ᵥ ket (pat T β) w) m =
      (if ∀ j, (∀ q ∈ r :: gs.map Prod.snd, j ≠ Sum.inl q) → m j = 0 then
        ∏ q ∈ T, projX (sign q) (m (Sum.inl q)) β else 0) • w := by
    intro β w
    rw [hread, c.ideal_read _ hl]
    have h1 : (∀ j, (∀ q ∈ r :: gs.map Prod.snd, j ≠ Sum.inl q) → m j = (pat T β : ι ⊕ E → F2) j) ↔
        ∀ j, (∀ q ∈ r :: gs.map Prod.snd, j ≠ Sum.inl q) → m j = 0 :=
      forall_congr' fun j => forall_congr' fun hj => by rw [hpat β j hj]
    have h2 : ∏ q ∈ T, projX (c.sign q) (m (Sum.inl q)) ((pat T β : ι ⊕ E → F2) (Sum.inl q)) =
        ∏ q ∈ T, projX (sign q) (m (Sum.inl q)) β :=
      Finset.prod_congr rfl fun q hq => by simp [pat, hq, hc, Check.tree, Check.std]
    simp only [h1]
    rw [← h2]
  rw [Check.circuit, Check.ideal_append, Check.ideal_append, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, hprep, Check.ideal, ← Matrix.mulVec_mulVec, input_eq_ket, hroot]
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, hgrow, hcoup, hM0, hM1, Matrix.one_mulVec,
    slice_add, slice_smul, hfin]
  by_cases h : ∀ j, (∀ q ∈ r :: gs.map Prod.snd, j ≠ Sum.inl q) → m j = 0
  · simp only [eq_true h, ↓reduceIte, hproj1, Finset.prod_mul_distrib, smul_add, smul_smul]
    congr 2
    ring
  · simp only [eq_false h, ↓reduceIte, zero_smul, smul_zero, add_zero]

end VerifiedCat
