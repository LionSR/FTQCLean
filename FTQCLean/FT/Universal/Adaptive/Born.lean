/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Universal.Adaptive.Circ

/-!
# The Born rule of the circuit of an adaptive word

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Definition 10.1 (item 5),
Theorem 10.4 (L8775) and Sections 13.2 and 14.7 (`T` by injection of a magic state).

The ideal outcome distribution of the consumer of an adaptive word, on perfect magic states on
its magic qubits and `|0⟩` elsewhere, is the outcome law of the word on the branches of its
records (`CRec.awLaw`). As for plain words (`MagicRealize.adaptLaw_circ`), a branch of the
circuit maps the product input to the product of the amplitude factors of the gadgets times
the register vector of the word on the outcomes of its measurement letters (`CRec.wvec`), the
ancillas left in product states. On the side of the word, the branch of the records `ρ` is the
register vector of the outcomes `u` whose records are `ρ`; there is at most one such `u` when
every slot is written once.

## Main definitions

* `CRec.ALetter.act`, `CRec.wvec`: the register vector of a word on given outcomes.
* `CRec.ALetter.cf`, `CRec.ALetter.gk`: amplitude factors and Kraus operators of the gadgets.

## Main statements

* `CRec.adaptLaw_acircR`: the Born rule of the circuit of an adaptive word.
* `CRec.adaptLaw_accirc`: the ideal law of the consumer on perfect magic states.
-/

open Matrix Finset

namespace CRec

open CSSTower HTower STower ATower MTower MInj DistillTower MagicRealize CDist
  HilbertMB.MemTower.FProg

variable {ι R : Type} {k : ℕ}

/-- **The `Z` measurement of a register qubit on a product state** projects the register
vector. -/
theorem measZ_inl_mulVec_pst [Fintype ι] [DecidableEq ι] {α : Type} [Fintype α]
    [DecidableEq α] (q : ι) (y : F2) (φ : (ι → F2) → ℂ) (ν : α → F2 → ℂ) :
    Pauli.measProj (Pauli.Z (Sum.inl q : ι ⊕ α)) y *ᵥ pst φ ν =
      pst (fun x => if x q = y then φ x else 0) ν := by
  funext s
  rw [measZ_mulVec]
  simp only [MagicRealize.pst]
  split_ifs <;> simp

/-- **The phase gate on a register qubit** acts on the register only. -/
theorem sgate_inl [Fintype ι] [DecidableEq ι] {α : Type} [Fintype α] [DecidableEq α] (d : Bool)
    (q : ι) : sgate d (Sum.inl q : ι ⊕ α) = liftR (sgate d q) := by
  rw [sgate_eq, sgate_eq, onSite_inl]

namespace ALetter

variable [Fintype ι] [DecidableEq ι]

/-- **A letter on the register vector**, with the records `ρ` before it and the outcome `b` of a
measurement: a gate acts by its matrix; a measurement projects on the outcome `b`; a
controlled phase gate is `S` when `f ρ` is true. -/
noncomputable def act (ρ : R → F2) (b : Bool) : ALetter ι R → ((ι → F2) → ℂ) → (ι → F2) → ℂ
  | gate a, φ => a.mat *ᵥ φ
  | meas q _, φ => fun x => if x q = F2.ofBool b then φ x else 0
  | sc q f, φ => (if f ρ then STower.sgate false q else 1) *ᵥ φ

/-- The amplitude factor of the location `j` of the gadget of a letter with the outcome bit `a`:
that of a gate; `1` at a measurement; otherwise `1` for the outcome `0` and `0` for `1`. -/
noncomputable def cf (j : Fin 3) (a : Bool) : ALetter ι R → ℂ
  | gate G => G.cf j a
  | meas _ _ => if j == 0 then 1 else if a then 0 else 1
  | sc _ _ => if a then 0 else 1

/-- The Kraus operator of the location `j` of the gadget of a letter with the ancilla `i`, the
outcome bit `a`, the recorded outcome `b` of an injection and the records `ρ` before the
letter. -/
noncomputable def gk {α : Type} [Fintype α] [DecidableEq α] (G : ALetter ι R) (i : α) (b : Bool)
    (ρ : R → F2) (j : Fin 3) (a : Bool) : Matrix (ι ⊕ α → F2) (ι ⊕ α → F2) ℂ :=
  skraus false (G.isHad && j == 0) (G.flag j b ρ) (j == 2 && G.isTdg) (G.ops i j) 0 a

/-- **The gadget of a letter on a product state**: its three Kraus operators with the outcome
bits `a` (and the recorded outcome `b = a 1` of an injection) map `φ ⊗ ν`, the ancilla `i` in the
magic state for an injection, to `∏ⱼ cf (a j) • (G φ) ⊗ ν'`, `G` acting with the records `ρ` and
the outcome `a 0` of a measurement. -/
theorem gadget {α : Type} [Fintype α] [DecidableEq α] (G : ALetter ι R) (i : α) (b : Bool)
    (ρ : R → F2) (a : Fin 3 → Bool) (hb : G.shape.isT → b = a 1) (φ : (ι → F2) → ℂ)
    (ν : α → F2 → ℂ) (hν : G.shape.isT → ν i = magA) :
    G.gk i b ρ 2 (a 2) *ᵥ (G.gk i b ρ 1 (a 1) *ᵥ (G.gk i b ρ 0 (a 0) *ᵥ pst φ ν)) =
      (∏ j, G.cf j (a j)) • pst (G.act ρ (a 0) φ) (G.shape.upd i (a 1) ν) := by
  cases G with
  | gate G => exact RGate.gadget G i b a hb φ ν hν
  | meas q s =>
    rw [Fin.prod_univ_three]
    simp only [gk, ops, cf, isHad, isTdg, flag, act, shape, RGate.upd, RGate.isT]
    generalize a 0 = a0
    generalize a 1 = a1
    generalize a 2 = a2
    cases a1 <;> cases a2 <;>
      simp [skraus_wait, skraus_meas, measZ_inl_mulVec_pst, -Matrix.mulVec_mulVec]
  | sc q f =>
    rw [Fin.prod_univ_three]
    simp only [gk, ops, cf, isHad, isTdg, flag, act, shape, RGate.upd, RGate.isT]
    generalize a 0 = a0
    generalize a 1 = a1
    generalize a 2 = a2
    cases a0 <;> cases a1 <;> cases a2 <;> cases f ρ <;>
      simp [skraus_wait, sgate_inl, liftR_mulVec_pst, -Matrix.mulVec_mulVec]

end ALetter

variable [Fintype ι] [DecidableEq ι] [DecidableEq R]

/-- **The register vector of an adaptive word on the outcomes `u`** of its measurements: the
letters act in order on `ψ`, the letter `i` with the records written before it and the outcome
`u i`. -/
noncomputable def wvec (g : Fin k → ALetter ι R) (u : Fin k → Bool) (ψ : (ι → F2) → ℂ) :
    (ι → F2) → ℂ :=
  (List.finRange k).foldl (fun φ i => (g i).act (recU g i u) (u i) φ) ψ

/-- The Kraus operator of the branch `m` of the circuit of an adaptive word with the flags
chosen on the record `r`. -/
noncomputable def KA (g : Fin k → ALetter ι R) (r m : Fin k × Fin 3 ⊕ ι → Bool) :
    Matrix (ι ⊕ Fin k → F2) (ι ⊕ Fin k → F2) ℂ :=
  skprod (fun _ => false) (hadA g) (phA g r) (dgA g) 0 (progA g ++ progM) m

omit [Fintype ι] [DecidableEq ι] in
/-- **The records depend only on the outcomes of the measurement letters.** -/
theorem recU_congr (g : Fin k → ALetter ι R) (i : Fin k) {u u' : Fin k → Bool}
    (h : ∀ j, (g j).isMeas = true → u j = u' j) : recU g i u = recU g i u' := by
  funext s
  simp only [recU]
  congr 1
  refine decide_eq_decide.mpr (exists_congr fun j => and_congr_right fun _ =>
    and_congr_right fun hs => ?_)
  rw [h j (by cases hg : g j <;> simp_all [ALetter.slot, ALetter.isMeas])]

/-- The gadgets of an adaptive word along its locations, letter by letter. -/
theorem foldl_progA (g : Fin k → ALetter ι R) (r m : Fin k × Fin 3 ⊕ ι → Bool)
    (v : (ι ⊕ Fin k → F2) → ℂ) :
    (progA g).foldl (fun v x => skraus ((fun _ => false) x.1) (hadA g x.1) (phA g r x.1)
      (dgA g x.1) x.2 ((0 : Fin k × Fin 3 ⊕ ι → Fault) x.1) (m x.1) *ᵥ v) v =
      (List.finRange k).foldl (fun v i =>
        (g i).gk i (r (.inl (i, 1))) (recA g i r) 2 (m (.inl (i, 2))) *ᵥ
          ((g i).gk i (r (.inl (i, 1))) (recA g i r) 1 (m (.inl (i, 1))) *ᵥ
            ((g i).gk i (r (.inl (i, 1))) (recA g i r) 0 (m (.inl (i, 0))) *ᵥ v))) v := by
  rw [progA, show (List.finRange k ×ˢ List.finRange 3) = (List.finRange k).flatMap
    (fun a => (List.finRange 3).map (Prod.mk a)) from rfl, List.map_flatMap, List.foldl_flatMap]
  congr 1

/-- The final `Z` measurements of the register in the circuit of an adaptive word. -/
theorem foldl_progMA (g : Fin k → ALetter ι R) (r m : Fin k × Fin 3 ⊕ ι → Bool)
    (v : (ι ⊕ Fin k → F2) → ℂ) :
    (progM (k := k)).foldl (fun v x => skraus ((fun _ => false) x.1) (hadA g x.1)
      (phA g r x.1) (dgA g x.1) x.2 ((0 : Fin k × Fin 3 ⊕ ι → Fault) x.1) (m x.1) *ᵥ v) v =
      fun s => if ∀ q, s (.inl q) = F2.ofBool (m (.inr q)) then v s else 0 := by
  have h := foldl_progM (sh g) r m (Finset.univ : Finset ι).toList v
  simp only [Finset.mem_toList, Finset.mem_univ, forall_const] at h
  rw [← h]
  refine List.foldl_ext _ _ _ fun v x hx => ?_
  obtain ⟨q, -, rfl⟩ := List.mem_map.mp hx
  rfl

/-- **The gadgets of an adaptive word on a product state, in order**: along a list `l` of
distinct letters whose injection ancillas are in the magic state, the gadgets with the outcome
bits `m`, the flags chosen on a record `r` agreeing with `m` on the measurements, map `c • φ ⊗ ν`
to the product of the amplitude factors times the letters applied to `φ`, tensored with `ν'`. -/
theorem foldl_gadgetsA (g : Fin k → ALetter ι R) (r m : Fin k × Fin 3 ⊕ ι → Bool)
    (hr : ∀ i, ((sh g i).isT = true → r (.inl (i, 1)) = m (.inl (i, 1))) ∧
      ((g i).isMeas = true → r (.inl (i, 0)) = m (.inl (i, 0)))) :
    ∀ (l : List (Fin k)) (c : ℂ) (φ : (ι → F2) → ℂ) (ν : Fin k → F2 → ℂ), l.Nodup →
      (∀ i ∈ l, (sh g i).isT → ν i = magA) →
      l.foldl (fun v i => (g i).gk i (r (.inl (i, 1))) (recA g i r) 2 (m (.inl (i, 2))) *ᵥ
        ((g i).gk i (r (.inl (i, 1))) (recA g i r) 1 (m (.inl (i, 1))) *ᵥ
          ((g i).gk i (r (.inl (i, 1))) (recA g i r) 0 (m (.inl (i, 0))) *ᵥ v)))
          (c • pst φ ν) =
      (c * (l.map fun i => ∏ j, (g i).cf j (m (.inl (i, j)))).prod) •
        pst (l.foldl (fun φ i => (g i).act (recU g i fun j => m (.inl (j, 0)))
          (m (.inl (i, 0))) φ) φ)
          (l.foldl (fun ν i => (sh g i).upd i (m (.inl (i, 1))) ν) ν)
  | [], c, φ, ν, _, _ => by simp
  | i :: l, c, φ, ν, hn, hν => by
    rw [List.nodup_cons] at hn
    have hrec : recA g i r = recU g i fun j => m (.inl (j, 0)) :=
      recU_congr g i fun j hj => (hr j).2 hj
    rw [List.foldl_cons, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul,
      ALetter.gadget (g i) i (r (.inl (i, 1))) (recA g i r) (fun j => m (.inl (i, j)))
        (hr i).1 φ ν (hν i List.mem_cons_self), smul_smul, hrec,
      foldl_gadgetsA g r m hr l _ _ _ hn.2]
    · rw [List.map_cons, List.prod_cons, mul_assoc]
      rfl
    · intro i' hi' hT
      have hne : i' ≠ i := fun e => hn.1 (e ▸ hi')
      simp only [RGate.upd]
      split_ifs
      · rw [Function.update_of_ne hne]
        exact hν i' (List.mem_cons_of_mem _ hi') hT
      · exact hν i' (List.mem_cons_of_mem _ hi') hT

/-- **The final state of a branch**: the branch `m` of the circuit of an adaptive word, its flags
chosen on a record `r` agreeing with `m` on the measurements of the injections and of the
measurement letters, maps the input `|0…0⟩ ⊗ |A⟩…` to the projection on the register record
of `m` of the product of the amplitude factors times the register vector of the word on the
outcomes of its measurement letters, the ancillas in product states. -/
theorem KA_mulVec_psi0 (g : Fin k → ALetter ι R) (r m : Fin k × Fin 3 ⊕ ι → Bool)
    (hr : ∀ i, ((sh g i).isT = true → r (.inl (i, 1)) = m (.inl (i, 1))) ∧
      ((g i).isMeas = true → r (.inl (i, 0)) = m (.inl (i, 0)))) :
    KA g r m *ᵥ psi0 (sh g) (Pi.single 0 1) = fun s => if ∀ q, s (.inl q)
      = F2.ofBool (m (.inr q)) then
      ((∏ p : Fin k × Fin 3, (g p.1).cf p.2 (m (.inl p))) •
        pst (wvec g (fun i => m (.inl (i, 0))) (Pi.single 0 1))
          ((List.finRange k).foldl (fun ν i => (sh g i).upd i (m (.inl (i, 1))) ν)
            (nu0 (sh g)))) s
      else 0 := by
  rw [KA, skprod_mulVec, List.foldl_append, foldl_progA, psi0,
    ← one_smul ℂ (pst (Pi.single 0 1) (nu0 (sh g))),
    foldl_gadgetsA g r m hr (List.finRange k) 1 (Pi.single 0 1) (nu0 (sh g)) (List.nodup_finRange k)
      (fun i _ hT => by simp [nu0, hT]), foldl_progMA]
  funext s
  rw [one_mul, Fintype.prod_prod_type, Fin.prod_univ_def]
  rfl

omit [Fintype ι] [DecidableEq ι] [DecidableEq R] in
/-- **A sum over the outcomes of a word, split at the letter `i`**: the outcomes with `u i = 0`,
each paired with the outcome that differs from it at `i` only. -/
theorem sum_split_update {M : Type} [AddCommMonoid M] (i : Fin k) (F : (Fin k → Bool) → M) :
    ∑ u, F u = ∑ u, if u i = false then F u + F (Function.update u i true) else 0 := by
  have e : ∀ u : Fin k → Bool,
      F u = (if u i = false then F u else 0) + (if u i = true then F u else 0) := by
    intro u
    cases u i <;> simp
  have inv : Function.Involutive fun u : Fin k → Bool => Function.update u i (!u i) := by
    intro u
    funext j
    by_cases hj : j = i
    · subst hj
      simp
    · simp [Function.update_of_ne hj]
  rw [Finset.sum_congr rfl fun u _ => e u, Finset.sum_add_distrib,
    ← Equiv.sum_comp (Function.Involutive.toPerm _ inv)
      (fun u => if u i = true then F u else 0), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [Function.Involutive.coe_toPerm, Function.update_self]
  cases hu : u i <;> simp

omit [Fintype ι] [DecidableEq ι] in
/-- **A measurement letter writes its slot**: when every slot is written once, changing the
outcome of the letter writing `s` changes the final records at `s` only. -/
theorem recAllU_update (g : Fin k → ALetter ι R) (hg : SlotsInj g) {i : Fin k} {s : R}
    (hs : (g i).slot = some s) (u : Fin k → Bool) (b : Bool) :
    recAllU g (Function.update u i b) = Function.update (recAllU g u) s (F2.ofBool b) := by
  funext s'
  by_cases hs' : s' = s
  · subst hs'
    rw [Function.update_self]
    simp only [recAllU]
    congr 1
    have h : (∃ j, (g j).slot = some s' ∧ Function.update u i b j = true) ↔ b = true := by
      constructor
      · rintro ⟨j, hj, hb⟩
        obtain rfl := hg j i s' hj hs
        simpa using hb
      · intro hb
        exact ⟨i, hs, by simp [hb]⟩
    simp [h]
  · rw [Function.update_of_ne hs']
    simp only [recAllU]
    congr 1
    refine decide_eq_decide.mpr (exists_congr fun j => and_congr_right fun hj => ?_)
    have hji : j ≠ i := by
      rintro rfl
      rw [hs] at hj
      exact hs' (Option.some_injective _ hj).symm
    rw [Function.update_of_ne hji]

omit [Fintype ι] [DecidableEq ι] in
/-- **The records before a letter are the final records** when no later letter has the outcome
`1`. -/
theorem recU_eq_recAllU (g : Fin k → ALetter ι R) (i : Fin k) {u : Fin k → Bool}
    (h : ∀ j, i ≤ j → u j = false) : recU g i u = recAllU g u := by
  funext s
  simp only [recU, recAllU]
  congr 1
  refine decide_eq_decide.mpr ⟨fun ⟨j, _, hj⟩ => ⟨j, hj⟩, fun ⟨j, hs, hj⟩ => ⟨j, ?_, hs, hj⟩⟩
  by_contra hji
  rw [h j (not_lt.mp hji)] at hj
  exact Bool.false_ne_true hj

/-- **The register vector of a prefix of a word depends only on the outcomes of its letters.** -/
theorem foldl_take_act_congr (g : Fin k → ALetter ι R) (n : ℕ)
    {u u' : Fin k → Bool} (h : ∀ j : Fin k, j.val < n → u j = u' j) (ψ : (ι → F2) → ℂ) :
    ((List.finRange k).take n).foldl (fun φ i => (g i).act (recU g i u) (u i) φ) ψ =
      ((List.finRange k).take n).foldl (fun φ i => (g i).act (recU g i u') (u' i) φ) ψ := by
  refine List.foldl_ext _ _ _ fun φ j hj => ?_
  have hjn : j.val < n := by
    obtain ⟨m, hm, rfl⟩ := List.mem_take_iff_getElem.mp hj
    simp only [List.getElem_finRange, Fin.val_cast]
    exact lt_of_lt_of_le hm (min_le_left _ _)
  have hrec : recU g j u = recU g j u' := by
    funext s
    simp only [recU]
    congr 1
    refine decide_eq_decide.mpr (exists_congr fun j' => and_congr_right fun hj' => ?_)
    rw [h j' (lt_trans (Fin.lt_def.mp hj') hjn)]
  rw [hrec, h j hjn]

variable [Fintype R] in
/-- **The branches after the first `n` letters of an adaptive word**: on the branch of the
records `ρ`, the sum of the register vectors of the prefix over the outcomes `u` of its
measurement letters whose records are `ρ`, every slot being written once. -/
theorem brRun_take (g : Fin k → ALetter ι R) (hg : SlotsInj g) :
    ∀ n, n ≤ k → brRun (((List.finRange k).take n).map fun i => (g i).toB) = fun ρ =>
      ∑ u : Fin k → Bool, if (∀ j : Fin k, (n ≤ j.val ∨ (g j).isMeas = false) → u j = false) ∧
        recAllU g u = ρ then
        ((List.finRange k).take n).foldl (fun φ i => (g i).act (recU g i u) (u i) φ) (Pi.single 0 1)
      else 0
  | 0, _ => by
    funext ρ
    rw [Finset.sum_eq_single (fun _ => false)]
    · have h0 : recAllU g (fun _ => false) = 0 := by
        funext s
        simp [recAllU, F2.ofBool]
      funext x
      simp only [List.take_zero, List.map_nil, List.foldl_nil, h0]
      by_cases hρ : ρ = 0
      · subst hρ
        simp [brRun, Pi.single_apply]
      · simp [brRun, hρ, Ne.symm hρ]
    · intro u _ hu
      refine ite_eq_right ?_
      rintro ⟨h, -⟩
      exact hu (funext fun j => h j (Or.inl (Nat.zero_le _)))
    · simp
  | n + 1, hn => by
    have hnk : n < k := hn
    have htake : (List.finRange k).take (n + 1) = (List.finRange k).take n ++ [⟨n, hnk⟩] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by simpa using hnk)]
      simp
    rw [htake, List.map_append, List.map_singleton, brRun_append_singleton,
      brRun_take g hg n hnk.le]
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hCnm : (g ⟨n, hnk⟩).isMeas = false → ∀ u : Fin k → Bool,
        ((∀ j : Fin k, (n + 1 ≤ j.val ∨ (g j).isMeas = false) → u j = false) ↔
          (∀ j : Fin k, (n ≤ j.val ∨ (g j).isMeas = false) → u j = false)) := by
      intro hm u
      refine ⟨fun h j hj => ?_, fun h j hj => h j (hj.imp_left fun hj => by omega)⟩
      by_cases hjn : j = ⟨n, hnk⟩
      · subst hjn
        exact h _ (Or.inr hm)
      · refine h j (hj.imp_left fun hj => ?_)
        have : j.val ≠ n := fun e => hjn (Fin.ext e)
        omega
    cases hgi : g ⟨n, hnk⟩ with
    | gate G =>
      have hm : (g ⟨n, hnk⟩).isMeas = false := by rw [hgi]; rfl
      funext ρ
      simp only [bStep, ALetter.toB, ALetter.act.eq_1]
      rw [Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      simp only [hCnm hm u]
      split_ifs <;> simp
    | sc q f =>
      have hm : (g ⟨n, hnk⟩).isMeas = false := by rw [hgi]; rfl
      funext ρ
      simp only [bStep, ALetter.toB, ALetter.act.eq_3]
      rw [Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      simp only [hCnm hm u]
      by_cases h : (∀ j : Fin k, (n ≤ j.val ∨ (g j).isMeas = false) → u j = false) ∧
          recAllU g u = ρ
      · rw [ite_eq_left h, ite_eq_left h, recU_eq_recAllU g _ (fun j hj => h.1 j (Or.inl hj)), h.2]
      · rw [ite_eq_right h, ite_eq_right h, Matrix.mulVec_zero]
    | meas q s =>
      have hs : (g ⟨n, hnk⟩).slot = some s := by rw [hgi]; rfl
      funext ρ x
      simp only [bStep, ALetter.toB, ALetter.act.eq_2, Finset.sum_apply]
      conv_rhs => rw [sum_split_update ⟨n, hnk⟩]
      rw [Finset.ite_sum_zero]
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases hui : u ⟨n, hnk⟩ = false
      swap
      · have h : ¬ (∀ j : Fin k, (n ≤ j.val ∨ (g j).isMeas = false) → u j = false) :=
          fun h => hui (h _ (Or.inl le_rfl))
        simp [hui, h]
      have hC0 : (∀ j : Fin k, (n + 1 ≤ j.val ∨ (g j).isMeas = false) → u j = false) ↔
          (∀ j : Fin k, (n ≤ j.val ∨ (g j).isMeas = false) → u j = false) := by
        refine ⟨fun h j hj => ?_, fun h j hj => h j (hj.imp_left fun hj => by omega)⟩
        by_cases hjn : j = ⟨n, hnk⟩
        · rw [hjn]
          exact hui
        · refine h j (hj.imp_left fun hj => ?_)
          have : j.val ≠ n := fun e => hjn (Fin.ext e)
          omega
      have hC1 : (∀ j : Fin k, (n + 1 ≤ j.val ∨ (g j).isMeas = false) →
          Function.update u ⟨n, hnk⟩ true j = false) ↔
          (∀ j : Fin k, (n ≤ j.val ∨ (g j).isMeas = false) → u j = false) := by
        refine ⟨fun h j hj => ?_, fun h j hj => ?_⟩
        · by_cases hjn : j = ⟨n, hnk⟩
          · rw [hjn]
            exact hui
          · have := h j (hj.imp_left fun hj => by
              have : j.val ≠ n := fun e => hjn (Fin.ext e)
              omega)
            rwa [Function.update_of_ne hjn] at this
        · by_cases hjn : j = ⟨n, hnk⟩
          · subst hjn
            rw [hgi] at hj
            simp [ALetter.isMeas] at hj
          · rw [Function.update_of_ne hjn]
            exact h j (hj.imp_left fun hj => by omega)
      have hW : ((List.finRange k).take n).foldl (fun φ i => (g i).act
            (recU g i (Function.update u ⟨n, hnk⟩ true))
            (Function.update u ⟨n, hnk⟩ true i) φ) (Pi.single 0 1) =
          ((List.finRange k).take n).foldl (fun φ i => (g i).act (recU g i u) (u i) φ)
            (Pi.single 0 1) :=
        foldl_take_act_congr g n (fun j hj => Function.update_of_ne
          (fun e => by rw [e] at hj; exact lt_irrefl _ hj) _ _) (Pi.single 0 1)
      have hrec1 := recAllU_update g hg hs u true
      have hrec0 : recAllU g u s = 0 := by
        have h := recAllU_update g hg hs u false
        rw [← hui, Function.update_eq_self] at h
        rw [h, Function.update_self, hui]
        rfl
      simp only [hui, hC0, hC1, hW, hrec1, Function.update_self, ↓reduceIte]
      by_cases hCn : ∀ j : Fin k, (n ≤ j.val ∨ (g j).isMeas = false) → u j = false
      swap
      · simp [hCn]
      simp only [eq_true hCn, true_and]
      generalize ((List.finRange k).take n).foldl
        (fun φ i => (g i).act (recU g i u) (u i) φ) (Pi.single 0 1) = w
      simp only [show F2.ofBool true = 1 from rfl, show F2.ofBool false = 0 from rfl]
      rcases F2.eq_zero_or_eq_one (ρ s) with hρs | hρs
      · have e1 : Function.update ρ s 0 = ρ := by
          rw [← hρs]
          exact Function.update_eq_self s ρ
        have e2 : Function.update (recAllU g u) s 1 ≠ ρ := fun h => by
          have := congrFun h s
          rw [Function.update_self, hρs] at this
          exact absurd this (by decide)
        rw [e1]
        by_cases hr : recAllU g u = ρ <;> simp [hr, e2, hρs]
      · have e1 : recAllU g u ≠ ρ := fun h => by
          have := congrFun h s
          rw [hrec0, hρs] at this
          exact absurd this (by decide)
        have e2 : recAllU g u = Function.update ρ s 0 ↔
            Function.update (recAllU g u) s 1 = ρ := by
          constructor
          · intro h
            rw [h, Function.update_idem, ← hρs, Function.update_eq_self]
          · intro h
            rw [← h, Function.update_idem, ← hrec0, Function.update_eq_self]
        by_cases hr : Function.update (recAllU g u) s 1 = ρ <;> simp [hr, e1, e2, hρs]

variable [Fintype R] in
/-- **The branches of an adaptive word**: on the branch of the records `ρ` the register vector
is the register vector of the word on the outcomes `u` of its measurements whose records are
`ρ` (outcomes of the other letters set to `0`); there is at most one such `u` when every slot
is written once. -/
theorem brRun_wordB (g : Fin k → ALetter ι R) (hg : SlotsInj g) (ρ : R → F2) (x : ι → F2) :
    brRun (wordB g) ρ x = ∑ u : Fin k → Bool,
      if (∀ j, (g j).isMeas = false → u j = false) ∧ recAllU g u = ρ then wvec g u (Pi.single 0 1) x
      else 0 := by
  have h := congrFun (congrFun (brRun_take g hg k le_rfl) ρ) x
  rw [List.take_of_length_le (by simp)] at h
  rw [wordB, h, Finset.sum_apply]
  refine Finset.sum_congr rfl fun u _ => ?_
  have hc : (∀ j : Fin k, (k ≤ j.val ∨ (g j).isMeas = false) → u j = false) ↔
      (∀ j, (g j).isMeas = false → u j = false) :=
    forall_congr' fun j => by simp only [not_le.mpr j.isLt, false_or]
  simp only [hc]
  split_ifs <;> rfl

namespace ALetter

omit [Fintype ι] [DecidableEq ι] [DecidableEq R] in
/-- The amplitude factors of a location other than the first of a gadget have total weight
one. -/
theorem sum_norm_cf (G : ALetter ι R) {j : Fin 3} (hj : j ≠ 0) :
    ∑ b : Bool, ‖G.cf j b‖ ^ 2 = 1 := by
  cases G with
  | gate G => exact MagicRealize.sum_norm_cf G j
  | meas q s => simp [cf, hj]
  | sc q f => simp [cf]

omit [Fintype ι] [DecidableEq ι] [DecidableEq R] in
/-- **The amplitude factor of the first location of a gadget**: `1` at a measurement letter,
the indicator of the outcome `0` at any other letter. -/
theorem norm_cf_zero_sq (G : ALetter ι R) (b : Bool) :
    ‖G.cf 0 b‖ ^ 2 = if G.isMeas = false → b = false then 1 else 0 := by
  cases G <;> cases b <;> simp [cf, isMeas, RGate.cf]

end ALetter

omit [Fintype ι] [DecidableEq ι] [DecidableEq R] in
/-- **The amplitude factors of the gadgets, summed over the outcomes of all locations with the
outcomes `u` at the first locations of the gadgets**: one when `u` vanishes off the
measurement letters, zero otherwise. -/
theorem sum_prod_norm_cf (g : Fin k → ALetter ι R) (u : Fin k → Bool) :
    ∑ U : Fin k × Fin 3 → Bool, (∏ p : Fin k × Fin 3, ‖(g p.1).cf p.2 (U p)‖ ^ 2) *
      (if (fun i => U (i, 0)) = u then 1 else 0) =
      if ∀ j, (g j).isMeas = false → u j = false then 1 else 0 := by
  have hE : ∀ U : Fin k × Fin 3 → Bool, (if (fun i => U (i, 0)) = u then (1 : ℝ) else 0) =
      ∏ p : Fin k × Fin 3, if p.2 = 0 then (if U p = u p.1 then 1 else 0) else 1 := by
    intro U
    simp [Fintype.prod_prod_type, Fintype.prod_boole, funext_iff]
  simp_rw [hE, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (κ := fun _ => Bool) (fun (p : Fin k × Fin 3) (b : Bool) =>
    ‖(g p.1).cf p.2 b‖ ^ 2 * if p.2 = 0 then (if b = u p.1 then 1 else 0) else 1)]
  have hb : (∏ j, if (g j).isMeas = false → u j = false then (1 : ℝ) else 0) =
      if ∀ j, (g j).isMeas = false → u j = false then 1 else 0 :=
    by convert Fintype.prod_boole
  rw [Fintype.prod_prod_type]
  refine (Finset.prod_congr rfl fun i _ => ?_).trans hb
  rw [Fin.prod_univ_three]
  dsimp only
  have h1 : ∀ j : Fin 3, j ≠ 0 → ∑ b : Bool, ‖(g i).cf j b‖ ^ 2 *
      (if j = 0 then (if b = u i then (1 : ℝ) else 0) else 1) = 1 := by
    intro j hj
    simp only [hj, ↓reduceIte, mul_one]
    exact ALetter.sum_norm_cf (g i) hj
  rw [h1 1 (by decide), h1 2 (by decide), mul_one, mul_one]
  simp only [↓reduceIte, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ]
  exact ALetter.norm_cf_zero_sq (g i) (u i)

omit [Fintype ι] [DecidableEq ι] in
/-- **The final records at a slot** are the outcome of the letter writing it, when every slot
is written once. -/
theorem recAllU_of_slot (g : Fin k → ALetter ι R) (hg : SlotsInj g) {i : Fin k} {s : R}
    (hs : (g i).slot = some s) (u : Fin k → Bool) : recAllU g u s = F2.ofBool (u i) := by
  have h := congrFun (recAllU_update g hg hs u (u i)) s
  rwa [Function.update_eq_self, Function.update_self] at h

omit [Fintype ι] [DecidableEq ι] in
/-- **The final records depend only on the outcomes of the measurement letters.** -/
theorem recAllU_congr (g : Fin k → ALetter ι R) {u u' : Fin k → Bool}
    (h : ∀ j, (g j).isMeas = true → u j = u' j) : recAllU g u = recAllU g u' := by
  funext s
  simp only [recAllU]
  congr 1
  refine decide_eq_decide.mpr (exists_congr fun j => and_congr_right fun hs => ?_)
  rw [h j (by cases hg : g j <;> simp_all [ALetter.slot, ALetter.isMeas])]

omit [Fintype ι] [DecidableEq ι] in
/-- **The final records determine the outcomes** that vanish off the measurement letters, when
every slot is written once. -/
theorem eq_of_recAllU_eq (g : Fin k → ALetter ι R) (hg : SlotsInj g) {u u' : Fin k → Bool}
    (hu : ∀ j, (g j).isMeas = false → u j = false)
    (hu' : ∀ j, (g j).isMeas = false → u' j = false) (h : recAllU g u = recAllU g u') :
    u = u' := by
  funext j
  cases hj : (g j).isMeas
  · rw [hu j hj, hu' j hj]
  · obtain ⟨q, s, hgs⟩ : ∃ q s, g j = .meas q s := by
      cases hg' : g j with
      | gate G => simp [hg', ALetter.isMeas] at hj
      | meas q s => exact ⟨q, s, rfl⟩
      | sc q f => simp [hg', ALetter.isMeas] at hj
    have hs : (g j).slot = some s := by rw [hgs]; rfl
    have := congrFun h s
    rw [recAllU_of_slot g hg hs, recAllU_of_slot g hg hs] at this
    exact F2.ofBool_injective this

omit [Fintype ι] [DecidableEq ι] [DecidableEq R] in
/-- **The squared norm of a sum with at most one nonzero term** is the sum of the squared
norms. -/
theorem norm_sum_ite_sq {α : Type} [Fintype α] (P : α → Prop) [DecidablePred P] (f : α → ℂ)
    (h : ∀ a b, P a → P b → a = b) :
    ‖∑ a, if P a then f a else 0‖ ^ 2 = ∑ a, if P a then ‖f a‖ ^ 2 else 0 := by
  by_cases hP : ∃ a, P a
  · obtain ⟨a, ha⟩ := hP
    have hz : ∀ b, b ≠ a → ¬ P b := fun b hb hPb => hb (h b a hPb ha)
    rw [Finset.sum_eq_single a (fun b _ hb => by simp [hz b hb]) (by simp),
      Finset.sum_eq_single a (fun b _ hb => by simp [hz b hb]) (by simp)]
    simp [ha]
  · simp [not_exists.mp hP]

omit [DecidableEq R] in
/-- **A sum over Boolean configurations read as bits** is the sum over the bit strings. -/
theorem sum_bf_comp {M : Type} [AddCommMonoid M] (H : (ι → F2) → M) :
    ∑ v : ι → Bool, H (fun q => F2.ofBool (v q)) = ∑ x, H x := by
  refine Fintype.sum_bijective (fun v q => F2.ofBool (v q)) ⟨fun v w h => funext fun q =>
    F2.ofBool_injective (congrFun h q), fun x => ⟨fun q => decide (x q = 1), funext fun q => ?_⟩⟩
    _ _ fun v => rfl
  rcases F2.eq_zero_or_eq_one (x q) with h | h <;> simp [h]

variable [Fintype R] {Out : Type} [DecidableEq Out]

/-- **The Born rule of the circuit of an adaptive word**: on the input `|0…0⟩ ⊗ |A⟩…` (magic
states on the ancillas of the injections) the adaptive law of `acircR g rd` is the outcome law
of the word, when every record slot is written at most once. -/
theorem adaptLaw_acircR (g : Fin k → ALetter ι R) (hg : SlotsInj g)
    (rd : (ι → F2) → (R → F2) → Out) :
    (acircR g rd).adaptLaw (inp (sh g) (Pi.single 0 1)) = awLaw g rd := by
  funext o
  have hword : awLaw g rd o = ∑ u, if (∀ j, (g j).isMeas = false → u j = false) then
      ∑ x, (if rd x (recAllU g u) = o then ‖wvec g u (Pi.single 0 1) x‖ ^ 2 else 0) else 0 := by
    have e1 : ∀ ρ x, (if rd x ρ = o then ‖brRun (wordB g) ρ x‖ ^ 2 else 0) =
        ∑ u, if (∀ j, (g j).isMeas = false → u j = false) ∧ recAllU g u = ρ then
          (if rd x ρ = o then ‖wvec g u (Pi.single 0 1) x‖ ^ 2 else 0) else 0 := by
      intro ρ x
      rw [brRun_wordB g hg, norm_sum_ite_sq _ _ fun u u' hu hu' =>
        eq_of_recAllU_eq g hg hu.1 hu'.1 (hu.2.trans hu'.2.symm)]
      split_ifs with h
      · rfl
      · simp
    simp only [awLaw, brLaw, e1]
    rw [Finset.sum_congr rfl fun ρ _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hC : ∀ j, (g j).isMeas = false → u j = false
    · simp only [eq_true hC, true_and, ↓reduceIte]
      rw [Finset.sum_comm]
      simp
    · simp [eq_false hC]
  have hcirc : (acircR g rd).adaptLaw (inp (sh g) (Pi.single 0 1)) o = ∑ u,
      if (∀ j, (g j).isMeas = false → u j = false) then
        ∑ x, (if rd x (recAllU g u) = o then ‖wvec g u (Pi.single 0 1) x‖ ^ 2 else 0) else 0 := by
    have e : (acircR g rd).adaptLaw (inp (sh g) (Pi.single 0 1)) o = ∑ r,
        if rd (fun q => F2.ofBool (r (.inr q))) (recAllU g fun j => r (.inl (j, 0))) = o then
          ∑ m, (if qrec (fun _ => false) 0 (progA g ++ progM) m = r then
            (trace (KA g r m * inp (sh g) (Pi.single 0 1) * (KA g r m)ᴴ)).re else 0) else 0 := rfl
    rw [e, sum_record_swap]
    have e2 : ∀ m : Fin k × Fin 3 ⊕ ι → Bool,
        (if rd (fun q => F2.ofBool (qrec (fun _ => false) 0 (progA g ++ progM) m (.inr q)))
            (recAllU g fun j => qrec (fun _ => false) 0 (progA g ++ progM) m (.inl (j, 0))) = o
          then (trace (KA g (qrec (fun _ => false) 0 (progA g ++ progM) m) m *
            inp (sh g) (Pi.single 0 1) * (KA g (qrec (fun _ => false) 0 (progA g ++ progM) m)
              m)ᴴ)).re
          else 0) =
        ‖∏ p : Fin k × Fin 3, (g p.1).cf p.2 (m (.inl p))‖ ^ 2 *
          (if rd (fun q => F2.ofBool (m (.inr q))) (recAllU g fun j => m (.inl (j, 0))) = o then
            ‖wvec g (fun i => m (.inl (i, 0))) (Pi.single 0 1)
              (fun q => F2.ofBool (m (.inr q)))‖ ^ 2 else 0)
              := by
      intro m
      set r := qrec (fun _ => false) 0 (progA g ++ progM) m
      have hinr : ∀ q, r (.inr q) = m (.inr q) := fun q =>
        qrec_meas (fun _ => false) m (.inr q) (.inl q) _ 0 (nodup_progA g)
          (List.mem_append_right _ (List.mem_map.mpr ⟨q, by simp, rfl⟩))
      have hinl : ∀ (i : Fin k) (j : Fin 3) (q : ι ⊕ Fin k), (g i).ops i j = .meas q →
          r (.inl (i, j)) = m (.inl (i, j)) := fun i j q h =>
        qrec_meas (fun _ => false) m (.inl (i, j)) q _ 0 (nodup_progA g)
          (List.mem_append_left _ (List.mem_map.mpr ⟨(i, j), List.mem_product.mpr
            ⟨List.mem_finRange i, List.mem_finRange j⟩, by rw [← h]⟩))
      have hr1 : ∀ i, (sh g i).isT = true → r (.inl (i, 1)) = m (.inl (i, 1)) := by
        intro i hi
        refine hinl i 1 (.inr i) ?_
        revert hi
        simp only [sh]
        cases g i with
        | gate G => cases G <;> simp [ALetter.shape, RGate.isT, ALetter.ops, RGate.ops]
        | meas q s => simp [ALetter.shape, RGate.isT]
        | sc q f => simp [ALetter.shape, RGate.isT]
      have hr0 : ∀ i, (g i).isMeas = true → r (.inl (i, 0)) = m (.inl (i, 0)) := by
        intro i hi
        revert hi
        cases hgi : g i with
        | meas q s => exact fun _ => hinl i 0 (.inl q) (by rw [hgi]; rfl)
        | gate G => simp [ALetter.isMeas]
        | sc q f => simp [ALetter.isMeas]
      have hrec : (recAllU g fun j => r (.inl (j, 0))) = recAllU g fun j => m (.inl (j, 0)) :=
        recAllU_congr g hr0
      simp only [hinr, hrec]
      split_ifs with hx
      · rw [inp, Matrix.re_trace_mul_vecMulVec_mul_conjTranspose,
          KA_mulVec_psi0 g r m (fun i => ⟨hr1 i, hr0 i⟩),
          sum_norm_proj_pst, Finset.prod_eq_one fun i _ => foldl_upd_norm (sh g) m _ _
            (norm_nu0 (sh g)) i, mul_one]
      · rw [mul_zero]
    rw [Finset.sum_congr rfl fun m _ => e2 m, sum_sumArrow]
    simp only [Sum.elim_inl, Sum.elim_inr]
    have e3 : ∀ U : Fin k × Fin 3 → Bool, ∑ v : ι → Bool,
        ‖∏ p : Fin k × Fin 3, (g p.1).cf p.2 (U p)‖ ^ 2 *
          (if rd (fun q => F2.ofBool (v q)) (recAllU g fun j => U (j, 0)) = o then
            ‖wvec g (fun i => U (i, 0)) (Pi.single 0 1) (fun q => F2.ofBool (v q))‖ ^ 2 else 0) =
        ∑ u, ((∏ p : Fin k × Fin 3, ‖(g p.1).cf p.2 (U p)‖ ^ 2) *
          (if (fun i => U (i, 0)) = u then 1 else 0)) *
          ∑ x, (if rd x (recAllU g u) = o then ‖wvec g u (Pi.single 0 1) x‖ ^ 2 else 0) := by
      intro U
      rw [← Finset.mul_sum, sum_bf_comp (fun x => if rd x (recAllU g fun j => U (j, 0)) = o
        then ‖wvec g (fun i => U (i, 0)) (Pi.single 0 1) x‖ ^ 2 else 0),
        Finset.sum_eq_single (fun i => U (i, 0))]
      · simp [norm_prod, Finset.prod_pow]
      · intro u _ hu
        simp [Ne.symm hu]
      · simp
    refine (Finset.sum_congr rfl fun U _ => e3 U).trans ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_mul, sum_prod_norm_cf]
    split_ifs <;> simp
  rw [hcirc, hword]

/-- **The ideal law of the consumer of an adaptive word**: on perfect magic states `|T⟩` on its
magic qubits and `|0⟩` elsewhere, the consumer (preparations, input waits, `acircR g rd`) has
the outcome law of the word, when every record slot is written at most once. -/
theorem adaptLaw_accirc (g : Fin k → ALetter ι R) (hg : SlotsInj g)
    (rd : (ι → F2) → (R → F2) → Out) :
    (accirc g rd).adaptLaw (embed (tQ (sh g)) sigmaT) = awLaw g rd := by
  have h1 := adaptLaw_withWaits (apcirc g rd) (tQ (sh g)) (embed (tQ (sh g)) sigmaT)
  have e : (embed (tQ (sh g)) sigmaT : Matrix ((acircR g rd).C.Q → F2)
      ((acircR g rd).C.Q → F2) ℂ) = vecMulVec (phiT (tQ (sh g))) (star (phiT (tQ (sh g)))) :=
    embed_sigmaT (tQ_injective (sh g))
  have h2 := adaptLaw_withPre (acircR g rd) (prepPre (pQ (sh g))) (embed (tQ (sh g)) sigmaT)
    fun W => by
      rw [e]
      exact congrArg Complex.re
        (trace_back_prepPre (Q := (acircR g rd).C.Q) _ (zeroAt_phiT (sh g)) W)
  exact h1.trans (h2.trans ((congrArg (acircR g rd).adaptLaw (embed_tQ (sh g))).trans
    (adaptLaw_acircR g hg rd)))

end CRec
