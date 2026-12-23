/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.QuantumLocalTower
import FTQCSkel.FT.Hamiltonian.Uniform157DevRead

/-!
# Lemma 15.7: Lemma 14.5 at every cut of the run

`STower.exists_run_s` runs Lemma 14.5 through the program of `E` and returns classical gauge
faults of `E` whose records are the decoded records. The deviation of Lemma 15.7 needs more of
the same run: the invariants of Lemma 14.5 at every cut of the program (to read the
preparation blocks of the preparations of `E`), the gauge bit of every good measurement (the
decoded word of its measured ancilla in the picture of its sign), and the data blocks at the
end, which no EC gadget follows.

## Main statements

* `QHam.runInv_step`: Lemma 14.5 through one location, with the gauge bit of a good
  measurement named and the data blocks left by their last location decoded.
* `QHam.untouched_of_notMem`: the blocks of later locations leave a data block, its tracked
  frames and its classical bits alone.
* `QHam.exists_runInv`: Lemma 14.5 along the whole run (`QHam.RunInv`).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Lemma 14.5; Section 14.4.2; Lemma 15.7 (L15755).
-/

open Finset Matrix

namespace QHam

open QCoh CSSTower HTower STower CoherentTower NonMarkovianModel NonMarkovianLimit

/-! ### The blocks of later locations -/

section Block

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] {P : List (L × Op Q)}

/-- The qubits of the block of a location: the data blocks of its qubits, the ancilla copies of
its gadget and the ancilla copies of the EC gadgets of its outgoing links. -/
theorem supp_blockProg_cases (x : L × Op Q) {y : Site P × Op (FQ P)} (hy : y ∈ blockProg P x)
    {z : FQ P} (hz : z ∈ y.2.supp) :
    (∃ q ∈ x.2.supp, ∃ i, z = (Sum.inl q, i)) ∨ (∃ c i, z = (gb x.1 c, i)) ∨
      ∃ k h c i, z = (eb k h c, i) := by
  rcases List.mem_append.mp hy with hy | hy
  · obtain ⟨g, -, rfl⟩ := List.mem_map.mp hy
    rcases QLocal.supp_gadOp x.1 x.2 g hz with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · obtain ⟨q, hq, hy⟩ := List.mem_flatMap.mp hy
    by_cases hl : BitTower.IsLink (skel P) (x.1, q)
    · rw [dite_eq_left hl] at hy
      rcases List.mem_append.mp hy with hy | hy <;>
      · obtain ⟨g, -, rfl⟩ := List.mem_map.mp hy
        rcases QLocal.supp_ecOp _ _ _ g hz with ⟨i, h⟩ | ⟨c, i, h⟩
        · exact Or.inl ⟨q, hq, i, h⟩
        · exact Or.inr (Or.inr ⟨_, _, c, i, h⟩)
    · rw [dite_eq_right hl] at hy
      exact absurd hy List.not_mem_nil

/-- The blocks of locations not acting on `q` do not act on the data block of `q`. -/
theorem data_notMem_blocks {B : List (L × Op Q)} {q : Q} (hq : ∀ y ∈ B, q ∉ y.2.supp)
    (i : Fin 7) : ∀ z ∈ B.flatMap (blockProg P), ((Sum.inl q, i) : FQ P) ∉ z.2.supp := by
  intro z hz hm
  obtain ⟨x, hx, hzx⟩ := List.mem_flatMap.mp hz
  rcases supp_blockProg_cases x hzx hm with ⟨q', hq', j, h⟩ | ⟨c, j, h⟩ | ⟨k, b, c, j, h⟩
  · have h1 : q = q' := Sum.inl_injective (congrArg Prod.fst h)
    exact hq x hx (h1 ▸ hq')
  · exact Sum.inl_ne_inr (congrArg Prod.fst h)
  · exact Sum.inl_ne_inr (congrArg Prod.fst h)

/-- The blocks of locations other than `l` do not act on the ancilla copies of the gadget of
`l`. -/
theorem anc_notMem_blocks {B : List (L × Op Q)} {l : L} (hl : ∀ y ∈ B, y.1 ≠ l) (c : Fin 3)
    (i : Fin 7) : ∀ z ∈ B.flatMap (blockProg P), ((gb l c, i) : FQ P) ∉ z.2.supp := by
  intro z hz hm
  obtain ⟨x, hx, hzx⟩ := List.mem_flatMap.mp hz
  rcases supp_blockProg_cases x hzx hm with ⟨q', hq', j, h⟩ | ⟨c', j, h⟩ | ⟨k, b, c', j, h⟩
  · exact Sum.inr_ne_inl (congrArg Prod.fst h)
  · have h1 := Sum.inl_injective (Sum.inr_injective (congrArg Prod.fst h))
    exact hl x hx (congrArg Prod.fst h1).symm
  · exact Sum.inl_ne_inr (Sum.inr_injective (congrArg Prod.fst h))

/-- The EC gadgets of `l` do not act on the ancilla copies of the gadget of a location. -/
theorem anc_notMem_ecsOf (l l' : L) (qs : List Q) (c : Fin 3) (i : Fin 7) :
    ∀ z ∈ ecsOf P l' qs, ((gb l c, i) : FQ P) ∉ z.2.supp := by
  intro z hz hm
  obtain ⟨q, hq, hy⟩ := List.mem_flatMap.mp hz
  by_cases hl : BitTower.IsLink (skel P) (l', q)
  · rw [dite_eq_left hl] at hy
    rcases List.mem_append.mp hy with hy | hy <;>
    · obtain ⟨g, -, rfl⟩ := List.mem_map.mp hy
      rcases QLocal.supp_ecOp _ _ _ g hm with ⟨i, h⟩ | ⟨c', i, h⟩
      · exact Sum.inr_ne_inl (congrArg Prod.fst h)
      · exact Sum.inl_ne_inr (Sum.inr_injective (congrArg Prod.fst h))
  · rw [dite_eq_right hl] at hy
    exact absurd hy List.not_mem_nil

/-- The EC trackers of the links of the qubits `qs` change the tracked frames of `qs` only. -/
theorem trEcs_est_of_notMem (o : Bool) (l : L) (r : Site P → Bool) {q : Q} :
    ∀ {qs : List Q} (tr : TrSt Q L), q ∉ qs → (trEcs P o l r tr qs).est q = tr.est q
  | [], _, _ => rfl
  | q₀ :: qs, tr, hq => by
    rw [List.mem_cons, not_or] at hq
    refine (trEcs_est_of_notMem o l r _ hq.2).trans ?_
    beta_reduce
    split_ifs
    · simp only [trEC, trHalf]
      split_ifs <;> simp [Function.update_of_ne hq.1]
    · rfl

/-- The trackers through a location not acting on `q` leave the tracked frames of `q` alone. -/
theorem trStepS_est_of_notMem (had ph β : L → Bool) (o : Bool) (rX rZ : Site P → Bool)
    (t : TrSt Q L × TrSt Q L) {x : L × Op Q} {q : Q} (hq : q ∉ x.2.supp) :
    (trStepS P had ph β o rX rZ t x).1.est q = t.1.est q ∧
      (trStepS P had ph β o rX rZ t x).2.est q = t.2.est q := by
  have hc : ∀ (b : L → Bool) (o' : Bool) (r : Site P → Bool) (tr : TrSt Q L),
      (trStep P b o' r tr x).est q = tr.est q := fun b o' r tr =>
    (trEcs_est_of_notMem o' x.1 r _ hq).trans (trGad_est_of_notMem _ _ r tr hq)
  obtain ⟨l, op⟩ := x
  cases op with
  | wait q₀ =>
    have hq' : q ∉ [q₀] := hq
    have hne : q ≠ q₀ := by simpa using hq'
    simp only [trStepS, trStepH]
    split_ifs
    · exact ⟨trEcs_est_of_notMem _ _ _ _ hq', by
        rw [trEcs_est_of_notMem _ _ _ _ hq']; simp [Function.update_of_ne hne]⟩
    · constructor <;> rw [trEcs_est_of_notMem _ _ _ _ hq'] <;> simp [Function.update_of_ne hne]
    · exact ⟨hc β o rX t.1, hc (fun l => !β l) (!o) rZ t.2⟩
  | _ => exact ⟨hc β o rX t.1, hc (fun l => !β l) (!o) rZ t.2⟩

/-- The trackers through locations not acting on `q` leave the tracked frames of `q` alone. -/
theorem trackS_est_of_notMem (had ph β : L → Bool) (o : Bool) (rX rZ : Site P → Bool) {q : Q} :
    ∀ {B : List (L × Op Q)} (t : TrSt Q L × TrSt Q L), (∀ y ∈ B, q ∉ y.2.supp) →
      (trackS P had ph β o rX rZ B t).1.est q = t.1.est q ∧
        (trackS P had ph β o rX rZ B t).2.est q = t.2.est q
  | [], _, _ => ⟨rfl, rfl⟩
  | x :: B, t, hq => by
    obtain ⟨h1, h2⟩ := trackS_est_of_notMem had ph β o rX rZ (B := B)
      (trStepS P had ph β o rX rZ t x) fun y hy => hq y (List.mem_cons_of_mem _ hy)
    obtain ⟨h3, h4⟩ := trStepS_est_of_notMem had ph β o rX rZ t (hq x List.mem_cons_self)
    exact ⟨h1.trans h3, h2.trans h4⟩

end Block

variable {Out : Type}

-- SKEL unit=g15.ld_run size=L route=the step of exists_run_s; good_meas gauge, exists_fault at bad
/-- **Lemma 14.5 through one location**: from the invariants before `(l, op)`, a fault `g` of
`l` (a gauge fault if `l` is good, with the decoded word of the measured ancilla as gauge bit
at a good measurement) gives the invariants after the block of `l`, and every data block that
no later location uses decodes, in the tracked frame, to the bit of `E`. -/
theorem runInv_step (E : STower.Circuit Out) {Φ : Finset (Site E.fixC.prog)}
    {F : Site E.fixC.prog → Fault} (hF : ∀ s, s ∉ Φ → F s = 0)
    {pre rest : List (E.L × Op E.Q)} {l : E.L} {op : Op E.Q}
    (hpre : pre ++ (l, op) :: rest = E.fixC.prog) {sC : PSt E.Q E.L × PSt E.Q E.L}
    {t : TrSt E.Q E.L × TrSt E.Q E.L}
    (hix : Inv E.fixC.nodup E.fixC.basis Φ (fun s => (F s).1) ((l, op) :: rest) sC.1
      (clSft E F pre).1 t.1)
    (hiz : Inv E.fixC.nodup (fun l => !E.fixC.basis l) Φ (fun s => (F s).2) ((l, op) :: rest)
      sC.2 (clSft E F pre).2 t.2)
    (hj : JInv E.fixC.nodup Φ ((l, op) :: rest) (clSft E F pre) t.1 t.2) :
    ∃ g : Fault,
      (l ∉ badX E.fixC.nodup Φ → ∃ b, g = gaugeF (E.fixC.basis l) op b) ∧
      (∀ q, op = Op.meas q → l ∉ badX E.fixC.nodup Φ →
        g = gaugeF (E.fixC.basis l) (Op.meas q) (dec fun i =>
          if E.fixC.basis l then
            (clSft E F E.fixC.prog).1.v ((Sum.inr (Sum.inl (l, 0)), i) : FQ E.fixC.prog)
          else (clSft E F E.fixC.prog).2.v ((Sum.inr (Sum.inl (l, 0)), i) : FQ E.fixC.prog))) ∧
      Inv E.fixC.nodup E.fixC.basis Φ (fun s => (F s).1) rest
        (fstepS (E.fixC.basis l) (E.fixC.had l) (E.fixC.ph l) l op g sC).1
        (clSft E F (pre ++ [(l, op)])).1
        (trStepS E.fixC.prog E.fixC.had E.fixC.ph E.fixC.basis false
          (clSft E F E.fixC.prog).1.r (clSft E F E.fixC.prog).2.r t (l, op)).1 ∧
      Inv E.fixC.nodup (fun l => !E.fixC.basis l) Φ (fun s => (F s).2) rest
        (fstepS (E.fixC.basis l) (E.fixC.had l) (E.fixC.ph l) l op g sC).2
        (clSft E F (pre ++ [(l, op)])).2
        (trStepS E.fixC.prog E.fixC.had E.fixC.ph E.fixC.basis false
          (clSft E F E.fixC.prog).1.r (clSft E F E.fixC.prog).2.r t (l, op)).2 ∧
      JInv E.fixC.nodup Φ rest (clSft E F (pre ++ [(l, op)]))
        (trStepS E.fixC.prog E.fixC.had E.fixC.ph E.fixC.basis false
          (clSft E F E.fixC.prog).1.r (clSft E F E.fixC.prog).2.r t (l, op)).1
        (trStepS E.fixC.prog E.fixC.had E.fixC.ph E.fixC.basis false
          (clSft E F E.fixC.prog).1.r (clSft E F E.fixC.prog).2.r t (l, op)).2 ∧
      ∀ q ∈ op.supp, (∀ y ∈ rest, q ∉ y.2.supp) →
        dec (CSSTower.bw (clSft E F (pre ++ [(l, op)])).1 q +
          (trStepS E.fixC.prog E.fixC.had E.fixC.ph E.fixC.basis false
            (clSft E F E.fixC.prog).1.r (clSft E F E.fixC.prog).2.r t (l, op)).1.est q) =
          (fstepS (E.fixC.basis l) (E.fixC.had l) (E.fixC.ph l) l op g sC).1.v q ∧
        dec (CSSTower.bw (clSft E F (pre ++ [(l, op)])).2 q +
          (trStepS E.fixC.prog E.fixC.had E.fixC.ph E.fixC.basis false
            (clSft E F E.fixC.prog).1.r (clSft E F E.fixC.prog).2.r t (l, op)).2.est q) =
          (fstepS (E.fixC.basis l) (E.fixC.had l) (E.fixC.ph l) l op g sC).2.v q := by
  sorry

/-- **Later locations leave a data block alone**: the blocks of locations not acting on `q`
change neither the data block of `q`, nor its tracked frames, nor its classical bits. -/
theorem untouched_of_notMem (E : STower.Circuit Out) (F : Site E.fixC.prog → Fault)
    (G : E.L → Fault) {B : List (E.L × Op E.Q)} {q : E.Q} (hq : ∀ y ∈ B, q ∉ y.2.supp)
    (rX rZ : Site E.fixC.prog → Bool)
    (sF : PSt (FQ E.fixC.prog) (Site E.fixC.prog) × PSt (FQ E.fixC.prog) (Site E.fixC.prog))
    (t : TrSt E.Q E.L × TrSt E.Q E.L) (sC : PSt E.Q E.L × PSt E.Q E.L) :
    CSSTower.bw (STower.frun (ftBasis E.fixC.prog E.fixC.basis false)
        (ftHad E.fixC.prog E.fixC.had) (ftHad E.fixC.prog E.fixC.ph) F
        (B.flatMap (blockProg E.fixC.prog)) sF).1 q = CSSTower.bw sF.1 q ∧
      CSSTower.bw (STower.frun (ftBasis E.fixC.prog E.fixC.basis false)
        (ftHad E.fixC.prog E.fixC.had) (ftHad E.fixC.prog E.fixC.ph) F
        (B.flatMap (blockProg E.fixC.prog)) sF).2 q = CSSTower.bw sF.2 q ∧
      (trackS E.fixC.prog E.fixC.had E.fixC.ph E.fixC.basis false rX rZ B t).1.est q =
        t.1.est q ∧
      (trackS E.fixC.prog E.fixC.had E.fixC.ph E.fixC.basis false rX rZ B t).2.est q =
        t.2.est q ∧
      (STower.frun E.fixC.basis E.fixC.had E.fixC.ph G B sC).1.v q = sC.1.v q ∧
      (STower.frun E.fixC.basis E.fixC.had E.fixC.ph G B sC).2.v q = sC.2.v q := by
  have h := fun i => QLocal.frun_v_notMem (ftBasis E.fixC.prog E.fixC.basis false)
    (ftHad E.fixC.prog E.fixC.had) (ftHad E.fixC.prog E.fixC.ph) F
    (B.flatMap (blockProg E.fixC.prog)) sF (data_notMem_blocks hq i)
  obtain ⟨t1, t2⟩ := trackS_est_of_notMem E.fixC.had E.fixC.ph E.fixC.basis false rX rZ t hq
  obtain ⟨c1, c2⟩ := QLocal.frun_v_notMem E.fixC.basis E.fixC.had E.fixC.ph G B sC hq
  exact ⟨funext fun i => (h i).1, funext fun i => (h i).2, t1, t2, c1, c2⟩

-- SKEL unit=g15.ld_run size=M route=recursion on the program from inv_init, jinv_init; runInv_step
/-- **Lemma 14.5 along the whole run**: classical faults of `E` satisfying `QHam.RunInv`. -/
theorem exists_runInv (E : STower.Circuit Out) {Φ : Finset (Site E.fixC.prog)}
    {F : Site E.fixC.prog → Fault} (hF : ∀ s, s ∉ Φ → F s = 0) :
    ∃ G : E.L → Fault, RunInv E Φ F G := by
  sorry

end QHam
