/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.DistilledRecompose

/-!
# Slow factories: physical latency of the distilled tower

Gottesman's Section 15.3.2 (pp. 289–291): with slow measurements, a classically controlled gate
must wait for the outcome it reads. `FTQCLean.FT.Tower.DistilledRecompose` proves latency in time
stamps for the tower with distilled magic states; its slowed factories (`Fac.scale`) leave idle
time steps without locations. Here the idle time steps are filled with waits, which are locations
of the circuit (they carry the noise of idle qubits), so that the time stamps step by one from a
location to the next and latency in time becomes latency in positions of the sequential
program, as in `MTower.posLatent_ilevel`.

## The padded factory

`DistillTower.Fac.pad F c` (`c ≥ 1`): the time step `t` of `F` (its locations of rank `t`) runs at
the time `c t` and is followed by `c` waits on the output qubit at the times
`c t, …, c t + c - 1`. Its locations are those of `F` and `c D` waits (`DRec.card_pad_L`; for
`r` rounds of distillation `D = 12 (15 ^ r - 1) / 14`, `DRec.D_depth`).

* `DRec.WIns` (a program with idle waits inserted), `DRec.WIns.prepFirstH`, `DRec.WIns.prepSet`,
  `DRec.WIns.qrec_foldl`, `DRec.WIns.skprod`: inserted waits change no precondition, record or
  Kraus operator of a branch (a branch with a record at an inserted wait has Kraus operator `0`).
* `DRec.flatMap_finRange_filter`: a sorted program is the concatenation of its time steps.
* `DistillTower.Fac.pad`: the padded factory is a factory (`Fac.output` from that of `F`), with
  the same leaves, output and malignant sets.
* `DRec.Span`, `DRec.span_padProg`, `DRec.fStamped_comp_pad`, `DRec.fStamped_compW_pad`: the
  composite of a consumer time stamped from `0` with padded factories is time stamped;
  `DRec.facLatent_pad`: the padded factory has latency `c`.

## Main statements

* `DRec.posLatent_dlv_pad`, `DRec.distill_slow_statDist_le` (**Theorem 14.7 with distilled magic
  states and slow measurements, physical form**): if the consumer is time stamped from `0` with
  latency `c ≥ 1`, the controller of every level of the distilled tower with padded factories
  reads, at a physical location `s`, only the outcomes of the locations at least `c` positions
  before `s`, and the outcome distribution is within `dBound` of that of `A` on perfect magic
  states under every local stochastic Pauli noise of rate `p ≤ p_th / 2` (the idle waits
  included).
* `DRec.distill_slow_lt`: to any accuracy for `p < p_th / 2`.
* `DRec.tInjD_distilled_slow` (non-vacuity): the `T` gate with its correction two time steps after
  the measurement, its magic state distilled by `r` rounds of factories padded by one idle step
  per step, has physical latency `2` at every level and reproduces
  `((2 + √2) / 4, (2 - √2) / 4)` within the distillation bound.

## Restrictions

Pauli faults (local stochastic, fixed in advance); sequential circuits, so latency counts
locations. The idle waits sit on the output qubit of each factory copy.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Sections 13.3–13.4, 14.7 (Theorem 14.7) and 15.3.2.
-/

open Matrix Finset

namespace DRec

open CSSTower HTower STower ATower MTower MInj DistillTower

/-! ### Programs with idle waits inserted -/

section WIns

variable {Q L J : Type}

/-- **`P'` is `P` with idle waits inserted**: the locations of `P` keep their order (labels
`inl`), and plain waits labelled `inr j` are inserted anywhere. -/
inductive WIns : List (L × Op Q) → List ((L ⊕ J) × Op Q) → Prop
  | nil : WIns [] []
  | orig (x : L × Op Q) {P : List (L × Op Q)} {P' : List ((L ⊕ J) × Op Q)} :
      WIns P P' → WIns (x :: P) ((Sum.inl x.1, x.2) :: P')
  | pad (j : J) (q : Q) {P : List (L × Op Q)} {P' : List ((L ⊕ J) × Op Q)} :
      WIns P P' → WIns P ((Sum.inr j, .wait q) :: P')

theorem WIns.append {P₁ P₂ : List (L × Op Q)} {P₁' P₂' : List ((L ⊕ J) × Op Q)}
    (h₁ : WIns P₁ P₁') (h₂ : WIns P₂ P₂') : WIns (P₁ ++ P₂) (P₁' ++ P₂') := by
  induction h₁ with
  | nil => exact h₂
  | orig x _ ih => exact .orig x ih
  | pad j q _ ih => exact .pad j q ih

theorem WIns.map_inl (P : List (L × Op Q)) :
    WIns (J := J) P (P.map fun x => (Sum.inl x.1, x.2)) := by
  induction P with
  | nil => exact .nil
  | cons x P ih => exact .orig x ih

theorem WIns.pads (P : List (L × Op Q)) (js : List J) (q : Q) {P' : List ((L ⊕ J) × Op Q)}
    (h : WIns P P') : WIns P (js.map (fun j => (Sum.inr j, .wait q)) ++ P') := by
  induction js with
  | nil => exact h
  | cons j js ih => exact .pad j q ih

theorem WIns.mem_orig {P : List (L × Op Q)} {P' : List ((L ⊕ J) × Op Q)} (h : WIns P P')
    {x : L × Op Q} (hx : x ∈ P) : (Sum.inl x.1, x.2) ∈ P' := by
  induction h with
  | nil => exact absurd hx List.not_mem_nil
  | orig y _ ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih hx)
  | pad j q _ ih => exact List.mem_cons_of_mem _ (ih hx)

theorem WIns.mem_cases {P : List (L × Op Q)} {P' : List ((L ⊕ J) × Op Q)} (h : WIns P P')
    {y : (L ⊕ J) × Op Q} (hy : y ∈ P') :
    (∃ x ∈ P, y = (Sum.inl x.1, x.2)) ∨ ∃ j q, y = (Sum.inr j, .wait q) := by
  induction h with
  | nil => exact absurd hy List.not_mem_nil
  | orig x _ ih =>
    rcases List.mem_cons.mp hy with rfl | hy
    · exact Or.inl ⟨x, List.mem_cons_self, rfl⟩
    · rcases ih hy with ⟨x', hx', rfl⟩ | h
      · exact Or.inl ⟨x', List.mem_cons_of_mem _ hx', rfl⟩
      · exact Or.inr h
  | pad j q _ ih =>
    rcases List.mem_cons.mp hy with rfl | hy
    · exact Or.inr ⟨j, q, rfl⟩
    · exact ih hy

/-- **Inserted waits change no Hadamard or phase precondition.** -/
theorem WIns.prepFirstH {P : List (L × Op Q)} {P' : List ((L ⊕ J) × Op Q)} (h : WIns P P')
    {had : L → Bool} : ∀ {S : Set Q}, PrepFirstH had S P →
      PrepFirstH (Sum.elim had fun _ => false) S P' := by
  induction h with
  | nil => exact fun _ => trivial
  | orig x _ ih =>
    intro S hS
    obtain ⟨l, op⟩ := x
    cases op with
    | prep q => exact ih hS
    | cnot a b hab => exact ⟨hS.1, hS.2.1, ih hS.2.2⟩
    | meas q => exact ⟨hS.1, ih hS.2⟩
    | wait q => exact ⟨hS.1, ih hS.2⟩
  | pad j q _ ih =>
    intro S hS
    exact ⟨fun h => absurd h Bool.false_ne_true, ih hS⟩

theorem WIns.prepSet {P : List (L × Op Q)} {P' : List ((L ⊕ J) × Op Q)} (h : WIns P P') :
    CSSTower.prepSet P ⊆ CSSTower.prepSet P' := by
  rintro q ⟨l, hl⟩
  exact ⟨Sum.inl l, h.mem_orig hl⟩

variable [DecidableEq L] [DecidableEq J]

/-- **The record of a branch with waits inserted**: the waits record nothing. -/
theorem WIns.qrec_foldl {P : List (L × Op Q)} {P' : List ((L ⊕ J) × Op Q)} (h : WIns P P')
    (β : L → Bool) (F : L → Fault) (m : (L ⊕ J) → Bool) :
    ∀ (r : L → Bool) (r' : (L ⊕ J) → Bool), r' ∘ Sum.inl = r →
      (P'.foldl (fun r x => qupd x.1 x.2 (m x.1 + flipOf (Sum.elim β (fun _ => false) x.1)
        (Sum.elim F (fun _ => 0) x.1)) r) r') ∘ Sum.inl =
      P.foldl (fun r x => qupd x.1 x.2 (m (Sum.inl x.1) + flipOf (β x.1) (F x.1)) r) r := by
  induction h with
  | nil => exact fun _ _ h => h
  | orig x _ ih =>
    intro r r' hr
    simp only [List.foldl_cons]
    refine ih _ _ ?_
    obtain ⟨l, op⟩ := x
    cases op <;> simp only [qupd, Sum.elim_inl] <;> try exact hr
    rw [← hr, Function.update_comp_eq_of_injective _ Sum.inl_injective]
  | pad j q _ ih => exact fun r r' hr => ih r r' hr

variable [Fintype Q] [DecidableEq Q]

theorem skraus_pad (q : Q) : skraus false false false false (.wait q) 0 false = 1 := by
  simp [skraus, hkraus, faultX_zero, faultZ_zero, MagicRealize.pmat_zero_zero', baseH, baseKraus]

omit [DecidableEq L] [DecidableEq J] in
/-- **The Kraus operator of a branch with waits inserted**: on a branch without a record at the
inserted waits, that of the original program. -/
theorem WIns.skprod {P : List (L × Op Q)} {P' : List ((L ⊕ J) × Op Q)} (h : WIns P P')
    (β had ph dg : L → Bool) (m : (L ⊕ J) → Bool) (hm : ∀ j, m (Sum.inr j) = false) :
    skprod (Sum.elim β fun _ => false) (Sum.elim had fun _ => false)
        (Sum.elim ph fun _ => false) (Sum.elim dg fun _ => false) 0 P' m =
      skprod β had ph dg 0 P (m ∘ Sum.inl) := by
  induction h with
  | nil => rfl
  | orig x _ ih =>
    rw [DistillCircuit.skprod_cons, DistillCircuit.skprod_cons, ih]
    rfl
  | pad j q _ ih =>
    rw [DistillCircuit.skprod_cons, ih]
    simp only [Sum.elim_inr, hm j]
    rw [show (0 : (L ⊕ J) → Fault) (Sum.inr j) = 0 from rfl, skraus_pad, Matrix.mul_one]

end WIns

/-! ### Regrouping a sorted program by its time steps -/

section Regroup

variable {α : Type}

theorem filter_lt_succ (g : α → ℕ) {P : List α} (hP : P.Pairwise fun x y => g x ≤ g y)
    (D : ℕ) : P.filter (fun x => g x < D + 1) =
      P.filter (fun x => g x < D) ++ P.filter (fun x => g x = D) := by
  induction P with
  | nil => rfl
  | cons x P ih =>
    obtain ⟨hx, hP⟩ := List.pairwise_cons.mp hP
    have ih := ih hP
    have e1 := List.filter_cons (x := x) (xs := P) (p := fun y => decide (g y < D + 1))
    have e2 := List.filter_cons (x := x) (xs := P) (p := fun y => decide (g y < D))
    have e3 := List.filter_cons (x := x) (xs := P) (p := fun y => decide (g y = D))
    rw [e1, e2, e3]
    rcases lt_trichotomy (g x) D with h | h | h
    · have a1 : g x < D + 1 := by omega
      have a3 : g x ≠ D := by omega
      simp only [a1, h, a3, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true,
        List.cons_append, ih]
    · have h0 : P.filter (fun x => g x < D) = [] :=
        List.filter_eq_nil_iff.mpr fun y hy => by have := hx y hy; simp; omega
      rw [ite_eq_left (by simp; omega), ite_eq_right (by simp; omega),
        ite_eq_left (by simp; omega), h0, List.nil_append, ih, h0, List.nil_append]
    · have a1 : ¬ g x < D + 1 := by omega
      have a2 : ¬ g x < D := by omega
      have a3 : g x ≠ D := by omega
      simp only [a1, a2, a3, decide_false, ↓reduceIte, Bool.false_eq_true, ih]

theorem flatMap_range_filter (g : α → ℕ) {P : List α} (hP : P.Pairwise fun x y => g x ≤ g y) :
    ∀ D, (List.range D).flatMap (fun t => P.filter (fun x => g x = t)) =
      P.filter (fun x => g x < D)
  | 0 => by simp
  | D + 1 => by
    rw [List.range_succ, List.flatMap_append, flatMap_range_filter g hP D, filter_lt_succ g hP]
    simp

/-- **A sorted program is the concatenation of its time steps.** -/
theorem flatMap_finRange_filter (g : α → ℕ) {P : List α} (hP : P.Pairwise fun x y => g x ≤ g y)
    {D : ℕ} (hD : ∀ x ∈ P, g x < D) :
    (List.finRange D).flatMap (fun t => P.filter (fun x => g x = t.val)) = P := by
  have e : (List.finRange D).flatMap (fun t => P.filter (fun x => g x = t.val)) =
      ((List.finRange D).map Fin.val).flatMap (fun t => P.filter (fun x => g x = t)) := by
    rw [List.flatMap_map]
  rw [e, List.map_coe_finRange_eq_range, flatMap_range_filter g hP D]
  exact List.filter_eq_self.mpr fun x hx => by simpa using hD x hx

end Regroup

/-! ### Factories with idle time steps -/

section Pad

variable (F : Fac) (c : ℕ)

/-- **The time step `t` of a padded factory**: the locations of `F` of time `t`, then `c` idle
waits on the output qubit. -/
def padBlk (t : Fin F.D) : List ((F.L ⊕ (Fin F.D × Fin c)) × Op F.Q) :=
  (F.prog.filter (fun x => F.rk x.1 = t.val)).map (fun x => (Sum.inl x.1, x.2)) ++
    (List.finRange c).map (fun i => (Sum.inr (t, i), .wait F.out))

/-- **The program of a padded factory**: its time steps one after the other. -/
def padProg : List ((F.L ⊕ (Fin F.D × Fin c)) × Op F.Q) :=
  (List.finRange F.D).flatMap (padBlk F c)

theorem wIns_padProg : WIns F.prog (padProg F c) := by
  have e := flatMap_finRange_filter (fun x : F.L × Op F.Q => F.rk x.1) F.sorted
    (fun x _ => F.rk_lt x.1)
  rw [← e]
  unfold padProg
  induction (List.finRange F.D) with
  | nil => exact .nil
  | cons t ts ih =>
    rw [List.flatMap_cons, List.flatMap_cons]
    refine WIns.append ?_ ih
    unfold padBlk
    have h := (WIns.pads (L := F.L) [] ((List.finRange c).map fun i => (t, i)) F.out WIns.nil)
    rw [List.append_nil, List.map_map] at h
    have h2 := (WIns.map_inl (J := Fin F.D × Fin c)
      (F.prog.filter (fun x => F.rk x.1 = t.val))).append h
    rw [List.append_nil] at h2
    exact h2

theorem rk_of_mem_filter {t : Fin F.D} {x : F.L × Op F.Q}
    (hx : x ∈ F.prog.filter (fun x => F.rk x.1 = t.val)) : F.rk x.1 = t.val := by
  simpa using (List.mem_filter.mp hx).2

theorem padProg_nodup : ((padProg F c).map Prod.fst).Nodup := by
  unfold padProg
  rw [List.map_flatMap]
  refine List.nodup_flatMap.mpr ⟨fun t _ => ?_, ?_⟩
  · unfold padBlk
    rw [List.map_append, List.nodup_append, List.map_map, List.map_map]
    refine ⟨?_, ?_, ?_⟩
    · have h : ((F.prog.filter (fun x => F.rk x.1 = t.val)).map Prod.fst).Nodup :=
        (List.filter_sublist.map Prod.fst).nodup F.nodup
      have e : (Prod.fst ∘ fun x : F.L × Op F.Q => ((Sum.inl x.1 : F.L ⊕ (Fin F.D × Fin c)),
          x.2)) = Sum.inl ∘ Prod.fst := rfl
      rw [e, ← List.map_map]
      exact h.map Sum.inl_injective
    · exact (List.nodup_finRange c).map fun i j h => by
        simpa using h
    · intro a ha b hb
      simp only [List.mem_map, Function.comp_apply] at ha hb
      obtain ⟨_, -, rfl⟩ := ha
      obtain ⟨_, -, rfl⟩ := hb
      simp
  · refine (List.nodup_finRange F.D).imp fun {t t'} hne => ?_
    refine List.disjoint_left.mpr fun a ha hb => ?_
    unfold padBlk at ha hb
    simp only [List.map_append, List.map_map, List.mem_append, List.mem_map,
      Function.comp_apply] at ha hb
    rcases ha with ⟨x, hx, rfl⟩ | ⟨i, -, rfl⟩ <;> rcases hb with ⟨y, hy, he⟩ | ⟨j, -, he⟩
    · have h1 := rk_of_mem_filter F hx
      have h2 := rk_of_mem_filter F hy
      have : y.1 = x.1 := Sum.inl_injective he
      exact hne (Fin.ext (by rw [← h1, ← h2, this]))
    · exact Sum.inl_ne_inr he.symm
    · exact Sum.inl_ne_inr he
    · exact hne (congrArg Prod.fst (Sum.inr_injective he)).symm

theorem padProg_complete (l : F.L ⊕ (Fin F.D × Fin c)) : l ∈ (padProg F c).map Prod.fst := by
  unfold padProg
  rw [List.map_flatMap, List.mem_flatMap]
  rcases l with l | ⟨t, i⟩
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (F.complete l)
    refine ⟨⟨F.rk x.1, F.rk_lt x.1⟩, List.mem_finRange _, ?_⟩
    unfold padBlk
    rw [List.map_append]
    refine List.mem_append_left _ (List.mem_map.mpr ⟨(Sum.inl x.1, x.2), List.mem_map.mpr
      ⟨x, List.mem_filter.mpr ⟨hx, by simp⟩, rfl⟩, rfl⟩)
  · refine ⟨t, List.mem_finRange _, ?_⟩
    unfold padBlk
    rw [List.map_append]
    exact List.mem_append_right _ (List.mem_map.mpr ⟨_, List.mem_map.mpr
      ⟨i, List.mem_finRange _, rfl⟩, rfl⟩)

/-- The time stamps of a padded factory: the time step `t` of `F` at the time `c t`, its idle
waits at the times `c t, …, c t + c - 1`. -/
def padRk : F.L ⊕ (Fin F.D × Fin c) → ℕ :=
  Sum.elim (fun l => c * F.rk l) fun ti => c * ti.1.val + ti.2.val

theorem padRk_mem_blk {c : ℕ} (hc : 0 < c) {t : Fin F.D}
    {y : (F.L ⊕ (Fin F.D × Fin c)) × Op F.Q} (hy : y ∈ padBlk F c t) :
    t.val * c ≤ padRk F c y.1 ∧ padRk F c y.1 < (t.val + 1) * c := by
  unfold padBlk at hy
  rcases List.mem_append.mp hy with hy | hy
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    have h1 := rk_of_mem_filter F hx
    change t.val * c ≤ c * F.rk x.1 ∧ c * F.rk x.1 < (t.val + 1) * c
    rw [h1, Nat.mul_comm c, Nat.succ_mul]
    omega
  · obtain ⟨i, -, rfl⟩ := List.mem_map.mp hy
    change t.val * c ≤ c * t.val + i.val ∧ c * t.val + i.val < (t.val + 1) * c
    rw [Nat.mul_comm c, Nat.succ_mul]
    have := i.isLt
    omega

theorem padProg_sorted (hc : 0 < c) :
    (padProg F c).Pairwise fun x y => padRk F c x.1 ≤ padRk F c y.1 := by
  refine pairwise_flatMap_blocks _ (padBlk F c) (fun x => padRk F c x.1) Fin.val c
    (List.pairwise_lt_finRange _) (fun t _ => ?_) (fun t _ y hy => padRk_mem_blk F hc hy)
  unfold padBlk
  rw [List.pairwise_append]
  refine ⟨?_, ?_, ?_⟩
  · refine List.pairwise_map.mpr (List.pairwise_of_forall_mem_list fun x hx y hy => ?_)
    change c * F.rk x.1 ≤ c * F.rk y.1
    rw [rk_of_mem_filter F hx, rk_of_mem_filter F hy]
  · refine List.pairwise_map.mpr ((List.pairwise_lt_finRange c).imp fun h => ?_)
    change c * t.val + _ ≤ c * t.val + _
    exact Nat.add_le_add_left (Fin.le_iff_val_le_val.mp h.le) _
  · intro x hx y hy
    obtain ⟨x0, hx0, rfl⟩ := List.mem_map.mp hx
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hy
    change c * F.rk x0.1 ≤ c * t.val + i.val
    rw [rk_of_mem_filter F hx0]
    omega

/-- **A factory with `c - 1` idle time steps between two time steps** (`c ≥ 1`): at the time step
`t` of `F` its locations run at the time `c t` and are followed by `c` waits on the output qubit
at the times `c t, …, c t + c - 1`. The waits are locations of the circuit, carrying the noise of
idle qubits. Same leaves, output and malignant sets as `F`; its correctness (`Fac.output`) is
that of `F`, the waits being the identity. -/
def _root_.DistillTower.Fac.pad (F : Fac) (c : ℕ) (hc : 0 < c) : Fac where
  Q := F.Q
  L := F.L ⊕ (Fin F.D × Fin c)
  Lv := F.Lv
  prog := padProg F c
  nodup := padProg_nodup F c
  complete := padProg_complete F c
  had := Sum.elim F.had fun _ => false
  ph r := Sum.elim (F.ph (r ∘ Sum.inl)) fun _ => false
  dg := Sum.elim F.dg fun _ => false
  rk := padRk F c
  D := c * F.D
  rk_lt l := by
    rcases l with l | ⟨t, i⟩
    · exact Nat.mul_lt_mul_of_pos_left (F.rk_lt l) hc
    · change c * t.val + i.val < c * F.D
      have h1 := i.isLt
      have h2 : c * (t.val + 1) ≤ c * F.D := Nat.mul_le_mul_left c t.isLt
      rw [Nat.mul_succ] at h2
      omega
  sorted := padProg_sorted F c hc
  flags r r' l h := by
    rcases l with l | l
    · exact F.flags _ _ l fun j hj => h (Sum.inl j) (Nat.mul_lt_mul_of_pos_left hj hc)
    · rfl
  out := F.out
  leaf := F.leaf
  leaf_inj := F.leaf_inj
  pf r := by
    have e : (fun l => (Sum.elim F.had fun _ => false : F.L ⊕ (Fin F.D × Fin c) → Bool) l ||
        (Sum.elim (F.ph (r ∘ Sum.inl)) fun _ => false : F.L ⊕ (Fin F.D × Fin c) → Bool) l) =
        Sum.elim (fun l => F.had l || F.ph (r ∘ Sum.inl) l) fun _ => false := by
      funext l
      rcases l with l | l <;> rfl
    rw [e]
    exact (wIns_padProg F c).prepFirstH (F.pf (r ∘ Sum.inl))
  out_mem := F.out_mem.imp_right fun h => (wIns_padProg F c).prepSet h
  dep := F.dep
  mal := F.mal
  card_mal := F.card_mal
  card_S := F.card_S
  output B hB ψ hψ m := by
    by_cases hm : ∀ j, m (Sum.inr j) = false
    · have eβ : (fun _ => false : F.L ⊕ (Fin F.D × Fin c) → Bool) =
          Sum.elim (fun _ => false) fun _ => false := by
        funext l
        rcases l with l | l <;> rfl
      have eF : (0 : F.L ⊕ (Fin F.D × Fin c) → Fault) = Sum.elim (0 : F.L → Fault) fun _ => 0 := by
        funext l
        rcases l with l | l <;> rfl
      have hq : (qrec (fun _ => false) 0 (padProg F c) m) ∘ Sum.inl =
          qrec (fun _ => false) 0 F.prog (m ∘ Sum.inl) := by
        unfold qrec
        rw [eβ, eF]
        exact (wIns_padProg F c).qrec_foldl (fun _ => false) 0 m 0 0 rfl
      have hk := (wIns_padProg F c).skprod (fun _ => false) F.had
        (F.ph (qrec (fun _ => false) 0 F.prog (m ∘ Sum.inl))) F.dg m hm
      change FacT (skprod (fun _ => false) (Sum.elim F.had fun _ => false)
        (Sum.elim (F.ph ((qrec (fun _ => false) 0 (padProg F c) m) ∘ Sum.inl)) fun _ => false)
        (Sum.elim F.dg fun _ => false) 0 (padProg F c) m *ᵥ ψ) F.out
      rw [hq, eβ, hk]
      exact F.output B hB ψ hψ (m ∘ Sum.inl)
    · push Not at hm
      obtain ⟨⟨t, i⟩, hj⟩ := hm
      have hj' : m (Sum.inr (t, i)) = true := by simpa using hj
      have hmem : ((Sum.inr (t, i) : F.L ⊕ (Fin F.D × Fin c)), Op.wait F.out) ∈ padProg F c := by
        unfold padProg
        refine List.mem_flatMap.mpr ⟨t, List.mem_finRange _, ?_⟩
        unfold padBlk
        exact List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_finRange _, rfl⟩)
      have h0 := DistillCircuit.skprod_eq_zero_of_mem (fun _ => false)
        (Sum.elim F.had fun _ => false)
        (Sum.elim (F.ph ((qrec (fun _ => false) 0 (padProg F c) m) ∘ Sum.inl)) fun _ => false)
        (Sum.elim F.dg fun _ => false) 0 hmem m (by
          simp [hj', skraus, hkraus, baseH, baseKraus])
      change FacT (skprod (fun _ => false) (Sum.elim F.had fun _ => false)
        (Sum.elim (F.ph ((qrec (fun _ => false) 0 (padProg F c) m) ∘ Sum.inl)) fun _ => false)
        (Sum.elim F.dg fun _ => false) 0 (padProg F c) m *ᵥ ψ) F.out
      rw [h0, Matrix.zero_mulVec]
      exact facT_zero _

end Pad

/-! ### Time spans -/

section Span

variable {α : Type}

/-- **A time-stamped stretch of a program from the time `a` to the time `b`**: consecutive
locations differ by at most one time step, the first one is at the time `a`, the last one at the
time `b - 1` (and `a = b` if the stretch is empty). -/
structure Span (g : α → ℕ) (P : List α) (a b : ℕ) : Prop where
  chain : List.IsChain (TStep g) P
  head : ∀ y ∈ P.head?, g y = a
  last : ∀ y ∈ P.getLast?, g y + 1 = b
  nil : P = [] → a = b

theorem Span.append {g : α → ℕ} {P P' : List α} {a b c : ℕ} (h : Span g P a b)
    (h' : Span g P' b c) : Span g (P ++ P') a c where
  chain := List.IsChain.append h.chain h'.chain fun x hx y hy => by
    have h1 := h.last x hx
    have h2 := h'.head y hy
    exact ⟨by omega, by omega⟩
  head y hy := by
    rcases P with _ | ⟨z, P⟩
    · rw [h.nil rfl]
      exact h'.head y (by simpa using hy)
    · exact h.head y (by simpa using hy)
  last y hy := by
    rcases List.eq_nil_or_concat P' with hP' | ⟨L, z, rfl⟩
    · subst hP'
      rw [← h'.nil rfl]
      exact h.last y (by simpa using hy)
    · exact h'.last y (by simp_all)
  nil hn := by
    rw [List.append_eq_nil_iff] at hn
    rw [h.nil hn.1, h'.nil hn.2]

theorem Span.shift {g : α → ℕ} {P : List α} {a b : ℕ} (h : Span g P a b) (k : ℕ) :
    Span (fun x => g x + k) P (a + k) (b + k) where
  chain := h.chain.imp fun {x y} hxy => by
    obtain ⟨h1, h2⟩ := hxy
    exact ⟨Nat.add_le_add_right h1 k, by change g y + k ≤ g x + k + 1; omega⟩
  head y hy := by rw [h.head y hy]
  last y hy := by have := h.last y hy; omega
  nil hn := by rw [h.nil hn]

theorem Span.map {β : Type} {g : β → ℕ} (f : α → β) {P : List α} {a b : ℕ}
    (h : Span (g ∘ f) P a b) : Span g (P.map f) a b where
  chain := (List.isChain_map f).mpr h.chain
  head y hy := by
    obtain ⟨y0, hy0, rfl⟩ := mem_head?_map f P hy
    exact h.head y0 hy0
  last y hy := by
    rw [List.getLast?_map] at hy
    obtain ⟨y0, hy0, rfl⟩ := Option.mem_map.mp hy
    exact h.last y0 hy0
  nil hn := h.nil (List.map_eq_nil_iff.mp hn)

theorem Span.of_eq {g g' : α → ℕ} {P : List α} {a b : ℕ} (e : g = g') (h : Span g P a b) :
    Span g' P a b :=
  e ▸ h

/-- **Locations at the starting time followed by a nonempty stretch.** -/
theorem Span.prepend_const {g : α → ℕ} {P P' : List α} {a b : ℕ} (hP : ∀ x ∈ P, g x = a)
    (h : Span g P' a b) (hne : P' ≠ []) : Span g (P ++ P') a b where
  chain := List.IsChain.append (List.Pairwise.isChain (List.pairwise_of_forall_mem_list
      fun x hx y hy => by
        have h1 := hP x hx
        have h2 := hP y hy
        exact ⟨by omega, by omega⟩)) h.chain
    fun x hx y hy => by
      have h1 := hP x (List.mem_of_getLast? hx)
      have h2 := h.head y hy
      exact ⟨by omega, by omega⟩
  head y hy := by
    rcases P with _ | ⟨z, P⟩
    · exact h.head y (by simpa using hy)
    · simp only [List.cons_append, List.head?_cons, Option.mem_def, Option.some.injEq] at hy
      subst hy
      exact hP _ List.mem_cons_self
  last y hy := by
    rw [List.getLast?_append_of_ne_nil _ hne] at hy
    exact h.last y hy
  nil hn := absurd (List.append_eq_nil_iff.mp hn).2 hne

/-- **Blocks one after the other**: if the block `t` spans the times `a + t D` to
`a + (t + 1) D`, their concatenation spans `a` to `a + N D`. -/
theorem Span.flatMap_finRange {β : Type} {g : β → ℕ} (D : ℕ) :
    ∀ (N : ℕ) (a : ℕ) (f : Fin N → List β),
      (∀ t : Fin N, Span g (f t) (a + t.val * D) (a + (t.val + 1) * D)) →
      Span g ((List.finRange N).flatMap f) a (a + N * D)
  | 0, a, f, _ => ⟨List.IsChain.nil, fun _ h => by simp at h, fun _ h => by simp at h,
      fun _ => by simp⟩
  | N + 1, a, f, h => by
    rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map]
    have h0 := h 0
    simp only [Fin.val_zero, zero_mul, add_zero, zero_add, one_mul] at h0
    have h1 := Span.flatMap_finRange D N (a + D) (f ∘ Fin.succ) fun t => by
      have := h t.succ
      rw [Fin.val_succ] at this
      rw [show a + D + t.val * D = a + (t.val + 1) * D by ring,
        show a + D + (t.val + 1) * D = a + (t.val + 1 + 1) * D by ring]
      exact this
    rw [show a + (N + 1) * D = a + D + N * D by ring]
    exact h0.append h1

end Span

/-! ### The time stamps of the composite with padded factories -/

section PadStamp

variable (F : Fac) {c : ℕ}

theorem span_pads (t : Fin F.D) :
    Span (fun y => padRk F c y.1) ((List.finRange c).map (fun i =>
      ((Sum.inr (t, i) : F.L ⊕ (Fin F.D × Fin c)), Op.wait F.out))) (t.val * c)
      ((t.val + 1) * c) := by
  rw [List.map_eq_flatMap]
  have h := Span.flatMap_finRange (g := fun y : (F.L ⊕ (Fin F.D × Fin c)) × Op F.Q =>
    padRk F c y.1) 1 c (t.val * c) (fun i => [((Sum.inr (t, i) : F.L ⊕ (Fin F.D × Fin c)),
      Op.wait F.out)]) fun i => by
    refine ⟨List.isChain_singleton _, fun y hy => ?_, fun y hy => ?_, fun h => by simp at h⟩
    · simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
      subst hy
      change c * t.val + i.val = t.val * c + i.val * 1
      ring
    · simp only [List.getLast?_singleton, Option.mem_def, Option.some.injEq] at hy
      subst hy
      change c * t.val + i.val + 1 = t.val * c + (i.val + 1) * 1
      ring
  rw [show (t.val + 1) * c = t.val * c + c * 1 by ring]
  exact h

theorem span_padBlk (hc : 0 < c) (t : Fin F.D) :
    Span (fun y => padRk F c y.1) (padBlk F c t) (t.val * c) ((t.val + 1) * c) := by
  refine Span.prepend_const (fun x hx => ?_) (span_pads F t) ?_
  · obtain ⟨x0, hx0, rfl⟩ := List.mem_map.mp hx
    change c * F.rk x0.1 = t.val * c
    rw [rk_of_mem_filter F hx0, Nat.mul_comm]
  · rw [Ne, List.map_eq_nil_iff, List.finRange_eq_nil_iff]
    omega

/-- **The padded factory is time stamped from `0` to `c D`.** -/
theorem span_padProg (hc : 0 < c) :
    Span (fun y => padRk F c y.1) (padProg F c) 0 (F.D * c) := by
  have h := Span.flatMap_finRange c F.D 0 (padBlk F c) fun t => by
    simpa using span_padBlk F hc t
  unfold padProg
  simpa using h

variable (hc : 0 < c) {Out Rm : Type} [Fintype Rm] [DecidableEq Rm] (A : FCircuit Out)
  (M : MagicIn A Rm)

omit [DecidableEq Rm] in
theorem span_facBlk (k : Fin (Fintype.card Rm)) :
    Span (fun y => compRk A (F.pad c hc) y.1) (facBlk A M (F.pad c hc) k)
      (k.val * (c * F.D)) ((k.val + 1) * (c * F.D)) := by
  have h := (span_padProg F hc).shift (k.val * (c * F.D))
  have e : (fun y : ((Rm × (F.pad c hc).L) ⊕ A.C.L) × Op (A.C.Q ⊕ (Rm × F.Q)) =>
      compRk A (F.pad c hc) y.1) ∘ (fun x : (F.pad c hc).L × Op (F.pad c hc).Q =>
        ((Sum.inl ((eR (Rm := Rm)).symm k, x.1) : (Rm × (F.pad c hc).L) ⊕ A.C.L),
          x.2.map (gr A M (F.pad c hc) ((eR (Rm := Rm)).symm k))
            (gr_injective A M (F.pad c hc) _))) =
      fun y => padRk F c y.1 + k.val * (c * F.D) := by
    funext y
    simp only [Function.comp_apply, compRk, Sum.elim_inl, Equiv.apply_symm_apply]
    change k.val * (c * F.D) + padRk F c y.1 = _
    ring
  rw [zero_add, show F.D * c + k.val * (c * F.D) = (k.val + 1) * (c * F.D) by ring] at h
  exact (Span.of_eq e.symm h).map _

/-- **The composite with padded factories is time stamped**, if the consumer is and starts at
the time `0`. -/
theorem fStamped_comp_pad (hT : FStamped A) (h0 : ∀ y ∈ A.C.prog.head?, A.rk y.1 = 0) :
    FStamped (comp A M (F.pad c hc)) ∧
      ∀ y ∈ (comp A M (F.pad c hc)).C.prog.head?, (comp A M (F.pad c hc)).rk y.1 = 0 := by
  have hF := Span.flatMap_finRange (c * F.D) (Fintype.card Rm) 0 (facBlk A M (F.pad c hc))
    fun k => by simpa using span_facBlk F hc A M k
  rw [zero_add] at hF
  have hC : List.IsChain (TStep fun y : ((Rm × (F.pad c hc).L) ⊕ A.C.L) ×
      Op (A.C.Q ⊕ (Rm × F.Q)) => compRk A (F.pad c hc) y.1)
      (consBlk (Rm := Rm) A (F.pad c hc)) := by
    refine (List.isChain_map _).mpr (hT.imp fun {x y} hxy => ?_)
    obtain ⟨h1, h2⟩ := hxy
    change Fintype.card Rm * (F.pad c hc).D + A.rk x.1 ≤
        Fintype.card Rm * (F.pad c hc).D + A.rk y.1 ∧ Fintype.card Rm * (F.pad c hc).D + A.rk y.1 ≤
        Fintype.card Rm * (F.pad c hc).D + A.rk x.1 + 1
    omega
  have hhead : ∀ y ∈ (consBlk (Rm := Rm) A (F.pad c hc)).head?,
      compRk A (F.pad c hc) y.1 = Fintype.card Rm * (c * F.D) := by
    intro y hy
    obtain ⟨y0, hy0, rfl⟩ := mem_head?_map _ _ hy
    change Fintype.card Rm * (c * F.D) + A.rk y0.1 = _
    rw [h0 y0 hy0, add_zero]
  refine ⟨List.IsChain.append hF.chain hC fun x hx y hy => ?_, fun y hy => ?_⟩
  · have h1 := hF.last x hx
    have h2 := hhead y hy
    change compRk A (F.pad c hc) x.1 ≤ compRk A (F.pad c hc) y.1 ∧
      compRk A (F.pad c hc) y.1 ≤ compRk A (F.pad c hc) x.1 + 1
    omega
  · change y ∈ ((List.finRange (Fintype.card Rm)).flatMap (facBlk A M (F.pad c hc)) ++
      consBlk (Rm := Rm) A (F.pad c hc)).head? at hy
    rcases hP : (List.finRange (Fintype.card Rm)).flatMap (facBlk A M (F.pad c hc)) with
      _ | ⟨z, P⟩
    · rw [hP, List.nil_append] at hy
      rw [hP] at hF
      have := hF.nil rfl
      change compRk A (F.pad c hc) y.1 = 0
      rw [hhead y hy, ← this]
    · rw [hP] at hy hF
      simp only [List.cons_append, List.head?_cons, Option.mem_def, Option.some.injEq] at hy
      subst hy
      exact hF.head z (by simp)

/-- **The composite with padded factories and input waits on the leaves is time stamped.** -/
theorem fStamped_compW_pad (hT : FStamped A) (h0 : ∀ y ∈ A.C.prog.head?, A.rk y.1 = 0) :
    FStamped (compW A M (F.pad c hc)) :=
  fStamped_withWaits (fStamped_comp_pad F hc A M hT h0).1 (fStamped_comp_pad F hc A M hT h0).2 _

/-- **The padded factory has latency `c`**: its corrections wait `c` time steps. -/
theorem facLatent_pad : FacLatent (F.pad c hc) c := by
  intro r r' l h
  rcases l with l | l
  · exact F.flags _ _ l fun j hj => h (Sum.inl j) (by
      change c * F.rk j + c ≤ c * F.rk l
      have := Nat.mul_le_mul_left c (Nat.succ_le_of_lt hj)
      rw [Nat.mul_succ] at this
      exact this)
  · rfl

end PadStamp

/-! ### Slow measurements with distilled magic states: physical latency -/

section Main

@[simp] theorem _root_.DistillTower.Fac.pad_dep (F : Fac) (c : ℕ) (hc : 0 < c) :
    (F.pad c hc).dep = F.dep := rfl

/-- **The locations of a padded factory**: those of `F` and `c` waits per time step. -/
theorem card_pad_L (F : Fac) {c : ℕ} (hc : 0 < c) :
    Fintype.card (F.pad c hc).L = Fintype.card F.L + F.D * c := by
  change Fintype.card (F.L ⊕ (Fin F.D × Fin c)) = _
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

/-- **The time steps of `r` rounds of distillation**: `12 (15 ^ r - 1) / 14`. -/
theorem D_depth : ∀ r, 14 * (Fac.depth r).D + 12 = 12 * 15 ^ r
  | 0 => rfl
  | r + 1 => by
    have ih := D_depth r
    have e : (Fac.depth (r + 1)).D = 15 * (Fac.depth r).D + 12 := rfl
    rw [e, pow_succ]
    omega

theorem head_withWaits {Out R : Type} [Fintype R] [DecidableEq R] [Nonempty R]
    {B : FCircuit Out} (ι : R → B.C.Q) :
    ∀ y ∈ (MInj.withWaits B ι).C.prog.head?, (MInj.withWaits B ι).rk y.1 = 0 := by
  intro y hy
  have : Nonempty (MInj.waitPre ι).Lp := ‹Nonempty R›
  have hne : ((MInj.waitPre ι).prog.map fun x : (MInj.waitPre ι).Lp × Op B.C.Q =>
      ((Sum.inl x.1 : (MInj.waitPre ι).Lp ⊕ B.C.L), x.2)) ≠ [] := by
    rw [Ne, List.map_eq_nil_iff, ← List.length_eq_zero_iff, Pre.length_prog]
    exact Fintype.card_ne_zero
  change y ∈ ((MInj.waitPre ι).prog.map (fun x : (MInj.waitPre ι).Lp × Op B.C.Q =>
    ((Sum.inl x.1 : (MInj.waitPre ι).Lp ⊕ B.C.L), x.2)) ++
    B.C.prog.map (fun x : B.C.L × Op B.C.Q =>
      ((Sum.inr x.1 : (MInj.waitPre ι).Lp ⊕ B.C.L), x.2))).head? at hy
  rw [List.head?_append_of_ne_nil _ hne] at hy
  obtain ⟨y0, -, rfl⟩ := mem_head?_map _ _ hy
  rfl

variable {Out Rm : Type} [Fintype Out] [DecidableEq Out] [Fintype Rm] [DecidableEq Rm]
  (A : FCircuit Out) (M : MagicIn A Rm) (F : Fac) {c : ℕ} (hc : 0 < c)

omit [Fintype Out] [DecidableEq Out] in
/-- **Physical latency at every level of the distilled tower with slow factories**: if the
consumer `A` is time stamped from the time `0` and has latency `c ≥ 1`, then with the factories
padded by `c - 1` idle time steps (`Fac.pad`, latency `c`) the controller of every level `n`
reads, at a physical location `s`, only the outcomes of the locations at least `c` positions
before `s` (the encoders of the raw magic states, the factories, their idle waits and the
consumer all being locations of the program). -/
theorem posLatent_dlv_pad (hT : FStamped A) (h0 : ∀ y ∈ A.C.prog.head?, A.rk y.1 = 0)
    (hA : FLatent A c) (n : ℕ) :
    PosLatent (dlv A M (F.pad c hc) n).B
      (fun r => (dlv A M (F.pad c hc) n).hadK ((dlv A M (F.pad c hc) n).dec r))
      (fun r => (dlv A M (F.pad c hc) n).phK ((dlv A M (F.pad c hc) n).dec r)) c :=
  posLatent_jlevel (compMagic A M (F.pad c hc)) isDensity_sigmaT
    (fStamped_compW_pad F hc A M hT h0) hc (fLatent_compW A M _ hA (facLatent_pad F hc)) n

/-- **Theorem 14.7 with magic states distilled inside the tower and slow measurements, physical
form** (Gottesman, Section 15.3.2, pp. 289–291, with Sections 13.4 and 14.7). Let the consumer
`A` be time stamped from `0` with measurement latency `c ≥ 1`, and pad the factory `F` by `c - 1`
idle time steps. Then the controller of the level `n` has physical latency `c` (every
measurement, in the consumer, in the factories and in the EC gadgets of every level, may take `c`
locations to deliver its outcome), and under every local stochastic Pauli noise of rate
`p ≤ p_th / 2`, the idle waits of the factories included, the outcome distribution is within
`dBound` of that of `A` on perfect magic states. -/
theorem distill_slow_statDist_le (hT : FStamped A) (h0 : ∀ y ∈ A.C.prog.head?, A.rk y.1 = 0)
    (hA : FLatent A c) (n : ℕ) {I : Type} [Fintype I]
    (ν : AdvNoise (snoisy (dlv A M (F.pad c hc) n).B) I) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p ≤ towerThreshold / 2) (hν : ∀ L, ν.rate L ≤ p) :
    PosLatent (dlv A M (F.pad c hc) n).B
        (fun r => (dlv A M (F.pad c hc) n).hadK ((dlv A M (F.pad c hc) n).dec r))
        (fun r => (dlv A M (F.pad c hc) n).phK ((dlv A M (F.pad c hc) n).dec r)) c ∧
      totalVariationDistance (fun x => ∑ i, ν.w i * (dlv A M (F.pad c hc) n).physLaw
          (ν.real i).val x)
        (A.adaptLaw (MInj.embed M.ι sigmaT)) ≤ dBound A M (F.pad c hc) n p :=
  ⟨posLatent_dlv_pad A M F hc hT h0 hA n, distill_le A M _ n ν hp0 hp hν⟩

/-- **Slow measurements with distilled magic states, to any accuracy**: for a consumer time
stamped from `0` with latency `c ≥ 1` and `p < p_th / 2`, there are `r` and `n` such that the
level `n` of the tower with `r`-round factories padded by `c - 1` idle time steps has a
controller of physical latency `c` and is within `ε` of the outcome distribution of `A` on
perfect magic states under every local stochastic Pauli noise of rate at most `p`. -/
theorem distill_slow_lt (hT : FStamped A) (h0 : ∀ y ∈ A.C.prog.head?, A.rk y.1 = 0)
    (hA : FLatent A c) {p ε : ℝ} (hp0 : 0 ≤ p) (hp : p < towerThreshold / 2) (hε : 0 < ε) :
    ∃ r n : ℕ, PosLatent (dlv A M ((Fac.depth r).pad c hc) n).B
        (fun ρ => (dlv A M ((Fac.depth r).pad c hc) n).hadK
          ((dlv A M ((Fac.depth r).pad c hc) n).dec ρ))
        (fun ρ => (dlv A M ((Fac.depth r).pad c hc) n).phK
          ((dlv A M ((Fac.depth r).pad c hc) n).dec ρ)) c ∧
      ∀ {I : Type} [Fintype I]
        (ν : AdvNoise (snoisy (dlv A M ((Fac.depth r).pad c hc) n).B) I), (∀ L, ν.rate L ≤ p) →
        totalVariationDistance (fun x => ∑ i, ν.w i * (dlv A M ((Fac.depth r).pad c hc) n).physLaw
          (ν.real i).val x) (A.adaptLaw (MInj.embed M.ι sigmaT)) < ε := by
  obtain ⟨r, n, h⟩ := exists_depth_level (Rm := Rm)
    (fun r => Fintype.card (compW A M ((Fac.depth r).pad c hc)).C.L) hp0 hp hε
  refine ⟨r, n, posLatent_dlv_pad A M _ hc hT h0 hA n, fun ν hν =>
    (distill_le A M _ n ν hp0 hp.le hν).trans_lt ?_⟩
  unfold dBound
  rwa [Fac.pad_dep, Fac.dep_depth]

end Main

/-! ### Example: the `T` gate with a delayed correction and slow factories -/

section Example

theorem tInjD_waits_head :
    ∀ y ∈ (MInj.withWaits tInjD tMag).C.prog.head?, (MInj.withWaits tInjD tMag).rk y.1 = 0 :=
  head_withWaits (B := tInjD) tMag

/-- **Non-vacuity of physical latency with distilled magic states**: the `T` gate by injection
with its `S` correction two time steps after the measurement, its magic state distilled by `r`
rounds of 15-to-1 factories padded by one idle time step per step (every correction inside the
factories waits two time steps, the idle waits being noisy locations), the raw magic states
injected at every level. The controller of every level has physical latency `2`, and the outcome
distribution is within `|L| p_th (p / p_th) ^ (2 ^ n) + 105 ^ (2 ^ r - 1) (37 p) ^ (2 ^ r)` of
`((2 + √2) / 4, (2 - √2) / 4)`. -/
theorem tInjD_distilled_slow (r n : ℕ) {I : Type} [Fintype I]
    (ν : AdvNoise (snoisy (dlv (MInj.withWaits tInjD tMag) tMagicDD
      ((Fac.depth r).pad 2 two_pos) n).B) I) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p ≤ towerThreshold / 2) (hν : ∀ L, ν.rate L ≤ p) :
    PosLatent (dlv (MInj.withWaits tInjD tMag) tMagicDD ((Fac.depth r).pad 2 two_pos) n).B
        (fun ρ => (dlv (MInj.withWaits tInjD tMag) tMagicDD ((Fac.depth r).pad 2 two_pos) n).hadK
          ((dlv (MInj.withWaits tInjD tMag) tMagicDD ((Fac.depth r).pad 2 two_pos) n).dec ρ))
        (fun ρ => (dlv (MInj.withWaits tInjD tMag) tMagicDD ((Fac.depth r).pad 2 two_pos) n).phK
          ((dlv (MInj.withWaits tInjD tMag) tMagicDD ((Fac.depth r).pad 2 two_pos) n).dec ρ))
        2 ∧
      totalVariationDistance (fun x => ∑ i, ν.w i * (dlv (MInj.withWaits tInjD tMag) tMagicDD
          ((Fac.depth r).pad 2 two_pos) n).physLaw (ν.real i).val x)
        (fun x => if x then (2 - Real.sqrt 2) / 4 else (2 + Real.sqrt 2) / 4) ≤
      Fintype.card (compW (MInj.withWaits tInjD tMag) tMagicDD
          ((Fac.depth r).pad 2 two_pos)).C.L *
          (towerThreshold * (p / towerThreshold) ^ (2 ^ n)) +
        105 ^ (2 ^ r - 1) * (37 * p) ^ (2 ^ r) := by
  obtain ⟨h1, h2⟩ := distill_slow_statDist_le _ tMagicDD (Fac.depth r) two_pos
    fStamped_tInjD_waits tInjD_waits_head fLatent_tInjD_waits n ν hp0 hp hν
  refine ⟨h1, ?_⟩
  rw [tInjD_waits_adaptLaw] at h2
  unfold dBound at h2
  rw [Fac.pad_dep, Fac.dep_depth] at h2
  simpa using h2

end Example

end DRec
