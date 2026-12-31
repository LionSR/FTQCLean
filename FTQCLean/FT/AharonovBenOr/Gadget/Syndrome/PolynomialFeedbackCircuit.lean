/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Syndrome.PolynomialCorrection

/-!
# Bounded-arity coherent polynomial recovery feedback

A serialized arithmetic circuit evaluates a finite raw-record table by
testing one row at a time. Each row computes a product of linear selectors
on separate prefix-product qudits, applies the prescribed data shifts, and
uncomputes that product. All addresses denote individual qudits.

The compiler consumes a finite table of constants. It models ideal gates
and clean allocated workspace as in §4.2 of Aharonov–Ben-Or.
-/

open scoped Matrix
open Matrix FTQCLean.ReversibleArithmetic

namespace FTQCLean.AharonovBenOr

variable {p : ℕ} [Fact p.Prime]

/-- The one-, two-, and three-qudit arithmetic gates of the schedule.
Distinctness witnesses rule out using one site in multiple gate ports. -/
inductive FeedbackGate (S : Type) (p : ℕ)
  | shift (target : S) (amount : ZMod p)
  | sum (control target : S) (distinct : control ≠ target)
  | multiplyAdd (left right target : S)
      (controlsDistinct : left ≠ right) (leftDistinct : left ≠ target)
      (rightDistinct : right ≠ target)

/-- A word of `DitWord`s indexed by `I`: a raw (undecoded) record. -/
abbrev Raw (I : Type) (p : ℕ) := I → DitWord I p

namespace FeedbackGate

variable {S : Type} [DecidableEq S]

def target : FeedbackGate S p → S
  | .shift t _ | .sum _ t _ | .multiplyAdd _ _ t _ _ _ => t

/-- Every input/output port of this physical gate, including its controls. -/
def ports : FeedbackGate S p → Finset S
  | .shift t _ => {t}
  | .sum c t _ => {c, t}
  | .multiplyAdd l r t _ _ _ => {l, r, t}

omit [Fact p.Prime] in
theorem target_mem_ports (g : FeedbackGate S p) : g.target ∈ g.ports := by
  cases g <;> simp [ports, target]

def offset : FeedbackGate S p → (S → ZMod p) → ZMod p
  | .shift _ a => fun _ => a
  | .sum c _ _ => fun x => x c
  | .multiplyAdd l r _ _ _ _ => fun x => x l * x r

private theorem offset_update (g : FeedbackGate S p) (x : S → ZMod p) (a : ZMod p) :
    g.offset (Function.update x g.target a) = g.offset x := by
  cases g with
  | shift => rfl
  | sum c t h => simp [offset, target, h]
  | multiplyAdd l r t hlr hlt hrt => simp [offset, target, hlt, hrt]

/-- Exact basis permutation of one physical arithmetic gate. -/
def perm (g : FeedbackGate S p) : Equiv.Perm (S → ZMod p) where
  toFun x := Function.update x g.target (x g.target + g.offset x)
  invFun x := Function.update x g.target (x g.target - g.offset x)
  left_inv x := by simp [offset_update, Function.update_idem]
  right_inv x := by simp [offset_update, Function.update_idem]

@[simp] theorem perm_apply (g : FeedbackGate S p) (x : S → ZMod p) :
    g.perm x = Function.update x g.target (x g.target + g.offset x) := rfl

@[simp] theorem perm_symm_apply (g : FeedbackGate S p) (x : S → ZMod p) :
    g.perm.symm x = Function.update x g.target (x g.target - g.offset x) := rfl

theorem sum_perm_eq (c t : S) (h : c ≠ t) :
    (FeedbackGate.sum c t h : FeedbackGate S p).perm = QuditClifford.sumEquiv c t h := by
  ext x s
  rfl

/-- Evaluate a chronological list of addressed gates. -/
def schedulePerm : List (FeedbackGate S p) → Equiv.Perm (S → ZMod p)
  | [] => Equiv.refl _
  | g :: gs => g.perm.trans (schedulePerm gs)

@[simp] theorem schedulePerm_nil (x : S → ZMod p) :
    schedulePerm ([] : List (FeedbackGate S p)) x = x := rfl

@[simp] theorem schedulePerm_cons (g : FeedbackGate S p) (gs : List (FeedbackGate S p))
    (x : S → ZMod p) : schedulePerm (g :: gs) x = schedulePerm gs (g.perm x) := rfl

theorem schedulePerm_append (as bs : List (FeedbackGate S p)) (x : S → ZMod p) :
    schedulePerm (as ++ bs) x = schedulePerm bs (schedulePerm as x) := by
  induction as generalizing x with
  | nil => rfl
  | cons g gs ih => simp [ih]

theorem schedulePerm_replicate (n : ℕ) (g : FeedbackGate S p) (x : S → ZMod p) :
    schedulePerm (List.replicate n g) x =
      Function.update x g.target (x g.target + (n : ZMod p) * g.offset x) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, schedulePerm_cons, ih, perm_apply, offset_update,
      Function.update_self, Function.update_idem, Nat.cast_succ]
    congr 1
    ring

/-- The inverse of a shift is a shift. The inverse of either controlled
addition uses p - 1 forward gates, with exactly the same physical ports. -/
def undo : FeedbackGate S p → List (FeedbackGate S p)
  | .shift t a => [.shift t (-a)]
  | .sum c t h => List.replicate (p - 1) (.sum c t h)
  | .multiplyAdd l r t hlr hlt hrt =>
      List.replicate (p - 1) (.multiplyAdd l r t hlr hlt hrt)

private theorem cast_prime_sub_one : ((p - 1 : ℕ) : ZMod p) = -1 := by
  rw [Nat.cast_sub (Fact.out : Nat.Prime p).one_le, ZMod.natCast_self, Nat.cast_one, zero_sub]

private theorem schedulePerm_undo (g : FeedbackGate S p) (x : S → ZMod p) :
    schedulePerm g.undo x = g.perm.symm x := by
  cases g with
  | shift => simp [undo, target, offset, sub_eq_add_neg]
  | sum | multiplyAdd =>
    simp only [undo, schedulePerm_replicate, perm_symm_apply, cast_prime_sub_one,
      neg_mul, one_mul, ← sub_eq_add_neg]

/-- Uncompute using only the forward gate alphabet. -/
def undoSchedule : List (FeedbackGate S p) → List (FeedbackGate S p)
  | [] => []
  | g :: gs => undoSchedule gs ++ g.undo

theorem schedulePerm_undoSchedule (gs : List (FeedbackGate S p)) (x : S → ZMod p) :
    schedulePerm (undoSchedule gs) x = (schedulePerm gs).symm x := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    rw [undoSchedule, schedulePerm_append, ih, schedulePerm_undo]
    rfl

end FeedbackGate

namespace FeedbackCircuit

variable {I : Type} [DecidableEq I]

/-- Data and raw words occupy disjoint banks. Every prefix product has
its own site, and two further sites are reused for a factor and a constant. -/
inductive Site (I : Type) (n : ℕ)
  | data (i : I)
  | raw (i : I)
  | product (j : Fin (n + 1))
  | factor
  | coefficient
  deriving DecidableEq

def Site.address {n : ℕ} : Site I n ≃ I ⊕ I ⊕ Fin (n + 1) ⊕ Fin 2 where
  toFun
    | .data i => .inl i
    | .raw i => .inr (.inl i)
    | .product j => .inr (.inr (.inl j))
    | .factor => .inr (.inr (.inr 0))
    | .coefficient => .inr (.inr (.inr 1))
  invFun
    | .inl i => .data i
    | .inr (.inl i) => .raw i
    | .inr (.inr (.inl j)) => .product j
    | .inr (.inr (.inr k)) => if k = 0 then .factor else .coefficient
  left_inv s := by cases s <;> rfl
  right_inv s := by
    rcases s with i | i | j | k
    · rfl
    · rfl
    · rfl
    · fin_cases k <;> rfl

instance {n : ℕ} [Fintype I] : Fintype (Site I n) :=
  Fintype.ofEquiv _ Site.address.symm

omit [DecidableEq I] in
theorem Site.card {n : ℕ} [Fintype I] :
    Fintype.card (Site I n) = 2 * Fintype.card I + n + 3 := by
  rw [Fintype.card_congr (Site.address (I := I))]
  simp only [Fintype.card_sum, Fintype.card_fin]
  omega

abbrev Gates (I : Type) (p n : ℕ) := List (FeedbackGate (Site I n) p)

/-- Basis embedding for clean allocated workspace. -/
def clean {n : ℕ} (data raw : DitWord I p) : Site I n → ZMod p
  | .data i => data i
  | .raw i => raw i
  | .product _ | .factor | .coefficient => 0


open FeedbackGate

variable {n : ℕ}

private def comparisonFactor (key raw : DitWord I p) (ij : I × ZMod p) : ZMod p :=
  if ij.2 = key ij.1 then 1 else raw ij.1 - ij.2

private def factorPreparation (ij : I × ZMod p) : Gates I p n :=
  [.sum (.raw ij.1) .factor (by intro h; cases h), .shift .factor (-ij.2)]

omit [DecidableEq I] in
private theorem product_sites_ne (j : Fin n) :
    (Site.product j.castSucc : Site I n) ≠ Site.product j.succ := by
  intro h
  have hv := congrArg Fin.val (Site.product.inj h)
  change j.val = j.val + 1 at hv
  omega

/-- Multiply the jth prefix into a fresh site. When the factor is one,
a SUM into the new prefix site suffices. -/
private def prefixStep (key : DitWord I p) (ij : I × ZMod p) (j : Fin n) : Gates I p n :=
  let distinct : (Site.product j.castSucc : Site I n) ≠ Site.product j.succ := product_sites_ne j
  if ij.2 = key ij.1 then
    [.sum (.product j.castSucc) (.product j.succ) distinct]
  else
    let prepare := factorPreparation (n := n) ij
    prepare ++ [.multiplyAdd (.product j.castSucc) .factor (.product j.succ)
      (by intro h; cases h) distinct (by intro h; cases h)] ++ undoSchedule prepare

private theorem factorPreparation_apply (ij : I × ZMod p) (x : Site I n → ZMod p) :
    schedulePerm (factorPreparation ij) x =
      Function.update x .factor (x .factor + x (.raw ij.1) - ij.2) := by
  simp [factorPreparation, target, offset, sub_eq_add_neg]

private theorem prefixStep_apply (key raw : DitWord I p) (ij : I × ZMod p)
    (j : Fin n) (x : Site I n → ZMod p)
    (hraw : x (.raw ij.1) = raw ij.1) (hf : x .factor = 0) (hj : x (.product j.succ) = 0) :
    schedulePerm (prefixStep key ij j) x =
      Function.update x (.product j.succ)
        (x (.product j.castSucc) * comparisonFactor key raw ij) := by
  unfold prefixStep comparisonFactor
  split_ifs with h
  · simp [target, offset, hj]
  · simp only [schedulePerm_append, schedulePerm_undoSchedule, schedulePerm_cons,
      schedulePerm_nil, perm_apply, target, offset]
    apply (schedulePerm (factorPreparation (n := n) ij)).injective
    rw [Equiv.apply_symm_apply, factorPreparation_apply, factorPreparation_apply]
    simp only [Function.update_of_ne (show Site.raw ij.1 ≠ Site.product j.succ by nofun),
      Function.update_self, hraw, hf, zero_add]
    funext s
    by_cases hs : s = .factor
    · subst s
      simp [hf]
    · by_cases ht : s = .product j.succ
      · subst s
        simp [hs, hj]
      · simp [hs, ht]

/-- First j stages of the comparison product. The product at address zero
starts at one. All later products initially occupy zero qudits. -/
private def prefixSchedule (coords : Fin n → I × ZMod p) (key : DitWord I p) :
    (j : ℕ) → j ≤ n → Gates I p n
  | 0, _ => [.shift (.product 0) 1]
  | j + 1, hj => prefixSchedule coords key j (by omega) ++
      prefixStep key (coords ⟨j, hj⟩) ⟨j, hj⟩

private def prefixValue (coords : Fin n → I × ZMod p) (key raw : DitWord I p) :
    (j : ℕ) → j ≤ n → ZMod p
  | 0, _ => 1
  | j + 1, hj => prefixValue coords key raw j (by omega) *
      comparisonFactor key raw (coords ⟨j, hj⟩)

/-- Expected state after the first j comparison factors. -/
private def prefixState (coords : Fin n → I × ZMod p) (key data raw : DitWord I p)
    (j : ℕ) (hj : j ≤ n) : Site I n → ZMod p
  | .data i => data i
  | .raw i => raw i
  | .product k => if hk : k.val ≤ j then prefixValue coords key raw k (hk.trans hj) else 0
  | .factor | .coefficient => 0

private theorem prefixSchedule_apply (coords : Fin n → I × ZMod p) (key data raw : DitWord I p)
    (j : ℕ) (hj : j ≤ n) :
    schedulePerm (prefixSchedule coords key j hj) (clean data raw) =
      prefixState coords key data raw j hj := by
  induction j with
  | zero =>
    funext s
    cases s with
    | data | raw | factor | coefficient => simp [prefixSchedule, clean, prefixState, target, offset]
    | product k =>
      by_cases hk : k = 0
      · subst k
        simp [prefixSchedule, clean, prefixState, prefixValue, target, offset]
      · have hv : ¬ k.val ≤ 0 := by
          intro h
          apply hk
          apply Fin.ext
          simpa using h
        simp [prefixSchedule, clean, prefixState, target, offset, hk, hv]
  | succ j ih =>
    rw [prefixSchedule, schedulePerm_append, ih]
    let t : Fin n := ⟨j, hj⟩
    rw [prefixStep_apply key raw (coords t) t _ rfl rfl (by
      simp [prefixState, t])]
    funext s
    cases s with
    | data | raw | factor | coefficient => simp [prefixState]
    | product k =>
      by_cases hk : k = t.succ
      · subst k
        simp [prefixState, prefixValue, t]
      · have hcases : k.val ≤ j + 1 ↔ k.val ≤ j := by
          have hne : k.val ≠ j + 1 := fun h => hk (Fin.ext h)
          omega
        simp [prefixState, hk, hcases]

omit [DecidableEq I] in
private theorem prefixValue_eq_product (coords : Fin n → I × ZMod p)
    (key raw : DitWord I p) (j : ℕ) (hj : j ≤ n) :
    prefixValue coords key raw j hj =
      ∏ t : Fin j, comparisonFactor key raw (coords (t.castLE hj)) := by
  induction j with
  | zero => simp [prefixValue]
  | succ j ih =>
    rw [prefixValue, Fin.prod_univ_castSucc, ih]
    rfl


private def addData (x : Site I n → ZMod p) (δ : DitWord I p) : Site I n → ZMod p
  | .data i => x (.data i) + δ i
  | .raw i => x (.raw i)
  | .product j => x (.product j)
  | .factor => x .factor
  | .coefficient => x .coefficient

omit [DecidableEq I] in
private theorem addData_zero (x : Site I n → ZMod p) : addData x 0 = x := by
  funext s
  cases s <;> simp [addData]

omit [DecidableEq I] in
private theorem addData_add (x : Site I n → ZMod p) (δ ε : DitWord I p) :
    addData (addData x δ) ε = addData x (δ + ε) := by
  funext s
  cases s <;> simp [addData, add_assoc]

private def updateCoordinate (i : I) (a : ZMod p) : Gates I p n :=
  [.shift .coefficient a,
    .multiplyAdd (.product (Fin.last n)) .coefficient (.data i)
      (by intro h; cases h) (by intro h; cases h) (by intro h; cases h),
    .shift .coefficient (-a)]

private theorem updateCoordinate_apply (x : Site I n → ZMod p) (i : I) (a : ZMod p)
    (hc : x .coefficient = 0) :
    schedulePerm (updateCoordinate i a) x =
      addData x (Pi.single i (x (.product (Fin.last n)) * a)) := by
  simp only [updateCoordinate, schedulePerm_cons, schedulePerm_nil, perm_apply, target, offset]
  funext s
  cases s with
  | coefficient => simp [hc, addData]
  | factor | raw | product => simp [addData]
  | data k =>
    by_cases hk : k = i
    · subst k
      simp [hc, addData]
    · have hh : Site.data k ≠ (Site.data i : Site I n) := fun h => hk (Site.data.inj h)
      simp [hc, hh, hk, addData]

private theorem updates_apply (x : Site I n → ZMod p) (ys : List I) (a : DitWord I p)
    (hc : x .coefficient = 0) :
    schedulePerm (ys.flatMap fun i => updateCoordinate i (a i)) x =
      addData x ((ys.map fun i => Pi.single i (x (.product (Fin.last n)) * a i)).sum) := by
  induction ys generalizing x with
  | nil => simp [addData_zero]
  | cons i ys ih =>
    rw [List.flatMap_cons, schedulePerm_append, updateCoordinate_apply x i (a i) hc,
      ih (addData x (Pi.single i (x (.product (Fin.last n)) * a i))) hc, addData_add]
    simp only [List.map_cons, List.sum_cons, addData]

variable [Fintype I]

/-- The same product-bank layout is reused for every row. -/
abbrev factorCount (I : Type) (p : ℕ) [Fintype I] [NeZero p] : ℕ := Fintype.card (I × ZMod p)

private noncomputable def factorOrder : Fin (factorCount I p) ≃ I × ZMod p :=
  (Fintype.equivFin _).symm

/-- Its value on the matching record, used to normalize the selector. -/
noncomputable def selectorScale (key : DitWord I p) : ZMod p :=
  ∏ ij : I × ZMod p, comparisonFactor key key ij

omit [DecidableEq I] in
private theorem selectorScale_ne_zero (key : DitWord I p) : selectorScale key ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro ij _
  unfold comparisonFactor
  split_ifs with h
  · exact one_ne_zero
  · exact sub_ne_zero.mpr (Ne.symm h)

omit [DecidableEq I] in
private theorem prefixValue_full (key raw : DitWord I p) :
    prefixValue factorOrder key raw (factorCount I p) (le_refl _) =
      if raw = key then selectorScale key else 0 := by
  rw [prefixValue_eq_product]
  change (∏ t, comparisonFactor key raw (factorOrder t)) = _
  rw [factorOrder.prod_comp]
  by_cases h : raw = key
  · simp [h, selectorScale]
  · rw [ite_eq_right h]
    have hex : ∃ i, raw i ≠ key i := by
      by_contra! hall
      exact h (funext hall)
    obtain ⟨i, hi⟩ := hex
    apply Finset.prod_eq_zero (Finset.mem_univ (i, raw i))
    simp [comparisonFactor, hi]

private noncomputable def compareSchedule (key : DitWord I p) : Gates I p (factorCount I p) :=
  prefixSchedule factorOrder key (factorCount I p) (le_refl _)

private noncomputable def dataUpdates (key offsetWord : DitWord I p) : Gates I p (factorCount I p)
    :=
  (Finset.univ : Finset I).toList.flatMap fun i =>
    updateCoordinate i (offsetWord i / selectorScale key)

private theorem dataUpdates_apply (key offsetWord : DitWord I p)
    (x : Site I (factorCount I p) → ZMod p) (hc : x .coefficient = 0) :
    schedulePerm (dataUpdates key offsetWord) x =
      addData x (fun i => x (.product (Fin.last (factorCount I p))) *
        (offsetWord i / selectorScale key)) := by
  rw [dataUpdates, updates_apply _ _ _ hc, Finset.sum_map_toList]
  congr 1
  funext i
  rw [Finset.sum_apply, Finset.sum_eq_single i]
  · exact Pi.single_eq_same i _
  · intro j _ hji
    exact Pi.single_eq_of_ne (Ne.symm hji) _
  · simp

/-- The explicitly addressed one-dit wait after the comparison can be
replaced by a local shift. Zero gives the ideal schedule. -/
noncomputable def rowWithSelectorShift (key offsetWord : DitWord I p) (a : ZMod p) :
    Gates I p (factorCount I p) :=
  let compute := compareSchedule key
  compute ++ [.shift (.product (Fin.last (factorCount I p))) a] ++
    dataUpdates key offsetWord ++ undoSchedule compute

/-- Select one raw record and add its prescribed offset, then uncompute. -/
noncomputable def rowSchedule (key offsetWord : DitWord I p) : Gates I p (factorCount I p) :=
  rowWithSelectorShift key offsetWord 0

private theorem compareSchedule_result (key data raw : DitWord I p) :
    schedulePerm (compareSchedule key) (clean data raw)
      (.product (Fin.last (factorCount I p))) =
      if raw = key then selectorScale key else 0 := by
  simp only [compareSchedule, prefixSchedule_apply, prefixState, Fin.val_last, le_refl,
    dite_true, prefixValue_full]

omit [Fintype I] in
private theorem rowShift_zero_apply (x : Site I n → ZMod p) (t : Site I n) :
    schedulePerm ([.shift t 0] : Gates I p n) x = x := by
  simp [target, offset]

/-- One row is coherent, changes data only on a matching record, and
restores every work qudit. No assumption is made about the input data. -/
theorem rowSchedule_apply (key offsetWord data raw : DitWord I p) :
    schedulePerm (rowSchedule key offsetWord) (clean data raw) =
      clean (data + if raw = key then offsetWord else 0) raw := by
  rw [rowSchedule, rowWithSelectorShift, schedulePerm_append, schedulePerm_undoSchedule,
    schedulePerm_append, schedulePerm_append, rowShift_zero_apply]
  apply (schedulePerm (compareSchedule key)).injective
  rw [Equiv.apply_symm_apply, dataUpdates_apply _ _ _ (by
    rw [compareSchedule, prefixSchedule_apply]; rfl), compareSchedule_result]
  have hδ : (fun i => (if raw = key then selectorScale key else 0) *
      (offsetWord i / selectorScale key)) = (if raw = key then offsetWord else 0) := by
    funext i
    by_cases h : raw = key
    · simp only [h, ite_true]
      exact mul_div_cancel₀ _ (selectorScale_ne_zero key)
    · simp [h]
  rw [hδ]
  simp only [compareSchedule, prefixSchedule_apply]
  funext s
  cases s <;> rfl

omit [Fact p.Prime] in
private theorem adjoint_preserves {S : Type} (e : Equiv.Perm (S → ZMod p))
    (s : S) (h : ∀ x, e x s = x s) (x : S → ZMod p) : e.symm x s = x s := by
  simpa using (h (e.symm x)).symm

omit [Fintype I] in
private theorem prefixStep_preserves_data (key : DitWord I p) (ij : I × ZMod p) (j : Fin n)
    (i : I) (x : Site I n → ZMod p) :
    schedulePerm (prefixStep key ij j) x (.data i) = x (.data i) := by
  have hf : ∀ x : Site I n → ZMod p, schedulePerm (factorPreparation ij) x (.data i) =
      x (.data i) := by intro y; simp [factorPreparation_apply]
  unfold prefixStep
  split
  · simp [target]
  · simp [schedulePerm_append, schedulePerm_undoSchedule, adjoint_preserves _ _ hf, target, hf]

omit [Fintype I] in
private theorem prefixSchedule_preserves_data (coords : Fin n → I × ZMod p) (key : DitWord I p)
    (j : ℕ) (hj : j ≤ n) (i : I) (x : Site I n → ZMod p) :
    schedulePerm (prefixSchedule coords key j hj) x (.data i) = x (.data i) := by
  induction j with
  | zero => simp [prefixSchedule, target]
  | succ j ih =>
    rw [prefixSchedule, schedulePerm_append, prefixStep_preserves_data, ih]

/-- Replacing the one-dit selector wait by this shift triggers the full
row on a nonmatching raw word. Later uncomputation does not undo the data
update. The statement intentionally makes no workspace claim after a fault. -/
theorem rowSelectorFault_data (key offsetWord data raw : DitWord I p) (hne : raw ≠ key)
    (i : I) :
    schedulePerm (rowWithSelectorShift key offsetWord (selectorScale key))
      (clean data raw) (.data i) = data i + offsetWord i := by
  have hdata : ∀ x, schedulePerm (compareSchedule key) x (.data i) = x (.data i) :=
    prefixSchedule_preserves_data factorOrder key (factorCount I p) (le_refl _) i
  rw [rowWithSelectorShift, schedulePerm_append, schedulePerm_undoSchedule,
    adjoint_preserves _ _ hdata, schedulePerm_append, schedulePerm_append]
  let x := schedulePerm (compareSchedule key) (clean data raw)
  have hc : x .coefficient = 0 := by
    simp [x, compareSchedule, prefixSchedule_apply, prefixState]
  have hi : x (.data i) = data i := by
    simp [x, compareSchedule, prefixSchedule_apply, prefixState]
  have hprod : x (.product (Fin.last (factorCount I p))) = 0 := by
    simpa [hne, x] using compareSchedule_result key data raw
  change schedulePerm (dataUpdates key offsetWord)
    (schedulePerm [.shift (.product (Fin.last (factorCount I p))) (selectorScale key)] x)
    (.data i) = _
  rw [dataUpdates_apply _ _ _ (by simp [target, hc])]
  simp only [addData, schedulePerm_cons, schedulePerm_nil, perm_apply, target, offset,
    Function.update_self, hprod, zero_add]
  rw [Function.update_of_ne (show Site.data i ≠ Site.product _ by nofun), hi,
    mul_div_cancel₀ _ (selectorScale_ne_zero key)]

/-- Serialize the finite offsets, with only one comparison workspace
resident at any time. Rows are compile-time data. -/
noncomputable def tableSchedule (offsetWord : DitWord I p → DitWord I p) :
    Gates I p (factorCount I p) :=
  (Finset.univ : Finset (DitWord I p)).toList.flatMap fun key =>
    rowSchedule key (offsetWord key)


omit [Fintype I] [DecidableEq I] in
private theorem prefix_initial_mem (coords : Fin n → I × ZMod p) (key : DitWord I p)
    (k : ℕ) (hk : k ≤ n) :
    (.shift (.product 0) 1 : FeedbackGate (Site I n) p) ∈ prefixSchedule coords key k hk := by
  induction k with
  | zero => simp [prefixSchedule]
  | succ k ih =>
    rw [prefixSchedule]
    exact List.mem_append_left _ (ih (by omega))

omit [Fintype I] [DecidableEq I] in
private theorem prefix_step_mem (coords : Fin n → I × ZMod p) (key : DitWord I p)
    (j : Fin n) (k : ℕ) (hk : k ≤ n) (hj : j.val < k)
    {g : FeedbackGate (Site I n) p} (hg : g ∈ prefixStep key (coords j) j) :
    g ∈ prefixSchedule coords key k hk := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [prefixSchedule]
    by_cases h : j.val = k
    · have hj' : j = ⟨k, by omega⟩ := Fin.ext h
      exact List.mem_append_right _ (hj' ▸ hg)
    · exact List.mem_append_left _ (ih (by omega) (by omega))

omit [DecidableEq I] in
private theorem row_contains_comparison (key offsetWord : DitWord I p) {g : FeedbackGate
    (Site I (factorCount I p)) p} (hg : g ∈ compareSchedule key) :
    g ∈ rowSchedule key offsetWord := by
  simp only [rowSchedule, rowWithSelectorShift]
  simp [hg]

omit [DecidableEq I] in
private theorem row_contains_update (key offsetWord : DitWord I p) {g : FeedbackGate
    (Site I (factorCount I p)) p} (i : I)
    (hg : g ∈ updateCoordinate i (offsetWord i / selectorScale key)) :
    g ∈ rowSchedule key offsetWord := by
  have hm : g ∈ dataUpdates key offsetWord := by
    exact List.mem_flatMap.mpr ⟨i, by simp, hg⟩
  simp only [rowSchedule, rowWithSelectorShift]
  simp [hm]

/-- Every allocated compiler dit has an actual addressed occurrence.
This uses the literal, unoptimized list, including zero shifts and
the updates whose table offsets are zero. -/
theorem tableSchedule_touches [Nonempty I] (offsetWord : DitWord I p → DitWord I p)
    (s : Site I (factorCount I p)) : ∃ g ∈ tableSchedule offsetWord, s ∈ g.ports := by
  classical
  let key : DitWord I p := 0
  suffices ∃ g ∈ rowSchedule key (offsetWord key), s ∈ g.ports by
    obtain ⟨g, hg, hs⟩ := this
    exact ⟨g, List.mem_flatMap.mpr ⟨key, by simp, hg⟩, hs⟩
  cases s with
  | data i =>
    let g : FeedbackGate (Site I (factorCount I p)) p :=
      .multiplyAdd (.product (Fin.last (factorCount I p))) .coefficient (.data i)
      (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)
    exact ⟨g, row_contains_update key _ i (by simp [g, updateCoordinate]), by
      simp [g, FeedbackGate.ports]⟩
  | coefficient =>
    let i : I := Classical.choice inferInstance
    let g : FeedbackGate (Site I (factorCount I p)) p :=
      .shift .coefficient (offsetWord key i / selectorScale key)
    exact ⟨g, row_contains_update key _ i (by simp [g, updateCoordinate]), by
      simp [g, FeedbackGate.ports]⟩
  | product j =>
    by_cases h : j.val = 0
    · have hj : j = 0 := Fin.ext h
      subst j
      exact ⟨.shift (.product 0) 1, row_contains_comparison key _
        (prefix_initial_mem factorOrder key _ (le_refl _)), by simp [FeedbackGate.ports]⟩
    · let k : Fin (factorCount I p) := ⟨j.val - 1, by omega⟩
      have hk : k.succ = j := Fin.ext (by dsimp [k]; omega)
      obtain ⟨g, hg, hs⟩ : ∃ g ∈ prefixStep key (factorOrder k) k,
          Site.product k.succ ∈ g.ports := by
        unfold prefixStep
        split
        · refine ⟨_, List.mem_cons_self, ?_⟩
          simp [FeedbackGate.ports]
        · let g : FeedbackGate (Site I (factorCount I p)) p :=
            .multiplyAdd (.product k.castSucc) .factor (.product k.succ)
              (by intro h; cases h) (product_sites_ne k) (by intro h; cases h)
          exact ⟨g, by simp [g], by simp [g, FeedbackGate.ports]⟩
      exact ⟨g, row_contains_comparison key _
        (prefix_step_mem factorOrder key k _ (le_refl _) k.isLt hg), hk ▸ hs⟩
  | raw i =>
    obtain ⟨j, hj⟩ := (factorOrder (I := I) (p := p)).surjective (i, key i + 1)
    let g : FeedbackGate (Site I (factorCount I p)) p := .sum (.raw i) .factor (by intro h; cases h)
    have hg : g ∈ prefixStep key (factorOrder j) j := by
      rw [hj]
      have h : key i + 1 ≠ key i := by simp
      simp [prefixStep, factorPreparation, h, g]
    exact ⟨g, row_contains_comparison key _
      (prefix_step_mem factorOrder key j _ (le_refl _) j.isLt hg), by
      simp [g, FeedbackGate.ports]⟩
  | factor =>
    let i : I := Classical.choice inferInstance
    obtain ⟨j, hj⟩ := (factorOrder (I := I) (p := p)).surjective (i, key i + 1)
    let g : FeedbackGate (Site I (factorCount I p)) p := .sum (.raw i) .factor (by intro h; cases h)
    have hg : g ∈ prefixStep key (factorOrder j) j := by
      rw [hj]
      have h : key i + 1 ≠ key i := by simp
      simp [prefixStep, factorPreparation, h, g]
    exact ⟨g, row_contains_comparison key _
      (prefix_step_mem factorOrder key j _ (le_refl _) j.isLt hg), by
      simp [g, FeedbackGate.ports]⟩

private theorem rowSchedules_apply (offsetWord : DitWord I p → DitWord I p)
    (keys : List (DitWord I p)) (data raw : DitWord I p) :
    schedulePerm (keys.flatMap fun key => rowSchedule key (offsetWord key)) (clean data raw) =
      clean (data + (keys.map fun key => if raw = key then offsetWord key else 0).sum) raw := by
  classical
  induction keys generalizing data with
  | nil => simp
  | cons key keys ih =>
    rw [List.flatMap_cons, schedulePerm_append, rowSchedule_apply, ih, List.map_cons,
      List.sum_cons, add_assoc]

theorem tableSchedule_apply (offsetWord : DitWord I p → DitWord I p) (data raw : DitWord I p) :
    schedulePerm (tableSchedule offsetWord) (clean data raw) =
      clean (data + offsetWord raw) raw := by
  classical
  rw [tableSchedule, rowSchedules_apply, Finset.sum_map_toList, Finset.sum_eq_single raw]
  · simp
  · intro key _ hkey
    simp [Ne.symm hkey]
  · simp


/-- An exact operator of the serial schedule with an arbitrary untouched
reference. The single-step theorem exposes one physical gate matrix. -/
def scheduleMatrix {R : Type} [DecidableEq R] (gs : Gates I p n) :
    Matrix (R × (Site I n → ZMod p)) (R × (Site I n → ZMod p)) ℂ :=
  Qudit.permMatrix ((Equiv.refl R).prodCongr (schedulePerm gs))

/-- Compile precisely the #74 minimum-weight table, including its fixed
choices on records outside the guaranteed radius. -/
noncomputable def correctionSchedule (C : LinearCode (ZMod p) I) : Gates I p (factorCount I p) :=
  tableSchedule fun raw => -correctionLeader C raw

abbrev FeedbackBasis (R I : Type) (p : ℕ) := (R × DitWord I p) × DitWord I p

private def withWorkspace {R : Type} (z : FeedbackBasis R I p) :
    R × (Site I (factorCount I p) → ZMod p) :=
  (z.1.1, clean z.1.2 z.2)

/-- Attach a register of zero qudits in the stated addressed layout. -/
def allocateWorkspace {R : Type} [DecidableEq R] :
    Matrix (R × (Site I (factorCount I p) → ZMod p)) (FeedbackBasis R I p) ℂ :=
  Matrix.of fun x y => if x = withWorkspace y then 1 else 0

theorem correctionSchedule_apply (C : LinearCode (ZMod p) I) (data raw : DitWord I p) :
    schedulePerm (correctionSchedule C) (clean data raw) =
      clean (data - correctionLeader C raw) raw := by
  rw [correctionSchedule, tableSchedule_apply, sub_eq_add_neg]

private theorem forwardMatrix_eq_qudit {B : Type} [DecidableEq B] (e : Equiv.Perm B) :
    forwardMatrix e = Qudit.permMatrix e := by
  ext x y
  simp only [forwardMatrix, Qudit.permMatrix_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
    Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq]
  exact ite_congr (propext e.symm_apply_eq) (fun _ => rfl) (fun _ => rfl)

/-- On arbitrary coherent amplitudes, including entangled reference
inputs, the actual gate list implements the existing feedback matrix
and returns the workspace to zero. -/
theorem correctionSchedule_matrix {R : Type} [DecidableEq R] [Fintype R]
    (C : LinearCode (ZMod p) I) :
    scheduleMatrix (R := R) (correctionSchedule C) * allocateWorkspace =
      allocateWorkspace * forwardMatrix (correctionFeedback C) := by
  ext x y
  let e := (Equiv.refl R).prodCongr (schedulePerm (correctionSchedule C))
  let f := correctionFeedback (R := R) C
  let A := allocateWorkspace (R := R) (I := I) (p := p)
  rw [scheduleMatrix, forwardMatrix_eq_qudit]
  change (Qudit.permMatrix e * A : Matrix _ _ ℂ) x y = (A * Qudit.permMatrix f : Matrix _ _ ℂ) x y
  simp only [Matrix.mul_apply, Qudit.permMatrix_apply, ite_mul, mul_ite, one_mul, mul_one,
    zero_mul, mul_zero, ← e.symm_apply_eq, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  change (if e.symm x = withWorkspace y then 1 else 0) =
    (if x = withWorkspace (correctionFeedback C y) then 1 else 0)
  have he : e (withWorkspace y) = withWorkspace (correctionFeedback C y) := by
    obtain ⟨⟨r, data⟩, raw⟩ := y
    change (r, schedulePerm (correctionSchedule C) (clean data raw)) =
      (r, clean (data - correctionLeader C raw) raw)
    rw [correctionSchedule_apply]
  exact ite_congr (propext (e.symm_apply_eq.trans (by rw [he]))) (fun _ => rfl) (fun _ => rfl)

/-- The same allocated-workspace equation at the density-map boundary.
It applies to every matrix on data, record and reference. -/
theorem correctionSchedule_density {R : Type} [DecidableEq R] [Fintype R]
    (C : LinearCode (ZMod p) I) (ρ : Matrix (FeedbackBasis R I p) (FeedbackBasis R I p) ℂ) :
    let A := allocateWorkspace (R := R) (I := I) (p := p)
    let U := scheduleMatrix (R := R) (correctionSchedule C)
    let F := forwardMatrix (correctionFeedback (R := R) C)
    U * (A * ρ * Aᴴ) * Uᴴ = A * (F * ρ * Fᴴ) * Aᴴ := by
  let A := allocateWorkspace (R := R) (I := I) (p := p)
  let U := scheduleMatrix (R := R) (correctionSchedule C)
  let F := forwardMatrix (correctionFeedback (R := R) C)
  change U * (A * ρ * Aᴴ) * Uᴴ = A * (F * ρ * Fᴴ) * Aᴴ
  have h : U * A = A * F := correctionSchedule_matrix C
  calc
    U * (A * ρ * Aᴴ) * Uᴴ = (U * A) * ρ * (U * A)ᴴ := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = A * (F * ρ * Fᴴ) * Aᴴ := by
      rw [h]
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]


abbrev WorkspaceWord (n p : ℕ) := (Fin (n + 1) ⊕ Bool) → ZMod p

/-- Regroup physical sites for QICLean's workspace partial trace. -/
def regroupWorkspace {R : Type} :
    FeedbackBasis R I p × WorkspaceWord n p ≃ R × (Site I n → ZMod p) where
  toFun z := (z.1.1.1, fun s => match s with
    | .data i => z.1.1.2 i
    | .raw i => z.1.2 i
    | .product j => z.2 (.inl j)
    | .factor => z.2 (.inr false)
    | .coefficient => z.2 (.inr true))
  invFun z := (((z.1, fun i => z.2 (.data i)), fun i => z.2 (.raw i)), fun s => match s with
    | .inl j => z.2 (.product j)
    | .inr false => z.2 .factor
    | .inr true => z.2 .coefficient)
  left_inv z := by
    refine Prod.ext rfl (funext fun s => ?_)
    rcases s with j | b
    · rfl
    · cases b <;> rfl
  right_inv z := Prod.ext rfl (funext fun s => by cases s <;> rfl)

/-- The scheduled gate list, with physical zero-workspace attachment and
QICLean discard of that workspace after regrouping. -/
noncomputable def scheduledFeedbackChannel {R : Type} [Fintype R] [DecidableEq R]
    (C : LinearCode (ZMod p) I) (ρ : Matrix (FeedbackBasis R I p) (FeedbackBasis R I p) ℂ) :
    Matrix (FeedbackBasis R I p) (FeedbackBasis R I p) ℂ :=
  let A := allocateWorkspace (R := R) (I := I) (p := p)
  let U := scheduleMatrix (R := R) (correctionSchedule C)
  let g := regroupWorkspace (R := R) (I := I) (n := factorCount I p) (p := p)
  (KrausFamily.traceRight (FeedbackBasis R I p) (WorkspaceWord (factorCount I p) p)).map
    ((U * (A * ρ * Aᴴ) * Uᴴ).submatrix g g)

/-- Exact channel equality after uncomputing and discarding the work
qudits. The raw record and any reference are still present. -/
theorem scheduledFeedbackChannel_eq {R : Type} [Fintype R] [DecidableEq R]
    (C : LinearCode (ZMod p) I) (ρ : Matrix (FeedbackBasis R I p) (FeedbackBasis R I p) ℂ) :
    scheduledFeedbackChannel C ρ = (KrausFamily.single
      (forwardMatrix (correctionFeedback (R := R) C))).map ρ := by
  let A := allocateWorkspace (R := R) (I := I) (p := p)
  let g := regroupWorkspace (R := R) (I := I) (n := factorCount I p) (p := p)
  let w : Unit → WorkspaceWord (factorCount I p) p → ℂ :=
    fun _ o => if o = 0 then 1 else 0
  let K := KrausFamily.attach (FeedbackBasis R I p) w
  have hA : A.submatrix g id = K.op () := by
    ext ⟨z, o⟩ y
    change (if g (z, o) = g (y, 0) then 1 else 0) = (if z = y then w () o else 0)
    simp only [Equiv.apply_eq_iff_eq, Prod.mk.injEq, w]
    by_cases h : z = y <;> simp [h]
  have hreindex (σ : Matrix (FeedbackBasis R I p) (FeedbackBasis R I p) ℂ) :
      (A * σ * Aᴴ).submatrix g g = K.map σ := by
    rw [KrausFamily.map_apply]
    change _ = ∑ k : Unit, K.op k * σ * (K.op k)ᴴ
    rw [Fintype.sum_unique]
    change _ = K.op () * σ * (K.op ())ᴴ
    rw [← hA]
    ext x y
    simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, id_eq]
  have hw : ∑ k : Unit, star (w k) ⬝ᵥ w k = 1 := by
    simp [w, dotProduct, apply_ite star]
  simp only [scheduledFeedbackChannel, correctionSchedule_density, KrausFamily.map_single]
  rw [hreindex]
  exact KrausFamily.map_traceRight_map_attach hw _

end FeedbackCircuit
/-- The sites of the feedback compiler for one extra ancilla beside the data sites. -/
abbrev CompilerSite (I : Type) (p : ℕ) [Fintype I] [NeZero p] :=
  FeedbackCircuit.Site (Option I) (FeedbackCircuit.factorCount (Option I) p)

end FTQCLean.AharonovBenOr
