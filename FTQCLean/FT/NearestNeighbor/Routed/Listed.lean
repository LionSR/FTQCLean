/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.CoherentNoise.SteaneSeg
import FTQCLean.FT.NearestNeighbor.Routed.CoherentSteps
import FTQCLean.FT.NearestNeighbor.Routed.Tower

/-!
# A scheduled circuit with its locations listed in the order of their time steps

Gottesman, Definition 10.1, Sections 15.2.2 and 15.8.3. The circuits of a tower on a local
architecture are lists of locations with a time step for every location. The list does not follow
the order of the steps: two locations listed against this order act on different qubits and do not
read each other's outcomes (`QSpec.IsSched`). A Hamiltonian model of a circuit (Definition 15.2)
runs the steps one after the other, so that it needs the locations in the order of their steps.
Here the locations are listed in this order. The new list is a scheduled circuit without idle
qubits, placed on the architecture, when the old one is, and its runs with faults are those of the
old one.

## Main definitions

* `QSpec.relist`: the circuit with its locations in another order.
* `SiteSpec.listed`: the circuit with its locations in the order of their steps.

## Main statements

* `SiteSpec.monotone_listed`: the steps of the new list are in order.
* `SiteSpec.isSched_listed`, `SiteSpec.isFull_listed`, `SiteSpec.placed_listed`: it is a scheduled
  circuit without idle steps, placed on the architecture.
* `SteaneKit.cohClose_relist`: a bound for all coherent families of fault-path operators of the
  circuit holds for the new list.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Definition 10.1; Section 15.2.2; Section 15.8.3, Definition 15.2, Lemma 15.7.
-/

open Finset Matrix

namespace HilbertMB

open HilbertStrip SteaneCh Kit QHam MemEC

namespace MemTower

variable {S Q : Type} [Fintype Q] [DecidableEq Q] {n : ℕ} {Out : Type}

namespace QSpec

/-- **The circuit with its locations in the order `σ`.** -/
def relist (A : QSpec Q n Out) (σ : Equiv.Perm (Fin (n + 2))) : QSpec Q n Out where
  kind j := A.kind (σ j)
  valid j := A.valid (σ j)
  input := A.input
  input_norm := A.input_norm
  read := A.read

variable {A : QSpec Q n Out} {τ : Fin (n + 2) → ℕ} {σ : Equiv.Perm (Fin (n + 2))}

/-- **The locations on one qubit are in the order of their steps.** -/
theorem IsSched.lt_iff (h : A.IsSched τ) {q : Q} {i j : Fin (n + 2)} (hi : q ∈ A.blk i)
    (hj : q ∈ A.blk j) : i < j ↔ τ i < τ j := by
  constructor
  · intro hij
    by_contra hlt
    exact disjoint_left.1 (h i j hij (not_lt.1 hlt)).1 hi hj
  · intro hlt
    by_contra hij
    rcases (not_lt.1 hij).eq_or_lt with rfl | hji
    · exact lt_irrefl _ hlt
    · exact disjoint_left.1 (h j i hji hlt.le).1 hj hi

/-- **A listing in the order of the steps is a valid schedule.** -/
theorem isSched_relist (h : A.IsSched τ) (hσ : Monotone (τ ∘ σ)) :
    (A.relist σ).IsSched (τ ∘ σ) := by
  intro i j hij hle
  have he : τ (σ i) = τ (σ j) := le_antisymm (hσ hij.le) hle
  rcases lt_or_gt_of_ne (σ.injective.ne hij.ne) with hlt | hlt
  · exact h _ _ hlt he.ge
  · obtain ⟨h1, h2, h3⟩ := h _ _ hlt he.le
    exact ⟨h1.symm, h3, h2⟩

/-- The new list keeps the order of the locations on one qubit. -/
theorem relist_lt_iff (h : A.IsSched τ) (hσ : Monotone (τ ∘ σ)) {q : Q} {i j : Fin (n + 2)}
    (hi : q ∈ A.blk (σ i)) (hj : q ∈ A.blk (σ j)) : i < j ↔ σ i < σ j :=
  ((isSched_relist h hσ).lt_iff (q := q) hi hj).trans (h.lt_iff hi hj).symm

/-- **A listing in the order of the steps has no idle qubits** if the circuit has none. -/
theorem isFull_relist (h : A.IsSched τ) (hσ : Monotone (τ ∘ σ)) (hF : A.IsFull τ) :
    (A.relist σ).IsFull (τ ∘ σ) := by
  intro j q hq hr i hi
  obtain ⟨hij, hqi, hmax⟩ := (prev_eq_some_iff _).1 hi
  refine hF (σ j) q hq hr (σ i) ((prev_eq_some_iff _).2
    ⟨(relist_lt_iff h hσ hqi hq).1 hij, hqi, fun k hk hqk => ?_⟩)
  obtain ⟨k, rfl⟩ := σ.surjective k
  have h1 := hmax k ((relist_lt_iff h hσ hqk hq).2 hk) hqk
  by_contra hlt
  exact not_lt.2 h1 ((relist_lt_iff h hσ hqi hqk).2 (not_le.1 hlt))

/-- The qubits in use at a step of the new list are in use at this step of the circuit. -/
theorem live_of_live_relist (h : A.IsSched τ) (hσ : Monotone (τ ∘ σ)) {q : Q} {t : ℕ}
    (hl : (A.relist σ).Live (τ ∘ σ) q t) : A.Live τ q t := by
  obtain ⟨i, j, hij, hi, hj, h1, h2, h3⟩ := hl
  refine ⟨σ i, σ j, not_lt.1 fun hlt => ?_, hi, hj, h1, h2, fun k hik hkj hqk => ?_⟩
  · exact not_lt.2 hij ((relist_lt_iff h hσ hj hi).2 hlt)
  · obtain ⟨k, rfl⟩ := σ.surjective k
    exact h3 k ((relist_lt_iff h hσ hi hqk).2 hik)
      (not_lt.1 fun hlt => not_lt.2 hkj ((relist_lt_iff h hσ hj hqk).1 hlt)) hqk

end QSpec

namespace SiteSpec

variable (T : SiteSpec S Q Out)

/-- **The circuit with its locations listed in the order of their time steps.** -/
def listed : SiteSpec S Q Out where
  n := T.n
  spec := T.spec.relist (Tuple.sort T.time)
  time := T.time ∘ Tuple.sort T.time
  site := T.site

/-- The steps of the new list are in order. -/
theorem monotone_listed : Monotone T.listed.time :=
  Tuple.monotone_sort T.time

variable {T}

/-- **The new list is a valid schedule** (Definition 10.1). -/
theorem isSched_listed (h : T.spec.IsSched T.time) : T.listed.spec.IsSched T.listed.time :=
  QSpec.isSched_relist h (Tuple.monotone_sort T.time)

/-- **The new list has no idle qubits** (Definition 10.1, item 3), if the circuit has none. -/
theorem isFull_listed (h : T.spec.IsSched T.time) (hF : T.spec.IsFull T.time) :
    T.listed.spec.IsFull T.listed.time :=
  QSpec.isFull_relist h (Tuple.monotone_sort T.time) hF

/-- **The new list is placed on the architecture** (Section 15.2.2), if the circuit is. -/
theorem placed_listed (h : T.spec.IsSched T.time) {Adj : S → S → Prop} (hP : T.Placed Adj) :
    T.listed.Placed Adj :=
  ⟨fun j => hP.1 (Tuple.sort T.time j), fun q q' t hne hq hq' => hP.2 q q' t hne
    (QSpec.live_of_live_relist h (Tuple.monotone_sort T.time) hq)
    (QSpec.live_of_live_relist h (Tuple.monotone_sort T.time) hq')⟩

end SiteSpec

end MemTower

namespace SteaneKit

open MemTower ACircuit

universe w

variable {u : Prop} {Q : Type} [Fintype Q] [DecidableEq Q] {n : ℕ} {Out : Type}

/-! ### The runs of a circuit in two orders -/

omit [Fintype Q] in
/-- The value that a location writes does not depend on the memory before. -/
theorem next_congr {a : QK Q} {q : Q} (hq : q ∈ a.wr) (r r' : Q → F2) (z : F2) :
    a.op.next r z q = a.op.next r' z q := by
  cases a with
  | measZ p =>
    obtain rfl := mem_singleton.1 hq
    exact (Function.update_self (β := fun _ => F2) q z r).trans
      (Function.update_self (β := fun _ => F2) q z r').symm
  | measX p =>
    obtain rfl := mem_singleton.1 hq
    exact (Function.update_self (β := fun _ => F2) q z r).trans
      (Function.update_self (β := fun _ => F2) q z r').symm
  | _ => exact absurd hq (notMem_empty q)

omit [Fintype Q] in
/-- Locations writing different slots change the memory in either order. -/
theorem next_comm {a b : QK Q} (h : Disjoint a.wr b.wr) (x y : F2) (r : Q → F2) :
    a.op.next (b.op.next r y) x = b.op.next (a.op.next r x) y := by
  funext q
  by_cases ha : q ∈ a.wr
  · rw [QK.next_apply_of_notMem b _ _ (disjoint_left.1 h ha)]
    exact next_congr ha _ _ _
  · rw [QK.next_apply_of_notMem a _ _ ha]
    by_cases hb : q ∈ b.wr
    · exact next_congr hb _ _ _
    · rw [QK.next_apply_of_notMem b _ _ hb, QK.next_apply_of_notMem b _ _ hb,
        QK.next_apply_of_notMem a _ _ ha]

/-- The operators of a location do not change with the slots that it does not read. -/
theorem sp_congr {a : QK Q} {s : Set Q} (h : a.ReadsOn s) {r r' : Q → F2}
    (hr : ∀ x ∈ s, r x = r' x) (F : Prop) (x : F2) : a.op.sp F r x = a.op.sp F r' x := by
  unfold QOp.sp
  rw [h r r' hr]

/-- **The runs of a scheduled circuit do not depend on the order of the list**, for lists in the
order of the steps: the memory and the operators. -/
theorem run_relist {S : QSpec Q n Out} {τ : Fin (n + 2) → ℕ} (h : S.IsSched τ)
    {σ : Equiv.Perm (Fin (n + 2))} (hσ : Monotone (τ ∘ σ)) (F : Fin (n + 2) → Prop)
    (b : Fin (n + 2) → F2) (r : Q → F2) :
    runMem ((List.finRange (n + 2)).map fun j =>
        ((S.kind (σ j)).op, F (σ j), b (σ j))) r =
      runMem ((List.finRange (n + 2)).map fun j => ((S.kind j).op, F j, b j)) r ∧
    runOps ((List.finRange (n + 2)).map fun j =>
        ((S.kind (σ j)).op, F (σ j), b (σ j))) r =
      runOps ((List.finRange (n + 2)).map fun j => ((S.kind j).op, F j, b j)) r := by
  let stepF : Fin (n + 2) → (Q → F2) × Submodule ℂ (Matrix (Q → F2) (Q → F2) ℂ) →
      (Q → F2) × Submodule ℂ (Matrix (Q → F2) (Q → F2) ℂ) := fun j x =>
    ((S.kind j).op.next x.1 (b j), (S.kind j).op.sp (F j) x.1 (b j) * x.2)
  have hrun : ∀ (l : List (Fin (n + 2))) x, listComp stepF l x =
      (runMem (l.map fun j => ((S.kind j).op, F j, b j)) x.1,
        runOps (l.map fun j => ((S.kind j).op, F j, b j)) x.1 * x.2) := by
    intro l
    induction l with
    | nil => exact fun x => Prod.ext rfl (one_mul _).symm
    | cons j l ih =>
      intro x
      refine (ih (stepF j x)).trans (Prod.ext rfl ?_)
      exact (mul_assoc _ _ _).symm
  have hperm : ((List.finRange (n + 2)).map σ).Perm (List.finRange (n + 2)) :=
    (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).map σ.injective)
      (List.nodup_finRange _)).2 fun j => ⟨fun _ => List.mem_finRange _, fun _ =>
        List.mem_map.2 ⟨σ.symm j, List.mem_finRange _, σ.apply_symm_apply j⟩⟩
  have hcomm : listComp stepF (List.finRange (n + 2)) =
      listComp stepF ((List.finRange (n + 2)).map σ) := by
    refine listComp_eq_of_perm (R₁ := (· < ·)) (R₂ := fun i j => τ i ≤ τ j) hperm.symm
      (List.nodup_finRange _) (List.pairwise_lt_finRange _) ?_ fun i _ j _ hij hji x => ?_
    · rw [List.pairwise_map]
      exact (List.pairwise_lt_finRange _).imp fun hij => hσ hij.le
    · obtain ⟨hd, h1, h2⟩ := h i j hij hji
      have hw : Disjoint (S.kind i).wr (S.kind j).wr :=
        hd.mono (QK.wr_subset_supp _) (QK.wr_subset_supp _)
      refine Prod.ext (next_comm hw _ _ _) ?_
      change (S.kind i).op.sp (F i) ((S.kind j).op.next x.1 (b j)) (b i) *
          ((S.kind j).op.sp (F j) x.1 (b j) * x.2) =
        (S.kind j).op.sp (F j) ((S.kind i).op.next x.1 (b i)) (b j) *
          ((S.kind i).op.sp (F i) x.1 (b i) * x.2)
      rw [sp_congr h1 (fun q hq => QK.next_apply_of_notMem _ _ _ hq),
        sp_congr h2 (fun q hq => QK.next_apply_of_notMem _ _ _ hq), ← mul_assoc, ← mul_assoc]
      exact congrArg (· * x.2) (commute_sp hd _ _ _ _ _).eq
  have hmap : ((List.finRange (n + 2)).map σ).map (fun j => ((S.kind j).op, F j, b j)) =
      (List.finRange (n + 2)).map fun j => ((S.kind (σ j)).op, F (σ j), b (σ j)) := by
    rw [List.map_map]
    rfl
  have key := congrFun hcomm (r, 1)
  rw [hrun, hrun, hmap, mul_one, mul_one] at key
  exact ⟨(congrArg Prod.fst key).symm, (congrArg Prod.snd key).symm⟩

/-- **A listing in the order of the steps keeps the bounds for coherent noise** (Gottesman,
Section 15.8.3): a bound for all coherent families of fault-path operators of a scheduled circuit
holds for the circuit with its locations listed in the order of their steps. -/
theorem cohClose_relist [Fintype Out] [DecidableEq Out] {S : QSpec Q n Out}
    {τ : Fin (n + 2) → ℕ} (h : S.IsSched τ) {σ : Equiv.Perm (Fin (n + 2))} (hσ : Monotone (τ ∘ σ))
    (h₂ : ∀ j, InjOK u (S.kind j).op) (h₁ : ∀ j, InjOK u ((S.relist σ).kind j).op) {p ε : ℝ}
    {ν : Out → ℝ} (hp : 0 ≤ p) (hC : CohClose.{w} (circOf S h₂) p ν ε) :
    CohClose.{w} (circOf (S.relist σ) h₁) p ν ε := by
  have hout : ∀ (o : (circOf (S.relist σ) h₁).Rec) y, ∃ o' : (alphabet u).O
      ((circOf S h₂).prog.sh y), ovb _ ((alphabet u).vis _ o') =
        ovb _ ((circOf (S.relist σ) h₁).visR o (σ.symm y)) := fun o y =>
    exists_ovb_eq (S.kind y).op (h₂ y) fun hm => canShow_ovb _ (h₁ (σ.symm y)) _
      ((congrArg (fun z => (S.kind z).op.NoMeas) (σ.apply_symm_apply y)).mpr hm)
  choose O hO using hout
  have hb : ∀ o j, ovb _ ((circOf (S.relist σ) h₁).visR o j) =
      ovb _ ((circOf S h₂).visR (O o) (σ j)) := fun o j =>
    ((hO o (σ j)).trans (congrArg (fun z => ovb _ ((circOf (S.relist σ) h₁).visR o z))
      (σ.symm_apply_apply j))).symm
  have key := fun (Φ : Finset (Fin (n + 2))) o => run_relist h hσ (fun y => σ.symm y ∈ Φ)
    (fun y => ovb _ ((circOf S h₂).visR (O o) y)) 0
  have hl : ∀ (Φ : Finset (Fin (n + 2))) o, ((List.finRange (n + 2)).map fun j =>
      (((S.relist σ).kind j).op, j ∈ Φ, ovb _ ((circOf (S.relist σ) h₁).visR o j))) =
      (List.finRange (n + 2)).map fun j => ((S.kind (σ j)).op, σ.symm (σ j) ∈ Φ,
        ovb _ ((circOf S h₂).visR (O o) (σ j))) := fun Φ o =>
    List.map_congr_left fun j _ => Prod.ext rfl (Prod.ext
      (congrArg (· ∈ Φ) (σ.symm_apply_apply j).symm) (hb o j))
  obtain ⟨Dec, hDec⟩ := (circOf (S.relist σ) h₁).exists_isSpanDecoder_of_ops_le (circOf S h₂)
    (Equiv.prodPUnit _).symm id O (blkBad fun y => [σ.symm y])
    (fun o => (memL_circOf (S.relist σ) h₁ (· ∈ (∅ : Finset (Fin (n + 2)))) _ _ _).trans
      ((congrArg (runMem · 0) (hl ∅ o)).trans ((key ∅ o).1.trans
        (memL_circOf S h₂ _ ((circOf S h₂).visR (O o)) _ _).symm)))
    (fun Φ o N hN _ _ => by
      have h1 := (ops_circOf (S.relist σ) h₁ (· ∈ Φ) ((circOf (S.relist σ) h₁).visR o)
        (List.finRange (n + 2)) 0).trans ((congrArg (runOps · 0) (hl Φ o)).trans (key Φ o).2)
      have h2 := ops_circOf S h₂ (fun y => σ.symm y ∈ Φ)
        ((circOf S h₂).visR (O o)) (List.finRange (n + 2)) 0
      have h3 : (fun y => y ∈ blkBad (fun y => [σ.symm y]) Φ) = fun y => σ.symm y ∈ Φ :=
        funext fun y => propext (mem_blkBad.trans
          ⟨fun ⟨z, hz, hz'⟩ => List.mem_singleton.1 hz ▸ hz', fun hy =>
            ⟨_, List.mem_singleton.2 rfl, hy⟩⟩)
      rw [h3]
      exact (h1.trans h2.symm).le hN)
    ⟨fun _ => 1, fun x _ => (one_mul _).symm⟩ fun _ _ => rfl
  refine CohClose.of_blkBad hDec (fun j j' y hy hy' => ?_) le_rfl (fun _ => le_rfl) hp ?_
  · exact σ.symm.injective ((List.mem_singleton.1 hy).symm.trans (List.mem_singleton.1 hy'))
  · rwa [pow_one, add_sub_cancel_left]

end SteaneKit

end HilbertMB
